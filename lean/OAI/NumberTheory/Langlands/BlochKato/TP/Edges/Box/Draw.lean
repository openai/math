module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Split
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.EulerDefs
import OAI.NumberTheory.Langlands.ED.Euler
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Canvasses of complete pencils
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

open Point.ac
open scoped Ac

variable {E : Point} {R : Type}

def room (X : E.ac K0 R) : Room E where
  El := El X
  stone := stone X
  finite := fin X

variable [Division] [TorsionData]

def send (U V : Wid) : Fn → Division.Arrow U V := Function.invFun arEval

def draw (A : Diagram I (E.ac K0 R)) (p : Polar) : Canvas E where
  X U := room (A U)
  act {U} V f := linear (A.map (send U V f))
  polar := p

theorem draw_act (A : Diagram I (E.ac K0 R)) (p) {U} (V) (f) (u : ((draw A p).X U)) :
    (draw A p).act V f u = A.map (send U V f) u := rfl

omit [TorsionData] in
private theorem polar [PencilExtension.{0}]
    {A : Diagram I (E.ac K0 R)} {G : Set Wid}
    (a : IsPencil (stage E R) G A) (h : Upper G) (z : 0 ∈ G) :
    ∃ p : Polar, ∀ x (r : ℚ), r • Width.sq x ∈ G →
      (room (A (r • Width.sq x))).size = (room (A 0)).size + r * p.q x := by
  let l (X : E.ac K0 R) := (room X).size
  have add : AdditiveFor (stage E R) l := fun _ _ _ _ _ hz => length_add hz
  let e := euler l G A
  have he : IsEuler l G A e := a.isEuler (effective ..) h add
  let c (x : I → P) := GaussRat.toComplex ∘ x
  let d (x y) := (dxy (c x) (c y) e 0).re
  let p : Polar := {
    cross := fun x y => (d x y + d y x) / 2
    symm := fun x y => by rw [add_comm]
    add := fun x y w => by
      have : c (x+y) = c x + c y := by funext i; simp [c]
      simp only [d, this, he.toRect.dxy_add_left, he.toRect.dxy_add_right,
        Pi.add_apply, Complex.add_re]
      ring
  }
  refine ⟨p, fun x r gr => ?_⟩
  have qx : p.q x = d x x := by simp only [Polar.q, p]; ring
  rw [qx]
  have ex : e (Width.mat 0) = l (A 0) := he.agrees 0 z
  have ey : e (Width.mat (r • Width.sq x)) = l (A _) := he.agrees _ gr
  rw [Width.mat_zero] at ex
  rw [Width.mat_smul, Width.mat_sq, ← zero_add (_ • _), he.toRect.aff] at ey
  have := congrArg Complex.re ey.symm
  dsimp only [d, c, dxy]
  simpa only [ex, Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
    Complex.ofReal_re, zero_mul, sub_zero] using this

variable [TorsionLaws]

theorem eval_send {U V} {f} (hf : Tests f U V) : arEval (send U V f) = f := by
  rw [Tests, gamma_eq_range] at hf
  exact Function.invFun_eq hf

theorem send_eval {U V : Wid} (f : Division.Arrow U V) : send U V (arEval f) = f :=
  Function.leftInverse_invFun (TorsionLaws.injective U V) _

private theorem send_s (U : Wid) (x : I → P) :
    send U (U + twice x) (color x false) = Division.sqS U x := by
  suffices arEval (Division.sqS U x) = color x false from this ▸ send_eval _
  rw [Division.sqS, Division.sqArrow, arEval_castArrow, TorsionLaws.eval_tensor,
    TorsionLaws.eval_id, mul_one]
  funext y; rw [TorsionLaws.eval_pull, TorsionLaws.eval_s]; rfl

private theorem send_t (U : Wid) (x : I → P) :
    send U (U + twice x) (color x true) = Division.sqT U x := by
  suffices arEval (Division.sqT U x) = color x true from this ▸ send_eval _
  rw [Division.sqT, Division.sqArrow, arEval_castArrow, TorsionLaws.eval_tensor,
    TorsionLaws.eval_id, mul_one]
  funext y; rw [TorsionLaws.eval_pull, TorsionLaws.eval_t]; rfl

variable [PencilExtension.{0}] {A : Diagram I (E.ac K0 R)} {G : Set Wid}

omit [Division] [TorsionData] [TorsionLaws] [PencilExtension.{0}] in
private theorem upStep (h : Upper G) {U} (g : U ∈ G) (x) : U + twice x ∈ G := by
  refine h.up g ?_
  rw [add_sub_cancel_left]
  exact (Width.nonneg_sq x).smul (by norm_num)

omit [TorsionData] [TorsionLaws] in
private theorem detect (a : IsPencil (stage E R) G A) (h : Upper G)
    {U V} (g : U ∈ G) (n : Width.Nonneg (V-U)) (u : El (A U))
    (e : ∀ f : Division.Arrow U V, A.map f u = 0) : u = 0 := by
  apply h.path_down g n (fun W => ∀ w, (∀ f : Division.Arrow W V, A.map f w = 0) → w = 0) _ _ u e
  · intro W gw x _ gx ih w ew
    have van (f : Division.Arrow W (W + twice x)) : A.map f w = 0 :=
      ih _ fun r => by rw [← Mor.seq_apply, ← a.comp gw gx (h.up g n), ew]
    have p : ShortExactA _ _ := a.pencil_sq (effective ..) gw x gx (upStep h gx x)
    apply p.monic.eq_zero.mp
    rw [bip.lift_apply, bip.pair_eq_zero]; exact ⟨van _, van _⟩
  · intro v ev
    simpa [a.id V (h.up g n)] using ev (Division.id V)

set_option backward.isDefEq.respectTransparency.types false in
private theorem pair (a : IsPencil (stage E R) G A) (h : Upper G)
    {U} (g : U ∈ G) (x : I → P) (p : Polar) :
    (draw A p).Pair x U (U + twice x) (U + twice x + twice x) := by
  have z : ShortExactA _ _ :=
    a.pencil_sq (effective ..) g x (upStep h g x) (upStep h (upStep h g x) x)
  constructor
  · intro u e
    apply z.monic.eq_zero.mp
    rw [bip.lift_apply, bip.pair_eq_zero, ← send_s, ← send_t]
    exact ⟨e false,e true⟩
  · intro v e
    rw [draw_act, draw_act, send_s, send_t] at e
    obtain ⟨u, hu⟩ := z.exact.exists_of_eq_zero (y := bip.pair (v false) (v true))
      (by simp; exact neg_add_eq_zero.mpr e.symm)
    rw [bip.lift_apply, ← send_s, ← send_t] at hu
    simp only [bip.pair_inj] at hu
    exact ⟨u, fun | false => hu.1 | true => hu.2⟩
  · intro w
    obtain ⟨v,e⟩ := z.epic w
    rw [← bip.pair_eta v] at e
    refine ⟨bip.fst.act v,bip.snd.act v,?_⟩
    rw [← e]
    rw [sub_eq_add_neg, draw_act, draw_act, send_s, send_t]
    symm
    simp
    exact add_comm _ _

theorem draw_laws (a : IsPencil (stage E R) G A) (h : Upper G) (z : 0 ∈ G) :
    ∃ p, (draw A p).Laws (· ∈ G) := by
  obtain ⟨p,q⟩ := polar a h z
  refine ⟨p, z, fun g => h.up g, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro U gu u
    rw [draw_act, ← TorsionLaws.eval_id U, send_eval, a.id U gu]
    rfl
  · intro U V gu gv f g hf hg u
    have e : send U V (f+g) = send U V f + send U V g :=
      calc
        _ = send U V (arEval (send U V f + send U V g)) := by
          rw [map_add, eval_send hf, eval_send hg]
        _ = _ := send_eval _
    rw [draw_act, draw_act, draw_act, e, a.add gu gv]
    exact Mor.add_apply ..
  · intro U V W gu gv gw f g hf hg u
    rw [draw_act, draw_act, draw_act]
    have e : arEval (Division.comp (send U V f) (send V W g)) = g*f := by
      rw [TorsionLaws.eval_comp, eval_send hf, eval_send hg, mul_comm]
    rw [← e, send_eval, a.comp gu gv gw]
    exact (Mor.seq_apply ..).symm
  · intro U V W gu x hv hw
    have := eq_add_of_sub_eq' hw; subst W
    have := eq_add_of_sub_eq' hv; subst V
    exact pair a h gu x p
  · intro U V gu n u e
    exact detect a h gu n u fun f => by
      specialize e (arEval f) (arEval_mem f)
      rw [draw_act, send_eval] at e; exact e

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
