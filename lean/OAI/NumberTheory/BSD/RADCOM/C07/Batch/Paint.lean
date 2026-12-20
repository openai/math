module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Spec
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxSubmodel
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.TensR
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Extending positive-expression palette laws through passive pencils

External product with a passive bundle pencil (flat objects).
Use flat extension on the larger domain. Palette readings then
agree with the flat extensions by checking on split widths:
readings are stable just from generators, and agreement with a
flat cut on a cofinal coinitial set suffices. Similarly for the
specialized readings. The specialized cut is stable and agrees
with the prescribed reduction reading on splits.

Also treat tensor on the right with a fixed passive object (same
phenomena, easier).

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen

namespace Palette
variable {T : Tower} {α : Type*}

section Abstract
variable {C : Sheet} {F G H : Pen T C} {P Q : Palette C α}

theorem stable (h : ∀ a, F.Stable (P.atVar a)) (e) : F.Stable (P.read F e) := by
  induction e with
  | var a => exact h _
  | top => exact stable_bot F
  | bot => exact stable_full F
  | inf _ _ a b => exact a.sup b
  | sup _ _ a b => exact a.inf b

variable [C.Ab] [C.Tensor] [C.Rectangle]

/-- Tensor on the right. -/
def right (P : Palette C α) (A : C.Ob) : Palette C α where
  atVar a u := P.atVar a u * A.full

/-- Passive extension. -/
def passive (P : Palette C α) (F G H : Pen T C) : Palette C α where
  atVar a := H.cylR F G (P.atVar a)

namespace Laws

variable (h : P.Laws F)
include h

theorem mul {u} (hu : u ∈ F.dom) {A : C.Ob} (hf : A.Flat) {w}
    (ho : H.obj w = F.obj u * A)
    (hs : ∀ a, Q.atVar a w = P.atVar a u * A.full) (e) :
    Q.read H e w = P.read F e u * A.full := by
  induction e with
  | var a => exact hs _
  | top => simp
  | bot => simp [full, ho, Ob.full_mul]
  | inf x y a b => rw [read_inf, read_inf, Pi.sup_apply, a, b, Pi.sup_apply, Cut.sup_mul_cut]
  | sup x y a b =>
    rw [read_sup, read_sup, Pi.inf_apply, a, b, Pi.inf_apply,
      hf.inf_mul_full ((h.flat x).le hu) ((h.flat y).le hu)]

theorem right_read {A : C.Ob} (hf : A.Flat) (e) {u} (hu : u ∈ F.dom) :
    (P.right A).read (F.tensR A) e u = P.read F e u * A.full :=
  h.mul hu hf rfl (fun _ => rfl) e

omit h in
theorem flat_right {A : C.Ob} (hf : A.Flat) {X} (hx : F.FlatCut X) :
    (F.tensR A).FlatCut (fun u => X u * A.full) := by
  let : Fact A.Flat := ⟨hf⟩
  exact hx.pushT A.tensorRight

theorem right {A : C.Ob} (hf : A.Flat) : (P.right A).Laws (F.tensR A) where
  flat e := (flat_right hf (h.flat e)).congr (fun _ hu => (h.right_read hf e hu).symm)
  imp he u hu := by
    rw [h.right_read hf _ hu, h.right_read hf _ hu]
    exact mul_le_mul_left (h.imp he u hu) _

end Laws

variable [C.Linear KB]

/-- Passive pencil product (second factor flat). -/
structure Bench (F G H : Pen T C) : Prop where
  input : F.Fine
  test : G.Fine
  flat : G.All Ob.Flat
  output : H.Fine
  product : H.Product F G

variable [T.Laws] [Pen.Laws] [C.Compatible KB] [C.RightExact] [C.EnoughFlat]

theorem Bench.extend (b : Bench F G H) {X} (hx : F.FlatCut X) :
    H.FlatBoxCut F.dom G.dom (H.cylR F G X) (fun u v => X u * (G.obj v).full) :=
  b.product.cylR_flat b.output.lex b.input.lex b.test.ex b.input.linear b.test.linear b.flat hx

namespace Laws
variable (h : P.Laws F) (b : Bench F G H)
include h b

theorem passive_read {u v} (hu : u ∈ F.dom) (hv : v ∈ G.dom) (e) :
    (P.passive F G H).read H e (u+v) = P.read F e u * (G.obj v).full :=
  h.mul hu (b.flat hv) (b.product.obj hu hv)
    (fun a => (b.extend (h.flat (.var a))).split hu hv) e

theorem passive_flat (e) : H.FlatCut ((P.passive F G H).read H e) := by
  have s := stable (P := P.passive F G H)
    (fun a => (b.extend (h.flat (.var a))).toStable) e
  have x := b.extend (h.flat e)
  refine x.congr (b.product.cut_eq_of_split' b.input.toDomain b.test.toDomain
    s x.toFlatCut ?_).symm
  intro u v hu hv
  exact (h.passive_read b hu hv e).trans (x.split hu hv).symm

theorem passive : (P.passive F G H).Laws H where
  flat := h.passive_flat b
  imp {e f} he := by
    refine b.product.le_of_split b.input.toDomain b.test.toDomain
      (h.passive_flat b f).toStable (h.passive_flat b e).toLexCut ?_
    intro u v hu hv
    rw [h.passive_read b hu hv, h.passive_read b hu hv]
    exact mul_le_mul_left (h.imp he u hu) _

end Laws
end Abstract

variable {W : Coh} [W.Strict]
  {F G H : Pen T W.C} {P : Palette W.G α} {Q : Palette W.C α}
  {v : W.Place} {d : ℝ}

theorem red_right (F : Pen T W.C) (A : W.C.Ob) (v : W.Place) (d) :
    (F.tensR A).red v d = (F.red v d).tensR A :=
  Pen.ext rfl rfl (fun _ => v.red_mul ..) (fun _ _ _ => v.redArr_mul ..)

theorem Spec.right (h : P.Spec Q F v d)
    (hg : P.Laws F.gen) (hr : Q.Laws (F.red v d))
    (hb : F.Bun) (hv : v.Extended) (hd : 0 ≤ d)
    {A : W.C.Ob} (ha : W.Bundle A) :
    (P.right (W.η.ob A)).Spec (Q.right A) (F.tensR A) v d := by
  intro e u hu
  rw [gen_tensR, red_right, tensR_obj, hg.right_read (Ob.flat _) e hu, hr.right_read ha.flat e hu]
  have hx := (hg.flat e).domCut hb hv hu
  rw [hx.spec_mul_full hd ha, h e u hu]

variable [W.Linear KB]

/-- Passive bundle-pencil product. -/
structure Workbench (F G H : Pen T W.C) : Prop where
  input : F.Sound W.Bundle
  test : G.Sound W.Bundle
  output : H.Sound W.Bundle
  product : H.Product F G

theorem Workbench.gen (b : Workbench F G H) : Bench F.gen G.gen H.gen :=
  ⟨b.input.fine.pushT W.η, b.test.fine.pushT W.η, fun _ _ => Ob.flat _,
    b.output.fine.pushT W.η, b.product.pushT W.η⟩

theorem Workbench.red (b : Workbench F G H) (v : W.Place) (d) :
    Bench (F.red v d) G (H.red v d) := by
  have s {Z : Pen T W.C} (h : Z.Sound W.Bundle) : (Z.red v d).Fine :=
    ⟨h.ex.red v d h.all, h.linear.red v d, h.nonempty⟩
  exact ⟨s b.input, b.test.fine, fun _ hu => (b.test.all hu).flat, s b.output,
    b.product.red_left v d⟩

variable [T.Laws] [Pen.Laws]

theorem Spec.passive (h : P.Spec Q F v d)
    (hg : P.Laws F.gen) (hr : Q.Laws (F.red v d))
    (b : Workbench F G H) (hv : v.Extended) (hd : 0 ≤ d) :
    (P.passive F.gen G.gen H.gen).Spec
      (Q.passive (F.red v d) G (H.red v d)) H v d := by
  intro e w hw
  have br := b.red v d
  have s := hg.passive_flat b.gen e
  have t := s.spec (s.domCut b.output.all hv) hd
  refine br.product.cut_eq_of_split' br.input.domain br.test.domain
    t (hr.passive_flat br e) ?_ hw
  intro u y hu hy
  rw [hr.passive_read br hu hy, spec, hg.passive_read b.gen hu hy, b.product.obj hu hy]
  exact ((hg.flat e).domCut b.input.all hv hu |>.spec_mul_full hd (b.test.all hy)).trans
    (congrArg (· * _) (h e u hu))

end Palette
end OAI.NumberTheory.BSD.RADCOM.Trials
