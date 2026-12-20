module
public import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Approx
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Half
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ReadingAPI
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-!
## Spectator covariance, frozen

Exact covariance embedding when we freeze arbitrary spectator
samples. The frozen geometry is an extension of the left geometry
on all left samples (one block per left slot, including the dormant
ones), with spectator noise incorporated as part of its center
and spectator variation rows set to zero.

-/
section

namespace Spectator

/-- Inclusion of the active word into the greater active word. -/
structure Face (C R J D E : Type) where
  e : C ⊕ R ≃ J
  a : D ↪ C
  b : E ↪ J
  j : D ↪ E
  compat (d : D) : b (j d) = e (.inl (a d))

namespace Face
open Function
variable {C R J D E : Type} (i : Face C R J D E)

def left : C ↪ J := Embedding.inl.trans i.e.toEmbedding

def mix {X : Type} (x : C → X) (y : R → X) : J → X :=
  Sum.elim x y ∘ i.e.symm

@[simp] theorem mix_inl {X : Type} (x : C → X) (y : R → X) (c : C) :
    i.mix x y (i.e (.inl c)) = x c := by simp [mix]

@[simp] theorem mix_inr {X : Type} (x : C → X) (y : R → X) (r : R) :
    i.mix x y (i.e (.inr r)) = y r := by simp [mix]

theorem left_apply (c : C) : i.left c = i.e (.inl c) := rfl

variable [Fintype C] [Fintype J]

theorem blockDiag_mix_left {I : Type} [Finite I] (f : C → HMat I) :
    HMat.blockDiag (i.mix f (fun _ => 0)) =
    (HMat.blockDiag f).pull (QMat.select (i.left.prodMap (.refl I))) := by
  classical
  let m := i.left.prodMap (.refl I)
  let q := QMat.select m
  apply HMat.ext
  rw [HMat.mat_blockDiag, HMat.mat_pull, HMat.mat_blockDiag]
  apply QMat.ext_slot
  intro j
  rw [QMat.slot_mul_blockDiag, ← QMat.mul_assoc, ← QMat.mul_assoc]
  obtain ⟨c|r, rfl⟩ := i.e.surjective j
  · have h : QMat.slot I (i.e (.inl c)) = QMat.slot I c * q := by
      unfold q QMat.slot
      rw [QMat.select_mul]
      rfl
    rw [mix_inl, h, QMat.mul_assoc (QMat.slot I c) q (QMat.select m).adj,
      QMat.select_mul_adj m.injective, QMat.mul_one, QMat.slot_mul_blockDiag, QMat.mul_assoc]
  · have h : QMat.slot I (i.e (.inr r)) * q.adj = 0 := by
      apply QMat.ext
      rintro k ⟨c,l⟩
      rw [show q = QMat.select m from rfl, QMat.mul_adj_select_apply]
      simp [QMat.slot, QMat.select_apply, m, left_apply]
    rw [mix_inr, h]
    simp

variable [Fintype D] [Fintype E] [Nonempty C]
variable {Ω : Samples} (G : SiteGeo Ω) (σ : R → Ω)

def color : J → C := i.mix id (fun _ => Classical.ofNonempty)

abbrev freezeGeo : Geo (Ω.power C) (i.a : D → C) where
  I := J × G.I
  P := G.P.repeat J
  pos := (G.word i.b).pos
  c := i.color ∘ Prod.fst
  X := HMat.blockDiag (i.mix (fun _ => G.X) (fun r => G.cov 0 (σ r)))
  noise ω := HMat.blockDiag (i.mix (fun c => G.noise (ω c)) (fun _ => 0))
  B := (G.word i.b).B * (QMat.select i.j).adj
  pins := (G.word i.b).pins
  X_color := by
    classical
    refine ⟨?_, fun _ _ => trivial⟩
    intro u v h
    apply congrArg i.color
    by_contra ne
    apply h
    simp [QMat.blockDiag_apply, ne]
  B_color := by
    classical
    refine ⟨?_, fun _ _ => trivial⟩
    intro u d h
    have : u.1 = i.b (i.j d) := by
      by_contra ne
      exact h (by rw [QMat.mul_adj_select_apply, Geo.word_B_apply, ite_eq_right ne])
    simp [this, compat, color]
  noise_nonneg ω := by
    rw [HMat.blockDiag_nonneg_iff]
    intro j
    obtain ⟨c|r,rfl⟩ := i.e.surjective j
    · rw [mix_inl]; exact G.noise_nonneg _
    · rw [mix_inr]
  noise_cont u v := by
    classical
    simp only [HMat.mat_blockDiag, QMat.blockDiag_apply]
    by_cases h : u.1 = v.1
    · simp only [ite_eq_left h]
      obtain ⟨c|r, he⟩ := i.e.surjective u.1
      · simp only [← he, mix_inl]
        exact (G.noise_cont ..).comp (continuous_apply c)
      · simp only [← he, mix_inr]
        exact continuous_const
    · simp only [ite_eq_right h]; exact continuous_const
  legal := by
    apply Pins.Legal.repeat
    intro j
    obtain ⟨c|r,rfl⟩ := i.e.surjective j
    · rw [mix_inl]; exact G.legal
    · rw [mix_inr]; exact G.cov_legal G.zero_mem_dom _

def geoExt : (G.word i.a).Ext (i.freezeGeo G σ) where
  pe := G.P.repeatEmb i.left
  free := G.free_repeatEmb i.left
  color := by
    funext u
    exact i.mix_inl ..
  X_eq := by
    classical
    apply HMat.ext_apply
    rintro ⟨c,u⟩ ⟨c',u'⟩
    simp [freezeGeo, QMat.blockDiag_apply, left_apply]
  B_eq := by
    classical
    apply QMat.ext
    rintro ⟨c,u⟩ d
    rw [QMat.select_mul_apply]
    simp [freezeGeo, QMat.blockDiag_apply, compat, left_apply]
  noise_eq ω := i.blockDiag_mix_left _

theorem freeze_cov (ω : C → Ω) :
    (i.freezeGeo G σ).cov 0 ω = (G.word i.b).cov 0 (i.mix ω σ) := by
  simp only [Geo.cov, Geo.base_zero, freezeGeo, ← HMat.blockDiag_add]
  apply congrArg HMat.blockDiag
  funext j
  obtain ⟨c|r,rfl⟩ := i.e.surjective j
  · simp
  · simp

end Face
end Spectator

end

/-!
## Frozen spectator as a stage extension

Dynamic values (degree and rank) conditional on frozen samples
are values of an actual Stage extension. The spectator rank
passes into the normalization.
-/
section

open Sheet MeasureTheory

variable {C R J D E : Type} [Fintype C] [Fintype R] [Fintype J]
  {s : Kit} {Ω : Samples}

section
variable (p : Prog s Ω)

theorem Prog.rk_letterCf (Z : s.N.Ob) :
    (p.Cf.letter C Z).rk = p.wt C * Z.rk := by
  rw [Ob.letter, s.rk_mul, Finset.map_ten' Ob.rk s.rk_one s.rk_mul, Finset.ten_eq_prod]
  simp [p.wt_eq, Nat.card_eq_fintype_card]

end

namespace Spectator.Face
variable (i : Face C R J D E)

theorem spread {w z v : ℝ} {f : (J → Ω) → ℝ} {g : (R → Ω) → ℝ}
    (hw : 0 < w) (hf : Spread (Ω.power J) w v f)
    (hg : ∀ σ, g σ = (∫ ω, f (i.mix ω σ) ∂(Ω.power C).μ) / (w * z)) :
    Spread (Ω.power R) z⁻¹ v g := by
  let m := (MeasurableEquiv.sumPiEquivProdPi (fun _ : C ⊕ R => Ω.carrier)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Ω.carrier) i.e)
  have hm : MeasurePreserving m ((Ω.power C).μ.prod (Ω.power R).μ) (Ω.power J).μ :=
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => Ω.μ)).trans
      (measurePreserving_piCongrLeft (fun _ => Ω.μ) i.e)
  have mx (ω σ) : i.mix ω σ = m (ω,σ) := by
    funext j
    obtain ⟨x,rfl⟩ := i.e.surjective j
    change _ = Equiv.piCongrLeft (fun _ => Ω.carrier) i.e _ (i.e x)
    rw [Equiv.piCongrLeft_apply_apply]
    cases x with
    | inl => exact i.mix_inl ..
    | inr => exact i.mix_inr ..
  have hi := (hm.integrable_comp hf.integrable.aestronglyMeasurable).mpr hf.integrable
  simp only [mx] at hg
  rw [funext hg]
  refine ⟨hi.integral_prod_right.div_const _, ?_⟩
  rw [integral_div, ← integral_prod_symm (fun x => f (m x)) hi, hm.integral_comp', ← hf.eq,
    ← div_div, mul_div_cancel_right₀ _ hw.ne', div_eq_mul_inv]

variable [Nonempty C] [Fintype D] [Fintype E] (p : Prog s Ω)
  (Y : s.N.Ob) {Z : s.N.Ob} (hz : 0 < Z.rk)

/-- Frozen: same syntax as combined, but a stage on the left side. -/
abbrev freeze (σ : R → Ω) : Stage s (Ω.power C) (i.a : D → C) :=
  ⟨i.freezeGeo p.geo σ,
    p.Cf.letter J (Y * Z),
    p.wt J * Z.rk,
    mul_pos (p.wt_pos _) hz⟩

def extend (σ : R → Ω) : (p.stage i.a Y).Ext (i.freeze p Y hz σ) where
  geo := i.geoExt p.geo σ
  amp := {
    W := p.Cf.letter R Z
    f := (p.Cf.peel i.e Y Z).inv
    f_on := by
      change _ :ₒ p.Cf.letter C Y * _ ⟶ p.Cf.letter J (Y * Z)
      wt
    f_iso := by wt
    r_eq := by
      change p.wt J * Z.rk = p.wt C * (p.Cf.letter R Z).rk
      rw [p.rk_letterCf, p.wt_eq, p.wt_eq, p.wt_eq, ← mul_assoc, ← pow_add,
        ← Nat.card_congr i.e, Nat.card_sum]
  }

theorem lift_eq (σ : R → Ω) (T : p.Tpl C Y) :
    (i.extend p Y hz σ).lift T = p.peel i.e Z T := rfl

theorem spread_ρ [s.PPLL] (U : p.Tpl J (Y * Z)) :
    Spread (Ω.power R) Z.rk⁻¹ ((p.stage i.b (Y * Z)).ρ 0 U)
      (fun σ => (i.freeze p Y hz σ).ρ 0 U) := by
  apply i.spread (p.wt_pos J)
    ((p.stage i.b (Y * Z)).spread_ρ (Geo.zero_mem_dom _) U)
  intro σ
  have e : (i.freeze p Y hz σ).cov 0 =
      (fun ω => (p.stage i.b (Y * Z)).cov 0 (i.mix ω σ)) :=
    funext (i.freeze_cov p.geo σ)
  rw [Stage.ρ, Stage.avg, e]

theorem spread_h [s.CostLimit] (x : QCol D) (U : p.Tpl J (Y * Z)) :
    Spread (Ω.power R) Z.rk⁻¹ ((p.stage i.b (Y * Z)).h 0 ((QMat.select i.j).adj * x) U)
      (fun σ => (i.freeze p Y hz σ).h 0 x U) := by
  apply i.spread (p.wt_pos J)
    ((p.stage i.b (Y * Z)).spread_h (Geo.zero_mem_dom _) _ U)
  intro σ
  have e : (i.freeze p Y hz σ).cov 0 =
      (fun ω => (p.stage i.b (Y * Z)).cov 0 (i.mix ω σ)) :=
    funext (i.freeze_cov p.geo σ)
  rw [Stage.h, Stage.avg, e, ← QMat.mul_assoc]

end Spectator.Face

end

/-!
## Spectator: pressure via stage objective

At each stage or extension thereof, objective on a template
is literally the objective on its evaluation, and pressure is
obtained by testing only such templates.
-/
section

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {s : Kit} {Ω : Samples} {C D : Type} {a : D → C}
  {ι F : Type} [Fintype ι] [Fintype F]

/-- Vertical objective as an intrinsic formula at a stage,
given a factorization of the semidefinite test. -/
def Stage.vObj (S : Stage s Ω a) (x : F → QCol D) (p : Pens ι S.Tpl) (t : ℝ) (U : S.Tpl) : ℝ :=
  (∑ k, S.h 0 (x k) U) + t * S.ρ 0 U -
    ∑ i, p.w i * (S.ρ 0 U - S.ρ 0 (U ⊓ p.tgt i))

namespace Run.Law
open scoped RealInnerProductSpace

variable [s.Recovery] [Finite D] [Finite C] [Nonempty D]
  {G : Sheet} [G.Length] [G.Complete]
  {r : Run s Ω a G.Cut} {R : Reading D G.Cut} {host : G.Cut}
  (hr : r.Law R host)
  (x : F → QCol D)
include hr

theorem vsector : (R.v (∑ k, (x k).cov)).Weak :=
  (Kit.Recovery.out hr).weak_v_sum Finset.univ x

theorem pObj_eval_le (p : Pens ι G.Cut) (t : ℝ) (i) (U) :
    (R.v (∑ k, (x k).cov)).pObj p t (r.eval i U) ≤
      (R.v (∑ k, (x k).cov)).P p t :=
  (hr.vsector x).feasible.pObj_le_P _ _ ((Kit.Recovery.out hr).ok i U)

theorem P_le_of_eval {p : Pens ι G.Cut} {t c : ℝ}
    (h : ∀ i U, (R.v (∑ k, (x k).cov)).pObj p t (r.eval i U) ≤ c) :
    (R.v (∑ k, (x k).cov)).P p t ≤ c := by
  refine (hr.vsector x).feasible.P_le_iff.mpr fun A ha => ?_
  obtain ⟨i, U, _, -, hl, -, hq⟩ := (Kit.Recovery.out hr).recover ha
  have hc : Continuous p.loss := Pens.continuous_loss continuous_const continuous_id
  exact le_of_tendsto
    (((hq.inner tendsto_const_nhds).add (hl.len.const_mul t)).sub
      ((hc.tendsto A).comp hl)) (Eventually.of_forall fun _ => h _ _)

variable [s.Law] [s.CostLimit] {S : Stage s Ω a}

theorem vObj {f : S.Tpl → G.Cut} (hf : r.Contains S f)
    (p : Pens ι S.Tpl) (t : ℝ) (U : S.Tpl) :
    S.vObj x p t U =
    (R.v (∑ k, (x k).cov)).pObj (p.map f) t (f U) := by
  have de : (R.v (∑ k, (x k).cov)).deg (f U) = ∑ k, S.h 0 (x k) U := by
    obtain ⟨i,e,he⟩ := hf
    have hr' := Kit.Recovery.out hr
    rw [← he, hr'.vdeg_sum _ _ (hr'.ok ..)]
    exact Finset.sum_congr rfl fun k _ =>
      (hr'.deg ..).trans (e.h_lift (Geo.zero_mem_dom _) _ _)
  rw [Stage.vObj, Deg.pObj, de, Pens.loss]
  simp only [Pens.map, Function.comp_apply, ← hf.inf hr, hf.rank hr]

theorem vObj_extend (i : r.Idx) (e : (r.stage i).Ext S)
    (p : Pens ι (r.stage i).Tpl) (t : ℝ) (U : S.Tpl) :
    S.vObj x (p.map e.lift) t U ≤
      (R.v (∑ k, (x k).cov)).P (p.map (r.eval i)) t ∧
    ∀ T, e.lift T = U → S.vObj x (p.map e.lift) t U =
      (R.v (∑ k, (x k).cov)).pObj (p.map (r.eval i)) t (r.eval i T) := by
  obtain ⟨f,hf,he⟩ := hr.extend i e
  have hp : (p.map e.lift).map f = p.map (r.eval i) := by
    ext k : 2
    · rfl
    · exact he _
  rw [hr.vObj x hf, hp]
  constructor
  · obtain ⟨j,T,hT⟩ := hf.realized U
    rw [← hT]
    exact hr.pObj_eval_le ..
  · intro T h
    rw [← h, he]

end Run.Law

end

/-!
## Vertical pressure comparison at a stage

At one program, for penalties realized there, compare final
vertical objectives for left and joint readings.

* At an arbitrary joint template: objective ≤ left pressure
  times spectator rank.
* At a joint template obtained from a left template: objective
  equals left objective times spectator rank.

Both follow by conditioning the stage objective on spectator
samples, thus freezing the spectator into the geometry.
-/
section

open Sheet Spectator

variable {s : Kit} [s.Law] [s.CostLimit] {Ω : Samples}
  {C R J D E : Type} [Fintype C] [Fintype R] [Fintype J] [Fintype D] [Fintype E]
  [Nonempty C] {F ι : Type} [Fintype F] [Fintype ι]

theorem Spectator.Face.spread_vObj (f : Face C R J D E) (g : Prog s Ω)
    (Y : s.N.Ob) {Z : s.N.Ob} (hz : 0 < Z.rk)
    (x : F → QCol D) (p : Pens ι (g.Tpl J (Y * Z))) (t : ℝ) (U) :
    Spread (Ω.power R) Z.rk⁻¹
      ((g.stage f.b (Y * Z)).vObj (fun k => (QMat.select f.j).adj * x k) p t U)
      (fun σ => (f.freeze g Y hz σ).vObj x p t U) := by
  have hρ := f.spread_ρ g Y hz
  unfold Stage.vObj
  exact ((Spread.sum _ (fun k _ => f.spread_h g Y hz (x k) U)).add
    ((hρ U).const_mul t)).sub
    (Spread.sum _ fun i _ => ((hρ U).sub (hρ (U ⊓ p.tgt i))).const_mul (p.w i))

namespace Portfolio.Record.StageLaw
variable [s.Recovery]
  {I : Type 1} [Preorder I]
  {G : Sheet} [G.Length] [G.Complete] [G.Tensor] [G.Rectangle]
  {Φ : s.N.Map G} [Φ.Sym] [Φ.PP]
  {d : Portfolio s Ω I} {r : d.Record Φ} {S : Slots Φ}
  (hr : r.StageLaw S)
  [Nonempty J] [Nonempty D] [Nonempty E]
  (f : Face C R J D E)
  (y z : Φ.Link) (x : F → QCol D)

include hr
set_option quotPrecheck false
local notation "L" => (S.read f.a y).v (∑ k, (x k).cov)
local notation "Q" => (S.read f.b (y * z)).v (∑ k, ((QMat.select f.j).adj * x k).cov)
local notation "cyl" => S.cylinder f.e y z
local notation "prior" => r.run f.a y
local notation "joint" => r.run f.b (y * z)

theorem spectator_pObj (hz : 0 < z.src.rk) (i : I)
    (p : Pens ι ((d.prog i).Tpl C y.src)) (t : ℝ)
    (U : (d.prog i).Tpl J (y.src * z.src)) :
    let q := p.map ((prior).eval i)
    let a := (Q).pObj (q.map cyl) t ((joint).eval i U)
    a ≤ (L).P q t * z.src.rk ∧
    ∀ T, (d.prog i).peel f.e z.src T = U →
      a = (L).pObj q t ((prior).eval i T) * z.src.rk := by
  intro q a
  let pp := p.map ((d.prog i).peel f.e z.src)
  have eq : pp.map ((joint).eval i) = q.map cyl := by
    ext k : 2
    · rfl
    · exact (hr.natural i).peel f.e y z _
  have ha : ((d.prog i).stage f.b (y.src * z.src)).vObj
      (fun k => (QMat.select f.j).adj * x k) pp t U = a := by
    unfold a
    rw [← eq]
    exact (hr.law ..).vObj _ ((joint).contains_eval i) pp t U
  have sa := f.spread_vObj (d.prog i) y.src hz x pp t U
  rw [ha] at sa
  have sc (c : ℝ) :
      Spread (Ω.power R) z.src.rk⁻¹ (c * z.src.rk) (fun _ => c) := by
    simpa [mul_assoc, hz.ne'] using
      (Spread.const (Ω := Ω.power R) (r := z.src.rk⁻¹) (c * z.src.rk))
  have step (σ : R → Ω) := (hr.law f.a y).vObj_extend x i
    (f.extend (d.prog i) y.src hz σ) p t U
  exact ⟨Spread.le (inv_pos.mpr hz) sa (sc _) (fun σ => (step σ).1),
    fun T h => Spread.congr (inv_pos.mpr hz) sa (sc _) (fun σ => (step σ).2 T h)⟩

/-!
## Conclusion by objective density

Start with penalties at some stage. Any evaluation in either word
can be taken at some common later stage with the penalties.
Testing evaluations on either side thus gives the pressure identity.
Then use density for visible targets.
-/

variable [IsDirectedOrder I]

theorem pstep (hz : 0 < z.src.rk) {i : I}
    (p : Pens ι ((d.prog i).Tpl C y.src)) (t : ℝ) :
    let q := p.map ((prior).eval i)
    (Q).P (q.map cyl) t = (L).P q t * z.src.rk := by
  intro q
  have promote {k} (hik : i ≤ k) :
      ∃ w : Pens ι ((d.prog k).Tpl C y.src), w.map ((prior).eval k) = q := by
    refine ⟨p.map (d.step hik).lift, ?_⟩
    ext l : 2
    · rfl
    · exact hr.lift hik y _
  apply le_antisymm
  · apply (hr.law f.b (y*z)).P_le_of_eval
    intro j U
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    obtain ⟨w,hw⟩ := promote hik
    have hx := (hr.spectator_pObj f y z x hz k w t ((d.step hjk).lift U)).1
    have hu : (joint).eval k ((d.step hjk).lift U) = (joint).eval j U :=
      hr.lift hjk _ _
    rw [← hu, ← hw]
    exact hx
  · rw [← le_div_iff₀ hz]
    apply (hr.law f.a y).P_le_of_eval
    intro j T
    rw [le_div_iff₀ hz]
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    obtain ⟨w,hw⟩ := promote hik
    have hx := (hr.spectator_pObj f y z x hz k w t _).2 ((d.step hjk).lift T) rfl
    have ht : (prior).eval k ((d.step hjk).lift T) = (prior).eval j T :=
      hr.lift hjk _ _
    rw [hw, ht] at hx
    rw [← hx]
    exact (hr.law ..).pObj_eval_le ..

open OAI.NumberTheory.HeckeWeil.AR

omit [s.CostLimit] [s.Recovery] [IsDirectedOrder I] [G.Complete] in
theorem host_rank :
    (S.host C y).rk = y.src.rk := by
  let a := Function.Embedding.refl C
  have h := hr.law a y
  obtain ⟨i⟩ := h.nonempty
  change len (S.host C y).full = _
  rw [← h.top i, h.rank, Stage.ρ_top _ (Geo.zero_mem_dom _)]
  change (((d.prog i).Cf.letter C y.src).rk / (d.prog i).wt C) = _
  rw [Prog.rk_letterCf, mul_div_cancel_left₀ _ ((d.prog i).wt_pos C).ne']

variable [G.ProductLength] [Nonempty R]

open Filter

theorem stable {p : Pens ι G.Cut} (hp : ∀ i, S.Vis C y (p.tgt i)) (t : ℝ) :
    (Q).P (p.map cyl) t = (L).P p t * (S.host R z).rk := by
  rw [hr.host_rank]
  have hL := hr.law f.a y
  have hJ := hr.law f.b (y * z)
  have w : (Q).Weak := hJ.vsector _
  rcases z.src.rk_nonneg.eq_or_lt with hz|hz
  · rw [← hz, mul_zero]
    have hempty : (S.host J (y*z)).full = ⊥ := by
      rw [← Ob.rk_eq_zero, hr.host_rank]
      change (y.src * z.src).rk = 0
      rw [s.rk_mul, ← hz, mul_zero]
    refine le_antisymm (w.feasible.P_le_iff.mpr fun U hu => ?_) (w.feasible.P_nonneg w.toLaw _ _)
    rw [le_bot_iff.mp ((hJ.ok_le hu).trans_eq hempty), w.pObj_bot]
  · have hc : Continuous cyl :=
      (Arr.continuous_comap _).comp (continuous_id.mul continuous_const)
    have hm : Continuous (fun p : Pens ι G.Cut => p.map cyl) :=
      Pens.continuous_map continuous_id (hc.comp continuous_snd)
    obtain ⟨k,u,-,hu⟩ := hL.approx_pens hp
    exact tendsto_nhds_unique_of_eventuallyEq
      (w.feasible.tendsto_P ((hm.tendsto p).comp hu) tendsto_const_nhds)
      (((hL.vsector x).feasible.tendsto_P hu tendsto_const_nhds).mul_const _)
      (.of_forall fun n => hr.pstep f y z x hz (u n) t)

end Portfolio.Record.StageLaw

public theorem Spectator.service : SpectatorService where
  stable := fun hr => fun z e a b j => fun compat h _ hp t => by
    obtain ⟨x, rfl⟩ := HMat.exists_sum_cov_fintype h
    rw [HMat.sum_push]
    simp only [← QMat.cov_mul]
    exact hr.stable ⟨e,a,b,j,compat⟩ _ z x hp t

end

end OAI.NumberTheory.BSD.RADCOM.C10
