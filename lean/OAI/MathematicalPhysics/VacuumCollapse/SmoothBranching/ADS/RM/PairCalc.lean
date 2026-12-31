module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsTimeLap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm

/-!
# The paired calculus

First part: algebra of errors in the paired calculus. With the symmetry
results (`Pair.Symmetry`) this provides `SeamAPI`.

Second part: principal symbols and lowering, providing `PairAPI`.

### Algebra

`OppErr` is an opposite-side error and `SeamErr` quantifies matching of
smooth completions. See Rough.Defs and Rough.Fields. Here we prove algebra
properties including the two-sided ideal properties with order tracking.

For `SeamErr` the key is trading the side of a factor of z by paying
a commutator. This lets us right multiply also by z (and gain a formal
order), take adjoints, and then left multiply. Probing by tangent fields
works since the differentiated z is still a multiple of z.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped ComplexConjugate

open MeasureTheory in
public theorem cylVol_ae_z_ne [Period] : ∀ᵐ q ∂cylVol, ESU.z q ≠ 0 := by
  have h : ∀ᵐ q ∂volESU, ESU.z q ≠ 0 := by
    simpa only [ae_iff, not_not, ne_eq] using SlabLaw.vol_wall
  exact h.filter_mono (ae_mono cylVol_le)

section Algebra
open scoped FilterAll
attribute [local instance] SeamFloorAPI.powers SeamFloorAPI.commute SeamFloorAPI.crossing
open scoped Matrix Matrix.Norms.Elementwise
open MeasureTheory
sb_fix_matrix

section
variable [HPeriod] [RoughAPI]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b c : Budget} {A B : Hy ℝ} {m n : ℝ} {X : Hy (COp I J)}

/-! ## Seam errors -/

namespace SeamErr

theorem someOrderCore (h : SeamErr b A m @X) : ∃ n, Smooth b A n X := by
  induction h with
  | remainder h => exact ⟨_, h⟩
  | mul _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n, by simpa using (Smooth.wallOp (b := b)).mul h⟩
  | add _ _ ih ik =>
    obtain ⟨m, h⟩ := ih
    obtain ⟨n, k⟩ := ik
    exact ⟨max m n, (h.order (le_max_left ..)).add (k.order (le_max_right ..))⟩
  | congr _ e ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, h.congr e⟩

theorem readyCore (h : SeamErr b A m @X) : Ready Full Full X := h.someOrderCore.choose_spec.ready

theorem adjustCore (h : SeamErr b A m @X) (hA : A ≲[b] B) (hm : m ≤ n) : SeamErr b B n X := by
  induction h generalizing n with
  | remainder h => exact .remainder (h.adjust hA hm)
  | mul _ ih => exact .mul (ih (by gcongr))
  | add _ _ h k => exact .add (h hm) (k hm)
  | congr _ e h => exact (h hm).congr e

theorem budgetCore (h : SeamErr b A m @X) (hb : b ≤ c) : SeamErr c A m X := by
  induction h with
  | remainder h => exact .remainder (h.mono_budget hb)
  | mul _ ih => exact .mul ih
  | add _ _ h k => exact .add h k
  | congr _ e h => exact h.congr e

theorem smulCore (h : SeamErr b A m @X) (d : Hy ℂ) : SeamErr b (‖d‖ * A) m (d • X) := by
  induction h with
  | remainder h => exact .remainder (h.smul d)
  | mul _ ih => simp only [← MatOp.mul_smul]; exact .mul ih
  | add _ _ h k => simp only [smul_add]; exact .add h k
  | congr _ e h => exact h.congr (e.mono (fun he => congrArg (d • ·) he))

theorem negCore (h : SeamErr b A m @X) : SeamErr b A m (-X) := by simpa using h.smulCore (-1)

-- Right ideal.

theorem rightCore {Z : Hy (COp K I)} (h : SeamErr b A m @X) (hz : Smooth b B n Z) :
    SeamErr b (A * B) (m + n) (X ⊚ Z) := by
  induction h with
  | remainder h => exact .remainder (h.mul hz)
  | mul h ih =>
    refine (SeamErr.mul ?_).congr
      (filter_all _ => (¡((Smooth.wallOp (b := b)).ready.mul_assoc h.readyCore hz.ready)).symm)
    rw [add_right_comm]
    exact ih
  | add _ _ h k => simp only [MatOp.add_mul]; exact .add h k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg (· ⊚ Z) he)

-- Right wall factor buys one.

theorem wallCore (h : SeamErr b A m @X) : SeamErr b A (m - 1) (X ⊚ wallOp) := by
  induction h with
  | remainder h =>
    refine ((SeamErr.mul (.remainder (h.order ?_))).add (.remainder h.comm_wallOp.neg)).congr ?_
    · simp
    · apply Ev.of_forall; simp
  | mul h ih =>
    have e := (Smooth.wallOp (b := b)).ready.mul_assoc h.readyCore (Smooth.wallOp (b := b)).ready
    refine (SeamErr.mul ?_).congr (e.mono fun h => h.symm)
    simpa using ih
  | add _ _ h k => simp only [MatOp.add_mul]; exact .add h k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg (· ⊚ wallOp) he)

theorem dagCore (h : SeamErr b A m @X) : SeamErr b A m X† := by
  induction h with
  | remainder h => exact .remainder h.dag
  | mul _ ih =>
    have e := ih.wallCore
    rw [add_sub_cancel_right] at e
    apply e.congr
    apply Ev.of_forall
    intro
    rw [MatOp.dag_mul, wallOp, dag_scalarOp]
    simp
  | add _ _ h k => simp only [MatOp.dag_add]; exact .add h k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg MatOp.dag he)

theorem leftCore {Z : Hy (COp J K)} (h : SeamErr b A m @X) (hz : Smooth b B n Z) :
    SeamErr b (B * A) (n + m) (Z ⊚ X) := by
  simpa only [mul_comm, add_comm, MatOp.dag_mul, MatOp.dag_dag]
    using (h.dagCore.rightCore hz.dag).dagCore

theorem peel (h : SeamErr b A m @X) :
    ∃ R T : Hy (COp I J), Smooth b A m R ∧ SeamErr b A (m + 1) T ∧
      Ev (X = wallOp ⊚ T + R) := by
  induction h with
  | remainder h => exact ⟨_, 0, h, .remainder .zero, .of_forall (by simp)⟩
  | mul h => exact ⟨0, _, .zero, h, .of_forall (by simp)⟩
  | add _ _ ih ik =>
    obtain ⟨_, _, hr, ht, h⟩ := ih
    obtain ⟨_, _, hr', ht', h'⟩ := ik
    exact ⟨_, _, hr.add hr', ht.add ht', by
      filter_upwards [h, h'] with _ e e'
      rw [MatOp.mul_add, e, e', add_add_add_comm]⟩
  | congr _ e ih =>
    obtain ⟨_, _, hr, ht, h⟩ := ih
    exact ⟨_, _, hr, ht, filter_all _ => (¡e).symm.trans ¡h⟩

theorem splitCore {k : ℕ} (h : SeamErr b A (m - k) X) :
    ∃ R T : Hy (COp I J), Smooth b A (m - 1) R ∧ SeamErr b A m T ∧
      Ev (X = wallOp ^ k ⊚ T + R) := by
  induction k generalizing X with
  | zero => exact ⟨0, X, .zero, by simpa using h, .of_forall (by simp)⟩
  | succ k ih =>
    obtain ⟨_, _, hr, ht, he⟩ := h.peel
    rw [Nat.cast_succ, ← sub_sub, sub_add_cancel] at ht
    obtain ⟨S, _, hs, ht', he'⟩ := ih ht
    have hw := Smooth.wallOp (b := b) (I := J)
    have hrs : Smooth b A (m - 1) (wallOp ⊚ S) := by simpa using hw.mul hs
    refine ⟨_, _, hrs.add (hr.order (by gcongr; simp)), ht', ?_⟩
    filter_upwards [he, he', hw.ready.mul_assoc (hw.pow k).ready ht'.readyCore] with _ e e' ha
    rw [e, e', MatOp.mul_add, MatOp.pow_succ, ha, add_assoc]

theorem powerCore (k : ℕ) : SeamErr (I := I) b 1 (-k : ℝ) (wallOp ^ k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, neg_zero, MatOp.pow_zero]; exact .remainder .one
  | succ k ih =>
    simp only [MatOp.pow_succ]
    apply SeamErr.mul
    simpa using ih

theorem adCore [SeamFloorAPI] {p : Probe} (h : SeamErr b A m @X) (hp : p.Valid true b) :
    SeamErr b A (m - p.gain) (p.ad X) := by
  induction h with
  | remainder h => exact .remainder (h.ad hp.to_false)
  | add _ _ h k => simp only [Probe.ad_add]; exact .add h k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg p.ad he)
  | @mul m X h ih =>
    obtain ⟨f, hf, hg, he⟩ := hp.ad_wallOp (I := J)
    have ht : Smooth b 1 (-p.gain) (scalarOp (I := J) f) := by
      by_cases ha : 0 < p.gain
      · exact Smooth.zero.congr ((hg ha).mono (by intro _ hz; simp [hz]))
      exact hf.smooth_scalarOp.order (neg_nonneg.mpr (le_of_not_gt ha))
    have h₁ := (mul h).leftCore ht
    simp only [one_mul, neg_add_eq_sub] at h₁
    rw [add_sub_right_comm] at ih
    refine (h₁.add (.mul ih)).congr ?_
    have hz := (Smooth.wallOp (b := b) (I := J)).ready
    filter_upwards [p.ad_mul hp.ready_full hp.ready_full hp.ready_full hz h.readyCore,
      he, ht.ready.mul_assoc hz h.readyCore] with _ hmul he ha
    rw [hmul, he, ha]

end SeamErr
end

theorem smul_cost {b : Budget} (d A : Hy ℝ) : ‖(d : ℂ)‖ * A ≲[b] d * A :=
  .of_abs_le (.of_forall (by simp))

public theorem SeamProof.seam [RoughAPI] [SeamFloorAPI] : SeamCore.Seam where
  adjust h := h.adjustCore
  mono h e := h.adjustCore e le_rfl
  order h := h.adjustCore .rfl
  mono_budget h := h.budgetCore
  zero := .remainder .zero
  neg h := h.negCore
  sub h k := by simpa only [sub_eq_add_neg] using h.add k.negCore
  smul h := h.smulCore
  rsmul h d := by simpa using (h.smulCore (Complex.ofReal d)).adjustCore (smul_cost d _) le_rfl
  sum := by
    intro _ _ _ _ _ _ _ _ _ t _ h
    classical
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (SeamErr.remainder Smooth.zero)
    | insert x _ h' ih =>
      simp only [Finset.sum_insert h']
      exact (h x (by simp)).add (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))
  dag h := h.dagCore
  left_mul h := h.leftCore
  right_mul h := h.rightCore
  ad h := h.adCore
  some_order h := h.someOrderCore
  ready h := h.readyCore
  wall_pow k := SeamErr.powerCore k
  split h := h.splitCore

section
variable [HPeriod] [RoughAPI]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b c : Budget} {A B : Hy ℝ} {m n : ℝ} {X : Hy (COp I J)}

/-! ## Opposite errors -/

namespace OppErr

variable {s : Bool} {i j k : Lane}

theorem adjustCore (h : OppErr s b A m i j @X) (hA : A ≲[b] B) (hm : m ≤ n) :
    OppErr s b B n i j X := by
  induction h with
  | remainder h => exact .remainder (h.adjust hA hm)
  | power l hy hz ho hc => exact .power l hy hz (ho.trans (by gcongr)) (hc.trans hA)
  | add _ _ h k => exact h.add k
  | congr _ e h => exact h.congr e

theorem budgetCore (h : OppErr s b A m i j @X) (hb : b ≤ c) : OppErr s c A m i j X := by
  induction h with
  | remainder h => exact .remainder (h.mono_budget hb)
  | power l hy hz ho hc => exact .power l (hy.mono_budget hb) (hz.mono_budget hb) ho (hc.mono hb)
  | add _ _ h k => exact h.add k
  | congr _ e h => exact h.congr e

theorem smulCore (h : OppErr s b A m i j @X) (d : Hy ℂ) :
    OppErr s b (‖d‖ * A) m i j (d • X) := by
  induction h with
  | remainder h => exact .remainder (h.smul d)
  | power l hy hz ho hc =>
    refine (.power l (hy.smul d) hz ho ?_ : OppErr s b (‖d‖ * A) _ _ _ _).congr
      (.of_forall (MatOp.smul_mul ..))
    simp only [mul_assoc]
    exact .mul .rfl hc
  | add _ _ h k => simp only [smul_add]; exact h.add k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg (d • ·) he)

theorem negCore (h : OppErr s b A m i j X) : OppErr s b A m i j (-X) := by
  simpa using h.smulCore (-1)

-- Migration: terms via powers of z already have one temporal endpoint on each factor.

theorem ttCore (h : OppErr s b A m i j @X) (hm : i = .F → j = .F → m ≤ 0) :
    OppErr s b A m .T .T X := by
  induction h with
  | remainder h => exact .remainder (Adic.toTT h hm)
  | power l hy hz ho hc => exact .power l hy.target hz.source ho hc
  | add _ _ h k => exact h.add k
  | congr _ e h => exact h.congr e

variable [SeamFloorAPI]

theorem readyPower (s : Bool) (l : ℕ) :
    Ready (Lane.T.dom (I := I)) Lane.T.dom (RM.sidePower s l) :=
  (rough_sidePower (b := .base) _ _).ready

theorem someOrderCore (h : OppErr s b A m i j @X) : ∃ n, Rough b A n i j X := by
  induction h with
  | remainder h => exact ⟨_, h⟩
  | power l hy hz _ hc =>
    refine ⟨_, (hy.mul ((rough_sidePower (!s) l).mul hz)).mono ?_⟩
    simpa
  | add _ _ ih ik =>
    obtain ⟨m, h⟩ := ih
    obtain ⟨n, k⟩ := ik
    exact ⟨max m n, (h.order (le_max_left ..)).add (k.order (le_max_right ..))⟩
  | congr _ e ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, h.congr e⟩

theorem readyCore (h : OppErr s b A m i j @X) : Ready i.dom j.dom X :=
  h.someOrderCore.choose_spec.ready

theorem dagCore (h : OppErr s b A m i j @X) : OppErr s b A m j i X† := by
  induction h with
  | remainder h => exact .remainder h.dag
  | @power _ _ _ _ _ _ _ _ l hy hz ho hc =>
    refine (power l hz.dag hy.dag (by rwa [add_comm]) (by simpa only [mul_comm] using hc)).congr ?_
    filter_upwards [hz.ready.dag.mul_assoc (readyPower (!s) l) hy.ready.dag] with _ e
    rw [MatOp.dag_mul, MatOp.dag_mul, dag_sidePower, e]
  | add _ _ h k => simp only [MatOp.dag_add]; exact h.add k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg MatOp.dag he)

theorem leftCore {T : Hy (COp J K)} (h : OppErr s b A m i j @X) (ht : Rough b B n j k T) :
    OppErr s b (B * A) (n + m) i k (T ⊚ X) := by
  induction h with
  | remainder h => exact .remainder (ht.mul h)
  | power l hy hz ho hc =>
    refine (power l (ht.mul hy) hz ?_ ?_).congr (ht.ready.mul_assoc hy.ready
      ((readyPower _ _).mul hz.ready))
    · rw [add_assoc, add_assoc]
      gcongr
    · simp only [mul_assoc]
      exact .mul .rfl hc
  | add _ _ h k => simp only [MatOp.mul_add]; exact h.add k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg (T ⊚ ·) he)

theorem rightCore {T : Hy (COp K I)} (h : OppErr s b A m i j X) (ht : Rough b B n k i T) :
    OppErr s b (A * B) (m + n) k j (X ⊚ T) := by
  simpa only [mul_comm, add_comm, MatOp.dag_mul, MatOp.dag_dag]
    using (h.dagCore.leftCore ht.dag).dagCore

theorem adCore (h : OppErr s b A m i j @X) {p : Probe} (hp : p.Valid true b) :
    OppErr s b A (m - p.gain) i j (p.ad X) := by
  induction h with
  | remainder h => exact .remainder (h.ad hp)
  | @power K' _ _ _ _ _ u v l hy hz ho hc =>
    obtain ⟨f, hf, hg, he⟩ := hp.ad_sidePower (I := K') (!s) l
    have ht : Rough b 1 (-p.gain) .T .T (scalarOp (I := K') f) := by
      by_cases ha : 0 < p.gain
      · exact Rough.zero.congr ((hg ha).mono (by intro _ hz; simp [hz]))
      exact hf.rough_scalarOp.order (neg_nonneg.mpr (le_of_not_gt ha))
    have he₁ : Ev (p.ad (RM.sidePower (!s) l) = RM.sidePower (!s) l ⊚ scalarOp (I := K') f) :=
      filter_all _ => ¡he |>.trans (sidePower_comm_scalar _ _ ¡(hf.memLp)).symm
    have ho₁ : u - p.gain + v ≤ m - p.gain + l := by linarith
    have ho₂ : u + (v - p.gain) ≤ m - p.gain + l := by linarith
    have hz' := ht.mul hz
    rw [show -p.gain + v = v - p.gain by abel] at hz'
    simp only [one_mul] at hz'
    refine ((power l (hy.ad hp) hz ho₁ hc).add
      (.power l hy (hz'.add (hz.ad hp)) ho₂ hc)).congr ?_
    have hw := readyPower (I := K') (!s) l
    filter_upwards [p.ad_mul (hp.ready _) (hp.ready _) (hp.ready _) hy.ready (hw.mul hz.ready),
      p.ad_mul (hp.ready _) (hp.ready _) (hp.ready _) hw hz.ready, he₁, hw.mul_assoc ht.ready hz.ready]
      with _ h₁ h₂ e ha
    rw [h₁, h₂, e, ha, ← MatOp.mul_add]
  | add _ _ h k => simp only [Probe.ad_add]; exact h.add k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg p.ad he)

-- The wall crossing gain converts opposite errors to actual lowered order
-- after cutting the output back to the original side.

theorem onSideCore (h : OppErr s b A m i .T @X) : Rough b A m i .T (RM.sidePower s 0 ⊚ X) := by
  induction h with
  | remainder h => simpa using (rough_sidePower s 0).mul h
  | power l hy hz ho hc =>
    refine (((hy.cross s l).mul hz).adjust hc (by linarith)).congr ?_
    filter_upwards [(readyPower s 0).mul_assoc (hy.ready.mul (readyPower (!s) l)) hz.ready,
      hy.ready.mul_assoc (readyPower (!s) l) hz.ready] with _ h₁ h₂
    rw [h₁, h₂]
  | add _ _ h k => simp only [MatOp.mul_add]; exact h.add k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg (RM.sidePower s 0 ⊚ ·) he)

end OppErr
end

public theorem SeamProof.opp [RoughAPI] [SeamFloorAPI] : SeamCore.Opp where
  adjust h := h.adjustCore
  mono h e := h.adjustCore e le_rfl
  order h := h.adjustCore .rfl
  mono_budget h := h.budgetCore
  zero := .remainder .zero
  neg h := h.negCore
  sub h k := by simpa only [sub_eq_add_neg] using h.add k.negCore
  smul h := h.smulCore
  rsmul h d := by simpa using (h.smulCore (Complex.ofReal d)).adjustCore (smul_cost d _) le_rfl
  sum := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ t _ h
    classical
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (OppErr.remainder Rough.zero)
    | insert x _ h' ih =>
      simp only [Finset.sum_insert h']
      exact (h x (by simp)).add (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))
  dag h := h.dagCore
  left_mul h := h.leftCore
  right_mul h := h.rightCore
  ad h := h.adCore
  some_order h := h.someOrderCore
  ready h := h.readyCore
  on_side h := h.onSideCore
  toTT h := h.ttCore
  sidePower := by
    intro _ I _ b s k
    have hi : Rough (I := I) b 1 0 .T .T 1 := .one
    simpa only [MatOp.one_mul, MatOp.mul_one] using
      OppErr.power (s := s) (A := 1) (m := -k) k hi hi (by simp)
        (by simp only [one_mul]; exact .rfl)

section
variable [HPeriod] [RoughAPI]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b c : Budget} {A B : Hy ℝ} {m n : ℝ} {X : Hy (COp I J)}

/-! ## Paired completions -/

variable {Y : Hy (Bool → COp I J)} {k l : ℕ} {i j g : Lane}
  {X' : Hy (COp I J)} {Y' : Hy (Bool → COp I J)}
  {T : Hy (COp J K)} {Z : Hy (Bool → COp J K)}
  {D : Hy (COp I I)} {F : Hy (Bool → COp I I)}

private theorem resolvent_eq {G : Hy (COp I I)}
    (hd : Rough b A 0 i i D) (hg : Rough b A 0 i i G) (hA : A ≺[b] 1) :
    Ev (D.neumann ⊚ (D - G) ⊚ G.neumann = D.neumann - G.neumann) := by
  have h := (hd.neumann hA).ready.mul_assoc
    ((Ready.one (Lane.dom.testDom _)).sub hd.ready) (hg.neumann hA).ready
  filter_upwards [h, hd.shift.neumann_mul hA, hg.shift.mul_neumann hA] with _ ha hd hg
  rw [show D - G = (1 - G) - (1 - D) by abel, MatOp.sub_mul, MatOp.mul_sub, ← ha, hd, hg,
    MatOp.one_mul, MatOp.mul_one]

namespace Paired

theorem errorCore (h : Rough b A (m - k) i j X) : Paired b A m i j k X 0 where
  rough := h.order (by simp)
  rough_side _ := .zero
  smooth _ := .zero
  opposite _ := by simpa using (OppErr.remainder h)

theorem adjustCore (h : Paired b A m i j k X Y)
    (hA : A ≲[b] B) (hm : m ≤ n) (hk : m - k ≤ n - l) :
    Paired b B n i j l X Y where
  rough := h.rough.adjust hA hm
  rough_side s := (h.rough_side s).adjust hA hm
  smooth s := (h.smooth s).adjust hA hm
  opposite s := (h.opposite s).adjustCore hA hk

theorem budgetCore (h : Paired b A m i j k X Y) (hb : b ≤ c) : Paired c A m i j k X Y where
  rough := h.rough.mono_budget hb
  rough_side s := (h.rough_side s).mono_budget hb
  smooth s := (h.smooth s).mono_budget hb
  opposite s := (h.opposite s).budgetCore hb

theorem congrCore (h : Paired b A m i j k X Y) (hx : Ev (X = X')) (hy : ∀ s, Ev (Y s = Y' s)) :
    Paired b A m i j k X' Y' where
  rough := h.rough.congr hx
  rough_side s := (h.rough_side s).congr (hy s)
  smooth s := (h.smooth s).congr (hy s)
  opposite s := (h.opposite s).congr (filter_all _ => congrArg₂ (· - ·) ¡hx ¡(hy s))

-- Basic homogeneous case: identical completions.

theorem sameCore (hx : Rough b A m i j X) (hs : Smooth b A m X) :
    Paired b A m i j k X (fun _ => X) where
  rough := hx
  rough_side _ := hx
  smooth _ := hs
  opposite _ := by simp only [sub_self]; exact .remainder .zero

theorem addCore (h : Paired b A m i j k X Y) (h' : Paired b A m i j k X' Y') :
    Paired b A m i j k (X + X') (fun s => Y s + Y' s) where
  rough := h.rough.add h'.rough
  rough_side s := (h.rough_side s).add (h'.rough_side s)
  smooth s := (h.smooth s).add (h'.smooth s)
  opposite s := ((h.opposite s).add (h'.opposite s)).congr (.of_forall (by intro; abel))

theorem smulCore (h : Paired b A m i j k X Y) (d : Hy ℂ) :
    Paired b (‖d‖ * A) m i j k (d • X) (fun s => d • Y s) where
  rough := h.rough.smul d
  rough_side s := (h.rough_side s).smul d
  smooth s := (h.smooth s).smul d
  opposite s := by simpa only [smul_sub] using (h.opposite s).smulCore d

theorem negCore (h : Paired b A m i j k X Y) :
    Paired b A m i j k (-X) (fun s => -(Y s)) := by
  simpa using h.smulCore (-1)

theorem ttCore (h : Paired b A m i j k X Y) (hm : i = .F → j = .F → m ≤ 0) :
    Paired b A m .T .T k X Y where
  rough := Adic.toTT h.rough hm
  rough_side s := Adic.toTT (h.rough_side s) hm
  smooth := h.smooth
  opposite s := (h.opposite s).ttCore (fun x y => sub_nonpos.mpr ((hm x y).trans (by positivity)))

variable [SeamFloorAPI]

theorem dagCore (h : Paired b A m i j k X Y) : Paired b A m j i k X† (fun s => (Y s)†) where
  rough := h.rough.dag
  rough_side s := (h.rough_side s).dag
  smooth s := (h.smooth s).dag
  opposite s := by simpa only [MatOp.dag_sub] using (h.opposite s).dagCore

theorem mulCore (ht : Paired b B n j g k T Z) (h : Paired b A m i j k X Y) :
    Paired b (B * A) (n + m) i g k (T ⊚ X) (fun s => Z s ⊚ Y s) where
  rough := ht.rough.mul h.rough
  rough_side s := (ht.rough_side s).mul (h.rough_side s)
  smooth s := (ht.smooth s).mul (h.smooth s)
  opposite s := by
    have hl := (ht.opposite s).rightCore h.rough
    have hr := (h.opposite s).leftCore (ht.rough_side s)
    rw [sub_add_eq_add_sub] at hl
    rw [← add_sub_assoc] at hr
    exact (hl.add hr).congr (.of_forall (by intro; rw [MatOp.sub_mul, MatOp.mul_sub]; abel))

theorem adCore (h : Paired b A m i j k X Y) {p : Probe} (hp : p.Valid true b) :
    Paired b A (m - p.gain) i j k (p.ad X) (fun s => p.ad (Y s)) where
  rough := h.rough.ad hp
  rough_side s := (h.rough_side s).ad hp
  smooth s := (h.smooth s).ad hp.to_false
  opposite s := by
    rw [sub_right_comm]
    simpa only [Probe.ad_sub] using (h.opposite s).adCore hp

theorem neumannCore (h : Paired b A 0 i i k D F) (hA : A ≺[b] 1) :
    Paired b 1 0 i i k D.neumann (fun s => (F s).neumann) where
  rough := h.rough.neumann hA
  rough_side s := (h.rough_side s).neumann hA
  smooth s := (h.smooth s).neumann hA
  opposite s := by
    have hf := ((h.opposite s).rightCore ((h.rough_side s).neumann hA)).leftCore (h.rough.neumann hA)
    simp only [add_zero, zero_add, mul_one, one_mul] at hf
    exact (hf.congr (resolvent_eq h.rough (h.rough_side s) hA)).adjustCore hA.bound le_rfl

end Paired

namespace Sewn

theorem errorCore (h : Rough b A (m - k) i j X) : Sewn b A m i j k X 0 where
  toPaired := Paired.errorCore h
  seam := by simp only [Pi.zero_apply, sub_self]; exact .remainder .zero

theorem adjustCore (h : Sewn b A m i j k X Y)
    (hA : A ≲[b] B) (hm : m ≤ n) (hk : m - k ≤ n - l) :
    Sewn b B n i j l X Y where
  toPaired := h.toPaired.adjustCore hA hm hk
  seam := h.seam.adjustCore hA hk

theorem budgetCore (h : Sewn b A m i j k X Y) (hb : b ≤ c) : Sewn c A m i j k X Y where
  toPaired := h.toPaired.budgetCore hb
  seam := h.seam.budgetCore hb

theorem congrCore (h : Sewn b A m i j k X Y) (hx : Ev (X = X')) (hy : ∀ s, Ev (Y s = Y' s)) :
    Sewn b A m i j k X' Y' where
  toPaired := h.toPaired.congrCore hx hy
  seam := h.seam.congr (filter_all _ => congrArg₂ (· - ·) ¡(hy true) ¡(hy false))

-- Basic homogeneous case: identical completions.

theorem sameCore (hx : Rough b A m i j X) (hs : Smooth b A m X) :
    Sewn b A m i j k X (fun _ => X) where
  toPaired := Paired.sameCore hx hs
  seam := by simp only [sub_self]; exact .remainder .zero

theorem addCore (h : Sewn b A m i j k X Y) (h' : Sewn b A m i j k X' Y') :
    Sewn b A m i j k (X + X') (fun s => Y s + Y' s) where
  toPaired := h.toPaired.addCore h'.toPaired
  seam := (h.seam.add h'.seam).congr (.of_forall (by intro; abel))

theorem smulCore (h : Sewn b A m i j k X Y) (d : Hy ℂ) :
    Sewn b (‖d‖ * A) m i j k (d • X) (fun s => d • Y s) where
  toPaired := h.toPaired.smulCore d
  seam := by simpa only [smul_sub] using h.seam.smulCore d

theorem negCore (h : Sewn b A m i j k X Y) :
    Sewn b A m i j k (-X) (fun s => -(Y s)) := by
  simpa using h.smulCore (-1)

theorem ttCore (h : Sewn b A m i j k X Y) (hm : i = .F → j = .F → m ≤ 0) :
    Sewn b A m .T .T k X Y where
  toPaired := h.toPaired.ttCore hm
  seam := h.seam

variable [SeamFloorAPI]

theorem dagCore (h : Sewn b A m i j k X Y) : Sewn b A m j i k X† (fun s => (Y s)†) where
  toPaired := h.toPaired.dagCore
  seam := by simpa only [MatOp.dag_sub] using h.seam.dagCore

theorem mulCore (ht : Sewn b B n j g k T Z) (h : Sewn b A m i j k X Y) :
    Sewn b (B * A) (n + m) i g k (T ⊚ X) (fun s => Z s ⊚ Y s) where
  toPaired := ht.toPaired.mulCore h.toPaired
  seam := by
    have hl := ht.seam.rightCore (h.smooth true)
    have hr := h.seam.leftCore (ht.smooth false)
    rw [sub_add_eq_add_sub] at hl
    rw [← add_sub_assoc] at hr
    exact (hl.add hr).congr (.of_forall (by intro; rw [MatOp.sub_mul, MatOp.mul_sub]; abel))

theorem adCore (h : Sewn b A m i j k X Y) {p : Probe} (hp : p.Valid true b) :
    Sewn b A (m - p.gain) i j k (p.ad X) (fun s => p.ad (Y s)) where
  toPaired := h.toPaired.adCore hp
  seam := by
    rw [sub_right_comm]
    simpa only [Probe.ad_sub] using h.seam.adCore hp

theorem neumannCore (h : Sewn b A 0 i i k D F) (hA : A ≺[b] 1) :
    Sewn b 1 0 i i k D.neumann (fun s => (F s).neumann) where
  toPaired := h.toPaired.neumannCore hA
  seam := by
    have hf := (h.seam.rightCore ((h.smooth false).neumann hA)).leftCore
      ((h.smooth true).neumann hA)
    simp only [add_zero, zero_add, mul_one, one_mul] at hf
    exact (hf.congr (resolvent_eq (h.rough_side _) (h.rough_side _) hA)).adjustCore hA.bound le_rfl

end Sewn

end

public theorem SeamProof.paired [RoughAPI] [SeamFloorAPI] : SeamCore.PairedTheory where
  adjust h e k := h.adjustCore e k (by gcongr)
  mono h e := h.adjustCore e le_rfl le_rfl
  order h k := h.adjustCore .rfl k (by gcongr)
  weaken h := h.adjustCore .rfl
  depth h k := h.adjustCore .rfl le_rfl (by gcongr)
  mono_budget h := h.budgetCore
  congr h e g := h.congrCore e (fun s => g.mono fun he => congrFun he s)
  zero := Paired.sameCore .zero .zero
  one := Paired.sameCore .one .one
  add h := h.addCore
  neg h := h.negCore
  sub h k := by simpa only [sub_eq_add_neg] using h.addCore k.negCore
  smul h := h.smulCore
  rsmul h d := by simpa using (h.smulCore (Complex.ofReal d)).adjustCore (smul_cost d _) le_rfl le_rfl
  sum := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ t _ _ h
    classical
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Paired.sameCore .zero .zero
    | insert x _ h' ih =>
      simp only [Finset.sum_insert h']
      exact (h x (by simp)).addCore (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))
  dag h := h.dagCore
  mul h := h.mulCore
  pow h n := by
    induction n with
    | zero =>
      simp only [pow_zero, MatOp.pow_zero, Nat.cast_zero, zero_mul]
      exact Paired.sameCore .one .one
    | succ n ih =>
      simp only [pow_succ', MatOp.pow_succ, Nat.cast_succ]
      rw [add_mul, one_mul, add_comm]
      exact h.mulCore ih
  ad h := h.adCore
  word := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ l h g
    induction l with
    | nil => simpa using h
    | cons p l ih =>
      simp only [adWord_cons, gainWord_cons]
      rw [add_comm, ← sub_sub]
      exact (ih (fun q hq => g q (List.mem_cons_of_mem _ hq))).adCore (g p (by simp))
  neumann h := h.neumannCore
  tt h hm := h.ttCore (fun _ _ => hm)
  source h := h.ttCore (by simp)
  target h := h.ttCore (by simp)
  same h := Paired.sameCore h
  smooth_ff h := Paired.sameCore h.rough h
  smooth_tt h hm := Paired.sameCore (h.tt hm) h
  error h := Paired.errorCore h

public theorem SeamProof.sewn [RoughAPI] [SeamFloorAPI] : SeamCore.SewnTheory where
  adjust h e k := h.adjustCore e k (by gcongr)
  mono h e := h.adjustCore e le_rfl le_rfl
  order h k := h.adjustCore .rfl k (by gcongr)
  weaken h := h.adjustCore .rfl
  depth h k := h.adjustCore .rfl le_rfl (by gcongr)
  mono_budget h := h.budgetCore
  congr h e g := h.congrCore e (fun s => g.mono fun he => congrFun he s)
  zero := Sewn.sameCore .zero .zero
  one := Sewn.sameCore .one .one
  add h := h.addCore
  neg h := h.negCore
  sub h k := by simpa only [sub_eq_add_neg] using h.addCore k.negCore
  smul h := h.smulCore
  rsmul h d := by simpa using (h.smulCore (Complex.ofReal d)).adjustCore (smul_cost d _) le_rfl le_rfl
  sum := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ t _ _ h
    classical
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Sewn.sameCore .zero .zero
    | insert x _ h' ih =>
      simp only [Finset.sum_insert h']
      exact (h x (by simp)).addCore (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))
  dag h := h.dagCore
  mul h := h.mulCore
  pow h n := by
    induction n with
    | zero =>
      simp only [pow_zero, MatOp.pow_zero, Nat.cast_zero, zero_mul]
      exact Sewn.sameCore .one .one
    | succ n ih =>
      simp only [pow_succ', MatOp.pow_succ, Nat.cast_succ]
      rw [add_mul, one_mul, add_comm]
      exact h.mulCore ih
  ad h := h.adCore
  word := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ l h g
    induction l with
    | nil => simpa using h
    | cons p l ih =>
      simp only [adWord_cons, gainWord_cons]
      rw [add_comm, ← sub_sub]
      exact (ih (fun q hq => g q (List.mem_cons_of_mem _ hq))).adCore (g p (by simp))
  neumann h := h.neumannCore
  tt h hm := h.ttCore (fun _ _ => hm)
  source h := h.ttCore (by simp)
  target h := h.ttCore (by simp)
  same h := Sewn.sameCore h
  smooth_ff h := Sewn.sameCore h.rough h
  smooth_tt h hm := Sewn.sameCore (h.tt hm) h
  error h := Sewn.errorCore h

/-! ## Multipliers -/

attribute [local instance] SeamProof.opp SeamProof.seam SeamProof.paired SeamProof.sewn

section
variable [HPeriod] [RoughAPI]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b c : Budget} {A B : Hy ℝ} {m n : ℝ} {X : Hy (COp I J)}
variable {k : ℕ} [SeamFloorAPI]

-- Through k orders the primitive x_±^k is modeled by the full smooth power
-- and zero on its two sides.

theorem sidePowerCore (s : Bool) :
    Sewn b 1 0 .T .T k (sidePower (I := I) s k)
      (fun u => if u = s then wallOp ^ k else 0) := by
  have hs (u : Bool) : Smooth (I := I) b 1 0 (if u = s then wallOp ^ k else 0) := by
    by_cases h : u = s
    · simpa [h] using (Smooth.wallOp (b := b) (I := I)).pow k
    · simp only [h, ↓reduceIte]; exact .zero
  refine { rough := rough_sidePower s k, smooth := hs, rough_side := fun u => (hs u).tt le_rfl,
           opposite := ?_, seam := ?_ }
  · intro u
    have he : OppErr u b 1 (0 - k) .T .T (sidePower (I := I) (!u) k) :=
      by simpa using OppErr.sidePower (s := u) k
    by_cases hu : u = s
    · subst u
      simp only [↓reduceIte]
      refine he.neg.congr (.of_forall ?_)
      intro
      rw [← sidePower_sum]
      cases s <;> simp
    · simpa only [hu, ↓reduceIte, sub_zero, show (!u) = s by cases u <;> cases s <;> simp_all] using he
  · have he : SeamErr (I := I) b 1 (0 - k) (wallOp ^ k) :=
      by simpa using SeamErr.wall_pow k
    cases s
    · simpa using he.neg
    · simpa using he

theorem matrixCore {i : Lane} {M : Hy (ESU → Matrix J I ℂ)} (h : Coeff b A M) :
    Sewn b A 0 i i k (matrixOp M) (fun _ => matrixOp M) :=
  .same h.rough_matrixOp h.smooth_matrixOp

theorem matrixMatchCore [BaseAPI]
    {N : Hy (Bool → ESU → Matrix J I ℂ)} {M : Hy (ESU → Matrix J I ℂ)} (h : ∀ s, Coeff b A (N s))
    (hd : Coeff b A M) (he : Ev (∀ q, N true q - N false q = (ESU.z q ^ k) • M q)) :
    Sewn b A 0 .T .T k
      (matrixOp (fun q => if 0 ≤ ESU.z q then N true q else N false q)) (fun s => matrixOp (N s)) := by
  have h₁ := (sidePowerCore (k := k) true).mul (matrixCore hd)
  simp only [one_mul, zero_add] at h₁
  refine (h₁.add (matrixCore (h false))).congr ?_ ?_
  · filter_upwards [he, hd.memLp (p := 2)] with _ he hd
    rw [sidePower_eq, scalarOp_mul_matrixOp (memLp_sidePowerFn ..) hd, ← map_add]
    congr 1
    funext q
    simp only [Pi.add_apply, sidePowerFn, onSide, ↓reduceIte]
    split
    · rw [← Complex.ofReal_pow, Complex.coe_smul, ← he, sub_add_cancel]
    · simp
  · filter_upwards [he, hd.memLp (p := 2)] with _ he hd
    funext s
    cases s
    · simp
    simp only [↓reduceIte, ← sidePower_sum, sidePower_eq, MatOp.add_mul]
    rw [scalarOp_mul_matrixOp (memLp_sidePowerFn ..) hd,
      scalarOp_mul_matrixOp (memLp_sidePowerFn ..) hd, ← map_add, ← map_add]
    congr 1
    funext q
    simp only [Pi.add_apply, sidePowerFn, onSide, ↓reduceIte, Bool.false_eq_true, ← not_le]
    rw [ite_not]
    split <;> simp only [zero_smul, zero_add, add_zero, ← Complex.ofReal_pow,
      Complex.coe_smul, ← he, sub_add_cancel]

omit [SeamFloorAPI] in
theorem coeffScalar {f : Hy (ESU → ℂ)} (hc : Coeff b A f) :
    Coeff b A (fun q => scalarMat (I := J) (f q)) :=
  hc.map (((scalarMat (I := J)).restrictScalars ℝ).toContinuousLinearMap)

end

public theorem SeamProof.multipliers [RoughAPI] [SeamFloorAPI] [BaseAPI] :
    SeamCore.Multipliers where
  sidePower s _ := sidePowerCore s
  matrix h := matrixCore h
  scalar h := .same h.rough_scalarOp h.smooth_scalarOp
  matrix_match h := matrixMatchCore h
  scalar_match := by
    intro _ I _ b A k f a h hd he
    refine (matrixMatchCore (k := k) (J := I) (fun s => coeffScalar (h s)) (coeffScalar hd) ?_).congr
      (.of_forall ?_) (.of_forall ?_)
    · exact he.mono fun e q => by
        rw [← map_sub, e q]
        exact map_smul ((scalarMat (I := I)).restrictScalars ℝ) _ _
    · intro
      rw [scalarOp_eq]
      congr 1; funext q
      rw [apply_ite scalarMat]
    · intro; funext s; rw [scalarOp_eq]

end Algebra

/-!
# Pair calculus: principal symbols and lowering

Uses the smooth spacetime PDO calculus, and the opposite wall crossing
result, to implement cancellation of the two side principal symbols.
See ADS.

The key intermediate `NoLead` is a side vanishing condition for smooth
operators: modulo smooth one order lower, has no output on that side.
It is stable under tangent commutators since those probes commute with
the side indicator.

Hence to show lowering in the full-to-full lane for a paired operator
with vanishing side leads in this sense, it suffices to show the L²→L²
bound with original order 1: sandwich (after any iterated commutator)
by powers of the full Japanese bracket, commuting the power on the
left past a side completion modulo a smooth lower-order term.

But the L²→L² bound is immediate, in fact in order ≤ 1 there is
lowering to a temporal-to-temporal estimate. Just apply the indicator
on each output side and shift to the corresponding completion:

* its contribution is really that of a smooth operator of lowered
  order (so nonpositive), by the vanishing, and
* the error has the lower-order estimate on this side by wall crossing.
-/

namespace PairProof

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
variable [HPeriod]
variable {I J K : Type} {s : Bool} {b c : Budget} {A : Hy ℝ}
variable {m n : ℝ} {X : Hy (COp I J)} {Y : Hy (Bool → COp I J)}
variable {k : ℕ} {i j : Lane}

/-- On `s` outputs, agrees with a smooth operator one order lower. -/
def NoLead (s : Bool) (b : Budget) (A : Hy ℝ) (m : ℝ) (X : Hy (COp I J)) : Prop :=
  ∃ R : Hy (COp I J), Smooth b A (m - 1) R ∧
    ∀ x : Hy (CField I), Full x → Ev (sidePower s 0 (X x) = sidePower s 0 (R x))

theorem NoLead.easy (h : Smooth b A (m - 1) X) : NoLead s b A m X :=
  ⟨_, h, fun _ _ => .of_forall rfl⟩

variable [Fintype I] [Fintype J] [Fintype K]

private theorem sign_comm [SeamAPI] {g : Probe} (hg : g.Valid true b) :
    Ev (sidePower s 0 ⊚ g.op = g.op ⊚ sidePower (I := I) s 0) :=
  (hg.ad_sidePower_zero s).mono fun h => (sub_eq_zero.mp h).symm

variable [RoughAPI]

theorem NoLead.budget (h : NoLead s b A m X) (hb : b ≤ c) : NoLead s c A m X := by
  obtain ⟨R, hR, he⟩ := h
  exact ⟨R, hR.mono_budget hb, he⟩

private theorem ad_ap [SeamAPI] (hx : Ready Full Full X) {g : Probe} (hg : g.Valid true b)
    {x : Hy (CField I)} (h : Full x) :
    Ev (sidePower s 0 (g.ad X x) =
      g.op (sidePower s 0 (X x)) - sidePower s 0 (X (g.op x))) := by
  have hμ := (rough_sidePower (I := J) (b := b) s 0).ready
  have hg' := hg.ready (I := J) .T
  have hy := (hx.ap h).conorm
  filter_upwards [hg.ready_full.mul_ap hx h, hx.mul_ap hg.ready_full h,
    hμ.mul_ap hg' hy, sign_comm (I := J) (s := s) hg, hg'.mul_ap hμ hy]
    with _ h₁ h₂ h₃ h₄ h₅
  rw [Probe.ad, MatOp.sub_ap, h₁, h₂, MatOp.ap_sub, ← h₃, h₄, h₅]

theorem NoLead.ad [SeamAPI] (h : NoLead s b A m X) (hx : Smooth b A m X)
    {g : Probe} (hg : g.Valid true b) :
    NoLead s b A (m - g.gain) (g.ad X) := by
  obtain ⟨R, hR, he⟩ := h
  refine ⟨_, (hR.ad hg.to_false).order (by rw [sub_right_comm]), fun x h => ?_⟩
  filter_upwards [ad_ap (s := s) hx.ready hg h, ad_ap (s := s) hR.ready hg h,
    he x h, he _ (hg.ready_full.ap h)] with _ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

theorem NoLead.right {Z : Hy (COp K I)}
    (h : NoLead s b A m X) (hx : Smooth b A m X) (hz : Smooth b 1 n Z) :
    NoLead s b A (m + n) (X ⊚ Z) := by
  obtain ⟨R, hR, he⟩ := h
  refine ⟨R ⊚ Z, ?_, fun x h => ?_⟩
  · simpa only [mul_one, sub_add_eq_add_sub] using hR.mul hz
  · filter_upwards [hx.ready.mul_ap hz.ready h, hR.ready.mul_ap hz.ready h,
      he _ (hz.ready.ap h)] with _ h₁ h₂ h₃
    rw [h₁, h₂, h₃]

theorem NoLead.sideBound [SeamAPI] (h : NoLead s b A m X) (hm : m ≤ 1) :
    Rough b A (m - 1) .T .T (sidePower s 0 ⊚ X) := by
  obtain ⟨R, hR, he⟩ := h
  have hr : Rough b A (m - 1) .T .T (sidePower s 0 ⊚ R) := by
    simpa only [one_mul, zero_add] using (rough_sidePower s 0).mul
      (hR.rough.tt (sub_nonpos.mpr hm))
  apply hr.congr
  have : Ev (∀ p, sidePower s 0 (X.col p) = sidePower s 0 (R.col p)) := ev_forall.mpr fun p => by
    simpa only [MatOp.ap_unit] using he _ (hR.ready.left.unit p)
  exact this.mono fun e => MatOp.ext_col fun p => by rw [MatOp.mul_col, MatOp.mul_col, e]

theorem lower_tt [SeamAPI] (h : Paired b A m i j k X Y) (hk : 1 ≤ k) (hm : m ≤ 1)
    (hv : ∀ s, NoLead s b A m (Y s)) :
    Rough b A (m - 1) .T .T X := by
  have side (s : Bool) : Rough b A (m - 1) .T .T (sidePower s 0 ⊚ X) := by
    have hmk : m - k ≤ m - 1 := sub_le_sub_left (by exact_mod_cast hk) _
    apply ((((h.opposite s).toTT fun _ _ => hmk.trans
      (sub_nonpos.mpr hm)).on_side.order hmk).add ((hv s).sideBound hm)).congr
    exact .of_forall (by intro; rw [MatOp.mul_sub, sub_add_cancel])
  apply ((side true).add (side false)).congr
  exact .of_forall (by intro; rw [← MatOp.add_mul, sidePower_sum_zero, MatOp.one_mul])

/-! ## Full weights -/

section
variable [SpectralAPI] [SymbolAPI]

omit [RoughAPI] in
private theorem principal_weight [DecidableEq I] (b : Budget) (r : ℝ) :
    Principal b 1 r (MatOp.weight (full (I := I) r))
      (fun _ p => ((Real.sqrt (p ⬝ᵥ p) ^ r : ℝ) : ℂ) • 1) := by
  have hw := principal_lam (I := I) (f := fun _ => 1) contDiff_const
    ⟨_, 0, fun _ _ => rfl⟩ r (d := 1) (.of_forall zero_lt_one)
  simp only [Complex.real_smul, mul_one] at hw
  exact hw.mono_budget (Budget.base_le _)

theorem NoLead.left (h : NoLead s b A m X) (hx : Smooth b A m X) (r : ℝ) :
    NoLead s b A (r + m) (MatOp.weight (full r) ⊚ X) := by
  classical
  obtain ⟨R, hR, he⟩ := h.right hx (principal_weight b r).smooth
  rw [add_comm m] at hR
  have hl := (principal_weight b r).mul hx.principal_extract
  have hr := hx.principal_extract.mul (principal_weight b r)
  simp only [one_mul] at hl
  simp only [mul_one, add_comm m] at hr
  have hdiff := (hl.sub hr).congr (.of_forall rfl) (g := 0)
    (.of_forall (by simp [Matrix.smul_mul, Matrix.mul_smul]))
  have herr := hdiff.lower Principal.zero.symbol
  refine ⟨_, herr.add hR, fun x h => ?_⟩
  exact (he x h).mono fun e => by
    rw [MatOp.add_ap, MatOp.sub_ap, MatOp.ap_add, MatOp.ap_sub, ← e, sub_add_cancel]

variable [SeamAPI]

private theorem lower_shift (h : Paired b A m .F .F k X Y) (hk : 1 ≤ k)
    (hv : ∀ s, NoLead s b A m (Y s)) :
    Shift b A (m - 1) .F .F X := by
  classical
  constructor
  intro r
  let t := r + (m - 1)
  have hw := (principal_weight (I := J) b r).smooth
  have hz := (principal_weight (I := I) b (-t)).smooth
  have ha := (Paired.same hw.rough hw).mul h
  simp only [one_mul] at ha
  have hb := ha.mul (Paired.same hz.rough hz)
  simp only [mul_one] at hb
  have eq : r + m + -t = 1 := by dsimp [t]; ring
  have hs := (lower_tt hb hk eq.le fun s =>
    ((hv s).left (h.smooth s) r).right (ha.smooth s) hz).shift
  rw [eq, sub_self] at hs
  have hh := ((Shift.weight (i := .F) (-r)).one_omb.mul
    (hs.l2.mul (Shift.weight (i := .F) t).omb_one))
  simp only [neg_neg, one_mul, mul_one, Lane.wt_F] at hh
  apply hh.congr
  apply Ev.of_forall
  intro
  rw [show MatOp.weight (full (I := I) (-t)) = _ from MatOp.weight_eq _,
    MatOp.mul_diag_assoc, ← MatOp.weight_eq, MatOp.weight_mul_weight,
    ← SobWt.add, neg_add_cancel, SobWt.zero, MatOp.weight_one, MatOp.mul_one,
    MatOp.weight_eq, ← MatOp.diag_mul_assoc, ← MatOp.weight_eq, MatOp.weight_mul_weight,
    ← SobWt.add, neg_add_cancel, SobWt.zero, MatOp.weight_one, MatOp.one_mul]

theorem lower_ff (h : Paired b A m .F .F k X Y) (hk : 1 ≤ k)
    (hv : ∀ s, NoLead s b A m (Y s)) :
    Rough b A (m - 1) .F .F X := by
  apply Adic.of_stable (fun c t Z => ∃ n F, t = n - 1 ∧ Paired c A n .F .F k Z F ∧
    ∀ s, NoLead s c A n (F s))
  · rintro c _ _ Z ⟨n, F, rfl, hZ, hF⟩
    exact lower_shift hZ hk hF
  · rintro c _ _ Z ⟨n, F, rfl, hZ, hF⟩ g hg
    exact ⟨_, _, sub_right_comm .., hZ.ad hg, fun s => (hF s).ad (hZ.smooth s) hg⟩
  · exact fun hb => ⟨_, _, rfl, h.mono_budget hb, fun s => (hv s).budget hb⟩

end

/-! ## Side vanishing from the principal symbol -/

private def tint (s : Bool) (q : ESU) : ℂ :=
  Real.smoothTransition (if s then ESU.z q else -ESU.z q)

omit [HPeriod] [RoughAPI] in
private theorem tint_ne (s : Bool) (q : ESU) :
    tint s q ≠ 0 ↔ onSide s q ∧ ESU.z q ≠ 0 := by
  have h (x : ℝ) : Real.smoothTransition x ≠ 0 ↔ 0 < x :=
    ⟨fun hz => not_le.mp fun h => hz (Real.smoothTransition.zero_of_nonpos h),
      fun h => (Real.smoothTransition.pos_of_pos h).ne'⟩
  unfold tint
  rw [Ne, Complex.ofReal_eq_zero, ← Ne, h]
  cases s <;> simp [onSide] <;> grind

open scoped ContDiff in
private theorem coeff_tint : Coeff b 1 (tint s) := by
  let g (x : ℝ) : ℂ := Real.smoothTransition (if s then x else -x)
  have hg : ContDiff ℝ ∞ g := by
    apply Complex.ofRealCLM.contDiff.comp
    apply Real.smoothTransition.contDiff.comp
    cases s
    · exact contDiff_id.neg
    · exact contDiff_id
  have hc : Continuous S3.z :=
    (ev_const.mp (coeff_z (b := b)).cont).comp (continuous_const (y := 0) |>.prodMk continuous_id)
  exact coeff_z.postcomp (g := g) fun p => AllJetAt.of_compact (isCompact_range hc)
    (fun _ _ => hg.contDiffAt) (.of_forall ⟨p.2, rfl⟩)

open MeasureTheory

private theorem tint_zeros [SeamAPI] [BaseAPI] {y : Hy (CField J)} (hy : Full y)
    (hz : Ev (scalarOp (tint s) y = 0)) :
    Ev (sidePower s 0 y = 0) := by
  classical
  have hc := coeff_tint (s := s) (b := Budget.base)
  have hy₂ : Ev (Fits 1 y) := by simpa only [SobWt.zero] using hy 0
  filter_upwards [hy₂, hz, hc.per, hc.memLp (p := ⊤)] with _ hy hz hp hl
  have hr := CRep.to_fn hy
  have hmul := hr.scalar hp hl
  rw [hz] at hmul
  calc
    _ = coeff (fun q => sidePowerFn s 0 q • toFn y q) :=
      (congrArg _ hr.coeff_eq.symm).trans (sidePower_coeff _ _ hr.memLp)
    _ = coeff 0 := by
      apply coeff_congr
      filter_upwards [(hmul.ae_eq CRep.zero).filter_mono (ae_mono cylVol_le),
        cylVol_ae_z_ne] with q he hw
      by_cases h : onSide s q
      · simp [smul_eq_zero.mp he |>.resolve_left ((tint_ne s q).mpr ⟨h, hw⟩)]
      · simp [sidePowerFn, h]
    _ = 0 := CRep.zero.coeff_eq

variable [SymbolAPI] {a : Hy (FSym I J)}

private theorem leftOp_scalar (ha : Symbol b A m a) {f : Hy (ESU → ℂ)} (hc : Coeff b 1 f) :
    Ev (leftOp (fun q p => f q • a q p) = scalarOp f ⊚ leftOp a) := by
  classical
  filter_upwards [ha.leftOp_mul (coeffScalar (J := J) hc)] with _ h
  rw [scalarOp_eq, ← h]
  exact congrArg _ (by funext q p; rw [scalarMat_eq, Matrix.smul_mul, Matrix.one_mul])

variable [SeamAPI]

theorem NoLead.of_principal [BaseAPI] (h : Principal b A m X a)
    (hz : Ev (∀ q p, onSide s q → ESU.z q ≠ 0 → 1 < ‖p‖ → a q p = 0)) :
    NoLead s b A m X := by
  have hc := coeff_tint (b := b) (s := s)
  have he : Ev (scalarOp (tint s) ⊚ leftOp a = 0) := by
    filter_upwards [leftOp_scalar h.symbol hc, hz] with _ h₁ h₂
    rw [← h₁, ← map_zero leftOp]
    apply leftOp_congr
    intro q p hp
    by_cases ht : tint s q = 0
    · simp [ht]
    · obtain ⟨h₃, h₄⟩ := (tint_ne s q).mp ht
      simp [h₂ q p h₃ h₄ hp]
  refine ⟨_, h.smooth_sub_leftOp, fun x hx => ?_⟩
  have hr := h.symbol.principal_leftOp.smooth.ready

  have hz' : Ev (sidePower s 0 (leftOp a x) = 0) := by
    apply tint_zeros (hr.ap hx)
    filter_upwards [he, hc.smooth_scalarOp.ready.mul_ap hr hx] with _ h₁ h₂
    rw [← h₂, h₁, MatOp.zero_ap]
  exact hz'.mono fun h => by rw [MatOp.sub_ap, MatOp.ap_sub, h, sub_zero]

/-! ## Choosing symbols that match -/

private theorem seam_principal (h : SeamErr b A (m - 1) X) (hx : Smooth b A m X) :
    ∃ a : Hy (FSym I J), Principal b A m X a ∧ Ev (∀ q p, ESU.z q = 0 → a q p = 0) := by
  obtain ⟨R, Z, hR, hZ, he⟩ := SeamErr.split (k := 1) (m := m)
    (h.order (by simp))
  obtain ⟨n, hZ⟩ := hZ.some_order
  have hr : Smooth b A (m - 1) (X - wallOp ⊚ Z) := hR.congr
    (he.mono (by intro _ e; rw [e, MatOp.pow_one, add_sub_cancel_left]))
  have hw : Smooth b A m (wallOp ⊚ Z) := by
    simpa using hx.sub (hr.order (sub_le_self _ zero_le_one))
  refine ⟨extractSym (wallOp ⊚ Z), ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using hr.principal_zero.add hw.principal_extract
  · filter_upwards [hZ.extract_mul (coeffScalar (J := J) (coeff_z.ofReal))] with _ he q p hz
    rw [wallOp, scalarOp_eq, he]
    dsimp only
    rw [hz, Complex.ofReal_zero, map_zero, Matrix.zero_mul]

theorem matching (h : Sewn b A m i j k X Y) (hk : 1 ≤ k)
    (hp : Principal b A m (Y s) a) :
    ∃ g : Hy (FSym I J), Principal b A m (Y (!s)) g ∧
      Ev (∀ q, ESU.z q = 0 → ∀ p, a q p = g q p) := by
  have hd : SeamErr b A (m - k) (Y s - Y (!s)) := by
    cases s
    · simpa using h.seam.neg
    · exact h.seam
  have hmk : m - k ≤ m - 1 := sub_le_sub_left (by exact_mod_cast hk) _
  obtain ⟨d, hd, hz⟩ := seam_principal (hd.order hmk) ((h.smooth _).sub (h.smooth _))
  refine ⟨a - d, by simpa using hp.sub hd, ?_⟩
  exact hz.mono fun he q hq p => (sub_eq_self.mpr (he q p hq)).symm

/-! ## Paired quantization

For two symbols agreeing at the wall, their difference has a factor
of z; quantize by multiplying the quantization of the quotient on
the left by the positive part multiplier. To do this on the full
lane, sandwich that multiplier between conic cutoff factors allowing
change of lane (and thus require agreement also off the cone).
-/

theorem quant [SpectralAPI] [DivisionAPI] {σ : Hy (Bool → FSym I J)}
    (ha : ∀ s, Symbol b A m (σ s)) (C : ℝ)
    (he : Ev (∀ q p, 1 < ‖p‖ → ESU.z q = 0 ∨ C * |p 0| ≤ ‖p‖ →
      σ true q p = σ false q p)) :
    ∃ X : Hy (COp I J), ∃ Y : Hy (Bool → COp I J), Sewn b A m .F .F 1 X Y ∧
      ∀ s, Principal b A m (Y s) (σ s) := by
  classical
  have h₀ := (ha false).principal_leftOp
  have haΔ := ((ha true).principal_leftOp.sub h₀).symbol
  have hz : Ev (∀ q p, 1 < ‖p‖ → ESU.z q = 0 → (σ true - σ false) q p = 0) :=
    he.mono fun h q p hp hq => sub_eq_zero.mpr (h q p hp (.inl hq))
  have hd := (haΔ.divideWall hz).principal_leftOp

  have hc := (principal_lapOp (I := J) (timeLap_symbol C)).mono_budget (Budget.base_le b)
  obtain ⟨R, hR⟩ := timeLap_supp C
  have hc₁ := hc.smooth.rough.of_full_source ⟨R, .of_forall (by
    intro _ q p hp
    simp only [lapOp, MatOp.diag_get] at hp
    have he := right_ne_zero_of_mul hp
    rw [unit_apply] at he
    split at he
    · subst p; exact hR _ (left_ne_zero_of_mul hp)
    · contradiction)⟩
  have hc₂ := hc.smooth.rough.of_full_target ⟨R, .of_forall (by
    intro _ q p hp
    simp only [lapOp, MatOp.diag_get] at hp
    exact hR _ (left_ne_zero_of_mul hp))⟩
  have hquant := (Sewn.same hc₁ hc.smooth).mul
    ((Sewn.sidePower true 1).mul
      ((Sewn.same hc₂ hc.smooth).mul
        (Sewn.same hd.smooth.rough hd.smooth)))
  simp only [one_mul, zero_add, MatOp.pow_one] at hquant
  refine ⟨_, _, hquant.add (Sewn.same h₀.smooth.rough h₀.smooth), ?_⟩
  rintro (_|_)
  · simpa using h₀
  have hp := hc.mul (coeff_z.ofReal.principal_scalarOp.mul (hc.mul hd))
  simp only [one_mul, zero_add] at hp
  refine (hp.add h₀).congr (.of_forall rfl) ?_
  filter_upwards [hz, he] with _ hz he q p hp
  simp only [Pi.add_apply, Matrix.smul_mul, Matrix.one_mul]

  rw [smul_comm (ESU.z q : ℂ), Complex.coe_smul, smul_wallDiv _]
  · rcases le_total ‖p‖ (C * |p 0|) with h|h
    · simp [timeLap_phase h]
    · simp [he q p hp (.inr h)]
  · exact hz q p hp

theorem quant_tt [DivisionAPI] {σ : Hy (Bool → FSym I J)}
    (hm : m ≤ 0) (ha : ∀ s, Symbol b A m (σ s))
    (he : Ev (∀ q p, 1 < ‖p‖ → ESU.z q = 0 → σ true q p = σ false q p)) :
    ∃ X : Hy (COp I J), ∃ Y : Hy (Bool → COp I J), Sewn b A m .T .T 1 X Y ∧
      ∀ s, Principal b A m (Y s) (σ s) := by
  classical
  have h₀ := (ha false).principal_leftOp
  have haΔ := ((ha true).principal_leftOp.sub h₀).symbol
  have hz : Ev (∀ q p, 1 < ‖p‖ → ESU.z q = 0 → (σ true - σ false) q p = 0) :=
    he.mono fun h q p hp hq => sub_eq_zero.mpr (h q p hp hq)
  have hd := (haΔ.divideWall hz).principal_leftOp
  have h := (Sewn.sidePower true 1).mul (.smooth_tt hd.smooth hm)
  simp only [one_mul, zero_add, MatOp.pow_one] at h
  refine ⟨_, _, h.add (.smooth_tt h₀.smooth hm), ?_⟩
  rintro (_|_)
  · simpa using h₀
  have hp := coeff_z.ofReal.principal_scalarOp.mul hd
  simp only [one_mul, zero_add] at hp
  refine (hp.add h₀).congr (.of_forall rfl) ?_
  filter_upwards [hz] with _ hz q p hp
  simp only [Pi.add_apply, Matrix.smul_mul, Matrix.one_mul]
  rw [Complex.coe_smul, smul_wallDiv (hz q p hp)]
  simp

/-! ## Dropping an order -/

omit [HPeriod] [SeamAPI] [RoughAPI] [SymbolAPI] in
private theorem adjust_drop (hk : 1 ≤ k) : m - k ≤ m - 1 - ((k - 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub hk, Nat.cast_one]
  exact le_of_eq (by abel)

omit [SymbolAPI] in
theorem dropTT (h : Paired b A m i j k X Y)
    (hk : 1 ≤ k) (hm : m ≤ 1) (hv : ∀ s, Smooth b A (m - 1) (Y s)) :
    Paired b A (m - 1) .T .T (k - 1) X Y where
  rough := lower_tt h hk hm (fun s => .easy (hv s))
  rough_side s := (hv s).tt (sub_nonpos.mpr hm)
  smooth := hv
  opposite s := ((h.opposite s).order (adjust_drop hk)).toTT fun _ _ =>
    sub_nonpos.mpr ((sub_nonpos.mpr hm).trans (by positivity))

theorem dropFF [SpectralAPI] (h : Paired b A m .F .F k X Y)
    (hk : 1 ≤ k) (hv : ∀ s, Smooth b A (m - 1) (Y s)) :
    Paired b A (m - 1) .F .F (k - 1) X Y where
  rough := lower_ff h hk (fun s => .easy (hv s))
  rough_side s := (hv s).rough
  smooth := hv
  opposite s := (h.opposite s).order (adjust_drop hk)

end

public theorem pairAPI [BaseAPI] [RoughAPI] [SeamAPI] [SymbolAPI] [SpectralAPI]
    [DivisionAPI] : PairAPI where
  lowering := {
    lower_tt := fun h hk hm _ ha hz => lower_tt h hk hm fun s =>
      .of_principal (ha s) (hz.mono fun e q p hq _ => e s q hq p)
    lower_ff := fun h hk _ ha hz => lower_ff h hk fun s =>
      .of_principal (ha s) (hz.mono fun e q p hq _ => e s q hq p)
    drop_tt := fun h => dropTT h
    drop_ff := fun h => dropFF h }
  matching := {
    drop_tt := fun h hk hm hv => ⟨dropTT h.toPaired hk hm hv, h.seam.order (adjust_drop hk)⟩
    drop_ff := fun h hk hv => ⟨dropFF h.toPaired hk hv, h.seam.order (adjust_drop hk)⟩
    wall_match := fun h hk _ ha => matching h hk ha
    exists_match := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ Y h hk
      have ht := (h.smooth true).principal_extract
      obtain ⟨g, hg, he⟩ := matching h hk ht
      refine ⟨fun s => if s then extractSym (Y true) else g, ?_, he⟩
      rintro (_|_)
      · exact hg
      · exact ht }
  quant := {
    quant_tt := fun hm _ ha => quant_tt hm ha
    quant_ff := by
      intro _ _ _ _ _ _ _ _ _ ha R hR hz
      exact quant ha R (hz.mono fun e q p hp H =>
        e q p hp (H.imp_right (le_div_iff₀' hR).mpr)) }

end PairProof

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.PairProof.pairAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
