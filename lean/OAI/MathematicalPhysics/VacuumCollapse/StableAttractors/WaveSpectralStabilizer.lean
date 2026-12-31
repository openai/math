module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.QuasiAux

-- internal

/-!
# Stabilization by finite-rank feedback [V E4.1, fixed parameter]

Sensors l (functionals) and actuators w (vectors), giving rank-one
channels preserving reality. The goal: a real linear combination
of channels which when added to A makes it stable. The two stabilization
theorems are at the end of the file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Filter
open scoped Topology

open ContinuousLinearMap -- internal

open scoped ComplexConjugate -- internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Reflexivity. -/
@[expose] public def DualSurj (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ f : (E →L[ℂ] ℂ) →L[ℂ] ℂ, ∃ x : E, ∀ l, f l = l x

public theorem dualSurj_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : DualSurj H := /-impl-/ by
  intro f
  let d := InnerProductSpace.toDual ℂ H
  let g : H →L[ℂ] ℂ :=
    { toFun := fun x => conj (f (d x))
      map_add' := by intro x y; rw [map_add, map_add, map_add]
      map_smul' := by
        intro c x
        rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul, Complex.conj_conj]
        rfl
      cont := Complex.continuous_conj.comp (f.continuous.comp d.continuous) }
  refine ⟨d.symm g, ?_⟩
  intro l
  obtain ⟨x, rfl⟩ := d.surjective l
  change f (d x) = inner ℂ x ((InnerProductSpace.toDual ℂ H).symm g)
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  exact (Complex.conj_conj _).symm

public theorem DualSurj.retract {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (he : DualSurj E) (L : E →L[ℂ] F) (R : F →L[ℂ] E) (h : L.comp R = 1) :
    DualSurj F := /-impl-/ by
  intro f
  obtain ⟨x, hx⟩ := he (f.comp ((compL ℂ F E ℂ).flip R))
  refine ⟨L x, fun l => ?_⟩
  have e : f (l.comp (L.comp R)) = l (L x) := hx (l.comp L)
  rw [h] at e
  exact e

-- begin internal

namespace Feedback
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma refl_finite [FiniteDimensional ℂ E] : DualSurj E := by
  obtain ⟨e⟩ : Nonempty (EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ≃L[ℂ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (by rw [finrank_euclideanSpace, Fintype.card_fin])
  exact DualSurj.retract dualSurj_hilbert e.toContinuousLinearMap e.symm.toContinuousLinearMap
    (ext fun x => e.apply_symm_apply x)

variable {S T : Type*} {v : S → E}

def hull (v : S → E) : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range v)).topologicalClosure

lemma hull_closed : IsClosed (hull v : Set E) := Submodule.isClosed_topologicalClosure _

lemma hull_mem (s : S) : v s ∈ hull v := subset_closure (Submodule.subset_span ⟨s, rfl⟩)

lemma hb_mem {W : Submodule ℂ E} (hc : IsClosed (W : Set E))
    {x : E} (h : ∀ f : E →L[ℂ] ℂ, (∀ y ∈ W, f y = 0) → f x = 0) :
    x ∈ W := by
  have : IsClosed (W : Set E) := hc
  have he : W.mkQ x = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun g => ?_
    refine h (g.comp W.mkQL) fun y hy => ?_
    change g (W.mkQ y) = 0
    rw [show W.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp he

lemma hull_separate {x : E}
    (h : ∀ f : E →L[ℂ] ℂ, (∀ s, f (v s) = 0) → f x = 0) :
    x ∈ hull v := hb_mem hull_closed fun f hf => h f fun s => hf _ (hull_mem s)

lemma hull_lift (L : E →L[ℂ] F) [FiniteDimensional ℂ L.range]
    {x : F} (h : ∀ f : F →L[ℂ] ℂ, (∀ s, f (L (v s)) = 0) → f x = 0) :
    ∃ y ∈ hull v, L y = x := by
  have := Submodule.finiteDimensional_of_le (show (hull v).map L.toLinearMap ≤ L.range from
    by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
  change x ∈ (hull v).map L.toLinearMap
  exact hb_mem (Submodule.closed_of_finiteDimensional _) fun f hf =>
    h f fun s => hf _ ⟨_, hull_mem s, rfl⟩

lemma hull_map {w : T → F} (L : E →L[ℂ] F)
    (h : ∀ s, L (v s) ∈ hull w)
    {x : E} (hx : x ∈ hull v) : L x ∈ hull w := by
  have hle : hull v ≤ (hull w).comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (hull_closed.preimage L.continuous)
    rintro _ ⟨s, rfl⟩
    exact h s
  exact hle hx

local notation "End" => (E →L[ℂ] E)

variable {l : S → E →L[ℂ] ℂ} {w : T → E}
  {A P W : E →L[ℂ] E}

def channel (l : S → E →L[ℂ] ℂ) (w : T → E) (s : S × T) : End :=
  (l s.1).smulRight (w s.2)

lemma channel_mem {f : E →L[ℂ] ℂ} {x : E} (hf : f ∈ hull l) (hx : x ∈ hull w) :
    f.smulRight x ∈ hull (channel l w) :=
  hull_map ((smulRightL ℂ E E).flip x)
    (fun s => hull_map (smulRightL ℂ E E (l s)) (fun t => hull_mem (s, t)) hx) hf

/-- One of the two triangular conditions; W to be subtracted. -/
def Ideal {R : Type*} [Mul R] (A P W : R) :=
  (P * W = P * A ∧ W * P = W) ∨ (W * P = P * A ∧ P * W = W)

lemma fix_range (he : P * P = P) (v : P.range) : P v = v := by
  obtain ⟨v, x, rfl⟩ := v
  exact DFunLike.congr_fun he x

lemma decompose [FiniteDimensional ℂ P.range] (he : P * P = P) (hc : Commute A P) :
    ∃ (n : ℕ) (v : Fin n → P.range) (f : Fin n → E →L[ℂ] ℂ),
      (∀ i x, f i (P x) = f i x) ∧
      ∀ x, ∑ i, f i x • (v i : E) = P (A x) := by
  let b := Module.finBasis ℂ P.range
  let L := P.rangeRestrict.comp A
  refine ⟨_, b, fun i => (b.coord i).toContinuousLinearMap.comp L, ?_, ?_⟩
  · intro i x
    have e : L (P x) = L x := by
      apply Subtype.ext
      exact DFunLike.congr_fun (show P * (A * P) = P * A by rw [hc.eq, ← mul_assoc, he]) x
    exact congrArg (b.coord i) e
  · intro x
    have h := congrArg P.range.subtype (b.sum_repr (L x))
    rw [map_sum] at h
    exact h

-- For each output v of the decomposition, lift to u with P u = v.

lemma sensor_ideal [FiniteDimensional ℂ P.range] (he : P * P = P) (hc : Commute A P)
    (hr : DualSurj E)
    (hs : ∀ x, (∀ s, l s x = 0) → P x = 0)
    (ht : ∀ f : E →L[ℂ] ℂ, (∀ t, f (P (w t)) = 0) → ∀ x, f (P x) = 0) :
    ∃ W ∈ hull (channel l w), Ideal A P W := by
  obtain ⟨n, v, f, hf, hd⟩ := decompose he hc
  have hfs (i) : f i ∈ hull l := by
    refine hull_separate fun g hg => ?_
    obtain ⟨x, hx⟩ := hr g
    rw [hx, ← hf i x, hs x (fun s => (hx _).symm.trans (hg s)), map_zero]
  have hl (i) : ∃ y ∈ hull w, P y = v i := by
    refine hull_lift P fun g hg => ?_
    rw [← fix_range he, ht g hg]
  choose u hu hu' using hl
  refine ⟨∑ i, (f i).smulRight (u i),
    Submodule.sum_mem _ (fun i _ => channel_mem (hfs i) (hu i)), Or.inl ⟨?_, ?_⟩⟩
  · refine ext fun x => ?_
    rw [mul_apply_eq_comp, sum_apply, map_sum, mul_apply_eq_comp, ← hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    change P (f i x • u i) = _
    rw [map_smul, hu']
  · refine ext fun x => ?_
    rw [mul_apply_eq_comp, sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • u i) (hf i x)

-- If sensors separate a finite-dimensional subspace (image of L),
-- we can match any functional on it.

lemma match_dual [FiniteDimensional ℂ F] (L : F →L[ℂ] E)
    (hs : ∀ x, (∀ s, l s (L x) = 0) → L x = 0) (f : E →L[ℂ] ℂ) :
    ∃ u ∈ hull l, ∀ x, u (L x) = f (L x) := by
  let T := (compL ℂ F E ℂ).flip L
  have : ∃ u ∈ hull l, T u = T f := by
    refine hull_lift T fun g hg => ?_
    obtain ⟨x, hx⟩ := refl_finite g
    have h := hs x (fun s => (hx (T (l s))).symm.trans (hg s))
    rw [hx]
    change f (L x) = 0
    rw [h, map_zero]
  obtain ⟨u, hu, he⟩ := this
  exact ⟨u, hu, DFunLike.congr_fun he⟩

-- Replace input functionals, matching on the range of P.

lemma actuator_ideal [FiniteDimensional ℂ P.range] (he : P * P = P) (hc : Commute A P)
    (hs : ∀ x, (∀ s, l s (P x) = 0) → P x = 0)
    (ht : ∀ f : E →L[ℂ] ℂ, (∀ t, f (w t) = 0) → ∀ x, f (P x) = 0) :
    ∃ W ∈ hull (channel l w), Ideal A P W := by
  obtain ⟨n, v, f, hf, hd⟩ := decompose he hc
  have hv (i) : (v i : E) ∈ hull w := by
    refine hull_separate fun g hg => ?_
    rw [← fix_range he, ht g hg]
  have hs' (x : P.range) : (∀ s, l s x = 0) → (x : E) = 0 := by
    rw [← fix_range he]
    exact hs x
  choose u hu hu' using (fun i => match_dual P.range.subtypeL hs' (f i))
  refine ⟨∑ i, (u i).smulRight (v i : E),
    Submodule.sum_mem _ (fun i _ => channel_mem (hu i) (hv i)), Or.inr ⟨?_, ?_⟩⟩
  · refine ext fun x => ?_
    rw [mul_apply_eq_comp, sum_apply, mul_apply_eq_comp, ← hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· • (v i : E)) ((hu' i (P.rangeRestrict x)).trans (hf i x))
  · refine ext fun x => ?_
    rw [mul_apply_eq_comp, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change P (u i x • (v i : E)) = u i x • (v i : E)
    rw [map_smul, fix_range he]

lemma ideal_power {R : Type*} [NormedRing R] {A P W : R} (hc : Commute A P)
    (ht : Tendsto (fun n : ℕ => A ^ n * (1 - P)) atTop (𝓝 0))
    (h : Ideal A P W) :
    Tendsto (fun n : ℕ => (A - W) ^ (n + 1)) atTop (𝓝 0) := by
  let Q := 1 - P
  let X := A - W
  have hq : Commute A Q := (Commute.one_right _).sub_right hc
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · -- After a step, we are in Q where X acts as A.
    have hp : Q * X = X := by
      unfold Q X
      rw [sub_mul, one_mul, mul_sub P, h₁, sub_self, sub_zero]
    have he : SemiconjBy Q A X := by
      change Q * A = (A - W) * Q
      rw [sub_mul A W, hq.eq]
      unfold Q
      rw [mul_sub W, mul_one, h₂, sub_self, sub_zero]
    have t := ht.mul_const X
    rw [zero_mul] at t
    refine t.congr (fun n => ?_)
    change A ^ n * Q * X = X ^ (n + 1)
    rw [(hq.pow_left n).eq, (he.pow_right n).eq, mul_assoc, hp, pow_succ]
  · -- Dual picture: X kills the outer space, and acts as A modulo it.
    have hp : X * Q = X := by
      unfold Q X
      rw [mul_sub, mul_one, sub_mul, h₁, hc.eq, sub_self, sub_zero]
    have he : SemiconjBy Q X A := by
      change Q * (A - W) = A * Q
      rw [mul_sub, hq.eq]
      unfold Q
      rw [sub_mul _ _ W, one_mul, h₂, sub_self, sub_zero]
    have t := ht.const_mul X
    rw [mul_zero] at t
    refine t.congr (fun n => ?_)
    change X * (A ^ n * Q) = X ^ (n + 1)
    rw [← (he.pow_right n).eq, ← mul_assoc, hp, pow_succ']

section Real
variable (R : Reality E)

def realOp (X : End) : Prop := ∀ x, X (R.conj x) = R.conj (X x)

def flip (X : End) : End :=
  R.conj.comp (X.comp R.conj)

def avg (X : End) : End :=
  (2 : ℂ)⁻¹ • (X + flip R X)

lemma avg_cont : Continuous (avg R) := by
  have hflip : Continuous (flip R) :=
    (continuous_id.clm_comp_const R.conj).const_clm_comp R.conj
  exact (continuous_id.add hflip).const_smul (2 : ℂ)⁻¹

lemma flip_eq (h : realOp R A) : flip R A = A := by
  refine ext fun x => ?_
  change R.conj (A (R.conj x)) = _
  rw [h, R.invol]

lemma avg_add (X Y : End) : avg R (X + Y) = avg R X + avg R Y := by
  unfold avg flip
  rw [add_comp, comp_add, add_add_add_comm, smul_add]

lemma flip_mul (X Y : End) : flip R (X * Y) = flip R X * flip R Y := by
  refine ext fun x => ?_
  change _ = R.conj (X (R.conj (R.conj (Y (R.conj x)))))
  rw [R.invol]
  rfl

lemma avg_mul (h : realOp R P) (X : End) : avg R (P * X) = P * avg R X := by
  unfold avg
  rw [flip_mul, flip_eq R h, ← mul_add, mul_smul_comm]

lemma mul_avg (h : realOp R P) (X : End) : avg R (X * P) = avg R X * P := by
  unfold avg
  rw [flip_mul, flip_eq R h, ← add_mul, smul_mul_assoc]

lemma avg_smul (h : realOp R A) (c : ℂ) : avg R (c • A) = c.re • A := by
  have e : flip R (c • A) = conj c • flip R A :=
    ext fun x => R.conj.map_smulₛₗ c (A (R.conj x))
  rw [avg, e, flip_eq R h, ← add_smul, Complex.add_conj, smul_smul]
  push_cast
  rw [inv_mul_cancel_left₀ two_ne_zero]
  rfl

lemma avg_ideal (ha : realOp R A) (hp : realOp R P) (h : Ideal A P W) : Ideal A P (avg R W) := by
  have e : avg R A = A := by simpa using avg_smul R ha 1
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨by rw [← avg_mul R hp, h₁, avg_mul R hp, e],
      by rw [← mul_avg R hp, h₂]⟩
  · exact Or.inr ⟨by rw [← mul_avg R hp, h₁, avg_mul R hp, e],
      by rw [← avg_mul R hp, h₂]⟩

def response (l : S → E →L[ℂ] ℂ) (w : T → E) (cs : List (S × T × ℝ)) : End :=
  (cs.map (fun (s, t, c) => c • (l s).smulRight (w t))).sum

lemma realize (hl : ∀ s x, l s (R.conj x) = star (l s x)) (hw : ∀ t, R.conj (w t) = w t)
    {X : End} (hx : X ∈ Submodule.span ℂ (Set.range (channel l w))) :
    ∃ cs, response l w cs = -avg R X := by
  induction hx using Submodule.closure_induction with
  | zero =>
    have h := avg_add R 0 0
    rw [zero_add, left_eq_add] at h
    exact ⟨[], by rw [h, neg_zero]; rfl⟩
  | add _ _ _ _ h g =>
    obtain ⟨p, hp⟩ := h
    obtain ⟨q, hq⟩ := g
    refine ⟨p ++ q, ?_⟩
    rw [avg_add, neg_add, ← hp, ← hq, response, List.map_append, List.sum_append]
    rfl
  | smul_mem c _ h =>
    obtain ⟨⟨s, t⟩, rfl⟩ := h
    have hr : realOp R (channel l w (s, t)) := by
      intro x
      change l s (R.conj x) • w t = R.conj (l s x • w t)
      rw [map_smulₛₗ, hw, hl]
      rfl
    refine ⟨[(s, t, -c.re)], ?_⟩
    rw [avg_smul R hr, ← neg_smul]
    exact add_zero _

-- The triangular condition survives averaging with the conjugate.
-- So get stability with some actual (finite and real) feedback:
-- approximate W, then average.

lemma of_ideal [CompleteSpace E]
    (h : QuasiCompact A 1) (ha : realOp R A)
    (hl : ∀ s x, l s (R.conj x) = star (l s x)) (hw : ∀ t, R.conj (w t) = w t)
    (hi : ∃ W ∈ hull (channel l w), Ideal A (outerProj A 1) W) :
    ∃ cs, IsStable (A + response l w cs) := by
  obtain ⟨W, hW, hw'⟩ := hi
  have hg := h.left
  have ht := ideal_power hg.commute (Spectral.inner_lim hg) (avg_ideal R ha (hg.conj R ha) hw')
  obtain ⟨n, hn⟩ := (ht.norm.eventually (eventually_lt_nhds (norm_zero.trans_lt zero_lt_one))).exists
  have hstab : IsStable (A - avg R W) := ⟨n + 1, hn⟩
  have he : {X | IsStable (A - avg R X)} ∈ 𝓝 W :=
    ((continuous_const (y := A)).sub (avg_cont R) |>.tendsto W).eventually hstab.eventually
  obtain ⟨X, hX, hX'⟩ := mem_closure_iff_nhds.mp hW _ he
  obtain ⟨cs, hcs⟩ := realize R hl hw hX'
  exact ⟨cs, by rw [hcs, ← sub_eq_add_neg]; exact hX⟩

end Real
end Feedback

-- end internal

open Feedback -- internal

variable [CompleteSpace E]

/-- Stabilization on a reflexive space. Sensors miss only stable vectors,
and projected actuators span the unstable space. -/
public theorem QuasiCompact.stabilize_sensors
    {A : E →L[ℂ] E} (h : QuasiCompact A 1) (hrefl : DualSurj E)
    (R : Reality E) (hA : ∀ x, A (R.conj x) = R.conj (A x))
    {S T : Type*} (l : S → E →L[ℂ] ℂ) (w : T → E)
    (hl : ∀ s x, l s (R.conj x) = star (l s x)) (hw : ∀ t, R.conj (w t) = w t)
    (hs : ∀ x, (∀ s, l s x = 0) → outerProj A 1 x = 0)
    (ht : ∀ f : E →L[ℂ] ℂ, (∀ t, f (outerProj A 1 (w t)) = 0) →
      ∀ x, f (outerProj A 1 x) = 0) :
    ∃ cs : List (S × T × ℝ),
      IsStable (A + (cs.map (fun (s, t, c) => c • (l s).smulRight (w t))).sum) := /-impl-/ by
  have := h.finite
  exact of_ideal R h hA hl hw (sensor_ideal h.left.idempotent h.left.commute hrefl hs ht)

/-- Sensors separate the unstable space, and closed linear span of
actuators contains it. -/
public theorem QuasiCompact.stabilize_actuators
    {A : E →L[ℂ] E} (h : QuasiCompact A 1)
    (R : Reality E) (hA : ∀ x, A (R.conj x) = R.conj (A x))
    {S T : Type*} (l : S → E →L[ℂ] ℂ) (w : T → E)
    (hl : ∀ s x, l s (R.conj x) = star (l s x)) (hw : ∀ t, R.conj (w t) = w t)
    (hs : ∀ x, (∀ s, l s (outerProj A 1 x) = 0) → outerProj A 1 x = 0)
    (ht : ∀ f : E →L[ℂ] ℂ, (∀ t, f (w t) = 0) →
      ∀ x, f (outerProj A 1 x) = 0) :
    ∃ cs : List (S × T × ℝ),
      IsStable (A + (cs.map (fun (s, t, c) => c • (l s).smulRight (w t))).sum) := /-impl-/ by
  have := h.finite
  exact of_ideal R h hA hl hw (actuator_ideal h.left.idempotent h.left.commute hs ht)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
