module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel

/-!
# More relations on Einstein polynomials

* Weight scaling.
* Passage of square-zero variations through linear formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Weight

set_option autoImplicit false

variable {R ι : Type*} [CommRing R] [Algebra ℚ R]

/-- Scaling by weight (supported in nonnegative weights). -/
def scaling (s : R) : PolyRel Unit R R where
  rel d f a := f () = s ^ d.toNat * a ∧ (d < 0 → a = 0)
  zero d := by simp
  rat q := by simp
  add := by
    rintro d f g a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    exact ⟨by beta_reduce; rw [ha, hb, mul_add], fun hd => by rw [ha0 hd, hb0 hd, add_zero]⟩
  mul := by
    rintro d e f g a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    rcases lt_or_ge d 0 with hd | hd
    · simp [ha, ha0 hd]
    rcases lt_or_ge e 0 with he | he
    · simp [hb, hb0 he]
    refine ⟨?_, by omega⟩
    beta_reduce
    rw [ha, hb, Int.toNat_add hd he, pow_add, mul_mul_mul_comm]

lemma scaling_id (s a : R) : (scaling s).rel 0 (fun _ => a) a := by
  simp [scaling]

lemma scaling_Inp (s : R) (j : Inp R) (i : IdI) :
    (scaling s).rel i.weight (fun _ => j.scale s i) (j i) := by
  simp [scaling, Inp.scale]

lemma smul1 {s : R} {a b : ι → R}
    (h : ∀ i, (scaling s).rel 1 (fun _ => a i) (b i)) : a = s • b := by
  funext i
  simpa using (h i).1

lemma smul2 {s : R} {a b : ι → R}
    (h : ∀ i, (scaling s).rel 2 (fun _ => a i) (b i)) : a = (s^2) • b := by
  funext i
  exact (h i).1

open Lean Meta Elab Tactic PolyRel.Tactic in
/-- As `polyrel`, with hints for `scaling`: prefer to relate scaled inputs by slot
weight; assume unchanged terms have weight zero as a last resort. -/
scoped elab "poly_scaling" : tactic => liftMetaTactic (runCore {
  first := fun l _ => do
    let b := (l.beta #[.bvar 0]).headBeta.consumeMData
    return if b.isAppOf ``Inp.scale then some ``scaling_Inp else none
  last := fun _ _ => return some ``scaling_id
})

open DualNumber TrivSqZeroExt

/-- Relate a dual number at a given degree with its coefficient.

* Negative degree: both zero
* 0: first component is coefficient
* 1: pure tangent with given coefficient
* ≥ 2: dual number zero
-/
def lead (R : Type*) [CommRing R] [Algebra ℚ R] : PolyRel Unit R[ε] R where
  rel d f a := ∃ b : R[ε], (scaling ε).rel d f b ∧ b.fst = a
  zero d := ⟨0, (scaling ε).zero d, rfl⟩
  rat q := ⟨_, (scaling ε).rat q, rfl⟩
  add := by
    rintro _ _ _ _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨_, (scaling ε).add hb hc, rfl⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨_, (scaling ε).mul hb hc, rfl⟩

lemma lead_fst {x : R[ε]} {a : R} (h : x.fst = a) :
    (lead R).rel 0 (fun _ => x) a :=
  ⟨x, scaling_id _ _, h⟩

lemma lead_inr (a : R) : (lead R).rel 1 (fun _ => inr a) a := by
  refine ⟨inl a, ⟨?_, by omega⟩, rfl⟩
  change inr a = ε^1 * inl a
  ext <;> simp

lemma lead_snd {x : R[ε]} {a : R} (h : (lead R).rel 1 (fun _ => x) a) : x.snd = a := by
  obtain ⟨b, ⟨h, _⟩, rfl⟩ := h
  change x = ε^1 * b at h
  rw [h, pow_one, DualNumber.snd_mul]
  simp

lemma lead_getVar {x : ι → R[ε]} {a : ι → R}
    (h : ∀ i, (lead R).rel 1 (fun _ => x i) (a i)) : getVar x = a :=
  funext fun i => lead_snd (h i)

lemma lead_zero {x : R[ε]} (a : R) (h : (lead R).rel 2 (fun _ => x) a) : x = 0 := by
  obtain ⟨b, ⟨h, _⟩, _⟩ := h
  change x = ε^2 * b at h
  rw [h]
  simp

open Lean Meta Elab Tactic PolyRel.Tactic in
/-- As `polyrel`, with hints for `lead`: as a last resort recognize pure tangents
(by `inr`) or use `lead_fst`. -/
scoped elab "poly_lead" : tactic => liftMetaTactic (runCore {
  last := fun l _ => do
    let b := (l.beta #[.bvar 0]).headBeta.consumeMData
    if b.isAppOf ``inr then return some ``lead_inr
    return some ``lead_fst
})

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Weight
