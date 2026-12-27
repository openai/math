module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Runway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Fly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Weave

/-!
# The actual cocycles of a job
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Esis Esis.Param Esis.Polar Patch
open Nat (Primes)

lemma sums {A B ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [Fintype ι]
    {x : ι → A} {y : ι → B} (P : A → B → Prop) (zero : P 0 0)
    (add : ∀ {a b c d}, P a b → P c d → P (a+c) (b+d)) (h : ∀ i, P (x i) (y i)) :
    P (∑ i, x i) (∑ i, y i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i) ih

lemma rinse_total {A B ι I G : Type*} [CommRing A] [CommRing B] [Fintype ι]
    (f : A →+* B) (w : ι → G → I → A) :
    rinse f (∑ i, w i) = ∑ i, rinse f (w i) := by
  ext
  simp [rinse]

namespace Job

variable {E : EC ℚ} {p : Primes} {t : Style} {B M D c d : ℕ}

theorem dvd (j : Job E p t B M D c d) : p.val ∣ D := j.dv.trans j.yard.right

theorem rising (j : Job E p t B M D c d) (n) :
    Job E p t B (rise p M n) (rise p D n) c d := by
  rw [rises, rises]
  exact j.mul _ (pow_pos p.prop.pos _)
    ((j.yard.coprime.of_dvd_right j.dv).pow_right _)
    ((j.left.coprime.of_dvd_right j.dvd).pow_right _)
    ((j.right.coprime.of_dvd_right j.dvd).pow_right _)

variable [NeZero D] (j : Job E p t B M D c d)

abbrev stair : Stair p := j.yard.stair j.dv

def swan (P : Pin E) : Swan j.stair E :=
  ⟨P.swan t j.yard.band⟩

def tail : Tail j.stair where
  l := ⟨c,j.left.gt,j.left.safe,fun n => (j.rising n).left.coprime⟩
  r := ⟨d,j.right.gt,j.right.safe,fun n => (j.rising n).right.coprime⟩

def kite (i : Tile B) : Kite j.tail := j.yard.kite j.dv j.tail i

variable [NeZero B] {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]

structure Fellow (P : Pin E) (χ : Γ →* R) (z : Γ → E.cofShape → R) : Prop where
  continuous : Continuous z
  law : Law (E.gear p χ) z
  tower : ∃ w : Tile B → Γ → E.cofShape → R, (∀ i, Flies (j.swan P).pose (j.kite i) χ (w i)) ∧ z = ∑ i, w i

variable {χ : Γ →* R}

variable {j} in
lemma Fellow.map {P : Pin E} {z} (hz : j.Fellow P χ z)
    {A : Type} [CommRing A] [TopologicalSpace A] [Algebra ℤ_[p] A]
    {ψ : Γ →* A} (f : R →ₐ[ℤ_[p]] A)
    (hc : Continuous f) (h : ∀ g, f (χ g) = ψ g) :
    j.Fellow P ψ (rinse f z) := by
  constructor
  · exact continuous_pi fun i => hc.comp ((continuous_apply i).comp hz.continuous)
  · rw [show ψ = pushC f.toRingHom χ from (MonoidHom.ext h).symm, ← E.pushM_gear]
    exact hz.law.map_ring _
  · obtain ⟨w,hw,rfl⟩ := hz.tower
    exact ⟨_, fun i => (hw i).map f hc h, rinse_total f.toRingHom w⟩

theorem fellow [NeZero M] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [IsLinearTopology R R] (P : Pin E) (ht : Turns p M χ) :
    ∃ z, j.Fellow P χ z := by
  choose z hz using fun i => Flies.exist (j.swan P).pose (j.kite i) ht j.yard.right
  exact ⟨_, Finset.sum_induction _ _ (fun _ _ => Continuous.add) continuous_const
      (fun i _ => (hz i).continuous),
    Finset.sum_induction _ _ (fun _ _ => Law.add) Law.zero (fun i _ => (hz i).law),
    z,hz,rfl⟩

end Job
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
