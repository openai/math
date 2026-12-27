module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Topo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian

/-!
# Semilinear convention
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Plate]

variable {R S : Type*} [CommRing R] [CommRing S] (g h : GalAbs ℚ)

open Classical in
def skew : Gauss R ≃+* Gauss R :=
  if g ∈ gSub then RingEquiv.refl _ else starRingAut

theorem skew_pos {g : GalAbs ℚ} (hg : g ∈ gSub) (z : Gauss R) :
    skew g z = z := by rw [skew, _root_.ite_eq_left hg]; rfl

theorem skew_neg {g : GalAbs ℚ} (hg : g ∉ gSub) (z : Gauss R) :
    skew g z = star z := by rw [skew, _root_.ite_eq_right hg]; rfl

@[simp] theorem skew_one (z : Gauss R) : skew 1 z = z := skew_pos gSub.one_mem _

@[simp] theorem skew_conj (z : Gauss R) : skew qbarConj z = star z :=
  skew_neg conj_not_mem _

@[simp] theorem im_skew (z : Gauss R) :
    (skew g z).im = (gChar g).val * z.im := by
  rcases Int.units_eq_one_or (gChar g) with hg | hg
  · simp [skew_pos ((gChar_eq_one g).mp hg), hg]
  · have : g ∉ gSub := by rw [← gChar_eq_one, hg]; decide
    simp [skew_neg this, hg]

theorem skew_mul (z : Gauss R) : skew (g * h) z = skew g (skew h z) := by
  classical
  simp only [skew, ← gChar_eq_one, map_mul]
  rcases Int.units_eq_one_or (gChar g) with hg | hg <;>
    rcases Int.units_eq_one_or (gChar h) with hh | hh <;>
    simp [hg, hh, show (-1 : ℤˣ) ≠ 1 from by decide]

@[simp] theorem skew_skew (z : Gauss R) : skew g (skew g z) = z := by
  by_cases hg : g ∈ gSub
  · simp [skew_pos hg]
  simp [skew_neg hg]

@[simp] theorem skew_inv (z : Gauss R) : skew (g⁻¹) z = skew g z := by
  apply (skew g).injective
  rw [skew_skew, ← skew_mul, mul_inv_cancel, skew_one]

@[simp] theorem skew_star (z : Gauss R) : skew g (star z) = star (skew g z) := by
  by_cases hg : g ∈ gSub
  · simp [skew_pos hg]
  simp [skew_neg hg]

@[simp] theorem norm_skew (z : Gauss R) : (skew g z).norm = z.norm := by
  by_cases hg : g ∈ gSub
  · rw [skew_pos hg]
  simp [skew_neg hg]

@[simp] theorem gTrace_skew (z : Gauss R) : gTrace (skew g z) = gTrace z := by
  by_cases hg : g ∈ gSub
  · simp [skew_pos hg]
  simp [skew_neg hg]

@[simp] theorem skew_algebraMap (x : R) :
    skew g (algebraMap R (Gauss R) x) = algebraMap R _ x := by
  by_cases hg : g ∈ gSub
  · simp [skew_pos hg]
  ext <;> simp [skew_neg hg]

@[simp] theorem skew_smul (x : R) (z : Gauss R) : skew g (x • z) = x • skew g z := by
  simp [Algebra.smul_def]

@[simp] theorem gMap_skew (f : R →+* S) (z : Gauss R) :
    gMap f (skew g z) = skew g (gMap f z) := by
  by_cases hg : g ∈ gSub
  · simp [skew_pos hg]
  simp [skew_neg hg]

@[simp] theorem gCast_skew (z : Gauss ℤ) :
    gCast R (skew g z) = skew g (gCast R z) := gMap_skew ..

def skewU : (Gauss R)ˣ ≃* (Gauss R)ˣ := Units.mapEquiv (skew g).toMulEquiv

@[simp] theorem val_skewU (u : (Gauss R)ˣ) : (skewU g u).val = skew g u.val := rfl

@[simp] theorem skewU_neg_unit (u : (Gauss R)ˣ) : skewU g (-u) = -skewU g u :=
  Units.ext (map_neg (skew g) _)

theorem skewU_pos {g : GalAbs ℚ} (hg : g ∈ gSub) (u : (Gauss R)ˣ) :
    skewU g u = u := Units.ext (skew_pos hg _)

theorem skewU_neg {g : GalAbs ℚ} (hg : g ∉ gSub) (u : (Gauss R)ˣ) :
    skewU g u = star u := Units.ext (skew_neg hg _)

theorem skewU_mul (u : (Gauss R)ˣ) : skewU (g * h) u = skewU g (skewU h u) :=
  Units.ext (skew_mul ..)

@[simp] theorem skewU_one (u : (Gauss R)ˣ) : skewU 1 u = u :=
  Units.ext (skew_one _)

@[simp] theorem skewU_conj (u : (Gauss R)ˣ) : skewU qbarConj u = star u :=
  Units.ext (skew_conj _)

@[simp] theorem skewU_skewU (u : (Gauss R)ˣ) : skewU g (skewU g u) = u :=
  Units.ext (skew_skew ..)

@[simp] theorem skewU_inv (u : (Gauss R)ˣ) : skewU (g⁻¹) u = skewU g u :=
  Units.ext (skew_inv ..)

@[simp] theorem skewU_star (u : (Gauss R)ˣ) : skewU g (star u) = star (skewU g u) :=
  Units.ext (skew_star ..)

@[simp] theorem gN_skewU (u : (Gauss R)ˣ) : gN (skewU g u) = gN u :=
  Units.ext (norm_skew ..)

@[simp] theorem gUnits_skewU (f : R →+* S) (u : (Gauss R)ˣ) :
    gUnits f (skewU g u) = skewU g (gUnits f u) := Units.ext (gMap_skew ..)

@[simp] theorem gMod_skew {d D : ℕ} (hd : d ∣ D) (z : Gd D) :
    gMod hd (skew g z) = skew g (gMod hd z) := gMap_skew ..

@[simp] theorem dropLabel_skewU {d D : ℕ} (hd : d ∣ D) (u : GLabel D) :
    dropLabel hd (skewU g u) = skewU g (dropLabel hd u) := gUnits_skewU ..

@[simp] theorem gRed_skew (p : Primes) (n : ℕ) (z : Gauss ℤ_[p]) :
    gRed p n (skew g z) = skew g (gRed p n z) := gMap_skew ..

@[simp] theorem redLabel_skewU (p : Primes) (n : ℕ) (u : (Gauss ℤ_[p])ˣ) :
    redLabel p n (skewU g u) = skewU g (redLabel p n u) := gUnits_skewU ..

@[simp] theorem gRedOne_skew (p : Primes) (z : Gauss ℤ_[p]) :
    gRedOne p (skew g z) = skew g (gRedOne p z) := gMap_skew ..

@[simp] theorem redLabelOne_skewU (p : Primes) (u : (Gauss ℤ_[p])ˣ) :
    redLabelOne p (skewU g u) = skewU g (redLabelOne p u) := gUnits_skewU ..

variable [TopologicalSpace R] [IsTopologicalRing R] {X : Type*} [TopologicalSpace X]

@[fun_prop] theorem continuous_skew {g : X → GalAbs ℚ} {z : X → Gauss R} (hg : Continuous g)
    (hz : Continuous z) : Continuous (fun x => skew (g x) (z x)) := by
  classical
  simp [skew, apply_ite, ite_apply]
  have he : IsClopen {x | g x ∈ gSub} := gSub.isClopen.preimage hg
  exact .if (by rw [he.frontier_eq]; simp) hz hz.star

@[fun_prop] theorem continuous_skewU {g : X → GalAbs ℚ} {u : X → (Gauss R)ˣ} (hg : Continuous g)
    (hu : Continuous u) : Continuous (fun x => skewU (g x) (u x)) := by
  obtain ⟨h1, h2⟩ := Units.continuous_iff.mp hu
  refine Units.continuous_iff.mpr ⟨continuous_skew hg h1, ?_⟩
  simp_rw [← map_inv, val_skewU]
  exact continuous_skew hg h2

@[simp] theorem gEmbed_skew (z : Gauss ℤ) : gEmbed (skew g z) = g (gEmbed z) := by
  by_cases hg : g ∈ gSub
  · rw [skew_pos hg, gEmbed_apply, map_add, map_mul, (mem_gSub _).mp hg]; simp
  rw [skew_neg hg, gEmbed_star, gEmbed_apply]
  simp [gal_gQa hg, conj_gQa]

@[simp] theorem gNorm_skew (z : Gauss ℤ) : gNorm (skew g z) = gNorm z := by
  simp [gNorm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
