module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.BanRat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Index

/-!
# Rational scalars on lattice maps

The denominator of dividing by n on X is dim(X) log(n). Thus the
category of lattices is rational linear, and D(f) ≤ D(nf) +
min(dim X, dim Y) log(n). Later improved to the denominator
inequality with the rank of f by factoring through the image.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

variable {P : Probe.{u}} [P.Saturated] (X Y : Lat P)

omit [P.Saturated] in
private theorem preimage_eq_image {A B : P.RAb} (f : A ⟶ B) (g : B ⟶ A)
    (h : f ≫ g = 𝟙 _) (h' : g ≫ f = 𝟙 _) (S : B.Part) :
    S.preimage f = S.image g := by
  apply le_antisymm
  · intro U x hx
    simpa only [← RAb.comp_apply, h, RAb.id_apply] using Part.mem_image g (show S (f x) from hx)
  · rw [Part.image_le_iff_le_preimage]
    intro U y hy
    change S (f (g y))
    rwa [← RAb.comp_apply, h', RAb.id_apply]

theorem D_inv_natCast (n : ℕ) (hn : 0 < n) :
    D X X ((n : ℚ)⁻¹ • 𝟙 _) = ENNReal.ofReal (X.dim * Real.log n) := by
  let f := (n : ℚ)⁻¹ • 𝟙 X.arch
  have hf : n • f.hom = 𝟙 _ := by
    rw [← Ban.nsmul_hom, ← Nat.cast_smul_eq_nsmul ℚ]
    simp [f, ← mul_smul, hn.ne']
  rw [D, ← X.index n hn, preimage_eq_image f.hom (n • 𝟙 _) (by simpa) (by simpa)]

theorem D_div_left (f : X.arch ⟶ Y.arch) (n : ℕ) (hn : 0 < n) :
    D X Y f ≤ D X Y (n • f) + ENNReal.ofReal (X.dim * Real.log n) := by
  rw [← D_inv_natCast X n hn, add_comm]
  convert D_comp X X Y ((n : ℚ)⁻¹ • 𝟙 _) (n • f) using 2
  rw [Linear.smul_comp, Category.id_comp, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul]
  simp [hn.ne']

theorem D_div_right (f : X.arch ⟶ Y.arch) (n : ℕ) (hn : 0 < n) :
    D X Y f ≤ D X Y (n • f) + ENNReal.ofReal (Y.dim * Real.log n) := by
  rw [← D_inv_natCast Y n hn]
  convert D_comp X Y Y (n • f) ((n : ℚ)⁻¹ • 𝟙 _) using 2
  rw [Linear.comp_smul, Category.comp_id, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul]
  simp [hn.ne']

variable {X Y}

theorem rational_of_nsmul {f : X.arch ⟶ Y.arch} {n : ℕ} (hn : 0 < n)
    (h : Rational X Y (n • f)) : Rational X Y f where
  ne_top := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨h.ne_top, ENNReal.ofReal_ne_top⟩) (D_div_left X Y f n hn)
  maps := by
    intro U x hx
    change Y.QL (f.hom x)
    apply QL_of_nsmul hn
    simpa using h.maps hx

theorem Rational.smul {f : X.arch ⟶ Y.arch} (hf : Rational X Y f) (q : ℚ) :
    Rational X Y (q • f) := by
  apply rational_of_nsmul q.den_pos
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
  exact (rationalAddSubgroup X Y).zsmul_mem hf q.num

instance : Linear ℚ (Lat P) where
  homModule X Y :=
    letI : SMul ℚ (X ⟶ Y) := ⟨fun q f ↦ ⟨_, f.rational.smul q⟩⟩
    Function.Injective.module ℚ (M := X.arch ⟶ Y.arch)
      ⟨⟨fun f ↦ f.arch, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ hom_ext) (fun _ _ ↦ rfl)
  smul_comp _ _ _ q f g := hom_ext (Linear.smul_comp _ _ _ q f.arch g.arch)
  comp_smul _ _ _ f q g := hom_ext (Linear.comp_smul _ _ _ f.arch q g.arch)

@[simp] theorem smul_arch (q : ℚ) (f : X ⟶ Y) : (q • f).arch = q • f.arch := rfl

theorem denom_div_left (f : X ⟶ Y) (n : ℕ) (hn : 0 < n) :
    f.denom ≤ (n • f).denom + ENNReal.ofReal (X.dim * Real.log n) :=
  D_div_left X Y f.arch n hn

theorem denom_div_right (f : X ⟶ Y) (n : ℕ) (hn : 0 < n) :
    f.denom ≤ (n • f).denom + ENNReal.ofReal (Y.dim * Real.log n) :=
  D_div_right X Y f.arch n hn

theorem denom_smul_of_integral (q : ℚ) {f : X ⟶ Y} (hf : f.Integral) :
    (q • f).denom = ((q.den : ℚ)⁻¹ • f).denom := by
  let g := (q.den : ℚ)⁻¹ • f
  have h₁ : q.num • g = q • f := by
    dsimp only [g]
    rw [← Int.cast_smul_eq_zsmul ℚ, ← mul_smul, ← div_eq_mul_inv, Rat.num_div_den]
  have h₂ : (q.den : ℤ) • g = f := by
    dsimp only [g]
    rw [← Int.cast_smul_eq_zsmul ℚ, ← mul_smul]
    simp
  apply le_antisymm
  · rw [← h₁]; exact denom_zsmul ..
  · obtain ⟨a,b,h⟩ := q.isCoprime_num_den
    have e : g = a • (q • f) + b • f := calc
      _ = (a*q.num + b*q.den) • g := by rw [h, one_smul]
      _ = _ := by rw [add_smul, mul_smul, mul_smul, h₁, h₂]
    change g.denom ≤ _
    rw [e]
    refine (denom_add ..).trans ?_
    rw [(hf.zsmul b).denom_eq_zero, add_zero]
    exact denom_zsmul ..

theorem denom_smul_id (q : ℚ) (X : Lat P) :
    (q • 𝟙 X).denom = ENNReal.ofReal (X.dim * Real.log q.den) :=
  (denom_smul_of_integral q (integral_id X)).trans (D_inv_natCast X q.den q.den_pos)

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
