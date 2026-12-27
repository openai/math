module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Teichmüller scales at all real depths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink

/-- Split a real-valued character multiplicatively, with the splitting
attaining a prescribed value once. -/
private lemma section_aux {G : Type*} [AddCommGroup G]
    (roots : ∀ x : G, ∀ n : ℕ, 0 < n → ∃ y : G, n • y = x)
    (f : G →+ ℝ) (hf : Function.Surjective f) (x : G) (hx : f x ≠ 0) :
    ∃ g : ℝ →+ G, (∀ b, f (g b) = b) ∧ g (f x) = x := by
  let : DivisibleBy f.ker ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn k
    obtain ⟨y, hy⟩ := roots k n (Nat.pos_of_ne_zero hn)
    exact ⟨⟨y, by
      change f y = 0
      have : f (n • y) = 0 := hy ▸ k.prop
      simpa [nsmul_eq_mul, hn] using (map_nsmul f n y).symm.trans this⟩, Subtype.ext hy⟩)
  let := AddGroup.divisibleByIntOfDivisibleByNat f.ker
  let i : f.ker × ℤ →+ G := f.ker.subtype.coprod (zmultiplesHom _ x)
  have hi : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨k,n⟩ h
    change k.1 + n • x = 0 at h
    have h' := congrArg f h
    rw [map_add, map_zsmul, map_zero, show f k = 0 from k.prop,
      zero_add, zsmul_eq_mul] at h'
    have : n = 0 := by simpa [hx] using h'
    subst n
    rw [zero_smul, add_zero] at h
    exact Prod.ext (Subtype.ext h) rfl
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible f.ker).extension_property_addMonoidHom
    i hi (AddMonoidHom.fst _ _)
  have hg' (k : f.ker) (n : ℤ) : g (k + n • x) = k := AddMonoidHom.ext_iff.mp hg (k,n)
  let h : G →+ G := AddMonoidHom.id _ - f.ker.subtype.comp g
  have hh : f.ker ≤ h.ker := by
    intro k hk
    change k - (g k : G) = 0
    simpa [sub_eq_zero] using congrArg Subtype.val (hg' ⟨k,hk⟩ 0).symm
  let g' := f.liftOfSurjective hf ⟨h,hh⟩
  have hg'' (y : G) : g' (f y) = h y := by simp [g', AddMonoidHom.liftOfSurjective]
  refine ⟨g', fun b => ?_, ?_⟩
  · obtain ⟨y,rfl⟩ := hf b
    rw [hg'']
    change f (y - (g y : G)) = _
    rw [map_sub, show f (g y) = 0 from (g y).prop, sub_zero]
  · rw [hg'']
    change x - (g x : G) = x
    rw [show g x = 0 by simpa using hg' 0 1]
    simp

variable (p : Nat.Primes)

open Additive in
lemma section_exists :
    ∃ g : ℝ → CPlus p,
      (∀ a b, g (a+b) = g a * g b) ∧
      (∀ b, ‖g b‖ = Real.exp (-b)) ∧
      g (Real.log p) = p := by
  let f : Additive (CPlus p)ˣ →+ ℝ :=
    { toFun := fun x => -Real.log ‖x.toMul.val‖
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [toMul_add, Units.val_mul, norm_mul, ← neg_add]
        rw [Real.log_mul] <;> simp }
  let x := ofMul (Units.mk0 (p : CPlus p) (Nat.cast_ne_zero.mpr p.2.ne_zero))
  have h : f x = Real.log p := by simp [f, x, CPlus.norm_p]
  have roots : ∀ y : Additive (CPlus p)ˣ, ∀ n : ℕ, 0 < n → ∃ z, n • z = y := by
    intro y n hn
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq y.toMul.val hn
    have hz' : z ≠ 0 := fun hz' => y.toMul.ne_zero (hz.symm.trans (by rw [hz', zero_pow hn.ne']))
    exact ⟨ofMul (Units.mk0 z hz'), toMul.injective (Units.ext hz)⟩

  have hf : Function.Surjective f := by
    intro b
    obtain ⟨y,hy⟩ := CPlus.exists_norm_eq p (Real.exp_pos (-b)).le
    have hz : y ≠ 0 := norm_pos_iff.mp (hy.symm ▸ Real.exp_pos _)
    exact ⟨ofMul (Units.mk0 y hz), by simp [f, hy]⟩
  obtain ⟨g,hg,hx⟩ := section_aux roots f hf x (h.trans_ne (logp_pos p).ne')
  · exact ⟨fun b => (g b).toMul.val, fun a b => by simp, fun b => by
      have : Real.log ‖(g b).toMul.val‖ = -b := neg_eq_iff_eq_neg.mp (hg b)
      rw [← this, Real.exp_log]; simp,
      by beta_reduce; rw [← h, hx]; rfl⟩

/-- A compatible system of scalars with specified real valuations.
The value at log p is p itself. -/
def hue : ℝ → CPlus p := (section_exists p).choose

lemma hue_add (a b : ℝ) : hue p (a + b) = hue p a * hue p b :=
  (section_exists p).choose_spec.1 ..

lemma norm_hue (b : ℝ) : ‖hue p b‖ = Real.exp (-b) :=
  (section_exists p).choose_spec.2.1 ..

lemma hue_ne_zero (b : ℝ) : hue p b ≠ 0 := norm_pos_iff.mp (by rw [norm_hue]; positivity)

@[simp] lemma hue_log : hue p (Real.log p) = p :=
  (section_exists p).choose_spec.2.2

@[simp] lemma hue_zero : hue p 0 = 1 :=
  mul_right_cancel₀ (hue_ne_zero p 0) (by rw [← hue_add, add_zero, one_mul])

lemma hue_neg (b : ℝ) : hue p (-b) = (hue p b)⁻¹ :=
  mul_right_cancel₀ (hue_ne_zero p b) (by rw [← hue_add, neg_add_cancel, hue_zero,
    inv_mul_cancel₀ (hue_ne_zero p b)])

lemma hue_nat_mul (n : ℕ) (b : ℝ) : hue p (n * b) = hue p b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hue_add, ih, pow_succ]

lemma tilt_hue_exists (b : ℝ) :
    ∃ x : Tilt p (CPlus p), ∀ j : ℤ, Tilt.sharp (Tilt.phi j x) = hue p ((p:ℝ)^j * b⁺) := by
  apply Tilt.all_surj
  · intro j
    rw [← hue_nat_mul, add_comm, zpow_add₀ (p_pos p).ne', zpow_one, mul_assoc]
  · intro j
    rw [norm_hue, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (pz_pos p _).le (posPart_nonneg _)

def veil (b : ℝ) : Tilt p (CPlus p) := (tilt_hue_exists p b).choose

lemma sharp_phi_veil (b : ℝ) (j : ℤ) :
    Tilt.sharp (Tilt.phi j (veil p b)) = hue p ((p:ℝ)^j * b⁺) :=
  (tilt_hue_exists p b).choose_spec ..

lemma sharp_veil (b : ℝ) : Tilt.sharp (veil p b) = hue p b⁺ := by
  simpa using sharp_phi_veil p b 0

lemma norm_veil (b : ℝ) : ‖veil p b‖ = Real.exp (-b⁺) := by
  rw [← Tilt.norm_sharp, sharp_veil, norm_hue]

lemma veil_ne_zero (b : ℝ) : veil p b ≠ 0 := norm_pos_iff.mp (by rw [norm_veil]; positivity)

variable {A : Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
  [FontFrame p A]

lemma algebraMap_veil_dvd (b : ℝ) (x : Tilt p A) :
    algebraMap _ _ (veil p b) ∣ x ↔ Deep b x := by
  rw [Tilt.algebraMap_dvd, norm_veil, posPart_def, neg_sup, neg_zero,
    Real.exp_strictMono.monotone.map_min, Real.exp_zero, le_min_iff, and_iff_left (Tilt.norm_le_one x)]
  rfl

open Font

/-- Θ on the positive part of the real parameter. -/
def shade (b : ℝ) : Ink p := teich (veil p b)

@[simp] lemma lead_shade (b : ℝ) : lead (shade p b) = veil p b := lead_teich _

lemma shade_ne_zero (b : ℝ) : shade p b ≠ 0 :=
  fun h => veil_ne_zero p b (by rw [← lead_shade, h, map_zero])

lemma ghost_shade (b : ℝ) (j : ℤ) : ghost j (shade p b) = hue p ((p:ℝ)^j * b⁺) := by
  rw [shade, ghost_teich, sharp_phi_veil]

lemma norm_ghost_shade (b : ℝ) (j : ℤ) :
    ‖ghost j (shade p b)‖ = Real.exp (-((p:ℝ)^j * b⁺)) := by
  rw [ghost_shade, norm_hue]

lemma ghost_zero_shade (b : ℝ) : ghost 0 (shade p b) = hue p b⁺ := by
  simp [ghost_shade]

lemma mul_posPart {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    a * b⁺ = (a * b)⁺ := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ ha, mul_zero]

lemma phi_shade (j : ℤ) (b : ℝ) : phi j (shade p b) = shade p ((p:ℝ)^j * b) := by
  apply ext_ghost; intro i
  rw [ghost_phi, ghost_shade, ghost_shade, zpow_add₀ (p_pos p).ne', mul_assoc,
    mul_posPart (pz_pos p _).le]

lemma shade_of_nonpos {b : ℝ} (hb : b ≤ 0) : shade p b = 1 := by
  apply ext_ghost; intro i
  rw [ghost_shade, posPart_of_nonpos hb, mul_zero, hue_zero, map_one]

@[simp] lemma shade_zero : shade p 0 = 1 := shade_of_nonpos p le_rfl

@[simp] lemma shade_posPart (b : ℝ) : shade p b⁺ = shade p b := by
  apply ext_ghost; simp [ghost_shade]

lemma shade_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    shade p (a+b) = shade p a * shade p b := by
  apply ext_ghost; intro i
  rw [map_mul, ghost_shade, ghost_shade, ghost_shade,
    posPart_of_nonneg (add_nonneg ha hb), posPart_of_nonneg ha, posPart_of_nonneg hb,
    mul_add, hue_add]

lemma shade_nat_mul (n : ℕ) (b : ℝ) :
    shade p (n*b) = shade p b ^ n := by
  apply ext_ghost; intro i
  rw [map_pow, ghost_shade, ghost_shade, ← mul_posPart (Nat.cast_nonneg _),
    mul_left_comm, hue_nat_mul]

lemma shade_dvd {a b : ℝ} (h : a ≤ b) : shade p a ∣ shade p b := by
  have hp := sub_nonneg.mpr (show a⁺ ≤ b⁺ from max_le_max h le_rfl)
  exact ⟨shade p (b⁺-a⁺), by rw [← shade_posPart p a, ← shade_add p (posPart_nonneg a) hp,
    add_sub_cancel, shade_posPart]⟩

lemma digit_shade_smul (b : ℝ) (x : Font p A) (i : ℕ) :
    (shade p b • x).digit i = veil p b • x.digit i :=
  digit_teich_smul _ _ _

variable {p}
variable {M N : Type*} [AddCommGroup M] [Module (Ink p) M]
  [AddCommGroup N] [Module (Ink p) N]

def shifter (p : Nat.Primes) (b : ℝ) {M : Type*} [AddCommGroup M] [Module (Ink p) M] :
    M →ₗ[Ink p] M := DistribSMul.toLinearMap _ _ (shade p b)

@[simp] lemma shifter_apply (b : ℝ) (x : M) : shifter p b x = shade p b • x := rfl

variable {U V : Submodule (Ink p) M} {x : M} {a b : ℝ}

/-- Shift a submodule by a nonnegative duration (negative truncates to 0). -/
def slide (b : ℝ) (U : Submodule (Ink p) M) : Submodule (Ink p) M :=
  U.map (shifter p b)

open scoped Pointwise

lemma slide_def : slide b U = shade p b • U := rfl

lemma mem_slide : x ∈ slide b U ↔ ∃ y ∈ U, shade p b • y = x := Iff.rfl

lemma mem_slide_top : x ∈ slide b (⊤ : Submodule (Ink p) M) ↔ ∃ y, shade p b • y = x := by
  simp [mem_slide]

lemma mem_slide_of_mem (b : ℝ) (hx : x ∈ U) : shade p b • x ∈ slide b U := ⟨_,hx,rfl⟩

lemma slide_mono (b : ℝ) (h : U ≤ V) : slide b U ≤ slide b V :=
  Submodule.map_mono h

lemma slide_le_iff :
    slide b U ≤ V ↔ ∀ x ∈ U, shade p b • x ∈ V := by
  rw [slide, Submodule.map_le_iff_le_comap]
  rfl

lemma slide_le : slide b U ≤ U := slide_le_iff.mpr fun _ => U.smul_mem _

lemma slide_anti (h : a ≤ b) (U : Submodule (Ink p) M) : slide b U ≤ slide a U := by
  obtain ⟨c,hc⟩ := shade_dvd p h
  rw [slide_le_iff, hc]
  simp_rw [mul_smul]
  exact fun _ hx => mem_slide_of_mem _ (U.smul_mem _ hx)

@[simp] lemma slide_zero : slide 0 U = U := by rw [slide_def, shade_zero, one_smul]

lemma slide_of_nonpos (hb : b ≤ 0) : slide b U = U := by
  rw [slide_def, shade_of_nonpos _ hb, one_smul]

@[simp] lemma slide_posPart : slide b⁺ U = slide b U := by
  rw [slide_def, slide_def, shade_posPart]

lemma slide_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    slide (a+b) U = slide a (slide b U) := by
  simp only [slide_def, shade_add _ ha hb, mul_smul]

lemma map_slide (f : M →ₗ[Ink p] N) :
    (slide b U).map f = slide b (U.map f) := by
  unfold slide
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext; simp

lemma slide_sup :
    slide b (U ⊔ V) = slide b U ⊔ slide b V := Submodule.map_sup _ _ _

lemma slide_inf (h : IsSMulRegular M (shade p b)) :
    slide b (U ⊓ V) = slide b U ⊓ slide b V :=
  Submodule.map_inf _ h

lemma slide_prod {V : Submodule (Ink p) N} :
    slide b (U.prod V) = (slide b U).prod (slide b V) := by
  ext ⟨x,y⟩
  simp only [mem_slide, Submodule.mem_prod, Prod.exists, Prod.smul_mk, Prod.mk.injEq]
  exact ⟨fun ⟨x,y,⟨hx,hy⟩,hx',hy'⟩ => ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩,
    fun ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ => ⟨x,y,⟨hx,hy⟩,hx',hy'⟩⟩

lemma slide_le_slide (h : IsSMulRegular M (shade p b)) :
    slide b U ≤ slide b V ↔ U ≤ V :=
  Submodule.map_le_map_iff_of_injective (f := shifter p b (M := M)) h _ _

lemma shade_smul_mem_slide (h : IsSMulRegular M (shade p b)) :
    shade p b • x ∈ slide b U ↔ x ∈ U :=
  ⟨fun ⟨_,hy,hy'⟩ => h hy' ▸ hy, mem_slide_of_mem b⟩

lemma slide_pi {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (Ink p) (M i)]
    (V : ∀ i, Submodule (Ink p) (M i)) :
    slide b (Submodule.pi Set.univ V) = Submodule.pi Set.univ (fun i => slide b (V i)) := by
  ext x
  simp only [mem_slide, Submodule.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun ⟨y,hy,h⟩ i => ⟨_,hy i,congrFun h i⟩, fun h => by
    choose y hy hy' using h
    exact ⟨y,hy,funext hy'⟩⟩

end Ink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
