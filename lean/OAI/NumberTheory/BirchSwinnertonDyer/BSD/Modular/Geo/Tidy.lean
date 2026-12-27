module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskExpand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Laurent

/-!
# Bounded Laurent series around a cusp
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Modular.Geo

open Common GF
open scoped LaurentSeries PowerSeries Pointwise

open HahnSeries

/-- This Laurent series has "relatively totally bounded" coefficients:
an element of Disk after multiplying by a power of X. -/
def Tidy (q : Nat.Primes) (s : ℂ⸨X⸩) : Prop :=
  RelTB (Set.range fun i => atPlace q (s.coeff i))

variable {q : Nat.Primes} {s : ℂ⸨X⸩}

namespace Disk

def laurent : Disk q →ₐ[ℂ] ℂ⸨X⸩ :=
  (toLaurent ℂ).comp complexSeries

lemma laurent_eq (x : Disk q) : laurent x = ↑(complexSeries x) := rfl

lemma laurent_inj : Function.Injective (laurent (q := q)) :=
  (toLaurent_injective _).comp complexSeries_injective

lemma laurent_coeff (x : Disk q) (i : ℕ) :
    atPlace q ((laurent x).coeff i) = coeff i x := by
  rw [laurent_eq,LaurentSeries.coeff_coe_powerSeries,coeff_complexSeries]
  exact RingEquiv.apply_symm_apply _ _

lemma laurent_neg (x : Disk q) (i : ℤ) (hi : i < 0) :
    (laurent x).coeff i = 0 := by
  rw [laurent_eq,PowerSeries.coeff_coe,_root_.ite_eq_left hi]

lemma laurent_order (x : Disk q) : 0 ≤ (laurent x).orderTop :=
  le_orderTop_iff_forall.mpr (fun i hi => laurent_neg x i (WithTop.coe_lt_coe.mp hi))

lemma laurent_X : laurent (X (q := q)) = single 1 1 := by
  rw [laurent_eq,complexSeries_X,PowerSeries.coe_X]

lemma laurent_X_pow (n : ℕ) : laurent ((X (q := q)) ^ n) = single (n : ℤ) 1 := by
  rw [map_pow,laurent_X,single_pow]
  simp

lemma tidy_laurent (x : Disk q) : Tidy q (laurent x) :=
  (x.relTB.insert 0).subset (by
    rintro _ ⟨i,rfl⟩
    rcases lt_or_ge i 0 with hi|hi
    · exact Set.mem_insert_iff.mpr (Or.inl (by dsimp; rw [laurent_neg x i hi,map_zero]))
    · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      exact Set.mem_insert_of_mem _ ⟨j,(laurent_coeff x j).symm⟩)

lemma norm_laurent_coeff_le (x : Disk q) (i : ℤ) :
    ‖atPlace q ((laurent x).coeff i)‖ ≤ ‖x‖ := by
  rcases lt_or_ge i 0 with hi|hi
  · simp [laurent_neg x i hi]
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [laurent_coeff]
    exact norm_coeff_le x j

lemma norm_le_laurent {x : Disk q} {r : ℝ} :
    ‖x‖ ≤ r ↔ ∀ i, ‖atPlace q ((laurent x).coeff i)‖ ≤ r := by
  refine ⟨fun h i => (norm_laurent_coeff_le _ _).trans h,
    fun h => norm_le.mpr (fun i => ?_)⟩
  simpa only [laurent_coeff] using h i

lemma laurent_mk (c : ℕ → Cp q) (h : RelTB (Set.range c)) (s : ℂ⸨X⸩)
    (ho : 0 ≤ s.orderTop) (hc : ∀ i : ℕ, atPlace q (s.coeff i) = c i) :
    laurent (mk c h) = s := by
  ext i
  rcases lt_or_ge i 0 with hi|hi
  · rw [laurent_neg _ _ hi]
    exact (le_orderTop_iff_forall.mp ho i (WithTop.coe_lt_coe.mpr hi)).symm
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    apply (atPlace q).injective
    rw [laurent_coeff,coeff_mk,hc]

end Disk

namespace Tidy

lemma relTB (h : Tidy q s) : RelTB (Set.range fun i => atPlace q (s.coeff i)) := h

lemma disk (h : Tidy q s) (ho : 0 ≤ s.orderTop) :
    ∃ x : Disk q, Disk.laurent x = s :=
  ⟨_, Disk.laurent_mk (fun i => atPlace q (s.coeff i))
    (h.relTB.subset (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)) s ho fun _ => rfl⟩

lemma dilate_iff (n : ℕ) [NeZero n] : Tidy q (dilate n s) ↔ Tidy q s := by
  constructor
  · intro h
    exact h.relTB.subset (by
      rintro _ ⟨i,rfl⟩
      exact ⟨(n:ℤ)*i,congrArg _ (dilate_coeff_mul _ _ _)⟩)
  · intro h
    apply (h.relTB.insert 0).subset
    rintro _ ⟨i,rfl⟩
    simp only [dilate_coeff]
    split
    · exact Set.mem_insert_of_mem _ ⟨_,rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (map_zero _))

lemma shift_iff (i : ℤ) : Tidy q (single i 1 * s) ↔ Tidy q s := by
  simp only [Tidy,coeff_single_mul,one_mul]
  constructor
  · intro h
    exact h.subset (by rintro _ ⟨k,rfl⟩; exact ⟨k+i,by simp⟩)
  · intro h
    exact h.subset (by rintro _ ⟨k,rfl⟩; exact ⟨_,rfl⟩)

lemma shifted (h : Tidy q s) :
    ∃ n : ℕ, ∃ x : Disk q, Disk.laurent x = single (n:ℤ) 1 * s := by
  refine ⟨s.order.natAbs, ((shift_iff _).mpr h).disk ?_⟩
  by_cases h : s = 0
  · simp [h]
  rw [orderTop_mul,orderTop_single one_ne_zero,
    ← order_eq_orderTop_of_ne_zero h,← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr (by omega)

end Tidy

namespace DiskFrac

local notation "ι" => algebraMap (Disk q) (DiskFrac q)

lemma complexLaur_disk' (x : Disk q) :
    complexLaur (ι x) = Disk.laurent x := complexLaur_disk x

lemma tidy_iff (z : DiskFrac q) :
    Tidy q (complexLaur z) ↔ ∃ n : ℕ, ∃ x, ι x = ι (Disk.X ^ n) * z := by
  constructor
  · intro h
    obtain ⟨n,x,hx⟩ := h.shifted
    have i : Function.Injective (complexLaur (q := q)) := complexLaur.injective
    exact ⟨n,x,i (by
      rw [map_mul,complexLaur_disk',complexLaur_disk',Disk.laurent_X_pow,hx])⟩
  · rintro ⟨n,x,hx⟩
    apply (Tidy.shift_iff n).mp
    rw [← Disk.laurent_X_pow (q := q) n, ← complexLaur_disk', ← map_mul,
      ← hx, complexLaur_disk']
    exact Disk.tidy_laurent _

lemma norm_le_tidy {z : DiskFrac q} (h : Tidy q (complexLaur z)) {r : ℝ} :
    ‖z‖ ≤ r ↔ ∀ i, ‖atPlace q ((complexLaur z).coeff i)‖ ≤ r := by
  obtain ⟨n,x,hx⟩ := (tidy_iff _).mp h
  have hz : ‖x‖ = ‖z‖ := by rw [←norm_disk,hx]; simp
  rw [←hz,Disk.norm_le_laurent,←complexLaur_disk',hx,map_mul,complexLaur_disk',Disk.laurent_X_pow]
  simp only [coeff_single_mul,one_mul]
  exact ⟨fun h i => by simpa using h (i+n), fun h i => h _⟩

end DiskFrac

open DiskFrac

lemma Tidy.frac (h : Tidy q s) : ∃ x : DiskFrac q, complexLaur x = s := by
  obtain ⟨n,x,hx⟩ := h.shifted
  refine ⟨algebraMap _ _ x / algebraMap (Disk q) _ (Disk.X ^ n), ?_⟩
  rw [map_div₀,complexLaur_disk',complexLaur_disk',Disk.laurent_X_pow,hx]
  exact mul_div_cancel_left₀ _ (by simp)

/-! ### Disk motions: dilation and rotation -/

/-- Factor an algebra hom through an injective one. -/
lemma factor_through {R A B L : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Semiring L] [Algebra R A] [Algebra R B] [Algebra R L]
    (f : A →ₐ[R] L) (g : B →ₐ[R] L) (hi : Function.Injective g)
    (h : ∀ a, ∃ b, g b = f a) :
    ∃ e : A →ₐ[R] B, ∀ a, g (e a) = f a := by
  choose e he using h
  exact ⟨{
    toFun := e
    map_zero' := hi (by rw [he,map_zero,map_zero])
    map_one' := hi (by rw [he,map_one,map_one])
    map_add' _ _ := hi (by rw [he,map_add,map_add,he,he])
    map_mul' _ _ := hi (by rw [he,map_mul,map_mul,he,he])
    commutes' _ := hi (by rw [he,f.commutes,g.commutes])
  },he⟩

namespace Disk

private lemma motion (f : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)
    (h : ∀ x : Disk q, ∃ y : Disk q, laurent y = f (laurent x)) :
    ∃ e : Disk q →ₐ[Cp q] Disk q, ∀ x, laurent (e x) = f (laurent x) := by
  obtain ⟨e,he⟩ := factor_through (f.comp laurent) laurent laurent_inj h
  suffices ht : ∀ a : Cp q, e (algebraMap _ _ a) = algebraMap _ _ a from
    ⟨{e with commutes' := ht},he⟩
  intro a
  obtain ⟨a,rfl⟩ := (atPlace q).surjective a
  rw [from_arch,e.commutes]

section

variable (n : ℕ) [NeZero n]

private lemma dil_exists :
    ∃ e : Disk q →ₐ[Cp q] Disk q, ∀ x, laurent (e x) = GF.dilate n (laurent x) := by
  refine motion _ fun x => ((Tidy.dilate_iff n).mpr (tidy_laurent x)).disk ?_
  rw [dilate_order]
  have ho := laurent_order x
  generalize (laurent x).orderTop = t at *
  cases t
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (mul_nonneg (Int.natCast_nonneg _) (WithTop.coe_le_coe.mp ho))

/-- `X ↦ X^n`, `n ≠ 0`. -/
@[no_expose]
def dilate : Disk q →ₐ[Cp q] Disk q := (dil_exists n).choose

lemma laurent_dilate (x : Disk q) :
    laurent (dilate n x) = GF.dilate n (laurent x) :=
  (dil_exists n).choose_spec x

lemma dilate_X : dilate n (X (q := q)) = X ^ n := by
  apply laurent_inj
  rw [laurent_dilate,laurent_X,laurent_X_pow,dilate_single,mul_one]

lemma coeff_dilate_mul (x : Disk q) (i : ℕ) : coeff (n*i) (dilate n x) = coeff i x := by
  rw [←laurent_coeff,laurent_dilate,Nat.cast_mul,dilate_coeff_mul,laurent_coeff]

lemma coeff_dilate (x : Disk q) (i : ℕ) :
    coeff i (dilate n x) = if n ∣ i then coeff (i/n) x else 0 := by
  split
  · rename_i h
    rw [← coeff_dilate_mul n x,Nat.mul_div_cancel' h]
  · rename_i h
    rw [← laurent_coeff,laurent_dilate,dilate_coeff_vanish,map_zero]
    exact_mod_cast h

lemma norm_dilate (x : Disk q) : ‖dilate n x‖ = ‖x‖ := by
  apply le_antisymm
  · apply norm_le.mpr
    intro i
    rw [coeff_dilate]
    split
    · exact norm_coeff_le _ _
    · simp
  · exact norm_le.mpr fun i => by simpa [coeff_dilate_mul] using norm_coeff_le (dilate n x) (n*i)

lemma dilate_injective : Function.Injective (dilate (q := q) n) := by
  intro x y h
  exact ext fun i => by rw [← coeff_dilate_mul n,h,coeff_dilate_mul]

end

section

variable (c : ℂˣ)

private lemma rot_exists (h : ‖atPlace q c‖ ≤ 1) :
    ∃ e : Disk q →ₐ[Cp q] Disk q, ∀ x, laurent (e x) = scale c (laurent x) := by
  have ht : RelTB (Set.range fun i : ℕ => (atPlace q c)^i) :=
    ((RelTB.finite (Set.finite_singleton (atPlace q c))).ringClosure
      (by rintro _ rfl; exact h)).subset (by
        rintro _ ⟨i,rfl⟩
        exact (Subring.closure ({atPlace q c} : Set (Cp q))).pow_mem (Subring.subset_closure (Set.mem_singleton _)) i)
  refine motion (scale c).toAlgHom fun x => ?_
  refine ⟨_, laurent_mk (fun i => coeff i x * (atPlace q c)^i)
    ((x.relTB.mul ht).subset ?_) (scale c (laurent x)) ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_, ⟨i,rfl⟩, _, ⟨i,rfl⟩, rfl⟩
  · rw [scale_order]
    exact laurent_order x
  · intro i
    rw [scale_coeff,zpow_natCast,map_mul,map_pow,laurent_coeff]

/-- `X ↦ cX`, for `0 < |c| ≤ 1`. -/
@[no_expose]
def rotate (h : ‖atPlace q c‖ ≤ 1) : Disk q →ₐ[Cp q] Disk q :=
  (rot_exists c h).choose

lemma laurent_rotate (h : ‖atPlace q c‖ ≤ 1) (x : Disk q) :
    laurent (rotate c h x) = scale c (laurent x) :=
  (rot_exists c h).choose_spec x

lemma rotate_X (h : ‖atPlace q c‖ ≤ 1) :
    rotate c h X = algebraMap _ (Disk q) (atPlace q c) * X := by
  apply laurent_inj
  rw [laurent_rotate,from_arch,map_mul,laurent.commutes,laurent_X,scale_single]
  simp [LaurentSeries.algebraMap_apply]

lemma coeff_rotate (h : ‖atPlace q c‖ ≤ 1) (x : Disk q) (i : ℕ) :
    coeff i (rotate c h x) = coeff i x * (atPlace q c)^i := by
  rw [← laurent_coeff,laurent_rotate,scale_coeff,zpow_natCast,map_mul,map_pow,laurent_coeff]

lemma norm_rotate_le (h : ‖atPlace q c‖ ≤ 1) (x : Disk q) :
    ‖rotate c h x‖ ≤ ‖x‖ := by
  apply norm_le.mpr
  intro i
  rw [coeff_rotate,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)).trans
    (norm_coeff_le _ _)

lemma norm_rotate (h : ‖atPlace q c‖ = 1) (x : Disk q) :
    ‖rotate c h.le x‖ = ‖x‖ := by
  refine le_antisymm (norm_rotate_le _ _ _) (norm_le.mpr fun i => ?_)
  simpa [coeff_rotate,h] using norm_coeff_le (rotate c h.le x) i

lemma rotate_injective (h : ‖atPlace q c‖ ≤ 1) :
    Function.Injective (rotate c h) := by
  intro x y e
  apply laurent_inj
  apply (scale c).injective
  rw [← laurent_rotate c h, ← laurent_rotate c h, e]

end
end Disk

namespace DiskFrac

lemma complexLaur_injective : Function.Injective (complexLaur (q := q)) :=
  complexLaur.injective

local notation "ι" => algebraMap (Disk q) (DiskFrac q)

private def motion (f : Disk q →ₐ[Cp q] Disk q) (hf : Function.Injective f) :
    DiskFrac q →ₐ[Cp q] DiskFrac q :=
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom _ _ _).comp f)
    (injective.comp hf)

private lemma motion_apply (f : Disk q →ₐ[Cp q] Disk q) (hf : Function.Injective f)
    (x : Disk q) : motion f hf (ι x) = ι (f x) := by
  rw [motion,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  rfl

section

variable (n : ℕ) [NeZero n]

/-- `X ↦ X^n`, `n ≠ 0`. -/
@[no_expose]
def dilate : DiskFrac q →ₐ[Cp q] DiskFrac q :=
  motion _ (Disk.dilate_injective n)

lemma dilate_disk (x : Disk q) :
    dilate n (ι x) = ι (Disk.dilate n x) :=
  motion_apply _ _ _

lemma complexLaur_dilate (z : DiskFrac q) :
    complexLaur (dilate n z) = GF.dilate n (complexLaur z) := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp only [map_div₀, dilate_disk, complexLaur_disk', Disk.laurent_dilate]

lemma norm_dilate (z : DiskFrac q) : ‖dilate n z‖ = ‖z‖ := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp [dilate_disk,Disk.norm_dilate]

end

section

variable (c : ℂˣ)

/-- `X ↦ cX`, for `0 < |c| ≤ 1`. -/
@[no_expose]
def rotate (h : ‖atPlace q c‖ ≤ 1) : DiskFrac q →ₐ[Cp q] DiskFrac q :=
  motion _ (Disk.rotate_injective c h)

lemma rotate_disk (h : ‖atPlace q c‖ ≤ 1) (x : Disk q) :
    rotate c h (ι x) = ι (Disk.rotate c h x) :=
  motion_apply _ _ _

lemma complexLaur_rotate (h : ‖atPlace q c‖ ≤ 1) (z : DiskFrac q) :
    complexLaur (rotate c h z) = scale c (complexLaur z) := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp only [map_div₀, rotate_disk, complexLaur_disk', Disk.laurent_rotate]

lemma norm_rotate (h : ‖atPlace q c‖ = 1) (z : DiskFrac q) : ‖rotate c h.le z‖ = ‖z‖ := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp [rotate_disk,Disk.norm_rotate c h]

end
end DiskFrac
end BSD.Modular.Geo

namespace BSD.Modular.Geo

open GF
open scoped LaurentSeries

lemma good_tidy (q : Nat.Primes) {s : ℂ⸨X⸩} {i : ℤ} (h : Good s i) :
    Tidy q s ∧ ∀ k, ‖atPlace q (s.coeff k)‖ ≤ 1 := by
  constructor
  · have u := (RelTB.finite (Set.finite_singleton (0 : Cp q))).ringClosure (by simp)
    apply u.subset
    rintro _ ⟨k,rfl⟩
    obtain ⟨z,hz⟩ := h.int k
    dsimp only
    rw [← hz,map_intCast]
    exact intCast_mem (Subring.closure _) _
  · intro k
    obtain ⟨z,hz⟩ := h.int k
    rw [← hz,map_intCast]
    exact intCast_mem (localSubring (Cp q)) _

lemma good_pos (q : Nat.Primes) {s : ℂ⸨X⸩} {i : ℤ} (hi : 0 ≤ i) (h : Good s i) :
    ∃ x : DiskPos q, Disk.laurent (algebraMap _ (Disk q) x) = s := by
  obtain ⟨a,rfl⟩ := (good_tidy q h).1.disk (by rw [h.orderTop]; exact WithTop.coe_le_coe.mpr hi)
  obtain ⟨x,rfl⟩ := DiskPos.range.mpr (Disk.norm_le_laurent.mpr (good_tidy q h).2)
  exact ⟨x,rfl⟩

end BSD.Modular.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
