module

public import OAI.ArithmeticGeometry.Langlands.DVRHull

/-!
# Mapping DVR hulls

Functoriality for algebra maps respecting the distinguished ideals.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.DVRHull

variable {R A k : Type} [CommRing R] [CommRing A] [Field k]
variable [Algebra R A] [Algebra R k]
variable {θ : A →ₐ[R] k} {t : A} (H : DVRHull θ t)

section

variable {O : Type} [CommRing O] {d a b x y : O}

private theorem trans_rel (ha : d ∣ x - a) (hb : d ∣ a - b) : d ∣ x - b :=
  sub_add_sub_cancel x a b ▸ dvd_add ha hb

private theorem eq_rel (ha : d ∣ x - a) (hb : d ∣ y - a) : d ∣ x - y :=
  trans_rel ha (dvd_sub_comm.mp hb)

private theorem mul_rel (ha : d ∣ x - a) (hb : d ∣ y - b) : d ∣ x * y - a * b := by
  apply trans_rel (a := x * b)
  · rw [← mul_sub]
    exact dvd_mul_of_dvd_right hb x
  · rw [← sub_mul]
    exact dvd_mul_of_dvd_left ha b

private theorem add_rel (ha : d ∣ x - a) (hb : d ∣ y - b) : d ∣ (x + y) - (a + b) := by
  apply trans_rel (a := x + b)
  · rwa [add_sub_add_left_eq_sub]
  · rwa [add_sub_add_right_eq_sub]

end

section Lift

variable {B l : Type} [CommRing B] [Field l] [Algebra R B] [Algebra R l]
variable {u : B} {ψ : B →ₐ[R] l} (D : CompleteDVR ψ u)
variable (f : A →ₐ[R] B) (hf : u ∣ f t)

include hf in
private theorem compatible {n : ℕ} {a b : A}
    (h : H.ι t ^ n ∣ H.ι a - H.ι b) : u ^ n ∣ f a - f b := by
  rw [← map_sub, H.pow_dvd_ι] at h
  rw [← map_sub]
  exact (pow_dvd_pow_of_dvd hf n).trans ((map_pow f t n) ▸ map_dvd f h)

include D hf

private theorem exists_approx (x : H.O) :
    ∃ y, ∀ (n : ℕ) a, H.ι t ^ n ∣ x - H.ι a → u ^ n ∣ y - f a := by
  choose a ha using H.approx x
  have h {m n : ℕ} (hmn : m ≤ n) : u ^ m ∣ f (a n) - f (a m) :=
    H.compatible f hf (trans_rel (dvd_sub_comm.mp ((pow_dvd_pow _ hmn).trans (ha n))) (ha m))
  obtain ⟨y, hy⟩ := D.prec h
  exact ⟨y, fun n b hb =>
    trans_rel (hy n) (H.compatible f hf (trans_rel (dvd_sub_comm.mp (ha n)) hb))⟩

theorem exists_lift : ∃ g : H.O →ₐ[R] B, ∀ a, g (H.ι a) = f a := by
  choose g hg using H.exists_approx D f hf
  have h (a) : g (H.ι a) = f a :=
    D.sep_sub (fun n => hg _ n _ (by rw [sub_self]; exact dvd_zero _))
  exact ⟨{
    toFun := g
    map_zero' := by simpa only [map_zero] using h 0
    map_one' := by simpa only [map_one] using h 1
    commutes' := fun x => by simpa only [AlgHom.commutes] using h (algebraMap _ _ x)
    map_add' := fun x y => D.sep_sub fun n => by
      obtain ⟨a, ha⟩ := H.approx x n
      obtain ⟨b, hb⟩ := H.approx y n
      apply eq_rel (hg _ n (a + b) (by rw [map_add]; exact add_rel ha hb))
      rw [map_add]
      exact add_rel (hg _ _ _ ha) (hg _ _ _ hb)
    map_mul' := fun x y => D.sep_sub fun n => by
      obtain ⟨a, ha⟩ := H.approx x n
      obtain ⟨b, hb⟩ := H.approx y n
      apply eq_rel (hg _ n (a * b) (by rw [map_mul]; exact mul_rel ha hb))
      rw [map_mul]
      exact mul_rel (hg _ _ _ ha) (hg _ _ _ hb) }, h⟩

omit hf in
theorem lift_ext (g h : H.O →ₐ[R] B) (ht : u ∣ g (H.ι t)) (he : ∀ a, g (H.ι a) = h (H.ι a)) :
    g = h := by
  apply AlgHom.ext
  intro x
  apply D.sep_sub
  intro n
  obtain ⟨a, ha⟩ := H.approx x n
  apply (pow_dvd_pow_of_dvd ht n).trans
  rw [← map_pow]
  apply eq_rel (a := g (H.ι a))
  · rw [← map_sub]
    exact map_dvd g ha
  · rw [he, map_pow, he t, ← map_pow, ← map_sub]
    exact map_dvd h ha

end Lift

variable {A' k' : Type} [CommRing A'] [Field k'] [Algebra R A'] [Algebra R k']
variable {θ' : A' →ₐ[R] k'} {t' : A'} (H' : DVRHull θ' t')
variable (f : A →ₐ[R] A') (hf : t' ∣ f t)

/-- Induced map on hulls. -/
def map : H.O →ₐ[R] H'.O :=
  (H.exists_lift H'.dvr (H'.ι.comp f) (map_dvd H'.ι hf)).choose

@[simp] theorem map_ι (x : A) : H.map H' f hf (H.ι x) = H'.ι (f x) :=
  (H.exists_lift H'.dvr (H'.ι.comp f) (map_dvd H'.ι hf)).choose_spec x

theorem res_map (g : k →ₐ[R] k') (hg : ∀ a, θ' (f a) = g (θ a)) (x : H.O) :
    H'.res (H.map H' f hf x) = g (H.res x) := by
  obtain ⟨a, ha⟩ := H.base.surjective (H.res x)
  obtain ⟨y, hy⟩ : H.ι t ∣ x - H.ι a := by
    rw [← H.dvr.eq_zero_iff, map_sub, res_ι, ha, sub_self]
  rw [← ha, ← hg, ← H'.res_ι, sub_eq_iff_eq_add.mp hy, map_add, map_mul, map_ι, map_ι,
    map_add, map_mul, res_ι, (H'.base.eq_zero_iff _).mpr hf, zero_mul, zero_add]

variable (hn : H'.ι (f t) ≠ 0)

include hn in
theorem map_injective : Function.Injective (H.map H' f hf) :=
  H.dvr.injective (H.map H' f hf).toRingHom ((H.map_ι H' f hf t).symm ▸ hn)

/-- Induced map on fraction fields (when `t` remains nonzero). -/
def mapK : H.K →ₐ[R] H'.K :=
  IsFractionRing.liftAlgHom (g :=
    (IsScalarTower.toAlgHom R H'.O H'.K).comp (H.map H' f hf))
    (H'.injective.comp (H.map_injective H' f hf hn))

@[simp] theorem mapK_inc (x) : H.mapK H' f hf hn (algebraMap H.O H.K x) =
    algebraMap H'.O H'.K (H.map H' f hf x) := by
  erw [mapK, IsFractionRing.liftAlgHom_apply]
  erw [IsFractionRing.lift_algebraMap]
  rfl

theorem hom_ext {L : Type} [Field L] [Algebra R L] (g h : H.K →ₐ[R] L)
    (e : ∀ x, g (algebraMap H.O H.K x) = h (algebraMap H.O H.K x)) : g = h := by
  have : g.toRingHom = h.toRingHom := IsFractionRing.ringHom_ext e
  exact AlgHom.ext (fun x => DFunLike.congr_fun this x)

section Id

variable (i : A →ₐ[R] A) (hi : t ∣ i t) (hn : H.ι (i t) ≠ 0)

theorem map_id (e : ∀ x, i x = x) (x) : H.map H i hi x = x := by
  have : AlgHom.id R H.O = H.map H i hi :=
    H.lift_ext H.dvr _ _ dvd_rfl (fun a => by rw [map_ι, e]; rfl)
  rw [← this]; rfl

theorem mapK_id (e : ∀ x, i x = x) (x) : H.mapK H i hi hn x = x := by
  have : H.mapK H i hi hn = AlgHom.id R H.K :=
    H.hom_ext _ _ (fun x => by rw [mapK_inc, map_id _ _ _ e]; rfl)
  rw [this]; rfl

end Id

variable {A'' k'' : Type} [CommRing A''] [Field k''] [Algebra R A''] [Algebra R k'']
variable {θ'' : A'' →ₐ[R] k''} {t'' : A''} (H'' : DVRHull θ'' t'')
variable (g : A' →ₐ[R] A'') (hg : t'' ∣ g t') (hng : H''.ι (g t') ≠ 0)
variable (j : A →ₐ[R] A'') (hj : t'' ∣ j t) (hnj : H''.ι (j t) ≠ 0)

variable {H H' f hf hn H'' g hg hng}

theorem map_map (e : ∀ a, g (f a) = j a) (x) :
    H'.map H'' g hg (H.map H' f hf x) = H.map H'' j hj x := by
  have h : H.map H'' j hj = (H'.map H'' g hg).comp (H.map H' f hf) := by
    apply H.lift_ext H''.dvr
    · rw [map_ι]
      exact map_dvd H''.ι hj
    · intro a
      rw [map_ι, AlgHom.comp_apply, map_ι, map_ι, e]
  rw [h]; rfl

theorem mapK_mapK (e : ∀ a, g (f a) = j a) (x) :
    H'.mapK H'' g hg hng (H.mapK H' f hf hn x) = H.mapK H'' j hj hnj x := by
  have h : (H'.mapK H'' g hg hng).comp (H.mapK H' f hf hn) = H.mapK H'' j hj hnj := by
    apply H.hom_ext
    intro x
    rw [AlgHom.comp_apply, mapK_inc, mapK_inc, mapK_inc, map_map j hj e]
  rw [← h]; rfl

end OAI.ArithmeticGeometry.Langlands.DVRHull
