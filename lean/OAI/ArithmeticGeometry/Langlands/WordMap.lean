module

public import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
public import OAI.ArithmeticGeometry.Langlands.OrderFree

/-!
# Free extension of words

Intersection numbers and word degrees along a finite free extension multiply by
the rank. Two words of the same degree, in a finite algebra, are associated as
soon as one divides the other.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {T : Type*} [CommRing T] [Algebra (AinfC p) T] {x y : T}

section map

variable {S : Type*} [CommRing S] [Algebra (AinfC p) S]
variable {n : ℕ}
variable (f : T →ₐ[AinfC p] S)
variable (e : S ≃ₗ[AinfC p] (Fin n → T))
variable (he : ∀ x y, e (f x * y) = x • e y)
include he

theorem box_mem_pair_free (x y : T) (z : S) :
    z ∈ boxPair (f x) (f y) ↔ ∀ i, e z i ∈ boxPair x y := by
  simp only [mem_boxPair]
  constructor
  · rintro ⟨a,b,rfl⟩ i
    rw [map_add, mul_comm _ (f x), mul_comm _ (f y), he, he]
    exact ⟨e a i, e b i, by rw [mul_comm _ x, mul_comm _ y]; rfl⟩
  · intro h
    choose a b h using h
    refine ⟨e.symm a, e.symm b, ?_⟩
    apply e.injective
    rw [map_add, mul_comm _ (f x), mul_comm _ (f y), he, he,
      e.apply_symm_apply, e.apply_symm_apply]
    funext i
    rw [← h, mul_comm _ x, mul_comm _ y]
    rfl

omit he in
private theorem quo {N : Type*} [AddCommGroup N] [Module A N]
    (I : Ideal S) (g : S →ₗ[A] N)
    (hg : Function.Surjective g) (hk : ∀ x, g x = 0 ↔ x ∈ I) :
    Nonempty ((S ⧸ I) ≃ₗ[A] N) := by
  have heq : g.ker = I.restrictScalars A := Submodule.ext (fun x ↦ hk x)
  have h := g.quotKerEquivOfSurjective hg
  rw [heq] at h
  exact ⟨h⟩

theorem box_pair_equiv_free (x y : T) :
    Nonempty ((S ⧸ boxPair (f x) (f y)) ≃ₗ[A] (Fin n → (T ⧸ boxPair x y))) := by
  let I := boxPair x y
  let q : T →ₗ[A] (T ⧸ I) := I.mkQ.restrictScalars A
  let g : S →ₗ[A] (Fin n → (T ⧸ I)) :=
    LinearMap.pi fun i ↦ q ∘ₗ LinearMap.proj i ∘ₗ e.toLinearMap
  have hg z i : g z i = Ideal.Quotient.mk I (e z i) := rfl
  apply quo _ g
  · intro a
    choose b hb using fun i ↦ Ideal.Quotient.mk_surjective (a i)
    exact ⟨e.symm b, funext (fun i ↦ by rw [hg, e.apply_symm_apply, hb])⟩
  · intro z
    rw [funext_iff, box_mem_pair_free f e he]
    simp only [hg, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, I]

theorem BoxIntersection.mapFree {d : ℝ} (h : BoxIntersection p x y d) :
    BoxIntersection p (f x) (f y) (n*d) := by
  obtain ⟨u⟩ := box_pair_equiv_free f e he x y
  constructor
  · intro a b heq
    have hab := congrArg e heq
    rw [he, he] at hab
    choose c ha hb using fun i ↦ h.syzygy (a := e a i) (b := e b i) (congrFun hab i)
    refine ⟨e.symm c, e.injective ?_, e.injective ?_⟩
    · rw [he,e.apply_symm_apply]
      exact funext ha
    · rw [he,e.apply_symm_apply]
      exact funext hb
  · exact (BoxSmall.pi fun _ ↦ h.small).equiv u.symm
  · rw [boxReal_congr u, boxReal, boxLen_pi_const, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, Nat.card_fin, ← boxReal, h.length]

theorem BoxWord.mapFree {m : ℕ} (h : BoxWord p x m) :
    BoxWord p (f x) (n*m) where
  regular := by
    rw [Commute.isRegular_iff (Commute.all _)]
    intro a b hab
    have := congrArg e hab
    rw [he, he] at this
    exact e.injective (funext fun i ↦ h.regular.1 (congrFun this i))
  intersection {r} hr := by
    have hs : f (boxScale p T r) = boxScale p S r := f.commutes _
    rw [Nat.cast_mul, mul_assoc, ← hs]
    exact (h.intersection hr).mapFree f e he

end map

section rigidity
variable [Module.Finite (AinfC p) T]

variable (p T) in
theorem boxScale_mem_maximal {r : ℚ} (hr : 0 < r) (I : Ideal T) [I.IsMaximal] :
    boxScale p T r ∈ I := by
  change boxBracket p r ∈ I.under A
  rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under ..)]
  change ¬ IsUnit _
  rw [box_isUnit_iff, unitBall.isUnit_iff, WittVector.constantCoeff_apply,
    norm_boxBracket_coeff p hr.le, ← pRad_zero p]
  exact (pRad_lt_pRad.mpr (by exact_mod_cast hr)).ne

theorem BoxWord.associated_of_dvd {n : ℕ} (hx : BoxWord p x n)
    (hy : BoxWord p y n) (h : x ∣ y) : Associated x y := by
  have hm : x ∈ boxSlice p y 1 := by
    rw [hx.slice_eq_of_mem hy
      (Ideal.mem_of_dvd _ h (boxSlice_left p x 1))]
    exact boxSlice_left _ _ _
  obtain ⟨z,rfl⟩ := h

  have : (1 : T) ∈ boxSlice p z 1 :=
    (hx.slice_mul_mem z 1 1).mp (by simpa only [mul_one] using hm)
  have hu : IsUnit z := by
    rw [← Ideal.span_singleton_eq_top]
    by_contra hz
    obtain ⟨I,hI,hz⟩ := Ideal.exists_le_maximal _ hz
    have hle : boxSlice p z 1 ≤ I :=
      (boxPair_le _).mpr ⟨hz (Ideal.mem_span_singleton_self _),
        boxScale_mem_maximal p T zero_lt_one I⟩
    exact hI.ne_top ((Ideal.eq_top_iff_one _).mpr (hle this))
  exact ⟨hu.unit,rfl⟩

end rigidity

section order

open NumberField AinfOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem BoxIntersection.order {a b : A} {d : ℝ} (h : BoxIntersection p a b d) (K : Type)
    [Field K] [NumberField K] :
    BoxIntersection p (algebraMap A (AinfOrder p K) a) (algebraMap _ _ b)
      (Module.finrank ℚ K * d) :=
  h.mapFree (Algebra.ofId _ _) (absoluteEquiv p K) fun x y ↦ by
    change absoluteEquiv p K (algebraMap _ _ x * y) = _
    rw [← Algebra.smul_def, map_smul]

theorem BoxWord.order {a : A} {m : ℕ} (h : BoxWord p a m) (K : Type)
    [Field K] [NumberField K] :
    BoxWord p (algebraMap A (AinfOrder p K) a) (Module.finrank ℚ K * m) :=
  h.mapFree (Algebra.ofId _ _) (absoluteEquiv p K) fun x y ↦ by
    change absoluteEquiv p K (algebraMap _ _ x * y) = _
    rw [← Algebra.smul_def, map_smul]

variable (L) [Algebra K L]

theorem BoxIntersection.orderMap {x y : AinfOrder p K} {d : ℝ}
    (h : BoxIntersection p x y d) :
    BoxIntersection p (AinfOrder.map p (algebraMap K L) x)
      (AinfOrder.map p (algebraMap K L) y) (Module.finrank K L * d) :=
  h.mapFree _ (relativeEquiv p K L) (relativeEquiv_mul p K L)

theorem BoxWord.orderMap {x : AinfOrder p K} {m : ℕ} (h : BoxWord p x m) :
    BoxWord p (AinfOrder.map p (algebraMap K L) x) (Module.finrank K L * m) :=
  h.mapFree _ (relativeEquiv p K L) (relativeEquiv_mul p K L)

end order

end OAI.ArithmeticGeometry.Langlands
