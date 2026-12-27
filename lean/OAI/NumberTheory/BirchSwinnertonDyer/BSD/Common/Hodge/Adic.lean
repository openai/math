module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Lemmas on single-element completions, regular pairs, and p-adic scalars
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {R S : Type*} [CommRing R] [CommRing S]

lemma isPrecomplete_span_iff (t : R) :
    IsPrecomplete (Ideal.span {t}) R ↔
      ∀ f : ℕ → R, (∀ n, t^n ∣ f (n+1) - f n) → ∃ x, ∀ n, t^n ∣ x - f n := by
  simp only [isPrecomplete_iff, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    SModEq.sub_mem, Ideal.mem_span_singleton]
  constructor
  · intro h f hf
    obtain ⟨x, hx⟩ := h f (by
      intro m n hn
      induction n, hn using Nat.le_induction with
      | base => rw [sub_self]; exact dvd_zero _
      | succ n h ih =>
        rw [← sub_add_sub_cancel (f m) (f n)]
        exact dvd_add ih ((pow_dvd_pow t h).trans (dvd_sub_comm.mp (hf n))))
    exact ⟨x, fun n => dvd_sub_comm.mp (hx n)⟩
  · intro h f hf
    obtain ⟨x, hx⟩ := h f (fun n => dvd_sub_comm.mp (hf (Nat.le_succ n)))
    exact ⟨x, fun n => dvd_sub_comm.mp (hx n)⟩

lemma isHausdorff_span_iff (t : R) :
    IsHausdorff (Ideal.span {t}) R ↔ ∀ x, (∀ n : ℕ, t^n ∣ x) → x = 0 := by
  simp only [isHausdorff_iff, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    SModEq.sub_mem, sub_zero, Ideal.mem_span_singleton]

lemma adic_limit (t : R) [IsPrecomplete (Ideal.span {t}) R]
    (f : ℕ → R) (hf : ∀ n, t^n ∣ f (n+1) - f n) : ∃ x, ∀ n, t^n ∣ x - f n :=
  (isPrecomplete_span_iff t).mp inferInstance f hf

lemma adic_zero (t : R) [IsHausdorff (Ideal.span {t}) R]
    {x : R} (h : ∀ n : ℕ, t^n ∣ x) : x = 0 :=
  (isHausdorff_span_iff t).mp inferInstance _ h

lemma adic_eq (t : R) [IsHausdorff (Ideal.span {t}) R]
    {x y : R} (h : ∀ n : ℕ, t^n ∣ x - y) : x = y :=
  sub_eq_zero.mp (adic_zero t h)

lemma isPrecomplete_of_surjective (t : R) [IsPrecomplete (Ideal.span {t}) R]
    (f : R →+* S) (hf : Function.Surjective f) :
    IsPrecomplete (Ideal.span {f t}) S := by
  rw [isPrecomplete_span_iff]
  intro a ha
  choose b hb using ha
  choose c hc using fun n => hf (b n)
  obtain ⟨x, hx⟩ := hf (a 0)
  let u : ℕ → R := Nat.rec x (fun n y => t^n * c n + y)
  have hu n : f (u n) = a n := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      change f (t^n * c n + u n) = _
      rw [map_add, map_mul, map_pow, hc, ih, ← hb, sub_add_cancel]
  obtain ⟨y, hy⟩ := adic_limit t u (fun n => by
    change t^n ∣ t^n * c n + u n - _
    rw [add_sub_cancel_right]
    exact dvd_mul_right _ _)
  refine ⟨f y, fun n => ?_⟩
  rw [← map_pow, ← hu, ← map_sub]
  exact map_dvd f (hy n)

/-- A regular pair in a ring; not requiring proper ideal. -/
structure Pair (t x : R) : Prop where
  regular : IsRegular t
  mod : ∀ a, t ∣ x * a → t ∣ a

lemma regular_cancel {a b c : R} (h : IsRegular a) :
    a * b ∣ a * c ↔ b ∣ c := by
  simp only [dvd_def, mul_assoc]
  exact exists_congr fun _ => h.left.eq_iff

namespace Pair

variable {t x : R} (h : Pair t x)
include h

lemma cancel (a : R) : t ∣ x * a ↔ t ∣ a :=
  ⟨h.mod a, fun ha => dvd_mul_of_dvd_right ha x⟩

lemma cancel' (a : R) : x ∣ t * a ↔ x ∣ a := by
  refine ⟨?_, fun ha => dvd_mul_of_dvd_right ha t⟩
  rintro ⟨b, hb⟩
  obtain ⟨c, rfl⟩ := h.mod b ⟨a, hb.symm⟩
  exact ⟨c, h.regular.left (hb.trans (mul_left_comm ..))⟩

lemma pow_left (n : ℕ) : Pair (t ^ n) x where
  regular := h.regular.pow n
  mod a := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      intro ha
      obtain ⟨b, rfl⟩ := h.mod a ((dvd_mul_right t _).trans ha)
      rw [mul_left_comm, regular_cancel h.regular] at ha
      exact mul_dvd_mul_left _ (ih b ha)

lemma pow_right (n : ℕ) : Pair t (x ^ n) where
  regular := h.regular
  mod a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, h.cancel]
      exact ih

lemma regular_right [IsHausdorff (Ideal.span {t}) R] : IsRegular x :=
  isLeftRegular_iff_isRegular.mp (fun a b (e : x*a = x*b) =>
    adic_eq t (fun n => (h.pow_left n).mod _ (by rw [mul_sub, e, sub_self]; exact dvd_zero _)))

lemma swap [IsHausdorff (Ideal.span {t}) R] : Pair x t :=
  ⟨h.regular_right, fun a => (h.cancel' a).mp⟩

lemma closed [IsAdicComplete (Ideal.span {t}) R] (a : R)
    (ha : ∀ n : ℕ, ∃ b, t^n ∣ a - x * b) : x ∣ a := by
  choose b hb using ha
  obtain ⟨c, hc⟩ := adic_limit t b (fun n => (h.pow_left n).mod _ (by
    rw [mul_sub, ← sub_add_sub_cancel _ a]
    exact dvd_add ((pow_dvd_pow t n.le_succ).trans (dvd_sub_comm.mp (hb _))) (hb n)))
  refine ⟨c, adic_eq t (fun n => ?_)⟩
  rw [← sub_add_sub_cancel _ (x * b n), ← mul_sub]
  exact dvd_add (hb n) (dvd_mul_of_dvd_right (dvd_sub_comm.mp (hc n)) _)

lemma isAdicComplete [IsAdicComplete (Ideal.span {t}) R]
    (f : R →+* S) (hf : Function.Surjective f) (hk : ∀ a, f a = 0 ↔ x ∣ a) :
    IsAdicComplete (Ideal.span {f t}) S := by
  rw [isAdicComplete_iff, isHausdorff_span_iff]
  refine ⟨?_, isPrecomplete_of_surjective _ f hf⟩
  intro a ha
  obtain ⟨a, rfl⟩ := hf a
  refine (hk a).mpr (h.closed a (fun n => ?_))
  obtain ⟨b, hb⟩ := ha n
  obtain ⟨b, rfl⟩ := hf b
  rw [← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub, hk] at hb
  obtain ⟨c, hc⟩ := hb
  exact ⟨c, b, by rw [← hc, sub_sub_cancel]⟩

lemma regular_quotient (f : R →+* S) (hf : Function.Surjective f)
    (hk : ∀ a, f a = 0 ↔ x ∣ a) : IsRegular (f t) := by
  apply isLeftRegular_iff_isRegular.mp
  intro a b e
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  rw [← sub_eq_zero, ← map_sub, hk, ← h.cancel', ← hk, map_mul, map_sub, mul_sub]
  exact sub_eq_zero.mpr e

lemma kernel [IsAdicComplete (Ideal.span {t}) R]
    (f : R →+* S) (ht : IsRegular (f t)) (hx : f x = 0)
    (mod : ∀ a, f a = 0 → ∃ b, t ∣ a - x * b) (a : R) :
    f a = 0 ↔ x ∣ a := by
  constructor
  · intro ha
    refine h.closed a (fun n => ?_)
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨b,c,hc⟩ := ih
      have hz : f c = 0 := (ht.pow n).left (by
        change f t ^ n * f c = f t ^ n * 0
        rw [mul_zero, ← map_pow, ← map_mul, ← hc, map_sub, map_mul, ha, hx, zero_mul, sub_self])
      obtain ⟨d,hd⟩ := mod c hz
      refine ⟨b + t^n * d, ?_⟩
      rw [pow_succ, mul_add, ← sub_sub, hc, mul_left_comm x, ← mul_sub]
      exact mul_dvd_mul_left _ hd
  · rintro ⟨_,rfl⟩
    rw [map_mul, hx, zero_mul]

end Pair

lemma appr_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    (p : ℤ_[p])^n ∣ x - x.appr n :=
  Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)

lemma padicHom_dvd {p : ℕ} [Fact p.Prime] (f g : ℤ_[p] →+* R) (x : ℤ_[p]) (n : ℕ) :
    (p : R)^n ∣ f x - g x := by
  rw [← sub_sub_sub_cancel_right (f x) (g x) (x.appr n : R)]
  exact dvd_sub
    (by simpa using map_dvd f (appr_dvd x n))
    (by simpa using map_dvd g (appr_dvd x n))

lemma padicHom_ext {p : ℕ} [Fact p.Prime] [IsHausdorff (Ideal.span {(p : R)}) R]
    (f g : ℤ_[p] →+* R) : f = g :=
  RingHom.ext (fun x => adic_eq (p : R) (padicHom_dvd f g x))

lemma commutes_padic {p : ℕ} [Fact p.Prime] [IsHausdorff (Ideal.span {(p : S)}) S]
    [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (x : ℤ_[p]) :
    f (algebraMap _ R x) = algebraMap _ S x :=
  DFunLike.congr_fun (padicHom_ext ((f : R →+* S).comp (algebraMap _ _)) _) x

private theorem padicHom_exists (p : Nat.Primes) [IsAdicComplete (Ideal.span {(p : R)}) R] :
    Nonempty (ℤ_[p] →+* R) := by
  let I := Ideal.span {(p : R)}
  have hz (n : ℕ) : (p : R ⧸ I ^ n) ^ n = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (I ^ n)), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  let f (n : ℕ) : ℤ_[p] →+* R ⧸ I ^ n :=
    (ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow, hz])) _).comp (PadicInt.toZModPow n)
  refine ⟨IsAdicComplete.liftRingHom I f (fun {m n} _ => RingHom.ext (fun x => ?_))⟩
  rw [← sub_eq_zero, ← zero_dvd_iff, ← hz]
  exact padicHom_dvd _ _ x m

/-- The canonical ring map into a p-complete ring. -/
def padicHom (p : Nat.Primes) (R : Type*) [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] : ℤ_[p] →+* R :=
  Classical.choice (padicHom_exists p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
