module

public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Preserving rational quotients

`Thick p s f` says that `f : R →+* S` preserves the s-truncation after
inverting p: S is a rational ring and S/f(s) is (R/s)[1/p].
We also include p-saturation of s.

In particular a map `R →+* T` with s zero and p invertible extends
uniquely over S. This works more generally when s is nilpotent in
T and regular in S. See `Thick.extend`.

`IsRQ p s f` means S itself is this rational quotient.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Preserves rational quotient by s. -/
structure Thick (p : Nat.Primes) (s : R) (f : R →+* S) : Prop where
  unit : IsUnit (p : S)
  reflects (a : R) : f s ∣ f a → s ∣ a
  clears (b : S) : ∃ (n : ℕ) (a : R), f s ∣ (p : S)^n * b - f a

/-- Is rational quotient by s. -/
structure IsRQ (p : Nat.Primes) (s : R) (f : R →+* S) : Prop where
  unit : IsUnit (p : S)
  ker (a : R) : f a = 0 ↔ s ∣ a
  clears (b : S) : ∃ (n : ℕ) (a : R), f a = (p : S)^n * b

variable {p : Nat.Primes} {s t : R} {f : R →+* S}

namespace IsRQ
variable (h : IsRQ p s f)
include h

lemma zero : f s = 0 := (h.ker _).mpr dvd_rfl

lemma eq (a b : R) : f a = f b ↔ s ∣ a - b := by rw [← h.ker, map_sub, sub_eq_zero]

lemma clears_many {ι : Type*} [Finite ι] (b : ι → S) :
    ∃ (n : ℕ) (a : ι → R), ∀ i, f (a i) = (p : S)^n * b i := by
  choose N a e using fun i => h.clears (b i)
  obtain ⟨n,hn⟩ := (Set.finite_range N).bddAbove
  exact ⟨n, fun i => (p : R)^(n-N i) * a i, fun i => by
    simp [e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn (Set.mem_range_self i))]⟩

lemma exists_lift (g : R →+* T) (hp : IsUnit (p : T)) (hs : g s = 0) :
    ∃ k : S →+* T, k.comp f = g := by
  let I := Ideal.span {s}
  let q := Ideal.Quotient.mk I
  let F := Ideal.Quotient.lift I f (fun _ a => (h.ker _).mpr (Ideal.mem_span_singleton.mp a))
  let := F.toAlgebra
  have hq (a) : algebraMap _ S (q a) = f a := rfl
  have : IsLocalization.Away (p : R ⧸ I) S := by
    refine .mk _ (by rw [map_natCast]; exact h.unit) (fun b => ?_) ?_
    · obtain ⟨n,a,e⟩ := h.clears b
      exact ⟨n,q a,by rw [map_natCast, mul_comm, hq, e]⟩
    intro a b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    intro e
    exact ⟨0, congrArg _ (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ((h.eq a b).mp e)))⟩
  let G := Ideal.Quotient.lift I g (fun a ha => by
    obtain ⟨_,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hs, zero_mul])
  have u : IsUnit (G (p : R ⧸ I)) := by rwa [map_natCast]
  refine ⟨IsLocalization.Away.lift _ u, RingHom.ext fun a => ?_⟩
  rw [RingHom.comp_apply, ← hq, IsLocalization.Away.lift_eq]
  rfl

end IsRQ

universe u

lemma exists_isRQ (p : Nat.Primes) {R : Type u} [CommRing R] (s : R)
    (sat : ∀ (n : ℕ) (a : R), s ∣ (p : R)^n * a → s ∣ a) :
    ∃ (S : Type u) (_ : CommRing S) (f : R →+* S), IsRQ p s f := by
  let I := Ideal.span {s}
  let q := Ideal.Quotient.mk I
  let S := Localization.Away (p : R ⧸ I)
  have ker (a : R) : q a = 0 ↔ s ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  refine ⟨S, inferInstance, (algebraMap _ S).comp q, ?_, ?_, ?_⟩
  · rw [← map_natCast (algebraMap (R ⧸ I) S)]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro a
    rw [RingHom.comp_apply]
    refine ⟨fun e => ?_, fun d => by rw [(ker _).mpr d, map_zero]⟩
    obtain ⟨n,he⟩ := IsLocalization.Away.exists_of_eq (p : R ⧸ I)
      (e.trans (map_zero (algebraMap _ S)).symm)
    exact sat n a ((ker _).mp (by rw [map_mul, map_pow, map_natCast, he, mul_zero]))
  · intro b
    obtain ⟨n,a,e⟩ := IsLocalization.Away.surj (p : R ⧸ I) b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [map_natCast] at e
    exact ⟨n,a,e.symm.trans (mul_comm ..)⟩

namespace Thick
variable (h : Thick p s f)
include h

lemma dvd_iff (a : R) : f s ∣ f a ↔ s ∣ a := ⟨h.reflects _, map_dvd f⟩

lemma quotient : IsRQ p s ((Ideal.Quotient.mk (Ideal.span {f s})).comp f) := by
  let q := Ideal.Quotient.mk (Ideal.span {f s})
  constructor
  · rw [← map_natCast q]
    exact h.unit.map q
  · intro a
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, h.dvd_iff]
  · intro b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨n,a,e⟩ := h.clears b
    have : q ((p:S)^n * b) = q (f a) := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr e)
    rw [map_mul, map_pow, map_natCast] at this
    exact ⟨n,a,this.symm⟩

lemma clears_many {ι : Type*} [Finite ι] (b : ι → S) :
    ∃ (n : ℕ) (a : ι → R), ∀ i, f s ∣ (p : S)^n * b i - f (a i) := by
  let q := Ideal.Quotient.mk (Ideal.span {f s})
  obtain ⟨n,a,e⟩ := h.quotient.clears_many (fun i => q (b i))
  refine ⟨n,a,fun i => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  rw [map_mul, map_pow, map_natCast]; exact (e i).symm

lemma one : Thick p 1 f :=
  ⟨h.unit, fun _ _ => one_dvd _, fun _ => ⟨0,0,by simp⟩⟩

lemma mul (k : Thick p t f) (reg : IsRegular (f s)) : Thick p (s*t) f := by
  refine ⟨h.unit, ?_, ?_⟩
  · intro a d
    rw [map_mul] at d
    obtain ⟨a,rfl⟩ := h.reflects _ ((dvd_mul_right ..).trans d)
    rw [map_mul, reg.left.dvd_cancel_left] at d
    exact mul_dvd_mul_left _ (k.reflects _ d)
  · intro b
    obtain ⟨n,a,c,e⟩ := h.clears b
    obtain ⟨m,d,y,e'⟩ := k.clears c
    refine ⟨m+n, (p : R)^m * a + s*d, y, ?_⟩
    rw [pow_add, mul_assoc, sub_eq_iff_eq_add.mp e, mul_add, mul_left_comm _ (f s),
      sub_eq_iff_eq_add.mp e']
    rw [map_add, map_mul, map_pow, map_natCast, map_mul, map_mul]
    rw [mul_add, ← mul_assoc]
    abel

lemma pow (n : ℕ) (reg : IsRegular (f s)) : Thick p (s^n) f := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ n ih => rw [pow_succ']; exact h.mul ih reg

lemma of_dvd (reg : IsRegular s) (d : t ∣ s) : Thick p t f := by
  obtain ⟨u,rfl⟩ := d
  refine ⟨h.unit, ?_, fun b => ?_⟩
  · intro a d
    apply reg.of_mul_right.left.dvd_cancel_left.mp
    rw [mul_comm u t]
    apply h.reflects
    rw [mul_comm, map_mul, map_mul]
    exact mul_dvd_mul_left _ d
  · obtain ⟨n,a,e⟩ := h.clears b
    exact ⟨n,a,(map_dvd _ (dvd_mul_right ..)).trans e⟩

lemma ext {i j : S →+* T} (eq : ∀ a, i (f a) = j (f a)) (hz : i (f s) = 0) : i = j := by
  refine RingHom.ext fun b => ?_
  have hp : IsUnit (p : T) := (map_natCast i _ ▸ h.unit.map i)
  obtain ⟨n,a,c,e⟩ := h.clears b
  apply (hp.pow n).mul_left_cancel
  conv_lhs => rw [← map_natCast i, ← map_pow, ← map_mul]
  conv_rhs => rw [← map_natCast j, ← map_pow, ← map_mul]
  rw [sub_eq_iff_eq_add.mp e, map_add, map_add, map_mul, map_mul, ← eq s, hz,
    zero_mul, zero_mul, eq]

lemma ext_nil (reg : IsRegular (f s)) {i j : S →+* T} (eq : ∀ a, i (f a) = j (f a))
    (hz : IsNilpotent (i (f s))) : i = j := by
  obtain ⟨n,hn⟩ := hz
  exact (h.pow n reg).ext eq (by rw [map_pow, map_pow, hn])

lemma exists_lift (g : R →+* T) (hp : IsUnit (p : T)) (hz : g s = 0) :
    ∃ k : S →+* T, k.comp f = g := by
  obtain ⟨k,e⟩ := h.quotient.exists_lift g hp hz
  exact ⟨k.comp (Ideal.Quotient.mk _), e⟩

section
variable (reg : IsRegular (f s)) (g : R →+* T) (hp : IsUnit (p : T))
  (hz : IsNilpotent (g s))
include reg hp hz

lemma exists_extend : ∃ k : S →+* T, k.comp f = g := by
  obtain ⟨n,hn⟩ := hz
  exact (h.pow n reg).exists_lift g hp (by rwa [map_pow])

/-- Unique extension for nilpotent tests. -/
def extend : S →+* T := (h.exists_extend reg g hp hz).choose

lemma extend_eq (a) : h.extend reg g hp hz (f a) = g a :=
  RingHom.congr_fun (h.exists_extend reg g hp hz).choose_spec a

end

lemma ext_adic (reg : IsRegular (f s)) {i j : S →+* T} (eq : ∀ a, i (f a) = j (f a))
    (I : Ideal T) [IsHausdorff I T] (hz : i (f s) ∈ I) : i = j := by
  refine DFunLike.coe_injective (IsHausdorff.funext' I (fun n => ?_))
  let q := Ideal.Quotient.mk (I^n)
  apply RingHom.congr_fun (f := q.comp i) (g := q.comp j)
  refine h.ext_nil reg (fun a => congrArg q (eq a)) ?_
  refine ⟨n,?_⟩
  rw [RingHom.comp_apply, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hz n)

lemma exists_extend_adic (reg : IsRegular (f s)) (g : R →+* T) (hp : IsUnit (p : T))
    (I : Ideal T) [IsAdicComplete I T] (hz : g s ∈ I) :
    ∃ k : S →+* T, k.comp f = g := by
  let q (n : ℕ) := Ideal.Quotient.mk (I^n)
  have nil (n : ℕ) : IsNilpotent (q n (g s)) :=
    ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hz n)⟩
  choose k e using fun n => h.exists_extend reg ((q n).comp g)
    (by rw [← map_natCast (q n)]; exact hp.map _) (nil n)
  have eq (n a) : k n (f a) = q n (g a) := RingHom.congr_fun (e n) a
  have compat {m n : ℕ} (le : m ≤ n) :
      (Ideal.Quotient.factorPow I le).comp (k n) = k m := by
    symm; apply h.ext_nil reg
    · intro a; rw [RingHom.comp_apply,eq,eq]; rfl
    · rw [eq]; exact nil _
  refine ⟨IsAdicComplete.liftRingHom I k compat,
    DFunLike.coe_injective (IsHausdorff.funext' I (fun n a => ?_))⟩
  rw [RingHom.comp_apply, IsAdicComplete.mk_liftRingHom]; exact eq _ _

lemma of_comp {g : S →+* T} (k : Thick p s (g.comp f)) : Thick p (f s) g := by
  refine ⟨k.unit, ?_, fun b => ?_⟩
  · intro a ha
    obtain ⟨n,b,d⟩ := h.clears a
    have e := map_dvd g d
    rw [map_sub, map_mul] at e
    have db : s ∣ b := k.reflects _ ((dvd_sub_right (dvd_mul_of_dvd_right ha _)).mp e)
    exact (h.unit.pow n).dvd_mul_left.mp ((dvd_sub_left (map_dvd f db)).mp d)
  · obtain ⟨n,a,d⟩ := k.clears b
    exact ⟨n,f a,d⟩

lemma surj_mod (hp : IsUnit (p : R)) (b : S) : ∃ a, f s ∣ b - f a := by
  obtain ⟨n,a,d⟩ := h.clears b
  obtain ⟨a,rfl⟩ := (hp.pow n).dvd (a := a)
  refine ⟨a,(h.unit.pow n).dvd_mul_left.mp ?_⟩
  rwa [map_mul, map_pow, map_natCast, ← mul_sub] at d

lemma injective (reg : IsRegular (f s))
    (sep : ∀ a : R, (∀ n : ℕ, s^n ∣ a) → a = 0) :
    Function.Injective f := by
  intro a b e
  exact sub_eq_zero.mp (sep _ fun n => (h.pow n reg).reflects _
    (by rw [map_sub, e, sub_self]; exact dvd_zero _))

end Thick
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
