module
public import OAI.NumberTheory.BSD.C15.PK.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Asymptotic vanishing in PK

Helpers for the independence argument.

* Test by a family of tests along a filter.
* Vanishing in a test: killing at some exponent; a homogeneous radical
  ideal condition. In the filtered test this means there is some fixed
  exponent working for all sufficiently late indices.
* Compression: modulo vanishing, a section is its value at a point times
  some frame. Transfer compression information using spanning sets.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.C15.PK

variable {W A : Type*} [AddCommMonoid W] [CommRing A] {S : Sections W A}

namespace Test

variable {ι : Type*}

/-- Test along a filter. -/
def filtered (l : Filter ι) [l.NeBot] (T : ι → Test S) : Test S where
  Kill a s u := ∀ᶠ i in l, (T i).Kill a s u
  sec' h := by
    obtain ⟨_,hi⟩ := h.exists
    exact hi.sec
  pos' h := by
    obtain ⟨_,hi⟩ := h.exists
    exact hi.pos
  kill_zero h hu := Filter.Eventually.of_forall fun i => (T i).kill_zero h hu
  mono' h huv := h.mono (fun _ hi => hi.mono huv)
  mul' h ht := h.mono (fun _ hi => hi.mul ht)
  add' h h' := (h.and h').mono (fun _ hi => hi.1.add hi.2)
  kill_pow_iff hs hn := by
    exact ⟨fun h => h.mono fun i => ((T i).kill_pow_iff hs hn).mp,
      fun h => h.mono fun i => ((T i).kill_pow_iff hs hn).mpr⟩

/-- A homogeneous radical ideal condition. -/
def Vanishes (T : Test S) (a : W) (s : A) : Prop := ∃ u, T.Kill a s u

variable {T : Test S} {a b : W} {s t : A}

theorem Kill.vanishes {u} (h : T.Kill a s u) : T.Vanishes a s := ⟨_,h⟩

namespace Vanishes

theorem congr (h : T.Vanishes a s) (ha : a = b) (hs : s = t) :
    T.Vanishes b t :=
  ha ▸ hs ▸ h

theorem sec (h : T.Vanishes a s) : S.Sec a s := by
  obtain ⟨_,h⟩ := h
  exact h.sec

theorem zero (ha : S.Sec a 0) : T.Vanishes a 0 :=
  (T.kill_zero ha zero_lt_one).vanishes

theorem add (h : T.Vanishes a s) (h' : T.Vanishes a t) :
    T.Vanishes a (s+t) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,h'⟩ := h'
  exact (h.add h').vanishes

theorem mul (h : T.Vanishes a s) (ht : S.Sec b t) : T.Vanishes (a+b) (s*t) := by
  obtain ⟨_,h⟩ := h
  exact (h.mul ht).vanishes

theorem mul_left (h : T.Vanishes b t) (hs : S.Sec a s) : T.Vanishes (a+b) (s*t) :=
  (h.mul hs).congr (add_comm ..) (mul_comm ..)

theorem root {n : ℕ} (h : T.Vanishes (n • a) (s^n)) (hs : S.Sec a s) (hn : 0 < n) :
    T.Vanishes a s := by
  obtain ⟨_,h⟩ := h
  exact (h.root hs hn).vanishes

theorem pair {s : Fin 2 → A} (h : ∀ i, T.Vanishes a (s i)) :
    ∃ u, ∀ i, T.Kill a (s i) u := by
  obtain ⟨u,hu⟩ := h 0
  obtain ⟨v,hv⟩ := h 1
  refine ⟨max u v, fun i => ?_⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact hu.mono (le_max_left ..)
  · exact hv.mono (le_max_right ..)

end Vanishes

/-- To prove vanishing it suffices to multiply by sections of degree a. -/
def Detecting (T : Test S) (a : W) : Prop :=
  ∀ ⦃b s⦄, S.Sec b s →
    (∀ t, S.Sec a t → T.Vanishes (b+a) (s*t)) →
    T.Vanishes b s

namespace Detecting

theorem zero : T.Detecting 0 :=
  fun _ _ _ h => (h _ S.one).congr (add_zero _) (mul_one _)

theorem add (ha : T.Detecting a) (hb : T.Detecting b) : T.Detecting (a+b) := by
  intro _ _ hs h
  apply ha hs
  intro t ht
  apply hb (hs.mul ht)
  exact fun _ hu => (h _ (ht.mul hu)).congr (add_assoc ..).symm (mul_assoc ..).symm

theorem sum (f : ι → W) (l : Finset ι) (h : ∀ i ∈ l, T.Detecting (f i)) :
    T.Detecting (∑ i ∈ l, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Detecting
end Test

/-- In the case where section spaces are linear, and with evaluation. -/
structure Reading (S : Sections W A) (K : Type*) [Field K] [Algebra K A] where
  read : A →ₐ[K] K
  constant : ∀ c, S.Sec 0 (algebraMap K A c)

variable {K : Type*} [Field K] [Algebra K A] {T : Test S}
variable {a b : W} {s t x y : A}

theorem Reading.smul (e : Reading S K) (hs : S.Sec a s) (c : K) : S.Sec a (c • s) := by
  rw [Algebra.smul_def]
  exact hs.const_mul (e.constant c)

namespace Test

theorem Vanishes.smul (h : T.Vanishes a s) (e : Reading S K) (c : K) :
    T.Vanishes a (c • s) :=
  (h.mul_left (e.constant c)).congr (zero_add _) (Algebra.smul_def ..).symm

/-- Section s modeled by frame x. -/
structure Models (T : Test S) (e : Reading S K) (a : W) (x s : A) : Prop where
  frame : S.Sec a x
  diff : T.Vanishes a (s - e.read s • x)

variable {e : Reading S K}

namespace Models

theorem sec (h : T.Models e a x s) : S.Sec a s :=
  (h.diff.sec.add (e.smul h.frame (e.read s))).congr rfl (sub_add_cancel ..)

theorem vanishes (h : T.Models e a x s) (hz : e.read s = 0) : T.Vanishes a s := by
  simpa [hz] using h.diff

theorem of_vanishes (hx : S.Sec a x) (hz : e.read s = 0) (h : T.Vanishes a s) :
    T.Models e a x s := ⟨hx, by simpa [hz]⟩

theorem zero (hx : S.Sec a x) : T.Models e a x 0 :=
  of_vanishes hx (map_zero _) (.zero hx.zero)

theorem of_eq (hx : S.Sec a x) (h : s = e.read s • x) : T.Models e a x s :=
  ⟨hx, (Vanishes.zero hx.zero).congr rfl (sub_eq_zero.mpr h).symm⟩

theorem normalized (hs : S.Sec a s) (hne : e.read s ≠ 0) :
    T.Models e a ((e.read s)⁻¹ • s) s :=
  of_eq (e.smul hs _) (smul_inv_smul₀ hne _).symm

theorem congr (h : T.Models e a x s) (ha : a = b) (hx : x = y) (hs : s = t) :
    T.Models e b y t :=
  ha ▸ hx ▸ hs ▸ h

theorem add (h : T.Models e a x s) (h' : T.Models e a x t) :
    T.Models e a x (s+t) :=
  ⟨h.frame, (h.diff.add h'.diff).congr rfl (by rw [map_add, add_smul, sub_add_sub_comm])⟩

theorem smul (h : T.Models e a x s) (c : K) : T.Models e a x (c • s) :=
  ⟨h.frame, (h.diff.smul e c).congr rfl (by rw [map_smul, smul_sub, smul_eq_mul c, mul_smul])⟩

theorem span {f : Set A} (hx : S.Sec a x) (hf : ∀ s ∈ f, T.Models e a x s)
    (hs : s ∈ Submodule.span K f) : T.Models e a x s := by
  induction hs using Submodule.span_induction with
  | mem _ h => exact hf _ h
  | zero => exact zero hx
  | add _ _ _ _ h h' => exact h.add h'
  | smul _ _ _ h => exact h.smul _

theorem mul (h : T.Models e a x s) (h' : T.Models e b y t) :
    T.Models e (a+b) (x*y) (s*t) :=
  ⟨h.frame.mul h'.frame,
    ((h.diff.mul h'.sec).add (h'.diff.mul_left (e.smul h.frame (e.read s)))).congr rfl (by
      rw [map_mul, sub_mul, mul_sub, sub_add_sub_cancel, smul_mul_smul_comm])⟩

theorem one : T.Models e 0 1 1 :=
  of_eq S.one (by rw [map_one, one_smul])

theorem pow (h : T.Models e a x s) (n : ℕ) :
    T.Models e (n • a) (x^n) (s^n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, pow_zero]; exact one
  | succ n ih => rw [succ_nsmul, pow_succ, pow_succ]; exact ih.mul h

end Models

/-- All sections of a degree modeled by a common frame. -/
def Focused (T : Test S) (e : Reading S K) (a : W) : Prop :=
  ∃ x, S.Sec a x ∧ ∀ s, S.Sec a s → T.Models e a x s

namespace Focused

theorem vanishes (h : T.Focused e a) (hs : S.Sec a s) (hz : e.read s = 0) :
    T.Vanishes a s := by
  obtain ⟨_,_,hf⟩ := h
  exact (hf s hs).vanishes hz

theorem zero (h : ∀ s, S.Sec 0 s → ∃ c, s = algebraMap K A c) :
    T.Focused e 0 := by
  refine ⟨1,S.one, fun s hs => ?_⟩
  obtain ⟨c,rfl⟩ := h s hs
  rw [Algebra.algebraMap_eq_smul_one]
  exact Models.one.smul _

theorem add (ha : T.Focused e a) (hb : T.Focused e b)
    (hsplit : ∀ s, S.Sec (a+b) s →
      s ∈ Submodule.span K (Set.image2 (· * ·) {x | S.Sec a x} {y | S.Sec b y})) :
    T.Focused e (a+b) := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  refine ⟨x*y,hx.mul hy, fun s hs => Models.span (hx.mul hy) ?_ (hsplit s hs)⟩
  rintro _ ⟨_,h,_,h',rfl⟩
  exact (hx' _ h).mul (hy' _ h')

theorem cancel (h : T.Focused e (a+b)) (hb : T.Detecting b)
    (hs : S.Sec a s) (hz : e.read s = 0) : T.Vanishes a s :=
  hb hs (fun _ ht => h.vanishes (hs.mul ht) (by rw [map_mul, hz, zero_mul]))

end Focused

/-- Compression in the presence of Weierstrass monomial spans. The
hypotheses encode vanishing of the coordinate-pencil tests for one point
(at infinity, vanishing of z² suffices), and that the point is realized by
the reading. -/
theorem focused_even {z : A} (n : ℕ)
    (hz : S.Sec a z)
    (hx : S.Sec ((2:ℕ) • a) x)
    (hy : S.Sec ((3:ℕ) • a) y)
    (hspan : ∀ s, S.Sec ((2*n) • a) s →
      s ∈ Submodule.span K {f | ∃ i j k : ℕ, i + 2*j + 3*k = 2*n ∧ k ≤ 1 ∧
        f = z^i * x^j * y^k})
    (hp :
      (e.read z = 0 ∧ e.read x ≠ 0 ∧ T.Vanishes ((2:ℕ) • a) (z^2)) ∨
      (e.read z ≠ 0 ∧ ∃ c d : K,
        (e.read (x - c • z^2) = 0 ∧ T.Vanishes ((2:ℕ) • a) (x - c • z^2)) ∧
        (e.read (y - d • z^3) = 0 ∧ T.Vanishes ((3:ℕ) • a) (y - d • z^3)))) :
    T.Focused e ((2*n) • a) := by
  rcases hp with ⟨hz0,hxne,hzv⟩ | ⟨hzne,c,d,hx',hy'⟩
  · have hzv' := hzv.root hz (by decide)
    have mx := (Models.normalized (T := T) hx hxne).pow n
    rw [smul_smul, mul_comm] at mx
    refine ⟨_,mx.frame, fun s hs => Models.span mx.frame ?_ (hspan s hs)⟩
    rintro _ ⟨i,j,k,he,hk,rfl⟩
    cases i with
    | zero =>
      obtain rfl : k = 0 := by omega
      rw [show j = n by omega, pow_zero, pow_zero, one_mul, mul_one]
      exact mx
    | succ i =>
      refine Models.of_vanishes mx.frame (by simp [hz0]) ?_
      rw [pow_succ', ← he, mul_comm 2 j, mul_comm 3 k, add_smul, add_smul,
        succ_nsmul', mul_smul, mul_smul]
      exact ((hzv'.mul (hz.pow i)).mul (hx.pow j)).mul (hy.pow k)
  · have mz := Models.normalized (T := T) hz hzne
    have mz2 := mz.pow 2
    have mz3 := mz.pow 3
    have mx := (Models.of_vanishes mz2.frame hx'.1 hx'.2).add (mz2.smul c)
    have my := (Models.of_vanishes mz3.frame hy'.1 hy'.2).add (mz3.smul d)
    rw [sub_add_cancel] at mx my
    have fr := mz.frame.pow (2*n)
    refine ⟨_,fr, fun s hs => Models.span fr ?_ (hspan s hs)⟩
    rintro _ ⟨i,j,k,he,_,rfl⟩
    rw [← he, pow_add, pow_add, pow_mul, pow_mul, mul_comm 2 j, mul_comm 3 k,
      add_smul, add_smul, mul_smul, mul_smul]
    exact ((mz.pow i).mul (mx.pow j)).mul (my.pow k)

end Test
end OAI.NumberTheory.BSD.C15.PK
