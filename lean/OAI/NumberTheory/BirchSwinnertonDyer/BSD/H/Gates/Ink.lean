module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Bin

@[expose] public section
noncomputable section

/-!
# Closure calculus for formulas in spectral projections

We use "inks": additive classes closed under projections. A stroke is
a linear combination of strings of cuts; lace is formed similarly with
two inputs and a multiplication. Thus inks are preserved by strokes;
if inks I,J multiply into K, lace over I,J lands in K. Also spectral
support propagates on axes not involved in the cuts.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

open Spectral

structure Ink (R : Type) [CommRing R] [Spectra R] where
  holds : R → Prop
  zero : holds 0
  add : ∀ {x y}, holds x → holds y → holds (x+y)
  neg : ∀ {x}, holds x → holds (-x)
  lo : ∀ {x}, holds x → ∀ t, holds (lo t x)
  up : ∀ {x}, holds x → ∀ l a δ, holds (up l a δ x)

variable {R : Type} [CommRing R] [Spectra R]

instance : CoeFun (Ink R) (fun _ => R → Prop) := ⟨Ink.holds⟩

namespace Ink

variable (I : Ink R)

protected lemma sub {x y} (hx : I x) (hy : I y) : I (x-y) := by
  rw [sub_eq_add_neg]; exact I.add hx (I.neg hy)

protected lemma sum {ι : Type*} {f : ι → R} {s : Finset ι}
    (h : ∀ i ∈ s, I (f i)) : I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact I.zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact I.add (h _ (by simp)) (ih fun _ e => h _ (Finset.mem_insert_of_mem e))

protected lemma natCast_mul {x} (hx : I x) (n : ℕ) : I ((n:R)*x) := by
  induction n with
  | zero => simpa using I.zero
  | succ n ih => simpa [add_mul] using I.add ih hx

protected lemma intCast_mul {x} (hx : I x) (n : ℤ) : I ((n:R)*x) := by
  cases n with
  | ofNat n => simpa using I.natCast_mul hx n
  | negSucc n =>
    rw [show Int.negSucc n = -(n.succ:ℤ) from rfl, Int.cast_neg, Int.cast_natCast,neg_mul]
    exact I.neg (I.natCast_mul hx (n+1))

protected lemma listen {x} (hx : I x) (A : Band) : I (listen A x) :=
  I.sub (I.lo hx _) (I.lo hx _)

/-- Raw multiplication carries I,J into K. -/
def Mix (J K : Ink R) := ∀ ⦃x y⦄, I x → J y → K (x*y)

end Ink

/-- A unary formula involving projection along indicated axes. -/
inductive Stroke (M : Set (Fin 7)) : (R →+ R) → Prop
  | id : Stroke M (.id R)
  | lo (t : ℝ) : Stroke M (lo t)
  | up (l : Line) (a δ : ℝ) (hl : l.axis ∈ M) : Stroke M (up l a δ)
  | sub {f g} : Stroke M f → Stroke M g → Stroke M (f-g)
  | comp {f g} : Stroke M f → Stroke M g → Stroke M (f.comp g)

/-- A bilinear formula. -/
inductive Lace (M : Set (Fin 7)) : (R → R → R) → Prop
  | basic {f g h} : Stroke M f → Stroke M g → Stroke M h →
      Lace M (fun x y => h (f x * g y))
  | zero : Lace M (fun _ _ => 0)
  | sub {f g} : Lace M f → Lace M g → Lace M (fun x y => f x y - g x y)

variable {M : Set (Fin 7)}

def Free (L : Set Line) (M : Set (Fin 7)) :=
  ∀ l ∈ L, l.axis ∉ M

lemma free_empty : Free ∅ M := by simp [Free]

lemma compat_insert {L : Set Line} (h : Compat L) {l : Line}
    (hl : ∀ k ∈ L, k.axis ≠ l.axis) : Compat (insert l L) := by
  rintro a (rfl | ha) b (rfl | hb) e
  · rfl
  · exact (hl _ hb e.symm).elim
  · exact (hl _ ha e).elim
  · exact h ha hb e

namespace Stroke

variable {f : R →+ R}

protected lemma zero : Stroke M (0 : R →+ R) := by
  simpa using sub (M := M) (.id (R := R)) .id

lemma on_ink (hf : Stroke M f) {I : Ink R} {x} (hx : I x) : I (f x) := by
  induction hf generalizing x with
  | id => exact hx
  | lo => exact I.lo hx _
  | up => exact I.up hx _ _ _
  | sub _ _ p q => exact I.sub (p hx) (q hx)
  | comp _ _ p q => exact p (q hx)

lemma live [Spectral R] (hf : Stroke M f)
    {L} (hL : Free L M) {x z} (v : Live L (f x) z) : Live L x z := by
  induction hf generalizing x with
  | id => exact v
  | lo => exact (live_lo v).1
  | up _ _ _ hl =>
    exact live_of_up v (compat_insert (live_compat v) (fun k hk e => hL k hk (e ▸ hl)))
  | sub _ _ p q =>
    rw [AddMonoidHom.sub_apply] at v
    exact (live_sub v).elim p q
  | comp _ _ p q => exact q (p v)

lemma widen (hf : Stroke M f) {N} (h : M ⊆ N) : Stroke N f := by
  induction hf with
  | id => exact .id
  | lo => exact .lo _
  | up _ _ _ hl => exact .up _ _ _ (h hl)
  | sub _ _ p q => exact .sub p q
  | comp _ _ p q => exact .comp p q

protected lemma upper (t) : Stroke M (R := R) (upper t) := .sub .id (.lo _)

protected lemma listen (I) : Stroke M (R := R) (listen I) := .sub (.lo _) (.lo _)

protected lemma down (l : Line) (a δ) (hl : l.axis ∈ M) : Stroke M (R := R) (down l a δ) :=
  .sub .id (.up _ _ _ hl)

protected lemma tail (l : Line) (g n δ i) (hl : l.axis ∈ M) :
    Stroke M (R := R) (tail l g n δ i) := by
  rw [Gates.tail,clip]
  split_ifs
  · exact .id
  · exact .up _ _ _ hl
  · exact .zero

protected lemma piece (l : Line) (g n δ i) (hl : l.axis ∈ M) :
    Stroke M (R := R) (piece l g n δ i) :=
  .sub (.tail _ _ _ _ _ hl) (.tail _ _ _ _ _ hl)

lemma listen_comm [Spectral R] (hf : Stroke M f) (I : Band) (x : R) :
    listen I (f x) = f (listen I x) := by
  induction hf generalizing x with
  | id => rfl
  | lo => exact (lo_listen ..).symm
  | up => exact listen_up ..
  | sub _ _ p q => simp [p,q]
  | comp _ _ p q => simp [p,q]

end Stroke

namespace Lace

variable {f : R → R → R}

lemma mix (hf : Lace M f) {I J K : Ink R} (h : I.Mix J K)
    {x y} (hx : I x) (hy : J y) : K (f x y) := by
  induction hf with
  | basic a b c => exact c.on_ink (h (a.on_ink hx) (b.on_ink hy))
  | zero => exact K.zero
  | sub _ _ p q => exact K.sub p q

lemma live [Spectral R] (hf : Lace M f)
    {L} (hL : Free L M) {x y z} (v : Live L (f x y) z) :
    ∃ u w, Live L x u ∧ Live L y w ∧ Sums L z u w := by
  induction hf with
  | basic a b c =>
    obtain ⟨u,w,hx,hy,e⟩ := live_mul (c.live hL v)
    exact ⟨u,w,a.live hL hx,b.live hL hy,e⟩
  | zero => exact (live_zero v).elim
  | sub _ _ p q => exact (live_sub v).elim p q

lemma add_left (hf : Lace M f) (x y z) : f (x+y) z = f x z + f y z := by
  induction hf with
  | basic => simp [add_mul]
  | zero => exact (add_zero _).symm
  | sub _ _ p q => simp only [p,q]; abel

lemma add_right (hf : Lace M f) (x y z) : f x (y+z) = f x y + f x z := by
  induction hf with
  | basic => simp [mul_add]
  | zero => exact (add_zero _).symm
  | sub _ _ p q => simp only [p,q]; abel

lemma zero_left (hf : Lace M f) (y) : f 0 y = 0 := by
  simpa using hf.add_left 0 0 y

lemma zero_right (hf : Lace M f) (x) : f x 0 = 0 := by
  simpa using hf.add_right x 0 0

protected lemma add {g} (hf : Lace M f) (hg : Lace M g) : Lace M (fun x y => f x y + g x y) := by
  simpa using hf.sub (zero.sub hg)

protected lemma sum {ι : Type*} {s : Finset ι} {f : ι → R → R → R}
    (hf : ∀ i ∈ s, Lace M (f i)) :
    Lace M (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lace.zero
  | insert _ _ h ih =>
    simp only [Finset.sum_insert h]
    exact (hf _ (by simp)).add (ih fun _ e => hf _ (Finset.mem_insert_of_mem e))

lemma pre {a b} (hf : Lace M f) (ha : Stroke M a) (hb : Stroke M b) :
    Lace M (fun x y => f (a x) (b y)) := by
  induction hf with
  | basic u v w => exact Lace.basic (u.comp ha) (v.comp hb) w
  | zero => exact .zero
  | sub _ _ p q => exact p.sub q

lemma post {a} (hf : Lace M f) (ha : Stroke M a) :
    Lace M (fun x y => a (f x y)) := by
  induction hf with
  | basic u v w => exact Lace.basic u v (ha.comp w)
  | zero => simpa using Lace.zero
  | sub _ _ p q => simpa only [map_sub] using p.sub q

end Lace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
