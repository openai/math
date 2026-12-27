module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Basic

/-!
# Successive strips and expansions along an orbit
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

namespace Geometry

/-- Array in a strip. Arguments: linear form, start, width, array. -/
def Ribbon (D : Geometry I X) (f : Form I) (a d : ℝ) (x : Series I X) : Prop :=
  ∀ᶠ t in D.supp x, f t ∈ Set.Ico a (a+d)

variable {D : Geometry I X} {f : Form I} {a b d h s : ℝ} {x y : Series I X}
variable {U V : LM I (End X)}

lemma ribbon_iff :
    D.Ribbon f a d x ↔ (D.cut (slab f a (a+d))).act x = x := by
  simp only [Ribbon, ← D.zone, mem_slab]

lemma Ribbon.proj (hx : D.Ribbon f a d x) : (D.cut (slab f a (a+d))).act x = x :=
  ribbon_iff.mp hx

lemma ribbon_cut (D : Geometry I X) (f : Form I) (a d : ℝ) (x : Series I X) :
    D.Ribbon f a d ((D.cut (slab f a (a+d))).act x) :=
  (D.supp_cut _ _).mono fun _ => mem_slab.mp

lemma Ribbon.enlarge (hx : D.Ribbon f a d x) (hl : b ≤ a) (hr : a + d ≤ b + h) :
    D.Ribbon f b h x :=
  hx.mono fun _ hy => Set.Ico_subset_Ico hl hr hy

lemma Ribbon.widen (hx : D.Ribbon f a d x) (hd : d ≤ h) : D.Ribbon f a h x :=
  hx.enlarge le_rfl (by gcongr)

lemma Ribbon.cut (hx : D.Ribbon f a d x) (z : Zone I) :
    D.Ribbon f a d ((D.cut z).act x) :=
  D.supp_cut_le z x hx

lemma Ribbon.zero : D.Ribbon f a d 0 := ribbon_iff.mpr (map_zero _)

lemma Ribbon.add (hx : D.Ribbon f a d x) (hy : D.Ribbon f a d y) :
    D.Ribbon f a d (x+y) :=
  ribbon_iff.mpr (by rw [map_add, hx.proj, hy.proj])

lemma Ribbon.sub (hx : D.Ribbon f a d x) (hy : D.Ribbon f a d y) :
    D.Ribbon f a d (x-y) :=
  ribbon_iff.mpr (by rw [map_sub, hx.proj, hy.proj])

lemma Ribbon.sum {ι : Type*} {A : Finset ι} {g : ι → Series I X}
    (hg : ∀ i ∈ A, D.Ribbon f a d (g i)) :
    D.Ribbon f a d (∑ i ∈ A, g i) :=
  ribbon_iff.mpr (by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => (hg i hi).proj)

lemma Ribbon.lower (hx : D.Ribbon f a d x) : (D.cut (high f a)).act x = x :=
  D.high_iff.mp (hx.mono fun _ ht => ht.1)

lemma Ribbon.upper (hx : D.Ribbon f a d x) : (D.cut (high f (a+d))).act x = 0 :=
  D.low_iff.mp (hx.mono fun _ ht => ht.2)

lemma Ribbon.eq_zero (hx : D.Ribbon f a 0 x) : x = 0 := by
  rw [← hx.lower]
  simpa using hx.upper

lemma Slides.ribbon (h : D.Slides U f s) (hx : D.Ribbon f a d x) :
    D.Ribbon f (a+s) d (U.act x) := by
  unfold Ribbon
  simp only [Set.mem_Ico, eventually_and, D.high_iff, D.low_iff]
  constructor
  · rw [← LM.act_mul, ← h, LM.act_mul, hx.lower]
  · rw [add_right_comm, ← LM.act_mul, ← h, LM.act_mul, hx.upper, map_zero]

lemma Level.ribbon (h : D.Level U f) (hx : D.Ribbon f a d x) :
    D.Ribbon f a d (U.act x) := by
  simpa using h.slides.ribbon hx

lemma Slides.ribbon_pow (h : D.Slides U f s) (hx : D.Ribbon f a d x) (n : ℕ) :
    D.Ribbon f (a+n*s) d ((U^n).act x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', LM.act_mul, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact h.ribbon ih

/-- Support after n differences: end increases by n steps. -/
lemma Slides.ribbon_diff (h : D.Slides U f s) (hs : 0 ≤ s)
    (hx : D.Ribbon f a d x) (n : ℕ) :
    D.Ribbon f a (d + n*s) (((U-1)^n).act x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', LM.act_mul, LM.act_sub, LM.act_one, Nat.cast_succ, add_mul, one_mul]
    exact Ribbon.sub ((h.ribbon ih).enlarge (by linarith) (by linarith))
      (ih.widen (by linarith))

/-- Recovery at top strip. -/
lemma Slides.recover (h : D.Slides U f s) (hs : 0 ≤ s)
    (hx : D.Ribbon f a s x) (n : ℕ) :
    (D.cut (high f (a+n*s))).act (((U-1)^n).act x) = (U^n).act x := by
  induction n with
  | zero => simpa using hx.lower
  | succ n ih =>
    have hup : (D.cut (high f (a+n*s+s))).act (((U-1)^n).act x) = 0 := by
      rw [add_assoc, add_comm _ s]
      exact (h.ribbon_diff hs hx n).upper
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
      pow_succ', LM.act_mul, LM.act_sub, LM.act_one, map_sub, hup, sub_zero,
      ← LM.act_mul, ← h, LM.act_mul, ih, ← LM.act_mul, ← pow_succ']

end Geometry

omit [Length C] [Fintype I] in
lemma exchange {A B : LM I (End X)} (h : Commute A B) (x : Series I X) :
    A.act (B.act x) = B.act (A.act x) := by
  rw [← LM.act_mul, h.eq, LM.act_mul]

lemma vanish_power {A : Type*} [MonoidWithZero A] {r n : A} {i j : ℕ}
    (h : r*n^i = 0) (le : i ≤ j) : r*n^j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, ← mul_assoc, h, zero_mul]

lemma difference_frobenius {A : Type*} [Ring A] (p : Nat.Primes)
    (hk : ((p : ℕ) : A) = 0) (x : A) (k : ℕ) :
    (x-1)^((p : ℕ)^k) = x^((p : ℕ)^k) - 1 := by
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim ..
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
  have : CharP A (p : ℕ) := ringChar.of_eq
    ((Nat.dvd_prime p.prop |>.mp (ringChar.dvd hk)).resolve_left (CharP.char_ne_one A _))
  rw [sub_pow_char_pow_of_commute _ _ (.one_right _), one_pow]

section
omit [Length C] [Fintype I]

/-- Sum of successive powers applied to coefficients. -/
def orbitSum (N : LM I (End X)) {d : ℕ} (g : Fin d → Series I X) : Series I X :=
  ∑ i, (N^i.val).act (g i)

lemma orbitSum_nil (N : LM I (End X)) (g : Fin 0 → Series I X) :
    orbitSum N g = 0 := by simp [orbitSum]

lemma orbitSum_succ (N : LM I (End X)) {d : ℕ} (g : Fin (d+1) → Series I X) :
    orbitSum N g = g 0 + N.act (orbitSum N (fun i : Fin d => g i.succ)) := by
  unfold orbitSum
  rw [Fin.sum_univ_succ]
  simp [pow_succ', map_sum, LM.act_mul]

lemma orbitSum_cons (N : LM I (End X)) (x) {d : ℕ} (g : Fin d → Series I X) :
    orbitSum N (Fin.cons x g) = x + N.act (orbitSum N g) := by
  rw [orbitSum_succ]
  simp

variable {N R : LM I (End X)}

/--
Independence on a slot by a top-power test. N preserves the kernel,
and its (d+1)-st power vanishes there on the slot.
-/
lemma orbitSum_independent (P : Series I X → Prop) {d : ℕ}
    (pres : R*N*R = R*N) (van : R * N^(d+1) = 0)
    (top : ∀ x, P x → (R*N^d).act x = 0 → x = 0)
    {g : Fin (d+1) → Series I X} (hg : ∀ i, P (g i))
    (h : R.act (orbitSum N g) = 0) :
    ∀ i, g i = 0 := by
  have power (k : ℕ) : R.act ((N^k).act (orbitSum N g)) = 0 := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', LM.act_mul, ← LM.act_mul, ← pres, LM.act_mul, ih, map_zero]
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply top _ (hg i)
    have e := power (d-i.val)
    rw [orbitSum, map_sum, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
    · rwa [← LM.act_mul (N^_), ← pow_add, Nat.sub_add_cancel (by omega), ← LM.act_mul] at e
    · intro j _ hne
      rw [← LM.act_mul (N^_), ← pow_add, ← LM.act_mul]
      rcases hne.lt_or_gt with hlt|hgt
      · rw [ih j hlt, map_zero]
      · rw [vanish_power van (by omega), LM.act_zero]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
