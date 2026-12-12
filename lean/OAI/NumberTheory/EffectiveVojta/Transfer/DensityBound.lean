module

public import OAI.NumberTheory.EffectiveVojta.GrowthComparison

/-!
# Costs controlled by a density

`Controlled d` (`|x| ≤ n • d` for some standard `n`) in a lattice ordered group;
elementary API paralleling `Modest` in `OAI.NumberTheory.EffectiveVojta.GrowthComparison`.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

variable {A : Type*} [AddCommGroup A] [Lattice A]

def Controlled (d x : A) : Prop := ∃ n : ℕ, |x| ≤ n • d

namespace Controlled

variable {d x y z : A}

lemma of_abs_le (hx : Controlled d x) (hy : |y| ≤ |x|) : Controlled d y :=
  hx.imp fun _ => le_trans hy

variable [IsOrderedAddMonoid A]

lemma zero : Controlled d 0 := ⟨0, by simp⟩

lemma self (hd : 0 ≤ d) : Controlled d d := ⟨1, by simp [abs_of_nonneg hd]⟩

lemma abs (hx : Controlled d x) : Controlled d |x| := hx.of_abs_le (abs_abs _).le

omit [IsOrderedAddMonoid A] in
lemma neg (hx : Controlled d x) : Controlled d (-x) := hx.of_abs_le (abs_neg _).le

lemma of_le (hx : Controlled d x) (hy : 0 ≤ y) (h : y ≤ x) : Controlled d y :=
  hx.of_abs_le (by rw [abs_of_nonneg hy]; exact h.trans (le_abs_self _))

lemma mono {d' : A} (hx : Controlled d x) (h : d ≤ d') : Controlled d' x :=
  hx.imp fun _ hn => hn.trans (nsmul_le_nsmul_right h _)

lemma add (hx : Controlled d x) (hy : Controlled d y) : Controlled d (x + y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨n + m, by rw [add_nsmul]; exact (abs_add_le x y).trans (add_le_add hn hm)⟩

lemma sub (hx : Controlled d x) (hy : Controlled d y) : Controlled d (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma of_le_of_le (hx : Controlled d x) (hz : Controlled d z) (a : x ≤ y) (b : y ≤ z) :
    Controlled d y := by
  apply (hx.abs.add hz.abs).of_abs_le
  refine le_trans ?_ (le_abs_self _)
  refine sup_le (b.trans ?_) ((neg_le_neg a).trans ?_)
  · exact (le_abs_self z).trans (le_add_of_nonneg_left (abs_nonneg _))
  · exact (neg_le_abs x).trans (le_add_of_nonneg_right (abs_nonneg _))

lemma sup (hx : Controlled d x) (hy : Controlled d y) : Controlled d (x ⊔ y) := by
  refine hx.of_le_of_le (hx.abs.add hy.abs) le_sup_left (sup_le ?_ ?_)
  · exact (le_abs_self x).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (le_abs_self y).trans (le_add_of_nonneg_left (abs_nonneg _))

lemma nsmul (hx : Controlled d x) (n : ℕ) : Controlled d (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

variable {ι : Type*} {s : Finset ι} {u : ι → A}

lemma sum (hu : ∀ i ∈ s, Controlled d (u i)) : Controlled d (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hu

lemma sup' (hs : s.Nonempty) (hu : ∀ i ∈ s, Controlled d (u i)) :
    Controlled d (s.sup' hs u) :=
  Finset.sup'_induction hs u (fun _ h _ => h.sup) hu

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {F : Type*} [FunLike F A R] [AddMonoidHomClass F A R]

omit [IsOrderedAddMonoid A] in
lemma modest (hx : Controlled d x) (f : F) (hf : Monotone f) : Modest (f d) (f x) := by
  obtain ⟨n, hn⟩ := hx
  rw [abs_le'] at hn
  refine ⟨n, ?_⟩
  rw [abs_le', ← nsmul_eq_mul, ← map_nsmul, ← map_neg]
  exact ⟨hf hn.1, hf hn.2⟩

end Controlled

end OAI.NumberTheory.EffectiveVojta.Transfer
