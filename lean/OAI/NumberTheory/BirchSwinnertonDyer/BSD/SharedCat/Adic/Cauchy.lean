module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Cauchy sequences of arrows into the fraction object

One can require small differences to literally lift to lattice
multiples, rather than only after an epimorphism. E.g. for torsion-free
targets in the presence of exact sequential colimits these conditions
are equivalent (`Frac.ι` mono, so the lift descends).
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
open CategoryTheory Category Limits Preadditive Filter

variable {C : Type u} [Category.{v} C] [Abelian C] [HasColimitsOfShape ℕ C]
variable {p n m : ℕ} {A B X Y : C}

def Near (n : ℕ) (f : X ⟶ Frac.obj (some p) A) : Prop :=
  ∃ x : X ⟶ A, (p ^ n) • (x ≫ Frac.ι (some p) A) = f

namespace Near

lemma zero : Near n (0 : X ⟶ Frac.obj (some p) A) := ⟨0, by simp⟩

variable {f g : X ⟶ Frac.obj (some p) A}

lemma add (h : Near n f) (k : Near n g) : Near n (f + g) := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := k
  exact ⟨x+y, by rw [add_comp, smul_add]⟩

lemma neg (h : Near n f) : Near n (-f) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨-x, by rw [neg_comp, smul_neg]⟩

lemma sub (h : Near n f) (k : Near n g) : Near n (f - g) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma symm (h : Near n (f - g)) : Near n (g - f) := by
  rw [← neg_sub]; exact h.neg

lemma mono (h : Near n f) (le : m ≤ n) : Near m f := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨(p ^ k) • x, by rw [nsmul_comp, pow_add, mul_smul]⟩

lemma map (h : Near n f) (a : A ⟶ B) :
    Near n (f ≫ (Frac.functor (some p)).map a) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨x ≫ a, by rw [nsmul_comp, assoc, assoc, Frac.ι_map]⟩

lemma pre (h : Near n f) (b : Y ⟶ X) : Near n (b ≫ f) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨b ≫ x, by rw [comp_nsmul, assoc]⟩

lemma sum {I : Type*} (s : Finset I) (a : I → (X ⟶ Frac.obj (some p) A))
    (h : ∀ i ∈ s, Near n (a i)) : Near n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma pow_iff (k : ℕ) : Near (n+k) ((p ^ k) • f) ↔ Near n f := by
  have : IsIso (p • 𝟙 (Frac.obj (some p) A)) :=
    (Frac.isLocal_some_iff ..).mp (Frac.isLocal_obj _ _)
  have ht : TF p (Frac.obj (some p) A) := inferInstanceAs (Mono (p • 𝟙 _))
  have := (ht.pow k).mono
  unfold Near
  rw [add_comm, pow_add]
  refine exists_congr fun x ↦ ?_
  rw [mul_smul]
  exact (by simpa only [comp_nsmul, comp_id] using
    (cancel_mono ((p ^ k) • 𝟙 (Frac.obj (some p) A))
     (g := (p ^ n) • (x ≫ Frac.ι (some p) A)) (h := f)))

lemma vanishing [HasExactColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]
    (t : TF p A) (s : Separated p A) (h : ∀ n, Near n f) : f = 0 := by
  obtain ⟨x,rfl⟩ := h 0
  simp only [pow_zero, one_smul] at *
  have : Mono (Frac.ι (some p) A) := Frac.mono_ι fun _ ↦ t.mono
  suffices x = 0 by rw [this, zero_comp]
  apply s.hom_ext
  intro n
  obtain ⟨y, hy⟩ := h n
  rw [← nsmul_comp, cancel_mono] at hy
  rw [← hy, nsmul_comp_mk, zero_comp]

end Near

def Tends (u : ℕ → (X ⟶ Frac.obj (some p) A)) (f : X ⟶ Frac.obj (some p) A) : Prop :=
  ∀ n, ∀ᶠ i in atTop, Near n (u i - f)

def Cauchy (u : ℕ → (X ⟶ Frac.obj (some p) A)) : Prop :=
  ∀ n, ∀ᶠ i in atTop, Near n (u (i+1) - u i)

variable {u : ℕ → (X ⟶ Frac.obj (some p) A)} {f g : X ⟶ Frac.obj (some p) A}

namespace Tends

lemma of_eventually (h : ∀ᶠ i in atTop, u i = f) : Tends u f :=
  fun _ ↦ h.mono fun _ hi ↦ by rw [hi, sub_self]; exact .zero

lemma map (h : Tends u f) (a : A ⟶ B) :
    Tends (fun i ↦ u i ≫ (Frac.functor (some p)).map a)
      (f ≫ (Frac.functor (some p)).map a) :=
  fun n ↦ (h n).mono fun _ hi ↦ by rw [← sub_comp]; exact hi.map a

lemma pre (h : Tends u f) (b : Y ⟶ X) :
    Tends (fun i ↦ b ≫ u i) (b ≫ f) :=
  fun n ↦ (h n).mono fun _ hi ↦ by rw [← comp_sub]; exact hi.pre b

lemma unique [HasExactColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]
    (h : Tends u f) (k : Tends u g) (t : TF p A) (s : Separated p A) : f = g :=
  sub_eq_zero.mp <| Near.vanishing t s fun n ↦ by
    obtain ⟨i, hi, ki⟩ := ((h n).and (k n)).exists
    simpa using hi.symm.add ki

end Tends

namespace Cauchy

lemma tail (h : Cauchy u) (n : ℕ) :
    ∃ k, ∀ i ≥ k, Near n (u i - u k) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h n)
  refine ⟨k, fun i hi ↦ ?_⟩
  induction i, hi using Nat.le_induction with
  | base => rw [sub_self]; exact .zero
  | succ i hi ih => simpa using (hk i hi).add ih

lemma tends [HasLimitsOfShape ℕᵒᵖ C] (h : Cauchy u) (c : Complete p A) :
    ∃ f, Tends u f := by
  choose k hk using tail h
  have hn (n) : Near n (u (k (n+1)) - u (k n)) := by
    let m := max (k (n+1)) (k n)
    simpa using ((hk (n+1) m (le_max_left ..)).mono (Nat.le_add_right _ 1)).symm.add
      (hk n m (le_max_right ..))
  choose x hx using hn
  let a := Frac.ι (some p) A
  have e (n) : u (k 0) + trunc p x n ≫ a = u (k n) := by
    induction n with
    | zero => simp [trunc]
    | succ n ih =>
      rw [trunc, add_comp, nsmul_comp, ← add_assoc, ih, hx, add_sub_cancel]
  have := c.isIso
  let b := inv (ι p A)
  refine ⟨u (k 0) + Hat.series p x ≫ b ≫ a, fun n ↦ eventually_atTop.mpr
    ⟨k n, fun i hi ↦ ?_⟩⟩
  rw [Hat.series_trunc _ _ n, add_comp, nsmul_comp, assoc, IsIso.hom_inv_id_assoc,
    ← add_assoc, e, ← sub_sub]
  exact (hk n i hi).sub ⟨_, by rw [← assoc]⟩


lemma map (h : Cauchy u) (a : A ⟶ B) :
    Cauchy (fun i ↦ u i ≫ (Frac.functor (some p)).map a) :=
  fun n ↦ (h n).mono fun _ hi ↦ by rw [← sub_comp]; exact hi.map a

lemma of_pow (k : ℕ) (h : Cauchy (fun i ↦ (p ^ k) • u i)) : Cauchy u :=
  fun n ↦ (h (n+k)).mono fun _ hi ↦ (Near.pow_iff k).mp (by rw [smul_sub]; exact hi)

end Cauchy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
