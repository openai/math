module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Sign

@[expose] public section
noncomputable section

/-!
# Patch fan calculus

We split triples of inputs, slotwise, into leaves. Each input is an indexed
family of wires. Two guarantees:
* scattering: trilinear expressions on leaf values, summed over leaves,
  recover the original;
* projection: on positive frequencies there is a common projection formula
  across each slot (all indices).

This file organizes the composition, keeping track of width, budget,
number of leaves. We
use the calculus to build narrow patches in which the three slots have
well separated joint slopes.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

abbrev Slot := Fin 3

abbrev Triple (α : Type*) := Slot → α

abbrev Tri (R : Type*) [AddCommGroup R] :=
  MultilinearMap ℤ (fun _ : Slot => R) R

/-- Finite index type (small). -/
structure Deck where
  carrier : Type
  [finite : Fintype carrier]

instance : CoeSort Deck (Type) := ⟨Deck.carrier⟩
attribute [instance] Deck.finite

def Deck.of (ι : Type) [Fintype ι] : Deck := ⟨ι⟩

def Deck.card (d : Deck) : ℝ := Fintype.card d

lemma Deck.card_nn (d : Deck) : 0 ≤ d.card := Nat.cast_nonneg _

def Deck.sigma (d : Deck) (f : d → Deck) : Deck := .of (Σ i, f i)

lemma Deck.card_sigma (d : Deck) (f : d → Deck) :
    (d.sigma f).card = ∑ i, (f i).card := by
  change (Fintype.card (Σ i, f i) : ℝ) = _
  simp [Fintype.card_sigma, Deck.card]

namespace Fan

/-- Local state: each slot has a family of wires. -/
structure Scene (W : Type) [CommRing W] (α : Type) where
  tests : Set (Test W)
  data : Triple (α → W)

variable {W : Type} [CommRing W] {α : Type}

def Scene.vec (s : Scene W α) (t : Test W) (q : Triple α) : Triple t.R :=
  fun i => t (s.data i (q i))

/-- Common projection across a slot. -/
def Projected {R : Type} [CommRing R] [Spectra R] (x y : α → R) :=
  ∀ I, ∃ f, Stroke Set.univ f ∧ ∀ a, listen I (y a) = f (listen I (x a))

lemma Projected.refl {R : Type} [CommRing R] [Spectra R] (x : α → R) :
    Projected x x :=
  fun _ => ⟨_,.id,fun _ => rfl⟩

lemma Projected.trans {R : Type} [CommRing R] [Spectra R] {x y z : α → R}
    (p : Projected x y) (q : Projected y z) : Projected x z := by
  intro I
  obtain ⟨f,a,h⟩ := p I
  obtain ⟨g,b,k⟩ := q I
  exact ⟨_,b.comp a,fun i => by rw [k,h]; rfl⟩

/-- Fan of leaves bought with test set u. -/
structure Scatter (u : Set (Test W)) (s : Scene W α)
    {ι : Type} [Fintype ι] (f : ι → Scene W α) : Prop where
  tests : ∀ i, s.tests ∩ u ⊆ (f i).tests
  proj : ∀ t ∈ s.tests ∩ u, ∀ i j, Projected
    (fun a => t (s.data j a)) (fun a => t ((f i).data j a))
  sum : ∀ t ∈ s.tests ∩ u, ∀ (F : Tri t.R) q,
    ∑ i, F ((f i).vec t q) = F (s.vec t q)

variable {s : Scene W α}

lemma Scatter.one (s : Scene W α) :
    Scatter Set.univ s (fun (_ : Unit) => s) :=
  ⟨fun _ => Set.inter_subset_left,fun _ _ _ _ => .refl _,by simp⟩

lemma Scatter.bind {d : Deck} {e : d → Deck}
    {f : d → Scene W α} {g : ∀ i, e i → Scene W α} {u v} {w : d → Set (Test W)}
    (p : Scatter u s f) (q : ∀ i, Scatter (w i) (f i) (g i)) (h : ∀ i, v ⊆ w i) :
    Scatter (u ∩ v) s (fun x : (Σ i, e i) => g x.1 x.2) := by
  have old : s.tests ∩ (u ∩ v) ⊆ s.tests ∩ u := fun _ z => ⟨z.1,z.2.1⟩
  have sub (i) : s.tests ∩ (u ∩ v) ⊆ (f i).tests ∩ w i :=
    fun _ z => ⟨p.tests i (old z), h i z.2.2⟩
  refine ⟨fun x => (sub x.1).trans ((q x.1).tests x.2), ?_, ?_⟩
  · exact fun t ht x j => (p.proj t (old ht) x.1 j).trans
      ((q x.1).proj t (sub _ ht) x.2 j)
  · intro t ht F a
    rw [Fintype.sum_sigma]
    simp_rw [fun i => (q i).sum t (sub _ ht)]
    exact p.sum t (old ht) F a

variable [Shop W] [Fintype α]

/-- Bounds at a clock stage. -/
structure Fit (M : Clock W) (B : α → ℝ) (d : ℕ) (s : Scene W α) : Prop where
  card : Fintype.card α ≤ M d
  fits : ∀ i a, M.Fits d (s.data i a) (B a)

variable {M : Clock W} {B : α → ℝ} {d e k : ℕ}

lemma Fit.mono (h : Fit M B d s) (r : d ≤ e) : Fit M B e s :=
  ⟨h.card.trans (M.mono r),fun i a => (h.fits i a).mono r⟩

/-- Buy a fan from stage d to e with postcondition P on each leaf. The
number of leaves grows at most like the clock ratio. -/
def Spread (M : Clock W) (B : α → ℝ) (d e : ℕ) (s : Scene W α)
    (P : Scene W α → Prop) :=
  M.Run d e (fun u => ∃ (D : Deck) (f : D → Scene W α),
    D.card ≤ M e / M d ∧ Scatter u s f ∧
    ∀ i, Fit M B e (f i) ∧ P (f i))

namespace Spread

variable {P Q : Scene W α → Prop}

protected lemma pure (hs : Fit M B d s) (h : d ≤ e) (p : P s) :
    Spread M B d e s P :=
  Clock.Run.pure h ⟨Deck.of Unit,fun _ => s,by
    change (Fintype.card Unit : ℝ) ≤ _
    simpa using (one_le_div (M.pos d)).mpr (M.mono h),
    Scatter.one s, fun _ => ⟨hs.mono h,p⟩⟩

protected lemma map (p : Spread M B d e s P) (g : ∀ t, P t → Q t) :
    Spread M B d e s Q :=
  Clock.Run.map p (by
    rintro _ ⟨D,f,c,a,b⟩
    exact ⟨_,_,c,a,fun i => ⟨(b i).1,g _ (b i).2⟩⟩)

lemma after (p : Spread M B d e s P) (h : e ≤ k) :
    Spread M B d k s P :=
  (Clock.Run.after p h).map (by
    rintro _ ⟨D,f,c,a,b⟩
    exact ⟨_,_, c.trans (div_le_div_of_nonneg_right (M.mono h) (M.nn _)),a,
      fun i => ⟨(b i).1.mono h,(b i).2⟩⟩)

lemma before (p : Spread M B d e s P) (h : k ≤ d) :
    Spread M B k e s P :=
  (Clock.Run.before p h).map (by
    rintro _ ⟨D,f,c,a,b⟩
    exact ⟨_,_, c.trans (div_le_div_of_nonneg_left (M.nn _) (M.pos _) (M.mono h)),a,b⟩)

protected lemma bind (p : Spread M B d e s P) (h : e < k)
    (next : ∀ t, Fit M B (e+1) t → P t → Spread M B (e+1) k t Q) :
    Spread M B d k s Q := by
  refine Clock.Run.bind p ?_
  rintro u ⟨D,f,c,a,b⟩
  have sub (i) := next _ ((b i).1.mono (by omega)) (b i).2
  have small := c.trans (div_le_self (M.nn _) (M.one _))
  refine (Clock.Run.many sub (by omega) h small).map ?_
  intro v hv
  choose w hw E g r sc post using hv
  refine ⟨D.sigma E, (fun x : (Σ i, E i) => g x.1 x.2), ?_,
    a.bind sc hw, fun x => post x.1 x.2⟩
  rw [Deck.card_sigma]
  calc
    _ ≤ ∑ _ : D, M k / M e := Finset.sum_le_sum fun i _ =>
      (r i).trans (div_le_div_of_nonneg_left (M.nn _) (M.pos _) (M.mono (by omega)))
    _ = D.card * (M k / M e) := by simp [Deck.card]
    _ ≤ (M e / M d) * (M k / M e) :=
      mul_le_mul_of_nonneg_right c (div_nonneg (M.nn _) (M.nn _))
    _ = _ := by have := M.pos e; have := M.pos d; field_simp

end Spread
end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
