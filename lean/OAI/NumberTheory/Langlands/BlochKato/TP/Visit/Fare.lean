module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! ## Tight: Stone tests -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Set

/-- An equivariant embedding into a Stone object. -/
def Solid (E : Point) (X : Type) [MulAction E.M X] : Prop :=
  ∃ (Y : Type) (_ : MulAction E.M Y), E.Stone Y ∧
    ∃ f : X → Y, E.Equivar f ∧ Function.Injective f

/-- Predicate tested by a Stone compact condition. -/
def Tight (E : Point) {X : Type} [MulAction E.M X] (A : Set X) : Prop :=
  ∃ (Y : Type) (_ : MulAction E.M Y), E.Stone Y ∧
    ∃ f : X → Y, E.Equivar f ∧ ∃ s, E.Compact s ∧ f ⁻¹' s = A

variable {E : Point} {X Y : Type} [MulAction E.M X] [MulAction E.M Y]
variable {A B : Set X}

theorem Solid.tight (s : Solid E X) (a : E.Compact A) : Tight E A := by
  obtain ⟨_, _, x, _, h, i⟩ := s
  exact ⟨_, _, x, _, h, _, a.image h, preimage_image_eq _ i⟩

theorem Tight.pre {f : Y → X} (a : Tight E A) (h : E.Equivar f) : Tight E (f ⁻¹' A) := by
  obtain ⟨_, _, x, _, e, _, a, rfl⟩ := a
  exact ⟨_, _, x, _, e.comp h, _, a, rfl⟩

theorem Tight.stable (a : Tight E A) : E.Stable A := by
  obtain ⟨_, _, _, _, e, _, a, rfl⟩ := a
  exact a.stable.preimage e

theorem Tight.inter (a : Tight E A) (b : Tight E B) : Tight E (A ∩ B) := by
  obtain ⟨_, _, x, _, f, _, a, rfl⟩ := a
  obtain ⟨_, _, y, _, g, _, b, rfl⟩ := b
  exact ⟨_, _, x.prod y, _, f.prodMk g, _, x.compact_prod y a b, rfl⟩

open scoped ENNReal

theorem Tight.countable {ι : Type} [Countable ι] {A : ι → Set X} (a : ∀ i, Tight E (A i)) :
    Tight E (⋂ i, A i) ∧ ∀ s,
      E.h s (⋂ i, A i) ≤ ⨆ t : Finset ι, E.h s (⋂ i ∈ t, A i) := by
  classical
  choose Y inst y f e B b eq using a
  let F := fun x i => f i x
  have h : E.Equivar F := fun _ _ => funext fun i => e i _ _
  have z := Point.Stone.pi y
  let U (i) := {p : ∀ i, Y i | p i ∈ B i}
  have u (i) : E.Compact (U i) :=
    z.preimage (y i) (f := fun x : ∀ i, Y i => x i) (fun _ _ => rfl) (b i)
  have p (i) : A i = F ⁻¹' U i := (eq i).symm
  simp_rw [p, ← preimage_iInter]
  refine ⟨⟨_, _, z, F, h, _, z.iInter u, rfl⟩, fun s => ?_⟩
  simp_rw [h.h_preimage]
  have d : Antitone (fun t : Finset ι => ⋂ i ∈ t, U i) :=
    fun _ _ h => iInter_mono fun _ => iInter_mono' fun a => ⟨h a, Subset.rfl⟩
  refine LE.le.trans ?_ (z.h_iInter d.directed_ge (fun _ =>
    z.iInter fun i => z.iInter fun _ => u i) _).le
  refine E.h_mono Subset.rfl (subset_iInter fun i =>
    iInter_subset_of_subset {i} (iInter₂_subset i (Finset.mem_singleton_self _)))

theorem tight_univ : Tight E (univ : Set X) := by
  simpa using (Tight.countable
    (show ∀ _ : Empty, Tight E (univ : Set X) from fun i => i.elim)).1

theorem Solid.sub (x : Solid E X) (a : E.Compact A) : E.Stone a.stable.sub := by
  obtain ⟨_, _, y, f, e, i⟩ := x
  refine y.sub (f := f ∘ Subtype.val) (e.comp <| fun _ _ => rfl) (i.comp Subtype.val_injective) ?_
  change E.Compact (range (f ∘ ((↑) : A → X)))
  rw [range_comp, Subtype.range_coe]
  exact a.image e

theorem Solid.compact (x : Solid E X) (a : E.Compact A) (b : Tight E B) :
    E.Compact (A ∩ B) := by
  obtain ⟨_, _, y, f, e, s, b, rfl⟩ := b
  have h : E.Equivar (fun z : a.stable.sub => (z : X)) := fun _ _ => rfl
  convert ((x.sub a).preimage y (e.comp h) b).image h
  change _ = ((↑) : A → X) '' (((↑) : A → X) ⁻¹' (f ⁻¹' s))
  rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]

theorem Solid.prod (x : Solid E X) (y : Solid E Y) : Solid E (X × Y) := by
  obtain ⟨_, _, x, f, e, i⟩ := x
  obtain ⟨_, _, y, g, e', i'⟩ := y
  exact ⟨_, _, x.prod y, Prod.map f g, (e.comp Point.equivar_fst).prodMk
    (e'.comp Point.equivar_snd), i.prodMap i'⟩

section
variable {ι : Type} [Countable ι] {X : ι → Type} [∀ i, MulAction E.M (X i)]

theorem Solid.pi (x : ∀ i, Solid E (X i)) : Solid E (∀ i, X i) := by
  choose Y inst y f e n using x
  exact ⟨_, _, Point.Stone.pi y, fun x i => f i (x i), fun _ _ => funext fun i => e i _ _,
    fun _ _ h => funext fun i => n i (congrFun h i)⟩

theorem Solid.compact_pi (x : ∀ i, Solid E (X i)) {A : ∀ i, Set (X i)}
    (a : ∀ i, E.Compact (A i)) : E.Compact {p : ∀ i, X i | ∀ i, p i ∈ A i} := by
  have h : E.Equivar (fun (x : ∀ i, (a i).stable.sub) i => (x i : X i)) := fun _ _ => rfl
  convert (Point.Stone.pi fun i => (x i).sub (a i)).range h
  exact Subset.antisymm (fun _ h => ⟨fun i => ⟨_, h i⟩, rfl⟩) (by rintro _ ⟨p, rfl⟩ i; exact (p i).2)

end

section
variable {ι : Type} {A : ι → Set X}

omit [MulAction E.M X] [MulAction E.M Y] in
theorem image_dir (d : Directed (· ⊇ ·) A) (f : X → Y) :
    Directed (· ⊇ ·) (fun i => f '' A i) := fun i j => by
  obtain ⟨k, h, l⟩ := d i j
  exact ⟨k, image_mono h, image_mono l⟩

theorem Solid.h_iInter (x : Solid E X) (d : Directed (· ⊇ ·) A) (a : ∀ i, E.Compact (A i))
    (S : Set X) : E.h S (⋂ i, A i) = ⨆ i, E.h S (A i) := by
  obtain ⟨_, _, y, f, e, n⟩ := x
  have p : (⋂ i, A i) = f ⁻¹' ⋂ i, f '' A i := by
    simp_rw [preimage_iInter, preimage_image_eq _ n]
  rw [p, e.h_preimage, y.h_iInter (image_dir d f)
    (fun i => (a i).image e)]
  simp_rw [← e.h_preimage, preimage_image_eq _ n]

theorem Solid.image_iInter [Nonempty ι] (x : Solid E X) (y : Solid E Y) {f : X → Y} (h : E.Equivar f)
    (d : Directed (· ⊇ ·) A) (a : ∀ i, E.Compact (A i)) :
    f '' (⋂ i, A i) = ⋂ i, f '' A i := by
  obtain ⟨_, _, x, g, e, n⟩ := x
  obtain ⟨_, _, y, v, q, l⟩ := y
  let w := fun t => (g t, v (f t))
  have wn : Function.Injective w := fun _ _ z => n (congrArg Prod.fst z)
  apply image_injective.mpr l
  rw [l.injOn.image_iInter_eq]
  have p (S) : v '' (f '' S) = Prod.snd '' (w '' S) := by rw [image_image, image_image]
  simp_rw [p, wn.injOn.image_iInter_eq]
  exact (x.prod y).image_iInter y Point.equivar_snd (image_dir d w)
    (fun i => (a i).image (e.prodMk (q.comp h)))

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit

/-! ## Fare: Bookkeeping entropy estimates -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Set
open scoped ENNReal

/-- On A, B can be ensured by imposing a Stone condition costing at most c.
A convenient interface; neither A nor B need consciously be kept stable. -/
def Fare (E : Point) {X : Type} [MulAction E.M X] (A B : Set X) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ t : Set X, Tight E t ∧ A ∩ t ⊆ B ∧
    ∀ s, E.Stable s → s ⊆ A → E.h s t ≤ .ofReal c

namespace Fare
variable {E : Point} {X Y : Type} [MulAction E.M X] [MulAction E.M Y]
variable {A B C : Set X} {a b : ℝ}

theorem mk (p : 0 ≤ a) (t : Tight E B) (h : E.h A B ≤ .ofReal a) : Fare E A B a :=
  ⟨p, _, t, inter_subset_right, fun _ _ hs => (E.h_mono hs Subset.rfl).trans h⟩

theorem subset (h : A ⊆ B) : Fare E A B 0 :=
  ⟨le_rfl, _, tight_univ, inter_subset_left.trans h, fun _ _ _ => by simp⟩

theorem up (h : Fare E A B a) (l : a ≤ b) : Fare E A B b := by
  obtain ⟨p, _, t, u, h⟩ := h
  exact ⟨p.trans l, _, t, u, fun _ i j => (h _ i j).trans (ENNReal.ofReal_le_ofReal l)⟩

theorem out (h : Fare E A B a) (l : A ∩ B ⊆ C) : Fare E A C a := by
  obtain ⟨p, _, t, u, h⟩ := h
  exact ⟨p, _, t, (subset_inter inter_subset_left u).trans l, h⟩

theorem give (h : Fare E A B a) (l : B ⊆ C) : Fare E A C a :=
  h.out (inter_subset_right.trans l)

theorem onSet (h : Fare E A B a) (l : C ⊆ A) : Fare E C B a := by
  obtain ⟨p, _, t, u, h⟩ := h
  exact ⟨p, _, t, (inter_subset_inter l Subset.rfl).trans u, fun _ i j => h _ i (j.trans l)⟩

theorem stepBoth (h : Fare E A B a) (k : Fare E (A ∩ B) C b) :
    Fare E A (B ∩ C) (a+b) := by
  obtain ⟨p, _, t, u, h⟩ := h
  obtain ⟨q, _, v, w, k⟩ := k
  refine ⟨add_nonneg p q, _, t.inter v, ?_, fun _ i j => ?_⟩
  · rintro _ ⟨x, y, z⟩
    exact ⟨u ⟨x, y⟩, w ⟨⟨x, u ⟨x, y⟩⟩, z⟩⟩
  · rw [ENNReal.ofReal_add p q]
    exact (i.h_inter ..).trans (add_le_add (h _ i j)
      (k _ (i.inter t.stable) (fun _ x => ⟨j x.1, u ⟨j x.1, x.2⟩⟩)))

theorem step (h : Fare E A B a) (k : Fare E (A ∩ B) C b) : Fare E A C (a+b) :=
  (h.stepBoth k).give inter_subset_right

theorem trans (h : Fare E A B a) (k : Fare E B C b) : Fare E A C (a+b) :=
  h.step (k.onSet inter_subset_right)

theorem both (h : Fare E A B a) (k : Fare E A C b) : Fare E A (B ∩ C) (a+b) :=
  h.stepBoth (k.onSet inter_subset_left)

theorem pre (h : Fare E A B a) {f : Y → X} (e : E.Equivar f) :
    Fare E (f ⁻¹' A) (f ⁻¹' B) a := by
  obtain ⟨p, _, t, u, h⟩ := h
  refine ⟨p, _, t.pre e, fun _ hx => u ⟨hx.1, hx.2⟩, fun _ i j => ?_⟩
  rw [e.h_preimage]
  exact h _ (i.image e) (image_subset_iff.mpr j)

theorem bound (h : Fare E A B a) (s : E.Stable A) : E.h A B ≤ .ofReal a := by
  obtain ⟨_, _, _, u, h⟩ := h
  exact (E.h_mono Subset.rfl u).trans ((s.h_local _).le.trans (h _ s Subset.rfl))

theorem supply (h : Fare E A B a) (x : Solid E X) (s : E.Compact A) :
    ∃ t, E.Compact t ∧ t ⊆ B ∧ E.h A t ≤ .ofReal a := by
  obtain ⟨_, _, t, u, h⟩ := h
  exact ⟨_, x.compact s t, u, (s.stable.h_local _).le.trans (h _ s.stable Subset.rfl)⟩

section
variable {ι : Type} {B : ι → Set X} {a : ι → ℝ}

theorem pack (t : Finset ι) (h : ∀ i ∈ t, Fare E A (B i) (a i)) :
    Fare E A (⋂ i ∈ t, B i) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using (subset (E := E) (subset_univ A))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.set_biInter_insert]
      exact (h i (Finset.mem_insert_self ..)).both (ih (fun i p => h i (Finset.mem_insert_of_mem p)))

theorem count [Countable ι] (s : Summable a) (h : ∀ i, Fare E A (B i) (a i)) :
    Fare E A (⋂ i, B i) (∑' i, a i) := by
  have p := fun i => (h i).1
  choose T t u hT using fun i => (h i).2
  obtain ⟨ht, l⟩ := Tight.countable t
  refine ⟨tsum_nonneg p, _, ht, subset_iInter fun i _ hx => u i ⟨hx.1, mem_iInter.mp hx.2 i⟩,
    fun S hs sub => (l _).trans (iSup_le fun w => ?_)⟩
  exact ((pack w (fun i _ => mk (p i) (t i) (hT i S hs sub))).up
    (s.sum_le_tsum _ fun i _ => p i)).bound hs

theorem all [Countable ι] {P : ι → X → Prop} (s : Summable a)
    (h : ∀ i, Fare E A {x | P i x} (a i)) : Fare E A {x | ∀ i, P i x} (∑' i, a i) :=
  (count s h).give (fun _ hx => mem_iInter.mp hx)

theorem finite [Fintype ι] {P : ι → X → Prop}
    (h : ∀ i, Fare E A {x | P i x} (a i)) : Fare E A {x | ∀ i, P i x} (∑ i, a i) := by
  simpa [tsum_fintype] using all (hasSum_fintype _).summable h

end

theorem pull {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    {A B : Set X} (h : Fare E A B a) (f : Y →ₗ[E.R] X) :
    Fare E (f ⁻¹' A) (f ⁻¹' B) a := h.pre (E.equivar_linearMap f)

end Fare

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit
