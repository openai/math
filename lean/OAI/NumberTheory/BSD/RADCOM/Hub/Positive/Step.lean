module
public import Mathlib.Data.Set.Finite.Lattice
public import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Signature

/-!
# Positive diagram lemma, part I

Finite support operations, counting, thinning.
One step of the (special-model-like) construction:
solve all compatible requests over given names into a larger set.
-/
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Positive
open Cardinal Set

noncomputable section
universe u
variable {X Y Z : Type u} {L : Language.{u}}

namespace Language

def Supported (s : Set X) (D : L.Diagram X) : Prop :=
  ∀ ⦃Y : Type u⦄ ⦃f g : X → Y⦄, EqOn f g s → EqOn (L.map f) (L.map g) D

variable {D E : L.Diagram X} {s t : Set X}

lemma Supported.mono (h : Supported s D) (hst : s ⊆ t) : Supported t D :=
  fun _ _ _ he => h (he.mono hst)

lemma Supported.subset (h : Supported s D) (he : E ⊆ D) : Supported s E :=
  fun _ _ _ hfg => (h hfg).mono he

lemma Supported.union (h : Supported s D) (k : Supported s E) :
    Supported s (D ∪ E) := fun _ _ _ he => (h he).union (k he)

lemma supported_iUnion {I : Sort*} {d : I → L.Diagram X}
    (h : ∀ i, Supported s (d i)) : Supported s (⋃ i, d i) := by
  intro _ _ _ hfg _ ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact h i hfg hi

lemma supported_image {f : Y → X} (h : ∀ y, f y ∈ s) (r : L.Diagram Y) :
    Supported s (L.map f '' r) := by
  rintro Z g k hg _ ⟨a,ha,rfl⟩
  rw [← map_comp, ← map_comp, show g ∘ f = k ∘ f from funext fun y => hg (h y)]

lemma finite_support (h : D.Finite) : ∃ s : Set X, s.Finite ∧ Supported s D := by
  choose s hs he using (@Language.finitary L X)
  refine ⟨⋃ a ∈ D, s a, h.biUnion (fun a _ => hs a), ?_⟩
  intro _ f g hfg a ha
  exact he a f g (hfg.mono (subset_biUnion_of_mem ha))

/-- Constant for the bound on growth. -/
def cost (L : Language.{u}) : Cardinal.{u} :=
  #(L.Atom (ULift.{u} ℕ))

variable {k : Cardinal.{u}}

lemma retract_nat [Nonempty X] (s : Set X) (h : s.Finite) :
    ∃ (f : X → ULift.{u} ℕ) (g : ULift.{u} ℕ → X), EqOn (g ∘ f) id s := by
  classical
  have := h.to_subtype
  obtain ⟨e,he⟩ := Countable.exists_injective_nat s
  refine ⟨fun x => if h : x ∈ s then ⟨e ⟨x,h⟩⟩ else ⟨0⟩,
    fun n => Function.extend e Subtype.val (fun _ => Classical.ofNonempty) n.down, ?_⟩
  intro x hx
  rw [Function.comp_apply, dite_eq_left hx, he.extend_apply]
  rfl

lemma finsets_bound (hk : ℵ₀ ≤ k) (hX : #X ≤ k) : #(Finset X) ≤ k := by
  rcases finite_or_infinite X with _ | _
  · exact mk_le_aleph0.trans hk
  · rwa [mk_finset_of_infinite]

lemma atom_bound [Nonempty X] (hk : ℵ₀ ≤ k) (hX : #X ≤ k) (hc : L.cost ≤ k) :
    #(L.Atom X) ≤ k := by
  choose f g hg using fun s : Finset X => retract_nat (X := X) s s.finite_toSet
  let inflate : Finset X × L.Atom (ULift.{u} ℕ) → L.Atom X :=
    fun p => L.map (g p.1) p.2
  suffices Function.Surjective inflate by
    apply (mk_le_of_surjective this).trans
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le hk (finsets_bound hk hX) hc
  intro a
  obtain ⟨s,hs,he⟩ := L.finitary a
  refine ⟨(hs.toFinset, L.map (f hs.toFinset) a), ?_⟩
  change L.map _ _ = _
  rw [← map_comp, he _ id (by simpa using hg hs.toFinset), map_id]

/-- Thin to a subdiagram of small support, into which all finite
parts can be mapped over q. -/
lemma thin (D : L.Diagram X) (q : Set X) (hk : ℵ₀ ≤ k) (hq : #q ≤ k) (hc : L.cost ≤ k) :
    ∃ R : L.Diagram X, R ⊆ D ∧ (∃ s : Set X, #s ≤ k ∧ Supported s R) ∧
      ∀ A ⊆ D, A.Finite → ∃ f : X → X, EqOn f id q ∧ MapsTo (L.map f) A R := by
  classical
  rcases isEmpty_or_nonempty X with _|_
  · exact ⟨D, Subset.rfl, ⟨∅, by simp, fun _ _ _ _ _ _ =>
      congrArg (fun f => L.map f _) (Subsingleton.elim _ _)⟩,
      fun _ ha _ => ⟨id, eqOn_refl _ _, fun a h => map_id L a |>.symm ▸ ha h⟩⟩
  let Z := q ⊕ ULift.{u} ℕ
  have hZ : #Z ≤ k := by
    rw [show Z = _ from rfl, mk_sum, lift_id, lift_id]
    exact add_le_of_le hk hq (mk_le_aleph0.trans hk)
  let Represents (B : Finset (L.Atom Z)) (f : Z → X) :=
    (∀ z, f (Sum.inl z) = z.1) ∧ MapsTo (L.map f) (B : Set _) D
  let I := {B // ∃ f, Represents B f}
  choose f fq fD using fun i : I => i.property
  let images (i : I) := L.map (f i) '' (i.1 : Set _)
  refine ⟨⋃ i, images i, iUnion_subset fun i => (fD i).image_subset,
    ⟨⋃ i, range (f i), ?_, ?_⟩, ?_⟩
  · exact (mk_iUnion_le _).trans <| mul_le_of_le hk
      ((mk_subtype_le _).trans (finsets_bound hk (atom_bound hk hZ hc)))
      (ciSup_le' fun _ => mk_range_le.trans hZ)
  · exact supported_iUnion fun i => supported_image
      (fun x => mem_iUnion.mpr ⟨i, mem_range_self x⟩) _
  · intro A hA hfin
    obtain ⟨s,hs,hsA⟩ := finite_support hfin
    obtain ⟨e,g,hg⟩ := retract_nat s hs
    let j (x : X) : Z := if h : x ∈ q then .inl ⟨x,h⟩ else .inr (e x)
    let j' : Z → X := Sum.elim Subtype.val g
    have hEq : EqOn (j' ∘ j) id s := by
      intro x hx
      unfold j
      rw [Function.comp_apply]
      split
      · rfl
      · exact hg hx
    let B := (hfin.image (L.map j)).toFinset
    have hb : Represents B j' := by
      refine ⟨fun _ => rfl, ?_⟩
      rw [Finite.coe_toFinset]
      rintro _ ⟨a,ha,rfl⟩
      rw [← map_comp, hsA hEq ha, map_id]
      exact hA ha
    let i : I := ⟨B, j', hb⟩
    refine ⟨f i ∘ j, ?_, ?_⟩
    · intro x hx
      simp only [Function.comp_apply, j, dite_eq_left hx, fq, id_eq]
    · intro a ha
      rw [map_comp]
      exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ (show L.map j a ∈ (B : Set _) by
        rw [Finite.coe_toFinset]; exact mem_image_of_mem _ ha)⟩

end Language

namespace Theory
open Language

variable {T : Theory L} {D E : L.Diagram X}

lemma mono (h : D ⊆ E) (he : T.Consistent E) : T.Consistent D :=
  T.maps id (fun _ ha => by rw [map_id]; exact h ha) he

lemma directed {I : Type*} [Nonempty I] {d : I → L.Diagram X}
    (h : Directed (· ⊆ ·) d) (hd : ∀ i, T.Consistent (d i)) :
    T.Consistent (⋃ i, d i) := by
  apply T.compact
  intro a ha hfin
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := h.directedOn_range.exists_mem_subset_of_finite_of_subset_sUnion
    (range_nonempty d) hfin ha
  exact mono hi (hd i)

/-- Maximal compatible family. -/
lemma maximal_family (hd : T.Consistent D) (r : Y → L.Diagram X) :
    ∃ c : Set Y,
      let E := D ∪ ⋃ i ∈ c, r i
      T.Consistent E ∧ ∀ i, T.Consistent (E ∪ r i) → i ∈ c := by
  let e (c : Set Y) := D ∪ ⋃ i ∈ c, r i
  have m : Monotone e := fun _ _ h =>
    union_subset_union (Subset.refl _) (iUnion_subset fun _ =>
      iUnion_subset fun hi => subset_biUnion_of_mem (h hi))
  refine Exists.elim (zorn_subset_nonempty {c | T.Consistent (e c)} ?_ ∅
    (by simpa [e] using hd)) ?_
  swap
  · rintro c ⟨_,hc,hmax⟩
    refine ⟨c, hc, fun i hi => (hmax (y := insert i c) ?_ (subset_insert ..)) (mem_insert ..)⟩
    change T.Consistent (e (insert i c))
    apply mono _ hi
    unfold e; rw [biUnion_insert]
    exact union_subset (subset_union_left.trans subset_union_left)
      (union_subset subset_union_right (subset_union_right.trans subset_union_left))
  · intro b hb hch hn
    have : Nonempty b := hn.coe_sort
    have hr : Directed (· ⊆ ·) (fun c : b => e c) := by
      intro i j
      obtain ⟨k,hk,u,v⟩ := hch.directedOn _ i.2 _ j.2
      exact ⟨⟨k,hk⟩,m u,m v⟩
    refine ⟨⋃₀ b, mono ?_ (directed hr (fun c => hb c.2)), fun _ hx => subset_sUnion_of_mem hx⟩
    apply union_subset
    · exact subset_iUnion_of_subset (Classical.ofNonempty : b) subset_union_left
    · apply iUnion_subset
      intro i
      apply iUnion_subset
      rintro ⟨c,hc,hi⟩
      exact subset_iUnion_of_subset (⟨c,hc⟩ : b)
        ((subset_biUnion_of_mem hi).trans subset_union_right)

/-- The request can be consistently joined to D over g restricted
to p (finitary version). -/
def Fits (T : Theory L) (D : L.Diagram X) (R : L.Diagram Y) (p : Set Y) (g : Y → X) :=
  ∀ A ⊆ R, A.Finite →
    ∃ (Z : Type u) (B : L.Diagram Z) (f : X → Z) (h : Y → Z),
      T.Consistent B ∧ MapsTo (L.map f) D B ∧ MapsTo (L.map h) A B ∧
        EqOn h (f ∘ g) p

/-- Fresh names can be used for any request fitting in. -/
lemma Fits.add {R : L.Diagram Y} {p : Set Y} {g : Y → X} (fits : T.Fits D R p g)
    {s : Set X} {t : Set Y} (hd : Supported s D) (hr : Supported t R)
    (hg : MapsTo g p s)
    (a : Y → X) (ha : EqOn a g p)
    (hfresh : MapsTo a (t \ p) sᶜ) (hinj : InjOn a (t \ p)) :
    T.Consistent (D ∪ L.map a '' R) := by
  classical
  let I := { A : L.Diagram Y // A ⊆ R ∧ A.Finite }
  have : Nonempty I := ⟨⟨∅, empty_subset _, finite_empty⟩⟩
  let e (A : I) := D ∪ L.map a '' A.val
  have dir : Directed (· ⊆ ·) e := by
    intro A B
    refine ⟨⟨A.1 ∪ B.1, union_subset A.2.1 B.2.1, A.2.2.union B.2.2⟩,
      union_subset_union (Subset.refl _) (image_mono subset_union_left),
      union_subset_union (Subset.refl _) (image_mono subset_union_right)⟩
  refine mono ?_ (directed dir ?_)
  · rintro x (hx | ⟨y,hy,rfl⟩)
    · exact mem_iUnion.mpr ⟨(Classical.ofNonempty : I), Or.inl hx⟩
    · exact mem_iUnion.mpr ⟨(⟨{y}, singleton_subset_iff.mpr hy, finite_singleton _⟩ : I),
        Or.inr (mem_image_of_mem _ (mem_singleton y))⟩
  intro A
  obtain ⟨Z,B,f,h,hB,hf,hh,heq⟩ := fits A.1 A.2.1 A.2.2
  let u (x : X) := if x ∈ s then f x else
    Function.extend (a ∘ (Subtype.val : ↥(t \ p) → Y)) (h ∘ Subtype.val) f x
  have hu : EqOn u f s := fun _ hx => ite_eq_left hx
  have hua : EqOn (u ∘ a) h t := by
    intro y hy
    rw [Function.comp_apply]
    by_cases hpy : y ∈ p
    · rw [ha hpy, heq hpy, hu (hg hpy), Function.comp_apply]
    · rw [show u _ = _ from ite_eq_right (hfresh (show y ∈ t \ p from ⟨hy,hpy⟩))]
      exact (show Function.Injective (a ∘ (@Subtype.val _ (· ∈ t \ p))) from
        fun z w h => Subtype.ext (hinj z.2 w.2 h)).extend_apply
        (h ∘ Subtype.val) f ⟨y,hy,hpy⟩
  refine T.maps u ?_ hB
  rintro x (hx | ⟨y,hy,rfl⟩)
  · rw [hd hu hx]; exact hf hx
  · rw [← map_comp, hr hua (A.2.1 hy)]
    exact hh hy

/-- Small saturation: requests supported on at most #s names,
pins in s, can be satisfied in s'. -/
def Rich (T : Theory L) (D : L.Diagram X) (s s' : Set X) : Prop :=
  ∀ {Y : Type u} (R : L.Diagram Y) (p : Set Y) (g : Y → X),
    (∃ t : Set Y, #t ≤ #s ∧ Supported t R) →
    MapsTo g p s → T.Fits D R p g →
    ∃ h, EqOn h g p ∧ MapsTo (L.map h) R D ∧ ∀ y, h y ∈ s'

lemma Rich.mono {s s' : Set X} (h : T.Rich D s s') (he : D ⊆ E) : T.Rich E s s' := by
  intro _ R p g hr hm hf
  have hb : T.Fits D R p g := by
    intro A hA hfin
    obtain ⟨Z,B,f,j,hB,hf,k⟩ := hf A hA hfin
    exact ⟨Z,B,f,j,hB,fun _ ha => hf (he ha),k⟩
  obtain ⟨j,k,k',r⟩ := h R p g hr hm hb
  exact ⟨j,k,fun _ ha => he (k' ha),r⟩

lemma slots_card {s s' : Set X} (hk : ℵ₀ ≤ #s) (hc : L.cost ≤ #s)
    (hss : 2^#s ≤ #(s' \ s : Set X)) :
    #(L.Diagram (s ⊕ s) × s) ≤ #(s' \ s : Set X) := by
  have := aleph0_le_mk_iff.mp hk
  apply le_trans _ hss
  rw [mk_prod, lift_id, lift_id]
  refine mul_le_of_le (hk.trans (cantor _).le) ?_ (cantor _).le
  rw [Diagram, mk_set]
  exact power_le_power_left two_ne_zero <| atom_bound hk
    (by rw [mk_sum, lift_id, add_eq_self hk]) hc

/-- Given enough fresh names, one step of diagram enlargement. -/
lemma exists_rich (hd : T.Consistent D) {s s' : Set X} (hs : Supported s D)
    (hk : ℵ₀ ≤ #s) (hc : L.cost ≤ #s)
    (hss : s ⊆ s') (hcard : 2^#s ≤ #(s' \ s : Set X)) :
    ∃ E, D ⊆ E ∧ T.Consistent E ∧ Supported s' E ∧ T.Rich E s s' := by
  classical
  have := aleph0_le_mk_iff.mp hk
  obtain ⟨slot⟩ := slots_card hk hc hcard
  -- Private slots for each diagram over s and a fresh copy of s
  let J := L.Diagram (s ⊕ s)
  let block (j : J) : Set X := range fun i => (slot (j,i)).1
  let inc (j : J) : s ⊕ s → X := Sum.elim Subtype.val (fun i => (slot (j,i)).1)
  let copy (j : J) := L.map (inc j) '' j
  have hplace j : ∀ x, inc j x ∈ s'
    | .inl x => hss x.2
    | .inr x => (slot (j,x)).2.1
  -- Choose maximal compatible family.
  obtain ⟨c,hc',hmax⟩ := maximal_family hd copy
  let E := D ∪ ⋃ j ∈ c, copy j
  refine ⟨E, subset_union_left, hc', (hs.mono hss).union
    (supported_iUnion fun j => supported_iUnion fun _ => supported_image (hplace j) _), ?_⟩
  -- Any compatible request has a slot; we show already activated.
  rintro Y R p g ⟨t,ht,hr⟩ hg fits
  obtain ⟨b⟩ := ht
  let code (y : Y) : s ⊕ s :=
    if h : y ∈ p then .inl ⟨g y,hg h⟩ else
    .inr (if h : y ∈ t then b ⟨y,h⟩ else Classical.ofNonempty)
  let j : J := L.map code '' R
  let a := inc j ∘ code
  have ha : EqOn a g p := by
    intro y hy
    simp only [a, Function.comp_apply, code, dite_eq_left hy]; rfl
  have free {y} (h : y ∈ t \ p) : a y = (slot (j,b ⟨y,h.1⟩)).1 := by
    simp only [a, Function.comp_apply, code, dite_eq_right h.2, dite_eq_left h.1]; rfl
  have cpy : copy j = L.map a '' R := by
    change _ '' (_ '' _) = _
    rw [image_image]
    simp only [← map_comp]
    rfl
  suffices j ∈ c by
    refine ⟨a, ha, fun x hx => Or.inr ((subset_biUnion_of_mem this) ?_), fun _ => hplace j _⟩
    rw [cpy]
    exact mem_image_of_mem _ hx
  by_contra hj
  -- Its block is still free, so the request can be added.
  have hs' : s ⊆ (block j)ᶜ := by
    rintro x hx ⟨y,rfl⟩
    exact (slot _).2.2 hx
  have he : Supported (block j)ᶜ E := by
    refine (hs.mono hs').union (supported_iUnion fun k => supported_iUnion fun hk =>
      supported_image ?_ _)
    rintro (x | x)
    · exact hs' x.2
    · rintro ⟨y,h⟩
      have : j = k := congrArg Prod.fst (slot.injective (Subtype.ext h))
      exact hj (this.symm ▸ hk)
  apply hj
  apply hmax j
  rw [cpy]
  refine fits.add he hr (fun _ hx => hs' (hg hx)) _ ha ?_ ?_
  · intro y hy
    rw [free hy, compl_compl]
    exact mem_range_self _
  · intro y hy z hz heq
    rw [free hy, free hz] at heq
    exact congrArg Subtype.val (b.injective (congrArg Prod.snd (slot.injective (Subtype.ext heq))))

end Theory
end
end OAI.NumberTheory.BSD.RADCOM.Positive
