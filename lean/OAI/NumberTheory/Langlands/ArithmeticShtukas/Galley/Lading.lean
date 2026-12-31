module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Word labels

Face, roles and width. Combining words along disjoint roles or slots.
Along disjoint slots, the product covers *all* labels (as a literal union,
even though correctness is only year-almost-everywhere).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter LatticeModifications.Supply

@[ext]
structure Lading {I : Type} (U : UFrame I) (K : I → Kit)
    (F : Face) (r : Set ℕ) where
  w : I → Tokens
  width : Col → ℚ
  usage : Usage U K F (fun _ => r) w
  has : HasWidth U F w width

namespace Lading

variable {I : Type} {U : UFrame I} {K : I → Kit} {F G : Face} {r s t : Set ℕ}

instance : EmptyCollection (Lading U K F r) :=
  ⟨⟨fun _ => ∅, 0, Usage.empty, (Approaches.const F.supports_zero).congr
    (Eventually.of_forall fun _ => Tokens.width_empty.symm)⟩⟩

def larger (x : Lading U K F r) (f : F ⊆ G) (h : r ⊆ s) : Lading U K G s :=
  ⟨x.w, x.width, x.usage.enlarge (Eventually.of_forall fun _ => le_rfl)
    f (Eventually.of_forall fun _ => h), x.has.enlarge f⟩

def enlarge (x : Lading U K F r) (h : r ⊆ s) := x.larger Finset.Subset.rfl h

def Apart (x : Lading U K F r) (y : Lading U K G s) :=
  ∀ᶠ i in U.f, Disjoint (x.w i) (y.w i)

theorem apart_roles (x : Lading U K F r) (y : Lading U K G s)
    (h : Disjoint r s) : x.Apart y :=
  (x.usage.roles.and y.usage.roles).mono fun _ e => Finset.disjoint_left.mpr fun _ u v =>
    Set.disjoint_left.mp h (e.1 _ u) (e.2 _ v)

theorem apart_slots (x : Lading U K F r) (y : Lading U K G s)
    (h : Disjoint F.slots G.slots) : x.Apart y :=
  (x.usage.fits.and y.usage.fits).mono fun _ e => Finset.disjoint_left.mpr fun _ u v =>
    Finset.disjoint_left.mp h (e.1.1 _ u) (e.2.1 _ v)

def merge (x y : Lading U K F r) (h : x.Apart y) : Lading U K F r :=
  ⟨_, _, x.usage.union y.usage, x.has.union y.has h⟩

def plus (x : Lading U K F r) (y : Lading U K F s)
    (h : Disjoint r s) (f : r ⊆ t) (g : s ⊆ t) : Lading U K F t :=
  (x.enlarge f).merge (y.enlarge g) (x.apart_roles y h)

def both (x : Lading U K F r) (y : Lading U K G r)
    (h : Disjoint F.slots G.slots) : Lading U K (F ∪ G) r :=
  (x.larger Finset.subset_union_left .rfl).merge
    (y.larger Finset.subset_union_right .rfl) (x.apart_slots y h)

theorem ext_w (x y : Lading U K F r) (e : x.w = y.w) : x = y :=
  Lading.ext e (tendsto_nhds_unique (e ▸ x.has.tendsto) y.has.tendsto)

private theorem peel (z : Lading U K F r) (G : Face)
    (h : ∀ c ∈ F, c.1 ∈ G.slots → c ∈ G)
    (v : I → Tokens) (e : ∀ᶠ i in U.f, v i = (z.w i).onSlots G.slots) :
    ∃ x : Lading U K G r, x.w = v := by
  let p (u : Col → ℚ) (c : Col) := if c.1 ∈ G.slots then u c else 0
  have supp (u) (s : F.supports u) : G.supports (p u) := by
    intro c hc
    by_cases a : c.1 ∈ G.slots
    · exact (ite_eq_left a).trans (s c fun b => hc (h c b a))
    · exact ite_eq_right a
  have a := z.usage.mono (B := v) (e.mono fun i ei => by
    rw [ei]; exact Finset.filter_subset _ _)
  refine ⟨⟨v, p z.width, ⟨⟨a.valid, ?_⟩, a.regular, a.roles, a.spare⟩, ?_⟩, rfl⟩
  · filter_upwards [a.fits, e] with i f ei
    have k : ∀ t ∈ v i, t.slot ∈ G.slots :=
      ei.symm ▸ (fun _ a => (Tokens.mem_onSlots.mp a).2)
    exact ⟨k, fun t u n l a => h _ (f.2 t u n l a) (k t u)⟩
  · suffices g : Approaches U G (fun i => p (z.w i).width) (p z.width) from
      g.congr (e.mono fun i ei => by
        dsimp only
        rw [ei]; exact funext fun _ => (Tokens.width_onSlots ..).symm)
    refine ⟨supp _ z.has.supports, z.has.current.mono fun i => supp _, ?_, ?_⟩
    · filter_upwards [z.has.le] with i u c
      unfold p
      split
      · exact u c
      · exact le_rfl
    · apply tendsto_pi_nhds.mpr
      intro c
      by_cases b : c.1 ∈ G.slots
      · simpa [p, b] using tendsto_pi_nhds.mp z.has.tendsto c
      · simp [p, b]

theorem both_surjective (h : Disjoint F.slots G.slots)
    (z : Lading U K (F ∪ G) r) :
    ∃ (x : Lading U K F r) (y : Lading U K G r), x.both y h = z := by
  let u i := (z.w i).onSlots F.slots
  let v i := z.w i \ u i
  have e : ∀ᶠ i in U.f, v i = (z.w i).onSlots G.slots := by
    filter_upwards [z.usage.fits] with i d
    ext t
    simp only [v, u, Finset.mem_sdiff, Tokens.mem_onSlots]
    constructor
    · rintro ⟨a, b⟩
      have w := d.1 t a
      rw [Face.slots, Finset.image_union, Finset.mem_union] at w
      exact ⟨a, w.resolve_left fun c => b ⟨a, c⟩⟩
    · rintro ⟨a, b⟩
      exact ⟨a, fun k => Finset.disjoint_left.mp h k.2 b⟩
  have g := Finset.disjoint_left.mp h
  have subF : ∀ c ∈ F ∪ G, c.1 ∈ F.slots → c ∈ F := fun _ a b =>
    (Finset.mem_union.mp a).resolve_right fun k => g b (Finset.mem_image_of_mem _ k)
  have subG : ∀ c ∈ F ∪ G, c.1 ∈ G.slots → c ∈ G := fun _ a b =>
    (Finset.mem_union.mp a).resolve_left fun k => g (Finset.mem_image_of_mem _ k) b
  obtain ⟨x, k⟩ := peel z F subF u (Eventually.of_forall fun _ => rfl)
  obtain ⟨y, l⟩ := peel z G subG v e
  refine ⟨x, y, ext_w _ _ (funext fun i => ?_)⟩
  change x.w i ∪ y.w i = _
  rw [k, l, Finset.union_comm]
  exact Finset.sdiff_union_of_subset (show u i ⊆ z.w i from Finset.filter_subset _ _)

end Lading
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

