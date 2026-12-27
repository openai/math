module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Scope

/-!
# Layout of a scalar system

Which twists and families of twists are admissible? The basic closure
requirement on a layout is under taking products on disjoint sets of
axes. We allow an infinite ambient set of axes with fixed passive base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Log

variable {A P S : Type*}
variable [AddCommGroup P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]

variable (A P S) in
structure Layout (r : P) extends Scope (Twist A P S) where
  base : Good (.base r)
  finite : ∀ {D}, Good D → (D.live r).Finite
  const : ∀ {ι : Type} (b : Budget ι) {D}, Good D → Fam b (fun _ => D)
  good_boxplus : ∀ {D E}, Good D → Good E → Disjoint (D.live r) (E.live r) →
    Good (D.boxplus r E)
  fam_boxplus : ∀ {ι : Type} {b : Budget ι} {D E}, Fam b D → Fam b E →
    (∀ i, Disjoint ((D i).live r) ((E i).live r)) →
    Fam b (fun i => (D i).boxplus r (E i))

namespace Layout

variable {r : P} (G : Layout A P S r) {ι : Type}

abbrev Point := {D // G.Good D}

abbrev Fits (b : Budget ι) := G.toScope.Fits (Twist.live r) b

abbrev Window (b : Budget ι) (Ω : ι → Set A) := {D // G.Fits b Ω D}

lemma base_fits (b : Budget ι) (Ω : ι → Set A) : G.Fits b Ω (fun _ => .base r) :=
  ⟨G.const b G.base, fun _ => by simp⟩

lemma Fits.disjoint {G : Layout A P S r} {b : Budget ι} {Ω₁ Ω₂} {D E}
    (h : G.Fits b Ω₁ D) (k : G.Fits b Ω₂ E)
    (hd : ∀ i, Disjoint (Ω₁ i) (Ω₂ i)) (i : ι) :
    Disjoint ((D i).live r) ((E i).live r) :=
  (hd i).mono (h.span i) (k.span i)

lemma Fits.boxplus {G : Layout A P S r} {b : Budget ι} {Ω₁ Ω₂} {D E}
    (h : G.Fits b Ω₁ D) (k : G.Fits b Ω₂ E)
    (hd : ∀ i, Disjoint (Ω₁ i) (Ω₂ i)) :
    G.Fits b (Ω₁ ⊔ Ω₂) (fun i => (D i).boxplus r (E i)) :=
  ⟨G.fam_boxplus h.fam k.fam (h.disjoint k hd),
    fun i => (Twist.live_boxplus_subset ..).trans (Set.union_subset_union (h.span i) (k.span i))⟩

instance : Preorder (Layout A P S r) where
  le G H := G.toScope.Sub H.toScope
  le_refl _ := Scope.Sub.refl _
  le_trans _ _ _ := Scope.Sub.trans

/-- Impose an additional pointwise predicate. -/
def cut (p : Twist A P S → Prop) (hbase : p (.base r))
    (hp : ∀ D E, G.Good D → G.Good E → Disjoint (D.live r) (E.live r) →
      p D → p E → p (D.boxplus r E)) : Layout A P S r where
  Good D := G.Good D ∧ p D
  Fam b D := G.Fam b D ∧ ∀ i, p (D i)
  good h i := ⟨G.good h.1 i, h.2 i⟩
  reindex h f hf := ⟨G.reindex h.1 f hf, fun _ => h.2 _⟩
  base := ⟨G.base, hbase⟩
  finite h := G.finite h.1
  const b _ h := ⟨G.const b h.1, fun _ => h.2⟩
  good_boxplus h k hd :=
    ⟨G.good_boxplus h.1 k.1 hd, hp _ _ h.1 k.1 hd h.2 k.2⟩
  fam_boxplus h k hd := ⟨G.fam_boxplus h.1 k.1 hd,
    fun i => hp _ _ (G.good h.1 i) (G.good k.1 i) (hd i) (h.2 i) (k.2 i)⟩

variable {G} {p : Twist A P S → Prop} {hb hp}

lemma cut_le : G.cut p hb hp ≤ G :=
  ⟨fun _ h => h.1, fun h => h.1⟩

lemma le_cut {H} (hle : H ≤ G) (h : ∀ D, H.Good D → p D) : H ≤ G.cut p hb hp :=
  ⟨fun _ hD => ⟨hle.good hD, h _ hD⟩, fun hD => ⟨hle.fam hD, fun i => h _ (H.good hD i)⟩⟩

variable (G) [PartialOrder P]

/-- A layout admits upper bounds, support by support and in families. -/
def HasBounds : Prop :=
  ∀ {ι : Type} {b : Budget ι} {Ω D E}, G.Fits b Ω D → G.Fits b Ω E →
    ∃ F, G.Fits b Ω F ∧ D ≤ F ∧ E ≤ F

lemma HasBounds.point {G : Layout A P S r} (h : G.HasBounds) {D E}
    (hD : G.Good D) (hE : G.Good E) :
    ∃ F, G.Good F ∧ D ≤ F ∧ E ≤ F := by
  let b : Budget Unit := ⟨0, 0⟩
  obtain ⟨F, hF, hDF, hEF⟩ := h (Ω := fun _ => Set.univ)
    ⟨G.const b hD, fun _ => Set.subset_univ _⟩
    ⟨G.const b hE, fun _ => Set.subset_univ _⟩
  exact ⟨_, hF.good (), hDF (), hEF ()⟩

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
