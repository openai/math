module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Chord
public import OAI.NumberTheory.Langlands.TwistSys

/-!
# Deck quotients of powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck

open CategoryTheory Hyper

variable {k : Type} [Field k] {D : Display k}
  {Γ : Type} [Group Γ] (s : Deck D Γ)

abbrev tags : Tag Γ s.quot.Test where
  tag := s.tag
  id := s.tag_id
  comp := s.tag_comp

lemma plain : s.tags.Plain s.incl.functor :=
  fun _ _ => s.tag_incl

variable [IsSite D]

lemma loc_of_incl {X : s.quot.Test} {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop}
    (res : ∀ {Y} (u : Y ⟶ X), P u → ∀ {Z} (v : Z ⟶ Y), P (v ≫ u))
    (h : Loc D.J (X := s.up X) fun _ u => P (s.incl.map u)) :
    Loc s.quot.J P := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨_,s.incl.push_mem hS,?_⟩
  rintro Y f ⟨_,u,v,hu,rfl⟩
  exact res _ (hs _ hu) _

lemma live (X : s.quot.Test) :
    Live s.quot.J X ↔ Live D.J (s.up X) :=
  not_congr ⟨fun h => Loc.restrict s.incl.lifts (X := s.up X) (P := fun _ _ => False) h,
    fun h => s.loc_of_incl (fun _ e => e.elim) h⟩

lemma witness (w : Whole D.J) : ∃ X, Live s.quot.J X :=
  let ⟨X,hX⟩ := w.witness
  ⟨s.incl.obj X,(s.live _).mpr hX⟩

lemma solid (w : Whole D.J) {B : Type} (a : Γ → B → B) (h : ∀ x, a 1 x = x)
    (d : Coloring s.quot.J (fun _ _ u => a (s.tag u))) :
    ∃ x, (∀ g, a g x = x) ∧ d.Solid x := by
  let e : Coloring D.J (fun _ _ _ (b : B) => b) :=
    { color := fun X => d.color (s.incl.obj X)
      restrict := fun u _ hb => by simpa [h] using d.restrict (s.incl.map u) hb
      seen := fun X => Loc.restrict s.incl.lifts (P := fun Y _ => ∃ b, d.color Y b) (d.seen _)
      unique := fun hx => d.unique ((s.live _).mpr hx) }
  obtain ⟨x,hx⟩ := w.plain e
  have m : d.Solid x := fun X _ hX => hx ((s.live X).mp hX)
  refine ⟨x, fun g => ?_, m⟩
  obtain ⟨X,hX⟩ := s.witness w
  obtain ⟨Y,hY,_,y,hy⟩ := hX.stage (d.seen X)
  obtain rfl := m hY hy
  have t := m (hY.of (s.shift g⁻¹ (s.up Y)))
    (d.restrict (inv (s.shift g⁻¹ (s.up Y))) hy)
  erw [s.tag_inv,s.tag_shift,inv_inv] at t
  exact t

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

/-- Quotient by a discrete group acting by permission automorphisms. -/
structure Dance (A : Album k G H) (P : Permission G.Z) (Γ : Type) [Group Γ] where
  φ : Γ →* End P
  deck : Deck (A.D P) Γ
  move (g) : deck.move g = A.shift (φ g)

namespace Dance

variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

abbrev sub (g : Γ) := (r.φ g : P ⟶ P).sub
abbrev site := r.deck.quot
abbrev incl := r.deck.incl
abbrev up := r.deck.up

variable {X Y Z : r.site.Test}

def hop (u : X ⟶ Y) : A.Hop (r.up X) (r.up Y) where
  f := r.φ (r.deck.tag u)
  b := baseMap (X := X) (Y := Y) u
  lift := by
    generalize e : r.deck.tag u = g
    rw [← r.move]
    obtain ⟨h,m⟩ := r.deck.factor (X := r.up X) (Y := r.up Y) g u e
    refine ⟨h,?_⟩
    erw [m,baseMap_comp,r.deck.base_shift,r.deck.incl.base_map,Category.id_comp]

lemma hop_incl {X Y : (A.D P).Test} (u : X ⟶ Y) :
    r.hop (r.incl.map u) = Hop.up u :=
  Hop.ext ((congrArg r.φ (r.deck.tag_incl u)).trans (map_one _)) (r.incl.base_map u)

lemma hop_id (X) : r.hop (𝟙 X) = Hop.up (𝟙 (r.up X)) :=
  r.hop_incl (𝟙 (r.up X))

lemma hop_comp (u : X ⟶ Y) (v : Y ⟶ Z) :
    r.hop (u ≫ v) = (r.hop u).thenDo (r.hop v) :=
  Hop.ext ((congrArg r.φ (r.deck.tag_comp u v)).trans (map_mul ..)) (baseMap_comp u v)

/-- Equivariant substitution, with induced functor on quotient presentations. -/
structure Step where
  f : P ⟶ Q
  i : Γ →* Δ
  eqv (g) : (r.φ g : P ⟶ P) ≫ f = f ≫ s.φ (i g)
  F : DisplayMap r.site s.site
  tag {X Y : _} (u : X ⟶ Y) : s.deck.tag (F.map u) = i (r.deck.tag u)
  lift (X : _) : ∃ u : (A.shift f).obj (r.up X) ⟶ s.up (F.obj X), baseMap u = 𝟙 _

variable {r s}

def Step.along (b : r.Step s) (X) : A.Hop (r.up X) (s.up (b.F.obj X)) :=
  ⟨b.f,𝟙 _,b.lift X⟩

lemma Step.natural (b : r.Step s) (u : X ⟶ Y) :
    (r.hop u).thenDo (b.along Y) = (b.along X).thenDo (s.hop (b.F.map u)) := by
  refine Hop.ext ((b.eqv _).trans ?_) ?_
  · change _ = b.f ≫ s.φ (s.deck.tag (b.F.map u))
    rw [b.tag]
  · change baseMap u ≫ 𝟙 _ = 𝟙 _ ≫ baseMap (b.F.map u)
    erw [Category.comp_id,Category.id_comp,b.F.base_map]

variable {E : Twist Γ} {F : Twist Δ}

/-- Intertwining map allowed on pullback. -/
def Step.Allow (b : r.Step s) (u : F →L[ℂ] E) : Prop :=
  ∀ g, (E.act g).comp u = u.comp (F.act (b.i g))

lemma Step.Allow.fits {b : r.Step s} {u : F →L[ℂ] E} (h : b.Allow u) :
    s.deck.tags.Fits F r.deck.tags E b.F.functor u := by
  intro _ _ v
  change _ = u.comp (F.act (s.deck.tag (b.F.map v)))
  rw [b.tag]; exact h _

variable {k' : Type} [Field k']
  {L : (P : _) → Sys k' (A.D P).Test} (c : A.Chord L) (r)

/-- System induced on the quotient by an action on the album. -/
abbrev sys : Sys k' r.site.Test where
  obj X := (L P).obj (r.up X)
  res u := c.map (r.hop u)
  res_id X := LinearMap.ext fun x => by rw [r.hop_id,c.up,Sys.res_id]
  res_comp u v x := by rw [r.hop_comp,c.comp]

lemma res_incl {X Y : (A.D P).Test} (u : X ⟶ Y) (x) :
    (r.sys c).res (r.incl.map u) x = (L P).res u x := by
  change c.map _ _ = _
  erw [r.hop_incl,c.up]; rfl

def onIncl : ((r.sys c).pull r.incl.functor).Hom (L P) :=
  .mk (fun _ => LinearMap.id) (fun u x => (r.res_incl c u x).symm)

variable {r}

def Step.onSys (b : r.Step s) : ((s.sys c).pull b.F.functor).Hom (r.sys c) :=
  .mk (fun X => c.map (b.along X))
    (fun u x => by
      change c.map (r.hop u) _ = c.map _ (c.map (s.hop (b.F.map u)) _)
      erw [c.comp,c.comp,b.natural]; rfl)

end Dance
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
