module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Place
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Horizontal maps and regularity

* `Hor X Y` maps defined on the generic fiber
  (presented via action on local points).
* `f.Match x y`, for points over the same ring: agreement on
  the horizontal part.
* `f.Reg x` means regularity at `x`: the horizontal map extends over
  the stalk of `x`.
* `f.Rel x y` also records the specialization `y` in `Y`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {W X Y Z : SFT B.X}

open SFT
variable {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
variable {s : B.X.pt R} {t : B.X.pt R'}

/-- Horizontal map. -/
structure Hor (X Y : SFT B.X) where
  app {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R}
    (hs : Horiz s) : X.pt s → Y.pt s
  natural {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : B.X.pt R} {t : B.X.pt R'} (φ : R →+* R') (h : s.map φ = t)
    (hs : Horiz s) (ht : Horiz t) (x : X.pt s) :
    app ht (mv φ h x) = mv φ h (app hs x)

namespace Hor

lemma ext {f g : Hor X Y}
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R}
      (hs : Horiz s) (x : X.pt s), f.app hs x = g.app hs x) : f = g := by
  cases f; cases g; congr
  funext; apply h

def seq (f : Hor X Y) (g : Hor Y Z) : Hor X Z where
  app hs x := g.app hs (f.app hs x)
  natural φ h hs ht x := by rw [f.natural φ h hs, g.natural φ h hs]

def ofHom (p : X ⟶ Y) : Hor X Y where
  app _ := p.pt
  natural φ h _ _ := pt_mv p φ h

def join (f : Hor X Y) (g : Hor X Z) : Hor X (Y.prod Z) where
  app hs x := pairPt (f.app hs x) (g.app hs x)
  natural φ h hs ht x := by rw [mv_pair, f.natural φ h hs, g.natural φ h hs]

@[simp]
lemma seq_app (f : Hor X Y) (g : Hor Y Z) (hs : Horiz s) (x : X.pt s) :
    (f.seq g).app hs x = g.app hs (f.app hs x) := rfl

@[simp]
lemma ofHom_app (p : X ⟶ Y) (hs : Horiz s) (x : X.pt s) :
    (ofHom p).app hs x = p.pt x := rfl

@[simp]
lemma join_app (f : Hor X Y) (g : Hor X Z) (hs : Horiz s) (x : X.pt s) :
    (f.join g).app hs x = pairPt (f.app hs x) (g.app hs x) := rfl

/-- Agreement after all local base changes to horizontal. -/
def Match (f : Hor X Y) {R : Type} [CommRing R] [IsLocalRing R]
    {s : B.X.pt R} (x : X.pt s) (y : Y.pt s) : Prop :=
  ∀ ⦃R' : Type⦄ [CommRing R'] [IsLocalRing R'] ⦃t : B.X.pt R'⦄
    (φ : R →+* R') (h : s.map φ = t) (ht : Horiz t),
    f.app ht (mv φ h x) = mv φ h y

variable {f : Hor X Y}

section
variable {x : X.pt s} {y y' : Y.pt s} {z : Z.pt s}

lemma match_app (f : Hor X Y) (hs : Horiz s) (x : X.pt s) :
    f.Match x (f.app hs x) :=
  fun _ _ _ _ φ h ht => f.natural φ h hs ht x

lemma Match.eq (m : f.Match x y) (hs : Horiz s) : f.app hs x = y := by
  simpa using m _ s.map_id hs

lemma Match.map (m : f.Match x y) (φ : R →+* R') (h : s.map φ = t) :
    f.Match (mv φ h x) (mv φ h y) := by
  intro _ _ _ _ _ _ _
  rw [mv_mv,mv_mv]
  apply m

lemma Match.seq {g : Hor Y Z} (m : f.Match x y) (n : g.Match y z) :
    (f.seq g).Match x z := by
  intro _ _ _ _ φ h ht
  rw [seq_app, m φ h, n φ h]

lemma match_ofHom (p : X ⟶ Y) (x : X.pt s) : (ofHom p).Match x (p.pt x) := by
  intro _ _ _ _ _ _ _
  rw [ofHom_app, pt_mv]

lemma Match.join {g : Hor X Z} (m : f.Match x y) (n : g.Match x z) :
    (f.join g).Match x (pairPt y z) := by
  intro _ _ _ _ φ h ht
  rw [join_app, mv_pair, m φ h, n φ h]

end

end Hor

omit [IsLocalRing R] [IsLocalRing R'] in
lemma mv_injective (φ : R →+* R') (i : Function.Injective φ) (h : s.map φ = t) :
    Function.Injective (mv φ h : X.pt s → _) := by
  intro x y e
  apply Subtype.ext
  apply Scheme.pt.ext
  have : IsSchemeTheoreticallyDominant (Sp.map φ) := dense_specMap (CommRingCat.ofHom φ) i
  exact ext_of_dense X.π (congrArg Scheme.pt.hom (x.property.trans y.property.symm))
    (Sp.map φ) (congrArg (fun x => x.val.hom) e)

omit [IsLocalRing R] in
lemma HDense.ext (d : HDense s) {x y : X.pt s}
    (e : ∀ {T : Type} [CommRing T] [IsLocalRing T] {t : B.X.pt T}
      (φ : R →+* T) (h : s.map φ = t) (_ : Horiz t),
      mv φ h x = mv φ h y) : x = y := by
  obtain ⟨T,a,φ,i,u⟩ := d
  apply mv_injective φ i rfl
  apply Subtype.ext
  apply Scheme.pt.ext
  apply Scheme.Hom.ext_local_pt
  intro U _ _ z
  obtain ⟨ψ,rfl⟩ := Sp.ptEquiv.symm.surjective z
  change (mv ψ rfl (mv φ rfl x)).val = (mv ψ rfl (mv φ rfl y)).val
  rw [mv_mv,mv_mv,e _ _ (u.map ψ)]

namespace Hor

variable {f : Hor X Y}

lemma Match.unique {x : X.pt s} {y y' : Y.pt s}
    (m : f.Match x y) (n : f.Match x y') (d : HDense s) : y = y' := by
  apply d.ext
  intro _ _ _ _ φ h u
  exact (m φ h u).symm.trans (n φ h u)

/-- Regular on stalk. -/
def Reg (f : Hor X Y) (x : X.X) : Prop :=
  ∃ y, f.Match (osPt x) y

/-- Regular, with given image. -/
def Rel (f : Hor X Y) (x : X.X) (y : Y.X) : Prop :=
  ∃ b, f.Match (osPt x) b ∧ loc b = y

variable {x x' : X.X} {y y' : Y.X} {z : Z.X}

lemma Reg.rel (h : f.Reg x) : ∃ y, f.Rel x y := by
  obtain ⟨b,m⟩ := h
  exact ⟨_,b,m,rfl⟩

lemma reg_horiz (f : Hor X Y) (h : X.π x = genericPoint B.X) : f.Reg x :=
  ⟨_,f.match_app (horizOs h) _⟩

lemma Rel.base (h : f.Rel x y) : Y.π y = X.π x := by
  obtain ⟨b,_,rfl⟩ := h
  rw [base_loc,support_osBase]

lemma Rel.reg (h : f.Rel x y) : f.Reg x := by
  obtain ⟨b,m,_⟩ := h
  exact ⟨_,m⟩

lemma Rel.atPt (h : f.Rel x y) (a : X.pt s) (ha : loc a = x) :
    ∃ b, f.Match a b ∧ loc b = y := by
  obtain ⟨b,m,rfl⟩ := h
  obtain ⟨e,eq⟩ := mv_osPt a ha
  have n := m.map _ e
  rw [eq] at n
  have hs : a.val.support = x := ha
  have : IsLocalHom (a.val.evalOs' x hs) := inferInstance
  exact ⟨_, n, loc_mv ..⟩

lemma Reg.atPt (h : f.Reg x) (a : X.pt s) (ha : loc a = x) :
    ∃ b, f.Match a b := by
  obtain ⟨_,h⟩ := h.rel
  obtain ⟨b,m,_⟩ := h.atPt a ha
  exact ⟨_,m⟩

lemma Rel.generize (h : f.Rel x y) (e : x ≤ x') :
    ∃ y', y ≤ y' ∧ f.Rel x' y' := by
  obtain ⟨b,m,rfl⟩ := h
  obtain ⟨φ,e,eq⟩ := mv_osPt_le e
  have n := m.map φ e
  rw [eq] at n
  exact ⟨_,loc_le_mv φ e b,_,n,rfl⟩

lemma Rel.loc_eq (h : f.Rel x y) (d : HDense s) {a : X.pt s} {b : Y.pt s}
    (m : f.Match a b) (ha : loc a = x) : loc b = y := by
  obtain ⟨_,n,e⟩ := h.atPt a ha
  rwa [m.unique n d]

lemma Rel.unique [Flat X.π] (h : f.Rel x y) (k : f.Rel x y') : y = y' := by
  obtain ⟨_,m,rfl⟩ := h
  exact k.loc_eq (osDense _) m (loc_osPt x)

lemma Reg.rel_of_match (h : f.Reg x) (d : HDense s) {a : X.pt s} {b : Y.pt s}
    (m : f.Match a b) (ha : loc a = x) : f.Rel x (loc b) := by
  obtain ⟨y,k⟩ := h.rel
  rwa [k.loc_eq d m ha]

lemma Rel.seq {g : Hor Y Z} (h : f.Rel x y) (k : g.Rel y z) : (f.seq g).Rel x z := by
  obtain ⟨b,m,e⟩ := h
  obtain ⟨_,n,i⟩ := k.atPt b e
  exact ⟨_,m.seq n,i⟩

lemma rel_ofHom (p : X ⟶ Y) (x : X.X) : (ofHom p).Rel x (p.hom x) :=
  ⟨_,match_ofHom p _, by rw [loc_pt,loc_osPt]⟩

lemma rel_id (x : X.X) : (ofHom (𝟙 X)).Rel x x := rel_ofHom (𝟙 X) x

lemma ofHom_injective [Flat X.π] : Function.Injective (ofHom : (X ⟶ Y) → _) := by
  intro p q e
  apply Hom.ext
  apply Scheme.Hom.ext_ptOs
  intro x
  exact congrArg Subtype.val ((match_ofHom p (osPt x)).unique
    (by rw [e]; apply match_ofHom q) (osDense _))

end Hor
end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
