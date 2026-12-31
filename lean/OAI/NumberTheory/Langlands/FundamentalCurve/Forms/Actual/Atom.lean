module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.RPt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Coordinate
public import OAI.NumberTheory.Langlands.AG.AmpleDefs
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-!
# Geometric bill atoms

Working over fields k over the algebraic numbers (for the intended input:
algebraically closed).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space ED

variable [Curve] {k : Type} [Field k] [Algebra K0 k] {R S T : CommAlgCat.{0} k}

/-- Abelian variety: proper integral commutative group scheme
(intended over an algebraically closed field). -/
structure AV (k : Type) [Field k] where
  space : Space k
  [group (R : CommAlgCat.{0} k) : AddCommGroup (space R)]
  map_add {R S : CommAlgCat.{0} k} (f : R ⟶ S) (x y : space R) :
    space.map f (x+y) = space.map f x + space.map f y
  proper : Proper (toPt space)
  reduced : Reduced space
  irreducible : IrreducibleSpace space.Pt

attribute [instance] AV.group

omit [Curve] [Algebra K0 k] in
lemma AV.map_zero (J : AV k) (f : R ⟶ S) : J.space.map f 0 = 0 :=
  _root_.map_zero (AddMonoidHom.mk' _ (J.map_add f))

def AV.neg (J : AV k) : J.space ⟶ J.space where
  app x := -x
  naturality f x := (map_neg (AddMonoidHom.mk' _ (J.map_add f)) x).symm

variable (k) in
/-- Parameters of a rank-(n+1) coordinate bill. -/
structure Atom (n : ℕ) where
  J : AV k
  u : J.space ⟶ Ek k
  hom {R : CommAlgCat.{0} k} (x y : J.space R) : u.app (x+y) = u.app x + u.app y
  L : QC.Line J.space
  ample : Ample L
  symmetric : Pic.pull J.neg L.cls = L.cls
  generated : L.sheaf.Generated
  basis : Nonempty (Module.Basis (Option (Fin n)) k L.sheaf.Sec)

namespace Atom

variable {n : ℕ}

def turn (a : Atom k n) : Atom k n := { a with
  u := a.u ≫ rot
  hom x y := by rw [comp_app, a.hom, rot_add]; rfl }

abbrev Basis (a : Atom k n) := Module.Basis (Option (Fin n)) k a.L.sheaf.Sec

/-- A tuple of coordinates over S of a point over R mapping to p. -/
def Coord (a : Atom k n) (f : R ⟶ S) (p : RPt R) (u : Option (Fin n) → S) : Prop :=
  ∃ (x : a.J.space R) (y : a.J.space S), RPt.of (a.u.app x) = p ∧ a.J.space.map f x = y ∧
    ∃ (b : a.Basis) (e : a.L.Frame y), vec e b = u

variable {a : Atom k n} {f : R ⟶ S} {p : RPt R} {u : Option (Fin n) → S}

lemma coord_id {v : Option (Fin n) → R} :
    Coord a (𝟙 _) p v ↔ ∃ x, RPt.of (a.u.app x) = p ∧
      ∃ (b : a.Basis) (e : a.L.Frame x), vec e b = v := by
  constructor
  · rintro ⟨x, y, he, hy, hb⟩
    rw [map_id] at hy
    subst y
    exact ⟨_, he, hb⟩
  · rintro ⟨x, he, hb⟩
    exact ⟨x, x, he, map_id .., hb⟩

lemma Coord.spans (h : a.Coord f p u) : Ideal.span (Set.range u) = ⊤ := by
  obtain ⟨x, y, -, -, b, e, rfl⟩ := h
  exact span_vec e (generates_basis b a.generated)

lemma Coord.turn (h : a.Coord f p u) : a.turn.Coord f (RPt.i p) u := by
  obtain ⟨x, y, rfl, hy, b, e, rfl⟩ := h
  exact ⟨x, y, (RPt.i_of _).symm, hy, b, e, rfl⟩

lemma Coord.map {R' S' : CommAlgCat.{0} k} {g : R' ⟶ S'} (r : R ⟶ R') (s : S ⟶ S')
    (he : f ≫ s = r ≫ g) (h : a.Coord f p u) :
    a.Coord g (RPt.map r p) (fun i => s (u i)) := by
  obtain ⟨x, y, rfl, rfl, b, e, rfl⟩ := h
  refine ⟨a.J.space.map r x, a.J.space.map s _, ?_, ?_, b, e.map s rfl, vec_map ..⟩
  · rw [a.u.naturality, RPt.map_of]
  · rw [← map_comp, ← map_comp, he]

lemma coord_zero (a : Atom k n) (f : R ⟶ S) : a.Coord f 0 (fun _ => 1) := by
  let : IsLocalRing (baseAlg k) := inferInstanceAs (IsLocalRing k)
  obtain ⟨e⟩ := QC.Line.Frame.nonempty a.L (0 : a.J.space (baseAlg k))
  obtain ⟨b, hb⟩ := basis_vec_one a.basis.some a.generated e
  refine ⟨0, 0, ?_, a.J.map_zero _, b, e.map (fromBase S) (a.J.map_zero _), ?_⟩
  · have : a.u.app (0 : a.J.space R) = 0 := map_zero (AddMonoidHom.mk' _ a.hom)
    rw [this, map_zero]
  rw [vec_map, hb]
  exact funext fun _ => (fromBase S).hom.map_one

end Atom

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
