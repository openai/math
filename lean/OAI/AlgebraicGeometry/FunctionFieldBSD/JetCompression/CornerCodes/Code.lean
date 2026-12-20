module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Local
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Module

/-!
# Geometric codes

Given the scheme and marked points with x- and t-coordinates (a "node"), we
associate a code to any sheaf of modules. The corner evaluations are simply
modding out stalks by a power of t.

This file also constructs morphisms on codes.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

open Coding

structure Node (k : Type) [Field k] (d : ℕ) (X : Scheme.{0}) where
  π : X ⟶ Sp k
  point : Coding.Site d → X
  x : X.Raw
  t : Coding.Site d → X.Raw

namespace Node

variable {k : Type} [Field k] {d : ℕ} {X : Scheme.{0}}
  (N : Node k d X) (q : Setup d) (M : X.Mod)

def spotAt (i : Coding.Site d) (p : X) : Spot k (X.𝒪 p) where
  α := N.π.spStalk p
  x := N.x p
  t := N.t i p

abbrev spot (i : Coding.Site d) := N.spotAt i (N.point i)

/-- Code of a sheaf. -/
def code : Code k d where
  corner i := (N.spot i).corner q.B (M (N.point i))
  S := M.Sections
  mod := M.globModule N.π
  ev i :=
    letI := M.globModule N.π
    letI := M.stalkModule N.π (N.point i)
    (N.spot i).proj q.B _ ∘ₗ
      { toFun := fun v => v (N.point i) ()
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

theorem ev (i : Coding.Site d) (v : M.Sections) :
    (N.code q M).ev i v = (N.spot i).proj q.B _ (v (N.point i) ()) := rfl

theorem laws (hx : N.x ^ q.m = 0) :
    (N.code q M).Laws q := by
  intro i
  exact (N.spot i).laws q.B _ (congrFun hx (N.point i))

variable {M}

/-- Morphism on codes. -/
def map {M' : X.Mod} (u : M.Hom M') :
    (N.code q M).Hom (N.code q M') where
  s := u.sectionsOver N.π
  cor i := (N.spot i).map q.B (u (N.point i))
  ev _ _ := rfl

theorem map_corner_bijective {M' : X.Mod} (u : M.Hom M') (i : Coding.Site d)
    (h : Function.Bijective (u (N.point i))) :
    Function.Bijective ((N.map q u).cor i).f :=
  Spot.baseMap_bijective _ _ _ h

variable {Y : Scheme.{0}} (O : Node k d Y)

/-- Compatibility under change of scheme. -/
structure Change (f : Y ⟶ X) : Prop where
  π : f ≫ N.π = O.π
  x : f.rawMap N.x = O.x
  t : ∀ i, f.rawMap (N.t i) = O.t i
  point : ∀ i, f (O.point i) = N.point i

variable {N O} {f : Y ⟶ X}

theorem Change.spot (h : N.Change O f) (i : Coding.Site d) :
    (N.spotAt i (f (O.point i))).Compatible (O.spot i) (f.map𝒪 (O.point i)) where
  scalar a := by
    have e := f.comp_spStalk N.π (O.point i) a
    rw [h.π] at e
    exact e.symm
  x := congrFun h.x _
  t := congrFun (h.t i) _

theorem Change.hom (h : N.Change O f)
    {M' : Y.Mod} (u : ModSh.Map f.map𝒪 M M')
    (hb : ∀ i, Function.Bijective (u (O.point i))) :
    ∃ g : (N.code q M).Hom (O.code q M'),
      (∀ i, Function.Bijective (g.cor i).f) ∧ g.s = u.sectionsOver h.π := by
  have e (i : Coding.Site d) :
      ∃ j : ((N.spotAt i (N.point i)).corner q.B (M (N.point i))).Hom
          ((O.spot i).corner q.B (M' (O.point i))),
        Function.Bijective j.f ∧
        ∀ v : M.Sections,
          j.f ((N.spotAt i (N.point i)).proj q.B (M (N.point i)) (v (N.point i) ())) =
            (O.spot i).proj q.B (M' (O.point i)) (u.sections v (O.point i) ()) := by
    rw [← h.point i]
    exact ⟨Spot.baseMap q.B (h.spot i) (u (O.point i)),
      Spot.baseMap_bijective q.B (h.spot i) (u (O.point i)) (hb i), fun _ => rfl⟩
  choose j hj1 hj2 using e
  exact ⟨⟨u.sectionsOver h.π, j, hj2⟩, hj1, rfl⟩

end Node
end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
