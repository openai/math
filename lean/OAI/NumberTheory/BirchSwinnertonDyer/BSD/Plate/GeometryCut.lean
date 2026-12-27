module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.ZeroLocus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesProperties

/-!
# Cuts: line bundles with sections
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {I J : Type} {k : Type} [Field k]
variable {X Y Z : Sch R} {a : R →+* S} {b : R →+* T}

/-- A cut on a scheme is a line bundle with a section. -/
structure Cut (X : Sch R) where
  L : LineBundle X
  s : L.Section

namespace Cut

/-- Base change. -/
@[instance_reducible]
def bc (c : Cut X) (a : R →+* S) : Cut (X.bc a) :=
  ⟨c.L.bc a, c.s.bc a⟩

/-- Pullback. -/
@[instance_reducible]
def pull (c : Cut X) (u : Y ⟶ X) : Cut Y :=
  ⟨c.L.pull u, c.s.pull u⟩

def Zero (c : Cut X) (x : X.pt a) : Prop := c.s.app x = 0

def Good (c : Cut X) (x : X.pt a) : Prop := c.s.SpansAt x

variable {c d : Cut X} {x : X.pt a}

lemma Zero.map (h : c.Zero x) (i : S →+* T) (w : i.comp a = b) :
    c.Zero (X.map i w x) := c.s.zero_map h i w

lemma Good.spans (h : c.Good x) : c.s.SpansAt x := h

lemma Good.generates (h : c.Good x) : LineMod.Generates (c.s.app x) := h

lemma Good.not_zero [Nontrivial S] (h : c.Good x) : ¬ c.Zero x :=
  h.generates.ne_zero

def Good.frame (h : c.Good x) : (c.L.fiber x).Frame := h.spans.frame

lemma Good.map (h : c.Good x) (i : S →+* T) (w : i.comp a = b) :
    c.Good (X.map i w x) := h.spans.map i w rfl

variable (c)

lemma field {e : R →+* k} (x : X.pt e) : c.Good x ↔ ¬ c.Zero x :=
  c.s.spansAt_field x

@[simp]
lemma pull_zero (u : Y ⟶ X) (y : Y.pt a) : (c.pull u).Zero y ↔ c.Zero (u.app a y) := .rfl
@[simp]
lemma pull_good (u : Y ⟶ X) (y : Y.pt a) : (c.pull u).Good y ↔ c.Good (u.app a y) := .rfl

/-- Closed zero subscheme. -/
@[instance_reducible]
def zero : Sch R := c.s.zeroLocus

@[instance_reducible]
def ι : c.zero ⟶ X := c.s.zeroι

instance : IsClosedImmersion c.ι.scheme.left :=
  inferInstanceAs (IsClosedImmersion c.s.zeroι.scheme.left)

instance : Mono c.ι := (Sch.mono_scheme_iff _).mp inferInstance

@[simp]
lemma range_ι (x : X.pt a) : x ∈ Set.range (c.ι.app a) ↔ c.Zero x := c.s.zeroι_range x

@[instance_reducible]
def lift (u : Y ⟶ X)
    (h : ∀ {S} [CommRing S] {a : R →+* S} (y : Y.pt a), c.Zero (u.app a y)) :
    Y ⟶ c.zero := c.s.zeroLift u (LineBundle.Section.ext h)

@[instance_reducible]
def pullMap (u : Y ⟶ X) : (c.pull u).zero ⟶ c.zero :=
  c.lift ((c.pull u).ι ≫ u) (fun y => y.property)

lemma pb (u : Y ⟶ X) :
    Sch.PtPullback (c.pull u).ι (c.pullMap u) u c.ι where
  w := rfl
  ext h _ := Subtype.ext h
  lift y z e := ⟨⟨y,(c.pull_zero u y).mpr (by rw [e]; exact z.property)⟩,
    rfl, Subtype.ext e⟩

/-- Open complement. -/
@[instance_reducible]
def basic : X.OpenSub := c.s.basicOpen

@[simp]
lemma contains_basic (x : X.pt a) : c.basic.contains x ↔ c.Good x := .rfl

lemma range_scheme : Set.range c.ι.scheme.left = (c.basic.opens : Set X.scheme.left)ᶜ :=
  c.s.range_zeroι_scheme

variable {c}

/-- Isomorphism of cuts. -/
structure Iso (c d : Cut X) where
  e : c.L.Iso d.L
  respects : e.sections c.s = d.s

lemma Iso.app (i : c.Iso d) (x : X.pt a) :
    i.e.app x (c.s.app x) = d.s.app x := congr($(i.respects).app x)

@[instance_reducible]
def Iso.refl (c : Cut X) : c.Iso c := ⟨.refl _, rfl⟩

@[instance_reducible]
def Iso.symm (i : c.Iso d) : d.Iso c :=
  ⟨i.e.symm, i.e.sections.symm_apply_eq.mpr i.respects.symm⟩

@[instance_reducible]
def Iso.trans {e : Cut X} (i : c.Iso d) (j : d.Iso e) : c.Iso e :=
  ⟨i.e.trans j.e, (congrArg j.e.sections i.respects).trans j.respects⟩

@[instance_reducible]
def Iso.pull (i : c.Iso d) (u : Y ⟶ X) : (c.pull u).Iso (d.pull u) :=
  ⟨i.e.pull u, LineBundle.Section.ext fun _ => i.app _⟩

@[instance_reducible]
def Iso.bc (i : c.Iso d) (a : R →+* S) : (c.bc a).Iso (d.bc a) :=
  ⟨i.e.bc a, LineBundle.Section.ext fun _ => i.app _⟩

lemma Iso.zero_iff (i : c.Iso d) (x : X.pt a) : c.Zero x ↔ d.Zero x := by
  rw [Zero, Zero, ← i.app, map_eq_zero_iff _ (i.e.app x).injective]

lemma Iso.basic_eq (i : c.Iso d) : c.basic = d.basic := by
  rw [basic, basic, ← i.respects, LineBundle.Section.basicOpen_sections]

lemma Iso.good_iff (i : c.Iso d) (x : X.pt a) : c.Good x ↔ d.Good x := by
  rw [← contains_basic, ← contains_basic, i.basic_eq]

instance : Mul (Cut X) := ⟨fun c d => ⟨c.L * d.L, c.s.mul d.s⟩⟩

instance : One (Cut X) :=
  ⟨⟨1, ⟨fun {S} _ _ _ => (1:S), fun i _ _ => map_one i⟩⟩⟩

lemma basic_mul (c d : Cut X) : (c*d).basic = c.basic ⊓ d.basic :=
  c.s.basicOpen_mul d.s

@[simp]
lemma mul_good (c d : Cut X) (x : X.pt a) :
    (c*d).Good x ↔ c.Good x ∧ d.Good x := by
  rw [← contains_basic, basic_mul, Sch.OpenSub.contains_inf]
  rfl

@[simp]
lemma one_good (x : X.pt a) : (1 : Cut X).Good x :=
  (LineMod.isFrame_one _).mpr isUnit_one

@[instance_reducible]
def scalar (u : X ⟶ (GS.Ga R).space) : Cut X :=
  ⟨1, ⟨fun x => u.app _ x, fun _ _ e => point_naturality u e⟩⟩

lemma scalar_zero (u : X ⟶ (GS.Ga R).space) (x : X.pt a) :
    (scalar u).Zero x ↔ u.app a x = (0:S) := .rfl

lemma scalar_good (u : X ⟶ (GS.Ga R).space) (x : X.pt a) :
    (scalar u).Good x ↔ IsUnit (M := S) (u.app a x) :=
  LineMod.isFrame_one _

/-! ## Families -/

@[instance_reducible]
def none (X : Sch R) : Empty → Cut X := fun _ => 1

@[instance_reducible]
def single (c : Cut X) : Unit → Cut X := fun _ => c

section

variable (C : I → Cut X) (D : J → Cut X)

/-- Line bundle of `join`, defined pointwise to have strict compatibility
with base change and pullback. -/
@[instance_reducible]
def joinLine (t : I ⊕ J) : LineBundle X where
  fiber x := Sum.elim (fun i => (C i).L.fiber x) (fun j => (D j).L.fiber x) t
  map i w e := by
    refine Sum.rec ?_ ?_ t
    · exact fun l => (C l).L.map i w e
    · exact fun r => (D r).L.map i w e
  map_id := by
    cases t with
    | inl i => exact (C i).L.map_id
    | inr j => exact (D j).L.map_id
  map_map := by
    cases t with
    | inl i => exact (C i).L.map_map
    | inr j => exact (D j).L.map_map

@[instance_reducible]
def join (t : I ⊕ J) : Cut X where
  L := joinLine C D t
  s := {
    app x := by
      refine Sum.rec ?_ ?_ t
      · exact fun i => (C i).s.app x
      · exact fun j => (D j).s.app x
    naturality := by
      cases t with
      | inl i => exact (C i).s.naturality
      | inr j => exact (D j).s.naturality
  }

@[simp]
lemma join_inl (i : I) : join C D (.inl i) = C i := rfl
@[simp]
lemma join_inr (j : J) : join C D (.inr j) = D j := rfl

lemma join_bc (t : I ⊕ J) (a : R →+* S) :
    (join C D t).bc a = join (fun i => (C i).bc a) (fun j => (D j).bc a) t := rfl

lemma join_pull (t : I ⊕ J) (u : Y ⟶ X) :
    (join C D t).pull u = join (fun i => (C i).pull u) (fun j => (D j).pull u) t := rfl

@[instance_reducible]
def addOne (c : Cut X) (i : Option I) : Cut X :=
  join C c.single (i.elim (.inr ()) .inl)

@[simp]
lemma addOne_none (c : Cut X) : addOne C c .none = c := rfl
@[simp]
lemma addOne_some (c : Cut X) (i : I) : addOne C c (.some i) = C i := rfl

end
end Cut

namespace GeoOps

@[instance_reducible]
def tautCut (L : LineBundle X) : Cut L.vectors :=
  ⟨_, L.taut⟩

/-- The frame scheme is the basic open in the vector scheme.
Natural under base change on the nose. -/
@[instance_reducible]
def frameBasic (L : LineBundle X) : L.frames ≅ (tautCut L).basic.obj where
  hom := {
    app _ x := ⟨⟨x.point,x.frame.val⟩,x.frame.generates⟩
    naturality _ _ _ := rfl }
  inv := {
    app _ x := ⟨x.val.point, ⟨_,x.property⟩⟩
    naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma affine_basic_taut (L : LineBundle X) : IsAffineHom (tautCut L).basic.ι.scheme.left := by
  have := (Sch.isIso_scheme_iff (frameBasic L).inv).mpr inferInstance
  have : IsAffineHom ((tautCut L).basic.ι.scheme.left ≫ L.vectorProj.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp,
      show (tautCut L).basic.ι ≫ L.vectorProj = (frameBasic L).inv ≫ L.framesProj from rfl,
      Sch.scheme_comp, Over.comp_left]
    infer_instance
  exact IsAffineHom.of_comp _ L.vectorProj.scheme.left

end GeoOps

instance Cut.basic_affine (c : Cut X) : IsAffineHom c.basic.ι.scheme.left :=
  MorphismProperty.of_isPullback
    ((GeoOps.tautCut c.L).basic.restrict_square c.s.hom).scheme.flip
    (GeoOps.affine_basic_taut c.L)

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
