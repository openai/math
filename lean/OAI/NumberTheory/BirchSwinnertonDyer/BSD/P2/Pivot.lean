module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Rat.Encodable

/-! The pencil palette attached to each geometric input (curve,
line bundle and two sections): countability, invariance under isomorphisms. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Common LineBundle Sch CategoryTheory

set_option backward.isDefEq.respectTransparency false

local notation "𝕂" => AlgebraicClosure ℚ

namespace PencilCore

section
variable (C : PencilCore)

/-- All internal pencils available on these inputs. -/
@[expose] public def palette : Set Pencil :=
  Set.range fun G : GPencilData C.X C.L C.x C.y => G.P

private abbrev Tagged := Σ n : ℕ, (C.L ^ n).Section

private abbrev Proto := GPencilProto C.X C.L C.x C.y

private abbrev Data := GPencilData C.X C.L C.x C.y

private abbrev Available := GPencilProto.available C.X C.L C.x C.y

public theorem palette_countable : C.palette.Countable := by
  have : Countable 𝕂 :=
    Set.countable_univ_iff.mp ((Algebraic.countable ℚ 𝕂).mono fun _ _ =>
      Algebra.IsAlgebraic.isAlgebraic _)
  have (n : ℕ) : Countable (C.L ^ n).Section :=
    (Module.finBasis 𝕂 _).equivFun.injective.countable
  have hi : Function.Injective Pencil.toPencilData := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl
  refine (((_root_.Set.countable_ofPred_finite_subset (Set.countable_univ (α := C.Tagged))).image
    (fun s => GPencilProto.select (C.Available s))).preimage hi).mono ?_
  rintro _ ⟨G,rfl⟩
  exact ⟨G.support, ⟨Set.finite_range _, Set.subset_univ _⟩, G.canonical.symm⟩

/-- Convenience interface for changing curve and line bundle together. -/
private structure Pivot (D : PencilCore) where
  curve : C.X.toSch ≅ D.X.toSch
  degree : C.L.degree = D.L.degree
  frames {S : Type} [CommRing S] {f : 𝕂 →+* S} : C.L.Total f ≃ D.L.Total f
  sections (n : ℕ) : (C.L^n).Section ≃ₗ[𝕂] (D.L^n).Section
  point {S : Type} [CommRing S] {f : 𝕂 →+* S} (u : C.L.Total f) :
    (frames u).point = isoPt curve f u.point
  x {S : Type} [CommRing S] {f : 𝕂 →+* S} (u : C.L.Total f) :
    (frames u).coord D.x = u.coord C.x
  y {S : Type} [CommRing S] {f : 𝕂 →+* S} (u : C.L.Total f) :
    (frames u).coord D.y = u.coord C.y
  reads {S : Type} [CommRing S] {f : 𝕂 →+* S} (u : C.L.Total f) {n} (s : (C.L^n).Section) :
    (frames u).read (sections n s) = u.read s

end

namespace Pivot

variable {C D : PencilCore} (e : Pivot C D)

private def symm : Pivot D C where
  curve := e.curve.symm
  degree := e.degree.symm
  frames := e.frames.symm
  sections n := (e.sections n).symm
  point u := ((isoPt e.curve _).eq_symm_apply).mpr (by rw [← e.point, Equiv.apply_symm_apply])
  x u := by rw [← e.x, Equiv.apply_symm_apply]
  y u := by rw [← e.y, Equiv.apply_symm_apply]
  reads u n s := by rw [← e.reads, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

open scoped PowerSeries

variable (G : C.Proto)

private abbrev dst (q : D.X.pts 𝕂) : C.X.pts 𝕂 := (isoPt e.curve _).symm q

private def input (q : D.X.pts 𝕂) : C.L.Total PowerSeries.C :=
  ⟨(G.param (e.dst q)).arc, G.frame _⟩

private def param (q : D.X.pts 𝕂) : D.X.Param q where
  arc := (e.frames (e.input G q)).point
  center := by
    rw [e.point]
    change D.X.map _ _ (e.curve.hom.app _ _) = _
    rw [← e.curve.hom.naturality]
    change isoPt e.curve _ (C.X.center (G.param _).arc) = _
    rw [(G.param _).center]
    exact Equiv.apply_symm_apply ..
  nondeg := by
    have const : D.X.constArc q =
        e.curve.hom.app _ (C.X.constArc (e.dst q)) := by
      rw [constArc, constArc, extend, extend, mapPts, mapPts, e.curve.hom.naturality]
      exact congrArg _ ((isoPt e.curve _).apply_symm_apply q).symm
    rw [const, e.point]
    change D.X.map _ _ (e.curve.hom.app _ _) ≠ D.X.map _ _ _
    rw [← e.curve.hom.naturality, ← e.curve.hom.naturality]
    exact fun h => (G.param (e.dst q)).nondeg ((isoPt e.curve _).injective h)

private def proto : D.Proto where
  P := G.P
  coded := G.coded
  radical := G.radical
  deg_eq := G.deg_eq.trans e.degree
  generate q := by
    have (u : D.L.Total (algebraMap 𝕂 𝕂)) : u.coord D.x ≠ 0 ∨ u.coord D.y ≠ 0 := by
      obtain ⟨u,rfl⟩ := e.frames.surjective u
      rw [e.x, e.y]
      simpa [Total.coord] using G.generate u.point
    simpa [Total.coord] using this ⟨q,Classical.ofNonempty⟩
  points := (isoPt e.curve _).symm.trans G.points
  split g := e.sections _ (G.split g)
  basis n := (G.basis n).map (e.sections n)
  split_unit := Section.ext_read (by
    intro S _ _ f u
    obtain ⟨u,rfl⟩ := e.frames.surjective u
    simpa [e.reads] using congrArg (u.read (n := 0)) G.split_unit)
  basis_eq d m := Section.ext_read (by
    intro S _ _ f u
    obtain ⟨u,rfl⟩ := e.frames.surjective u
    simp [G.basis_eq, e.reads, e.x, e.y])
  param := e.param G
  frame q := (e.frames (e.input G q)).frame
  tX q := (G.tX _).trans (e.x (e.input G q)).symm
  tY q := (G.tY _).trans (e.y (e.input G q)).symm
  tGen q g := (G.tGen _ g).trans (e.reads (e.input G q) _).symm

private def tag : C.Tagged ≃ D.Tagged :=
  Equiv.sigmaCongrRight fun n => (e.sections n).toEquiv

private lemma support : (e.proto G).support = e.tag '' G.support :=
  Set.range_comp e.tag (fun g => ⟨_, G.split g⟩)

private lemma offered {s P} (h : C.Available s P) :
    D.Available (e.tag '' s) P := by
  obtain ⟨G,rfl,rfl⟩ := h
  exact ⟨_, e.support G, rfl⟩

private lemma available (s) :
    D.Available (e.tag '' s) = C.Available s := by
  ext P
  refine ⟨fun h => ?_, e.offered⟩
  have he : e.symm.tag = e.tag.symm := rfl
  simpa [he] using e.symm.offered h

include e

private lemma subset : C.palette ⊆ D.palette := by
  rintro _ ⟨⟨G,h⟩,rfl⟩
  refine ⟨⟨e.proto G, ?_⟩,rfl⟩
  rw [GPencilProto.Canonical, e.support]
  change _ = GPencilProto.select (D.Available _)
  rw [e.available]
  exact h

private lemma palette : C.palette = D.palette :=
  e.subset.antisymm e.symm.subset

end Pivot

section

variable (X : Curve (AlgebraicClosure ℚ)) {L M : LineBundle X.toSch}

public theorem palette_bundle (i : L.Iso M) (x y : L.Section) :
    palette ⟨X,L,x,y⟩ = palette ⟨X,M,i.sections x,i.sections y⟩ :=
  Pivot.palette {
    curve := .refl _
    degree := i.degree_eq
    frames := i.total
    sections n := (i.pow n).sections
    point _ := rfl
    x u := i.total_coord u x
    y u := i.total_coord u y
    reads u _ s := Total.iso_read i u s
  }

end

section

open Function

variable {X Y : Sch (AlgebraicClosure ℚ)} (L : LineBundle Y) (e : X ≅ Y)

private lemma roundTrip :
    Bijective (⇑((L.pull e.hom).pullSection e.inv) ∘ L.pullSection e.hom) := by
  change Bijective (L.pullSection (e.inv ≫ e.hom))
  rw [e.inv_hom_id]
  exact bijective_id

private lemma bijective : Bijective (L.pullSection e.hom) := by
  refine ⟨(roundTrip L e).injective.of_comp, ?_⟩
  intro s
  obtain ⟨t,h⟩ := (roundTrip L e).surjective ((L.pull e.hom).pullSection e.inv s)
  exact ⟨t, (roundTrip (L.pull e.hom) e.symm).injective.of_comp h⟩

private lemma frames_bij {S : Type} [CommRing S] (f : 𝕂 →+* S) :
    Bijective (Total.ofPull e.hom : _ → L.Total f) := by
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ h
    have : x = y := (isoPt e f).injective (congrArg TotalRaw.point h)
    subst y
    cases h
    rfl
  · rintro ⟨y,b⟩
    obtain ⟨x,rfl⟩ := (isoPt e f).surjective y
    exact ⟨⟨x,b⟩,rfl⟩

private def pullSections : L.Section ≃ₗ[𝕂] (L.pull e.hom).Section :=
  LinearEquiv.ofBijective _ (bijective L e)

-- Compare the round trip (as in OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Genus).
private lemma degree [X.IsCurve] [Y.IsCurve] :
    (L.pull e.hom).degree = L.degree := by
  rw [L.degree_pull]
  by_cases h : L.degree = 0
  · simp [h]
  have h₁ := L.degree_pull (e.inv ≫ e.hom)
  rw [NatHom.curveDegree_comp, e.inv_hom_id] at h₁
  have h₂ : (↑(e.inv.curveDegree * e.hom.curveDegree) : ℤ) = 1 :=
    mul_right_cancel₀ h (h₁.symm.trans (one_mul _).symm)
  have : e.inv.curveDegree * e.hom.curveDegree = 1 := by exact_mod_cast h₂
  rw [(mul_eq_one.mp this).2, Nat.cast_one, one_mul]

end

public theorem palette_pull (X Y : Curve 𝕂) {L : LineBundle Y.toSch}
    (e : X.toSch ≅ Y.toSch) (x y : L.Section) :
    palette ⟨X,_,x.pull e.hom,y.pull e.hom⟩ = palette ⟨Y,L,x,y⟩ :=
  Pivot.palette {
    curve := e
    degree := degree L e
    frames := Equiv.ofBijective _ (frames_bij L e _)
    sections n := (pullSections (L^n) e).symm
    point _ := rfl
    x _ := rfl
    y _ := rfl
    reads u n s := by
      obtain ⟨s,rfl⟩ := (pullSections (L^n) e).surjective s
      exact congrArg ((Total.ofPull e.hom u).read) ((pullSections (L^n) e).symm_apply_apply s)
  }

end PencilCore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
