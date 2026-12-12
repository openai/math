import OAI.CategoryTheory.BigradedDG.Morita.ShiftedCones
import OAI.Geometry.Skein.SignedDisk.ResolutionCube

/-!
The two smoothings and the saddle give cone presentations for opposite crossings and a triangle
after specialization.
-/

/-! ## Crossing steps after reduction -/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step)
variable {a b : BoundaryDegree} {k : ℕ}

lemma hasSmoothingType_through (k : ℕ) (a : BoundaryDegree) :
    HasSmoothingType k .straight (through a).diagram := straight_id ..

def HasSmoothingType.emblem {x y : Web a b} {g}
    (hx : HasSmoothingType k g x.diagram) (hy : HasSmoothingType k g y.diagram) :
    WebIso x y :=
  circleFreeWebIso hx.thin hy.thin (hy.runs hx.fits)

lemma HasSmoothingType.like {x y : Web a b} {g}
    (hx : HasSmoothingType k g x.diagram) (hy : HasSmoothingType k g y.diagram)

    {t : Base} :
    (WebComplexes t a b).Isomorphic (webObject t x) (webObject t y) :=
  ⟨(label t (hx.emblem hy)).iso⟩

structure SmoothingPair (a b : BoundaryDegree) (k : ℕ) where
  throughWeb : Web a b
  turnWeb : Web a b
  straight : HasSmoothingType k .straight throughWeb.diagram
  bent : HasSmoothingType k .bent turnWeb.diagram

namespace SmoothingPair

def face (s : SmoothingPair a b k) (e i : Bool) : Web a b :=
  if e = i then s.throughWeb else s.turnWeb

lemma hasSmoothingType_face (s : SmoothingPair a b k) (e i : Bool) :
    HasSmoothingType k (if e = i then .straight else .bent) (s.face e i).diagram := by
  by_cases h : e = i
  · simpa only [SmoothingPair.face, ite_eq_left h] using s.straight
  · simpa only [SmoothingPair.face, ite_eq_right h] using s.bent

abbrev complex (s : SmoothingPair a b k) (e i : Bool) : WebComplexes .special a b :=
  webObject .special (s.face e i)

def num (i : Bool) : ℤ := if i then 1 else 0

def writhe (p : Bool) : ℤ := 2*num p-1

def shift (p i : Bool) : Degree := (num i - num p, num p - num i)

def raw (p i : Bool) : Degree := (num i - num p, writhe p - (num i - num p))

lemma raw_correct (p i : Bool) : (0, -writhe p) + raw p i = SmoothingPair.shift p i := by
  ext <;> simp only [raw, SmoothingPair.shift, Prod.fst_add, Prod.snd_add] <;> abel

end SmoothingPair

variable {A B : OrientedBoundary} {s : Step A B} {e : Bool}

section
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open TangleMovie

lemma match_cross {n} (g : Position n) (e a b h) :
    matchBit (Step.cross g e a b h) = CrossingStates.isolatedResolution g e a := by
  rw [matchBit, orientedVertex, Equivariant.positiveStep, Equivariant.orientedVertex_cross]
  rfl

lemma match_of_kind (hs : kind s = .inr e) :
    matchBit s =
      if (ResolutionCube.direction A)[offset s]? = (ResolutionCube.direction A)[offset s + 1]?
      then e else !e := by
  cases s with
  | cup | cap => contradiction
  | cross i _ a b h =>
    cases hs
    rw [match_cross]
    change CrossingStates.isolatedResolution i e a =
      if (List.ofFn a)[i.top.val]? = (List.ofFn a)[i.bot.val]? then e else !e
    classical
    refine if_congr ?_ rfl rfl
    simp only [CrossingStates.Parallel, getElem?_ofFn, Option.some.injEq]

end

private def HasSmoothings {P : BoundaryModel} (H : CubeStructure P) (s : Step A B) (e : Bool) :
    Prop :=
  Nonempty (SmoothingPair (P.degree A) (P.degree B) (offset s)) ∧
  ∀ {d z}, (WebComplexes .special (P.degree A) (P.degree B)).ShiftedIso
      (ResolutionCube.reduce (H.cube (.cons s (.nil _)))) z d →
    ∀ u : SmoothingPair (P.degree A) (P.degree B) (offset s),
    (WebComplexes .special (P.degree A) (P.degree B)).ShiftedCone z (u.complex e)
      (fun i => d + SmoothingPair.raw (matchBit s) i)

private lemma orientedModel_hasSmoothings (hs : kind s = .inr e) :
    HasSmoothings orientedModelStructureData s e := by
  cases s with
  | cup | cap => contradiction
  | cross g f x y h =>
    obtain rfl : f = e := Sum.inr.inj hs
    let s := Step.cross g f x y h
    let w : Bool → Web _ _ := fun i => face s i
    have st (i) : HasSmoothingType (offset s) (if f = i then .straight else .bent) (w i).diagram :=
      hasSmoothingType_face s i
    refine ⟨⟨⟨w f, w (!f), ?_, ?_⟩⟩, ?_⟩
    · simpa using st f
    · simpa using st (!f)
    have fp (i : Bool) : ResolutionCube.shift s i = SmoothingPair.raw (matchBit s) i :=
      (shift_eq s i)
    let p : Bool → Degree := SmoothingPair.raw (matchBit s)
    let F : TermFrame (ResolutionCube.reduce (stepComplex s)) w p :=
      (reduceFrame (stepFrame s)).refit (fun i => (fp i).symm)
    intro d z c u
    have t :=
      (((ResolutionCube.stackRightUnitor (stepComplex s)).map
            reductionFunctor).symm.iso.change).trans c
    have m := F.twist_sign (fun _ _ => concentratedInZero_singleton hom_concentrated) (by
      change SmoothingPair.num false - _ ≤ SmoothingPair.num true - _
      exact sub_le_sub_right (by decide) _) (add_zero d ▸ t)
    exact m.isomorphic fun i => (st i).like (u.hasSmoothingType_face f i)

private lemma structureData_hasSmoothings (hs : kind s = .inr e) :
    HasSmoothings structureData s e := by
  suffices ∀ (P : BoundaryModel) (c : orientedModel = P), HasSmoothings
      (c ▸ orientedModelStructureData : CubeStructure P) s e from
    this _ rowModel_orientedModel.symm
  rintro _ rfl
  exact orientedModel_hasSmoothings hs

theorem smoothingPair_exists (hs : kind s = .inr e) :
    Nonempty (SmoothingPair (ResolutionCube.rowModel.degree A) (ResolutionCube.rowModel.degree B)
        (offset s)) :=
  (structureData_hasSmoothings hs).1

local notation "S" => WebComplexes Base.special (rowModel.degree A) (rowModel.degree B)

theorem crossingCone_step (hs : kind s = .inr e)
    {d z} (c : (S).ShiftedIso (ResolutionCube.reduce (structureData.cube (.cons s (.nil _)))) z d)
    (u : SmoothingPair (ResolutionCube.rowModel.degree A) (ResolutionCube.rowModel.degree B)
        (offset s)) :
    (S).ShiftedCone z (u.complex e) (fun i => d + SmoothingPair.raw (matchBit s) i) :=
  (structureData_hasSmoothings hs).2 c u

theorem crossingCone_shifted (hs : kind s = .inr e)
    {z} (c : (S).ShiftedIso (ResolutionCube.reduce (structureData.cube (.cons s (.nil _)))) z
      (0, -SmoothingPair.writhe (matchBit s)))
    (u : SmoothingPair (ResolutionCube.rowModel.degree A) (ResolutionCube.rowModel.degree B)
        (offset s)) :
    (S).ShiftedCone z (u.complex e) (SmoothingPair.shift (matchBit s)) := by
  simpa only [SmoothingPair.raw_correct] using crossingCone_step hs c u

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step)
variable {a b : BoundaryDegree} {k : ℕ}

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing
open WebSector.MinDegree

variable {x y : Web a b} {t : Base}

lemma Low.Minimal.leadingHom {f : Low.WebHom t x y} (hf : Low.Minimal f) :
    LeadingHom (qDegree (leastWebDegree x y)) f where
  gr := hf.1
  ne := hf.2
  spans hg := hf.scale hg
  bound hg n :=
    let h := Low.degree_bound hg n
    ⟨h.1, h.2.1⟩

theorem pure_webObject (t : Base) (hx : CircleFree x) :
    Crossing.SimpleDegreeZeroEnd (webObject t x) := by
  have h := (Low.minimal_one t hx).leadingHom
  rw [self hx] at h
  exact h

lemma leastWebDegree_saddle {f : Low.WebHom t x y} (hf : Morita.Homogeneous saddleDegree f)
    (n : f ≠ 0)
    (hx : CircleFree x) (hy : CircleFree y) : leastWebDegree x y = 1 := by
  obtain ⟨_, b, p⟩ := Low.degree_bound hf n
  change leastWebDegree x y ≤ 1 at b
  change leastWebDegree x y % 2 = 1 at p
  have := Low.leastWebDegree_nonneg hx hy
  omega

local notation "S" => WebComplexes Base.special a b

variable {A B : WebComplexes .special a b}

private lemma via_crossingCone (w : Bool → Web a b) (hw : ∀ i, CircleFree (w i))
    (hA : Crossing.SimpleDegreeZeroEnd A) (hB : Crossing.SimpleDegreeZeroEnd B)
    (m : (S).ShiftedCone A (fun i => webObject _ (w i)) (SmoothingPair.shift false))
    (p : (S).ShiftedCone B (fun i => webObject _ (w (!i))) (SmoothingPair.shift true)) :
    Nonempty ((S).Crossing A B (webObject _ (w false)) (webObject _ (w true))) := by
  have hx := pure_webObject .special (hw false)
  have hy := pure_webObject .special (hw true)
  obtain ⟨k, a, s, mn, gs, ns⟩ := m.minus rfl rfl hA hy hx
  obtain ⟨i, j, t, pl, gt, nt⟩ := p.plus rfl rfl hB hx hy
  change Low.WebHom .special (w true) (w false) at t
  have px := leastWebDegree_saddle gs ns (hw false) (hw true)
  have py := leastWebDegree_saddle gt nt (hw true) (hw false)
  have as' : Low.Minimal s := ⟨by rw [px]; exact gs, ns⟩
  have at' : Low.Minimal t := ⟨by rw [py]; exact gt, nt⟩
  have bs := as'.leadingHom
  have bt := at'.leadingHom
  rw [px] at bs
  rw [py] at bt
  refine ⟨⟨k, a, s, i, j, t, mn, pl, hA, hB, hx, hy, bs, bt, ?_, ?_⟩⟩
  · exact at'.mul_ne as' (hw false) (by rw [px, py, self (hw _)]; decide)
  · exact as'.mul_ne at' (hw true) (by rw [px, py, self (hw _)]; decide)

theorem SmoothingPair.crossingTriangle (u : SmoothingPair a b k) {e : Bool}
    (hA : Crossing.SimpleDegreeZeroEnd A) (hB : Crossing.SimpleDegreeZeroEnd B)
    (m : (S).ShiftedCone A (u.complex e) (SmoothingPair.shift false))
    (p : (S).ShiftedCone B (u.complex (!e)) (SmoothingPair.shift true)) :
    Nonempty ((S).Crossing A B (u.complex e false) (u.complex e true)) := by
  refine via_crossingCone (u.face e) (fun i => (u.hasSmoothingType_face e i).thin) hA hB m ?_
  refine p.isomorphic ?_
  intro i
  cases e <;> cases i <;> exact Isomorphic.refl ..

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
