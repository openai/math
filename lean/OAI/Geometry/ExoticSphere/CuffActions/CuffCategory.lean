import OAI.Geometry.ExoticSphere.PageResolution.SimpleLabels
import OAI.Geometry.Manifold.Collars.AnnulusAttachments

/-!
The annular model identifies the category at each cuff and its action on the page.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Pages.PlanarCurves PageResolution Annulus.BandDuality
  Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts

abbrev cuffCylinder := threeAnnuli.cylinder

variable {n : ℕ}

/-- Angular disjoint union of annuli. -/
def cuffPlacements : DisjointPlacements (fun _ : Fin 3 => annulusSlab) cuffCylinder where
  e i := sweep (annulusInclusion i)
  disjointImages := by
    intro i j h
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact h (congrArg (fun z => z.1.1) e.symm)

lemma cuffPlacements_total (x : cuffCylinder.inside.X) : ∃ i y, (cuffPlacements.e i).f y = x :=
  ⟨x.1.1, (x.1.2, x.2), rfl⟩

section geometry

open Manifold.Gluing Manifold.Cutting _root_.Topology

def collarParameter (w : Band) : OpenUnit :=
  ⟨(1+w.val)/4, by obtain ⟨_, _⟩ := w.prop; constructor <;> linarith⟩

lemma collarParameter_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.openIntervalOrientation collarParameter :=
  Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
          (f := fun t => (1+t)/4)
      (by fun_prop) (by intro; simp)))

lemma collarParameter_inj : Function.Injective collarParameter := by
  intro x y e
  have p := congrArg Subtype.val e
  simp only [collarParameter] at p
  exact Subtype.ext (by linarith)

def cuffEmbedding (T : ThreeEnds n) :
    Manifold.Collars.OrientedEmbedding (Manifold.Collars.InteriorCuts.slab threeAnnuli)
      (Manifold.Collars.InteriorCuts.slab (page n)) where
  f := T.endCollar.innerCollar ∘ Prod.map id collarParameter
  preservesOrientation := by
    rw [slab_dir threeAnnuli]
    have h := T.endCollar_positive
    rw [Manifold.Orientation.withOpenInterval_eq] at h
    exact ((Manifold.Orientation.PreservesOrientation.identity threeAnnuli.orientation).prod
        collarParameter_pos).comp h
  inj := T.endCollar.inj.comp (Function.injective_id.prodMap collarParameter_inj)

lemma cuffEmbedding_apply (T : ThreeEnds n)
    (x : (Manifold.Collars.InteriorCuts.slab threeAnnuli).X) :
    (cuffEmbedding T).f x = T.endCollar.innerCollar (x.1, collarParameter x.2) := rfl

def cuffInsertion (T : ThreeEnds n) :
    DisjointPlacements (fun _ : Unit => cuffCylinder) (Pages.PlanarCurves.slab n) :=
  .single (cuffEmbedding T)

end geometry

variable (H : Morita.PerfectHulls) (R : PhasedCategories)

abbrev cuffBoundary (h : PhaseMode) := nil h cuffCylinder

abbrev cuffHull (h : PhaseMode) := H.hull (R.C (cuffBoundary h))

abbrev cuffCategory (h : PhaseMode) := (cuffHull H R h).category

abbrev vacuum (h : PhaseMode) := (cuffHull H R h).includeObj emptyTangle

abbrev TripleWeight (h : PhaseMode) := Fin 3 → HighestWeight h

abbrev nilTripleWeight (h : PhaseMode) : TripleWeight h := fun _ => .nil

variable {H R} {b : CylinderOps} {h : PhaseMode}

abbrev cuffSimple (F : Skein.TangleOperad.PerfectAction H R) (k : AnnularModelAt R b models h)
    (i : TripleWeight h) :
    cuffCategory H R h :=
  cuffPlacements.on F.action h (fun j => (k.simpleSystem H).simple (i j))

abbrev wordObject (F : Skein.TangleOperad.PerfectAction H R) (k : AnnularModelAt R b models h)
    (w : Fin 3 → Word h) :
    cuffCategory H R h :=
  cuffPlacements.on F.action h (fun j => k.wordInHull H (w j))

abbrev phasedInsertion (T : ThreeEnds n) (F : Skein.TangleOperad.PerfectAction H R)
    (P : F.action.OperadLaws) :
    cuffCategory H R .lifted ⥤ₕ pageCategory H R n :=
  P.one (.empty .lifted cuffCylinder) (.empty .lifted (Pages.PlanarCurves.slab n))
    ((cuffInsertion T).op .lifted)

structure CuffSimples (T : ThreeEnds n) (F : Skein.TangleOperad.PerfectAction H R)
    (P : F.action.OperadLaws)
    (k : AnnularModelAt R b models .lifted) (L : PageSummands H R n) : Prop where
  lines : (cuffCategory H R .lifted).PositiveGenerators (cuffSimple F k)
  vacuum_bound : (cuffCategory H R .lifted).GeneratedOnDiagonal (cuffSimple F k) (vacuum H R .lifted)
  insertion_gap (i j) : Morita.ConeBound 1 ((phasedInsertion T F P).mapCohomology (x := cuffSimple F k i) (y := cuffSimple F k j))
  powers (i) : ∃ j, (pageCategory H R n).Isomorphic ((phasedInsertion T F P).obj (cuffSimple F k i)) (L.top j)
  empty : (pageCategory H R n).Isomorphic ((phasedInsertion T F P).obj (vacuum H R .lifted)) (generator H R (0 : MulticurveLabel n))

  unit : (cuffCategory H R .lifted).Isomorphic (cuffSimple F k (nilTripleWeight .lifted)) (vacuum H R .lifted)
  retract (i) : ∃ w, Nonempty ((cuffCategory H R .lifted).Retract (cuffSimple F k i) (wordObject F k w))

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Pages.PlanarCurves PageResolution Annulus.BandDuality
  Annulus.SimpleObjects
open Manifold.Collars.InteriorCuts Manifold.PlanarMulticurve Set Function

variable {n : ℕ} (T : ThreeEnds n)

include T in
lemma short : TwoOrThree n :=
  ⟨by
    have := Fintype.card_le_of_injective _ T.distinct
    simp at this
    omega, T.numEnds_le_three⟩

def cuffIndex (i : Fin 3) : CurveClass := boundaryClass (T.endIndex i)

lemma cuff_representable (i : Fin 3) : EssentialClass n (cuffIndex T i) :=
  peripheral_essentialClass (short T).oneToThree _

lemma cuffIndex_inj : Injective (cuffIndex T) :=
  (peripheral_inj (short T)).comp T.distinct

abbrev cuffWord (a : MulticurveLabel n) (i : Fin 3) :=
  alternatingWord n a.multiplicities (cuffIndex T i)

abbrev cuffWeights (a : MulticurveLabel n) : TripleWeight .bare :=
  fun i => (cuffWord T a i).weightLabel

lemma size_cuffWeights (a : MulticurveLabel n) (i : Fin 3) :
    (cuffWeights T a i).symmetricDegree = a.multiplicities (cuffIndex T i) :=
  Word.weightLabel_n _

lemma cuffWord_zero (i : Fin 3) : cuffWord T 0 i = .nil :=
  alternatingWord_eq_blank rfl

lemma cuffWeights_zero : cuffWeights T 0 = nilTripleWeight .bare := by
  funext i; rw [cuffWeights, cuffWord_zero]
  exact Word.weightLabel_nil

def MultiplicityFree (a : MulticurveLabel n) : Prop := ∀ i, a.multiplicities (cuffIndex T i) ≤ 1

lemma multiplicityFree_zero : MultiplicityFree T 0 := fun _ => Nat.zero_le _

abbrev MinimalLabel := {a : MulticurveLabel n // MultiplicityFree T a}

abbrev emptyLabel : MinimalLabel T := ⟨0, multiplicityFree_zero T⟩

structure CuffCongruent (a b : MulticurveLabel n) : Prop where
  parity k : a.multiplicities k ≡ b.multiplicities k [MOD 2]
  away k : k ∉ range (cuffIndex T) → a.multiplicities k = b.multiplicities k

variable {T} {a b c : MulticurveLabel n}

lemma MultiplicityFree.rests (h : MultiplicityFree T b) (r : a.Below b) : MultiplicityFree T a :=
  fun i => (r.le _).trans (h i)

namespace CuffCongruent

lemma refl (a : MulticurveLabel n) : CuffCongruent T a a := ⟨fun _ => rfl, fun _ _ => rfl⟩

lemma symm (h : CuffCongruent T a b) : CuffCongruent T b a :=
  ⟨fun _ => (h.parity _).symm, fun _ k => (h.away _ k).symm⟩

lemma trans (h : CuffCongruent T a b) (g : CuffCongruent T b c) : CuffCongruent T a c :=
  ⟨fun _ => (h.parity _).trans (g.parity _),
    fun _ k => (h.away _ k).trans (g.away _ k)⟩

lemma charge (h : CuffCongruent T a b) (i : Fin 3) :
    (cuffWeights T a i).charge = (cuffWeights T b i).charge := by
  rw [cuffWeights, cuffWeights, Word.weightLabel_charge, Word.weightLabel_charge]
  exact alternatingWord_mass_eq h.parity _

lemma stripe_away (h : CuffCongruent T a b) (k) (hk : k ∉ range (cuffIndex T)) :
    alternatingWord n a.multiplicities k = alternatingWord n b.multiplicities k := by
  rw [alternatingWord, alternatingWord, h.away k hk, start_congr h.parity]

lemma rests (h : CuffCongruent T a b) (ha : MultiplicityFree T a) : a.Below b := by
  refine ⟨?_, h.parity⟩
  intro k
  by_cases hk : k ∈ range (cuffIndex T)
  · obtain ⟨i, rfl⟩ := hk
    have p := h.parity (cuffIndex T i)
    unfold Nat.ModEq at p
    have := ha i
    omega
  · rw [h.away k hk]

lemma unique {a b : MinimalLabel T} (h : CuffCongruent T a.val b.val) : a = b :=
  Subtype.ext (MulticurveLabel.ext (le_antisymm (h.rests a.property).le
    (h.symm.rests b.property).le))

lemma ext (h : CuffCongruent T a b) (e : cuffWeights T a = cuffWeights T b) : a = b := by
  refine MulticurveLabel.ext (Finsupp.ext fun k => ?_)
  by_cases hk : k ∈ range (cuffIndex T)
  · obtain ⟨i, rfl⟩ := hk
    rw [← size_cuffWeights, ← size_cuffWeights, e]
  exact h.away k hk

end CuffCongruent

variable (T)

lemma retag (a : MulticurveLabel n) (m : Fin 3 → ℕ)
    (p : ∀ i, a.multiplicities (cuffIndex T i) ≡ m i [MOD 2]) :
    ∃ b : MulticurveLabel n, CuffCongruent T a b ∧ ∀ i, b.multiplicities (cuffIndex T i) = m i := by
  classical
  let f := fun k => if e : k ∈ range (cuffIndex T) then m e.choose else a.multiplicities k
  let U : Set CurveClass := range (cuffIndex T) ∪ ↑a.multiplicities.support
  have off (k) (h : k ∉ range (cuffIndex T)) : f k = a.multiplicities k := dite_eq_right h

  have on' (i) : f (cuffIndex T i) = m i := by
    let e : cuffIndex T i ∈ range (cuffIndex T) := ⟨_, rfl⟩
    exact (dite_eq_left e).trans (congrArg m (cuffIndex_inj T e.choose_spec))
  have sub : Function.support f ⊆ U := by
    intro k hk
    by_cases h : k ∈ range (cuffIndex T)
    · exact .inl h
    change f k ≠ 0 at hk
    rw [off k h] at hk
    exact .inr (Finsupp.mem_support_iff.mpr hk)
  have fu : U.Finite := (finite_range _).union (Finset.finite_toSet _)
  let b := Finsupp.ofSupportFinite f (fu.subset sub)
  have pb (k) : a.multiplicities k ≡ b k [MOD 2] := by
    change _ ≡ f k [MOD 2]
    by_cases h : k ∈ range (cuffIndex T)
    · obtain ⟨i, rfl⟩ := h
      rw [on']
      exact p i
    rw [off k h]
  suffices g : CompatibleClasses n b from
    ⟨⟨b, g, a.vanishes_at_punctures.congr pb⟩, ⟨pb, fun _ h => (off _ h).symm⟩, on'⟩
  have mem {k} (h : k ∈ b.support) : k ∈ U :=
    sub (Finsupp.mem_support_iff.mp h)
  have heart {k} (h : k ∈ b.support) (hk : NonperipheralClass n k) :
      k ∈ a.multiplicities.support := by
    rcases mem h with ⟨i,rfl⟩ | hs
    · exact (hk.notPeripheral _ rfl).elim
    exact hs
  constructor
  · intro k h
    rcases mem h with ⟨i,rfl⟩ | hs
    · exact cuff_representable T i
    exact a.genuine.essentialClass hs

  · intro k l h i hk hl
    exact a.genuine.uniq (heart h hk) (heart i hl) hk hl

lemma minimalLabel_exists (a : MulticurveLabel n) :
    ∃ i : MinimalLabel T, CuffCongruent T i.val a := by
  obtain ⟨b, e, h⟩ := retag T a (fun j => a.multiplicities (cuffIndex T j) % 2)
    (fun _ => (Nat.mod_mod _ _).symm)
  have hb : MultiplicityFree T b := fun i => by rw [h]; omega
  exact ⟨⟨b, hb⟩, e.symm⟩

lemma exists_matching_preimage (a : MulticurveLabel n) (w : TripleWeight .bare)
    (hc : ∀ i, (w i).charge = (cuffWeights T a i).charge) :
    ∃ b, CuffCongruent T a b ∧ cuffWeights T b = w := by
  obtain ⟨b, e, h⟩ := retag T a (fun j => (w j).symmetricDegree) (fun j => by
    rw [← size_cuffWeights]
    have := (w j).n_mod
    rw [hc] at this
    have := (cuffWeights T a j).n_mod
    unfold Nat.ModEq; omega)
  exact ⟨b, e, funext fun j => HighestWeight.ext ((size_cuffWeights ..).trans (h _))
    ((e.charge j).symm.trans (hc j).symm)⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open Skein.EnhancedSewing AnnularWords Pages.PlanarCurves PageResolution Annulus.BandDuality
  Annulus.SimpleObjects
open Manifold.Collars.InteriorCuts Manifold.PlanarMulticurve Set Function

variable {n : ℕ} (T : ThreeEnds n)

def cuffAnnuli (j : RadialEmbedding) : DisjointAnnuli n (Fin 3) :=
  (j.peripherals (short T)).along T.endIndex T.distinct

lemma curveClass_cuffAnnuli (j : RadialEmbedding) (i : Fin 3) :
    (cuffAnnuli T j i).curveClass = cuffIndex T i :=
  j.curveClass_annularChart T.numEnds_le_three _

lemma cuffAnnuli_strip (j : RadialEmbedding) (a : MulticurveLabel n) (i : Fin 3) :
    strip (cuffAnnuli T j) a i = cuffWord T a i := by
  rw [strip, curveClass_cuffAnnuli]

lemma cuffAnnuli_spans (j : RadialEmbedding) {a : MulticurveLabel n} (e : CuffCongruent T 0 a) :
    Spans (cuffAnnuli T j) a.multiplicities := by
  intro k hk
  have h : k ∈ range (cuffIndex T) := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hk) (e.away k hn).symm
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, curveClass_cuffAnnuli ..⟩

variable {I : Type}

structure ComplementaryAnnuli (a : MulticurveLabel n) (C : DisjointAnnuli n I) (d : ℝ) : Prop where
  disj (i) : (C i).curveClass ∉ range (cuffIndex T)
  covers (k) : k ∉ range (cuffIndex T) → a.multiplicities k ≠ 0 → ∃ i, (C i).curveClass = k
  deep (i) : range (C i) ⊆ compactCore n d

variable {T} {a b : MulticurveLabel n} {C : DisjointAnnuli n I} {d : ℝ} {j : RadialEmbedding}

lemma ComplementaryAnnuli.cuffCongruent (h : ComplementaryAnnuli T a C d)
    (e : CuffCongruent T a b) :
    ComplementaryAnnuli T b C d :=
  ⟨h.disj, fun k hd => by rw [← e.away k hd]; exact h.covers k hd, h.deep⟩

lemma ComplementaryAnnuli.strip_cuffCongruent (h : ComplementaryAnnuli T a C d)
    (e : CuffCongruent T a b) (i : I) :
    strip C a i = strip C b i :=
  e.stripe_away _ (h.disj i)

lemma ComplementaryAnnuli.deep_draft (h : ComplementaryAnnuli T a C d) (i : I)
    (x : (Pages.PlanarCurves.slab n).inside.X)
    (hx : x ∈ range ((harness C).e i).f) :
    d ≤ T.minDepth x.1 := by
  obtain ⟨k, e⟩ := T.minDepth_eq x.1
  rw [e]
  exact h.deep i (ribbon_proj (C i) hx) (T.endIndex k)

private lemma not_same (h : ComplementaryAnnuli T a C d) (j : RadialEmbedding)
    (l : Fin 3) (i : I) :
    (cuffAnnuli T j l).curveClass ≠ (C i).curveClass := by
  rw [curveClass_cuffAnnuli]
  intro e
  exact h.disj i ⟨l, e⟩

private lemma not_near (h : ComplementaryAnnuli T a C d) (hj : ∀ x, j x < d)
    (l : Fin 3) (i : I) :
    Disjoint (range (cuffAnnuli T j l)) (range (C i)) :=
  (j.avoid_body T.numEnds_le_three _ hj).mono_right (h.deep i)

def ComplementaryAnnuli.combined (h : ComplementaryAnnuli T a C d) (hj : ∀ x, j x < d) :
    DisjointAnnuli n (Fin 3 ⊕ I) where
  annularChart := Sum.elim (cuffAnnuli T j) C
  sep := by
    rintro (l|l) (i|i) hn
    · exact (cuffAnnuli T j).sep (fun e => hn (congrArg Sum.inl e))
    · exact not_near h hj l i
    · exact (not_near h hj i l).symm
    · exact C.sep (fun e => hn (congrArg Sum.inr e))
  inj := by
    rintro (l|l) (i|i) e
    · exact congrArg Sum.inl ((cuffAnnuli T j).inj e)
    · exact (not_same h j l i e).elim
    · exact (not_same h j i l e.symm).elim
    · exact congrArg Sum.inr (C.inj e)
  essentialClass := by
    rintro (l|i)
    · exact (cuffAnnuli T j).essentialClass l
    · exact C.essentialClass i
  preferred := by
    rintro (l|i)
    · exact (cuffAnnuli T j).preferred l
    · exact C.preferred i

lemma ComplementaryAnnuli.spans (h : ComplementaryAnnuli T a C d) (hj : ∀ x, j x < d)
    (e : CuffCongruent T a b) :
    Spans (h.combined hj) b.multiplicities := by
  intro k hk
  by_cases m : k ∈ range (cuffIndex T)
  · obtain ⟨l, rfl⟩ := m
    exact ⟨.inl l, curveClass_cuffAnnuli T j l⟩
  obtain ⟨i, hi⟩ := (h.cuffCongruent e).covers k m (Finsupp.mem_support_iff.mp hk)
  exact ⟨.inr i, hi⟩

variable (T) (a : MulticurveLabel n)

abbrev SideIndex := {k : ↥a.multiplicities.support // k.val ∉ range (cuffIndex T)}

private lemma thin_case [Finite I] (C : DisjointAnnuli n I) :
    ∃ (d : ℝ), 0 < d ∧ ∃ C' : DisjointAnnuli n I,
      (∀ i, (C' i).curveClass = (C i).curveClass) ∧
      ∀ i, range (C' i) ⊆ compactCore n d := by
  obtain ⟨j, hj⟩ := RadialEmbedding.small zero_lt_one
  obtain ⟨d, hd, hb⟩ := in_compactCore (n := n)
      (C.compact (D := fun _ => Icc (0 : ℝ) 1) (fun _ => isCompact_Icc))
      (by
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact (C i).range_sub ((C i).circleFamily_sub _ hi))
  refine ⟨d, hd, C.resize (fun _ => j.toIncreasingEmbedding), ?_, ?_⟩
  · intro i
    exact (C i).resize_curveClass _
  · intro i
    rw [DisjointAnnuli.resize_annularChart, AnnularChart.resize_range]
    exact ((C i).circleFamily_mono (range_subset_iff.mpr
      (fun x => show j x ∈ Icc (0 : ℝ) 1 from ⟨(j.span x).1.le, (hj x).le⟩))).trans
        ((C.circleFamily_union _ i).trans hb)

lemma complementaryAnnuli_exists :
    ∃ d : ℝ, 0 < d ∧ ∃ C : DisjointAnnuli n (SideIndex T a), ComplementaryAnnuli T a C d := by
  obtain ⟨C₀, h₀⟩ := a.genuine.realize (short T).oneToThree
  obtain ⟨d, hd, C, stamp, deep⟩ :=
    thin_case (I := SideIndex T a) (C₀.along _ Subtype.val_injective)
  have eq (i) : (C i).curveClass = i.val.val := (stamp i).trans (h₀ i.val)
  refine ⟨d, hd, C, ⟨fun i => ?_, fun k hk h => ?_, deep⟩⟩
  · rw [eq]; exact i.property
  · let i : SideIndex T a := ⟨⟨k, Finsupp.mem_support_iff.mpr h⟩, hk⟩
    exact ⟨i, eq i⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere
