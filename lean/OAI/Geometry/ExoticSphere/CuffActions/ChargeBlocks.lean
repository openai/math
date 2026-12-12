import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.SplitCaps
import OAI.Geometry.ExoticSphere.CuffActions.DisjointCuffs
import OAI.Geometry.ExoticSphere.PageEstimates.EdgeBound

/-!
The phased and unphased cuff models describe the action on pairs of dual charge blocks.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}

variable {M : Type} {t : Composition M} {w : LeftAction t} {p : M}
local notation "A" => t.hom p p
local notation "E" => w.module p

structure BareRealization (T : ThreeEnds n) (F : Skein.TangleOperad.PerfectAction H R)
    (P : F.action.OperadLaws)
    (α : A ⥤ₕ cuffCategory H R .bare)
    (ε : E ⥤ₕ unphasedPageCategory H R n) : Prop where
  cuff_fullyFaithful : α.underlying.FullyFaithful
  page_fullyFaithful : ε.underlying.FullyFaithful
  cuff_essentiallySurjective (y) : ∃ x, (cuffCategory H R .bare).Isomorphic (α.obj x) y
  page_essentiallySurjective (y) : ∃ x, (unphasedPageCategory H R n).Isomorphic (ε.obj x) y

  unit : (cuffCategory H R .bare).Isomorphic (α.obj (t.unit p)) (vacuum H R .bare)
  append (x y) : (cuffCategory H R .bare).Isomorphic (α.obj (t.compose x y)) (CuffActions.tensor F (α.obj x) (α.obj y))
  walk (u) : ∃ v : PageActionPlacement n, Laid T u v ∧ ∀ z : E, Nonempty
    (CohomologyNatIso (ε.after (w.actLeft.right z))
      (((v.bi P .bare).left (ε.obj z)).after α))
  curl : ∃ r : CylinderOps, ∀ y : PhasedTangle (cuffBoundary .bare),
    ∃ x z : A,
      (cuffCategory H R .bare).Isomorphic (α.obj x) (F.action.objectOfBasedTangle y) ∧
      (cuffCategory H R .bare).Isomorphic (α.obj z) (F.action.objectOfBasedTangle (dualLabel (Y := threeAnnuli) r y)) ∧
      Nonempty (t.Duality x z)

variable {T : ThreeEnds n} {α : t.hom p p ⥤ₕ cuffCategory H R .bare}
  {ε : w.module p ⥤ₕ unphasedPageCategory H R n}

variable {N : Type} {t' : Composition N} {w' : LeftAction t'} {p' : N}
local notation "A'" => t'.hom p' p'
local notation "E'" => w'.module p'
variable {α' : t'.hom p' p' ⥤ₕ cuffCategory H R .lifted} {ε' : w'.module p' ⥤ₕ pageCategory H R n}

structure PhaseComparison (F : Skein.TangleOperad.PerfectAction H R)
    (α : A ⥤ₕ cuffCategory H R .bare) (ε : E ⥤ₕ unphasedPageCategory H R n)
    (α' : A' ⥤ₕ cuffCategory H R .lifted) (ε' : E' ⥤ₕ pageCategory H R n)
    (c : ModuleComparison w' w p' p) : Prop where
  cuff_fullyFaithful : α'.underlying.FullyFaithful
  page_fullyFaithful : ε'.underlying.FullyFaithful
  cuff_essentiallySurjective (y) : ∃ x, (cuffCategory H R .lifted).Isomorphic (α'.obj x) y
  page_essentiallySurjective (y) : ∃ x, (pageCategory H R n).Isomorphic (ε'.obj x) y
  forgetCuffs {x' x} : c.A.Matching x' x →
    (cuffCategory H R .bare).Isomorphic ((CuffActions.forgetPhase F).obj (α'.obj x')) (α.obj x)
  forgetPage {y' y} : c.E.Matching y' y →
    (unphasedPageCategory H R n).Isomorphic ((PageResolution.forgetPhase F n).obj (ε'.obj y')) (ε.obj y)

lemma BareRealization.bend (d : BareRealization T F P α ε)
    (D : CuffModel F P l k L) (z : TripleWord .bare) :
    ∃ x y : A,
      (cuffCategory H R .bare).Isomorphic (α.obj x) (wordObject F k z) ∧
      (cuffCategory H R .bare).Isomorphic (α.obj y) (wordObject F k (cuffWordFlip z)) ∧
      Nonempty (t.Duality x y) := by
  obtain ⟨r, h⟩ := d.curl
  obtain ⟨s, u, v⟩ := wordObject_pair P k D.rowInvariance r z
  obtain ⟨x, y, o, o', K⟩ := h s
  exact ⟨x, y, o.trans u.symm, o'.trans v, K⟩

def simpleRepresentative (d : BareRealization T F P α ε) (k : AnnularModelAt R b models .bare)
    (i : TripleWeight .bare) : A :=
  (d.cuff_essentiallySurjective (cuffSimple F k i)).choose

lemma simpleRepresentative_read (d : BareRealization T F P α ε)
    (k : AnnularModelAt R b models .bare)
    (i : TripleWeight .bare) :
    (cuffCategory H R .bare).Isomorphic (α.obj (simpleRepresentative d k i)) (cuffSimple F k i) :=
  (d.cuff_essentiallySurjective _).choose_spec

abbrev CongruenceClass (T : ThreeEnds n) (a : MulticurveLabel n) :=
  {x : MulticurveLabel n // CuffCongruent T a x}

abbrev cuffFactor (d : BareRealization T F P α ε) (k : AnnularModelAt R b models .bare)
    (x : MulticurveLabel n) : A :=
  simpleRepresentative d k (cuffWeights T x)

abbrev forgetPageTop (F : Skein.TangleOperad.PerfectAction H R) (L : PageSummands H R n)
    (x : MulticurveLabel n) :=
  (PageResolution.forgetPhase F n).obj (L.top x)

structure ActionOnBlock (d : BareRealization T F P α ε) (k : AnnularModelAt R b models .bare)
    (L : PageSummands H R n) (a : MulticurveLabel n) (g : E) : Prop where
  sends {x} : CuffCongruent T a x →
    (unphasedPageCategory H R n).Isomorphic (ε.obj (w.actLeft (cuffFactor d k x) g)) (forgetPageTop F L x)
  gap {x y} : CuffCongruent T a x → CuffCongruent T a y →
    Morita.ConeBound 1 ((w.actLeft.right g).mapCohomology (x := cuffFactor d k x) (y := cuffFactor d k y))

variable (d : BareRealization T F P α ε) (D : CuffModel F P l k L)
include D

lemma rays_simpleRepresentative : (A).PositiveFamily (simpleRepresentative d k) :=
  rays_of_obj α d.cuff_fullyFaithful (D.bare.positiveFamily.of_isomorphic
      (fun i => (simpleRepresentative_read d k i).symm))

lemma rays_forgetPageTop : (unphasedPageCategory H R n).PositiveFamily (forgetPageTop F L) :=
  rays_obj (PageResolution.forgetPhase F n) D.aligned.ff D.top.positiveFamily

lemma actionOnBlock (a : MulticurveLabel n) : ∃ g, ActionOnBlock d k L a g := by
  obtain ⟨u, m⟩ := saddle T D a
  obtain ⟨v, e, walk⟩ := d.walk u
  obtain ⟨z, re, test⟩ := m v e
  obtain ⟨g, j⟩ := d.page_essentiallySurjective z
  let f := (walk g).some.trans ((CohomologyNatIso.shiftedIsoLeft _ j.some).pre α)
  have sends {x} (e : CuffCongruent T a x) :
      (unphasedPageCategory H R n).Isomorphic (ε.obj (w.actLeft (cuffFactor d k x) g)) (forgetPageTop F L x) :=
    (f.isomorphic (cuffFactor d k x)).trans (((simpleRepresentative_read d k (cuffWeights T x)).map ((v.bi P .bare).left z)).trans (re x e).symm)
  have src : (A).PositiveFamily (fun x : CongruenceClass T a => cuffFactor d k x) :=
    (rays_simpleRepresentative d D).along (fun x : CongruenceClass T a => cuffWeights T x) (fun x y h =>
      Subtype.ext ((x.2.symm.trans y.2).ext h))
  have tgt : (E).PositiveFamily (fun x : CongruenceClass T a => w.actLeft (cuffFactor d k x) g) :=
    rays_of_obj ε d.page_fullyFaithful (((rays_forgetPageTop D).along (@Subtype.val _ (CuffCongruent T a)) Subtype.val_injective).of_isomorphic
      (fun x => (sends x.2).symm))
  exact ⟨g, sends, fun {x y} a b => gap_rays (p := w.actLeft.right g) (i := ⟨x, a⟩)
      (j := ⟨y, b⟩) src tgt
    (tests_of_after (tests_fellow f.symm (tests_after (tests_inj (d.cuff_fullyFaithful ..).injective)
      (tests_isomorphic (test x y a b) (simpleRepresentative_read ..) (simpleRepresentative_read ..)))))⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere

/-! ## Charge grading -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence PageEstimates

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}
variable {M : Type} {t : Composition M} {w : LeftAction t} {p : M}
local notation "A" => t.hom p p
local notation "E" => w.module p
variable {T : ThreeEnds n} {α : t.hom p p ⥤ₕ cuffCategory H R .bare}
  {ε : w.module p ⥤ₕ unphasedPageCategory H R n}

abbrev TripleCharge := Fin 3 → ℤ

section
variable {h : PhaseMode} {k' : AnnularModelAt R b models h}

lemma wordObject_mem_additiveClosure (P : F.action.OperadLaws) (k' : AnnularModelAt R b models h)
    (x : TripleWord h) :
    AdditiveClosure (cuffCategory H R h).underlying
      (fun z => ∃ i, charge i = charge (weights x) ∧ cuffSimple F k' i = z)
      (wordObject F k' x) :=
  AdditiveClosure.of_bip (fun c => ⟨_, funext fun j => (c j).charge, rfl⟩) (bipWordObject P k' x)

end

variable (d : BareRealization T F P α ε) (k : AnnularModelAt R b models .bare)

abbrev SimpleOfCharge (s : TripleCharge) (x : A) :=
  ∃ i, charge i = s ∧ simpleRepresentative d k i = x

abbrev ChargeComponent (s : TripleCharge) : A → Prop :=
  AdditiveClosure (A).underlying (SimpleOfCharge d k s)

abbrev Neutral := ChargeComponent d k 0

lemma unit_isomorphic :
    (A).Isomorphic (t.unit p) (simpleRepresentative d k (nilTripleWeight .bare)) :=
  Isomorphic.lift (F := α) d.cuff_fullyFaithful
    (d.unit.trans ((simpleRepresentative_read ..).trans (cuffSimple_nil P k)).symm)

lemma neutral_unit : Neutral d k (t.unit p) :=
  AdditiveClosure.of_iso ⟨nilTripleWeight .bare, rfl, rfl⟩ (unit_isomorphic d k).some

abbrev WordOfCharge (_d : BareRealization T F P α ε) (k : AnnularModelAt R b models .bare)
    (s : TripleCharge) (x : A) :=
  ∃ u, charge (weights u) = s ∧
    (cuffCategory H R .bare).Isomorphic (α.obj x) (wordObject F k u)

lemma chargeComponent_wordOfCharge {s} {x : A} (h : WordOfCharge d k s x) :
    ChargeComponent d k s x := by
  obtain ⟨u, rfl, h⟩ := h
  refine AdditiveClosure.of_fullyFaithful α d.cuff_fullyFaithful
    ((wordObject_mem_additiveClosure P k u).of_isomorphic h) ?_
  rintro _ ⟨i, q, rfl⟩
  exact ⟨simpleRepresentative d k i, .single ⟨i, q, rfl⟩, simpleRepresentative_read ..⟩

lemma wordOfCharge_mul {s r} {x y : A} (hx : WordOfCharge d k s x) (hy : WordOfCharge d k r y) :
    WordOfCharge d k (s+r) (t.compose x y) := by
  obtain ⟨u, rfl, hx⟩ := hx
  obtain ⟨v, rfl, hy⟩ := hy
  exact ⟨CuffActions.append u v, charge_append ..,
    (d.append x y).trans ((stack_like (Y := threeAnnuli) (h := .bare) P hx hy).trans (tensor_wordObject P k u v))⟩

lemma mem_additiveClosure_wordOfCharge {s} {x : A} (h : ChargeComponent d k s x) :
    AdditiveClosure (A).underlying (WordOfCharge d k s) x := by
  refine h.trans ?_
  rintro _ ⟨i, rfl, rfl⟩
  obtain ⟨u, q, ⟨r⟩⟩ := exists_wordObject P k i
  obtain ⟨y, m⟩ := d.cuff_essentiallySurjective (wordObject F k u)
  have a := (simpleRepresentative_read d k i).some.retract.trans (r.trans m.symm.some.retract)
  exact AdditiveClosure.retract (.single ⟨u, q, m⟩) (a.lift (F := α) d.cuff_fullyFaithful)

lemma chargeComponent_mul {s r} {x y : A} (hx : ChargeComponent d k s x)
    (hy : ChargeComponent d k r y) :
    ChargeComponent d k (s+r) (t.compose x y) :=
  (mem_additiveClosure_wordOfCharge d k hx).image (f := (t.compose.right y).obj) (t.compose.right y).underlying
    fun a ha =>
    (mem_additiveClosure_wordOfCharge d k hy).image (f := (t.compose.left a).obj) (t.compose.left a).underlying
      fun _ hb =>
      chargeComponent_wordOfCharge d k (wordOfCharge_mul d k ha hb)

lemma chargeComponent_neutral {s} {x y : A} (hx : Neutral d k x) (hy : ChargeComponent d k s y) :
    ChargeComponent d k s (t.compose x y) :=
  zero_add s ▸ chargeComponent_mul d k hx hy

variable {k} (D : CuffModel F P l k L)
include D

lemma chargeComponent_cantus {s r} {x y : A} (hx : ChargeComponent d k s x)
    (hy : ChargeComponent d k r y) :
    SemisimpleEdge (A).underlying x y :=
  SemisimpleEdge.additiveClosure hx hy (by
    rintro _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩
    exact SemisimpleEdge.pullFullyFaithful α.underlying d.cuff_fullyFaithful
      ((semisimpleEdge_lines D.bare i j).equiv (simpleRepresentative_read ..).some (simpleRepresentative_read ..).some))

include d in
lemma mono_unit : ScalarEnd (A).underlying (t.unit p) :=
  (ScalarEnd.mk ((rays_simpleRepresentative d D).scalar _)).of_iso (unit_isomorphic d k).some

structure DualChargedPair (d : BareRealization T F P α ε) (k : AnnularModelAt R b models .bare)
    (a : MulticurveLabel n) (x y : A) : Prop where
  cuffFactor : (A).Isomorphic x (cuffFactor d k a)
  snake : Nonempty (t.Duality x y)
  forward : WordOfCharge d k (charge (cuffWeights T a)) x
  backward : WordOfCharge d k (-charge (cuffWeights T a)) y

lemma dualChargedPair (a : MinimalLabel T) : ∃ x y, DualChargedPair d k a x y := by
  let u := cuffWord T a
  have h : ∀ j, (u j).n ≤ 1 := a.2
  obtain ⟨x, y, hx, hy, s⟩ := d.bend D u
  exact ⟨x, y,
    Isomorphic.lift (F := α) d.cuff_fullyFaithful (hx.trans ((simpleRepresentative_read ..).trans (iso_of_weights P k u h)).symm),
    s, ⟨u, rfl, hx⟩, ⟨cuffWordFlip u, charge_flip u, hy⟩⟩

variable {d} {a : MulticurveLabel n} {x y : t.hom p p}

lemma DualChargedPair.identity_ne_zero (m : DualChargedPair d k a x y) :
    (A).one x ≠ 0 := by
  intro z
  obtain ⟨e⟩ := m.cuffFactor
  exact (rays_simpleRepresentative d D).nonzero (cuffWeights T a) (by
    change (A).underlying.one _ = _
    rw [← e.inverse_laws.1, ← Morita.cohomComp_id e.val]
    change (e.val ⋄ (A).one x) ⋄ _ = _
    rw [z, map_zero, map_zero, LinearMap.zero_apply])

omit D in
lemma DualChargedPair.co_neutral (m : DualChargedPair d k a x y) :
    Neutral d k (t.compose y x) :=
  chargeComponent_wordOfCharge d k (neg_add_cancel (charge (cuffWeights T a)) ▸ wordOfCharge_mul d k
      m.backward m.forward)

omit D in
lemma DualChargedPair.wordOfCharge (m : DualChargedPair d k a x y) :
    WordOfCharge d k 0 (t.compose x y) :=
  add_neg_cancel (charge (cuffWeights T a)) ▸ wordOfCharge_mul d k m.forward m.backward

lemma DualChargedPair.regular_pair (m : DualChargedPair d k a x y) :
    RegularHom (A).underlying (t.compose y x) (t.unit p) :=
  (chargeComponent_cantus d D m.co_neutral (neutral_unit d k)).regularHom

lemma DualChargedPair.reach (m : DualChargedPair d k a x y) {z}
    (hz : ChargeComponent d k (charge (cuffWeights T a)) z) :
    AdditiveClosure (A).underlying (fun u => ∃ v, WordOfCharge d k 0 v ∧ t.compose v x = u) z := by
  obtain ⟨r⟩ := retract_coil m.snake.some (m.identity_ne_zero D) (mono_unit d D) (m.regular_pair D)
  have n : Neutral d k (t.compose z y) := by
    have h := chargeComponent_mul d k hz (chargeComponent_wordOfCharge d k m.backward)
    rw [add_neg_cancel] at h
    exact h
  exact ((mem_additiveClosure_wordOfCharge d k n).push (t.compose.right x).underlying).retract
    (r.map (t.compose.left z))

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence PageEstimates

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}
variable {M : Type} {t : Composition M} {w : LeftAction t} {p : M}
local notation "A" => t.hom p p
local notation "E" => w.module p
variable {T : ThreeEnds n} {α : t.hom p p ⥤ₕ cuffCategory H R .bare}
  {ε : w.module p ⥤ₕ unphasedPageCategory H R n}

variable (d : BareRealization T F P α ε)
  (k : AnnularModelAt R b models .bare)

abbrev cuffWeightsChargeComponent (a : MulticurveLabel n) :=
  ChargeComponent d k (charge (cuffWeights T a))

variable {d k}

lemma cuffFactor_chargeComponent {a i} (e : CuffCongruent T a i) :
    cuffWeightsChargeComponent d k a (cuffFactor d k i) :=
  AdditiveClosure.single ⟨cuffWeights T i, funext e.symm.charge, rfl⟩

lemma cuffFactor_of_simpleOfCharge (a : MulticurveLabel n) {x : A}
    (h : SimpleOfCharge d k (charge (cuffWeights T a)) x) :
    ∃ i, CuffCongruent T a i ∧ cuffFactor d k i = x := by
  obtain ⟨j, w, rfl⟩ := h
  obtain ⟨i, e, rfl⟩ := exists_matching_preimage T a j (congrFun w)
  exact ⟨i, e, rfl⟩

variable {a : MulticurveLabel n} {g : w.module p}

lemma ActionOnBlock.chargeComponent_gap (e : ActionOnBlock d k L a g)
    {x y} (hx : cuffWeightsChargeComponent d k a x) (hy : cuffWeightsChargeComponent d k a y) :
    Morita.ConeBound 1 ((w.actLeft.right g).mapCohomology (x := x) (y := y)) :=
  gap_in (w.actLeft.right g) hx (fun _ h => gap_out _ hy fun _ l => by
    obtain ⟨i, hi, rfl⟩ := cuffFactor_of_simpleOfCharge _ h
    obtain ⟨j, hj, rfl⟩ := cuffFactor_of_simpleOfCharge _ l
    exact e.gap hi hj)

variable (d) (L)

abbrev RealizesPageTop (_d : BareRealization T F P α ε) (L : PageSummands H R n)
    (i : MulticurveLabel n) (z : E) :=
  (unphasedPageCategory H R n).Isomorphic (ε.obj z) (forgetPageTop F L i)

abbrev realizesBlock (d : BareRealization T F P α ε) (L : PageSummands H R n)
    (a : MulticurveLabel n) (z : E) :=
  ∃ i, CuffCongruent T a i ∧ RealizesPageTop d L i z

variable {d L}

lemma ActionOnBlock.realizesPageTop (e : ActionOnBlock d k L a g) {x}
    (h : (A).Isomorphic x (cuffFactor d k a)) :
    RealizesPageTop d L a (w.actLeft x g) :=
  ((h.map (w.actLeft.right g)).map ε).trans (e.sends (.refl _))

lemma ActionOnBlock.realizesPageTop_zero (e : ActionOnBlock d k L 0 g) :
    RealizesPageTop d L 0 g := by
  have u : (A).Isomorphic (t.unit p) (cuffFactor d k 0) := by
    rw [cuffFactor, cuffWeights_zero]
    exact unit_isomorphic d k
  exact e.realizesPageTop u

lemma ActionOnBlock.actLeft_mem_additiveClosure (e : ActionOnBlock d k L a g)
    {x : A} (hx : cuffWeightsChargeComponent d k a x) :
    AdditiveClosure (E).underlying (realizesBlock d L a) (w.actLeft x g) :=
  hx.image (f := (w.actLeft.right g).obj) (w.actLeft.right g).underlying (fun _ h => by
    obtain ⟨i, hi, rfl⟩ := cuffFactor_of_simpleOfCharge a h
    exact .single ⟨i, hi, e.sends hi⟩)

lemma realizesPageTop_isomorphic {x y} (hx : RealizesPageTop d L a x)
    (hy : RealizesPageTop d L a y) :
    (E).Isomorphic x y :=
  Isomorphic.lift (F := ε) d.page_fullyFaithful (hx.trans hy.symm)

lemma ActionOnBlock.gap_one (e : ActionOnBlock d k L 0 g)
    {x : A} (h : Neutral d k x) :
    Morita.ConeBound 1 (representerMap w (n := t.unit p) (zeroId g) x) := by
  have f {z} (h : Neutral d k z) : cuffWeightsChargeComponent d k 0 z := by
    rw [cuffWeightsChargeComponent, cuffWeights_zero]
    exact h
  exact pulse_one w (e.chargeComponent_gap (f h) (f (neutral_unit d k)))

variable (D : CuffModel F P l k L)
include D

lemma exists_row_with_gap : ∃ z, RealizesPageTop d L 0 z ∧
    (∀ x, Neutral d k x → Morita.ConeBound 1 (representerMap w (n := t.unit p) (zeroId z) x)) :=
  let ⟨_, e⟩ := actionOnBlock d D 0
  ⟨_, e.realizesPageTop_zero, fun _ => e.gap_one⟩

lemma neutral_preserve {x z} (hz : RealizesPageTop d L a z) (hx : Neutral d k x) :
    AdditiveClosure (E).underlying (realizesBlock d L a) (w.actLeft x z) := by
  obtain ⟨g, e⟩ := actionOnBlock d D a
  have y : RealizesPageTop d L a (w.actLeft (cuffFactor d k a) g) := e.sends (.refl _)
  exact (e.actLeft_mem_additiveClosure (chargeComponent_neutral d k hx (cuffFactor_chargeComponent
          (.refl _)))).of_isomorphic
    ((realizesPageTop_isomorphic hz y).map (w.actLeft.left x))

lemma realizesPageTop_depth {z z' i j}
    (hz : RealizesPageTop d L i z) (hz' : RealizesPageTop d L j z') (ne : i ≠ j) :
    Morita.VanishesBelow ((E).homComplex z z') 1 := by
  refine Morita.VanishesBelow.of_inj ?_ (d.page_fullyFaithful z z').injective
  refine Morita.VanishesBelow.of_inj ?_ (hz.some.transportHom_bijective hz'.some).injective
  intro h l x hx
  by_contra nz
  obtain ⟨_,w|⟨_,rfl⟩⟩ := (rays_forgetPageTop D).diagonal i j _ x hx nz
  · omega
  exact ne rfl

lemma minimalLabel_apart {i j : MinimalLabel T} {z z'}
    (hz : RealizesPageTop d L i z) (hz' : RealizesPageTop d L j z') (ne : i ≠ j) :
    VanishingEdge w (Neutral d k) z z' :=
  fun _ h => depth_in (neutral_preserve D hz h) (by
    rintro y ⟨u, e, t⟩
    exact realizesPageTop_depth D t hz' (by rintro rfl; exact ne e.unique))

lemma minimalLabel_plays (i : MinimalLabel T) :
    ∃ z, RealizesPageTop d L i z ∧ ∃ x, WordOfCharge d k 0 x ∧ Stabilizes w (Neutral d k) x z := by
  obtain ⟨g, e⟩ := actionOnBlock d D i
  obtain ⟨x, y, m⟩ := dualChargedPair d D i
  exact ⟨_, e.realizesPageTop m.cuffFactor, _, m.wordOfCharge,
    stabilizes_cap w m.snake.some g (m.identity_ne_zero D) (mono_unit d D) (m.regular_pair D)
      (fun _ h =>
        let q := chargeComponent_wordOfCharge d k m.forward
        e.chargeComponent_gap (chargeComponent_neutral d k h q) q)⟩

lemma minimalLabel_rise {z} (hz : RealizesPageTop d L a z) :
    AdditiveClosure (E).underlying (fun u => ∃ x, WordOfCharge d k 0 x ∧
      ∃ i : MinimalLabel T, ∃ v, RealizesPageTop d L i v ∧ w.actLeft x v = u) z := by
  obtain ⟨i, hi⟩ := minimalLabel_exists T a
  obtain ⟨g, e⟩ := actionOnBlock d D i
  obtain ⟨x, y, m⟩ := dualChargedPair d D i
  refine AdditiveClosure.of_isomorphic ?_ (realizesPageTop_isomorphic hz (e.sends hi))
  exact (m.reach D (cuffFactor_chargeComponent hi)).image
    (f := (w.actLeft.right g).obj) (w.actLeft.right g).underlying
    (by rintro _ ⟨u, h, rfl⟩; exact .single ⟨u, h, i, _, e.realizesPageTop m.cuffFactor, rfl⟩)

lemma neutral_snakes {x} (hx : Neutral d k x) :
    AdditiveClosure (A).underlying (fun a =>
      WordOfCharge d k 0 a ∧ ∃ b, WordOfCharge d k 0 b ∧ Nonempty (t.Duality a b)) x :=
  (mem_additiveClosure_wordOfCharge d k hx).trans (by
    rintro u ⟨i, h, q⟩
    obtain ⟨a, b, f, g, n⟩ := d.bend D i
    have like : (A).Isomorphic u a := Isomorphic.lift (F := α) d.cuff_fullyFaithful (q.trans f.symm)
    exact .of_iso ⟨⟨i,h,f⟩,b,⟨_,by rw [charge_flip,h,neg_zero],g⟩,n⟩ like.some)

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence PageEstimates

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}
variable {M : Type} {t : Composition M} {w : LeftAction t} {p : M}
local notation "A" => t.hom p p
local notation "E" => w.module p
variable {T : ThreeEnds n} {α : t.hom p p ⥤ₕ cuffCategory H R .bare}
  {ε : w.module p ⥤ₕ unphasedPageCategory H R n}
variable {N : Type} {t' : Composition N} {w' : LeftAction t'} {p' : N}
local notation "A'" => t'.hom p' p'
local notation "E'" => w'.module p'
variable {α' : t'.hom p' p' ⥤ₕ cuffCategory H R .lifted} {ε' : w'.module p' ⥤ₕ pageCategory H R n}
variable {c : ModuleComparison w' w p' p}

variable (d : BareRealization T F P α ε) (D : CuffModel F P l k L)
  (C : PhaseComparison F α ε α' ε' c)

abbrev RepresentsCuffSimple (_C : PhaseComparison F α ε α' ε' c)
    (l : AnnularModelAt R b models .lifted) (x : A') :=
  ∃ i, (cuffCategory H R .lifted).Isomorphic (α'.obj x) (cuffSimple F l i)

include D

lemma representsCuffSimple_gen : (A').Generates (Subtype.val (p := RepresentsCuffSimple C l)) :=
  generates_iff.mpr fun _ =>
    (BuiltFrom.map_iff α' C.cuff_fullyFaithful).mp <|
      (D.lit.generates.builtFrom _).bind (by
        rintro _ ⟨i, rfl⟩
        obtain ⟨x, h⟩ := C.cuff_essentiallySurjective (cuffSimple F l i)
        exact (BuiltFrom.of ⟨x, ⟨⟨x, i, h⟩, rfl⟩, rfl⟩).isomorphic h)

lemma representsCuffSimple_cantus {x y} (hx : RepresentsCuffSimple C l x)
    (hy : RepresentsCuffSimple C l y) :
    SemisimpleEdge (A').underlying x y :=
  let ⟨i, h⟩ := hx; let ⟨j, g⟩ := hy
  SemisimpleEdge.pullFullyFaithful α'.underlying C.cuff_fullyFaithful
    ((semisimpleEdge_lines D.lit i j).equiv h.some g.some)

lemma representsCuffSimple_matches (x) (hx : RepresentsCuffSimple C l x) :
    ∃ y, Neutral d k y ∧ Nonempty (c.A.Matching x y) := by
  obtain ⟨i, j⟩ := hx
  obtain ⟨y, ⟨s⟩⟩ := c.A.matching x
  have u : (A).Isomorphic y (simpleRepresentative d k (tripleWeightErase i)) :=
    Isomorphic.lift (F:=α) d.cuff_fullyFaithful <| (C.forgetCuffs s).symm.trans <|
      (j.map (CuffActions.forgetPhase F)).trans <| (forgetPhase_cuffSimple P D.rowInvariance l k i).trans (simpleRepresentative_read ..).symm
  exact ⟨y, AdditiveClosure.of_iso ⟨tripleWeightErase i, charge_erase i, rfl⟩ u.some, ⟨s⟩⟩

omit D in
private lemma tripleWord_erase (z : TripleWord .bare) (h : charge (weights z) = 0) :
    ∃ u : TripleWord .lifted, tripleWordErase u = z := by
  have q (j) : (z j).weight = 0 := by rw [← charge_weights,h]; rfl
  exact ⟨fun j => ⟨(z j).toSigns, fun _ => q j⟩, rfl⟩

lemma lift_wordOfCharge {x} (hx : WordOfCharge d k 0 x) :
    ∃ y, AdditiveClosure (A').underlying (RepresentsCuffSimple C l) y ∧
      Nonempty (c.A.Matching y x) := by
  obtain ⟨z, h, j⟩ := hx
  obtain ⟨u, rfl⟩ := tripleWord_erase z h
  obtain ⟨y, p⟩ := C.cuff_essentiallySurjective (wordObject F l u)
  obtain ⟨r, ⟨s⟩⟩ := c.A.matching y
  have q : (A).Isomorphic r x :=
    Isomorphic.lift (F:=α) d.cuff_fullyFaithful <|
      (C.forgetCuffs s).symm.trans <| (p.map (CuffActions.forgetPhase F)).trans <|
        (forgetPhase_wordObject P D.rowInvariance l k u).trans j.symm
  refine ⟨y, AdditiveClosure.of_fullyFaithful α' C.cuff_fullyFaithful
      ((wordObject_mem_additiveClosure P l u).of_isomorphic p) ?_,
    ⟨c.A.post s q.some⟩⟩
  rintro _ ⟨i, _, rfl⟩
  obtain ⟨w, e⟩ := C.cuff_essentiallySurjective (cuffSimple F l i)
  exact ⟨w, .single ⟨i, e⟩, e⟩

omit D

def pageRepresentative (C : PhaseComparison F α ε α' ε' c) (L : PageSummands H R n)
    (i : MulticurveLabel n) : E' :=
  (C.page_essentiallySurjective (L.top i)).choose

lemma pageRepresentative_read (C : PhaseComparison F α ε α' ε' c) (L : PageSummands H R n)
    (i : MulticurveLabel n) :
    (pageCategory H R n).Isomorphic (ε'.obj (pageRepresentative C L i)) (L.top i) :=
  (C.page_essentiallySurjective _).choose_spec

lemma pageRepresentative_matches (L : PageSummands H R n) (i : MulticurveLabel n) :
    ∃ y, RealizesPageTop d L i y ∧ Nonempty (c.E.Matching (pageRepresentative C L i) y) := by
  obtain ⟨y, ⟨s⟩⟩ := c.E.matching (pageRepresentative C L i)
  exact ⟨y, (C.forgetPage s).symm.trans ((pageRepresentative_read ..).map
        (PageResolution.forgetPhase F n)), ⟨s⟩⟩

lemma realizesPageTop_ties {i z} (hz : RealizesPageTop d L i z) :
    Nonempty (c.E.Matching (pageRepresentative C L i) z) := by
  obtain ⟨y, hy, ⟨s⟩⟩ := pageRepresentative_matches d C L i
  exact ⟨c.E.post s (realizesPageTop_isomorphic hy hz).some⟩

include D

lemma pageRepresentative_neutral {x y} (s : c.A.Matching x y) (h : Neutral d k y)
    (i : MulticurveLabel n) :
    AdditiveClosure (E').underlying (Set.range (pageRepresentative C L))
      (w'.actLeft x (pageRepresentative C L i)) := by
  obtain ⟨z, hz, ⟨q⟩⟩ := pageRepresentative_matches d C L i
  exact c.E.pulls (c.ActLeft.pairLift s q) (neutral_preserve D hz h) (by
    rintro u ⟨j, _, p⟩
    exact ⟨_, .single ⟨j, rfl⟩, realizesPageTop_ties d C p⟩)

include d

lemma pageRepresentative_plays (i : MinimalLabel T) :
    ∃ x, AdditiveClosure (A').underlying (RepresentsCuffSimple C l) x ∧
      Stabilizes w' (RepresentsCuffSimple C l) x (pageRepresentative C L i) := by
  obtain ⟨z, hz, y, hy, v⟩ := minimalLabel_plays (d := d) D i
  obtain ⟨x, hx, ⟨s⟩⟩ := lift_wordOfCharge d D C hy
  exact ⟨x, hx, c.pulls_stabilizes s (realizesPageTop_ties d C hz).some v
      (representsCuffSimple_matches d D C)⟩

lemma pageRepresentative_apart (i j : MinimalLabel T) (ne : i ≠ j) :
    VanishingEdge w' (RepresentsCuffSimple C l) (pageRepresentative C L i)
      (pageRepresentative C L j) := by
  obtain ⟨u, hu, ⟨s⟩⟩ := pageRepresentative_matches d C L i
  obtain ⟨v, hv, ⟨r⟩⟩ := pageRepresentative_matches d C L j
  intro x hx
  obtain ⟨y, hy, ⟨q⟩⟩ := representsCuffSimple_matches d D C x hx
  exact Morita.VanishesBelow.of_inj (minimalLabel_apart D hu hv ne y hy)
    (c.E.bij (c.ActLeft.pairLift q s) r).injective

lemma pageRepresentative_one (x) (hx : RepresentsCuffSimple C l x) :
    FactorsThrough w' (t'.unit p') (zeroId (pageRepresentative C L 0)) x := by
  obtain ⟨z, hz, k⟩ := exists_row_with_gap (d := d) D
  obtain ⟨y, hy, ⟨s⟩⟩ := representsCuffSimple_matches d D C x hx
  exact factorsThrough_of_gap _ (c.pulls_one s (realizesPageTop_ties d C hz).some (k y hy))

lemma pageRepresentative_rise (i : MulticurveLabel n) :
    AdditiveClosure (E').underlying (fun z => ∃ x, ∃ j : MinimalLabel T,
      AdditiveClosure (A').underlying (RepresentsCuffSimple C l) x ∧ w'.actLeft x (pageRepresentative C L j) = z)
      (pageRepresentative C L i) := by
  obtain ⟨z, hz, ⟨s⟩⟩ := pageRepresentative_matches d C L i
  refine c.E.pulls s (minimalLabel_rise D hz) ?_
  rintro _ ⟨y, hy, j, v, hv, rfl⟩
  obtain ⟨x, hx, ⟨q⟩⟩ := lift_wordOfCharge d D C hy
  exact ⟨_, .single ⟨x, j, hx, rfl⟩, ⟨c.ActLeft.pairLift q (realizesPageTop_ties d C hv).some⟩⟩

omit d D

abbrev PageRepresentatives (T : ThreeEnds n) (C : PhaseComparison F α ε α' ε' c)
    (L : PageSummands H R n) :=
  fun z => ∃ i : MinimalLabel T, pageRepresentative C L i = z

def generators (d : BareRealization T F P α ε) (D : CuffModel F P l k L)
    (C : PhaseComparison F α ε α' ε' c) :
    SimpleBlocks w' (RepresentsCuffSimple C l) (PageRepresentatives T C L) where
  BlockIndex := MinimalLabel T
  generator i := pageRepresentative C L i
  simple i := ⟨i, rfl⟩
  generate := by
    rintro _ ⟨i, rfl⟩
    exact pageRepresentative_rise d D C i
  coeff := by
    rintro _ j ⟨i, rfl⟩
    by_cases e : i = j
    · subst i
      obtain ⟨x, h, σ, _, g⟩ := pageRepresentative_plays d D C j
      exact .inr ⟨x, h, σ, g⟩
    exact .inl (pageRepresentative_apart d D C i j e)
  orthogonalBlocks := pageRepresentative_apart d D C

  separable i := by
    obtain ⟨x, h, σ, v, g⟩ := pageRepresentative_plays d D C i
    exact ⟨x, h, σ, v, fun y hy => factorsThrough_of_gap _ (g y hy)⟩
  vacuumBlock := emptyLabel T
  vacuumFactors := pageRepresentative_one d D C

variable (g : MulticurveLabel n → w'.module p')
  (g_read : ∀ i, (pageCategory H R n).Isomorphic (ε'.obj (g i)) (generator H R i))
include g_read

lemma copies_split (L : PageSummands H R n) (i : MulticurveLabel n) :
    ∃ (r : ℕ) (j : Fin r → MulticurveLabel n), (∀ t, (j t).Below i) ∧
      Nonempty ((E').Biproduct (pageRepresentative C L ∘ j) (g i)) := by
  obtain ⟨r, j, e, ⟨a⟩⟩ := L.split i
  exact ⟨r, j, e, ⟨pullBiproduct ε' C.page_fullyFaithful (a.transport
    (fun t => (pageRepresentative_read C L (j t)).symm.some)
      (g_read i).symm.some)⟩⟩

lemma copies_mem_additiveClosure (L : PageSummands H R n) (i : MulticurveLabel n) :
    AdditiveClosure (E').underlying (Set.range (pageRepresentative C L)) (g i) :=
  let ⟨_, j, _, ⟨a⟩⟩ := copies_split C g g_read L i
  AdditiveClosure.of_bip (fun t => ⟨j t, rfl⟩) a

lemma pageRepresentative_mem_additiveClosure {i} {U : E' → Prop} (h : U (g i)) :
    AdditiveClosure (E').underlying U (pageRepresentative C L i) :=
  AdditiveClosure.retract (.single h)
    ((((pageRepresentative_read C L i).some.retract.trans (L.base.simple_retract i).some).trans
      (g_read i).symm.some.retract).lift (F := ε') C.page_fullyFaithful)

include d D C

lemma copies_action {x y} (s : c.A.Matching x y) (h : Neutral d k y)
    (i : MulticurveLabel n) :
    AdditiveClosure (E').underlying (Set.range g) (w'.actLeft x (g i)) :=
  (copies_mem_additiveClosure C g g_read L i).image (f := (w'.actLeft.left x).obj)
    (w'.actLeft.left x).underlying (by
      rintro _ ⟨j, rfl⟩
      exact (pageRepresentative_neutral d D C s h j).trans (by
        rintro _ ⟨u, rfl⟩
        exact pageRepresentative_mem_additiveClosure C g g_read ⟨u, rfl⟩))

lemma representsCuffSimple_lithe (x) (hx : RepresentsCuffSimple C l x) :
    AdditiveClosure (A').underlying (HasDual w' g) x := by
  obtain ⟨y, hy, ⟨s⟩⟩ := representsCuffSimple_matches d D C x hx
  refine c.A.pulls s (neutral_snakes D hy) ?_
  rintro u ⟨hu, v, hv, ⟨n⟩⟩
  obtain ⟨a, _, ⟨q⟩⟩ := lift_wordOfCharge d D C hu
  obtain ⟨b, _, ⟨r⟩⟩ := lift_wordOfCharge d D C hv
  exact ⟨a, .single ⟨b, c.pulls_duality q r n,
    copies_action d D C g g_read r (chargeComponent_wordOfCharge d k hv)⟩, ⟨q⟩⟩

theorem eastFit : HasEastBlocks w' g 0 :=
  ⟨_, _, generators d D C, {
    generates := representsCuffSimple_gen D C
    actingEdge := fun _ _ => representsCuffSimple_cantus D C
    duals := representsCuffSimple_lithe d D C g g_read
    generators := by
      change ∀ i : MinimalLabel T, AdditiveClosure _ _ (pageRepresentative C L i)
      intro i
      apply pageRepresentative_mem_additiveClosure C g g_read
      obtain ⟨_, j, e, a⟩ := copies_split C g g_read L i
      exact ⟨⟨_, inferInstance, _, fun t => ⟨⟨j t, i.2.rests (e t)⟩, rfl⟩, a⟩, i.val, rfl⟩
    generatedByAction := fun i => (copies_mem_additiveClosure C g g_read L i).trans (by
      rintro _ ⟨j, rfl⟩; exact pageRepresentative_rise d D C j)
    vac := Isomorphic.lift (F:=ε') C.page_fullyFaithful <| (g_read 0).trans
      (((pageRepresentative_read C L 0).trans L.base.vacuum).symm)
  }⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere
