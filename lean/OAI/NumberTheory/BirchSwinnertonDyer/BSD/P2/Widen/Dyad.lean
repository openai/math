module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Candidate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Compact
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Projective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Projective descent for dry twists, and coefficient prolongation

First, echo reflection and descent: already at the dry-twist stage,
the wide VP diagram satisfies the frame axioms in all realizations,
including guard incidence. Thus in particular the hypotheses needed
for the full bar-extension argument do hold.

Then prolongation over a coefficient epimorphism. We give the details
for cellular extensions of pairs and their cokernels so that we work
with actual short exact sequences of diagrams of complexes.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Dry Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P]

open GreenDiagram

lemma flat_iff [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P] [HasOrdinary P]
    [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι} {B : Type*} [Category* B]
    [Abelian B] {F : w.Near ⥤ B} [F.Additive] {X : ChDiagram w.flats B}
    : Flat w F X ↔ Calculates (w.base ⋙ w.Q ⋙ F) X :=
  ⟨fun h => ⟨⟨fun _ d => Thin.iff.mp (h.thin (wide_iff.mp d)), ⟨h.iso.some.symm⟩⟩,h.cr⟩,
   fun k => ⟨k.cr,fun d => Thin.iff.mpr (k.conc _ (wide_iff.mpr d)),⟨k.iso.some.symm⟩⟩⟩

namespace Port

lemma dry_hits [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P] [HasOrdinary P]
    [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι) (atlas : Atlas w.poles)
    {a b g : Cut w.flats} (h : w.dryRule a b g)
    (x : ι) (j : J) :
    ∀ᶠ D in (atlas.rays I w.dry).high, Hits (w.base ⋙ w.sense x j) a b g D := by
  rw [RayData.eventually_high]
  intro D c
  obtain ⟨t,inc⟩ := h.2 x j ((liftTwist D).eval x).seam
  have ht := (RayData.eventually_high _).mp
    (atlas.wideWith_high (S := w.dry) (fun _ => Ctrl.const w.u t)) D c
  filter_upwards [ht] with v hv
  let E := D + (atlas.rays I w.dry).bump c v
  have seam : ((liftTwist E).eval x).seam = ((liftTwist D).eval x).seam := by
    refine SeamTuple.ext (funext fun k => funext fun l => ?_)
    change (E.seam k l).val.val x = (D.seam k l).val.val x
    simp [E]
  have high (i : I) : t ≤ ((liftTwist E).eval x).width i := by
    rw [width_eval,liftTwist_width]
    exact hv.le_width i x
  intro d da db dg
  have G {D : w.flats} (d : D.WideWith 0) :=
    (Dry.green (wide_iff.mp d)).eval x
  exact inc _ seam high (G d) (G da) (G db) (G dg)

end Port

variable [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}
variable {B : Type*} [Category* B] [Abelian B]
variable {F : w.Near ⥤ B} [F.Additive] {X : ChDiagram w.flats B}

namespace Port
variable (w)

private lemma squares' (V : GreenDiagram I w.poles w.seams B) (h : V.Binary)
    {a b c d : w.twists} (ha : a.Green) (hb : b.Green) (hc : c.Green) (hd : d.Green)
    (i : I) (p q : Cut w.poles) (s : apart p.val q.val)
    (ab : a + unary i p.val = b) (ac : a + unary i q.val = c) (bd : b + unary i q.val = d)
    (l : a ≤ b) (m : a ≤ c) (n : b ≤ d) (o : c ≤ d) :
    IsPullback (V.inc ha hb l) (V.inc ha hc m) (V.inc hb hd n) (V.inc hc hd o) ∧
    IsPushout (V.inc ha hb l) (V.inc ha hc m) (V.inc hb hd n) (V.inc hc hd o) := by
  have e : c = d - unary i p.val := by rw [← bd, ← ab, ← ac]; abel
  replace ab := eq_sub_of_add_eq ab
  clear ac
  subst a c
  let X := h.slice hb i p (by simpa using ha.nn i)
  let Y := h.slice hd i p (by simpa using hc.nn i)
  have := X.iso_off Y h n q s bd.symm
  exact ⟨X.pull Y n inferInstance, X.push Y n this⟩

lemma squares (T : w.Cat ⥤ B) [T.Additive] : CRSquares (w.base ⋙ T) := by
  intro i p q s a b c d ab ac bd l m n o
  have fit (x : w.fields) : (liftTwist x.val).Green := Dry.green (wide_iff.mp x.prop)
  exact w.squares' _ (Binary.post w.binary T) (fit a) (fit b) (fit c) (fit d) i p q s
    (Flat.lift_e ab) (Flat.lift_e ac) (Flat.lift_e bd) l.le m.le n.le o.le

lemma minimal_near :
    IsProjectiveFrame 0 0 ⊥ (w.base ⋙ w.Q) := by
  obtain ⟨X,h⟩ := (w.squares (w.Q ⋙ reps w.Near)).exists_calculates
  exact h.isProjectiveFrame (flat_iff.mpr h).frame

lemma minimal_echo :
    IsProjectiveFrame 0 0 ⊥ (w.base ⋙ w.echo) :=
  w.bump.minimal_near.precomp_zero w.bumpDry
    (fun _ _ h _ => h _) (fun _ _ _ h => h)

open scoped Cut

lemma minimal :
    IsProjectiveFrame 0 0 ⊥ w.base :=
  w.minimal_echo.of_map w.echo (.of_gInv w.reflects)

lemma dry_test {a b g : Cut w.flats} (h : w.dryRule a b g)
    (x : ι) (j : J) :
    ∃ X, Calculates (w.base ⋙ w.scan x j) X ∧ IsGuard X [a,b] g := by
  let atlas := Classical.arbitrary (Atlas w.poles)
  obtain ⟨X,u,v⟩ := w.minimal.realize (w.scan x j)
  refine ⟨X,v,(guard_iff_hits (V := w.base ⋙ w.sense x j) (FMAb (C j))
    v.toOutputs (v.sound atlas) (u.contact h.1).ge
    (atlas.wideWith_high 0)).mpr (w.dry_hits atlas h x j)⟩

lemma dryFrame : IsProjectiveFrame 0 0 w.dryRule w.base := by
  obtain ⟨U,u,v⟩ := w.minimal.exists_calculates
  refine v.isProjectiveFrame {u with pair := fun h => u.contact h.1, guard := ?_}
  intro a b g h
  exact v.test_guard (u.contact h.1).ge (fun k : ι × J => w.scan k.1 k.2)
    (fun _ _ _ z => w.scan_zero (fun x j => z (x,j)))
    (fun k => w.dry_test h k.1 k.2)

variable {w}

lemma candidate {X : ChDiagram w.twists B}
    (h : Calculates (w.base ⋙ w.Q ⋙ F) (w.res X))
    (c : Cellular Twist.Null X) : Candidate w F X :=
  ⟨flat_iff.mpr h, c, w.dryFrame.frame_realize _ h⟩

lemma start [HasColimitsOfSize.{0,0} B] [HasExactColimitsOfShape (Cut w.widths) B]
    [EnoughProjectives B] (F : w.Near ⥤ B) [F.Additive] :
    ∃ X, Calculates (w.base ⋙ w.Q ⋙ F) (w.res X) ∧ Cellular Twist.Null X := by
  obtain ⟨Y,u,h⟩ := w.dryFrame.realize (w.Q ⋙ F)
  obtain ⟨X,c,r⟩ := exists_cellular (P := Twist.Null) w.slope.functor liftTwist_null Y _ u.toInertia.le
  exact ⟨X,h.rel r.symm,c⟩

end Port
end Widen

namespace Widen

open Functor PairCat _root_.HomologicalComplex HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]

section
variable {E : Type*} [Category* E]

abbrev pair {V W : E ⥤ C} (f : V ⟶ W) : E ⥤ PairCat C :=
  (ComposableArrows.mk₁ f).flip

lemma pair_additive [Preadditive E] {V W : E ⥤ C}
    [V.Additive] [W.Additive] (f : V ⟶ W) : (pair f).Additive where
  map_add := by
    intro _ _ u v
    refine NatTrans.ext (funext fun i => ?_)
    fin_cases i
    · exact V.map_add
    · exact W.map_add

lemma mono_additive [Preadditive E] {V W : E ⥤ C}
    [W.Additive] (f : V ⟶ W) [Mono f] : V.Additive where
  map_add := by
    intro _ Y u v
    rw [← cancel_mono (f.app Y), add_comp,f.naturality,f.naturality,f.naturality,
      W.map_add,comp_add]

end

section
variable {X Y Z : CochainComplex C ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma inZero_after (e : IsSES f g) (hx : InZero X) (hy : InZero Y)
    (m : Mono (homologyMap f 0)) :
    IsSES (homologyMap f 0) (homologyMap g 0) ∧ InZero Z := by
  rw [inZero_iff] at hx hy ⊢
  refine ⟨⟨e.exact₂ _,m,(e.exact₃ 0).epi_iff.mpr ((hx _ (by decide)).eq_of_tgt _ _)⟩,?_⟩
  intro i hi
  have : Mono (e.δ i) := (e.exact₃ i).mono_iff.mpr ((hy i hi).eq_of_src _ _)
  have : Mono (homologyMap f (i+1)) := by
    by_cases h : i+1 = 0
    · rwa [h]
    · exact (hx _ h).mono _
  have z := (e.exact₁ i).mono_iff.mp this
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (e.δ i), id_comp,zero_comp,z]

lemma coIso {A A' B B' U V : C} {a : A ⟶ B} {b : B ⟶ U} {a' : A' ⟶ B'} {b' : B' ⟶ V}
    (h : IsSES a b) (k : IsSES a' b') (d : A ≅ A') (e : B ≅ B') (comm : d.hom ≫ a' = a ≫ e.hom) :
    ∃ g : U ≅ V, e.hom ≫ b' = b ≫ g.hom := by
  have l : a ≫ e.hom ≫ b' = 0 := by rw [← assoc,← comm,assoc,k.zero,comp_zero]
  have r : a' ≫ e.inv ≫ b = 0 := by
    rw [← cancel_epi d.hom,← assoc,comm,assoc,Iso.hom_inv_id_assoc,h.zero,comp_zero]
  have := h.epi
  have := k.epi
  refine ⟨⟨h.desc _ l,k.desc _ r,?_,?_⟩,(h.g_desc _ _).symm⟩
  · rw [← cancel_epi b,h.g_desc_assoc,assoc,k.g_desc,Iso.hom_inv_id_assoc,comp_id]
  · rw [← cancel_epi b',k.g_desc_assoc,assoc,h.g_desc,Iso.inv_hom_id_assoc,comp_id]
end

variable {I P S : Type} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {hi : I → W}
variable {U V Z : WideTwist P S hi ⥤ C}
variable {A B R : ChDiagram (Twist I P S) C}

variable (hi) in
abbrev zeroWide {A B : ChDiagram (Twist I P S) C}
    (f : A ⟶ B) : H0wide hi A ⟶ H0wide hi B :=
  whiskerLeft _ (whiskerRight f _)

lemma pair_iso {J : WideTwist P S hi ⥤ PairCat C} {X : ChDiagram (Twist I P S) (PairCat C)}
    (c : Calculates J X) :
    ∃ (d : J ⋙ atPt 0 ≅ H0wide hi (endPt X 0)) (e : J ⋙ atPt 1 ≅ H0wide hi (endPt X 1)),
      d.hom ≫ zeroWide hi (arrow X) = whiskerLeft J step ≫ e.hom := by
  let z := c.iso.some.symm
  let i (n : Fin 2) := isoWhiskerRight z (atPt n) ≪≫
    isoWhiskerLeft (includePred (Twist.WideWith hi)) (cohomPost (atPt n) X 0).symm
  refine ⟨i 0,i 1,NatTrans.ext (funext (fun t => ?_))⟩
  let K := (X.obj t.val).sc 0
  let f : _ ⟶ K.homology := z.hom.app t
  change ((atPt 0).map f ≫ (K.mapHomologyIso (atPt 0)).inv) ≫ ShortComplex.homologyMap (K.mapNatTrans step) =
    step.app (J.obj t) ≫ (atPt 1).map f ≫ (K.mapHomologyIso (atPt 1)).inv
  rw [assoc,ShortComplex.homologyMap_mapNatTrans,Iso.inv_hom_id_assoc]
  exact step.naturality_assoc f _

lemma after {f : A ⟶ B} {g : B ⟶ R} {a : U ⟶ V} {b : V ⟶ Z}
    (h : IsSES f g) (u : Calculates U A) (v : Calculates V B) (s : IsSES a b)
    (d : U ≅ H0wide hi A) (e : V ≅ H0wide hi B)
    (sq : d.hom ≫ zeroWide hi f = a ≫ e.hom) :
    Calculates Z R ∧ ∃ i : Z ≅ H0wide hi R, e.hom ≫ zeroWide hi g = b ≫ i.hom := by
  have := s.mono
  have : Mono (zeroWide hi f) := by
    rw [← d.inv_hom_id_assoc (zeroWide hi f),sq]
    infer_instance
  have atD (D : WideTwist P S hi) :=
    inZero_after (h.app D.val) (u.conc _ D.prop) (v.conc _ D.prop)
      ((NatTrans.mono_iff_mono_app (zeroWide hi f)).mp this D)
  have hs : IsSES (zeroWide hi f) (zeroWide hi g) :=
    .of_app fun D => (atD D).1
  obtain ⟨i,ih⟩ := coIso s hs d e sq
  refine ⟨⟨⟨fun D hd => (atD ⟨D,hd⟩).2,⟨i.symm⟩⟩,?_⟩,i,ih⟩
  intro j p q w D
  exact ((h.map (slot [unaryCut j p, unaryCut j q])).app D).les.acyclic₃
    (v.cr j w D) (u.cr j w D)

end Widen

namespace Widen
open Functor PairCat _root_.HomologicalComplex HomologicalComplex
open Log

-- uniform hypotheses on widening fields

universe u
open Dry Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}

open scoped Cut
variable {F G H : w.Near ⥤ AddCommGrpCat.{u}}
variable {X Y Z : ChDiagram w.twists AddCommGrpCat.{u}}

namespace Port

/-- Read a green twist as wide field. -/
def undry (w : Port S I ι) :
    GreenTwist I w.poles w.seams ⥤ w.fields :=
  Monotone.functor (f := fun D => w.field (D := ofNull D.property.null) D.property.nn)
    (fun _ _ h => h)

abbrev coeff (F : w.Near ⥤ AddCommGrpCat.{u}) := w.base ⋙ w.Q ⋙ F

abbrev extend (f : F ⟶ G) : coeff F ⟶ coeff G :=
  whiskerLeft (w.base ⋙ w.Q) f

abbrev shows (F : w.Near ⥤ AddCommGrpCat.{u}) (Y : ChDiagram w.twists AddCommGrpCat.{u}) :=
  coeff F ≅ H0wide 0 (w.res Y)

lemma covered [F.Additive] [G.Additive] [H.Additive]
    (f : G ⟶ H) (hx : Candidate w F X) (hy : Candidate w G Y) (hz : Candidate w H Z)
    {i : X ⟶ Y} {p : Y ⟶ Z} (s : IsSES i p) (d : shows G Y) (e : shows H Z)
    (sq : d.hom ≫ zeroWide 0 (whiskerLeft w.slope.functor p) = extend f ≫ e.hom) :
    Nonempty (Prolong.Over (whiskerLeft w.Q f)) := by
  refine ⟨⟨⟨Y,hy.frame,isoWhiskerLeft w.undry d⟩,⟨Z,hz.frame,isoWhiskerLeft w.undry e⟩,
    whiskerRight p (homologyFunctor _ _ 0), ?_, ?_⟩⟩
  · intro D hD
    apply ((s.app D).exact₃ 0).epi_iff.mpr
    exact (((inZero_iff _).mp (hx.frame.toInertia.inZero hD)) _ (by decide)).eq_of_tgt _ _
  · intro D hD
    exact NatTrans.congr_app sq (w.undry.obj ⟨D,hD⟩)

lemma lift_cover [F.Additive] [G.Additive] [H.Additive]
    {a : F ⟶ G} {f : G ⟶ H} (h : IsSES a f)
    {D : ChDiagram w.twists (PairCat AddCommGrpCat.{u})}
    (c : Calculates (w.base ⋙ w.Q ⋙ pair a) (w.res D)) (r : Cellular Twist.Null D)
    {p : endPt D 1 ⟶ Z} (s : IsSES (arrow D) p) :
    Nonempty (Prolong.Over (whiskerLeft w.Q f)) := by
  have cx : Calculates (coeff F) (w.res (endPt D 0)) := c.post (atPt 0)
  have cy : Calculates (coeff G) (w.res (endPt D 1)) := c.post (atPt 1)
  have m := candidate cx (endPt_cellular r 0)
  have n := candidate cy (endPt_cellular r 1)
  have sr : IsSES (whiskerLeft w.slope.functor (arrow D)) (whiskerLeft w.slope.functor p) :=
    IsSES.of_app (fun d => s.app _)
  have h' : IsSES (extend a) (extend f) := IsSES.of_app (fun d => h.app _)
  obtain ⟨d,e,sq⟩ := pair_iso c
  obtain ⟨cz,g,z⟩ := after sr cx cy h' d e sq
  exact covered f m n (candidate cz (right_cellular r s)) s e g z

private lemma ab_enough : EnoughProjectives (PairCat AddCommGrpCat.{u}) := by
  have := (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.enoughProjectives_iff.mp inferInstance
  exact diagram_has_enough _ _

lemma ses_cover [F.Additive] [G.Additive] [H.Additive] {a : F ⟶ G} {f : G ⟶ H}
    (h : IsSES a f) : Nonempty (Prolong.Over (whiskerLeft w.Q f)) := by
  have := ab_enough.{u}
  have := pair_additive a
  obtain ⟨D,c,r⟩ := start (pair a)
  have := mono r
  exact lift_cover h c r (IsSES.cokernel _)

variable (w) in
lemma prolongs_impl : Prolongs.{u} w w.Q := by
  intro G H _ _ f hf
  have := (NatTrans.epi_iff_epi_app f).mpr hf
  have := mono_additive (kernel.ι f)
  exact ses_cover (IsSES.kernel f)

end Port
end Widen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
