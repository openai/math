module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.List
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Forecast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.MapExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Compatible.Compatible

/-!
# Tints, or length readings

Compact precision via the d=3 crop and a canonical roof.
Lengths directly on all vertices after reconstruction (d=2 or d=3),
in particular on the reconstructed triangle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open BSD.Common BSD.SharedCat Replay Engine Cascade Layers BSDSpec.Laurent.Layers Unwire
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {J : Type*} [Category.{0} J]
  {D : Type 1} [LargeCategory D] [Abelian D]

section
/-- Cohomology after F corresponds to recipe cohomology:
including arrows and all boundary maps. -/
structure Hue {C : Type*} [Category* C] [Abelian C]
    (F : C ⥤ D) (X : ChDiagram J C) (Y : ChDiagram J D) where
  atH (i : ℤ) (x : J) : F.obj ((X.obj x).homology i) ≅ (Y.obj x).homology i
  natural (i : ℤ) {x y : J} (f : x ⟶ y) :
    F.map (homologyMap (X.map f) i) ≫ (atH i y).hom = (atH i x).hom ≫ homologyMap (Y.map f) i
  valid {x y : J} (q : Panel J x y) (h : q.SES X) :
    ((archive Y).boundary q).Valid
  agrees (i : ℤ) {x y : J} (q : Panel J x y) (h : q.SES X) :
    F.map (h.2.δ i) ≫ (atH (i+1) x).hom =
      (atH i y).hom ≫ (hDelta D i).decode ((archive Y).boundary q) (valid q h)

namespace Hue

omit [Abelian D] in
private lemma cancelLegs {A A' B B' C C' : D}
    (u : C ≅ A) (v : C ≅ B) (u' : C' ≅ A') (v' : C' ≅ B')
    {a : A ⟶ A'} {b : B ⟶ B'} (c : C ⟶ C')
    (h : c ≫ u'.hom = u.hom ≫ a)
    (k : c ≫ v'.hom = v.hom ≫ b) :
    a ≫ (u'.symm ≪≫ v').hom = (u.symm ≪≫ v).hom ≫ b := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← cancel_epi u.hom, ← Category.assoc u.hom a, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact k

variable {A B P : ChDiagram J D}

section
variable (u : P ⟶ A) (hu : ∀ x, QuasiIso (u.app x))

include hu

def leg (i x) : (P.obj x).homology i ≅ (A.obj x).homology i :=
  letI := hu x; asIso (homologyMap (u.app x) i)

private lemma leg_arrow (i) {x y} (f : x ⟶ y) :
    homologyMap (P.map f) i ≫ (leg u hu i y).hom =
      (leg u hu i x).hom ≫ homologyMap (A.map f) i :=
  homologyMap_square (u.naturality f) _

private abbrev fine (A : ChDiagram J D) {x y} (q : Panel J x y) :=
  ((archive A).boundary q).Valid

private lemma leg_valid {x y} (q : Panel J x y) : fine P q ↔ fine A q :=
  (q.roof_rel u hu (𝟙 _)).valid

private abbrev spin (i : ℤ) {x y} {q : Panel J x y} (h : fine A q) :
    (A.obj y).homology i ⟶ (A.obj x).homology (i+1) :=
  (hDelta D i).decode _ h

private lemma leg_spin (i) {x y} {q : Panel J x y} (h : fine P q) (k : fine A q) :
    spin i h ≫ (leg u hu (i+1) x).hom = (leg u hu i y).hom ≫ spin i k :=
  (hDelta D i).decode_rel h k (q.roof_rel u hu (𝟙 _))

end

variable {C : Type*} [Category* C] [Abelian C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X : ChDiagram J C}

private lemma panel {x y} {q : Panel J x y} (h : q.SES X) :
    q.SES (X ⋙ F.mapHomologicalComplex _) :=
  ⟨(F.mapHomologicalComplex _).map_isZero h.1, h.2.mapComplex F⟩

/-- Cohomological correspondence via a specific peak of QEs. -/
def peak (u : P ⟶ X ⋙ F.mapHomologicalComplex _) (hu : ∀ x, QuasiIso (u.app x))
    (v : P ⟶ B) (hv : ∀ x, QuasiIso (v.app x)) :
    Hue F X B where
  atH i x := ((X.obj x).mapHomologyIso F i).symm ≪≫ (leg u hu i x).symm ≪≫ leg v hv i x
  natural i x y f := by
    rw [Iso.trans_hom, Iso.trans_hom ((X.obj x).mapHomologyIso F i).symm, Category.assoc]
    erw [← cancelLegs _ _ _ _ _ (leg_arrow u hu i f) (leg_arrow v hv i f)]
    exact mapHomologyIso_inv_naturality_assoc ..
  valid q h := by
    exact (leg_valid v hv q).mp ((leg_valid u hu q).mpr (archive_boundary_valid _ _ (panel F h)))
  agrees i x y q h := by
    have h₁ := archive_boundary_valid _ _ (panel F h)
    have h₂ := (leg_valid u hu q).mpr h₁
    have h₃ := (leg_valid v hv q).mp h₂
    have z := cancelLegs _ _ _ _ _ (leg_spin u hu i h₂ h₁) (leg_spin v hv i h₂ h₃)
    unfold spin at z
    erw [(hDelta D i).decode_boundary _ _ (panel F h)] at z
    rw [Iso.trans_hom, Iso.trans_hom ((X.obj y).mapHomologyIso F i).symm, Category.assoc]
    erw [← z]
    exact h.2.map_δ'_assoc F i _ rfl _

end Hue

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {r : Ref K} {R : Type} [CommRing R]

lemma exists_zero {C : Type*} [Category* C] [Preadditive C] (X : Bd C) :
    ∃ Z : Bd C, IsZero Z := by
  obtain ⟨a,b,h⟩ := exists_scope X
  have z := h (a-1) (.inl (by omega))
  refine ⟨⟨{
    X := fun _ => X.obj.X (a-1)
    d := fun _ _ => 0
    shape := fun _ _ _ => rfl
    d_comp_d' := fun _ _ _ _ _ => zero_comp ..
  }, a, a, (isStrictlyGE_iff _ _).mpr (fun _ _ => z),
      (isStrictlyLE_iff _ _).mpr (fun _ _ => z)⟩,
    (IsZero.iff_id_eq_zero _).mpr (ObjectProperty.hom_ext _
      (HomologicalComplex.hom_ext _ _ fun _ => z.eq_of_src ..))⟩

variable {X Y Z : FiniteBd K S R} {f : X ⟶ Y} {g : Y ⟶ Z}

def panel (h : FinSES f g) : Panel _ X Z where
  B := Y
  Z := (exists_zero X).choose
  i := f
  p := g
  l := 0
  b := 0
  w := by
    rw [zero_comp]
    exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
      ObjectProperty.hom_ext _ (h.strict i).zero)

lemma ses_panel (r : Ref K) (h : FinSES f g) :
    (panel h).SES (runFin (compact S R r)) :=
  ⟨(runFin (compact S R r)).map_isZero (exists_zero X).choose_spec,
    (compact_firm S R r).runFin h⟩

/-- Section-model connecting morphism, via decoded panel. No SES on
the model complexes required. -/
def next (Dgm : ChDiagram (FiniteBd K S R) D) (h : FinSES f g) (i : ℤ) :
    (Dgm.obj Z).homology i ⟶ (Dgm.obj X).homology (i+1) := by
  classical
  exact if v : ((archive Dgm).boundary (panel h)).Valid then
    (hDelta D i).decode _ v else 0

abbrev CompactHue (W : Modules ℤ ⥤ D) (r : Ref K)
    (Dgm : ChDiagram (FiniteBd K S R) D) :=
  Hue (forgetAb R ⋙ W) (runFin (compact S R r)) Dgm

section
variable {W' : Modules ℤ ⥤ D}

lemma compact_δ {Dgm : ChDiagram (FiniteBd K S R) D} (u : CompactHue W' r Dgm)
    (h : FinSES f g) (i : ℤ) :
    (forgetAb R ⋙ W').map (((compact_firm S R r).runFin h).δ i) ≫ (u.atH (i+1) X).hom =
      (u.atH i Z).hom ≫ next Dgm h i := by
  rw [next, dite_eq_left (u.valid _ (ses_panel r h))]
  exact u.agrees i _ (ses_panel r h)

end

/-! ## The compact roof -/

namespace Letter

open Opposite
attribute [local instance] Abelian.hasFiniteBiproducts

private lemma twoSquares {A B C X Y Z : CochainComplex D ℤ}
    {l : B ⟶ A} {r : B ⟶ C} {u : Y ⟶ X} {v : Y ⟶ Z}
    {a : A ⟶ X} {b : B ⟶ Y} {c : C ⟶ Z}
    (h : b ≫ u = l ≫ a)
    (k : b ≫ v = r ≫ c)
    (ha : QuasiIso a) (hc : QuasiIso c) (hu : QuasiIso u) (hv : QuasiIso v) (hr : QuasiIso r) :
    QuasiIso l := by
  have : QuasiIso b := by rw [← quasiIso_iff_comp_right b v, k]; infer_instance
  rw [← quasiIso_iff_comp_right l a, ← h]
  infer_instance

variable {W : Modules ℤ ⥤ D} [W.Additive]
  {t : Almanac S r}
  {pg : Side (eRes S r) D} {e : Route (art S r W) pg}
  (s : Stage t (eRack S r) e 3)

abbrev here : (Arms K S)ᵒᵖ := op .star

lemma source_quasi (x) : QuasiIso ((s.cut.src.inc.app here).app x) := by
  let n := op (t.lease 0)
  have l := NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app s.left n) here) x
  have r := NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app s.right n) here) x
  simp only [NatTrans.comp_app] at l r
  have := s.plain rfl
  exact twoSquares l r (s.fromArtQE ..) (by infer_instance)
    (s.stepQE n here x (by intro h; contradiction) trivial) (s.finishQE ..) (s.cut.quasi ..)

variable (R)

/-- Engine over R of central slot. -/
def fold {X : Wing (SPlace K S) (EFin K S ℤ) D} (h : Ready X) :
    Engine (EFin K S R) D :=
  (Engine.pre (EFin.ab K S R)).obj {
    F := X.obj here
    add := h.add _
    ge := fun x => (isStrictlyGE_iff ..).mpr (h.late here x)
  }

def right : fold R s.cut.src.ready ⟶ fold R s.cut.pages.ready :=
  ⟨Functor.whiskerLeft (EFin.ab K S R) (s.cut.map.app here)⟩

def inc : fold R s.cut.src.ready ⟶ fold R s.artReady :=
  ⟨Functor.whiskerLeft (EFin.ab K S R) (s.cut.src.inc.app here)⟩

variable (S r) in
def toBase : EFin.ab K S R ⋙ (Layers.ambient S r).center ⟶
    EFin.incl K S R ⋙ (compact S R r).F ⋙ CRep.forgetComplex R :=
  Functor.whiskerLeft _ (resRoute S r).center ≫
  (show EFin.ab K S R ⋙ (ordinary S r).center ⟶ _ from
    Functor.whiskerLeft (EFin.incl K S R) (compactAbMap S R r))

variable (S r) in
lemma toBase_quasi (x : EFin K S R) : QuasiIso ((toBase S r R).app x) :=
  (quasiIso_iff_comp_right _ (x.obj.compactAb r)).mpr (center_quasi S r _)

variable (S r) in
abbrev tiny := (Engine.pre (EFin.incl K S R)).obj (compact S R r)

def carry : fold R s.artReady ⟶ (Engine.post (through R W)).obj (tiny S r R) :=
  ⟨Functor.whiskerRight (toBase S r R) (W.mapHomologicalComplex _)⟩

def comm {E C : Type*} [Category* E] [Preadditive E] [Category* C] [Abelian C]
    (F : C ⥤ D) [F.Additive] (A : Engine E C) :
    ((Engine.post F).obj A).run ≅ A.run ⋙ F.mapHomologicalComplex _ :=
  NatIso.ofComponents (runPost F A) (fun f => runPost_natural F A f)

variable (S r W) in
def switch : ((Engine.post (through R W)).obj (tiny S r R)).run ≅
    runFin (compact S R r) ⋙ (through R W).mapHomologicalComplex _ :=
  comm (through R W) (tiny S r R) ≪≫
    Functor.isoWhiskerRight (eqToIso (run_pre _ _)) _

def left : (fold R s.cut.src.ready).run ⟶
    runFin (compact S R r) ⋙ (through R W).mapHomologicalComplex _ :=
  runStep (inc R s ≫ carry R s) ≫ (switch S r R W).hom

/-- Compact recipe from the pages: total of the clipped columns. -/
def page : ChDiagram (FiniteBd K S R) D := (fold R s.cut.pages.ready).run

lemma right_quasi (x) : QuasiIso ((runStep (right R s)).app x) :=
  runStep_quasi _ _ (fun _ => s.cut.quasi here _)

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma carry_quasi (x) : QuasiIso ((carry R s).app x) := by
  have := toBase_quasi S r R x
  exact (inferInstance : QuasiIso ((W.mapHomologicalComplex _).map ((toBase S r R).app x)))

lemma left_quasi (x) : QuasiIso ((left R s).app x) := by
  rw [left, NatTrans.comp_app, quasiIso_iff_comp_right]
  have step (y) : QuasiIso ((inc R s ≫ carry R s).app y) := by
    have := carry_quasi R s y
    rw [Engine.comp_app, quasiIso_iff_comp_right]
    exact source_quasi s _
  exact runStep_quasi _ _ (fun _ => step _)

/-- Correspondence by the canonical evaluation roof. -/
def hue : CompactHue W r (page R s) :=
  Hue.peak _ (left R s) (left_quasi R s) (runStep (right R s)) (right_quasi R s)

end Letter

end

/-! ## Compact precision system -/

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {r : Ref K}
  {p : Nat.Primes} {W : Modules ℤ ⥤ D}

section
variable (hp : p ∈ S) {Dgm : ChDiagram (FiniteBd K S ℤ_[p]) D}
  (u : CompactHue W r Dgm)

/-- Use the precision argument directly on the reconstructed
cohomology, with every object-degree pair visible. -/
def spectrum :
    Forecast (runLat (compact S ℤ_[p] r)) (paper K hp) (runFin (compact S ℤ_[p] r))
      (fun i => Dgm ⋙ homologyFunctor _ _ i) W (fun _ _ => True) where
  red := runQ hp _
  nat := runQ_natural hp _
  stable := compact_settled hp r
  point i := {
    app x := (u.atH i x).hom
    naturality _ _ := u.natural i
  }
  iso _ i _ _ := Iso.isIso_hom (u.atH i _)

lemma spectrum_δ {x y z : LatticeBd K S p} {f : x ⟶ y} {g : y ⟶ z}
    (h : LatSES f g) (i : ℤ) (n : ℕᵒᵖ) :
    (through ℤ_[p] W).map (((modPowTower p).map (((compact_firm _ _ r).runLat h).δ i)).app n) ≫
      (((spectrum hp u).arrow (i+1)).app x).app n =
      (((spectrum hp u).arrow i).app z).app n ≫ next Dgm (h.red hp n) i :=
  (spectrum hp u).δ i ((compact_firm _ _ r).runLat h) n
    ((compact_firm _ _ r).runFin (h.red hp n)) _ (compact_δ u (h.red hp n) i)

end

/-! ## Lengths at any slot -/

open Opposite
variable {len : D → ℝ} {fin : D → Prop}
  [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

def byDQ {C : Type*} [Category* C] [Abelian C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X : ChDiagram J C} {Y : ChDiagram J D}
    (u : DQRel (X ⋙ F.mapHomologicalComplex _) Y) (i x) :
    F.obj ((X.obj x).homology i) ≅ (Y.obj x).homology i :=
  ((X.obj x).mapHomologyIso F i).symm ≪≫ u.homologyApp i x

lemma Pins.size {R : Type} [CommRing R] {T : Net J R D} {X : Chain J R} (h : Pins W T X)
    (m : Measures W len fin) (j : J) (i : ℤ) :
    fin ((T.diag.obj j).homology i) ∧
      len ((T.diag.obj j).homology i) = volume ((X.obj j).homology i) :=
  m.reads ((forgetAb R).obj _) (h.finite j i) _ (byDQ (forgetAb R ⋙ W) h.wired i j)

/-! ## Lengths on the recovered triangle itself at each finite precision -/
namespace Tint

variable (hp : p ∈ S) {x : LatticeBd K S p} {b c : ℤ}

abbrev One := Discrete Unit
def pt : One := ⟨()⟩

def singleInput (z : FiniteBd K S ℤ_[p]) : Inputs K S ℤ_[p] One :=
  (Functor.const One).obj ((Bd.map (EFin.incl K S ℤ_[p])).obj z).obj

lemma smallInput (z : FiniteBd K S ℤ_[p]) : SmallInput (singleInput z) :=
  fun _ i => (z.obj.X i).property

lemma boundInput {z : FiniteBd K S ℤ_[p]} (h : Scope z b c) :
    Bound (singleInput z) (fun _ => b) (fun _ => c) := by
  intro _ i hi
  have hzero (y : (z.obj.X i).obj) : y = 0 :=
    congrArg (fun f => f.hom y) ((h i hi).eq_of_src (𝟙 _) 0)
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

def input (x : LatticeBd K S p) (n : ℕ) :=
  singleInput (((paper K hp).obj x).obj (op n))

lemma small (x : LatticeBd K S p) (n : ℕ) : SmallInput (input hp x n) :=
  smallInput _

lemma bound (h : Scope x b c) (n : ℕ) :
    Bound (input hp x n) (fun _ => b) (fun _ => c) :=
  boundInput (h.map (red K hp n))

variable {M : ℕ → ChDiagram (One × Arms K S) D}
  (P : Palette (SPlace K S) D)

abbrev Seat (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :=
  Tri (SPlace K S)

/-- A seat of the recovered triangle is read from its lengths. -/
def Read (M : ℕ → ChDiagram (One × Arms K S) D)
    (len : D → ℝ) (fin : D → Prop) (s : Seat K S) (b : ℤ) (A : ComplexZ p) : Prop :=
  let result n := ((P.amplify One).obj (M n)).obj (pt, s)
  let h : Gauge := fun i n => len ((result n).homology i) / Real.log p.val
  (∀ i n, fin ((result n).homology i)) ∧ Reports h (fun _ => True) A ∧
    ∀ i, Normal (A.homology i) (fun t => ⌊h.multiplicity (b-1) i t⌋₊) (h.slope i)

private lemma glob_amp (X : ChDiagram (One × Arms K S) (Modules ℤ_[p])) :
    (((standard _ _).amplify One).obj X).obj (pt, Node.glob) = X.obj (pt, .star) :=
  rfl

private lemma one_amp (X : ChDiagram (One × Arms K S) (Modules ℤ_[p])) (v : SPlace K S) :
    (((standard _ _).amplify One).obj X).obj (pt, Node.one v) = X.obj (pt, .place v) :=
  rfl

private lemma sum_amp (X : ChDiagram (One × Arms K S) (Modules ℤ_[p])) :
    (((standard _ _).amplify One).obj X).obj (pt, Node.allLoc) =
      piComplex fun v => X.obj (pt, .place v) :=
  rfl

private lemma cap_amp (X : ChDiagram (One × Seat K S) (Modules ℤ_[p])) :
    (Compatible.atCap X).obj pt = X.obj (pt, Node.compact) := rfl

private lemma loc_input {z} (hz : Scope (z : FiniteBd K S ℤ_[p]) b c) (i) :
    (localizationDiagram r (boundInput hz) none).obj (pt, i) = (runFin (arm ℤ_[p] r i)).obj z := by
  rw [loc_feed]
  rfl

private lemma compact_input {z} (hz : Scope (z : FiniteBd K S ℤ_[p]) b c) :
    (Compatible.compactTotal r (boundInput hz)).obj pt = (runFin (compact S ℤ_[p] r)).obj z :=
  rfl

private lemma loc_run (h : Scope x b c) (n : ℕ) (i) :
    (localizationDiagram r (bound hp h n) none).obj (pt, i) =
      ((runMod hp (arm ℤ_[p] r i)).obj x).obj (op n) :=
  loc_input (z := ((paper K hp).obj x).obj (op n)) (h.map _) i

private lemma compact_run (h : Scope x b c) (n : ℕ) :
    (Compatible.compactTotal r (bound hp h n)).obj pt =
      ((runMod hp (compact S ℤ_[p] r)).obj x).obj (op n) :=
  compact_input (z := ((paper K hp).obj x).obj (op n)) (h.map _)

variable (m : Measures W len fin) (h : Scope x b c)
  (gets : ∀ n, ReadsPost r (bound hp h n) none (forgetAb ℤ_[p] ⋙ W) (M n))

include m h gets

private lemma read
    (s : Seat K S) {A : ComplexZ p} {U : ℕᵒᵖ ⥤ ComplexZ p}
    {f : ∀ n, A ⟶ U.obj (op n)} (u : Capsule b A U f)
    (e : ∀ n, U.obj (op n) ≅
      (localizationTriangle r (bound hp h n) none).obj (pt, s)) :
    Read P M len fin s b A := by
  let result n := ((P.amplify One).obj (M n)).obj (pt, s)
  let g : Gauge := fun i n => len ((result n).homology i) / Real.log p.val
  have step (i : ℤ) (n : ℕ) : fin ((result n).homology i) ∧
      len ((result n).homology i) = volume ((U.obj (op n)).homology i) := by
    let F := forgetAb ℤ_[p] ⋙ W
    exact m.reads ((forgetAb ℤ_[p]).obj _) (u.finite n i) _
      (F.mapIso ((homologyFunctor _ _ i).mapIso (e n)) ≪≫
        byDQ _ ((gets n).triangle P) i (pt,s))
  have obs (i n) : g i n = volume ((U.obj (op n)).homology i) / Real.log p.val :=
    congrArg (· / Real.log p.val) (step i n).2
  exact ⟨fun i n => (step i n).1, u.reports (fun _ _ _ => obs _ _), u.read obs⟩

/-- Compact, using the canonical isomorphism between total-compact and triangle seat. -/
theorem readCompact :
    Read P M len fin Node.compact b ((runLat (compact S ℤ_[p] r)).obj x) :=
  read hp P m h gets Node.compact ((compact_settled hp r).capsule h)
    (fun n => eqToIso (compact_run hp h n).symm ≪≫
      (Compatible.compactIso r (bound hp h n)).app pt ≪≫ eqToIso (cap_amp _))

theorem readGlobal :
    Read P M len fin Node.glob b ((runLat (arm ℤ_[p] r .star)).obj x) :=
  read hp P m h gets Node.glob ((arm_settled hp r .star).capsule h)
    (fun n => eqToIso ((glob_amp _).trans (loc_run hp h n _)).symm)

theorem readOne (v : SPlace K S) :
    Read P M len fin (Node.one v) b ((runLat (arm ℤ_[p] r (.place v))).obj x) :=
  read hp P m h gets (Node.one v) ((arm_settled hp r (.place v)).capsule h)
    (fun n => eqToIso ((one_amp _ v).trans (loc_run hp h n _)).symm)

theorem readSum :
    Read P M len fin Node.allLoc b (piComplex fun v : SPlace K S =>
      (runLat (arm ℤ_[p] r (.place v))).obj x) :=
  read hp P m h gets Node.allLoc
    (Capsule.pi (fun v => (arm_settled hp r (.place v)).capsule h))
    (fun n => eqToIso ((sum_amp _).trans
      (congrArg piComplex (funext fun _ => loc_run hp h n _))).symm)

end Tint

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
