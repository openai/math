module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import OAI.NumberTheory.BirchSwinnertonDyer.Crop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Layers

open BSDSpec.Laurent BSDSpec.Laurent.Layers Impact Replay

variable {V : Type} {E : Type 1} [LargeCategory E]
  {F : V → Type 1} [∀ v, LargeCategory (F v)]
  {res : ∀ v, E ⥤ F v}
  {D : Type 1} [LargeCategory D] [Abelian D]
  {G : Type} [Group G] [TopologicalSpace G]
  {S : Finset Nat.Primes} {Q : Type} [Group Q] [TopologicalSpace Q]
  {R : V → Type} [∀ v, Group (R v)] [∀ v, TopologicalSpace (R v)]
  {loc : ∀ v, R v →ₜ* Q}
variable [Preadditive E]

/-- Additivity of the layer and complex condition. -/
public structure Efficient {l : Lens E Q} (b : Table l) : Prop where
  table (n) : (b.B.obj n).Additive
  out (n) : (b.out.obj n).Additive
  zero (n x) : (b.unit.app n).app x ≫ (b.project.app n).app x = 0

/-- Inputs on wired arithmetic. -/
public structure Restore [∀ v, Preadditive (F v)] (t : Tableau S loc)
    (r : Rack S loc res) (b : Table r.globalView) (art : Side res D) (d : ℤ) : Prop where
  tight (a x) : Clear t art a x → ((art.wing.obj a).obj x).IsLE 3
  ses (n a x) :
    IsSES ((art.wing.obj a).map ((b.unit.app n).app x))
      ((art.wing.obj a).map ((b.project.app n).app x))
  vanish (hd : d = 2) (n : (Level Q)ᵒᵖ) (a x) :
    Adequate t r d x n.unop → Clear t art a x →
      homologyMap ((art.wing.obj a).map ((b.unit.app n).app x)) 3 = 0

namespace SaveColumn

open mappingFiber
attribute [local instance] Abelian.hasFiniteBiproducts

def projections {X Y : Cpx D} (f : X ⟶ Y) : Projections (mappingFiber f) f where
  fst := π f
  snd := snd f
  diff i j h := d_snd f i _ j rfl h
  split i j h := fun x y ↦
    ⟨liftX f i j h x y, ⟨liftX_fst .., liftX_snd ..⟩, fun _ hz ↦
      mappingFiber.hom_ext f j h (hz.1.trans (liftX_fst ..).symm)
        (hz.2.trans (liftX_snd ..).symm)⟩

lemma pair {X Y X' Y' : Cpx D} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (x : X ⟶ X') (y : Y ⟶ Y') (h : x ≫ f' = f ≫ y) :
    ByPair (projections f) (projections f') (mappingFiber.map f f' x y h) x y where
  fst := map_π ..
  snd i j e := map_f_snd _ _ _ _ h i j e

/-! ### Stamp: fiber construction functorial in columns -/

variable {l : Lens E Q} (b : Table l)

def column (X : E ⥤ Cpx D) (n : (Level Q)ᵒᵖ) : E ⥤ Cpx D where
  obj x := mappingFiber (X.map ((b.project.app n).app x))
  map f := mappingFiber.map _ _
    (X.map ((b.B.obj n).map f)) (X.map ((b.out.obj n).map f)) (by
      rw [← X.map_comp, ← X.map_comp, (b.project.app n).naturality])
  map_id x := by simp
  map_comp f g := by simp only [← mappingFiber.map_comp, Functor.map_comp]

lemma additive (he : Efficient b) (X : E ⥤ Cpx D) [X.Additive] (n : (Level Q)ᵒᵖ) :
    (column b X n).Additive := ⟨by
  have := he.table n
  have := he.out n
  intros
  dsimp +instances only [column]
  simp only [← mappingFiber.map_add, Functor.map_add]⟩

def up (X : E ⥤ Cpx D) {m n : (Level Q)ᵒᵖ} (h : m ⟶ n) :
    column b X m ⟶ column b X n where
  app x := mappingFiber.map _ _
    (X.map ((b.B.map h).app x)) (X.map ((b.out.map h).app x)) (by
      rw [← X.map_comp, ← X.map_comp]
      exact congrArg X.map (NatTrans.congr_app (b.project.naturality h) x))
  naturality x y f := by
    simp only [column, ← mappingFiber.map_comp, ← X.map_comp,
      (b.B.map h).naturality, (b.out.map h).naturality]

def singleColumn (X : E ⥤ Cpx D) : (Level Q)ᵒᵖ ⥤ E ⥤ Cpx D where
  obj := column b X
  map := up b X
  map_id n := NatTrans.ext (funext fun x ↦ by simp [up, column])
  map_comp h k := NatTrans.ext (funext fun x ↦ by
    simp only [up, column, NatTrans.comp_app, ← mappingFiber.map_comp, Functor.map_comp])

def across {X Y : E ⥤ Cpx D} (u : X ⟶ Y) (n : (Level Q)ᵒᵖ) :
    column b X n ⟶ column b Y n where
  app x := mappingFiber.map _ _ _ _ (u.naturality ((b.project.app n).app x)).symm
  naturality x y f := by simp only [column, ← mappingFiber.map_comp, u.naturality]

def acrossAll {X Y : E ⥤ Cpx D} (u : X ⟶ Y) :
    singleColumn b X ⟶ singleColumn b Y where
  app := across b u
  naturality m n h := NatTrans.ext (funext fun x ↦ by
    simp only [NatTrans.comp_app, singleColumn, up, across, column, ← mappingFiber.map_comp,
      u.naturality])

def stamp : (E ⥤ Cpx D) ⥤ (Level Q)ᵒᵖ ⥤ E ⥤ Cpx D where
  obj := singleColumn b
  map := acrossAll b
  map_id X := NatTrans.ext (funext fun n ↦
    NatTrans.ext (funext fun x ↦ mappingFiber.map_id _))
  map_comp u v := NatTrans.ext (funext fun n ↦ NatTrans.ext (funext fun x ↦ by
    simp only [acrossAll, across, singleColumn, column, NatTrans.comp_app,
      ← mappingFiber.map_comp]))

def saved : Wing V E D ⥤ (Level Q)ᵒᵖ ⥤ Wing V E D :=
  (Functor.whiskeringRight _ _ _).obj (stamp b) ⋙ flipFunctor _ _ _

variable {X Y : Wing V E D} {b} (he : Efficient b)

include he in
lemma ready (h : Ready X) (n) : Ready (((saved b).obj X).obj n) where
  add a := letI := h.add a; additive b he (X.obj a) n
  late a x i hi := Engine.isZero_biprod
    (h.late a ((b.B.obj n).obj x) i hi)
    (h.late a ((b.out.obj n).obj x) (i-1) (by omega))

lemma quasiIso (u : X ⟶ Y) (h : ∀ a x, QuasiIso ((u.app a).app x))
    (n a x) : QuasiIso ((((saved b).map u).app n).app a |>.app x) :=
  quasiIso_map _ _ _ _ ((u.app a).naturality ((b.project.app n).app x)).symm

/-! ### Enter the saved column -/

def kernel (X : E ⥤ Cpx D) (hx : X.Additive) (n : (Level Q)ᵒᵖ) : X ⟶ column b X n where
  app x := kernelMap (X.map ((b.unit.app n).app x)) (X.map ((b.project.app n).app x))
    (by rw [← X.map_comp, he.zero, X.map_zero])
  naturality x y f := by
    dsimp only [column]
    apply kernelMap_natural
    exact (X.map_comp _ _).symm.trans ((congrArg X.map ((b.unit.app n).naturality f)).trans
      (X.map_comp ..))

lemma kernel_across {X Y : E ⥤ Cpx D} (hx hy) (u : X ⟶ Y) (n) :
    u ≫ kernel he Y hy n = kernel he X hx n ≫ across b u n :=
  NatTrans.ext (funext fun x ↦ by
    dsimp only [NatTrans.comp_app, kernel, across]
    apply kernelMap_natural
    exact (u.naturality _).symm)

lemma kernel_up {X : E ⥤ Cpx D} (hx) {m n} (h : m ⟶ n) :
    𝟙 X ≫ kernel he X hx n = kernel he X hx m ≫ up b X h :=
  NatTrans.ext (funext fun x ↦ by
    dsimp only [NatTrans.comp_app, kernel, up]
    apply kernelMap_natural
    exact (congrArg (· ≫ X.map ((b.unit.app n).app x)) (X.map_id x).symm).trans
      ((X.map_comp _ _).symm.trans ((congrArg X.map
        (NatTrans.congr_app (b.unit.naturality h) x)).trans (X.map_comp ..))))

def enter (hx : Ready X) : (Functor.const _).obj X ⟶ (saved b).obj X where
  app n := {
    app := fun a ↦ kernel he (X.obj a) (hx.add a) n
    naturality := fun a c u ↦ kernel_across he (hx.add a) (hx.add c) (X.map u) n }
  naturality _ _ h := NatTrans.ext (funext fun a ↦ kernel_up he (hx.add a) h)

lemma square (hx hy) (f : X ⟶ Y) :
    enter he hx ≫ (saved b).map f = (Functor.const _).map f ≫ enter he hy :=
  NatTrans.ext (funext fun n ↦ NatTrans.ext (funext fun a ↦
    (kernel_across he (hx.add a) (hy.add a) (f.app a) n).symm))

lemma first {X : E ⥤ Cpx D} (hx) (n x) :
    (kernel he X hx n).app x ≫ π (X.map ((b.project.app n).app x)) =
      X.map ((b.unit.app n).app x) := by
  dsimp only [kernel]
  apply kernelMap_π

lemma second {X : E ⥤ Cpx D} (hx) (n x) (i j : ℤ) (h : j + 1 = i) :
    ((kernel he X hx n).app x).f i ≫ snd (X.map ((b.project.app n).app x)) i j h = 0 := by
  dsimp only [kernel]
  apply kernelMap_f_snd

lemma coeff {X : E ⥤ Cpx D} (n) {x y} (f : x ⟶ y) :
    ByPair (projections _) (projections _) ((column b X n).map f)
      (X.map ((b.B.obj n).map f)) (X.map ((b.out.obj n).map f)) := by
  dsimp only [column]
  apply pair

lemma level {X : E ⥤ Cpx D} {m n} (h : m ⟶ n) (x) :
    ByPair (projections _) (projections _) ((up b X h).app x)
      (X.map ((b.B.map h).app x)) (X.map ((b.out.map h).app x)) := by
  dsimp only [up]
  apply pair

def save (hx : Ready X) : Save b X _ (enter he hx) where
  p n a x := projections ((X.obj a).map ((b.project.app n).app x))
  fst n a x := first he (hx.add a) n x
  snd n a x := second he (hx.add a) n x
  coeff n a := fun f ↦ coeff (X := X.obj a) n f
  arrow n := fun u x ↦ pair _ _ _ _ ((X.map u).naturality ((b.project.app n).app x)).symm
  level h a x := level (X := X.obj a) h x

end SaveColumn

namespace Restore

attribute [local instance] Abelian.hasFiniteBiproducts
open Engine mappingFiber

variable [∀ v, Preadditive (F v)]
  {t : Tableau S loc} {r : Rack S loc res}
  {b : Table r.globalView} {branches : ∀ v, Table (r.localView v)}
  {art pg : Side res D} {e : Route art pg}

section

variable {d : ℤ} (h : Restore t r b art d)

include h in
lemma enterQE (he : Efficient b) (ha : Ready art.wing) (n a x) :
    QuasiIso ((((SaveColumn.enter he ha).app n).app a).app x) :=
  quasiIso_kernelMap _ _ (h.ses n a x)

lemma projection_zero {X Y Z : Cpx D} (f : X ⟶ Y) (g : Y ⟶ Z) (hs : IsSES f g)
    (hz : homologyMap f 3 = 0) :
    homologyMap (π g) 3 = 0 := by
  have := quasiIso_kernelMap _ _ hs
  rw [← cancel_epi (homologyMap (kernelMap _ _ hs.zero) 3), comp_zero,
    ← homologyMap_comp, kernelMap_π, hz]

omit [∀ v, Preadditive (F v)] in
lemma through (c : Cutaway e d) (a x) :
    Through ((c.src.inc.app a).app x) d where
  le := (isStrictlyLE_iff _ _).mpr (c.src.crop a x).zero
  quasi i hi := (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    ((c.src.crop a x).iso_of_top rfl i hi)

end

lemma finalQE (h : Restore t r b art 3) (c : Cutaway e 3) (a x) (hx : Clear t art a x) :
    QuasiIso ((c.src.inc.app a).app x) :=
  (through c a x).finish (𝟙 _) inferInstance (h.tight a x hx)

lemma savedQE (h : Restore t r b art 2) (he : Efficient b) (ha : Ready art.wing)
    (c : Cutaway e 2) (n : (Level Q)ᵒᵖ) (a x)
    (hn : Adequate t r 2 x n.unop) (hx : Clear t art a x) :
    QuasiIso (((((SaveColumn.saved b).map c.src.inc).app n).app a).app x) :=
  (through_fiber _ _ _ _ ((c.src.inc.app a).naturality ((b.project.app n).app x)).symm 2
    (through c a _) (through c a _)
    (projection_zero _ _ (h.ses n a x) (h.vanish rfl n a x hn hx))).finish
    _ (h.enterQE he ha n a x) (h.tight a x hx)

/-- The comparison stage from crown and arithmetic inputs. -/
public theorem stage [Finite V] {d : ℤ} (h : Restore t r b art d)
    (hd : d = 2 ∨ d = 3) (he : Efficient b)
    (ha : Ready art.wing) (hp : Ready pg.wing)
    (hl : Low e d) (hc : Crown t r b branches e d) :
    Nonempty (Stage t r e d) := by
  obtain ⟨c⟩ : Nonempty (Cutaway e d) := ⟨Pair.cutaway ha hp hl⟩
  rcases hd with rfl|rfl
  · -- save once
    exact ⟨{
      toLow := hl
      artReady := ha
      pgReady := hp
      orbit := b
      branch := branches
      crown := hc
      cut := c
      model := (SaveColumn.saved b).obj c.pages.cut
      modelReady := SaveColumn.ready he c.pages.ready
      enter := SaveColumn.enter he c.pages.ready
      save := fun _ ↦ SaveColumn.save he c.pages.ready
      plain := fun h23 ↦ absurd h23 (by decide)
      target := (SaveColumn.saved b).obj art.wing
      targetReady := SaveColumn.ready he ha
      middle := (SaveColumn.saved b).obj c.src.cut
      middleReady := SaveColumn.ready he c.src.ready
      fromArt := SaveColumn.enter he ha
      step := (SaveColumn.saved b).map c.src.inc
      finish := (SaveColumn.saved b).map c.map
      bridge := SaveColumn.enter he c.src.ready
      left := SaveColumn.square he _ _ _
      right := SaveColumn.square he _ _ _
      fromArtQE := h.enterQE he ha
      finishQE := SaveColumn.quasiIso c.map c.quasi
      stepQE := h.savedQE he ha c
    }⟩
  · -- no saving
    exact ⟨{
      toLow := hl
      artReady := ha
      pgReady := hp
      orbit := b
      branch := branches
      crown := hc
      cut := c
      model := (Functor.const _).obj c.pages.cut
      modelReady := fun _ ↦ c.pages.ready
      enter := 𝟙 _
      save := fun h32 ↦ absurd h32 (by decide)
      plain := fun _ ↦ inferInstance
      target := (Functor.const _).obj art.wing
      targetReady := fun _ ↦ ha
      middle := (Functor.const _).obj c.src.cut
      middleReady := fun _ ↦ c.src.ready
      fromArt := 𝟙 _
      step := (Functor.const _).map c.src.inc
      finish := (Functor.const _).map c.map
      bridge := 𝟙 _
      left := by simp
      right := by simp
      fromArtQE := fun _ _ _ ↦ by infer_instance
      finishQE := fun _ ↦ c.quasi
      stepQE := fun _ a x _ ↦ h.finalQE c a x
    }⟩

end Restore
end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
