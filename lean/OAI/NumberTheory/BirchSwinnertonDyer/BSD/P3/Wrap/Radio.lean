module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Stage

/-!
# The two retrieval tasks and the comparison from a stage

A stage gives a family of `Wing`s over the poset of levels (after
clipping & saving), with a strong comparison to the arithmetic wing.
For compact retrieval, select the center; for localization retrieval,
turn and select as directed by Leg indices. With slotwise levels
and indices on any category, this already gives bridged families of
engines (wired arithmetic to wired recipe).

This file specializes the stage to those engine families, but doesn't
descend to feeding coefficients yet: the condition at which quasi-isos
hold after turning will be improved via the periodic resolution.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open BSDSpec.Laurent.Layers Replay Engine Opposite _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {V : Type} [Finite V]
    {E D : Type 1} [LargeCategory E] [Preadditive E]
    [LargeCategory D] [Abelian D]
    {J : Type*} [Category.{0} J]

/-- Either compact only (`none`), or localization slots specified by a leg functor. -/
abbrev Task (J : Type*) [Category.{0} J] (V : Type) :=
  Option (J ⥤ Leg V)

variable (D)

def listen : Task J V → J ⥤ Back V D ⥤ CochainComplex D ℤ
  | none => (Functor.const J).obj ((evaluation _ _).obj (op .star))
  | some a => a ⋙ evaluation _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (turn V D)

variable {D} (t : Task J V)

instance (j : J) : ((listen D t).obj j).Additive := by
  cases t with
  | none => exact ⟨by intros; rfl⟩
  | some a =>
    change (turn V D ⋙ (evaluation _ _).obj (a.obj j)).Additive
    infer_instance

variable (j : J) {X Y : Wing V E D}

def hear (h : Ready X) : Engine E D where
  F := X.flip ⋙ (listen D t).obj j
  add := by
    have : X.flip.Additive := ⟨fun {_ _ f g} => NatTrans.ext (funext fun a =>
      letI := h.add a
      (X.obj a).map_add (f := f) (g := g))⟩
    infer_instance
  ge M := by
    have hh (b) : ((X.flip.obj M).obj b).IsStrictlyGE (starts b) :=
      (isStrictlyGE_iff ..).mpr (h.late b M)
    cases t with
    | none => exact hh (op .star)
    | some a => exact turn_ge _ (hh _) (fun _ => hh _) (a.obj j)

def fixed (h : Ready X) : J ⥤ Engine E D where
  obj j := hear t j h
  map f := ⟨Functor.whiskerLeft X.flip ((listen D t).map f)⟩
  map_id i := hom_ext fun M => congr_app ((listen D t).map_id i) (X.flip.obj M)
  map_comp f g := hom_ext fun M => congr_app ((listen D t).map_comp f g) (X.flip.obj M)

variable (hx : Ready X) (hy : Ready Y)

def fixedMap (f : X ⟶ Y) : fixed t hx ⟶ fixed t hy where
  app i := ⟨Functor.whiskerRight ((flipFunctor _ _ _).map f) ((listen D t).obj i)⟩
  naturality _ _ g := hom_ext fun M =>
    (((listen D t).map g).naturality (((flipFunctor _ _ _).map f).app M)).symm

def requested (b : (Leg V)ᵒᵖ) : Prop :=
  t = none → b = op .star

theorem fixed_quasi (f : X ⟶ Y) (M)
    (h : ∀ b, requested t b → QuasiIso ((f.app b).app M)) :
    QuasiIso (((fixedMap t hx hy f).app j).app M) := by
  cases t with
  | none => exact h _ (fun _ => rfl)
  | some a =>
    exact quasi_turn (((flipFunctor _ _ _).map f).app M)
      (fun b => h b (by intro h; contradiction)) (a.obj j)

theorem fixedMap_id : fixedMap t hx hx (𝟙 X) = 𝟙 _ :=
  NatTrans.ext (funext fun i => hom_ext fun M => ((listen D t).obj i).map_id (X.flip.obj M))

theorem fixedMap_comp {Z} (hz : Ready Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    fixedMap t hx hz (f ≫ g) = fixedMap t hx hy f ≫ fixedMap t hy hz g :=
  NatTrans.ext (funext fun i => hom_ext fun M =>
    ((listen D t).obj i).map_comp (((flipFunctor _ _ _).map f).app M)
      (((flipFunctor _ _ _).map g).app M))

variable {A B : J ⥤ Wing V E D}
  (ha : ∀ i, Ready (A.obj i)) (hb : ∀ i, Ready (B.obj i))

def scan : J ⥤ Engine E D where
  obj i := (fixed t (ha i)).obj i
  map {i j} f := (fixed t (ha i)).map f ≫ (fixedMap t (ha i) (ha j) (A.map f)).app j
  map_id i := by
    rw [A.map_id, fixedMap_id, NatTrans.id_app, Category.comp_id, CategoryTheory.Functor.map_id]
  map_comp {i j k} f g := by
    rw [A.map_comp, fixedMap_comp _ _ (ha j), Functor.map_comp, NatTrans.comp_app,
      Category.assoc, Category.assoc, NatTrans.naturality_assoc]

def scanMap (f : A ⟶ B) : scan t ha ⟶ scan t hb where
  app i := (fixedMap t (ha i) (hb i) (f.app i)).app i
  naturality i j g := by
    dsimp only [scan]
    rw [Category.assoc, ← NatTrans.comp_app, ← fixedMap_comp, f.naturality,
      fixedMap_comp _ _ (hb i), NatTrans.comp_app, NatTrans.naturality_assoc]

def start : fixed t hx ⟶ scan t (A := (Functor.const _).obj X) (fun _ => hx) where
  app i := 𝟙 ((fixed t hx).obj i)
  naturality i j f := by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ (fixedMap t hx hx (𝟙 X)).app j
    rw [fixedMap_id, NatTrans.id_app, Category.id_comp]

theorem scan_bridge (P : J → E → Prop) (f : A ⟶ B)
    (h : ∀ i x, P i x → ∀ b, requested t b → QuasiIso (((f.app i).app b).app x)) :
    Bridge P (scan t ha) (scan t hb) :=
  Bridge.step (scanMap t ha hb f) fun i x hp =>
    fixed_quasi t i (ha i) (hb i) _ _ (h i x hp)

/-! ## Reading a stage -/

variable {F : V → Type 1} [∀ v, LargeCategory (F v)] [∀ v, Preadditive (F v)]
  {Q : Type} [Group Q] [TopologicalSpace Q] {S : Finset Nat.Primes}
  {R : V → Type} [∀ v, Group (R v)] [∀ v, TopologicalSpace (R v)]
  {loc : ∀ v, R v →ₜ* Q} {res : ∀ v, E ⥤ F v}
  {u : Tableau S loc} {r : Rack S loc res} {art pg : Side res D}
  {e : Route art pg} {d : ℤ}
  (s : Stage u r e d)
  (l : J ⥤ (Level Q)ᵒᵖ)

/-- Recipe specialized by levels and task, before period replacement. -/
def airs :=
  scan t (A := l ⋙ s.model) (fun i => s.modelReady (l.obj i))

theorem airs_bridge {P : J → E → Prop}
    (h : ∀ i x, P i x → Adequate u r d x (l.obj i).unop)
    (clear : t ≠ none → ∀ i x, P i x → ∀ b, Clear u art b x) :
    Bridge P (fixed t s.artReady) (airs t s l) := by
  refine (Bridge.step (start t s.artReady) ?_).trans ?_
  · intro i x hx
    change QuasiIso (𝟙 _)
    infer_instance

  refine (scan_bridge t (fun _ => s.artReady) (fun i => s.targetReady (l.obj i)) P
    (Functor.whiskerLeft l s.fromArt) (fun i x _ b _ => s.fromArtQE (l.obj i) b x)).trans ?_
  refine Bridge.trans (.symm (scan_bridge t (fun i => s.middleReady (l.obj i))
    (fun i => s.targetReady (l.obj i)) P (Functor.whiskerLeft l s.step) ?_))
    (scan_bridge t _ _ P (Functor.whiskerLeft l s.finish)
      (fun i x _ b _ => s.finishQE (l.obj i) b x))
  intro i x hx b hb
  refine s.stepQE (l.obj i) b x (h i x hx) ?_
  by_cases ht : t = none
  · rw [hb ht]
    trivial
  · exact clear ht i x hx b

/-! ## Engineering helpers for comparison on the arithmetic side -/

section

variable {C B I : Type*} [Category* C] [Preadditive C] [Category* B] [Abelian B]
    [Category* I]

/-- Transpose a family of engines to diagrams depending on a coefficient. -/
def spread (A : I ⥤ Engine C B) : C ⥤ I ⥤ CochainComplex B ℤ :=
  Functor.flip {
    obj i := (A.obj i).F
    map f := (A.map f).nt
    map_id i := NatTrans.ext (funext fun M => eq_app (A.map_id i) M)
    map_comp f g := NatTrans.ext (funext fun M => eq_app (A.map_comp f g) M)
  }

variable {A B' : I ⥤ Engine C B}

def gather (f : spread A ⟶ spread B') : A ⟶ B' where
  app i := ⟨{
    app M := (f.app M).app i
    naturality _ _ g := NatTrans.congr_app (f.naturality g) i
  }⟩
  naturality _ _ g := hom_ext fun M => (f.app M).naturality g

theorem spread_bridge (P : I → C → Prop)
    (f : spread A ⟶ spread B') (hf : ∀ i M, QuasiIso ((f.app M).app i)) : Bridge P A B' :=
  Bridge.step (gather f) fun i M _ => hf i M

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
