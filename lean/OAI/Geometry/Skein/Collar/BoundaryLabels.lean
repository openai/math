import OAI.Geometry.Skein.PhasedTangle.UnaryAndBinary

/-!
A collared region carries labels on its boundary and on the two sides of each collar. Compatibility
makes the induced field smooth near the boundary.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

section
variable {A : OpenManifold m} {B : OpenManifold n} {f : A.X → B.X} {x : A.X}

def send (hf : LocalDiffeoAt A B f x) (i : Fiber A) : Fiber B :=
  gaugePull B hf.inv 1 (fun _ => i) (f x)

def extendConstant (A : OpenManifold m) (z : A.X × Band) (i : Fiber A) : Fiber (A.prod openBand) :=
  gaugePull _ Prod.fst 1 (fun _ => i) z

end

/-- True=east/positive side, false=west/negative. -/
def side (t : Band) : Bool := decide (0 ≤ t)

def toward (s : Bool) (t : Band) : ℝ := if s then t.1 else -t.1

def freeInterior {X : Type} (anchored : X → Bool → Prop) (d : Half) : Set (X × Band) :=
  {z | ∀ s, anchored z.1 s → toward s z.2 ≤ d.1}

/-- Window, or panel, on chamber. Surface need not oriented. -/
structure CollaredRegion where
  chamber : Manifold.Collars.CollaredPiece 2
  surface : OpenManifold 2
  slot : surface.X × Band → chamber.inside.X
  localDiffeo (z) : LocalDiffeoAt (surface.prod openBand) (Inner chamber) slot z
  inj : Injective slot
  anchor : surface.X → Bool → Prop
  proper (d : Half) : IsClosed (slot '' (freeInterior anchor d))
  sep : T2Space surface.X

attribute [instance] CollaredRegion.sep

section
variable (W : CollaredRegion)

abbrev CollaredRegion.core := (range W.slot)ᶜ

def CollaredRegion.extendByZero (i : W.surface.X × Band → Fiber W.surface) :
    Field (Inner W.chamber) := by
  classical
  exact fun y =>
    if hz : ∃ z, W.slot z = y then
      send (W.localDiffeo hz.choose) (extendConstant W.surface hz.choose (i hz.choose))
    else 0

def labelField {A : OpenManifold 2} (b : PhasedPoints h A) : Field A := makeField b.points.w b.phase

def CollaredRegion.baseline (foot : Bool → PhasedPoints h W.surface) : Field (Inner W.chamber) :=
  W.extendByZero fun z => labelField (foot (side z.2)) z.1

structure BoundaryData (h : PhaseMode) (W : CollaredRegion) where
  ends : PhasedPoints h W.chamber.bd
  sideLabels : Bool → PhasedPoints h W.surface
  vanishes_at_anchor (x s) : W.anchor x s → labelField (sideLabels s) x = 0
  small : ∀ᶠ y in atInfinity W.chamber, W.baseline sideLabels y = 0
  collar : ∀ᶠ z in nearBoundary W.chamber, MatchesBoundary W.chamber (labelField ends) (W.baseline sideLabels) z

variable {W}

abbrev BoundaryData.site (a : BoundaryData h W) : PhasedSite h := ⟨_, a.ends⟩

structure BoundaryColor (h : PhaseMode) where
  region : CollaredRegion
  boundaryData : BoundaryData h region

abbrev BoundaryColor.site (a : BoundaryColor h) : PhasedSite h := a.boundaryData.site

abbrev BoundaryColor.background (a : BoundaryColor h) := PhasedTangle.site a.site

/-- Primitive smooth families. Also support piecewise. -/
structure SmoothBoundaryData (P : OpenManifold n) (s : Set P.X)
    (a : P.X → BoundaryData h W) : Prop where
  background : BackgroundFamilyOn P s (fun p => site (a p).site)
  feet (b : Bool) : BoundaryFamilyOn P s (fun p => boundaryOfBeads ((a p).sideLabels b))
  small : ∀ᶠ y in atInfinity W.chamber, ∀ p ∈ s, W.baseline (a p).sideLabels y = 0
  collar : ∀ᶠ z in nearBoundary W.chamber, ∀ p ∈ s, MatchesBoundary W.chamber (labelField (a p).ends) (W.baseline (a p).sideLabels) z

def BoundaryDataFamily (P : OpenManifold n) {s : Set P.X} (a : s → BoundaryData h W) :=
  ∀ ρ : P.X → s, Retracts ρ → SmoothBoundaryData P s (a ∘ ρ)

end

variable {U V W : CollaredRegion}

/-- Signed interval local diffeo embedding. -/
structure BandEmbedding where
  mapBand : Band → Band
  localDiffeo (t) : LocalDiffeoAt openBand openBand mapBand t
  rev : Bool
  strict : if rev then StrictAnti mapBand else StrictMono mapBand

abbrev BandEmbedding.activePlacement (d : BandEmbedding) (s : Bool) : Bool := d.rev ^^ s

def endFilter (s : Bool) : Filter Band := if s then atTop else atBot

structure Embedding (U W : CollaredRegion) where
  ambient : Manifold.Collars.OrientedEmbedding U.chamber.inside W.chamber.inside
  core : MapsTo ambient.f U.core W.core
  base : U.surface.X → W.surface.X
  localDiffeo (x) : LocalDiffeoAt U.surface W.surface base x
  profile : U.surface.X → BandEmbedding
  fin : (range profile).Finite
  slot (x t) : ambient.f (U.slot (x, t)) = W.slot (base x, (profile x).mapBand t)
  anchor (x s) : U.anchor x s →
    W.anchor (base x) ((profile x).activePlacement s) ∧ Tendsto (profile x).mapBand (endFilter s) (endFilter ((profile x).activePlacement s))

/-- Erasure equivalence of one `Embedding`. -/
structure Embedding.Equivalent (g g' : Embedding U W) : Prop where
  f : g.base = g'.base
  core : EqOn g.ambient.f g'.ambient.f U.core
  rev (x) : (g.profile x).rev = (g'.profile x).rev
  germ (x s) : U.anchor x s → (g.profile x).mapBand =ᶠ[endFilter s] (g'.profile x).mapBand

abbrev Embedding.height (g : Embedding U W) (x) := (g.profile x).mapBand 0

def Align (f f' : Embedding U W) (g g' : Embedding V W) :=
  ∀ x y, f.base x = g.base y → (f.height x < g.height y ↔ f'.height x < g'.height y)

def Embedding.endpointMark (g : Embedding U W) (a : BoundaryData h U) (x : U.surface.X) (s : Bool) :
    Fiber W.surface :=
  send (g.localDiffeo x) (labelField (a.sideLabels ((g.profile x).activePlacement s)) x)

structure SmoothEmbedding (P : OpenManifold n) (s : Set P.X)
    (g : P.X → Embedding U W) : Prop where
  equivalent (p) (hp : p ∈ s) (q) (hq : q ∈ s) : (g p).Equivalent (g q)
  fin : (range fun x (p : s) => (g p).profile x).Finite
  germ (x b) : U.anchor x b → ∀ᶠ t in endFilter b, ∀ p ∈ s, ∀ q ∈ s,
    ((g p).profile x).mapBand t = ((g q).profile x).mapBand t
  smooth (x : U.surface.X) (z : P.X × Band) : z.1 ∈ s →
    SmoothGermWithin (P.prod openBand) openBand (fun y => ((g y.1).profile x).mapBand y.2) (Prod.fst ⁻¹' s) z

def EmbeddingFamily (P : OpenManifold n) {s : Set P.X} (g : s → Embedding U W) :=
  ∀ ρ : P.X → s, Retracts ρ → SmoothEmbedding P s (g ∘ ρ)

/-- Generic list of edges, indexed by lanes. -/
structure FiberLabels (L X : Type) where
  height : L → Band
  inputLabel : L → Bool → X
  outerLabel : Bool → X

namespace FiberLabels
variable {L X : Type} (r : FiberLabels L X)

abbrev labelAt (i : Option L) (s : Bool) : X :=
  i.elim (r.outerLabel s) (fun j => r.inputLabel j s)

def cut (i : Option L) (s : Bool) : Set L :=
  i.elim (if s then univ else ∅) fun j =>
    if s then {l | r.height l ≤ r.height j} else {l | r.height l < r.height j}

def Consistent :=
  ∀ i s j t, r.cut i s = r.cut j t → r.labelAt i s = r.labelAt j t

end FiberLabels

variable {ι : Type} {S : ι → CollaredRegion}

structure Preimage (g : ∀ i, Embedding (S i) W) (y : W.surface.X) where
  i : ι
  x : (S i).surface.X
  eq : (g i).base x = y

abbrev Preimage.bandEmbedding {g : ∀ i, Embedding (S i) W} {y} (l : Preimage g y) :=
  (g l.i).profile l.x

def fiberLabels (a : ∀ i, BoundaryData h (S i)) (b : BoundaryData h W)
    (g : ∀ i, Embedding (S i) W) (y : W.surface.X) :
    FiberLabels (Preimage g y) (Fiber W.surface) where
  height l := (g l.i).height l.x
  inputLabel l := (g l.i).endpointMark (a l.i) l.x
  outerLabel s := labelField (b.sideLabels s) y

structure CompatibleEmbeddings (a : ∀ i, BoundaryData h (S i)) (b : BoundaryData h W) where
  embeddings (i : ι) : Embedding (S i) W
  disjoint_ranges : Pairwise fun i j => Disjoint (range (embeddings i).ambient.f) (range (embeddings j).ambient.f)
  flow (y) : (fiberLabels a b embeddings y).Consistent

variable {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W}

abbrev CompatibleEmbeddings.fiberLabels (r : CompatibleEmbeddings a b) :=
  Collar.fiberLabels a b r.embeddings

structure CompatibleEmbeddings.Equivalent (r r' : CompatibleEmbeddings a b) : Prop where
  g (i : ι) : (r.embeddings i).Equivalent (r'.embeddings i)
  align (i j : ι) : Align (r.embeddings i) (r'.embeddings i) (r.embeddings j) (r'.embeddings j)

abbrev ActivePlacement (a : ι → BoundaryColor h) (b : BoundaryColor h) :=
  CompatibleEmbeddings (fun i => (a i).boundaryData) b.boundaryData

/-- Ordinary term, allowing unused slots, no marks yet. -/
structure Placement (a : ι → BoundaryColor h) (b : BoundaryColor h) where
  used : Set ι
  active : ActivePlacement (fun i : used => a i) b

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

variable {l : ℕ} {A : OpenManifold m} {B : OpenManifold n} {C : OpenManifold l}
variable {f : A.X → B.X} {g : B.X → C.X} {x : A.X}

/-- `Fiber` pullback at one point. -/
def pullFiber (A : OpenManifold m) {B : OpenManifold n} (f : A.X → B.X) (x : A.X)
    (i : Fiber B) : Fiber A :=
  gaugePull A f 1 (fun _ => i) x

lemma look_apply (b : Field B) :
    gaugePull A f 1 b x = pullFiber A f x (b (f x)) := rfl

lemma pullFiber_germ {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') (i : Fiber B) :
    pullFiber A f x i = pullFiber A f' x i :=
  gaugePull_germ _ e rfl

lemma pullFiber_injective (hf : Surjective (derivAt A B f x)) :
    Injective (pullFiber A (B := B) f x) :=
  fun _ _ => (gaugePull_cancel hf).mp

lemma pullFiber_id (i : Fiber A) :
    pullFiber A id x i = i := congrFun (gaugePull_id _) x

lemma pullFiber_zero :
    pullFiber A f x (0 : Fiber B) = 0 := congrFun (gaugePull_zero _) x

lemma pullFiber_comp (hf : SmoothAt A B f x) (hg : SmoothAt B C g (f x)) (i : Fiber C) :
    pullFiber A f x (pullFiber B g (f x) i) = pullFiber A (g ∘ f) x i :=
  (gaugePull_comp (g := 1) (j := 1) hf hg (fun _ => i)).trans <|
    gaugePull_germ _ .rfl (mul_one _)

lemma send_eq_pullFiber (hf : LocalDiffeoAt A B f x) :
    send hf = pullFiber B hf.inv (f x) := rfl

lemma send_zero (hf : LocalDiffeoAt A B f x) : send hf 0 = 0 := pullFiber_zero

lemma pullFiber_send (hf : LocalDiffeoAt A B f x) (i : Fiber A) :
    pullFiber A f x (send hf i) = i := by
  rw [send_eq_pullFiber, pullFiber_comp hf.smoothAt hf.localDiffeoAt_inv.smoothAt,
      pullFiber_germ hf.left, pullFiber_id]

lemma send_pullFiber (hf : LocalDiffeoAt A B f x) (i : Fiber B) :
    send hf (pullFiber A f x i) = i :=
  pullFiber_injective hf.bij.2 (pullFiber_send hf _)

lemma send_eq (hf : LocalDiffeoAt A B f x) (i : Fiber A) (j : Fiber B) :
    send hf i = j ↔ pullFiber A f x j = i :=
  ⟨fun e => e ▸ pullFiber_send hf i, fun e => e ▸ send_pullFiber hf j⟩

lemma send_id (x : A.X) (i : Fiber A) : send (x := x) localDiffeoAt_id i = i :=
  (send_eq ..).mpr (pullFiber_id i)

lemma send_comp (hf : LocalDiffeoAt A B f x) (hg : LocalDiffeoAt B C g (f x)) (i : Fiber A) :
    send hg (send hf i) = send (hg.comp hf) i := by
  symm
  rw [send_eq, ← pullFiber_comp hf.smoothAt hg.smoothAt, pullFiber_send, pullFiber_send]

lemma send_germ {f' : A.X → B.X} (hf : LocalDiffeoAt A B f x) (hf' : LocalDiffeoAt A B f' x)
    (e : f =ᶠ[𝓝 x] f') (i : Fiber A) :
    send hf i = send hf' i := by
  rw [send_eq, pullFiber_germ e, pullFiber_send]

lemma extendConstant_zero (z : A.X × Band) : extendConstant A z 0 = 0 := pullFiber_zero

lemma labelField_zero {Y : OpenManifold 2} : labelField (0 : PhasedPoints h Y) = 0 := rfl

variable {W : CollaredRegion}

namespace CollaredRegion

lemma extendByZero_slot (i) (z) :
    W.extendByZero i (W.slot z) = send (W.localDiffeo z) (extendConstant W.surface z (i z)) := by
  have e : ∃ y, W.slot y = W.slot z := ⟨z, rfl⟩
  rw [extendByZero, dite_eq_left e]
  exact congrArg (fun y => send (W.localDiffeo y) (extendConstant W.surface y (i y)))
    (W.inj e.choose_spec)

lemma extendByZero_core (i) {y} (hy : y ∈ W.core) : W.extendByZero i y = 0 := dite_eq_right hy

lemma extendByZero_zero : W.extendByZero (fun _ => 0) = 0 := by
  funext y
  by_cases hy : y ∈ range W.slot
  · obtain ⟨z, rfl⟩ := hy
    rw [extendByZero_slot, extendConstant_zero, send_zero]
    rfl
  · exact extendByZero_core _ hy

lemma baseline_zero : W.baseline (fun _ => (0 : PhasedPoints h W.surface)) = 0 :=
  extendByZero_zero

end CollaredRegion

instance : Zero (BoundaryData h W) := ⟨{
  ends := 0
  sideLabels _ := 0
  vanishes_at_anchor _ _ _ := rfl
  small := by rw [CollaredRegion.baseline_zero]; exact .of_forall fun _ => rfl
  collar := by
    rw [CollaredRegion.baseline_zero, labelField_zero]
    exact .of_forall fun _ => by unfold MatchesBoundary; rw [gaugePull_zero,gaugePull_zero]
}⟩
variable {P : OpenManifold m} {Q : OpenManifold n} {s : Set P.X} {t : Set Q.X}

lemma SmoothBoundaryData.const (a : BoundaryData h W) :
    SmoothBoundaryData P s (fun _ => a) where
  background := .const _
  feet _ := .const _
  small := a.small.mono fun _ e _ _ => e
  collar := a.collar.mono fun _ e _ _ => e

lemma BoundaryDataFamily.const (a : BoundaryData h W) :
    BoundaryDataFamily P (fun _ : s => a) :=
  fun _ _ => .const _

lemma SmoothBoundaryData.reparam {a : Q.X → BoundaryData h W} (ha : SmoothBoundaryData Q t a)
    {r} (hr : SmoothChangeOn P Q s t r) : SmoothBoundaryData P s (a ∘ r) where
  background := ha.background.reparam hr
  feet b := (ha.feet b).reparam hr
  small := ha.small.mono fun _ e _ hp => e _ (hr.maps hp)
  collar := ha.collar.mono fun _ e _ hp => e _ (hr.maps hp)

lemma BoundaryDataFamily.reparam {a : t → BoundaryData h W} (ha : BoundaryDataFamily Q a)
    {r : s → t} (hr : Reparam P Q r) : BoundaryDataFamily P (a ∘ r) := by
  intro ρ hρ
  by_cases hs : s.Nonempty
  · obtain ⟨σ, hσ⟩ := exists_retract (s := t) ⟨_, (r (ρ hs.some)).property⟩
    let g (f : P.X → t) := SmoothBoundaryData P s (a ∘ f)
    have e : (fun p => σ (r (ρ p))) = r ∘ ρ := funext fun _ => hσ _
    exact (congrArg g e).mp ((ha σ hσ).reparam (hr ρ hρ))

  · exact ⟨.empty hs, fun _ => .empty hs,
      .of_forall fun _ _ hp => (hs ⟨_, hp⟩).elim,
      .of_forall fun _ _ hp => (hs ⟨_, hp⟩).elim⟩

abbrev BoundaryData.background (a : BoundaryData h W) := PhasedTangle.site a.site

lemma SmoothBoundaryData.agree {a : P.X → BoundaryData h W}
    {x : ∀ p, DecoratedTangle (a p).background}
    (ha : SmoothBoundaryData P s a) (hx : DecoratedTangleFamilyOn P s x) :
    ∀ᶠ y in cocompact W.chamber.inside.X, ∀ p ∈ s, (x p).field y = W.baseline (a p).sideLabels y :=
  off_compact _
    ((hx.trivialAtInfinity.and ha.small).mono fun _ e _ hp =>
      (e.1 _ hp).trans (e.2 _ hp).symm)
    ((hx.collar.and ha.collar).mono fun _ e _ hp =>
      (gaugePull_cancel (strip_here _ _).bij.2).mp
        ((e.1 _ hp).trans (e.2 _ hp).symm))

abbrev CollaredRegion.minus (W : CollaredRegion) : CollaredRegion :=
  { W with chamber := W.chamber.neg }

abbrev BoundaryData.minus (a : BoundaryData h W) : BoundaryData h W.minus :=
  ⟨_, _, a.vanishes_at_anchor, a.small, a.collar⟩

abbrev BoundaryColor.minus (a : BoundaryColor h) : BoundaryColor h := ⟨_, a.boundaryData.minus⟩

def forgetMarkPhase (i : Fiber A) : Fiber A := ⟨i.frame, 1⟩

lemma forgetMarkPhase_zero : forgetMarkPhase (0 : Fiber A) = 0 := rfl

lemma pullFiber_forgetMarkPhase (i : Fiber B) :
    pullFiber A f x (forgetMarkPhase i) = forgetMarkPhase (pullFiber A f x i) :=
  Fiber.ext rfl (div_one _)

lemma send_forgetMarkPhase (hf : LocalDiffeoAt A B f x) (i : Fiber A) :
    send hf (forgetMarkPhase i) = forgetMarkPhase (send hf i) :=
  pullFiber_forgetMarkPhase _

lemma extendConstant_forgetMarkPhase (z) (i : Fiber A) :
    extendConstant A z (forgetMarkPhase i) = forgetMarkPhase (extendConstant A z i) :=
  pullFiber_forgetMarkPhase _

lemma CollaredRegion.extendByZero_forgetMarkPhase (i : W.surface.X × Band → Fiber W.surface) :
    W.extendByZero (forgetMarkPhase ∘ i) = forgetMarkPhase ∘ W.extendByZero i := by
  funext y
  by_cases hy : y ∈ range W.slot
  · obtain ⟨z, rfl⟩ := hy
    rw [comp_apply, extendByZero_slot, extendByZero_slot, comp_apply,
        extendConstant_forgetMarkPhase, send_forgetMarkPhase]
  · rw [comp_apply, extendByZero_core _ hy, extendByZero_core _ hy, forgetMarkPhase_zero]

def forgetLabelsPhase {Y : OpenManifold 2} (p : PhasedPoints h Y) : PhasedPoints .bare Y where
  points := p.points
  phase := 1
  compatiblePhase := ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by simp⟩
  compactSupport := by simp
  emptyDecidable := match p.emptyDecidable with
    | .isTrue e => .isTrue ⟨e.1,rfl⟩
    | .isFalse _ => Classical.propDecidable _

lemma labelField_forgetLabelsPhase {Y : OpenManifold 2} (p : PhasedPoints h Y) :
    labelField (forgetLabelsPhase p) = forgetMarkPhase ∘ labelField p := rfl

lemma CollaredRegion.baseline_forgetLabelsPhase (foot : Bool → PhasedPoints h W.surface) :
    W.baseline (forgetLabelsPhase ∘ foot) = forgetMarkPhase ∘ W.baseline foot := by
  unfold baseline
  rw [← extendByZero_forgetMarkPhase]
  rfl

lemma edge_forgetMarkPhase {N : Manifold.Collars.CollaredPiece n} {d : Field N.bd}
    {a : Field (Inner N)} {z}
    (h : MatchesBoundary N d a z) : MatchesBoundary N (forgetMarkPhase ∘ d) (forgetMarkPhase ∘
        a) z := by
  rw [MatchesBoundary.sep] at *
  exact ⟨h.1, rfl⟩

def BoundaryData.forget (a : BoundaryData h W) : BoundaryData .bare W where
  ends := forgetLabelsPhase a.ends
  sideLabels := forgetLabelsPhase ∘ a.sideLabels
  vanishes_at_anchor _ _ ha := congrArg forgetMarkPhase (a.vanishes_at_anchor _ _ ha)
  small := by rw [CollaredRegion.baseline_forgetLabelsPhase]; exact a.small.mono fun _ e => congrArg forgetMarkPhase e
  collar := by
    rw [CollaredRegion.baseline_forgetLabelsPhase, labelField_forgetLabelsPhase]
    exact a.collar.mono fun _ e => edge_forgetMarkPhase e

def BoundaryColor.forget (a : BoundaryColor h) : BoundaryColor .bare := ⟨_, a.boundaryData.forget⟩

lemma SmoothBoundaryData.forget {a : P.X → BoundaryData h W} (ha : SmoothBoundaryData P s a) :
    SmoothBoundaryData P s (fun p => (a p).forget) := by
  refine ⟨ha.background.forget, fun b => (ha.feet b).forget, ?_, ?_⟩
  · refine ha.small.mono fun y e p hp => ?_
    change W.baseline (forgetLabelsPhase ∘ _) y = _
    rw [CollaredRegion.baseline_forgetLabelsPhase]
    exact congrArg forgetMarkPhase (e p hp)
  · refine ha.collar.mono fun z e p hp => ?_
    change MatchesBoundary _ (labelField (forgetLabelsPhase _)) (W.baseline (forgetLabelsPhase ∘ _))
      z
    rw [CollaredRegion.baseline_forgetLabelsPhase, labelField_forgetLabelsPhase]
    exact edge_forgetMarkPhase (e p hp)

end

end OAI.Geometry.Skein.Collar
