import OAI.Geometry.Skein.PhasedTangle.Placements
import OAI.Topology.PlotCovers

/-!
Smoothly parametrized plots of tangle insertions and their lifts from undecorated families.
-/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

open OAI.Topology.AffinePlot Set Function EnhancedSewing Manifold.Gluing

open Filter FramedFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {s : Set E} {t : Set F}
variable {h : PhaseMode}
variable {A : OpenManifold 2} {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}

def BoundaryPlot (d : s → Boundary h A) :=
  ∀ᶠ p in cover s, BoundaryFamily (vec E) (fun x => d (p.i x))

def BackgroundPlot (c : s → Background h N) :=
  ∀ᶠ p in cover s, BackgroundFamily (vec E) (fun x => c (p.i x))

def DecoratedTanglePlot {c : s → Background h N} (a : ∀ x, DecoratedTangle (c x)) :=
  ∀ᶠ p in cover s, DecoratedTangleFamily (vec E) (fun x => a (p.i x))

def InsertionPlot {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    (G : ∀ x, Insertion (b x) (c x)) :=
  ∀ᶠ p in cover s, InsertionFamily (vec E) (fun x => G (p.i x))

lemma reparam_of_affine {f : s → t} (a : E →ᵃ[ℝ] F) (e : ∀ x : s, (f x).val = a x) :
    Reparam (vec E) (vec F) f := by
  intro ρ hρ
  refine ⟨fun x _ => (f (ρ x)).prop, fun x _ => (smoothAt_affine a x).smoothGermWithin.congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  erw [e, hρ.fix hy]

lemma piece_reparam (p : Piece s) : Reparam (vec E) (vec E) p.i :=
  reparam_of_affine (.id ..) (fun _ => rfl)

lemma BoundaryFamily.plot {d : s → Boundary h A}
    (hd : BoundaryFamily (vec E) d) : BoundaryPlot d :=
  Eventually.of_forall fun p => hd.reparam (piece_reparam p)

lemma BoundaryPlot.reindex {d : s → Boundary h A}
    (hd : BoundaryPlot d) {r : t → s} (l : IsPLMap r) : BoundaryPlot (fun x => d (r x)) := by
  unfold BoundaryPlot at *
  filter_upwards [l.base_change hd] with p k
  obtain ⟨q, a, hq, m, e⟩ := k
  exact hq.reparam (reparam_of_affine (f := fun x => ⟨_, m x⟩) a e)

lemma BackgroundFamily.plot {d : s → Background h N}
    (hd : BackgroundFamily (vec E) d) : BackgroundPlot d :=
  Eventually.of_forall fun p => hd.reparam (piece_reparam p)

lemma BackgroundPlot.reindex {d : s → Background h N}
    (hd : BackgroundPlot d) {r : t → s} (l : IsPLMap r) : BackgroundPlot (fun x => d (r x)) := by
  unfold BackgroundPlot at *
  filter_upwards [l.base_change hd] with p k
  obtain ⟨q, a, hq, m, e⟩ := k
  exact hq.reparam (reparam_of_affine (f := fun x => ⟨_, m x⟩) a e)

lemma DecoratedTangleFamily.plot {c : s → Background h N} {d : ∀ x, DecoratedTangle (c x)}
    (hd : DecoratedTangleFamily (vec E) d) : DecoratedTanglePlot d :=
  Eventually.of_forall fun p => hd.reparam (piece_reparam p)

lemma DecoratedTanglePlot.reindex {c : s → Background h N} {d : ∀ x, DecoratedTangle (c x)}
    (hd : DecoratedTanglePlot d) {r : t → s} (l : IsPLMap r) : DecoratedTanglePlot
      (fun x => d (r x)) := by
  unfold DecoratedTanglePlot at *
  filter_upwards [l.base_change hd] with p k
  obtain ⟨q, a, hq, m, e⟩ := k
  exact hq.reparam (reparam_of_affine (f := fun x => ⟨_, m x⟩) a e)

lemma InsertionFamily.plot {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    {d : ∀ x, Insertion (b x) (c x)}
    (hd : InsertionFamily (vec E) d) : InsertionPlot d :=
  Eventually.of_forall fun p => hd.reparam (piece_reparam p)

lemma InsertionPlot.reindex {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    {d : ∀ x, Insertion (b x) (c x)}
    (hd : InsertionPlot d) {r : t → s} (l : IsPLMap r) : InsertionPlot (fun x => d (r x)) := by
  unfold InsertionPlot at *
  filter_upwards [l.base_change hd] with p k
  obtain ⟨q, a, hq, m, e⟩ := k
  exact hq.reparam (reparam_of_affine (f := fun x => ⟨_, m x⟩) a e)

lemma BoundaryPlot.forget {d : s → Boundary h A}
    (hd : BoundaryPlot d) : BoundaryPlot (fun x => (d x).forget) :=
  Eventually.mono hd fun _ k => k.forget

lemma BackgroundPlot.opposite {d : s → Background h N}
    (hd : BackgroundPlot d) : BackgroundPlot (fun x => (d x).opposite) :=
  Eventually.mono hd fun _ k => k.opposite

lemma BackgroundPlot.forget {d : s → Background h N}
    (hd : BackgroundPlot d) : BackgroundPlot (fun x => (d x).forget) :=
  Eventually.mono hd fun _ k => k.forget

lemma DecoratedTanglePlot.opposite {c : s → Background h N} {d : ∀ x, DecoratedTangle (c x)}
    (hd : DecoratedTanglePlot d) : DecoratedTanglePlot (fun x => (d x).opposite) :=
  Eventually.mono hd fun _ k => k.opposite

lemma DecoratedTanglePlot.forget {c : s → Background h N} {d : ∀ x, DecoratedTangle (c x)}
    (hd : DecoratedTanglePlot d) : DecoratedTanglePlot (fun x => (d x).forget) :=
  Eventually.mono hd fun _ k => k.forget

lemma InsertionPlot.opposite {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    {d : ∀ x, Insertion (b x) (c x)}
    (hd : InsertionPlot d) : InsertionPlot (fun x => (d x).opposite) :=
  Eventually.mono hd fun _ k => k.opposite

lemma InsertionPlot.forget {b : s → ∀ i, Background h (M i)} {c : s → Background h N}
    {d : ∀ x, Insertion (b x) (c x)}
    (hd : InsertionPlot d) : InsertionPlot (fun x => (d x).forget) :=
  Eventually.mono hd fun _ k => k.forget

lemma BoundaryPlot.const (d : Boundary h A) : BoundaryPlot (fun _ : s => d) :=
  (BoundaryFamily.const d).plot

lemma BackgroundPlot.const (c : Background h N) : BackgroundPlot (fun _ : s => c) :=
  (BackgroundFamily.const c).plot

lemma DecoratedTanglePlot.const {c : Background h N} (a : DecoratedTangle c) :
    DecoratedTanglePlot (fun _ : s => a) :=
  (DecoratedTangleFamily.const a).plot

variable {b : s → ∀ i, Background h (M i)} {c : s → Background h N}

lemma BackgroundPlot.boundary (hc : BackgroundPlot c) : BoundaryPlot (fun x => (c x).boundary) :=
  Eventually.mono hc fun _ k => k.boundary

lemma DecoratedTanglePlot.background {a : ∀ x, DecoratedTangle (c x)} (ha : DecoratedTanglePlot a) :
    BackgroundPlot c :=
  Eventually.mono ha fun _ k => k.background

lemma InsertionPlot.unit [Subsingleton ι] (i : ι) (hb : BackgroundPlot (fun x => b x i)) :
    InsertionPlot (fun x => Insertion.unit (b x) i) :=
  Eventually.mono hb fun _ k => .unit i k

lemma InsertionPlot.null [IsEmpty ι] (b : s → ∀ i, Background h (M i))
    {a : ∀ x, DecoratedTangle (c x)}
    (ha : DecoratedTanglePlot a) : InsertionPlot (fun x => Insertion.null (b x) (a x)) :=
  Eventually.mono ha fun _ k => .null _ k

variable {G : ∀ x, Insertion (b x) (c x)}

lemma InsertionPlot.dom (hG : InsertionPlot G) (i : ι) : BackgroundPlot (fun x => b x i) :=
  Eventually.mono hG fun _ k => k.dom i

lemma InsertionPlot.cod (hG : InsertionPlot G) : BackgroundPlot c :=
  Eventually.mono hG fun _ k => k.cod

lemma InsertionPlot.insert_plot [Finite ι] (hG : InsertionPlot G)
    (a : ∀ x i, DecoratedTangle (b x i))
    (ha : ∀ i, DecoratedTanglePlot (fun x => a x i)) :
    DecoratedTanglePlot (fun x => (G x).insert (a x)) := by
  unfold DecoratedTanglePlot at *
  unfold InsertionPlot at hG
  filter_upwards [hG, eventually_all.mpr ha] with p k e
  have : T2Space (vec E).X := inferInstanceAs (T2Space E)
  exact k.insert_family p.cell.compact _ e

lemma InsertionPlot.subst [Finite ι] {κ : Type} {J : ι → Type}
    {r : ∀ i, J i → κ} {L : κ → Manifold.Collars.CollaredPiece 2}
    (hG : InsertionPlot G) (d : s → ∀ j, Background h (L j)) (hr : InputPartition r)
    (A : ∀ x i, Insertion (fun j => d x (r i j)) (b x i))
    (hA : ∀ i, InsertionPlot (fun x => A x i)) :
    InsertionPlot (fun x => (G x).subst (d x) hr (A x)) := by
  unfold InsertionPlot at *
  filter_upwards [hG, eventually_all.mpr hA] with p k e
  exact k.subst _ hr _ e

structure PlotStructure (X : Type) where
  admissible {n : ℕ} (P : OpenManifold n) {s : Set P.X} (f : s → X) : Prop
  const {n : ℕ} {P : OpenManifold n} {s : Set P.X} (x : X) : admissible P (fun _ : s => x)
  reparam {m n : ℕ} {P : OpenManifold m} {Q : OpenManifold n} {s : Set P.X} {t : Set Q.X}
    {f : t → X} {r : s → t} : admissible Q f → Reparam P Q r → admissible P (f ∘ r)

variable {X : Type}

def PlotStructure.plot (T : PlotStructure X) : Topology.AffinePlot X where
  Admissible {E} _ _ _ {s} _ f := T.admissible (vec E) (fun x : s => f x)
  const _ x := T.const x
  pull {E} _ _ _ {F} _ _ _ {s} {t} _ _ {f} {g} k a i e := by
    let r : s → t := fun x => ⟨_, i x.prop⟩
    rw [show (fun x : s => f x) = (fun y : t => g y) ∘ r from funext (fun x => e x.prop)]
    exact T.reparam k (reparam_of_affine a (fun _ => rfl))

lemma PlotStructure.segment (T : PlotStructure X) {hs : Cell s} {f : s → X} :
    T.plot.Segment hs f ↔ T.admissible (vec E) f := by
  constructor
  · rintro ⟨_, h, e⟩
    rw [← funext e]
    exact h
  · intro k
    obtain ⟨ρ, hρ⟩ := exists_retract hs.nonempty
    have e (x : s) : f (ρ x) = f x := congrArg _ (hρ x)
    exact ⟨f ∘ ρ, (congrArg (T.admissible _) (funext e)).mpr k, e⟩

lemma PlotStructure.valid (T : PlotStructure X) (hs : Cell s) {f : s → X} :
    T.plot.IsPlot f ↔ ∀ᶠ p in cover s, T.admissible (vec E) (f ∘ p.i) :=
  ⟨fun k => k.cover.mono fun _ => T.segment.mp,
   fun k => .of_cover hs (k.mono fun _ => T.segment.mpr)⟩

def Boundary.plotStructure (h : PhaseMode) (A : OpenManifold 2) : PlotStructure (Boundary h A) where
  admissible P _ f := BoundaryFamily P f
  const := BoundaryFamily.const
  reparam := BoundaryFamily.reparam

lemma Boundary.valid (hs : Cell s) {d : s → Boundary h A} :
    (Boundary.plotStructure h A).plot.IsPlot d ↔ BoundaryPlot d := PlotStructure.valid _ hs

end

end OAI.Geometry.Skein.PhasedTangle

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open EnhancedSewing OAI.Topology.HermitianLine FramedFamily OAI.Topology.AffinePlot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E}

variable {h : PhaseMode} {ι : Type} [Finite ι] {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
variable {b : s → ∀ i, Background h (M i)} {c : s → Background h N}

lemma InsertionPlot.of_forget
    {F : ∀ p, Insertion (b p) (c p)}
    (hf : InsertionPlot (fun p => (F p).forget))
    (a : ∀ p i, DecoratedTangle (b p i))
    (ha : ∀ i, DecoratedTanglePlot (fun p => a p i))
    (hz : DecoratedTanglePlot (fun p => (F p).insert (a p))) :
    InsertionPlot F := by
  unfold InsertionPlot DecoratedTanglePlot at *
  filter_upwards [hf, eventually_all.mpr ha, hz] with p k l m
  exact k.of_forget _ l m

lemma InsertionPlot.lift
    {F : ∀ p, Insertion (fun i => (b p i).forget) (c p).forget}
    (hf : InsertionPlot F)
    (a : ∀ p i, DecoratedTangle (b p i))
    (ha : ∀ i, DecoratedTanglePlot (fun p => a p i))
    {z : ∀ p, DecoratedTangle (c p)} (hz : DecoratedTanglePlot z)
    (e : ∀ p, (F p).insert (fun i => (a p i).forget) = (z p).forget) :
    ∃! G : ∀ p, Insertion (b p) (c p),
      InsertionPlot G ∧ ∀ p, (G p).forget = F p ∧ (G p).insert (a p) = z p := by
  choose G hg hu using (fun p => lift_insertion _ _ _ (e p))
  refine ⟨G, ⟨InsertionPlot.of_forget ?_ a ha ?_, hg⟩, fun _ h => funext fun p => hu p _ (h.2 p)⟩
  · rwa [funext fun p => (hg p).1]
  · rwa [funext fun p => (hg p).2]

end

end OAI.Geometry.Skein.PhasedTangle
