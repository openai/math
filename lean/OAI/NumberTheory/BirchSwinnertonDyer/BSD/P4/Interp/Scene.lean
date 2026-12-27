module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exploration regions for propagation on covers

A scene in which to present estimates for interpolation on a tower of curves.
We travel using words in some fixed moves (typically deck transformations) on
a simply-connected domain over the punctured base curve at an archimedean
place. We will want to use a single such scene for infinitely many embeddings,
as regards certain fixed low-level data (marked points, target map).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace Propagation

open scoped BSD.Common.Analytic Topology

abbrev Emb := AlgebraicClosure ℚ →+* ℂ

def half : Set ℂ := {z | z.re < 1}

lemma isOpen_half : IsOpen half := isOpen_lt Complex.continuous_re continuous_const

lemma mem_half (z : ℂ) : z ∈ half ↔ ‖Complex.exp z‖ < Real.exp 1 := by
  rw [Complex.norm_exp, Real.exp_lt_exp]
  rfl

/-- Target morphism at an embedding. -/
def targetMorph {X : Sch Ω} {Y : Sch ℚ} (f : X ⟶ Y.bc (algebraMap ℚ Ω)) (σ : Emb) :
    X.bc σ ⟶ Y.bc (algebraMap ℚ ℂ) :=
  f.bc σ ≫ (Y.bcEq (Subsingleton.elim (σ.comp (algebraMap ℚ Ω)) _)).hom

section
variable {X : Sch (AlgebraicClosure ℚ)} {Y : Sch ℚ}
    (f : X ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))) (σ : Emb)

/-- Target map on analytic points. -/
def target : X.pt σ → Y.pts ℂ := (targetMorph f σ).onPts ℂ

lemma continuous_target : Continuous (target f σ) :=
  (targetMorph f σ).continuous_app _

lemma analytic_target {d : ℂ → X.pt σ} {z : ℂ} (h : X.AnalyticPtAt d z) :
    Y.AnalyticPtAt (target f σ ∘ d) z :=
  Sch.AnalyticPtAt.app (X := X.bc σ) (f := .id ℂ) (x := d) (a := z) h (targetMorph f σ)

lemma target_eq (x : X.pt σ) :
    target f σ x = Y.transport (Subsingleton.elim ..) (f.app σ x) := by
  suffices ∀ {a b : ℚ →+* ℂ} (h : a = b) (y : Y.pt a),
      (Y.bcEq h).hom.onPts ℂ y = Y.transport h y by exact this _ _
  rintro a _ rfl y
  rw [Sch.transport_rfl]
  rfl

lemma target_map (x : X.pts Ω) :
    target f σ (X.map σ rfl x) = Y.map σ (Subsingleton.elim ..) (f.onPts Ω x) := by
  rw [target_eq, f.naturality]
  exact Y.map_map _ rfl _ (Subsingleton.elim ..) _

end

structure IsPlot {X : Sch Ω} {τ : Emb} {D : Type} [TopologicalSpace D]
    (π : D → X.pt τ) (d : ℂ → D) (s : Set ℂ) : Prop where
  isOpen : IsOpen s
  cont : ContinuousOn d s
  an : ∀ z ∈ s, X.AnalyticPtAt (π ∘ d) z

structure Scene (T : Tower) where
  τ : Emb
  D : Type
  [topology : TopologicalSpace D]
  [sc : SimplyConnectedSpace D]
  [lpc : LocallyPathConnectedSpace D]
  π : D → T.O.pt τ
  cont : Continuous π
  local_plot (x : D) :
    ∃ d : ℂ → D, d 0 = x ∧ Filter.map d (𝓝 0) = 𝓝 x ∧ ∃ s, IsPlot π d s ∧ 0 ∈ s
  core : Set D
  compact : IsCompact core
  moves : Set (D → D)
  moves_finite : moves.Finite
  continuous_move : ∀ g ∈ moves, Continuous g
  π_move : ∀ g ∈ moves, ∀ x, π (g x) = π x
  cusps : Set (ℂ → D)
  cusps_finite : cusps.Finite
  cusps_plot : ∀ κ ∈ cusps, IsPlot π κ half
  cusps_extend : ∀ κ ∈ cusps, ∃ v : ℂ → T.C.pt τ,
    (∀ z ∈ Metric.ball 0 (Real.exp 1), T.C.AnalyticPtAt v z) ∧
    ∀ z ∈ half, T.j.app τ (π (κ z)) = v (Complex.exp z)

attribute [instance] Scene.topology Scene.sc Scene.lpc

namespace Scene
variable {T : Tower} (C : Scene T)

abbrev Word := List C.moves

instance : Finite C.moves := C.moves_finite
instance : Finite C.cusps := C.cusps_finite

def act : C.Word → C.D → C.D
  | [] => id
  | g :: l => g.val ∘ act l

@[simp] lemma act_nil (x : C.D) : C.act [] x = x := rfl

@[simp] lemma act_cons (g : C.moves) (l : C.Word) (x : C.D) :
    C.act (g :: l) x = g.val (C.act l x) := rfl

@[simp] lemma act_append (l k : C.Word) (x : C.D) :
    C.act (l ++ k) x = C.act l (C.act k x) := by
  induction l <;> simp_all

lemma continuous_act (l : C.Word) : Continuous (C.act l) := by
  induction l with
  | nil => exact continuous_id
  | cons g _ ih => exact (C.continuous_move g g.prop).comp ih

@[simp] lemma π_act (l : C.Word) (x : C.D) : C.π (C.act l x) = C.π x := by
  induction l with
  | nil => rfl
  | cons g _ ih => exact (C.π_move g g.prop _).trans ih

lemma plot_act (l : C.Word) {d : ℂ → C.D} {s} (h : IsPlot C.π d s) :
    IsPlot C.π (C.act l ∘ d) s := by
  refine ⟨h.isOpen, (C.continuous_act l).comp_continuousOn h.cont, ?_⟩
  simpa only [Function.comp_def, π_act] using h.an

def explore (N : ℝ) : Set C.D :=
  { y | ∃ l : C.Word, l.length ≤ N ∧ ∃ x, C.act l x = y ∧
    (x ∈ C.core ∨ ∃ κ ∈ C.cusps, ∃ z : ℂ, z.re ≤ 0 ∧ ‖z‖ ≤ N ∧ κ z = x) }

lemma core_mem {x : C.D} {N : ℝ} (h : x ∈ C.core) (hN : 0 ≤ N) :
    x ∈ C.explore N :=
  ⟨[], by simpa, x, rfl, Or.inl h⟩

lemma explore_mono {M N : ℝ} (h : M ≤ N) : C.explore M ⊆ C.explore N := by
  rintro _ ⟨l,hl,x,rfl,hx⟩
  refine ⟨l,hl.trans h,x,rfl,hx.imp id ?_⟩
  rintro ⟨κ,hκ,z,hz,hn,rfl⟩
  exact ⟨κ,hκ,z,hz,hn.trans h,rfl⟩

def Hol (v : C.D → ℂ) : Prop :=
  ∀ d s, IsPlot C.π d s → AnalyticOnNhd ℂ (v ∘ d) s

lemma Hol.continuous {C} {v : C.D → ℂ} (h : (C : Scene T).Hol v) : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨d,rfl,hmap,s,hp,h0⟩ := C.local_plot x
  rw [ContinuousAt, ← hmap, Filter.tendsto_map'_iff]
  exact (h d s hp 0 h0).continuousAt

/-- Charts for reading at the indicated low centers. -/
structure Mark (U : DivTable T) where
  r : ℝ
  pos : 0 < r
  d : U.I → ℂ → C.D
  plot (a) : IsPlot C.π (d a) (Metric.ball 0 r)
  pt (a) : C.π (d a 0) = T.O.map C.τ rfl (U.pt a)
  core (a) : Set.MapsTo (d a) (Metric.ball 0 r) C.core

/-- How to work on this scene at a given embedding. -/
structure Access (σ : Emb) where
  π : C.D → T.O.pt σ
  cont : Continuous π
  act (l : C.Word) (x) : π (C.act l x) = π x

attribute [simp] Access.act

variable {C} {σ : Emb} {U : DivTable T}

def Access.Visits (A : C.Access σ) (M : C.Mark U) : Prop :=
  ∀ a, A.π (M.d a 0) = T.O.map σ rfl (U.pt a)

end Scene

/-- Low-level part of the data (finite range). -/
structure Backdrop {T : Tower} (S : DivTable T) {ι : Type} (U : ι → DivTable T) where
  scene : Scene T
  source : scene.Mark S
  dest : ∀ i, scene.Mark (U i)

end Propagation
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
