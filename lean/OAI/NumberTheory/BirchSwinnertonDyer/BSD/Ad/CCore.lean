module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.HarmonicCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W
variable {S : Type} [MetricSpace S] [Surface S]
  {ι : Type}

/-- Operations for a configuration. -/
structure Solver (X : Type*) (H : Config S ι) where
  solve : (ι → X) → S → X
  j : (ι → X) → ℝ
  eq_disk (x) (i) : ∀ z ∈ (H.hole i).disk, solve x z = x i
  solve_const (a) : solve (fun _ => a) = fun _ => a
  j_const (a) : j (fun _ => a) = 0

variable {X : Type*} [MetricSpace X] {H : Config S ι}

/-- Depth-frozen flux approximation to the cost increment. -/
def frozen (H : Config S ι) (x y : ι → X) (u : S → X) (t : ℝ) (i : ι) : ℝ :=
  π / t * Real.circleAverage (fun z =>
    dist (y i) (u ((H.hole i).map z)) ^ 2 - dist (x i) (u ((H.hole i).map z)) ^ 2)
    0 (Real.exp t)

/-- Quantitative regularity and boundary flux. -/
structure Solver.Regular (k : Solver X H) (C δ : ℝ) : Prop where
  c_pos : 0 < C
  pos : 0 < δ
  room : H.Room (Real.exp δ)
  lip (x) (o : X) (D : ℝ) : (∀ i, dist (x i) o ≤ D) →
    ∀ s t, dist (k.solve x s) (k.solve x t) ≤ C * D * dist s t
  cost (x y) (o : X) (D d : ℝ) : (∀ i, dist (x i) o ≤ D) → (∀ i, dist (y i) o ≤ D) →
    (∀ i, dist (x i) (y i) ≤ d) → ∀ t ∈ Set.Ioo 0 δ,
    k.j y - k.j x ≤ (∑ᶠ i, frozen H x y (k.solve x) t i) + C * (d * D * t + d^2 / t)

end W

/-- W system in a complete CAT(0) space. -/
class WSpace (X : Type*) [MetricSpace X] [CAT0 X] [CompleteSpace X] where
  solver {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι) :
      W.Solver X H
  regular {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι) :
      ∃ C δ, (solver H).Regular C δ
  insertion {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι)
      {κ : Type} [Finite κ] [Nonempty κ] (i : κ ↪ ι) (x) :
      (solver (H.reindex i)).j (x ∘ i) ≤ (solver H).j x
  comparison {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι)
      {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
      {κ : Type} [Finite κ] [Nonempty κ] (G : Config T κ)
      (x y) (p : ℂ → S) (q : ℂ → T) (z : ℂ) :
      HolAt p z → p z ∈ H.free → HolAt q z → q z ∈ G.free →
      SubAt (fun ζ => dist ((solver H).solve x (p ζ)) ((solver G).solve y (q ζ))) z
  jensen {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι)
      {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
      {κ : Type} [Finite κ] [Nonempty κ] (G : Config T κ)
      (x : ι → κ → X) (z) :
      z ∈ G.free → SubAt (fun t => (solver H).j (fun i => (solver G).solve (x i) t)) z

namespace W
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]

section
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

/-- Solution field with the specified hole values. -/
def solve (H : Config S ι) (x : ι → X) : S → X :=
  (WSpace.solver H).solve x

/-- Cost of the hole data. -/
def j (H : Config S ι) (x : ι → X) : ℝ :=
  (WSpace.solver H).j x

variable (X) in
/-- Quantitative regularity and flux; keep track of uniformity through ultralimits. -/
abbrev Regular (H : Config S ι) (C δ : ℝ) : Prop :=
  (WSpace.solver (X:=X) H).Regular C δ

lemma solve_disk (H : Config S ι) (x : ι → X) (i) {z} (hz : z ∈ (H.hole i).disk) :
    solve H x z = x i := (WSpace.solver H).eq_disk x i z hz

@[simp] lemma solve_const (H : Config S ι) (a : X) :
    solve H (fun _ => a) = fun _ => a :=
  (WSpace.solver H).solve_const a

@[simp] lemma j_const (H : Config S ι) (a : X) :
    j H (fun _ => a) = 0 :=
  (WSpace.solver H).j_const a

variable (X) in
lemma regular (H : Config S ι) : ∃ C δ, Regular X H C δ :=
  WSpace.regular H

lemma j_reindex_le (H : Config S ι) {κ : Type} [Finite κ] [Nonempty κ] (i : κ ↪ ι)
    (x : ι → X) :
    j (H.reindex i) (x ∘ i) ≤ j H x := WSpace.insertion H i x

end

section
variable {R : Type} [TopologicalSpace R] [Surface R]

structure TestAt (f : R → X) (r : R) : Prop where
  continuousAt : ContinuousAt f r
  test {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι) (x : ι → X)
      (p : ℂ → R) (q : ℂ → S) (z : ℂ) :
      HolAt p z → p z = r → HolAt q z → q z ∈ H.free →
      SubAt (fun ζ => dist (f (p ζ)) (solve H x (q ζ))) z

/-- W germ. -/
def At (f : R → X) (r : R) : Prop := ∀ᶠ z in 𝓝 r, TestAt f z

def On (f : R → X) (u : Set R) : Prop := ∀ z ∈ u, At f z

variable {f : R → X} {r : R} {u : Set R}

lemma At.testAt (h : At f r) : TestAt f r :=
  h.self_of_nhds

lemma At.eventually (h : At f r) : ∀ᶠ z in 𝓝 r, At f z :=
  h.eventually_nhds

lemma At.continuousAt (h : At f r) : ContinuousAt f r :=
  h.testAt.continuousAt

lemma On.continuousOn (h : On f u) : ContinuousOn f u :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

lemma TestAt.congr (h : TestAt f r) {g} (he : f =ᶠ[𝓝 r] g) : TestAt g r := by
  refine ⟨h.continuousAt.congr he, ?_⟩
  rintro _ _ _ _ _ _ _ _ _ H x p q z hp rfl hq hq'
  refine (h.test H x p q z hp rfl hq hq').congr ?_
  exact (hp.continuousAt.eventually he).mono fun _ he' => congrArg (dist · _) he'

lemma At.congr (h : At f r) {g} (he : f =ᶠ[𝓝 r] g) : At g r :=
  h.mp (he.eventually_nhds.mono fun _ h' hr => hr.congr h')

lemma On.mono (h : On f u) {v} (hv : v ⊆ u) : On f v :=
  fun _ hx => h _ (hv hx)

lemma On.congr (h : On f u) (hu : IsOpen u) {g} (he : EqOn g f u) : On g u :=
  fun _ hx => (h _ hx).congr (he.symm.eventuallyEq_of_mem (hu.mem_nhds hx))

variable {Q : Type} [TopologicalSpace Q] [Surface Q]

lemma At.comp {p : Q → R} {z : Q} (h : At f (p z)) (hp : HolAt p z) : At (f ∘ p) z := by
  filter_upwards [hp.continuousAt.eventually h, hp.eventually] with y hy hp
  refine ⟨hy.continuousAt.comp hp.continuousAt, ?_⟩
  rintro _ _ _ _ _ _ _ _ _ H x a b w ha rfl
  exact hy.test H x (p ∘ a) b w (hp.comp ha) rfl

lemma On.comp {p : Q → R} {v} (h : On f u) (hp : HolOn p v) (hv : MapsTo p v u) :
    On (f ∘ p) v :=
  fun _ hx => (h _ (hv hx)).comp (hp _ hx)

end

abbrev disk := closedBall (0 : ℂ) 1
abbrev inner := ball (0 : ℂ) 1
abbrev edge := sphere (0 : ℂ) 1

/-- Continuous closed-disk map, W in the interior. -/
structure IsDisk (f : ℂ → X) : Prop where
  continuousOn : ContinuousOn f disk
  on : On f inner

lemma IsDisk.comp {f : ℂ → X} (h : IsDisk f) {p : ℂ → ℂ} (hc : ContinuousOn p disk)
    (hp : HolOn p inner) (hm : MapsTo p inner inner) (hm' : MapsTo p disk disk) :
    IsDisk (f ∘ p) :=
  ⟨h.continuousOn.comp hc hm', h.on.comp hp hm⟩

/-- W-extension of continuous boundary data. -/
def extend (b : ℂ → X) : ℂ → X :=
  @Classical.epsilon _ ⟨b⟩ fun f => IsDisk f ∧ EqOn f b edge

/-- W disk center of continuous boundary data. -/
def center (b : ℂ → X) : X := extend b 0

structure Stable (s : Set X) : Prop where
  closed : IsClosed s
  mix : MixClosed s
  center_mem {b : ℂ → X} : ContinuousOn b edge → MapsTo b edge s → center b ∈ s

attribute [class] Stable

/-- Continuous map preserving W disks. -/
structure Preserves (p : X → Y) : Prop where
  continuous : Continuous p
  disk {f} : IsDisk f → IsDisk (p ∘ f)

variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]

/-- Preserves W disks, two inputs. -/
structure Preserves₂ (p : X → Y → Z) : Prop where
  continuous : Continuous (Function.uncurry p)
  disk {f g} : IsDisk f → IsDisk g → IsDisk (fun z => p (f z) (g z))

/-! Closed-surface continuum energy. -/

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]

/-- Test lower bounds on continuum energy. The thin-hole sampling limit
will be the supremum over fixed coarse certificates. -/
inductive Certifies (f : S → X) : ℝ → Prop
| zero : Certifies f 0
| hole {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι)
    (x : ι → X) (t : ℝ) (pos : 0 < t) (room : H.Room (Real.exp (2*t)))
    (b : ι → ℝ) (bound : ∀ i z, ‖z‖ ≤ Real.exp (2*t) →
      dist (f ((H.hole i).map z)) (x i) ≤ b i) :
    Certifies f (j H x - (2*π/t) * ∑ᶠ i, (b i)^2)

/-- Continuum energy on a closed surface. Use on Lipschitz maps. -/
def energy (f : S → X) : ℝ := sSup {e | Certifies f e}


/-! Approximation theorem interface. We construct a universal sequence of
fixed stencils which samples boundary values and converges uniformly on the disk
to the disk extension. -/

structure Stencil where
  S : Type
  [metric : MetricSpace S]
  [surface : Surface S]
  [good : GoodMetric S]
  [compact : CompactSpace S]
  [connected : ConnectedSpace S]
  ι : Type
  [finite : Finite ι]
  [nonempty : Nonempty ι]
  H : Config S ι
  pick : ι → ℂ
  picks : ∀ i, pick i ∈ edge
  map : ℂ → S
  hol : HolOn map disk
  clean : MapsTo map disk H.free

attribute [instance] Stencil.metric Stencil.surface Stencil.good
  Stencil.compact Stencil.connected Stencil.finite Stencil.nonempty

def Stencil.apply (s : Stencil) (b : ℂ → X) : ℂ → X :=
  solve s.H (b ∘ s.pick) ∘ s.map

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
