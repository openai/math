module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIJointTipEscape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManTendsMetric
public import Mathlib.Order.Filter.Ultrafilter.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Local profiles for the conformal tip obstruction

Interface (`Frames`). Top magnification in a continuous extension chart, down a
shrinking end. In the chart the cones smoothly *needn't* converge, but they
converge continuously to the Minkowski cone. Place local physical frames by
exponential charts normalized on each small chart-ball. The key local step:
control on all smaller balls gives local compactness, even for unbounded boosts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions

abbrev X := V 4
abbrev Matrix4 := Mat 4 4
abbrev Field := X → Matrix4

/-- A region in cylinder coordinates; g is the physical metric. -/
structure Cell where
  g : Field
  U : Set X

abbrev Cell.lor (c : Cell) := Lor.ofSlice c.g

def Cell.Regular (c : Cell) :=
  c.lor.Regular ∞ c.U ∧ ∀ x ∈ c.U, Sliced (c.g x)

/-- Coordinate magnification of a chart. -/
structure Zoom where
  f : X → X
  h : Lor (flat 4)
  U : Set X

def Zoom.In (c : Cell) (z : Zoom) :=
  z.h.GoodOn z.U ∧ z.h.ConEmb c.lor z.U c.U z.f

/-- Coordinate choice (exp, log). -/
structure Device where
  exp : X → X → X
  log : X → X → X
  δ : ℝ

/-- A frame weighted by a length scale. -/
structure Frame where
  p : X
  A : Matrix4
  len : ℝ

def Frame.emit (d : Device) (b : Frame) (x : X) := d.exp b.p (b.A *ᵥ x)
def Frame.read (d : Device) (b : Frame) (x : X) := b.A⁻¹ *ᵥ d.log b.p x

def Frame.metric (c : Cell) (d : Device) (b : Frame) : Field :=
  (b.len ^ 2)⁻¹ • Coord.pullback (b.emit d) c.g

structure Frame.Valid (c : Cell) (b : Frame) : Prop where
  positive : 0 < b.len
  det : b.A.det ≠ 0
  cone : (c.lor.cone b.p).pull b.A = (Cone.minkowski 4).scale (b.len ^ 2)
  height : ‖b.A‖ ≤ 1

/-- Good chart-ball: in some such frame the unit map is δ-close to identity. -/
def Good (c : Cell) (d : Device) (f : X → X) (y : X) (r : ℝ) :=
  ∃ b : Frame, b.p = f y ∧ b.Valid c ∧ ∀ w : X, ‖w‖ ≤ 1 →
    d.exp b.p (d.log b.p (f (y + r • w))) = f (y + r • w) ∧
    ‖b.read d (f (y + r • w)) - w‖ ≤ d.δ

/-- On a neighborhood, convergence of the chart cones. -/
def FlatNear (l : Filter ℕ) (z : ℕ → Zoom) (y : X) :=
  ∀ᶠ x in 𝓝 y, (∀ᶠ p in l ×ˢ 𝓝 x, p.2 ∈ (z p.1).U) ∧
    Tendsto (fun p => (z p.1).h.cone p.2) (l ×ˢ 𝓝 x) (𝓝 (Cone.minkowski 4))

def GoodNear (c : Cell) (d : Device) (l : Filter ℕ) (z : ℕ → Zoom) (y : X) :=
  ∃ r > 0, ∀ᶠ p in l ×ˢ 𝓝 y, ∀ t ∈ Ioc 0 r, Good c d (z p.1).f p.2 t

/-- Viewing the cylinder metrics in translated coordinates, dividing by length-unit squared. -/
structure Window where
  a : ℕ → ℝ
  L : ℕ → ℝ
  g : Field

def Window.shift (w : Window) (i : ℕ) : X := tx (w.a i) 0
def Window.localize (c : Cell) (w : Window) (i : ℕ) : Field :=
  Coord.window c.g (w.a i) (w.L i)

def Window.Good (c : Cell) (l : Filter ℕ) (w : Window) (p : X) :=
  (∀ᶠ i in l, 0 < w.L i) ∧
  (∀ᶠ q in l ×ˢ 𝓝 p, w.shift q.1 + q.2 ∈ c.U) ∧
  ∀ᶠ x in 𝓝 p, TendsCAt 20 l (w.localize c) w.g x ∧ Sliced (w.g x)

/-- A local limiting chart. -/
structure Patch where
  b : ℕ → Frame
  /-- coordinates in frame (limit) -/
  H : X → X
  /-- metric in frame (limit) -/
  m : Field
  /-- projection from frame coordinates to translated cylinder (limit) -/
  P : X → X

def Patch.coords (d : Device) (z : ℕ → Zoom) (s : Patch) (i : ℕ) : X → X :=
  (s.b i).read d ∘ (z i).f

def Patch.proj (d : Device) (w : Window) (s : Patch) (i : ℕ) (u : X) : X :=
  (s.b i).emit d u - w.shift i

def Patch.metric (c : Cell) (d : Device) (s : Patch) (i : ℕ) : Field :=
  (s.b i).metric c d

/-- Zero-height case: normalized frame chart and transitions behave like
flat normal coordinates, on all bounded sets. Here p denotes the limit
of the translated centers in the window. -/
structure Patch.Small (d : Device) (l : Filter ℕ) (w : Window) (p : X) (s : Patch) : Prop where
  metric : ∀ᶠ x in 𝓝 (0 : X), s.m x = eta 4
  short : ∀ᶠ q in l ×ˢ 𝓝 p, let x := w.shift q.1 + q.2; let b := s.b q.1;
    d.exp b.p (d.log b.p x) = x
  first (u : X) :
    Tendsto
      (fun q => let b := s.b q.1; ‖b.A‖⁻¹ • (b.emit d q.2 - b.p - b.A *ᵥ q.2))
      (l ×ˢ 𝓝 u) (𝓝 0)
  /-- Changing center: read new short cylinder logs as coordinate differences,
  in the new frame (at the new center) given by the differential of the chart. -/
  recenter (a : ℕ → X) (u : X)
    (ha : Tendsto (fun i => a i - w.shift i) l (𝓝 p))
    (hu : Tendsto (fun i => (s.b i).read d (a i)) l (𝓝 u)) :
    ∃ B : ℕ → Matrix4, (∀ᶠ i in l, (B i).det ≠ 0) ∧
    ∀ (ι : Type) (L : Filter ι) (n : ι → ℕ) (x : ι → X), Tendsto n L l →
      Tendsto (fun i => x i - w.shift (n i)) L (𝓝 p) → ∀ v,
      (Tendsto (fun i => (s.b (n i)).read d (x i)) L (𝓝 v) ↔
       Tendsto (fun i => (B (n i))⁻¹ *ᵥ d.log (a (n i)) (x i)) L (𝓝 (v - u)))

structure Patch.Valid (c : Cell) (d : Device) (l : Filter ℕ) (z : ℕ → Zoom)
    (y : X) (w : Window) (p : X) (s : Patch) : Prop where
  frame : ∀ᶠ i in l, (s.b i).p = (z i).f y ∧ (s.b i).Valid c ∧
    (s.b i).emit d 0 = (z i).f y ∧
    jacmat ((s.b i).emit d) 0 = (s.b i).A
  /-- Continuous (not derivative) convergence of coordinate maps.
  The original diffeo is the emission of those coordinates. -/
  read : ∀ᶠ x in 𝓝 y,
    Tendsto (fun q => s.coords d z q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (s.H x))
  emit : ∀ᶠ q in l ×ˢ 𝓝 y, (s.b q.1).emit d (s.coords d z q.1 q.2) = (z q.1).f q.2 ∧
    ContDiffAt ℝ 1 (s.coords d z q.1) q.2
  center : s.H y = 0
  /-- Conformality of the limit. -/
  conf : ∀ᶠ x in 𝓝 y,
    ContDiffAt ℝ 4 s.H x ∧ (jacmat s.H x).det ≠ 0 ∧
    ∃ r > 0, (Cone.ofSlice (s.m (s.H x))).pull (jacmat s.H x) = (Cone.minkowski 4).scale r
  /-- Smooth convergence of metric and frame-chart. -/
  metric : ∀ᶠ u in 𝓝 0, TendsCAt 4 l (s.metric c d) s.m u ∧ Sliced (s.m u)
  proj : ∀ᶠ u in 𝓝 0, TendsCAt 4 l (s.proj d w) s.P u
  origin : s.P 0 = p
  mink : s.m 0 = eta 4
  small : Tendsto (fun i => (s.b i).A) l (𝓝 0) → s.Small d l w p

structure Device.Valid (c : Cell) (d : Device) : Prop where
  positive : 0 < d.δ
  /-- For a single chart with close enough cone, all sufficiently small balls
  are good (continuity of derivative). No uniformity across charts. -/
  tiny : ∀ᶠ g in 𝓝 (Cone.minkowski 4), ∀ (z : Zoom), z.In c → ∀ y ∈ z.U, z.h.cone y = g →
    ∃ r > 0, ∀ᶠ x in 𝓝 y, ∀ t ∈ Ioc 0 r, Good c d z.f x t
  /-- Given a neighborhood with uniformly good balls, extract a local patch. -/
  patch : ∀ (u : Ultrafilter ℕ) (z : ℕ → Zoom) (y : X),
    (∀ᶠ i in u, (z i).In c) → FlatNear u z y → GoodNear c d u z y →
    ∀ (w : Window) (p : X), w.Good c u p →
    Tendsto (fun i => (z i).f y - w.shift i) u (𝓝 p) →
    ∃ s : Patch, s.Valid c d u z y w p

class Frames : Prop where
  device : ∀ (c : Cell), c.Regular → ∃ d : Device, d.Valid c

/-! ## Topological lemma for local profile images -/

variable {E F ι : Type*} [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
  {l : Filter ι} {a : ι → E → F} {f : E → F}

private lemma avoid_image {K : Set E} (k : IsCompact K)
    (h : ∀ x ∈ K, Tendsto (fun q => a q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (f x))) {y : F}
    (hy : y ∉ f '' K) : ∀ᶠ q in l ×ˢ 𝓝 y, q.2 ∉ a q.1 '' K := by
  simp only [mem_image, not_exists, not_and]
  refine k.eventually_all fun x hx => ?_
  exact (((h x hx).comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)).prodMk_nhds
    (tendsto_snd.comp tendsto_fst)).eventually
      ((continuousAt_fst.ne_iff_eventually_ne continuousAt_snd).mp
        (show (f x, y).1 ≠ (f x, y).2 from fun e => hy ⟨x, hx, e⟩))

/-- Local openness passes to a limit if the fiber remains isolated. The
neighborhood in the image works on the entire tail. -/
lemma image_near_limit [LocallyCompactSpace E] [LocallyConnectedSpace F] [l.NeBot] {x : E}
    (t : ∀ᶠ z in 𝓝 x, Tendsto (fun q => a q.1 q.2) (l ×ˢ 𝓝 z) (𝓝 (f z)))
    (m : ∀ᶠ q in l ×ˢ 𝓝 x, map (a q.1) (𝓝 q.2) = 𝓝 (a q.1 q.2))
    (iso : ∀ᶠ z in 𝓝 x, f z = f x → z = x)
    {U : Set E} (u : U ∈ 𝓝 x) :
    (∀ᶠ q in l ×ˢ 𝓝 (f x), q.2 ∈ a q.1 '' U) ∧ f '' U ∈ 𝓝 (f x) := by
  obtain ⟨P, hP, Q, hQ, m⟩ := eventually_prod_iff.mp m
  obtain ⟨K, ⟨nk, k⟩, sub⟩ := (compact_basis_nhds x).mem_iff.mp
    (inter_mem u (t.and (hQ.and iso)))
  have tx := t.self_of_nhds.comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  have xi := mem_interior_iff_mem_nhds.mpr nk
  -- Keep off the image of the boundary.
  have bd := avoid_image (k.diff isOpen_interior) (fun z hz => (sub hz.1).2.1)
    (show f x ∉ f '' (K \ interior K) from fun ⟨_, hz, e⟩ =>
      hz.2 (by rw [(sub hz.1).2.2.2 e]; exact xi))
  obtain ⟨S, hS, W, hW, miss⟩ := mem_prod_iff.mp bd
  obtain ⟨V, hv, conn, vw⟩ := locallyConnectedSpace_iff_connected_subsets.mp
    inferInstance (f x) W hW
  have hit : ∀ᶠ i in l, V ⊆ a i '' K := by
    filter_upwards [hP, hS, tx hv] with i pi si vi
    have mi z (hz : z ∈ K) : map (a i) (𝓝 z) = 𝓝 (a i z) := m pi (sub hz).2.2.1
    have c := (k.image_of_continuousOn (f := a i)
      (fun z hz => (show ContinuousAt (a i) z from (mi z hz).le).continuousWithinAt)).isClosed
    have op : IsOpen (a i '' interior K) := by
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [← mi z (interior_subset hz)]
      exact image_mem_map (isOpen_interior.mem_nhds hz)
    have s := image_mono (f := a i) (interior_subset (s := K))
    refine (conn.subset_left_of_subset_union op c.isOpen_compl (disjoint_compl_right.mono_left s)
      ?_ ⟨_, vi, x, xi, rfl⟩).trans s
    intro y hy
    by_cases e : y ∈ a i '' K
    · obtain ⟨z, hz, rfl⟩ := e
      exact .inl ⟨z, by_contradiction fun he => @miss (i, a i z)
        ⟨si, vw hy⟩ ⟨z, ⟨hz, he⟩, rfl⟩, rfl⟩
    · exact .inr e
  have ku : K ⊆ U := fun _ hz => (sub hz).1
  refine ⟨eventually_prod_iff.mpr ⟨_, hit, _, eventually_mem_set.mpr hv,
    fun {_} hi {_} hy => image_mono ku (hi hy)⟩, mem_of_superset hv ?_⟩
  intro y hy
  apply image_mono ku
  by_contra miss'
  obtain ⟨i, hi, hn⟩ := (hit.and (avoid_image k (fun z hz => (sub hz).2.1) miss').curry).exists
  exact hn.self_of_nhds (hi hy)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
