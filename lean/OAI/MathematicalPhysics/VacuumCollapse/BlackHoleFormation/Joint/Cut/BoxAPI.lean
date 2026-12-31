module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Box
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin.Color
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry

/-!
# Box causality and convergence (interface)

`BoxTheory` contains:
* consequences of double-null gauge for causality;
* the compact paint, continuous last cut, and transfer of split colors
  to feet of its arrival paths;
* stability under continuous metric convergence on the closed core
  and compact convergence of gate seeds (in particular, feet colors persist).

Use with `[BoxTheory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

namespace Box

variable {ι : Type}

structure MetricConv (l : Filter ι) (A : ι → Box) (B : Box) : Prop where
  same : ∀ᶠ i in l, (A i).G = B.G ∧ (A i).last = B.last
  mat : ∀ x ∈ B.core,
    Tendsto (fun p => (A p.1).g.mat p.2) (l ×ˢ 𝓝[B.core] x) (𝓝 (B.g.mat x))
  label : ∀ q : ℝ × sph 2, q.1 < B.last →
    Tendsto (fun p => (A p.1).label p.2) (l ×ˢ 𝓝 q) (𝓝 (B.label q))

structure Converges (l : Filter ι) (A : ι → Box) (B : Box) : Prop extends MetricConv l A B where
  ref_good : B.Good
  eventually_good : ∀ᶠ i in l, (A i).Good
  gate : Gate.Converges B.G B.last l (fun i => (A i).seeds) B.seeds

variable {B : Box} {x : V 4} {t : ℝ}

lemma Regular.good (h : B.Regular) (k : Gate.Valid B.G B.last B.seeds) : B.Good :=
  ⟨h, k.mem, k.compact, k.late⟩

lemma Regular.face_mem (h : B.Regular) (ht : t ≤ B.last) (θ : sph 2) :
    B.face t θ ∈ B.core :=
  ((h.charts t ht).mapsTo (mem_univ θ)).1

lemma Regular.t_face (h : B.Regular) (ht : t ≤ B.last) (θ : sph 2) :
    Far.t (B.face t θ) = t :=
  ((h.charts t ht).mapsTo (mem_univ θ)).2.2

lemma regularAt (hx : x ∈ B.domain) : B.RegularAt x :=
  interior_subset hx

lemma Regular.atCore (h : B.Regular) (hx : x ∈ B.core) : B.RegularAt x :=
  regularAt (h.through hx)

lemma isClosed_core (B : Box) : IsClosed B.core := Far.isClosed_core ..

lemma mem_core_of_painted (hx : x ∈ B.painted) : x ∈ B.core := by
  obtain ⟨_, _, c⟩ := hx
  exact c.right_mem

lemma painted_of_causal {y : V 4} (hx : x ∈ B.painted) (c : B.Causal x y) :
    y ∈ B.painted := by
  obtain ⟨z, hz, c₀⟩ := hx
  exact ⟨z, hz, c₀.trans c⟩

end Box

class BoxTheory : Prop where
  -- Regular
  domain_reg {B : Box} (h : B.Regular) : B.g.Regular 1 B.domain
  c2_reg {B : Box} (h : B.Regular) : B.g.Regular 2 (B.domain ∩ {x | 0 < x 0})
  causal_core {B : Box} (h : B.Regular) {x y : V 4} (hx : x ∈ B.core) (hy : y ∈ B.core)
    (c : B.g.Causal B.domain x y) : B.Causal x y
  chron_core {B : Box} (h : B.Regular) {x y : V 4} (hx : x ∈ B.core) (hy : y ∈ B.core)
    (c : B.g.Chron B.domain x y) : B.Chron x y
  convex {B : Box} (h : B.Regular) {x y z : V 4} (hx : x ∈ B.core) (hz : z ∈ B.core)
    (c : B.g.Causal B.domain x y) (d : B.g.Causal B.domain y z) : y ∈ B.core
  y_anti_domain {B : Box} (h : B.Regular) {x y : V 4} (c : B.g.Causal B.domain x y) :
    Far.y y ≤ Far.y x
  temporal_domain {B : Box} (h : B.Regular) : B.g.TemporalOn (Far.t - Far.y) B.domain
  pushUp {B : Box} (h : B.Regular) : B.g.PushUp B.core
  t_mono {B : Box} (h : B.Regular) {x y : V 4} (c : B.Causal x y) : Far.t x ≤ Far.t y
  y_anti {B : Box} (h : B.Regular) {x y : V 4} (c : B.Causal x y) : Far.y y ≤ Far.y x
  temporal {B : Box} (h : B.Regular) : B.g.TemporalOn (Far.t - Far.y) B.core
  causal_vertical {B : Box} (h : B.Regular) {x y : V 4} (hx : x ∈ B.core)
    (hy : y ∈ B.core) (he : sp x = sp y) (hle : y 0 ≤ x 0) : B.Causal x y
  compact_late {B : Box} (h : B.Regular) (t : ℝ) :
    IsCompact (B.core ∩ {x | t ≤ Far.t x})
  closed_causal {B : Box} (h : B.Regular) :
    IsClosed {p : V 4 × V 4 | B.Causal p.1 p.2}
  continuousAt_face {B : Box} (h : B.Regular) (p : ℝ × sph 2) (hp : p.1 ≤ B.last) :
    ContinuousAt (fun q : ℝ × sph 2 => B.face q.1 q.2) p
  causal_face {B : Box} (h : B.Regular) {s t : ℝ} {θ θ' : sph 2}
    (hs : s ≤ B.last) (ht : t ≤ B.last) :
    B.Causal (B.face s θ) (B.face t θ') ↔ s ≤ t ∧ θ = θ'
  shortcut {B : Box} (h : B.Regular) {s t : ℝ} {θ : sph 2} {x : V 4}
    (hx : 0 < x 0) (c : B.Causal x (B.face s θ)) (lt : s < t) (ht : t ≤ B.last) :
    B.Chron x (B.face t θ)

  approach {B : Box} (h : B.Regular) {x y : V 4} (hx : 0 < x 0)
    (c : B.Causal x y) (n : ¬ B.Chron x y) :
    ∃ᶠ z in 𝓝 y, 0 < z 0 ∧ B.Causal x z ∧ B.Causal z y

  -- Good
  cut_lt {B : Box} (h : B.Good) (θ : sph 2) : B.cut θ < B.last
  painted_face {B : Box} (h : B.Good) {t : ℝ} (ht : t ≤ B.last) (θ : sph 2) :
    B.face t θ ∈ B.painted ↔ B.cut θ ≤ t
  continuous_cut {B : Box} (h : B.Good) : Continuous B.cut
  compact_painted {B : Box} (h : B.Good) : IsCompact B.painted
  not_chron_corner {B : Box} (h : B.Good) {z : V 3} (hz : z ∈ B.seeds) (θ : sph 2) :
    ¬ B.Chron (B.entry z) (B.corner θ)
  colors {B : Box} (h : B.Good) (s : ∃ C, Twin.Bicolor B.last B.seeds C) : B.Colors

  -- Converges
  upper_painted {ι : Type} {l : Filter ι} {A : ι → Box} {B : Box}
    (h : Box.Converges l A B) (U : Set (V 4)) (ho : IsOpen U) (hU : B.painted ⊆ U) :
    ∀ᶠ i in l, (A i).painted ⊆ U
  stable_retained {ι : Type} {l : Filter ι} {A : ι → Box} {B : Box}
    (h : Box.Converges l A B) {x : V 4} (hx : x ∈ B.retained) :
    ∀ᶠ p in l ×ˢ 𝓝[B.core] x, p.2 ∈ (A p.1).retained
  stable_black {ι : Type} {l : Filter ι} {A : ι → Box} {B : Box}
    (h : Box.Converges l A B) {x : V 4} (hx : x ∈ B.black) :
    ∀ᶠ p in l ×ˢ 𝓝[B.core] x, p.2 ∈ (A p.1).black
  stable_colors {ι : Type} {l : Filter ι} {A : ι → Box} {B : Box}
    (h : Box.Converges l A B) (s : B.Colors) : ∀ᶠ i in l, (A i).Colors

namespace Box.Regular
export BoxTheory (domain_reg c2_reg causal_core chron_core pushUp t_mono y_anti temporal
  causal_vertical compact_late closed_causal continuousAt_face causal_face shortcut
  convex y_anti_domain temporal_domain approach)
end Box.Regular

namespace Box.Good
export BoxTheory (cut_lt painted_face continuous_cut compact_painted not_chron_corner
  colors)

variable [BoxTheory] {B : Box}

lemma corner_painted (h : B.Good) (θ : sph 2) : B.corner θ ∈ B.painted :=
  (h.painted_face (h.cut_lt θ).le θ).mpr le_rfl

lemma not_chron (h : B.Good) {z : V 3} (hz : z ∈ B.seeds) (θ : sph 2) :
    ¬ B.g.Chron B.domain (B.entry z) (B.corner θ) :=
  fun c => h.not_chron_corner hz θ
    (h.chron_core (h.seed_mem hz) (h.face_mem (h.cut_lt θ).le θ) c)

lemma feet_nonempty (h : B.Good) (θ : sph 2) : (B.feet θ).Nonempty :=
  h.corner_painted θ

lemma continuous_corner (h : B.Good) : Continuous B.corner :=
  continuous_iff_continuousAt.mpr fun θ =>
    (h.continuousAt_face _ (h.cut_lt θ).le).comp (h.continuous_cut.continuousAt.prodMk
      continuousAt_id)

end Box.Good

namespace Box.Converges
export BoxTheory (upper_painted stable_retained stable_black stable_colors)
end Box.Converges

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut
