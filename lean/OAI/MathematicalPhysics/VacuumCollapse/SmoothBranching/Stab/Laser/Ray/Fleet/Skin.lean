module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core

/-!
# Narrowing a packet

For probes we work with one-node fleets. The focus may require a
small neighborhood of the vertex; outside this ball the packet
can stay on narrow lanes. Here

* `wing a`: fundamental, regular lanes under the size cutoff `a`;
* `skin a`: wing and vertex ball (both open);
* `tree a`: also allow echoes.

For any `a > 0` we get a relative containment of *closures* for all
sufficiently small `b > 0` into `skin a`. For `tree` stay away from
the red ray. Echoes are disjoint when sufficiently narrow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section Size
variable {n : ℕ} {f : Fleet n}

lemma small_size (hw : 0 < f.width)
    {p : Label → Prop} (h : ∀ᶠ l in 𝓝 0, p l) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ l, f.size l ≤ a → p l := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h
  have hw2 := sq_pos_of_pos hw
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos (sq_pos_of_pos hε) hw2))] with a ha l hl
  have hlt : l.1 ^ 2 + rad l.2 ^ 2 < ε ^ 2 :=
    (div_lt_div_iff_of_pos_right hw2).mp (hl.trans_lt ha)
  apply h
  rw [dist_zero_right, Prod.norm_def, max_lt_iff]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [Real.norm_eq_abs, sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hlt
  · apply (norm_le_rad _).trans_lt
    exact lt_of_pow_lt_pow_left₀ 2 hε.le
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hlt)

lemma LocalOK.small_size (G : f.LocalOK)
    {p : Label → Prop} (h : ∀ᶠ l in 𝓝 0, p l) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ l, f.size l ≤ a → p l :=
  Fleet.small_size G.width_pos h

lemma size_zero (f : Fleet n) : f.size 0 = 0 := by simp [size]

end Size

variable (f : Fleet 1)

def wing (a : ℝ) : Set (V 4) :=
  {x | ∃ s l, f.On 0 s l x ∧ f.size l < a}

def skin (a : ℝ) : Set (V 4) :=
  f.wing a ∪ ball (f.node 0).event a

def tree (a : ℝ) : Set (V 4) :=
  {x | ∃ k, x - f.step k ∈ f.skin a}

lemma wing_mono : Monotone f.wing := by
  rintro a b h x ⟨s, l, hx, hl⟩
  exact ⟨s, l, hx, hl.trans_le h⟩

lemma skin_mono : Monotone f.skin :=
  fun _ _ h => union_subset_union (f.wing_mono h) (ball_subset_ball h)

lemma tree_mono : Monotone f.tree := by
  rintro a b h x ⟨k, hx⟩
  exact ⟨k, f.skin_mono h hx⟩

lemma wing_lanes (a) : f.wing a ⊆ f.lanes := by
  rintro x ⟨_, _, hx, -⟩
  exact hx.lanes

lemma wing_skin (a) : f.wing a ⊆ f.skin a := subset_union_left

lemma skin_tree (a) : f.skin a ⊆ f.tree a :=
  fun _ h => ⟨0, by simpa⟩

lemma mem_skin {a} (ha : 0 < a) : (f.node 0).event ∈ f.skin a :=
  Or.inr (mem_ball_self ha)

variable {f} {a b : ℝ} {x : V 4} {s : Half} {l : Label} {k : ℤ}

lemma add_mem_tree (hx : x ∈ f.tree a) (k) : x + f.step k ∈ f.tree a := by
  obtain ⟨j, h⟩ := hx
  exact ⟨j + k, by rwa [step_add, add_sub_add_right_eq_sub]⟩

lemma sub_mem_tree (hx : x ∈ f.tree a) (k) : x - f.step k ∈ f.tree a := by
  simpa [sub_eq_add_neg] using add_mem_tree hx (-k)

lemma On.wing (hx : f.On 0 s l x) (hl : f.size l < a) : x ∈ f.wing a :=
  ⟨s, l, hx, hl⟩

lemma Echo.tree (hx : f.Echo 0 k s l x) (hl : f.size l < a) : x ∈ f.tree a :=
  ⟨k, Or.inl ⟨s, l, hx, hl⟩⟩

namespace Geometry

variable (G : f.Geometry)
include G

lemma on_wing (hx : x ∈ f.wing a) :
    (∃ s, f.On 0 s (f.label x) x) ∧ f.size (f.label x) < a := by
  obtain ⟨s, l, h, hl⟩ := hx
  rw [G.on_label h]
  exact ⟨⟨s, h⟩, hl⟩

lemma closure_wing (ha : a < 16) (hf : x ∈ f.field) (hx : x ∈ closure (f.wing a)) :
    ∃ l, f.size l ≤ a ∧ ((∃ s, f.On 0 s l x) ∨ x = f.center 0 l.1) := by
  by_contra! hn
  have h : ∀ᶠ y in 𝓝 x, ∀ s l, f.On 0 s l y → a < f.size l :=
    eventually_all.mpr fun s =>
      G.off_tag hf ha (fun l hl => (hn l hl).1 s) (fun l hl => (hn l hl).2)
  obtain ⟨_, hy, s, l, hon, hlt⟩ := mem_closure_iff_nhds.mp hx _ h
  exact (hy s l hon).not_gt hlt

lemma closure_skin (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), closure (f.skin b) ∩ f.field ⊆ f.skin a := by
  have hc : ContinuousAt (fun l : Label => f.center 0 l.1) 0 :=
    (G.axis 0 0 (by simpa using G.maxT_pos)).cd_center.continuousAt.comp
      (x := 0) (f := fun l : Label => (f.node 0, l.1))
      (continuousAt_const.prodMk continuous_fst.continuousAt)
  have hm : ∀ᶠ l : Label in 𝓝 0, f.center 0 l.1 ∈ ball (f.node 0).event a :=
    hc (by simpa [center_zero] using ball_mem_nhds (f.node 0).event ha)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 16)),
    G.small_size hm] with b hb hb' hm' x hx
  rw [skin, closure_union] at hx
  rcases hx.1 with w | v
  · obtain ⟨l, hl, h⟩ := G.closure_wing hb' hx.2 w
    rcases h with ⟨s, on⟩ | rfl
    · exact Or.inl (on.wing (hl.trans_lt hb))
    · exact Or.inr (hm' _ hl)
  · exact Or.inr (closedBall_subset_ball hb (closure_ball_subset_closedBall v))

lemma wing_unique (hx : x ∈ f.wing a) (hy : x - f.step k ∈ f.wing b) :
    k = 0 := by
  obtain ⟨_, _, h, -⟩ := hx
  obtain ⟨_, _, h', -⟩ := hy
  exact (G.unique (show f.Echo _ _ _ _ _ from h') h.echo).2.1

lemma ball_diamond :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ball (f.node 0).event a ⊆ f.diamond 0 f.maxT := by
  have hx : (f.node 0).event ∈ f.diamond 0 f.maxT :=
    ⟨0, by simpa [dia, show sp (0 : V 4) = 0 from rfl] using G.maxT_pos, Port.Node.place_zero ..⟩
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp (G.diamond_open _ le_rfl) _ hx
  exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)).mono
    fun _ ha => (ball_subset_ball ha.le).trans h

lemma skin_field :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), f.skin a ⊆ f.field :=
  G.ball_diamond.mono fun _ h => union_subset
    ((f.wing_lanes _).trans f.lanes_subset_field) (h.trans (G.diamond_subset _))

lemma skin_unique :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∈ f.skin a, ∀ k, x - f.step k ∈ f.skin a → k = 0 := by
  filter_upwards [G.ball_diamond] with a h x hx k hy
  rcases hx with w | v <;> rcases hy with w' | v'
  · exact G.wing_unique w w'
  · obtain ⟨s, l, on, -⟩ := w
    have e : f.Echo 0 (-k) s l (x - f.step k) := by
      simpa [sub_eq_add_neg] using on.add (-k)
    exact neg_eq_zero.mp (G.own e (h v')).2
  · obtain ⟨_, _, on, -⟩ := w'
    exact (G.own (show f.Echo _ k _ _ _ from on) (h v)).2
  · exact (G.diamond_unique (h v') (j := 0) (by simpa using h v)).2

lemma finite_skin (hl : f.LocFinite x) (a) :
    ∃ K : Set ℤ, K.Finite ∧ ∀ᶠ y in 𝓝 x, ∀ k, y - f.step k ∈ f.skin a → k ∈ K := by
  obtain ⟨K, hK, hf⟩ := hl
  let c := (f.node 0).event 0
  let lo := ⌈(x 0 - 1 - c - a) / f.P⌉
  let hi := ⌊(x 0 + 1 - c + a) / f.P⌋
  refine ⟨_, hK.union (finite_Icc lo hi), ?_⟩
  filter_upwards [hf, (continuous_apply (0 : Fin 4)).continuousAt
    (ball_mem_nhds (x 0) zero_lt_one)] with y hy hn k h
  rcases h with w | v
  · obtain ⟨_, _, on, -⟩ := w
    exact Or.inl (hy (show f.Echo _ k _ _ _ from on))
  · have h₁ : |y 0 - x 0| < 1 := hn
    have h₂ : |y 0 - k * f.P - c| < a :=
      (dist_le_pi_dist (y - f.step k) _ 0).trans_lt v
    obtain ⟨l, u⟩ := abs_lt.mp h₁
    obtain ⟨l', u'⟩ := abs_lt.mp h₂
    exact Or.inr ⟨Int.ceil_le.mpr ((div_le_iff₀ G.P_pos).mpr (by linarith only [l, u'])),
      Int.le_floor.mpr ((le_div_iff₀ G.P_pos).mpr (by linarith only [u, l']))⟩

lemma closure_tree (hl : f.LocFinite x) (hx : x ∈ closure (f.tree a)) :
    ∃ k, x - f.step k ∈ closure (f.skin a) := by
  obtain ⟨K, hK, hf⟩ := G.finite_skin hl a
  by_contra! hn
  have near : ∀ᶠ y in 𝓝 x, ∀ k ∈ K, y - f.step k ∉ f.skin a := by
    refine hK.eventually_all.mpr fun k _ => ?_
    exact (tendsto_id.sub tendsto_const_nhds).eventually
      (not_frequently.mp (mem_closure_iff_frequently.not.mp (hn k)))
  apply (mem_closure_iff_frequently.mp hx)
  filter_upwards [hf, near] with y hy hy'
  rintro ⟨k, hk⟩
  exact hy' k (hy _ hk) hk

end Geometry

namespace Full

variable {m : ℕ} {red : Set (V 4)} (G : f.Full m red)
include G

lemma wing_open (a) : IsOpen (f.wing a) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨s, l, h, hl⟩
  have cx : ContinuousAt (f.size ∘ f.label) x :=
    (f.cd_size (m := ∞)).continuous.continuousAt.comp
      (G.smooth.label h.lanes h.field).continuousAt
  have hx : (f.size ∘ f.label) x < a := by rwa [Function.comp_apply, G.on_label h]
  filter_upwards [G.near_on h, cx (gt_mem_nhds hx)] with y hy hy' using hy.wing hy'

lemma skin_open (a) : IsOpen (f.skin a) :=
  (G.wing_open a).union isOpen_ball

lemma tree_open (a) : IsOpen (f.tree a) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨k, hx⟩
  have e := (tendsto_id.sub tendsto_const_nhds).eventually ((G.skin_open a).eventually_mem hx)
  exact e.mono fun _ hy => ⟨k, hy⟩

lemma closure_tree_subset (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), closure (f.tree b) ∩ (f.field \ red) ⊆ f.tree a := by
  filter_upwards [G.closure_skin ha] with b hb x hx
  obtain ⟨k, h⟩ := G.closure_tree (G.finite hx.2) hx.1
  exact ⟨k, hb ⟨h, by simpa [sub_eq_add_neg, ← step_neg] using hx.2.1⟩⟩

end Full

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet
