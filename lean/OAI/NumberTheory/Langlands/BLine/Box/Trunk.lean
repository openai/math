module

public import OAI.NumberTheory.Langlands.BLine.Box.TrunkDef
public import OAI.NumberTheory.Langlands.BLine.Dirichlet
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# The trunk and comparisons from the trunk

In a separated box the trunk sees all boundary vertices with positive weight.
We can test a weak subharmonic inequality from there by approaching the
boundary through the trunk (comparison near the vertices; no bound on the
outside of this region is needed).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BLine.Box

open Set Filter Topology
variable {K : Type*} [NontriviallyNormedField K] (b : Box K)

theorem trunk_eq :
    b.trunk = b.outer.opened ∩ ⋂ d ∈ b.holes, d.closedᶜ := by
  ext x
  simp [trunk, Disk.opened, Disk.closed]

theorem isOpen_trunk : IsOpen b.trunk :=
  b.trunk_eq ▸ b.outer.isOpen_opened.inter
    (isOpen_biInter_finset fun d _ ↦ d.compact_closed.isClosed.isOpen_compl)

theorem trunk_subset : b.trunk ⊆ b.set :=
  fun _ h ↦ ⟨h.1.le, fun d hd ↦ (h.2 d hd).le⟩

variable [IsUltrametricDist K]

theorem frontier_trunk_subset : frontier b.trunk ⊆ ↑b.bd := by
  intro x hx
  have hn : x ∉ b.trunk := fun h ↦ hx.2 (mem_interior_iff_mem_nhds.mpr (b.isOpen_trunk.mem_nhds h))
  rw [b.trunk_eq] at hn hx
  apply b.mem_bd.mpr
  by_cases h : x ∈ b.outer.opened
  · right
    have : x ∉ ⋂ d ∈ b.holes, d.closedᶜ := fun u ↦ hn ⟨h,u⟩
    simp only [mem_iInter, not_forall] at this
    obtain ⟨d, hd, hu⟩ := this
    have hy : x ∈ frontier d.closedᶜ :=
      ⟨closure_mono (inter_subset_right.trans (iInter₂_subset d hd)) hx.1,
       fun z ↦ hu (interior_subset z)⟩
    rw [frontier_compl, d.frontier_closed] at hy
    exact ⟨d, hd, (mem_singleton_iff.mp hy).symm⟩
  · left
    have hy : x ∈ frontier b.outer.opened :=
      ⟨closure_mono inter_subset_left hx.1, fun z ↦ h (interior_subset z)⟩
    rwa [b.outer.frontier_opened] at hy

theorem bd_subset_not_trunk : (b.bd : Set _) ⊆ b.trunkᶜ := by
  intro x h hx
  rcases b.mem_bd.mp h with rfl | ⟨d, hd, rfl⟩
  · exact hx.1.ne b.outer.g_c
  · exact (hx.2 d hd).ne d.g_c.symm

variable {b}

theorem Sep.bd_subset_closure_trunk (hs : b.Sep) : (b.bd : Set _) ⊆ closure b.trunk := by
  rw [b.trunk_eq]
  intro x h
  rcases b.mem_bd.mp h with rfl | ⟨d, hd, rfl⟩
  · rw [inter_comm]
    refine (isOpen_biInter_finset fun d _ ↦ ?_).inter_closure ⟨?_, b.outer.g_mem_closure_opened⟩
    · exact d.compact_closed.isClosed.isOpen_compl
    exact mem_iInter₂.mpr fun d hd ↦ not_le.mpr ((hs.inside d hd).2.trans_le (le_max_right _ _))
  · classical
    let s := b.outer.opened ∩ ⋂ e ∈ b.holes.erase d, e.closedᶜ
    have ho : IsOpen s := b.outer.isOpen_opened.inter
      (isOpen_biInter_finset fun e _ ↦ e.compact_closed.isClosed.isOpen_compl)
    have hds : d.g ∈ s := by
      refine ⟨max_lt (hs.inside d hd).1 (hs.inside d hd).2, mem_iInter₂.mpr ?_⟩
      intro e he
      obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
      refine not_le.mpr (lt_of_lt_of_le ?_ (le_max_left (dist d.c e.c) d.r))
      rw [dist_comm]
      exact hs.apart e he d hd hne
    refine closure_mono ?_ (ho.inter_closure ⟨hds, d.g_mem_closure_not_closed⟩)
    rintro y ⟨⟨ho', he⟩, hd'⟩
    refine ⟨ho', mem_iInter₂.mpr fun e hem ↦ ?_⟩
    by_cases h : e = d
    · subst e; exact hd'
    exact mem_iInter₂.mp he e (Finset.mem_erase.mpr ⟨h, hem⟩)

theorem isPreconnected_trunk (b : Box K) : IsPreconnected b.trunk := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let r := max (x b.outer.c) (y b.outer.c)
  let s (z : BLine K) := z.expand '' (Iio b.outer.r)
  have sub {z} (hz : z ∈ b.trunk) : s z ⊆ b.trunk := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨max_lt hz.1 hr, fun d hd ↦ (hz.2 d hd).trans_le (le_max_left _ _)⟩
  have mem (z) : z ∈ s z := ⟨_, b.outer.pos, expand_left z.rad_nonneg⟩
  have pc (z) : IsPreconnected (s z) :=
    isPreconnected_Iio.image _ z.continuous_expand.continuousOn
  have gr {z : BLine K} (h : z b.outer.c ≤ r) : gauss b.outer.c r ∈ s z :=
    ⟨_, max_lt hx.1 hy.1, expand_gauss h⟩
  exact ⟨s x ∪ s y, union_subset (sub hx) (sub hy), .inl (mem x), .inr (mem y),
    .union _ (gr (le_max_left _ _)) (gr (le_max_right _ _)) (pc x) (pc y)⟩

variable [IsAlgClosed K]

theorem Sep.weight_pos (hs : b.Sep) {x y : BLine K}
    (hx : x ∈ b.trunk) (hy : y ∈ b.bd) : 0 < b.weight x y := by
  classical
  by_contra! hn
  let φ z := if z = y then (-1 : ℝ) else 0
  let u := extend (b.interp φ)
  have eq {z} (hz : z ∈ b.trunk) : u z = -b.weight z y := by
    simp [u, b.extend_interp φ (b.trunk_subset hz), φ, mul_ite, hy]
  have un {z} (hz : z ∈ b.trunk) : u z ≤ 0 := by
    simpa [eq hz] using b.weight_nonneg (b.trunk_subset hz) y
  let U := {z ∈ b.trunk | u z < 0}
  let V := {z ∈ b.trunk | 0 ≤ u z}
  have opU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hu⟩
    exact inter_mem (b.isOpen_trunk.mem_nhds hz) <|
      (b.harmOn_interp φ _ (b.trunk_subset hz)).continuousAt.eventually
        (gt_mem_nhds hu)
  have opV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hu⟩
    have m : IsLocalMax u z := by
      filter_upwards [b.isOpen_trunk.mem_nhds hz] with _ hw using (un hw).trans hu
    filter_upwards [(b.harmOn_interp φ _ (b.trunk_subset hz)).strong_max m,
      b.isOpen_trunk.mem_nhds hz] with _ he hw using ⟨hw, hu.trans_eq he.symm⟩
  have incl : b.trunk ⊆ U ∪ V := by
    intro z hz
    exact (lt_or_ge (u z) 0).imp (And.intro hz) (And.intro hz)
  have hU : (b.trunk ∩ U).Nonempty := by
    have uy : u y < 0 := by simp [u, b.extend_interp_of_mem_bd φ hy, φ]
    obtain ⟨z, hz, hu⟩ := (mem_closure_iff_frequently.mp
      (hs.bd_subset_closure_trunk hy) |>.and_eventually
        ((b.harmOn_interp φ _ (b.bd_subset hy)).continuousAt.eventually (gt_mem_nhds uy))).exists
    exact ⟨z,hz,hz,hu⟩
  obtain ⟨z, _, h, h'⟩ := b.isPreconnected_trunk U V opU opV incl hU
    ⟨x, hx, hx, by simpa [eq hx] using hn⟩
  exact not_le.mpr h.2 h'.2

variable [CompleteSpace K]

/-- Boundary comparison approaching through the trunk, not requiring that
`f` be controlled on any larger region. -/
theorem trunk_compare {f : K → ℝ} (hf : WPSHOn b.trunk f)
    {c : BLine K → ℝ}
    (h : ∀ x ∈ b.bd, ∀ a, c x < a → ∀ᶠ z in x.cn, pt z ∈ b.trunk → f z ≤ a)
    {z : K} (hz : pt z ∈ b.trunk) :
    f z ≤ ∑ x ∈ b.bd, b.weight (pt z) x * c x := by
  classical
  let u := b.interp c
  have hu : HarmOn b.set u := b.harmOn_interp _
  rw [← b.extend_interp c (b.trunk_subset hz), (hu _ (b.trunk_subset hz)).extend_pt]
  apply le_of_forall_pos_le_add
  intro ε hε
  let v w := u w + ε
  have hv : HarmOn b.set v := hu.add (harmOn_const ε)
  let g w := if pt w ∈ b.trunk then max (f w) (v w) else v w
  have bd x (hx : x ∈ b.bd) : v =ᶠ[x.cn] g := by
    have ut : Tendsto u x.cn (𝓝 (c x)) := by
      rw [← b.extend_interp_of_mem_bd c hx]
      exact (hu _ (b.bd_subset hx)).tendsto
    filter_upwards [h x hx (c x + ε / 2) (by linarith),
      ut.eventually (lt_mem_nhds (show c x - ε/2 < c x by linarith))]
      with w hw hw'
    unfold g
    split
    · refine (max_eq_right ?_).symm
      unfold v
      linarith only [hw (by assumption), hw']
    · rfl
  have wg : WPSHOn b.set g := by
    intro x hx
    have wx := (hv _ hx).wpshAt
    by_cases hx' : x ∈ b.trunk
    · refine ((hf _ hx').max wx).congr ?_
      filter_upwards [tendsto_pt_cn x (b.isOpen_trunk.mem_nhds hx')] with _ hy using (ite_eq_left hy).symm
    refine wx.congr ?_
    by_cases hcl : x ∈ closure b.trunk
    · exact bd x (b.frontier_trunk_subset ⟨hcl, fun hh ↦ hx' (interior_subset hh)⟩)
    filter_upwards [tendsto_pt_cn x (isClosed_closure.isOpen_compl.mem_nhds hcl)] with _ hy
      using (ite_eq_right (fun h ↦ hy (subset_closure h))).symm
  refine le_trans (show f z ≤ g z from by simp [g, hz]) ?_
  exact wg.boundPSH.compare b (fun _ h ↦ h) v hv (fun x hx ↦ (bd x hx).symm.le) z
    (b.trunk_subset hz)

end OAI.NumberTheory.Langlands.BLine.Box
