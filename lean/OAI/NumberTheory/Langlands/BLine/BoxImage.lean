module

public import OAI.NumberTheory.Langlands.BLine.Direction
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Boxes are topological

Their defining constraints (exclusions of directions at strict vertices)
transport locally under a change of chart. The whole image misses the
corresponding directions by connectedness. Excluding just these in an
enclosing box yields no extra points, again by connectedness.

Thus an open-embedding change of chart sends any box in its source onto
a box.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
variable (e : OpenPartialHomeomorph (BLine K) (BLine K)) {x : BLine K} {U V : Set (BLine K)}

theorem Direction.map_imp (hx : x ∈ e.source) (h : Direction x U) :
    ∃ V, Direction (e x) V ∧ ∀ᶠ y in 𝓝 x, y ∈ U → e y ∈ V := by
  obtain ⟨D, hxD, hD⟩ := exists_box (e.open_source.mem_nhds hx)
  have hconn := h.isPreconnected (interior_subset hxD)
  rw [mem_interior_iff_mem_nhds] at hxD
  obtain ⟨y, hyU, hyD⟩ := (h.frequently.and_eventually hxD).exists
  have hne (z) (hz : z ∈ U ∩ D.set) : e z ≠ e x := fun he =>
    h.notMem ((e.injOn (hD hz.2) hx he) ▸ hz.1)
  obtain ⟨V, g, hyV⟩ := exists_direction (hne y ⟨hyU, hyD⟩)
  have sub : e '' (U ∩ D.set) ⊆ V := by
    refine g.subset (hconn.image _ (e.continuousOn.mono fun _ hz => hD hz.2))
      ⟨_, ⟨y, ⟨hyU, hyD⟩, rfl⟩, hyV⟩ ?_
    rintro ⟨z, hz, he⟩
    exact (hne z hz he).elim
  exact ⟨V, g, eventually_of_mem hxD fun y hyD hyU => sub ⟨_, ⟨hyU, hyD⟩, rfl⟩⟩

theorem Direction.map_iff (hx : x ∈ e.source) (h : Direction x U) :
    ∃ V, Direction (e x) V ∧ ∀ᶠ y in 𝓝 x, (y ∈ U ↔ e y ∈ V) := by
  obtain ⟨V, g, hg⟩ := h.map_imp e hx
  obtain ⟨W, f, hf⟩ := g.map_imp e.symm (e.map_source hx)
  rw [e.left_inv hx] at f
  have hh : ∀ᶠ y in 𝓝 x, e y ∈ V → y ∈ W := by
    filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).eventually hf] with y hy hy'
    rwa [e.left_inv hy] at hy'
  obtain ⟨y, hy, hy', hy''⟩ := (h.frequently.and_eventually (hg.and hh)).exists
  cases h.unique f hy (hy'' (hy' hy))
  exact ⟨V, g, (hg.and hh).mono fun _ hz => ⟨hz.1, hz.2⟩⟩

theorem map_vertex (hx : x ∈ e.source) (hv : ∃ d : Disk K, d.g = x) :
    ∃ d : Disk K, d.g = e x := by
  have inj {A B S T : Set (BLine K)} (a : Direction x A) (b : Direction x B)
      (c : ∀ᶠ y in 𝓝 x, y ∈ A ↔ e y ∈ S) (d : ∀ᶠ y in 𝓝 x, y ∈ B ↔ e y ∈ T)
      (n : A ≠ B) : S ≠ T := by
    rintro rfl
    obtain ⟨y, h, f, g⟩ := (a.frequently.and_eventually (c.and d)).exists
    exact n (a.unique b h (g.mpr (f.mp h)))
  obtain ⟨_, _, _, a, b, c, ab, ac, bc⟩ := three_directions.mpr hv
  obtain ⟨_, s, hs⟩ := a.map_iff e hx
  obtain ⟨_, t, ht⟩ := b.map_iff e hx
  obtain ⟨_, u, hu⟩ := c.map_iff e hx
  exact three_directions.mp
    ⟨_, _, _, s, t, u, inj a b hs ht ab, inj a c hs hu ac, inj b c ht hu bc⟩

omit [IsAlgClosed K] in
theorem Direction.cut (h : Direction x U) (hv : ∃ d : Disk K, d.g = x)
    (D : Box K) (hx : x ∈ D.set) :
    ∃ E : Box K, E.set = D.set ∩ Uᶜ := by
  have hn : (D.set ∩ Uᶜ).Nonempty := ⟨_, hx, h.notMem⟩
  obtain ⟨d, rfl⟩ := hv
  cases h with
  | up =>
    rw [← d.closed_eq, ← d.box_set] at hn ⊢
    exact D.exists_inter _ hn
  | down a =>
    let p : Disk K := ⟨a, d.r, d.pos, d.strict⟩
    have h : downDir d.g a = p.opened := by rw [downDir, d.rad_g]; rfl
    rw [h] at hn ⊢
    exact D.exists_inter_opened_compl _ hn

private theorem refine_box (b : Box K) (hb : b.set ⊆ e.source)
    (hx : x ∈ b.set) (h : Direction x U) (hv : ∃ d : Disk K, d.g = x)
    (hs : b.set ⊆ Uᶜ) (D : Box K) (hD : e '' b.set ⊆ D.set) :
    ∃ E : Box K, E.set ⊆ D.set ∧ e '' b.set ⊆ E.set ∧
      ∀ y ∈ b.set, ∀ᶠ z in 𝓝 y, e z ∈ E.set → z ∉ U := by
  obtain ⟨V, g, he⟩ := h.map_iff e (hb hx)
  have miss : e '' b.set ⊆ Vᶜ := by
    intro z hz hz'
    apply g.notMem
    refine g.subset (b.isConnected.isPreconnected.image _ (e.continuousOn.mono hb))
      ⟨_, hz, hz'⟩ (fun _ => ?_) ⟨_, hx, rfl⟩
    filter_upwards [e.image_mem_nhds (hb hx)
      (inter_mem (e.open_source.mem_nhds (hb hx)) he)]
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩ ⟨w, hw, hw'⟩ hz
    obtain rfl := e.injOn (hb hw) hy hw'
    exact hs hw (hy'.mpr hz)
  obtain ⟨E, hE⟩ := g.cut (map_vertex e (hb hx) hv) D (hD ⟨_, hx, rfl⟩)
  refine ⟨E, ?_⟩
  rw [hE]
  refine ⟨inter_subset_left, subset_inter hD miss, ?_⟩
  intro y hy
  obtain rfl | n := eq_or_ne y x
  · exact he.mono fun z hz hz' hu => hz'.2 (hz.mp hu)
  · exact (h.eventually_notMem n (hs hy)).mono fun _ hz _ => hz

theorem Box.exists_image (b : Box K) (hb : b.set ⊆ e.source) :
    ∃ c : Box K, c.set = e '' b.set := by
  classical
  have hk := b.isCompact.image_of_continuousOn (e.continuousOn.mono hb)
  have approx (s : Finset (Disk K)) (hs : s ⊆ b.holes) :
      ∃ D : Box K, e '' b.set ⊆ D.set ∧
        ∀ x ∈ b.set, ∀ᶠ y in 𝓝 x, e y ∈ D.set →
          y ∈ b.outer.closed ∧ ∀ d ∈ s, y ∉ d.opened := by
    induction s using Finset.induction_on with
    | empty =>
      -- Start with a disk containing the image.
      obtain ⟨x, _, hmax⟩ := hk.exists_isMaxOn (b.isConnected.nonempty.image e)
        (continuous_eval 0).continuousOn
      obtain ⟨z, hz, _⟩ := exists_norm_between K (x.nonneg 0) (lt_add_one _)
      let p : Disk K := ⟨0, ‖z‖, (x.nonneg _).trans_lt hz, z, rfl⟩
      have hp : e '' b.set ⊆ p.box.set := by
        rw [Disk.box_set]
        exact fun _ hy => (hmax hy).trans hz.le
      -- Cut by outer constraint.
      rw [b.outer.closed_eq]
      have ho : b.set ⊆ (upDir b.outer.g)ᶜ := by
        rw [← b.outer.closed_eq]
        exact fun _ hx => hx.1
      obtain ⟨D, _, hD, h⟩ := refine_box e b hb b.outer_mem .up ⟨_, rfl⟩ ho p.box hp
      exact ⟨D, hD, fun x hx => (h x hx).mono fun _ hy h => ⟨hy h, by simp⟩⟩
    | @insert d s _ ih =>
      obtain ⟨hd, hs'⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨D, hD, h⟩ := ih hs'
      have ho : b.set ⊆ d.openedᶜ := fun _ hx => (b.mem_set_iff.mp hx).2 d hd
      have hd' : Direction d.g d.opened := by
        rw [d.opened_eq]
        exact .down _ (by simp) (by simpa using d.pos)
      obtain ⟨C, hCD, hC, g⟩ := refine_box e b hb (b.hole_mem hd) hd' ⟨_, rfl⟩ ho D hD
      refine ⟨C, hC, fun x hx => ?_⟩
      filter_upwards [h x hx, g x hx] with y h g hy
      refine ⟨(h (hCD hy)).1, fun d' hd' => ?_⟩
      obtain rfl | H := Finset.mem_insert.mp hd'
      · exact g hy
      · exact (h (hCD hy)).2 d' H
  -- The image is clopen in the final box.
  obtain ⟨D, hD, h⟩ := approx b.holes (by rfl)
  refine ⟨D, Subset.antisymm ?_ hD⟩
  intro z hz
  by_contra hn
  have hsub : D.set ⊆ (e '' b.set)ᶜ := by
    apply preconnected_subset D.isConnected.isPreconnected hk.isClosed.isOpen_compl ⟨z, hz, hn⟩
    simp only [notMem_compl_iff]
    rintro _ - ⟨x, hx, rfl⟩
    filter_upwards [e.image_mem_nhds (hb hx) (h x hx)]
    rintro _ ⟨y, hy, rfl⟩ h
    exact ⟨y, b.mem_set_iff.mpr (hy h), rfl⟩
  obtain ⟨y, hy⟩ := b.isConnected.nonempty.image e
  exact hsub (hD hy) hy

namespace Box

variable (b : Box K) (hb : b.set ⊆ e.target)

/-- A box describing the inverse image. -/
def pull (hb : b.set ⊆ e.target) : Box K := (b.exists_image e.symm hb).choose

theorem set_pull : (b.pull e hb).set = e.symm '' b.set :=
  (b.exists_image e.symm hb).choose_spec

theorem mem_pull : x ∈ (b.pull e hb).set ↔ x ∈ e.source ∧ e x ∈ b.set := by
  rw [set_pull]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.map_target (hb hy), by rwa [e.right_inv (hb hy)]⟩
  · rintro ⟨hs, hx⟩
    exact ⟨_, hx, e.left_inv hs⟩

theorem nhds_pull (hx : x ∈ e.source) :
    (b.pull e hb).set ∈ 𝓝 x ↔ b.set ∈ 𝓝 (e x) := by
  constructor
  · intro h
    filter_upwards [e.image_mem_nhds hx h]
    rintro _ ⟨y, hy, rfl⟩
    exact ((b.mem_pull e hb).mp hy).2
  · intro h
    rw [set_pull]
    have t := e.symm.image_mem_nhds (e.map_source hx) h
    rwa [e.left_inv hx] at t

theorem interior_pull (hx : x ∈ e.source) :
    x ∈ interior (b.pull e hb).set ↔ e x ∈ interior b.set := by
  rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds, nhds_pull e b hb hx]

theorem bd_pull (hx : x ∈ (b.pull e hb).set) :
    x ∈ (b.pull e hb).bd ↔ e x ∈ b.bd := by
  obtain ⟨hs, hy⟩ := (b.mem_pull e hb).mp hx
  apply not_iff_not.mp
  simpa [interior_set, hx, hy] using b.interior_pull e hb hs

end Box
end OAI.NumberTheory.Langlands.BLine
