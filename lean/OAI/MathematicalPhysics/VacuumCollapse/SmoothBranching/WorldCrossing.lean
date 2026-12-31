module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-!
# Traversing the workspace

We implement the one-way order and localization arguments at spacelike
interfaces (Za5; Am2.1). This module contains:

* elementary partition and seam identities under `Workspace.Frame`;
* causal traversal lemmas, including induction to compose sector-wise
  arguments;
* strong causality, even at corners and mergers.

Near the corner see sign model in World.Base (Za3, Za5).
On r = 0 between the cuts the chamber clocks are opposite and spatial
coordinates are identified at the rim radius. Away from the overlap just
one relevant interface (if any) is needed locally: the initial cut, E top
or common leg. There the corresponding cut variables are signed by a local
clock transverse to that spacelike cut, positive to the future (all three
use it at a leg point off the corner). Thus the `Crossing` data need no
quantitative matching beyond the sign partition: a continuous signed
representative can be obtained from distances to the two closed sides.

The placement/clock data are inputs to this module. No particular shape or
width of the E-domain beyond the workspace hypotheses is needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section

open Filter Set
open scoped Topology

namespace Lor
variable {M : Mfd 4} {g : Lor M} {U S : Set M} {f : M → ℝ} {x : M}

theorem CausallyConvex.strongAt (hc : g.CausallyConvex U S) (hs : g.StronglyCausal S)
    (hx : x ∈ U) (hn : S ∈ 𝓝[U] x) : g.StrongAt U x := by
  intro V hV
  obtain ⟨W, hW, hw⟩ := hs (mem_of_mem_nhdsWithin hx hn) V hV
  refine ⟨_, inter_mem hW (eventually_nhdsWithin_iff.mp hn), ?_⟩
  intro a ha b hb c hac hcb
  have haS := ha.2 hac.left_mem
  have hbS := hb.2 hcb.right_mem
  have hcS := hc hac hcb haS hbS
  exact hw ha.1 hb.1 (hc.causal hac haS hcS) (hc.causal hcb hcS hbS)

variable [PathTheory]

/-- Localization at a level with the strict crossing property (Am2.1).

In a compact local causal box `R`, exiting to the frontier from near
`x` costs a positive excursion to the forward side of the level; we
express this speed-bound argument via closedness of the local causal
relation. Thus one cannot also return near `x`. This works even at
corners, or mergers of cuts: it suffices to use any one cut through `x`. -/
theorem Crossing.strongAt [LimitAPI] (hf : g.Crossing U f)
    (hg : g.GoodOn univ) (hu : IsClosed U) (hx : f x = 0) : g.StrongAt U x := by
  intro V hV
  obtain ⟨K, hKx, hK, _, hKV, t, ht⟩ :=
    hg.exists_compact_temporal isClosed_univ.isLocallyClosed (mem_univ x)
      (mem_nhdsWithin_of_mem_nhds hV)
  rw [nhdsWithin_univ] at hKx
  let O := interior K
  let R := U ∩ closure O
  let F := U ∩ frontier O
  have hopen : IsOpen O := isOpen_interior
  have hxO : x ∈ O := mem_interior_iff_mem_nhds.mpr hKx
  have hxF : x ∉ F := fun h => h.2.2 (mem_interior_iff_mem_nhds.mpr (hopen.mem_nhds hxO))
  have hOK : closure O ⊆ K := closure_minimal interior_subset hK.isClosed
  have hR : IsCompact R := hK.of_isClosed_subset (hu.inter isClosed_closure)
    (inter_subset_right.trans hOK)
  have hF : IsCompact F := hR.of_isClosed_subset (hu.inter isClosed_frontier)
    (inter_subset_inter_right _ frontier_subset_closure)

  have hgR := hg.mono (subset_univ R)
  have htR : g.TemporalOn t R := ht.mono (inter_subset_right.trans hOK)
  have closedJ := (htR.stronglyCausal hgR).isClosed_causal hgR hR
  have cf : ContinuousOn f F := hf.continuousOn.mono inter_subset_left

  have compactSlice (s : Set ℝ) (hs : IsClosed s) : IsCompact (F ∩ f ⁻¹' s) :=
    hF.of_isClosed_subset (cf.preimage_isClosed_of_isClosed hF.isClosed hs) inter_subset_left
  have left : ∀ᶠ a in 𝓝 x, ∀ c ∈ F ∩ f ⁻¹' Iic 0, ¬ g.Causal R a c := by
    apply (compactSlice _ isClosed_Iic).eventually_forall_of_forall_eventually
    intro c hc
    apply closedJ.isOpen_compl.mem_nhds
    intro h
    have h : g.Causal R x c := h
    have e := hf.eq (h.mono inter_subset_left) hx.ge hc.2
    exact hxF (e ▸ hc.1)
  have right : ∀ᶠ b in 𝓝 x, ∀ c ∈ F ∩ f ⁻¹' Ici 0, ¬ g.Causal R c b := by
    apply (compactSlice _ isClosed_Ici).eventually_forall_of_forall_eventually
    intro c hc
    apply (closedJ.isOpen_compl.preimage continuous_swap).mem_nhds
    intro h
    have h : g.Causal R c x := h
    have e := hf.eq (h.mono inter_subset_left) hc.2 hx.le
    exact hxF (e ▸ hc.1)

  refine ⟨_, inter_mem (hopen.mem_nhds hxO) (left.and right), ?_⟩
  intro a ha b hb z haz hzb
  suffices z ∈ O from hKV (interior_subset this)
  by_contra hz
  rcases le_total (f z) 0 with h | h
  · obtain ⟨c, hc, hac, hcz⟩ := haz.exit hopen ha.1 hz
    exact ha.2.1 c ⟨⟨hcz.left_mem, hc⟩, hf.past_nonpos hcz h⟩ hac
  · obtain ⟨c, hc, hzc, hcb⟩ := hzb.enter hopen hz hb.1
    exact hb.2.2 c ⟨⟨hzc.right_mem, hc⟩, hf.future_nonneg hzc h⟩ hcb

end Lor

namespace World.Workspace

/-! ## The four closed sectors -/

theorem past_W (w : Workspace) : w.Past ⊆ w.W := fun _ hx => hx.1
theorem upper_W (w : Workspace) : w.Upper ⊆ w.W := fun _ hx => hx.1

namespace Frame

variable {w : Workspace} (h : w.Frame)
include h

theorem good_W : w.h.GoodOn w.W := h.good.mono (subset_univ _)

theorem closed_past : IsClosed w.Past :=
  h.start_cut.continuousOn.preimage_isClosed_of_isClosed h.closed_W isClosed_Iic

theorem closed_upper : IsClosed w.Upper :=
  h.fold_cut.continuousOn.preimage_isClosed_of_isClosed h.closed_W isClosed_Ici

variable {x : w.N}

-- Nesting. As in start_neg etc., the name indicates the sign used as input.

theorem start_nonpos (hx : x ∈ w.W) (hs : w.start x ≤ 0) : w.ring x ≤ 0 :=
  le_of_not_gt fun hr => (h.ring_pos hx hr).not_ge hs

theorem ring_nonpos (hx : x ∈ w.W) (hr : w.ring x ≤ 0) : w.fold x ≤ 0 :=
  le_of_not_gt fun hf => (h.fold_pos hx hf).not_ge hr

theorem fold_nonneg (hx : x ∈ w.W) (hf : 0 ≤ w.fold x) : 0 ≤ w.ring x :=
  le_of_not_gt fun hr => (h.ring_neg hx hr).not_ge hf

theorem ring_nonneg (hx : x ∈ w.W) (hr : 0 ≤ w.ring x) : 0 ≤ w.start x :=
  le_of_not_gt fun hs => (h.start_neg hx hs).not_ge hr

theorem mem_range : x ∈ range w.σ ↔ x ∈ w.W ∧ w.start x = 0 := by
  rw [h.range_σ]; rfl

theorem mem_i_union :
    x ∈ w.I ∨ x ∈ w.leg ↔ x ∈ w.W ∧ 0 ≤ w.start x ∧ w.ring x ≤ 0 := by
  rw [← mem_union, h.i_union]; rfl

theorem mem_e_union :
    x ∈ w.E ∨ x ∈ w.leg ↔ x ∈ w.W ∧ 0 ≤ w.ring x ∧ w.fold x ≤ 0 := by
  rw [← mem_union, h.e_union]; rfl

theorem i_W : w.I ⊆ w.W :=
  fun _ hx => (h.mem_i_union.mp (.inl hx)).1

theorem e_W : w.E ⊆ w.W :=
  fun _ hx => (h.mem_e_union.mp (.inl hx)).1

theorem range_past : range w.σ ⊆ w.Past := by
  intro x hx
  obtain ⟨hw, hs⟩ := h.mem_range.mp hx
  exact ⟨hw, hs.le⟩

theorem start_of_I (hx : x ∈ w.I) : 0 ≤ w.start x := (h.mem_i_union.mp (.inl hx)).2.1
theorem ring_of_I (hx : x ∈ w.I) : w.ring x ≤ 0 := (h.mem_i_union.mp (.inl hx)).2.2
theorem fold_of_I (hx : x ∈ w.I) : w.fold x ≤ 0 :=
  h.ring_nonpos (h.i_W hx) (h.ring_of_I hx)

theorem ring_of_E (hx : x ∈ w.E) : 0 ≤ w.ring x := (h.mem_e_union.mp (.inl hx)).2.1
theorem fold_of_E (hx : x ∈ w.E) : w.fold x ≤ 0 := (h.mem_e_union.mp (.inl hx)).2.2
theorem start_of_E (hx : x ∈ w.E) : 0 ≤ w.start x :=
  h.ring_nonneg (h.e_W hx) (h.ring_of_E hx)

theorem ring_of_past (hx : x ∈ w.Past) : w.ring x ≤ 0 := h.start_nonpos hx.1 hx.2
theorem fold_of_past (hx : x ∈ w.Past) : w.fold x ≤ 0 := h.ring_nonpos hx.1 (h.ring_of_past hx)
theorem ring_of_upper (hx : x ∈ w.Upper) : 0 ≤ w.ring x := h.fold_nonneg hx.1 hx.2
theorem start_of_upper (hx : x ∈ w.Upper) : 0 ≤ w.start x :=
  h.ring_nonneg hx.1 (h.ring_of_upper hx)

theorem leg_range : w.leg ⊆ range w.σ :=
  fun _ hx => h.mem_range.mpr ⟨hx.1.1, le_antisymm hx.1.2 (h.start_of_upper hx.2)⟩

theorem mem_I (hx : x ∈ w.W) (hs : 0 ≤ w.start x) (hr : w.ring x < 0) : x ∈ w.I :=
  (h.mem_i_union.mpr ⟨hx, hs, hr.le⟩).resolve_right fun hl =>
    hr.not_ge (h.ring_of_upper hl.2)

theorem mem_E (hx : x ∈ w.W) (hr : 0 ≤ w.ring x) (hf : w.fold x < 0) : x ∈ w.E :=
  (h.mem_e_union.mpr ⟨hx, hr, hf.le⟩).resolve_right fun hl => hf.not_ge hl.2.2

theorem past_or_I (hx : x ∈ w.W) (hr : w.ring x ≤ 0) : x ∈ w.Past ∨ x ∈ w.I := by
  rcases le_total (w.start x) 0 with hs | hs
  · exact .inl ⟨hx, hs⟩
  · exact (h.mem_i_union.mpr ⟨hx, hs, hr⟩).elim Or.inr (fun hl => .inl hl.1)

theorem E_or_upper (hx : x ∈ w.W) (hr : 0 ≤ w.ring x) : x ∈ w.E ∨ x ∈ w.Upper := by
  rcases lt_or_ge (w.fold x) 0 with hf | hf
  · exact .inl (h.mem_E hx hr hf)
  · exact .inr ⟨hx, hf⟩

theorem range_cases (hx : x ∈ range w.σ) : x ∈ w.I ∨ x ∈ w.leg := by
  obtain ⟨hw, hs⟩ := h.mem_range.mp hx
  exact h.mem_i_union.mpr ⟨hw, hs.ge, h.start_nonpos hw hs.le⟩

theorem cover (hx : x ∈ w.W) : x ∈ w.Past ∨ x ∈ w.I ∨ x ∈ w.E ∨ x ∈ w.Upper := by
  rcases le_total (w.ring x) 0 with hr | hr
  · exact (h.past_or_I hx hr).imp_right Or.inl
  · exact .inr (.inr (h.E_or_upper hx hr))

/-! ## Seams, including the corner -/

theorem τ_nonneg (hx : x ∈ w.I) : 0 ≤ w.τ x := (h.ibox.mapsTo hx).1

theorem t_nonpos (hx : x ∈ w.E) : w.t x ≤ 0 := (h.ann_sub (h.ebox.mapsTo hx)).1

theorem past_iff (hx : x ∈ w.I) : x ∈ w.Past ↔ w.τ x = 0 := by
  rw [← h.start_i hx]
  exact ⟨fun hp => le_antisymm hp.2 (h.start_of_I hx), fun hs => ⟨h.i_W hx, hs.le⟩⟩

theorem upper_iff (hx : x ∈ w.E) : x ∈ w.Upper ↔ w.t x = 0 := by
  rw [← h.fold_e hx]
  exact ⟨fun hu => le_antisymm (h.fold_of_E hx) hu.2, fun hf => ⟨h.e_W hx, hf.ge⟩⟩

private theorem switch (hx : x ∈ w.I) (hr : w.ring x = 0) :
    x ∈ w.E ∧ w.ec x = tx (-w.τ x) (sp (w.ic x)) := by
  obtain ⟨hann, he⟩ := h.rim_eq (h.τ_nonneg hx) ((h.ring_i hx).mp hr)
  rw [τ, tx_sp, w.ic.left_inv (h.ibox.source hx)] at he
  exact ⟨he.symm ▸ h.ebox.mapsTo_symm hann,
    (congrArg w.ec he).trans (w.ec.right_inv (h.ebox.target hann))⟩

theorem ring_zero (hi : x ∈ w.I) (he : x ∈ w.E) : w.ring x = 0 :=
  le_antisymm (h.ring_of_I hi) (h.ring_of_E he)

theorem E_of_I (hi : x ∈ w.I) (hr : w.ring x = 0) : x ∈ w.E := (h.switch hi hr).1

theorem I_of_E (he : x ∈ w.E) (hr : w.ring x = 0) : x ∈ w.I := by
  have ht := neg_nonneg.mpr (h.t_nonpos he)
  have hz := (h.ring_e he).mp hr
  have eq := (h.rim_eq ht hz).2
  rw [neg_neg, t, tx_sp, w.ec.left_inv (h.ebox.source he)] at eq
  rw [← eq]
  apply h.ibox.mapsTo_symm
  exact ⟨ht, by change rad (sp (tx _ _)) ≤ rim; rw [sp_tx]; exact hz.le⟩

theorem t_eq (hi : x ∈ w.I) (he : x ∈ w.E) : w.t x = -w.τ x := by
  rw [t, (h.switch hi (h.ring_zero hi he)).2]; rfl

theorem sp_eq (hi : x ∈ w.I) (he : x ∈ w.E) : sp (w.ec x) = sp (w.ic x) := by
  rw [(h.switch hi (h.ring_zero hi he)).2, sp_tx]

theorem rim_I (hi : x ∈ w.I) : x ∈ w.E ↔ rad (sp (w.ic x)) = rim :=
  (Iff.intro (h.ring_zero hi) (h.E_of_I hi)).trans (h.ring_i hi)

theorem rim_E (he : x ∈ w.E) : x ∈ w.I ↔ rad (sp (w.ec x)) = rim :=
  (Iff.intro (fun hi => h.ring_zero hi he) (h.I_of_E he)).trans (h.ring_e he)

theorem corner : (x ∈ w.I ∧ x ∈ w.Upper) ↔ x ∈ w.Past ∧ x ∈ w.E := by
  constructor
  · rintro ⟨hi, hu⟩
    have he := h.E_of_I hi (le_antisymm (h.ring_of_I hi) (h.ring_of_upper hu))
    have ht := (h.upper_iff he).mp hu
    rw [h.t_eq hi he, neg_eq_zero] at ht
    exact ⟨(h.past_iff hi).mpr ht, he⟩
  · rintro ⟨hp, he⟩
    have hi := h.I_of_E he (le_antisymm (h.ring_of_past hp) (h.ring_of_E he))
    exact ⟨hi, (h.upper_iff he).mpr
      ((h.t_eq hi he).trans (neg_eq_zero.mpr ((h.past_iff hi).mp hp)))⟩

/-! ## Causal traversal -/

variable {y : w.N}

theorem start_crossing : w.h.Crossing w.W w.start := h.start_cut
theorem ring_crossing : w.h.Crossing w.W w.ring := h.ring_cut
theorem fold_crossing : w.h.Crossing w.W w.fold := h.fold_cut

theorem past (hxy : w.h.Causal w.W x y) (hy : y ∈ w.Past) : x ∈ w.Past :=
  ⟨hxy.left_mem, h.start_crossing.past_nonpos hxy hy.2⟩

theorem upper (hxy : w.h.Causal w.W x y) (hx : x ∈ w.Upper) : y ∈ w.Upper :=
  ⟨hxy.right_mem, h.fold_crossing.future_nonneg hxy hx.2⟩

theorem future_I (hxy : w.h.Causal w.W x y) (hx : x ∈ w.I)
    (hr : w.ring y ≤ 0) : y ∈ w.I := by
  rcases h.past_or_I hxy.right_mem hr with hp | hi
  · exact (h.start_crossing.eq hxy (h.start_of_I hx) hp.2) ▸ hx
  · exact hi

theorem past_E (hxy : w.h.Causal w.W x y) (hy : y ∈ w.E)
    (hr : 0 ≤ w.ring x) : x ∈ w.E := by
  rcases h.E_or_upper hxy.left_mem hr with he | hu
  · exact he
  · exact (h.fold_crossing.eq hxy hu.2 (h.fold_of_E hy)) ▸ hy

theorem past_I (hxy : w.h.Causal w.W x y) (hy : y ∈ w.I)
    (hs : 0 ≤ w.start x) : x ∈ w.I := by
  rcases lt_or_ge (w.ring x) 0 with hr | hr
  · exact h.mem_I hxy.left_mem hs hr
  · exact (h.ring_crossing.eq hxy hr (h.ring_of_I hy)) ▸ hy

theorem future_E (hxy : w.h.Causal w.W x y) (hx : x ∈ w.E)
    (hf : w.fold y ≤ 0) : y ∈ w.E := by
  have hr := h.ring_crossing.future_nonneg hxy (h.ring_of_E hx)
  rcases h.mem_e_union.mpr ⟨hxy.right_mem, hr, hf⟩ with he | hl
  · exact he
  · exact (h.start_crossing.eq hxy (h.start_of_E hx) hl.1.2) ▸ hx

theorem convex_past : w.h.CausallyConvex w.W w.Past :=
  fun _ _ _ _ hzy _ hy => h.past hzy hy

theorem convex_upper : w.h.CausallyConvex w.W w.Upper :=
  fun _ _ _ hxz _ hx _ => h.upper hxz hx

theorem convex_I : w.h.CausallyConvex w.W w.I :=
  fun _ _ _ hxz hzy hx hy =>
    h.future_I hxz hx (h.ring_crossing.past_nonpos hzy (h.ring_of_I hy))

theorem convex_E : w.h.CausallyConvex w.W w.E :=
  fun _ _ _ hxz hzy hx hy =>
    h.past_E hzy hy (h.ring_crossing.future_nonneg hxz (h.ring_of_E hx))

variable {V : Set w.N}

theorem split_start (hV : V ⊆ w.W) (hxy : w.h.Causal V x y)
    (hx : x ∈ w.Past) (hy : 0 ≤ w.start y) :
    ∃ z ∈ range w.σ, w.h.Causal V x z ∧ w.h.Causal V z y := by
  obtain ⟨z, hz, hxz, hzy⟩ := (h.start_crossing.mono hV).split hxy hx.2 hy
  exact ⟨z, h.mem_range.mpr ⟨hV hxz.right_mem, hz⟩, hxz, hzy⟩

theorem split_ring (hV : V ⊆ w.W) (hxy : w.h.Causal V x y)
    (hx : x ∈ w.I) (hy : 0 ≤ w.ring y) :
    ∃ z ∈ w.I ∩ w.E, w.h.Causal V x z ∧ w.h.Causal V z y := by
  obtain ⟨z, hz, hxz, hzy⟩ := (h.ring_crossing.mono hV).split hxy (h.ring_of_I hx) hy
  have hi := h.future_I (hxz.mono hV) hx hz.le
  exact ⟨z, ⟨hi, h.E_of_I hi hz⟩, hxz, hzy⟩

theorem split_fold (hV : V ⊆ w.W) (hxy : w.h.Causal V x y)
    (hx : x ∈ w.E) (hy : y ∈ w.Upper) :
    ∃ z ∈ w.E ∩ w.Upper, w.h.Causal V x z ∧ w.h.Causal V z y := by
  obtain ⟨z, hz, hxz, hzy⟩ := (h.fold_crossing.mono hV).split hxy (h.fold_of_E hx) hy.2
  exact ⟨z, ⟨h.future_E (hxz.mono hV) hx hz.le, hV hxz.right_mem, hz.ge⟩, hxz, hzy⟩

/-- To propagate along causal paths, it suffices to propagate in each closed sector. -/
theorem induction (R : w.N → w.N → Prop) (tr : ∀ ⦃x z y⦄, R x z → R z y → R x y)
    (hV : V ⊆ w.W)
    (hP : ∀ ⦃x y⦄, w.h.Causal (V ∩ w.Past) x y → R x y)
    (hI : ∀ ⦃x y⦄, w.h.Causal (V ∩ w.I) x y → R x y)
    (hE : ∀ ⦃x y⦄, w.h.Causal (V ∩ w.E) x y → R x y)
    (hU : ∀ ⦃x y⦄, w.h.Causal (V ∩ w.Upper) x y → R x y) :
    ∀ ⦃x y⦄, w.h.Causal V x y → R x y := by
  have cp := h.convex_past.mono hV
  have ci := h.convex_I.mono hV
  have ce := h.convex_E.mono hV
  have cu := h.convex_upper.mono hV
  have upper {x y} (c : w.h.Causal V x y) (hx : x ∈ w.Upper) : R x y :=
    hU (cu.causal_inter c hx (h.upper (c.mono hV) hx))
  have outer {x y} (c : w.h.Causal V x y) (hx : x ∈ w.E) : R x y := by
    rcases le_total (w.fold y) 0 with hy | hy
    · exact hE (ce.causal_inter c hx (h.future_E (c.mono hV) hx hy))
    obtain ⟨z, hz, hxz, hzy⟩ := h.split_fold hV c hx ⟨hV c.right_mem, hy⟩
    exact tr (hE (ce.causal_inter hxz hx hz.1)) (upper hzy hz.2)
  have core {x y} (c : w.h.Causal V x y) (hx : x ∈ w.I) : R x y := by
    rcases le_total (w.ring y) 0 with hy | hy
    · exact hI (ci.causal_inter c hx (h.future_I (c.mono hV) hx hy))
    obtain ⟨z, hz, hxz, hzy⟩ := h.split_ring hV c hx hy
    exact tr (hI (ci.causal_inter hxz hx hz.1)) (outer hzy hz.2)
  intro x y c
  rcases h.cover (hV c.left_mem) with hx | hx | hx | hx
  · rcases le_total (w.start y) 0 with hy | hy
    · exact hP (cp.causal_inter c hx ⟨hV c.right_mem, hy⟩)
    obtain ⟨z, hz, hxz, hzy⟩ := h.split_start hV c hx hy
    apply tr (hP (cp.causal_inter hxz hx (h.range_past hz)))
    rcases h.range_cases hz with hi | hl
    · exact core hzy hi
    · exact upper hzy hl.2
  · exact core c hx
  · exact outer c hx
  · exact upper c hx

theorem induction_W (R : w.N → w.N → Prop) (tr : ∀ ⦃x z y⦄, R x z → R z y → R x y)
    (hP : ∀ ⦃x y⦄, w.h.Causal w.Past x y → R x y)
    (hI : ∀ ⦃x y⦄, w.h.Causal w.I x y → R x y)
    (hE : ∀ ⦃x y⦄, w.h.Causal w.E x y → R x y)
    (hU : ∀ ⦃x y⦄, w.h.Causal w.Upper x y → R x y) :
    ∀ ⦃x y⦄, w.h.Causal w.W x y → R x y :=
  h.induction R tr Subset.rfl
    (fun _ _ c => hP (c.mono inter_subset_right))
    (fun _ _ c => hI (c.mono inter_subset_right))
    (fun _ _ c => hE (c.mono inter_subset_right))
    (fun _ _ c => hU (c.mono inter_subset_right))

/-! ## Localization -/

variable [Lor.PathTheory] [Lor.LimitAPI]

theorem strong : w.h.StronglyCausal w.W := by
  intro x hx
  have sc_past : w.h.StronglyCausal w.Past := fun _ hp =>
    (h.good_W.mono w.past_W).strongAt_of_no_ray h.closed_past.isLocallyClosed hp
      fun p hr => (h.past_noRay p hr).elim
  have sc_upper : w.h.StronglyCausal w.Upper := fun _ hu =>
    (h.good_W.mono w.upper_W).strongAt_of_no_ray h.closed_upper.isLocallyClosed hu
      fun p hr => (h.upper_noRay p hr).elim
  have cs := h.start_cut.continuousOn x hx
  have cr := h.ring_cut.continuousOn x hx
  have cf := h.fold_cut.continuousOn x hx
  rcases lt_trichotomy (w.start x) 0 with hs | hs | hs
  · refine h.convex_past.strongAt sc_past hx ?_
    exact inter_mem self_mem_nhdsWithin (cs (Iic_mem_nhds hs))
  · exact h.start_crossing.strongAt h.good h.closed_W hs
  rcases lt_trichotomy (w.ring x) 0 with hr | hr | hr
  · refine h.convex_I.strongAt (h.temporal_τ.stronglyCausal (h.good_W.mono h.i_W)) hx ?_
    filter_upwards [self_mem_nhdsWithin, cs (Ici_mem_nhds hs), cr (Iio_mem_nhds hr)]
      with y hy hs hr using h.mem_I hy hs hr
  · exact h.ring_crossing.strongAt h.good h.closed_W hr
  rcases lt_trichotomy (w.fold x) 0 with hf | hf | hf
  · refine h.convex_E.strongAt (h.temporal_t.stronglyCausal (h.good_W.mono h.e_W)) hx ?_
    filter_upwards [self_mem_nhdsWithin, cr (Ici_mem_nhds hr), cf (Iio_mem_nhds hf)]
      with y hy hr hf using h.mem_E hy hr hf
  · exact h.fold_crossing.strongAt h.good h.closed_W hf
  · refine h.convex_upper.strongAt sc_upper hx ?_
    exact inter_mem self_mem_nhdsWithin (cf (Ici_mem_nhds hf))

end Frame
end World.Workspace

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
