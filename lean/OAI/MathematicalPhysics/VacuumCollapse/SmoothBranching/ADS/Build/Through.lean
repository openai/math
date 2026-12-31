module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Clock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueOutline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueBrush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.SignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryVerticalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectDataScale

/-!
# Through the horizon

We finish the geometric construction (ADm1,
with Am1–2).

**Input to gluing.**
We verify the conditions to use the two outer pieces in the gluing
of Build.Setup. They concern causal properties of cut domains (including
blocking the causal future/past at an interface), connectedness
and the sweep, and induced data at the seam.
We also supply matching trims.

* `IsLower`: smooth data on the leg.
* `IsUpper`: vertical paths through a cap.
* `Setup.Plan.top`: the upper tile.
* `Setup.Ready.bot`: the lower tile.
* `Setup.Ready.plan`: plan with payload.

**Normalization.**
We prepare a common collar as in `Setup.Ready`.

**Completion after gluing.**
We verify the workspace configuration, with marks, smoothness criteria
and optical strip. In particular we obtain smoothness through the
candidate horizon at its regular generators.
Finally `makeAPI` gives the overall construction theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open ADS.Star _root_.Set _root_.Filter Glue
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Input to gluing -/

section Input

/-! ### In core units -/

variable {k : ℕ∞ω} {ℓ : ℝ} {z : V 3}

namespace tab

variable {M : Mfd 4} {W : Wall M} {U : Set M} {x : M}

lemma pos (hl : 0 < ℓ) : 0 < (tab W ℓ).Ω x ↔ 0 < W.Ω x :=
  mul_pos_iff_of_pos_left hl

lemma phys (hl : 0 < ℓ) (hx : 0 < W.Ω x) :
    (tab W ℓ).g.cone x = (W.g.scale (ℓ⁻¹ ^ 2)).cone x := by
  change _ = (W.g.cone x).scale _
  rw [Tab.g_cone, ite_eq_left ((pos hl).mpr hx), Wall.g_cone hx, Cone.scale_scale, inv_pow,
    ← mul_inv, ← mul_pow]

/-- A wall-relative closed core gives a tab, with an open margin even
through the wall. -/
lemma margin [Lor.PushAPI] (hl : 0 < ℓ) (hu : W.Good k U) (hr : Reg M (k+1))
    (hk : 30 ≤ k) {K : Set M} (hK : K ⊆ U) (hc : closure K ∩ U ⊆ K) :
    (tab W ℓ).Margin (-3 * ℓ ^ 2) k K := by
  obtain ⟨B, hB, hbu⟩ := hu.isOpen.exists_open
  obtain ⟨R, huR, hR⟩ := hu.regularNear
  obtain ⟨O, hO, huO, cd⟩ := hu.cdNear
  let S := B ∩ R ∩ O
  have ho : IsOpen S := (hB.inter hR.isOpen).inter hO
  have huS : U ⊆ S := fun _ hx => ⟨⟨((Set.ext_iff.mp hbu _).mp hx).2, huR hx⟩, huO hx⟩
  have mem {x} (hx : x ∈ S) (hp : 0 ≤ W.Ω x) : x ∈ U := by rw [hbu]; exact ⟨hp, hx.1.1⟩
  have reg := hR.mono ho fun _ hx => hx.1.2
  refine ⟨S, ⟨hk, hu.high, hr, ho, reg.toGoodOn, (reg.of_le hu.one_le).pushOn,
    (fun _ hx => cdAt_const.mul ((cd.cdAt (hO.mem_nhds hx.2)).of_le hu.low)), ?_⟩,
    hK.trans huS, ?_⟩
  · have eq : (tab W ℓ).Region S = interior U := Set.ext fun x => by
      rw [hu.interior_iff]
      change x ∈ S ∧ _ ↔ _
      rw [pos hl]
      exact ⟨fun hx => ⟨mem hx.1 hx.2.le, hx.2⟩, fun hx => ⟨huS hx.1, hx.2⟩⟩
    have h := hu.einstein.scale (sq_pos_of_pos (inv_pos.mpr hl))
    have v : -3 / ℓ⁻¹ ^ 2 = -3 * ℓ ^ 2 := by rw [inv_pow, div_inv_eq_mul]
    rw [eq, ← v]
    exact h.congr fun _ hx => phys hl (hu.pos hx)
  · rintro x ⟨hx, hxS⟩
    refine hc ⟨hx, mem hxS ?_⟩
    exact isClosed_Ici.mem_of_frequently_of_tendsto
      ((mem_closure_iff_frequently.mp hx).mono fun _ hy => hu.nonneg (hK hy))
      (cd.cdAt (hO.mem_nhds hxS.2)).continuousAt

variable {σ : V 3 → M}

lemma spacelike (hx : 0 < W.Ω (σ z)) (hp : (W.h.first (flat 3) σ z).PosDef) :
    (W.g.first (flat 3) σ z).PosDef := by
  unfold Lor.first Mfd.pullback Lor.mat
  rw [Wall.g_cone hx]
  rw [show ((W.h.cone _).scale _).g = _ • _ from rfl, smul_pull]
  exact hp.smul (inv_pos.mpr (sq_pos_of_pos hx))

lemma data_congr [SurfaceAPI] {g g' : Lor M} (eq : g.cone =ᶠ[𝓝 (σ z)] g'.cone) :
    g.data σ z = g'.data σ z := by
  unfold Lor.data
  rw [Lor.first_congr (M := flat 3) (f := σ) (x := z) eq .rfl,
    Lor.dataK_congr (M := flat 3) (f := σ) (x := z) eq .rfl]

lemma data [SurfaceAPI] (hu : W.Good k U) (hl : 0 < ℓ) (hx : σ z ∈ interior U)
    (hp : (W.h.first (flat 3) σ z).PosDef) :
    (tab W ℓ).g.data σ z = (W.g.data σ).scale ℓ⁻¹ z := by
  have eq : (tab W ℓ).g.cone =ᶠ[𝓝 (σ z)] (W.g.scale (ℓ⁻¹ ^ 2)).cone :=
    (eventually_mem_set.mpr (isOpen_interior.mem_nhds hx)).mono
      (fun _ hy => phys hl (hu.pos hy))
  refine (data_congr (σ := σ) (z := z) eq).trans ?_
  exact Lor.scale_data (σ := σ) (x := z) (hu.einstein.good _ hx)
    (spacelike (hu.pos hx) hp) (inv_pos.mpr hl)

/-- Matching in a germ of interior labels yields the tab data match,
where normalized. -/
lemma dataAt [SurfaceAPI] (hu : W.Good k U) (hl : 0 < ℓ)
    (ho : ∀ᶠ x in 𝓝 (σ z), (tab W ℓ).Ω x = 1)
    (hcd : CdAt (flat 3) M 30 σ z) {d : Data}
    (he : ∀ᶠ y in 𝓝 z, σ y ∈ U ∧ (W.h.first (flat 3) σ y).PosDef ∧
      W.g.data σ y = d.scale ℓ y) :
    (tab W ℓ).DataAt σ d z := by
  refine ⟨hcd, ho, ?_, ?_⟩
  · have eq : (tab W ℓ).g.cone =ᶠ[𝓝 (σ z)] (tab W ℓ).h.cone := ho.mono fun _ => Tab.g_eq
    rw [Lor.first_congr (M := flat 3) (f := σ) (x := z) eq .rfl]
    exact he.self_of_nhds.2.1
  · filter_upwards [he, hcd.continuousAt.eventually ho] with y hy eq
    have hw := (pos hl).mp (eq.symm ▸ zero_lt_one)
    have h := hu.interior_iff.mpr ⟨hy.1, hw⟩
    rw [data hu hl h hy.2.1, Data.scale_congr hy.2.2, Data.scale_scale_inv _ hl.ne']

end tab

/-! ### Upper box -/

lemma closed_left {S : Set ℝ} {a b : ℝ}
    (hc : IsClosed S) (hb : b ∈ S) (hl : ∀ x ∈ S, a < x → S ∈ 𝓝[<] x) :
    Icc a b ⊆ S := by
  intro x hx
  exact IsClosed.Icc_subset_of_forall_mem_nhdsWithin (α := ℝᵒᵈ)
    (a := b) (b := a) (s := S) (IsClosed.inter hc isClosed_Icc)
    hb (fun y hy => hl y hy.1 hy.2.2) ⟨hx.2, hx.1⟩

variable {r : ℕ} {c : Core} {b d : sph 2 → ℝ} {A : Upper} {a : ℝ}

namespace IsUpper

variable (h : IsUpper r c ℓ b A d) {x : V 4}
include h

lemma pos_iff (hx : x ∈ A.K) :
    0 < A.W.Ω x ↔ sp x ∈ interior disk := by
  have eq := (Set.ext_iff.mp h.relOpen.interior_eq x)
  rwa [h.good.interior_iff, mem_inter_iff, mem_interior_tube,
    and_iff_right (h.sub hx), and_iff_right (h.sub hx)] at eq

lemma space (hz : tx 0 z ∈ A.K) :
    (A.W.h.first (flat 3) (tx 0) z).PosDef := by
  rw [first_tx]
  exact ((h.goodOn.eq_ofSlice h.temporal).1 _ hz).sliceMetric_posDef

lemma vertical [Lor.PathCalc] (ha : a ∈ Ioo (-A.δ) A.δ) (hx : x ∈ A.box a) :
    ∀ t ∈ Icc 0 (x 0), tx t (sp x) ∈ A.box a := by
  let p := fun t => tx t (sp x)
  have cd (t) : HasDerivAt p (tx 1 0) t :=
    (hasDerivAt_id' t).tx (hasDerivAt_const ..)
  have hard : ∀ s, p s ∈ A.box a → 0 < s → (p ⁻¹' A.box a) ∈ 𝓝[<] s := by
    intro s hs hs0
    have hnear : ∀ᶠ t in 𝓝 s, p t ∈ A.K := by
      have c := (cd s).continuousAt
      filter_upwards [c.eventually (h.local_mem _ hs.1), le_mem_nhds hs0,
        ((h.cont _ hs.1).comp c).eventually (ge_mem_nhds (hs.2.trans_lt ha.2))]
        with t ht ht0 hu
      exact ht.mpr ⟨tx_mem_tube.mpr (h.mem hx.1).1, by simpa only [p, tx_zero] using ht0, hu⟩
    obtain ⟨l, u, hls, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
    filter_upwards [Ioo_mem_nhdsLT hls.1] with t ht
    have hm : MapsTo p (Icc t s) A.K :=
      fun _ hz => hI (Icc_subset_Ioo ht.1 hls.2 hz)
    have hc : A.W.h.Causal A.K (p t) (p s) := by
      refine Lor.Causal.of_deriv ht.2.le (fun v _ => (cd v).differentiableAt) hm ?_
      intro v hv
      rw [(cd v).deriv]
      exact (h.goodOn.good _ (hm hv)).causal_of_time (h.time _ (hm hv))
    exact h.past_box ha.1 hc hs
  have hf : Continuous p := continuous_iff_continuousAt.mpr fun _ => (cd _).continuousAt
  have hend : p (x 0) ∈ A.box a := by rwa [show p _ = x from tx_sp x]
  exact fun _ ht => closed_left ((h.compact_box a).isClosed.preimage hf) hend hard ht

end IsUpper

/-! ### Checking the upper tile -/

section

variable {M : Mfd 4}

/-- Compact labeling. -/
lemma proper {S : Set (V 3)} {f : V 3 → M} (hc : IsCompact S) (hf : ContinuousOn f S)
    {x : M} {B : Set (V 3)} (hx : x ∈ closure (f '' (S ∩ B))) :
    ∃ z ∈ S, f z = x ∧ z ∈ closure B := by
  have hk := (hc.inter_right isClosed_closure).image_of_continuousOn
    (hf.mono (inter_subset_left (t := closure B)))
  obtain ⟨z, hz, he⟩ := closure_minimal (image_mono (inter_subset_inter_right _ subset_closure))
    hk.isClosed hx
  exact ⟨z, hz.1, he, hz.2⟩

/-- Applying local barrier lemmas even at the wall. -/
lemma blocks [Lor.PathTheory] {U : Set M} {W : Wall M} (hu : W.Good k U)
    {x : M} (hx : x ∈ U) {t : M → ℝ} (ht : W.h.TemporalAt t x) :
    (∀ᶠ y in W.h.before x, y = x ∨ t y < t x) ∧
      (∀ᶠ y in W.h.after x, y = x ∨ t x < t y) := by
  obtain ⟨_, hs, hg⟩ := hu.regularNear
  have hm := hg.isOpen.mem_nhds (hs hx)
  exact ⟨ht.before hg.toGoodOn hm, ht.after hg.toGoodOn hm⟩

end

open World.Panel

variable {j : Setup} {s : Trim}

namespace Setup.Plan

variable (h : j.Plan a s) {x : V 4}
include h

lemma time_nonneg (hx : x ∈ j.A.box a) : 0 ≤ x 0 :=
  (h.upper.mem hx.1).2.1

omit h in
lemma cap_PW (hx : x ∈ (j.cap a).P) : x ∈ j.A.box a := box_of_D hx.1

lemma cap_nhds (hx : x ∈ (j.cap a).P) :
    ∀ᶠ y : V 4 in 𝓝 x, 0 ≤ y 0 → y ∈ (j.cap a).P := by
  have hp := (tab.pos h.lower.pos).mp hx.2
  have co := (h.upper.good.cdNear.cdAt (h.upper.sub hx.1.1)).continuousAt
  filter_upwards [h.local_cap hx.1, co.eventually (lt_mem_nhds hp)]
    with y hy hp ht
  exact ⟨hy (le_of_lt hp) ht, (tab.pos h.lower.pos).mpr hp⟩

lemma tile_ok [Lor.PathTheory] : (j.cap a).Ok j.right.h where
  DW := fun _ => box_of_D
  PD := fun _ hx => hx.1
  entry_W := fun _ hx => hx.1
  exit_W := empty_subset _
  open_D x hx := by
    apply eventually_nhdsWithin_iff.mpr
    exact ((h.upper.cont _ hx.1).eventually (gt_mem_nhds hx.2)).mono
      fun _ hu hy => ⟨hy.1, hu⟩
  open_P x hx :=
    eventually_nhdsWithin_iff.mpr ((h.cap_nhds hx).mono
      fun _ hf hy => hf (h.time_nonneg hy))
  blocks_entry x hx := by
    have hb := blocks h.upper.good (h.upper.sub hx.1.1) (h.upper.temporal _ hx.1.1)
    exact hb.1.mono fun _ hy hw => hy.resolve_right
      (not_lt.mpr (hx.2.trans_le (h.time_nonneg hw)))
  blocks_exit _ hx := hx.elim
  prev x hx := by
    have hw := cap_PW hx.1
    have ht : 0 < x 0 := (h.time_nonneg hw).lt_of_ne fun e => hx.2 ⟨hw, e.symm⟩
    apply Lor.before_le
    filter_upwards [h.cap_nhds hx.1, (continuous_apply 0).continuousAt.eventually
      (le_mem_nhds ht)] with y hy he
    exact cap_PW (hy he)
  next x hx := by
    have hw := cap_PW hx.1
    have hb := blocks h.upper.good (h.upper.sub hw.1) (h.upper.temporal _ hw.1)
    filter_upwards [hb.2, (h.cap_nhds hx.1).filter_mono Lor.after_le] with y hy hp
    rcases hy with rfl | ht
    · exact hw
    · exact cap_PW (hp ((h.time_nonneg hw).trans ht.le))

/-- Connectivity down to the entry. -/
lemma reach [Lor.PathCalc] : (j.cap a).Reach := by
  intro x hx
  obtain ⟨b, hm, hb⟩ := exists_between (max_lt h.acut hx.1.2)
  obtain ⟨hb₁, hu⟩ := max_lt_iff.mp hm
  have hv := h.upper.vertical ⟨hb₁, hb.trans h.alt⟩ ⟨hx.1.1, hu.le⟩
  have hp : sp x ∈ interior disk :=
    (h.upper.pos_iff hx.1.1).mp ((tab.pos h.lower.pos).mp hx.2)
  have hs (t) (ht : t ∈ Icc 0 (x 0)) : tx t (sp x) ∈ (j.cap a).P := by
    obtain ⟨hk, hu⟩ := hv t ht
    refine ⟨⟨hk, hu.trans_lt hb⟩, (tab.pos h.lower.pos).mpr ((h.upper.pos_iff hk).mpr ?_)⟩
    rwa [sp_tx]
  have c : Continuous (fun t => tx t (sp x)) := continuous_id'.tx continuous_const
  have ht := h.time_nonneg (cap_PW hx)
  exact ⟨_, ⟨cap_PW (hs 0 ⟨le_rfl, ht⟩), tx_zero ..⟩, _,
    image_subset_iff.mpr hs, isPreconnected_Icc.image _ c.continuousOn,
    ⟨x 0, ⟨ht, le_rfl⟩, tx_sp x⟩, mem_image_of_mem _ ⟨le_rfl, ht⟩⟩

lemma compact_joint : IsCompact (j.joint s) := by
  apply isCompact_disk.of_isClosed_subset _ (fun _ hz => hz.2)
  have eq : j.joint s = tx 0 ⁻¹' j.A.box a := Set.ext fun _ => h.bottom.symm
  rw [eq]
  exact (h.upper.compact_box _).isClosed.preimage (continuous_const.tx continuous_id')

lemma above : j.right.Above (j.A.box a) (tx 0) (j.joint s) where
  maps := fun _ => h.bottom.mpr
  cd z _ := cd_tx 0 z
  space _ hz := h.upper.space (h.bottom.mpr hz).1
  inj := (show Function.LeftInverse sp (tx 0) from sp_tx _).injective.injOn
  proper _ _ _ := proper h.compact_joint (continuous_const.tx continuous_id').continuousOn
  clock _ hz := by
    refine ⟨_, ⟨h.upper.temporal _ (h.bottom.mpr hz).1, .of_forall (tx_zero 0)⟩, ?_⟩
    rw [← h.entry]
    exact .of_forall fun _ hy => ⟨h.time_nonneg hy, fun e => ⟨hy, e⟩⟩

lemma cap_interior (hz : z ∈ j.joint s) :
    0 < j.A.W.Ω (tx 0 z) ↔ z ∈ interior disk := by
  rw [h.upper.pos_iff (h.bottom.mpr hz).1, sp_tx]

lemma top [Lor.PathTheory] [Lor.LimitAPI] [SurfaceAPI] [Lor.PushAPI] :
    j.CapOk a s where
  toOk := h.tile_ok
  sweep :=
    Tile.sweep_compact (h.upper.compact_box _)
      (h.upper.goodOn.mono fun _ hx => hx.1)
      (fun _ hx => h.upper.temporal _ hx.1)
  reach := h.reach
  margin := by
    rw [h.lower.lam]
    apply tab.margin h.lower.pos h.upper.good reg_flat h.low (fun _ hx => h.upper.sub hx.1)
    rw [(h.upper.compact_box a).isClosed.closure_eq]
    exact inter_subset_left
  above := h.above
  dataAt z hz ho := by
    have hi := (h.cap_interior hz).mp
      ((tab.pos h.lower.pos).mp (ho.self_of_nhds.symm ▸ zero_lt_one))
    apply tab.dataAt h.upper.good h.lower.pos ho (cd_tx 0 z)
    filter_upwards [isOpen_interior.mem_nhds hi, h.through hz] with y hy hc
    have hk := (h.upper.bottom y).mpr ⟨interior_subset hy, hc.le⟩
    exact ⟨h.upper.sub hk, h.upper.space hk, h.upper.data _ hy hc⟩
  face _ hz ho := (disk_cases hz.2).resolve_left fun hi =>
    ((h.cap_interior hz).mpr hi).ne' ho

end Setup.Plan

/-! ### Lower piece -/

/-- For a closed decomposition with connected seam, connectivity passes to each piece. -/
lemma preconnected_left {X : Type} [TopologicalSpace X] {S A B : Set X}
    (hs : IsPreconnected S) (ha : IsClosed A) (hb : IsClosed B)
    (hu : S ⊆ A ∪ B) (hp : IsPreconnected (S ∩ A ∩ B)) : IsPreconnected (S ∩ A) := by
  rw [isPreconnected_closed_iff] at hs hp ⊢
  have left {u v} (cu : IsClosed u) (cv : IsClosed v) (sub : S ∩ A ⊆ u ∪ v)
      (nu : (S ∩ A ∩ u).Nonempty) (nv : (S ∩ A ∩ v).Nonempty)
      (hn : ¬(S ∩ A ∩ (u ∩ v)).Nonempty) : (S ∩ A ∩ B ∩ u).Nonempty := by
    have h : S ⊆ A ∩ u ∪ (B ∪ v) := by
      intro x hx
      rcases hu hx with ha | hb
      · exact (sub ⟨hx, ha⟩).imp (fun h => ⟨ha, h⟩) Or.inr
      · exact Or.inr (Or.inl hb)
    rw [inter_assoc] at nu
    obtain ⟨y, ⟨hy, _⟩, hv⟩ := nv
    obtain ⟨x, hx, ⟨hA, hu⟩, hB | hv⟩ :=
      hs _ _ (ha.inter cu) (hb.union cv) h nu ⟨y, hy, Or.inr hv⟩
    · exact ⟨x, ⟨⟨hx, hA⟩, hB⟩, hu⟩
    · exact (hn ⟨x, ⟨hx, hA⟩, hu, hv⟩).elim
  intro u v cu cv sub nu nv
  by_contra hn
  obtain ⟨x, ⟨hx, _⟩, h⟩ := hp _ _ cu cv (inter_subset_left.trans sub)
    (left cu cv sub nu nv hn)
    (left cv cu (union_comm u v ▸ sub) nv nu (inter_comm u v ▸ hn))
  exact hn ⟨x, hx, h⟩

variable {L : Universe} {μ : V 3 → L.M}

lemma past_sub : past L μ ⊆ L.U := by
  rintro _ ⟨_, _, hc⟩
  exact hc.left_mem

namespace IsLower

variable (h : IsLower c ℓ L μ b)
include h

lemma in_past (hz : z ∈ disk) : μ z ∈ past L μ :=
  ⟨_, mem_image_of_mem _ hz, .refl (h.maps hz)⟩

lemma span : L.W.Span μ where
  compact := isCompact_disk
  around := ⟨_, h.mg.toLocal, mapsTo_iff_image_subset.mp h.maps⟩
  cd := h.cd
  spacelike := h.spacelike
  injOn := h.injOn
  toFace θ := (h.boundary θ).2

lemma whole [Wall.FullAPI] : L.W.Whole L.U μ :=
  h.mg.full.whole h.span h.maps

lemma interior_of_pos (hz : z ∈ disk) (hp : 0 < L.Ω (μ z)) :
    z ∈ interior disk := by
  rcases disk_cases hz with hz | ⟨θ, rfl⟩
  · exact hz
  · exact (hp.ne' (h.boundary θ).2).elim

lemma slice_compact : IsCompact (μ '' disk) :=
  isCompact_disk.image_of_continuousOn h.cd.continuousOn

lemma maps_interior : MapsTo μ (interior disk) (interior L.U) :=
  h.span.maps_interior h.mg.toDirichlet h.maps

lemma pos_iff (hz : z ∈ disk) : 0 < L.Ω (μ z) ↔ z ∈ interior disk :=
  ⟨h.interior_of_pos hz, fun hi => h.mg.pos (h.maps_interior hi)⟩

lemma seam :
    interior L.U ∩ μ '' disk = μ '' interior disk := by
  apply Subset.antisymm
  · rintro _ ⟨hi, z, hz, rfl⟩
    exact ⟨z, h.interior_of_pos hz (h.mg.pos hi), rfl⟩
  · exact subset_inter (mapsTo_iff_image_subset.mp h.maps_interior) (image_mono interior_subset)

/-- The inner data agree with those of a smooth spacelike slice even on the leg,
where this smoothness need not come from the core hypothesis. -/
lemma smooth [SurfaceAPI] (hz : z ∈ interior disk) :
    ContDiffAt ℝ ∞ c.d z := by
  have hr := h.mg.einstein.toRegular
  have hp := h.maps_interior hz
  have hzd := interior_subset hz
  have hf := h.cd.cdAt hzd
  have h1 := hr.contDiffAt_first hf hp
  have h2 := hr.contDiffAt_dataK (k := ∞) hf hp
    (tab.spacelike (h.mg.pos hp) (h.spacelike _ hzd))
  have hd : ContDiffAt ℝ ∞ (L.g.data μ) z := h1.prodMk h2
  have hscale : ContDiffAt ℝ ∞ (c.d.scale ℓ) z := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy using (h.data _ hy).symm
  simpa only [Data.scale_scale_inv _ h.pos.ne'] using Data.contDiffAt_scale hscale ℓ⁻¹

variable [Wall.FullAPI] [Wall.CausalAPI]

lemma wall : L.W.dom (past L μ) ⊆ {q | q.1 ≤ b q.2} := by
  rintro _ ⟨x, ⟨hp, hx⟩, rfl⟩
  have eq : ∀ θ, b θ = L.W.cut μ θ := by
    intro θ
    obtain ⟨z, he⟩ := h.mark.symm.subset (show (b θ, θ) ∈ _ from rfl)
    have hs := h.whole.stamp (h.boundary z)
    rw [show L.W.mark (μ z.val) = _ from he] at hs
    exact hs.mem.mp (mem_image_of_mem _ (sphere_mem_disk z))
  exact ((h.whole.stamp ⟨past_sub hp, hx⟩).past.mp hp).trans_eq (eq _).symm

lemma closed : closure (past L μ) ∩ L.U ⊆ past L μ := by
  rw [inter_comm]
  exact h.whole.gh.relClosed_past h.slice_compact h.whole.cauchy.subset

lemma parts : ∃ D, IsClosed D ∧ L.U ⊆ past L μ ∪ D ∧ past L μ ∩ D = μ '' disk := by
  have hs := h.whole.cauchy.subset
  have hc := h.whole.gh.relClosed_future h.slice_compact hs
  exact ⟨_, isClosed_closure,
    fun _ hx => (h.whole.past_or_future hx).imp_right (fun h => subset_closure h),
    Subset.antisymm
      (fun _ hx => h.whole.cauchy.acausal.mem_of_future_of_past (hc ⟨past_sub hx.1, hx.2⟩) hx.1)
      (subset_inter (Lor.subset_past hs) ((Lor.subset_future hs).trans subset_closure))⟩

lemma connected : IsConnected (interior L.U ∩ past L μ) := by
  refine ⟨⟨_, h.maps_interior zero_mem_interior_disk,
    h.in_past (interior_subset zero_mem_interior_disk)⟩, ?_⟩
  obtain ⟨D, hD, hu, eq⟩ := h.parts
  have he : interior L.U ∩ closure (past L μ) = interior L.U ∩ past L μ :=
    Subset.antisymm (fun _ hx => ⟨hx.1, h.closed ⟨hx.2, interior_subset hx.1⟩⟩)
      (inter_subset_inter_right _ subset_closure)
  rw [← he]
  have hc := h.mg.interior_preconnected h.whole.connected.isPreconnected
  apply preconnected_left hc isClosed_closure hD
    (interior_subset.trans (hu.trans (union_subset_union subset_closure subset_rfl)))
  rw [he, inter_assoc, eq, h.seam]
  exact convex_disk.interior.isPreconnected.image _ (h.cd.continuousOn.mono interior_subset)

lemma local_before {x} (hx : x ∈ past L μ) (hn : x ∉ μ '' disk) :
    ∀ᶠ y in 𝓝 x, 0 ≤ L.Ω y → y ∈ past L μ := by
  obtain ⟨D, hc, hu, hd⟩ := h.parts
  have hm : x ∈ Dᶜ := fun he => hn ((Set.ext_iff.mp hd _).mp ⟨hx, he⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds hm,
    wall_local_mem h.mg.isOpen (past_sub hx)] with y hy he hp
  exact (hu (he hp)).resolve_right hy

lemma local_slice (hz : z ∈ disk) {t} (ht : L.W.Clock μ z t) :
    ∀ᶠ y in 𝓝 (μ z), y ∈ past L μ ↔ 0 ≤ L.Ω y ∧ t y ≤ 0 := by
  filter_upwards [eventually_nhdsWithin_iff.mp (h.whole.clock_side hz ht),
    wall_local_mem h.mg.isOpen (h.maps hz)] with y hy he
  exact ⟨fun hp => ⟨h.mg.nonneg (past_sub hp), (hy (past_sub hp)).past.mp hp⟩,
    fun h => (hy (he h.1)).past.mpr h.2⟩

end IsLower

section

lemma Setup.Valid.smooth [SurfaceAPI] (h : j.Valid) (hz : z ∈ interior disk \ baseDisk) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ j.c.fold y := by
  have ht : 1 / 4 < World.radClock z :=
    lt_trans (by norm_num) (lt_of_not_ge hz.2)
  have eq : j.c.fold =ᶠ[𝓝 z] j.c.d :=
    (World.continuous_radClock.continuousAt.eventually (lt_mem_nhds ht)).mono
      fun _ => h.core.leg
  filter_upwards [isOpen_interior.mem_nhds hz.1, eq.eventually_nhds] with y hy he
  exact (h.lower.smooth hy).congr_of_eventuallyEq he

namespace Setup.Ready

variable (h : j.Ready)
include h

lemma region :
    j.under.tile.P = interior j.L.U ∩ past j.L j.μ :=
  Set.ext fun _ => by
    rw [mem_inter_iff, h.lower.mg.interior_iff]
    change _ ∧ 0 < j.left.Ω _ ↔ _
    rw [tab.pos h.lower.pos]
    exact ⟨fun hx => ⟨⟨past_sub hx.1, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩

variable [Wall.FullAPI] [Wall.CausalAPI]

lemma below [ClockAPI] :
    j.left.Below (past j.L j.μ) j.μ disk where
  maps := fun _ => h.lower.in_past
  cd _ hz := (h.lower.cd.cdAt hz).of_le (by decide)
  space := h.lower.spacelike
  proper _ _ _ := proper isCompact_disk h.lower.cd.continuousOn
  inj := h.lower.injOn
  clock _ hz := by
    obtain ⟨t, ht⟩ := ClockAPI.exists_clock (X := j.left)
      ((h.lower.cd.cdAt hz).of_le (by decide)) (h.lower.spacelike _ hz)
      (h.lower.mg.toBasic.good (h.lower.maps hz))
    exact ⟨t, ht, (h.lower.local_slice hz ht).mono fun _ he hp => (he.mp hp).2⟩

lemma tile_ok [ClockAPI] [Lor.PathTheory] : j.under.tile.Ok j.L.h where
  DW := subset_rfl
  PD := fun _ hx => hx.1
  entry_W := empty_subset _
  exit_W := mapsTo_iff_image_subset.mp h.below.maps
  open_D _ _ := self_mem_nhdsWithin
  open_P := by
    rw [h.region]
    exact fun _ hx => inter_mem
      (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx.1)) self_mem_nhdsWithin
  blocks_entry _ hx := hx.elim
  blocks_exit := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, he⟩ := h.below.clock z hz
    have hb := blocks h.lower.mg.toGood (h.lower.maps hz) ht.1
    filter_upwards [hb.2, he.filter_mono Lor.after_le] with y hy he hw
    exact hy.resolve_right (not_lt.mpr ((he hw).trans_eq ht.2.self_of_nhds.symm))
  prev x hx := by
    obtain ⟨hi, y, hy, hc⟩ := (Set.ext_iff.mp h.region _).mp hx.1
    exact ⟨_, mem_interior_iff_mem_nhds.mp hi, fun _ hb => ⟨y, hy, hb.trans hc⟩⟩
  next x hx := by
    apply Lor.after_le
    obtain ⟨hi, hw⟩ := (Set.ext_iff.mp h.region _).mp hx.1
    filter_upwards [h.lower.local_before hw hx.2, mem_interior_iff_mem_nhds.mp hi]
      with y he hy using he (h.lower.mg.nonneg hy)

lemma bot [ClockAPI] [Lor.PathTheory] [SurfaceAPI] [Lor.PushAPI] : j.UnderOk where
  margin := by
    rw [h.lower.lam]
    have hg := h.lower.mg.toGood.of_le (le_trans (by decide) h.low) j.high
    exact tab.margin h.lower.pos hg (h.left_reg.of_le (add_le_add_left j.high 1))
      h.low past_sub h.lower.closed
  below := h.below
  tile_ok := h.tile_ok
  connected := h.region.symm ▸ h.lower.connected
  noRay _ := h.lower.whole.not_ray_past
  closed := isCompact_disk.isClosed
  wide _ hz := mem_interior_iff_mem_nhds.mp (mem_interior_disk.mpr
    ((small_baseDisk hz).trans (by norm_num)))
  local_before _ := h.lower.local_before
  local_slice _ hz _ ht := (h.lower.local_slice hz ht).mono
    fun _ he hp ht => he.mpr ⟨hp, ht⟩
  face _ hz ho := (disk_cases hz).resolve_left fun hi => ((h.lower.pos_iff hz).mpr hi).ne' ho
  wall := h.lower.wall
  dataAt z hz ho := by
    apply tab.dataAt h.lower.mg.toGood h.lower.pos ho
      ((h.lower.cd.cdAt hz).of_le (by decide))
    have hi := h.lower.interior_of_pos hz
      ((tab.pos h.lower.pos).mp (ho.self_of_nhds.symm ▸ zero_lt_one))
    filter_upwards [isOpen_interior.mem_nhds hi] with y hy
    exact ⟨h.lower.maps (interior_subset hy), h.lower.spacelike _ (interior_subset hy),
      h.lower.data _ hy⟩
  smooth _ := h.smooth

end Setup.Ready

variable [Wall.FullAPI] [Wall.CausalAPI]

lemma Setup.Plan.pieces [ClockAPI] [Lor.PathTheory] [Lor.LimitAPI] [SurfaceAPI]
    [Lor.PushAPI] (h : j.Plan a s) : j.Pieces a s :=
  ⟨h, h.bot, h.top⟩

end

/-! ### Getting matching trims -/

lemma wallLabel_eq (c : Core) (z : V 3) :
    wallLabel c.h.toRadGraph z = min (1 / 100) (c.sec z - rad z) := by
  rw [wallLabel, Core.sec, ← div_div, show World.rim ^ 2 = 1 / 64 by
    unfold World.rim; norm_num]

lemma HasCore.front [FrontLabelAPI] (hc : HasCore r c) :
    FrontLabel c.h.toRadGraph (wallLabel c.h.toRadGraph) (1 / 200) := by
  obtain ⟨_, _, _, _, hw⟩ := hc.fills
  exact FrontLabelAPI.wall (hc.basic.reg.of_le le_add_self)
    fun t ht x hx => ⟨(hw t ht x hx).1, hc.basic.upper ht hx⟩

lemma Setup.Ready.plan [FrontLabelAPI] [LowerAPI] (h : j.Ready) :
    ∃ a s, j.Plan a s := by
  obtain ⟨wide, _, hf, eq, hw⟩ := h.core.fills
  have hp : Payload j.c.lam j.k j.c.gi j.c.repaired wide j.c.d j.c.fold := by
    rw [eq]
    exact hf.payload h.low j.high
  have pos : 0 < min j.A.δ (1 / 1000) := lt_min h.upper.pos (by norm_num)
  obtain ⟨a, ⟨s, hs, hw, hl, ha, hb⟩, ha₀, hm⟩ :=
    ((h.core.front.trim hf.trim hw).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT pos))).exists
  obtain ⟨halt, has⟩ := lt_min_iff.mp hm
  have small : a < 1 / 100 := has.trans (by norm_num)
  refine ⟨a, s, h, ha₀, halt, has, hw, hp.narrow hs hl, ?_, ?_⟩
  · simp only [ha, wallLabel_eq, min_le_iff, small.not_ge, false_or]
  · simp only [hb, wallLabel_eq, min_lt_iff, small.asymm, false_or]

end Input

/-!
## Preparing a common collar

For gluing as in ADm1 we adjust representatives before gluing:

* Take lower ambient atlas smooth.
* Near the cut on the wall there is already a smooth match of the
  two pieces by uniqueness up to the wall. We adopt the **upper**
  representative there as lower compactification, matching even beyond
  the wall. This avoids changing the through-wall upper metric in
  any way that might interfere with opticality. The matching is
  also one of parametrized seam germs through the wall (by changing
  one parametrization outside the disk).
* Finally, compress defining functions throughout so they're constant
  away from the wall. This prepares for the ordinary interior gluing,
  preserving even ambient collar agreement.
-/

section Normalize

variable {j : Setup} {z : V 3}

/-- One step on the way to a ready setup. -/
def Setup.Reduce (j j' : Setup) : Prop :=
  j'.Valid ∧ (j'.Solved → j.Solved)

/-! ### Changing the lower piece -/

variable {N : Mfd 4} {X : Wall N} {T : Set N}

abbrev Setup.replace (j : Setup) (X : Wall N) (T : Set N)
    (f : j.L.M → N) (τ : V 3 → N) : Setup :=
  { j with L := ⟨N, X, T, f ∘ j.L.σ⟩, μ := τ }

namespace Setup.Valid

section

variable [Lor.PathCalc] [SurfaceAPI]

lemma replace (h : j.Valid) {f : j.L.M → N} {τ : V 3 → N}
    (ht : X.Local ∞ T) (i : j.L.W.Emb X ∞ j.L.U T f) (surj : f '' j.L.U = T)
    (cd : CdNear (flat 3) N ∞ τ disk) (eq : EqOn (f ∘ j.μ) τ disk) :
    j.Reduce (j.replace X T f τ) := by
  have g := h.lower.mg
  have hi := i.maps g.toBasic
  have mg : X.MG T (f ∘ j.L.σ) := by
    have hd := g.whole.image ht i
    rw [surj] at hd
    refine ⟨⟨?_, g.slice.image g.toLocal ht i, hd.cauchy⟩, ?_⟩
    · -- injective markings, from the original universe
      refine ⟨ht, ?_⟩
      rw [← surj, i.face_image g.toBasic ht.toBasic]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
      exact congrArg f (g.injOn hx hy ((i.mark hx).symm.trans (he.trans (i.mark hy))))
    · intro _ _ _ _ hu he
      obtain ⟨d, hd, hm⟩ := g.terminal hu (he.trans
        (g.whole.span.imm_data g.toDirichlet ht.toBasic i.toImm g.slice.maps))
      exact ⟨_, i.comp hd hu.toBasic, fun _ hz => congrArg f (hm hz)⟩
  have c := i.asCopy g.toLocal ht h.lower.maps.image_subset
  have s := (h.lower.span.copy c).congr cd eq.symm
  have m := (hi.comp h.lower.maps).congr eq
  have rim := (Wall.rim_congr eq.symm).trans (h.lower.span.toFace.copy_rim c)
  constructor
  · refine ⟨h.hr, h.core, ⟨h.lower.pos, h.lower.lam, mg, cd, m, s.injOn, s.spacelike, ?_,
      s.boundary m, (congrArg range rim).trans h.lower.mark, ?_⟩,
      h.upper, fun θ => (congrFun rim θ).trans (h.ring θ)⟩
    · intro z hz
      obtain ⟨_, ⟨w, hw, rfl⟩, hc⟩ := h.lower.after hz
      change τ z ∈ _
      exact (eq hz) ▸ ⟨_, mem_image_of_mem _ hw, i.map_chron g.toBasic ht.toBasic hc⟩
    · intro z hz
      have hd := Wall.data_eq_iff.mp
        ((Wall.data_congr eq.symm).trans (h.lower.span.copy_data c)) z hz
      exact (Prod.ext hd.1 hd.2).trans (h.lower.data z hz)
  rintro ⟨M, e, hc, hl, hu⟩
  have pe : f '' past j.L j.μ = X.h.past T (τ '' disk) := by
    rw [← eq.image_eq]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, hc⟩, rfl⟩
      exact ⟨_, mem_image_of_mem _ hz, i.map_causal g.toBasic ht.toBasic hc⟩
    · have : Nonempty j.L.M := ⟨j.L.σ 0⟩
      obtain ⟨r, hr, inv⟩ := i.exists_inverse g.toBasic ht.toBasic
      rw [surj] at hr
      rintro y ⟨_, ⟨z, hz, rfl⟩, hc⟩
      obtain ⟨x, hx, rfl⟩ := surj.symm.subset hc.left_mem
      have c := hr.map_causal ht.toBasic g.toBasic hc
      rw [inv hx, Function.comp_apply, inv (h.lower.maps hz)] at c
      exact ⟨x, ⟨_, mem_image_of_mem _ hz, c⟩, rfl⟩
  have he : EqOn ((e ∘ f) ∘ j.μ) (e ∘ τ) disk := fun _ hz => congrArg _ (eq hz)
  refine ⟨M, e ∘ f, hc, ⟨?_, ?_, he.image_eq.trans hl.slice,
    fun z hz => (he ?_).trans (hl.chart z hz), hl.dom⟩, hu⟩
  · obtain ⟨V, hv, _, hs, emb⟩ := hl.emb
    have ho := hv.isOpen.preimage i.cdNear.continuousOn (fun _ hx => ht.nonneg (hi hx))
    have hg := g.toGood.mono ho
    exact ⟨_, hg, ho.subset, fun _ hx => ⟨past_sub hx,
      hs (pe.subset (mem_image_of_mem _ hx))⟩,
      emb.comp (i.mono ho.subset (fun _ hx => hx.2)) hg.toBasic⟩
  · rw [image_comp, pe]
    exact hl.image
  · exact mem_disk.mpr (le_trans hz (by unfold World.rim; norm_num))

lemma nice [Wall.FullAPI] (h : j.Valid) : ∃ j', j.Reduce j' ∧ Reg j'.L.M ∞ := by
  have g := h.lower.mg
  obtain ⟨_, _, _, _, hr, hf, hw, he, hm⟩ := g.whole.span.exists_full
  have mg := hf.mg (hw.span.slice hw.maps (by rw [hm]; exact g.slice.rim))
  obtain ⟨_, i, _, hi⟩ := g.iso mg he.symm
  exact ⟨_, h.replace hw.toLocal i hi
    ((i.cdNear.of_le le_self_add).comp h.lower.cd h.lower.maps) (fun _ _ => rfl), hr⟩

end

end Setup.Valid

/-! ### Adhering along a ring -/

def belt (r : ℝ) : Set (V 3) := {z ∈ disk | r ≤ rad z}

lemma compact_belt (r : ℝ) : IsCompact (belt r) :=
  isCompact_disk.inter_right (isClosed_le continuous_const continuous_rad)

abbrev band := belt (1 / 2)
abbrev collar := belt (3 / 4)

lemma collar_subset : collar ⊆ band :=
  fun _ hz => ⟨hz.1, le_trans (by norm_num) hz.2⟩

open World.Panel

lemma outer (hz : z ∈ band) : z ∉ baseDisk :=
  fun hh => (Setup.small_baseDisk hh).not_ge hz.2

namespace Setup.Valid

variable (h : j.Valid)
include h

lemma back (hz : z ∈ band) : j.c.sec z - rad z ≤ 0 :=
  sub_nonpos.mpr <| (h.core.sec_lt_rim z).le.trans
    (le_trans (by unfold World.rim; norm_num) hz.2)

lemma band_bottom (hz : z ∈ band) : tx 0 z ∈ j.A.K :=
  (h.upper.bottom _).mpr ⟨hz.1, (h.back hz).trans h.upper.pos.le⟩

lemma band_data (hz : z ∈ band) (hi : z ∈ interior disk) :
    j.A.W.g.data (tx 0) z = j.L.g.data j.μ z := by
  rw [h.upper.data _ hi ((h.back hz).trans_lt h.upper.pos), h.lower.data _ hi]
  have hl := h.core.leg (lt_trans (by norm_num) (lt_of_not_ge (outer hz)))
  exact congrArg (fun p => (j.ℓ ^ 2 • p.1, j.ℓ • p.2)) hl

lemma band_match (hz : z ∈ band) :
    (j.A.W.data (tx 0)).h z = (j.L.W.data j.μ).h z ∧
      (j.A.W.data (tx 0)).k z = (j.L.W.data j.μ).k z := by
  by_cases hi : z ∈ interior disk
  · rw [Wall.data_h hi, Wall.data_h hi, Wall.data_k hi, Wall.data_k hi]
    exact ⟨congrArg Prod.fst (h.band_data hz hi), congrArg Prod.snd (h.band_data hz hi)⟩
  · simp only [Wall.data, indicator_of_notMem hi, and_self]

lemma bottom_pos (hz : tx 0 z ∈ j.A.K) :
    0 < j.A.W.Ω (tx 0 z) ↔ z ∈ interior disk := by
  rw [h.upper.pos_iff hz, sp_tx]

lemma band_face (θ : sph 2) (hz : θ.val ∈ band) :
    j.A.W.Ω (tx 0 θ.val) = 0 := by
  have hx := h.band_bottom hz
  refine le_antisymm (le_of_not_gt fun hp => ?_) (h.upper.good.nonneg (h.upper.sub hx))
  exact (mem_interior_disk.mp ((h.bottom_pos hx).mp hp)).ne (rad_eq_one.mpr θ.property)

variable [Lor.PathTheory] [SurfaceAPI]

/-- Smoothness lifts right at the seam on the leg.
The only possible foot on the bottom is the point itself. -/
lemma band_smooth (hz : z ∈ band) :
    tx 0 z ∈ j.A.W.region ∞ := by
  have hx := h.band_bottom hz
  have hu := (h.upper.label_le (neg_nonpos.mpr h.upper.pos.le) hx).mpr (h.back hz)
  have sole : ∀ y, j.A.W.h.Causal j.A.K (tx 0 y) (tx 0 z) → y = z := by
    intro y hc
    apply (show Function.LeftInverse sp (tx 0) from sp_tx _).injective
    by_contra hn
    have ht := hc.temporal_lt h.upper.goodOn h.upper.temporal hn
    rw [tx_zero, tx_zero] at ht
    exact lt_irrefl _ ht
  obtain ⟨_, _, hg, hx'⟩ := h.upper.lift _ hx (hu.trans_lt h.upper.pos)
    (fun y hi hc => h.smooth ⟨hi, (sole y hc) ▸ outer hz⟩)
  exact ⟨_, hg.toLocal, hx'⟩

lemma section_band : j.A.W.Section ∞ band (tx 0) where
  compact := compact_belt _
  around := ⟨_, Wall.local_region (by decide) le_rfl reg_flat,
    image_subset_iff.mpr fun _ => h.band_smooth⟩
  cd := ⟨_, isOpen_univ, subset_univ _, fun z _ => (cd_tx 0 z).cdWithinAt⟩
  spacelike _ hz := h.upper.space (h.band_bottom hz)
  injOn := (show Function.LeftInverse sp (tx 0) from sp_tx _).injective.injOn

lemma adhere [Wall.AdhereAPI] :
    ∃ f, j.A.W.Copy j.L.W ∞ ((tx 0) '' collar) f ∧
      ∀ z ∈ collar, f ∘ (tx 0) =ᶠ[𝓝[disk] z] j.μ := by
  refine h.section_band.adherePart (h.lower.span.mono (compact_belt _) (fun _ hz => hz.1))
    h.band_face (fun _ _ => h.lower.span.toFace _)
    (fun _ hz => (h.band_match hz).1) (fun _ hz => (h.band_match hz).2)
    (fun _ _ => (h.ring _).symm) (fun _ hz => hz.1) (compact_belt _) collar_subset ?_
  exact fun _ hz => inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (continuous_rad.continuousAt (le_mem_nhds (lt_of_lt_of_le (by norm_num) hz.2))))

end Setup.Valid

structure Collar (j : Setup) (f : OpenPartialHomeomorph (V 4) j.L.M) : Prop where
  copy : j.right.Copy j.left j.k f
  source : ∀ z ∈ collar, tx 0 z ∈ f.source
  seam : ∀ z ∈ collar, f ∘ tx 0 =ᶠ[𝓝 z] j.μ
  mark : ∀ x ∈ f.source, j.A.W.Ω x = 0 → j.L.mark (f x) = j.A.W.mark x

namespace Setup.Valid

lemma adjust_seam (h : j.Valid) {f : (V 4) → j.L.M}
    (hf : CdNear (flat 3) j.L.M ∞ (f ∘ tx 0) collar)
    (eq : ∀ z ∈ collar, f ∘ tx 0 =ᶠ[𝓝[disk] z] j.μ) :
    ∃ τ, CdNear (flat 3) j.L.M ∞ τ disk ∧ EqOn j.μ τ disk ∧
      ∀ z ∈ collar, f ∘ tx 0 =ᶠ[𝓝 z] τ := by
  classical
  let τ := disk.piecewise j.μ (f ∘ tx 0)
  have e {z} (hz : z ∈ disk) : j.μ z = τ z := (piecewise_eq_of_mem _ _ _ hz).symm
  have g (z) (hz : z ∈ collar) : f ∘ tx 0 =ᶠ[𝓝 z] τ := by
    filter_upwards [eventually_nhdsWithin_iff.mp (eq z hz)] with y he
    by_cases hy : y ∈ disk
    · exact (he hy).trans (e hy)
    · exact (piecewise_eq_of_notMem _ _ _ hy).symm
  refine ⟨τ, cdNear_iff.mpr (fun z hz => ?_), fun _ => e, g⟩
  rcases disk_cases hz with hi | ⟨θ, rfl⟩
  · have eq : j.μ =ᶠ[𝓝 z] τ := (isOpen_interior.eventually_mem hi).mono
      fun _ hy => e (interior_subset hy)
    exact ((h.lower.cd.eventually hz).and eq.eventually_nhds).mono fun _ hy =>
      hy.1.congr_of_eventuallyEq (EventuallyEq.symm hy.2)
  · have hc : θ.val ∈ collar := ⟨hz, by rw [rad_eq_one.mpr θ.property]; norm_num⟩
    exact ((hf.eventually hc).and (g _ hc).eventually_nhds).mono fun _ hy =>
      hy.1.congr_of_eventuallyEq (EventuallyEq.symm hy.2)

lemma adopt [Lor.PathTheory] [SurfaceAPI] [Wall.AdhereAPI] [Wall.AdoptAPI]
    (h : j.Valid) (hr : Reg j.L.M ∞) :
    ∃ j', j.Reduce j' ∧ Reg j'.L.M ∞ ∧ ∃ f, Collar j' f := by
  obtain ⟨_, c, eq⟩ := h.adhere
  obtain ⟨f, rfl, hs, cf, ci, inv⟩ := c.exists_oph
  let K := tx 0 '' collar
  have hx : f '' K = j.μ '' collar := by
    rw [show K = tx 0 '' collar from rfl, ← image_comp]
    exact EqOn.image_eq (fun _ hz => (eq _ hz).self_of_nhdsWithin hz.1)
  have hk := (compact_belt _).image_of_continuousOn
    (h.lower.cd.continuousOn.mono (fun _ (hz : _ ∈ collar) => hz.1))
  obtain ⟨Y, hm, ht, i, ha, _⟩ := h.lower.mg.adopt (V := univ) (hx.symm ▸ hk)
    (hx.subset.trans (image_subset_iff.mpr fun _ hz => h.lower.maps hz.1))
    (by rw [interior_univ]; exact subset_univ _) inv
  have b := h.lower.mg.toBasic
  have ei := i.inverse ht.toBasic b (r := id) (fun _ _ => rfl)
    (by rw [image_id]; exact b.reg)
  rw [image_id] at ei
  have cd : CdNear (flat 3) (flat 4) ∞ (tx 0) collar :=
    ⟨_, isOpen_univ, subset_univ _, fun z _ => (cd_tx 0 z).cdWithinAt⟩
  obtain ⟨τ, ht', eq', g⟩ := h.adjust_seam (c.cdNear.comp cd (mapsTo_image ..)) eq
  refine ⟨_, h.replace ht ei (image_id _) ht' eq', hr, ?_⟩
  -- Restrict to an ambient patch, valid even beyond the wall.
  let A := {p | Y.h.cone (f p) = (j.A.W.h.pullback j.L.M f.symm).cone (f p) ∧
    Y.Ω (f p) = j.A.W.Ω (f.symm (f p)) ∧
    (j.A.W.Ω p = 0 → Y.mark (f p) = j.A.W.mark p)}
  have hs' : K ⊆ interior A := by
    obtain ⟨_, _, hw, _, hsub, e⟩ := c
    intro p hp
    obtain ⟨eqh, eqo⟩ := ha _ (mem_image_of_mem _ hp)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(f.continuousAt (hs hp)).eventually (eqh.and eqo), hw.eventually (hsub hp)]
      with y hy he
    exact ⟨hy.1, hy.2, fun ho => (congrFun hm _).trans (e.mark ⟨he.mpr ho.ge, ho⟩)⟩
  let e := f.restrOpen (interior A) isOpen_interior
  have jac_inv {p} (hp : p ∈ f.source) := jac_left_inv
    ((cf.cdAt (f.open_source.mem_nhds hp)).of_le le_add_self)
    ((ci.cdAt (f.open_target.mem_nhds (f.map_source hp))).of_le le_add_self)
    (f.eventually_left_inverse hp)
  have hK : K ⊆ e.source := subset_inter hs hs'
  refine ⟨e, ?_, fun _ hz => hK (mem_image_of_mem _ hz), g,
    fun _ hp => (interior_subset hp.2).2.2⟩
  change j.right.Copy (tab Y j.ℓ) j.k e
  refine ⟨⟨⟨e.open_source, e.mapsTo, (cf.of_le (add_le_add_left j.high 1)).mono inter_subset_left,
    ?_, ?_⟩, e.injOn⟩, ?_⟩
  · intro p hp
    change (Y.h.cone (f p)).pull (jac (flat 4) j.L.M f p) = _
    rw [(interior_subset hp.2).1]
    change ((j.A.W.h.cone _).pull _).pull _ = _
    rw [← Cone.pull_mul, jac_inv hp.1, Cone.pull_one, f.left_inv hp.1]
  · intro p hp
    have ht := congrArg Matrix.det (jac_inv hp.1)
    rw [Matrix.det_mul, Matrix.det_one] at ht
    exact right_ne_zero_of_mul_eq_one ht
  · intro p hp
    change _ * Y.Ω (f p) = _
    rw [(interior_subset hp.2).2.1, f.left_inv hp.1]

end Setup.Valid

/-! ### Compressing defining functions -/

structure Modulator where
  f : ℝ → ℝ
  pos : ∀ x, 0 < f x
  cd : ContDiff ℝ ∞ f

namespace Modulator

variable (m : Modulator)

abbrev wall (W : Wall N) : Wall N :=
  ⟨rescale W.h (fun x => m.f (W.Ω x) ^ 2), fun x => m.f (W.Ω x) * W.Ω x, W.mark⟩

abbrev upper (A : Upper) : Upper := { A with W := m.wall A.W }

variable {k : ℕ∞ω} {W : Wall N}

lemma cdAt {x} (hx : CdAt N line k W.Ω x) (hk : k ≤ ∞) :
    CdAt N line k (m.f ∘ W.Ω) x :=
  ((cdAt_iff_contDiffAt line line).mpr (m.cd.of_le hk).contDiffAt).comp x hx

lemma gauge (h : W.Basic k T) : W.GaugeChange (m.wall W) k T :=
  ⟨RegNear.scale h.regularNear
      (cdNear_iff.mpr fun _ hx => (h.cdNear.eventually hx).mono fun _ hy =>
        (m.cdAt hy h.high).pow 2)
      (fun _ _ => sq_pos_of_pos (m.pos _)),
    cdNear_iff.mpr fun _ hx => (h.cdNear.eventually hx).mono fun _ hy =>
      (m.cdAt hy h.high).mul hy,
    fun _ _ => ⟨_, m.pos _, rfl, rfl⟩, fun _ _ => rfl⟩

lemma zero {x} : (m.wall W).Ω x = 0 ↔ W.Ω x = 0 :=
  mul_eq_zero.trans (or_iff_right (m.pos _).ne')

lemma dom (T : Set N) : (m.wall W).dom T = W.dom T :=
  congrArg (W.mark '' ·) (Set.ext fun _ => and_congr_right (fun _ => m.zero))

lemma causal {x v} : (m.wall W).h.causal x v ↔ W.h.causal x v :=
  Cone.scale_causal _ (sq_pos_of_pos (m.pos _))

lemma same : (m.wall W).h.SameCones W.h :=
  ⟨rfl, funext fun _ => funext fun _ => propext m.causal⟩

lemma phys (h : W.Basic k T) {x} (hx : x ∈ interior T) :
    (m.wall W).g.cone =ᶠ[𝓝 x] W.g.cone := by
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  have e := ((m.gauge h).emb h).phys.cone _ hy
  rwa [jac_id, Cone.pull_one] at e

lemma ray {A : Upper} {x} :
    (m.upper A).ray x = (m.f (A.W.Ω x) ^ 2)⁻¹ • A.ray x := by
  unfold Upper.ray
  change -(((_ : ℝ) • _)⁻¹ *ᵥ _) = _
  rw [mat_inv_real_smul, Matrix.smul_mulVec, ← smul_neg]

lemma isUpper [SurfaceAPI] [CurvatureAPI] (h : j.Valid) :
    IsUpper j.r j.c j.ℓ j.b (m.upper j.A) j.d :=
  { h.upper with
    good := (m.gauge h.upper.good.toBasic).good h.upper.good
    temporal x hx :=
      let t := h.upper.temporal x hx
      ⟨t.cdAt, fun _ hv => t.pos _ (m.causal.mp hv)⟩
    optical x hx hd := by
      obtain ⟨cd, ev⟩ := h.upper.optical x hx hd
      refine ⟨cd, ev.mono ?_⟩
      rintro y ⟨hc, hn, he⟩
      rw [m.ray]
      have hp := inv_pos.mpr (sq_pos_of_pos (m.pos (j.A.W.Ω y)))
      refine ⟨m.causal.mpr (Cone.causal.smul hc hp.le), smul_ne_zero hp.ne' hn, ?_⟩
      change bil ((_ : ℝ) • _) _ _ = _
      rw [smul_bil, bil_smul_left, bil_smul_right, he, mul_zero, mul_zero, mul_zero]
    transverse x hx hd := by
      have ho := m.zero.mp hx.2
      have cd := (h.upper.good.cdNear.cdAt (h.upper.sub hx.1)).of_le h.upper.good.one_le
      rw [jac_of_mul (s := (m.upper j.A).W.Ω) cd (m.cdAt cd (by decide)) ho
        (Eventually.of_forall fun _ => rfl),
        m.ray, Matrix.smul_mulVec, Matrix.mulVec_smul]
      exact mul_neg_of_pos_of_neg (m.pos _) (mul_neg_of_pos_of_neg
        (inv_pos.mpr (sq_pos_of_pos (m.pos _))) (h.upper.transverse x ⟨hx.1, ho⟩ hd))
    data z hz hl := by
      have hx := (h.upper.bottom _).mpr ⟨interior_subset hz, hl.le⟩
      have hp := h.upper.good.interior_iff.mpr ⟨h.upper.sub hx, (h.bottom_pos hx).mpr hz⟩
      exact (tab.data_congr (m.phys h.upper.good.toBasic hp)).trans (h.upper.data z hz hl)
    lift y hy hl hf := by
      obtain ⟨_, hs, hw, hx⟩ := h.upper.lift y hy hl (fun _ hz hc =>
        hf _ hz (show (m.wall j.A.W).h.Causal _ _ _ by rwa [m.same.causal_rel]))
      exact ⟨_, hs, (m.gauge hw.toBasic).good hw, hx⟩
    dom_subset := (m.dom _).subset.trans h.upper.dom_subset
    dom_pre := (m.dom _).trans h.upper.dom_pre
    dom_end := (m.dom _).trans h.upper.dom_end }

abbrev right (j : Setup) : Setup := { j with A := m.upper j.A }

abbrev both (j : Setup) : Setup := { m.right j with L := { j.L with W := m.wall j.L.W } }

variable [SurfaceAPI] [CurvatureAPI]

lemma reduce_right (h : j.Valid) : j.Reduce (m.right j) := by
  refine ⟨⟨h.hr, h.core, h.lower, m.isUpper h, h.ring⟩, ?_⟩
  rintro ⟨M, e, hc, hl, V, f, hv, hs, hk, hi⟩
  have b := m.isUpper h
  have hu := h.upper.good.mono (hv.isOpen.mono hs b.good.isOpen.subset)
  exact ⟨M, e, hc, hl, V, f, hu, hs, hk,
    hi.comp ((m.gauge hu.toBasic).emb hu.toBasic) hu.toBasic⟩

lemma reduce [Lor.PathCalc] (h : j.Valid) : j.Reduce (m.both j) := by
  obtain ⟨hr, he⟩ := m.reduce_right h
  have g := h.lower.mg
  have hm := m.gauge g.toBasic
  obtain ⟨hv, he'⟩ := hr.replace (hm.isLocal g.toLocal) (hm.emb g.toBasic)
    (image_id _) h.lower.cd (fun _ _ => rfl)
  exact ⟨hv, fun hs => he (he' hs)⟩

end Modulator

lemma modulator {d ℓ : ℝ} (hd : 0 < d) (hl : 0 < ℓ) :
    ∃ m : Modulator, ∀ x, d ≤ x → ℓ * (m.f x * x) = 1 := by
  let t := fun x => Real.smoothTransition (x / d)
  let g := fun x => ℓ * ((1 - t x) + t x * x)
  have hp (x) : 0 < g x := by
    apply mul_pos hl
    rcases (show 0 ≤ t x from Real.smoothTransition.nonneg _).eq_or_lt with he | he
    · rw [← he, sub_zero, zero_mul, add_zero]
      exact zero_lt_one
    refine add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (mul_pos he (lt_of_not_ge (fun hx => he.ne' ?_)))
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hd.le)
  have ht : ContDiff ℝ ∞ t := Real.smoothTransition.contDiff.comp (contDiff_id.div_const d)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.mul ((contDiff_const.sub ht).add (ht.mul contDiff_id))
  refine ⟨⟨g⁻¹, fun _ => inv_pos.mpr (hp _), hg.inv (fun _ => (hp _).ne')⟩, fun x hx => ?_⟩
  change ℓ * ((g x)⁻¹ * x) = _
  have ht : t x = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr hx)
  have eq : ℓ * x = g x := by simp only [g, ht, sub_self, one_mul, zero_add]
  rw [mul_left_comm, eq, inv_mul_cancel₀ (hp x).ne']

lemma Collar.copy_both {f} (h : Collar j f) (m : Modulator) (hl : 0 < j.ℓ) :
    (m.both j).right.Copy (m.both j).left j.k f := by
  have ho {x} (hx : x ∈ f.source) : j.L.W.Ω (f x) = j.A.W.Ω x :=
    mul_left_cancel₀ hl.ne' (h.copy.omega _ hx)
  refine ⟨{ h.copy.iso with cone := fun x hx => ?_ }, fun x hx => ?_⟩
  · change ((j.left.h.cone _).scale (m.f (j.L.W.Ω (f x)) ^ 2)).pull
      (jac j.right.N j.left.N f x) = _
    rw [Cone.pull_scale, h.copy.iso.cone _ hx, ho hx]
    rfl
  · change _ * (m.f (j.L.W.Ω (f x)) * j.L.W.Ω (f x)) = _
    rw [ho hx]

namespace Setup.Valid

lemma threshold (h : j.Valid) :
    ∃ d, 0 < d ∧
      (∀ z ∈ disk \ collar, d < j.L.W.Ω (j.μ z)) ∧
      (∀ z ∈ disk \ collar, tx 0 z ∈ j.A.K → d < j.A.W.Ω (tx 0 z)) := by
  let S := {z ∈ disk | rad z ≤ 3 / 4}
  have hs : IsCompact S :=
    isCompact_disk.inter_right (isClosed_le continuous_rad continuous_const)
  have sub : disk \ collar ⊆ S :=
    fun _ hz => ⟨hz.1, (lt_of_not_ge (fun h => hz.2 ⟨hz.1, h⟩)).le⟩
  have hi : S ⊆ interior disk := fun _ hz =>
    mem_interior_disk.mpr (hz.2.trans_lt (by norm_num))
  obtain ⟨a, ha, hL⟩ := hs.exists_forall_le'
    ((h.lower.mg.cdNear.continuousOn.comp h.lower.cd.continuousOn h.lower.maps).mono
      (hi.trans interior_subset)) (fun _ hz => h.lower.span.pos (hi hz))
  have c : Continuous (tx (n := 3) 0) := continuous_const.tx continuous_id'
  obtain ⟨b, hb, hR⟩ := (hs.inter_right
    (h.upper.compact.isClosed.preimage c)).exists_forall_le'
      (h.upper.good.cdNear.continuousOn.comp c.continuousOn (fun _ hz => h.upper.sub hz.2))
      (fun _ hz => (h.bottom_pos hz.2).mpr (hi hz.1))
  obtain ⟨d, hd, hm⟩ := exists_between (lt_min ha hb)
  exact ⟨d, hd, fun _ hz => (lt_min_iff.mp hm).1.trans_le (hL _ (sub hz)),
    fun _ hz hk => (lt_min_iff.mp hm).2.trans_le (hR _ ⟨sub hz, hk⟩)⟩

variable [SurfaceAPI] [Lor.PathTheory] [CurvatureAPI]

lemma compress {f} (h : j.Valid) (hr : Reg j.L.M ∞) (hc : Collar j f) :
    ∃ j' : Setup, j'.Ready ∧ (j'.Solved → j.Solved) := by
  obtain ⟨d, hd, hL, hR⟩ := h.threshold
  obtain ⟨m, hm⟩ := modulator hd h.lower.pos
  obtain ⟨hv, he⟩ := m.reduce h
  refine ⟨_, ⟨hv, hr, collar, f, fun _ hz => hz.1, ?_, ?_, hc.copy_both m h.lower.pos,
    hc.source, hc.seam, fun _ hx => hc.mark _ hx.1 (m.zero.mp hx.2.2), ?_, ?_⟩, he⟩
  · exact fun _ hz => lt_of_lt_of_le (by norm_num) hz.2
  · exact fun θ => ⟨sphere_mem_disk _, by rw [rad_eq_one.mpr θ.property]; norm_num⟩
  · intro z hz
    exact ((h.lower.mg.cdNear.cdAt (h.lower.maps hz.1)).continuousAt.eventually
      (le_mem_nhds (hL z hz))).mono fun _ => hm _
  · intro z hz hk
    exact ((h.upper.good.cdNear.cdAt (h.upper.sub hk)).continuousAt.eventually
      (le_mem_nhds (hR z hz hk))).mono fun _ => hm _

end Setup.Valid

theorem Setup.Valid.normalize [SurfaceAPI] [Lor.PathTheory] [CurvatureAPI]
    [Wall.FullAPI] [Wall.AdhereAPI] [Wall.AdoptAPI] (h : j.Valid) :
    ∃ j' : Setup, j'.Ready ∧ (j'.Solved → j.Solved) := by
  obtain ⟨_, ⟨hv, e⟩, hr⟩ := h.nice
  obtain ⟨_, ⟨hv, e'⟩, hr, _, hc⟩ := hv.adopt hr
  obtain ⟨_, ready, e''⟩ := hv.compress hr hc
  exact ⟨_, ready, fun hs => e (e' (e'' hs))⟩

end Normalize

open World.Panel

/-! ## Completion -/

variable {j : Setup} {Y : Tab}

/-! ### The workspace -/

namespace Layout

variable (L : Layout j Y)

/-- Tile assembly: use just one upper tile. -/
def outline (a : ℝ) : Outline j.under Y :=
  ⟨L.toBaseLayout, (j.cap a).image L.q, .empty⟩

/-- The assembled workspace, with metric globally chosen so scaling
takes it exactly to the wall spacetime metric. -/
abbrev world (a : ℝ) (s : Trim) : World.Workspace :=
  { (L.outline a).world s with N := Y.N, g := L.wall.g.scale (j.ℓ⁻¹ ^ 2) }

variable {L} {a : ℝ} {s : Trim}

local notation "ws" => L.world a s

namespace Ok

variable (h : L.Ok a s) {x y : Y.N} {p : V 4} {z : V 3}
include h

lemma inner_D_iff (hp : p ∈ j.A.box a) :
    L.q p ∈ (L.outline a).inner.D ↔ p ∈ (j.cap a).D := by
  refine ⟨?_, fun hp => mem_image_of_mem _ hp⟩
  rintro ⟨p', hp', he⟩
  rwa [← L.q.injOn (h.patch.source (Setup.box_of_D hp')) (h.patch.source hp) he]

lemma reflect [Lor.PathTheory] :
    (L.outline a).Reflect j.c.lam j.k j.c.gi j.c.repaired s where
  base := h.base
  inner_ok := h.top.toOk.image h.patch.iso.toLocalIso h.patch.source
  inner_closed := h.patch.closed
  inner_P := by
    apply Subset.antisymm
    · rintro _ ⟨p, ⟨hp, hw⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hp,
        hw.trans_eq (h.patch.omega _ (h.patch.source (Setup.box_of_D hp))).symm⟩
    · rintro _ ⟨⟨p, hp, rfl⟩, hw⟩
      exact mem_image_of_mem _ ⟨hp, hw.trans_eq
        (h.patch.omega _ (h.patch.source (Setup.box_of_D hp)))⟩
  inner_entry := by
    change L.q '' (j.cap a).entry = _
    rw [h.entry, image_image]
    exact EqOn.image_eq (fun _ => h.bottom_match _)
  seam := h.seam
  seam_D _ hz := by
    change L.mark _ ∈ _ ↔ _
    rw [← h.bottom_match _ hz, h.inner_D_iff (h.bottom.mpr hz), h.entry_D hz]
  inner_exit := image_empty _
  inner_reach := h.top.reach.image (h.top.PW.trans h.patch.source)
  inner_sweep := h.top.sweep.image h.patch.iso.toLocalIso h.patch.source
  outer_ok := Tile.ok_empty _
  outer_closed := isClosed_empty
  outer_P := Subset.antisymm (empty_subset _) (fun _ hx => hx.1)
  disjoint := disjoint_empty _
  outer_entry := (inter_empty _).symm
  outer_D _ hx := hx.elim
  outer_exit := rfl
  outer_reach := fun _ hx => hx.elim
  outer_sweep := Tile.sweep_empty _

lemma scale : L.wall.g = (ws).g.scale (j.ℓ ^ 2) := by
  change _ = (L.wall.g.scale _).scale _
  rw [Lor.scale_scale, ← mul_pow, mul_inv_cancel₀ h.lower.pos.ne', one_pow, Lor.scale_one]

lemma same : (ws).g.SameCones Y.h := by
  refine ⟨rfl, Eq.trans ?_ L.wall.g_causal⟩
  exact funext fun _ => funext fun _ =>
    propext (Lor.scale_causal _ (sq_pos_of_pos (inv_pos.mpr h.lower.pos)))

lemma g_eq (hx : 0 < Y.Ω x) : (ws).g.cone x = Y.g.cone x := by
  have he : j.ℓ * L.wall.Ω x = Y.Ω x := mul_div_cancel₀ _ h.lower.pos.ne'
  change (L.wall.g.cone x).scale _ = _
  rw [Tab.g_cone, ite_eq_left hx, Wall.g_cone (h.ω_pos.mpr hx), Cone.scale_scale,
    inv_pow, ← mul_inv, ← mul_pow, he]
  rfl

lemma cd_Ω (x : Y.N) : CdAt Y.N line 2 Y.Ω x :=
  h.ok.cd x (mem_univ _)

lemma panel_pos (hx : x ∈ L.b.target) : 0 < L.wall.Ω x :=
  h.ω_pos.mpr ((h.omega_target hx).symm ▸ zero_lt_one)

lemma i_panel (hx : x ∈ (ws).I) : x ∈ L.b.target :=
  h.dom ▸ h.ibox.source hx

lemma e_panel (hx : x ∈ (ws).E) : x ∈ L.b.target :=
  (Eq.subset h.dom) (h.ebox.source hx).1

lemma b_panel (hx : x ∈ L.bTile.W) : x ∈ L.b.target := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact L.b.map_source (h.source (bump_core _ hp))

lemma panel_chart {e : OpenPartialHomeomorph Y.N (V 4)}
    (he : e.source ⊆ L.ic.source) (hp : p ∈ e.target) :
    ((ws).g.inChart e).cone p = (Y.g.inChart e).cone p :=
  congrArg (fun c : Cone 4 => c.pull _)
    (h.g_eq (h.ω_pos.mp (h.panel_pos (h.dom.subset (he (e.map_target hp))))))

lemma i_match : World.BoxMatchGerm (ws).g L.ic World.iCoords j.c.gi :=
  fun p hp => EventuallyEq.trans
    ((eventually_mem_set.mpr (L.ic.open_target.mem_nhds (h.ibox.target hp))).mono
      fun _ => h.panel_chart subset_rfl)
    (h.match_i p hp)

lemma e_match : World.BoxMatch (ws).g L.ec s.ann j.c.repaired :=
  fun _ hp => (h.panel_chart (e := L.ec) inter_subset_left (h.ebox.target hp)).trans (h.match_e hp)

lemma P_iff [Lor.PathTheory] :
    x ∈ (ws).P ↔ x ∈ (ws).D ∧ 0 < L.wall.Ω x := by
  rw [h.ω_pos]
  exact Set.ext_iff.mp h.reflect.region x

variable [Lor.PathTheory] [LowerAPI]

lemma einstein : (ws).g.Einstein j.c.lam j.k (ws).P :=
  h.reflect.einstein.congr fun _ hx => h.g_eq (h.reflect.pos hx)

lemma frame : (ws).Frame :=
  { h.reflect.frame with
    regular := h.einstein.toRegular.of_le (le_trans (by decide) h.low)
    same := h.same }

lemma past_eq : (ws).Past = L.past :=
  h.reflect.past_eq

lemma upper_eq : (ws).Upper = L.bTile.W ∪ L.q '' j.A.box a :=
  h.reflect.upper_eq.trans (congrArg _ (union_empty _))

lemma cap_D (hp : p ∈ j.A.box a) :
    L.q p ∈ (ws).D ↔ p ∈ (j.cap a).D :=
  (h.reflect.chain_ok.mem_D (i := .inner) (mem_image_of_mem _ hp)).trans
    (h.inner_D_iff hp)

lemma cap_upper (hp : p ∈ j.A.box a) : L.q p ∈ (ws).Upper :=
  h.upper_eq.symm.subset (Or.inr (mem_image_of_mem _ hp))

lemma cover (hx : x ∈ (ws).D) : x ∈ (L.past ∪ L.q '' (j.cap a).D) ∪ L.b.target := by
  rcases (L.outline a).W_eq s ▸ h.frame.DW hx with hp | hi | he | hb | hq | hn
  · exact Or.inl (Or.inl hp)
  · exact Or.inr (h.i_panel hi)
  · exact Or.inr (h.e_panel he)
  · exact Or.inr (h.b_panel hb)
  · exact Or.inl (Or.inr ((h.reflect.chain_ok.mem_D (i := .inner) hq).mp hx))
  · exact hn.elim

lemma face_cover (hx : x ∈ L.wall.face (ws).D) :
    x ∈ L.past ∪ L.q '' (j.cap a).D :=
  (show _ ∨ _ from h.cover hx.1).resolve_right fun hb => (h.panel_pos hb).ne' hx.2

lemma post_D : L.past ∪ L.q '' (j.cap a).D ⊆ (ws).D :=
  union_subset (h.past_eq.symm.subset.trans h.frame.past_D)
    (image_subset_iff.mpr fun _ hp => (h.cap_D (Setup.box_of_D hp)).mpr hp)

lemma inj : InjOn L.wall.mark (L.wall.face (ws).D) := by
  apply h.inj_wall.mono
  intro x hx
  rcases h.face_cover hx with hp | ⟨p, hp, rfl⟩
  · exact Or.inl ⟨hp, hx.2⟩
  · exact Or.inr ⟨mem_image_of_mem _ (Setup.box_of_D hp), hx.2⟩

lemma nonneg (hx : x ∈ (ws).D) : 0 ≤ L.wall.Ω x := by
  rcases h.cover hx with (hp | ⟨p, hp, rfl⟩) | hb
  · exact h.nonneg_past hp
  · exact h.nonneg_top (Setup.box_of_D hp)
  · exact (h.panel_pos hb).le

lemma wall_open : L.wall.Open (ws).D where
  subset := fun _ => h.nonneg
  mem x hx := by
    rcases (h.nonneg hx).lt_or_eq with hp | he
    · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset
        (h.frame.regular.isOpen.mem_nhds (h.P_iff.mpr ⟨hx, hp⟩)) h.frame.PD)
    · apply eventually_nhdsWithin_iff.mpr
      exact (h.local_wall ⟨h.face_cover ⟨hx, he.symm⟩, he.symm⟩).mono
        fun _ hl hy => h.post_D (hl hy)

lemma local_mem (hx : x ∈ (ws).D) :
    ∀ᶠ y in 𝓝 x, (y ∈ (ws).D ↔ 0 ≤ Y.Ω y) ∧ (y ∈ (ws).P ↔ 0 < Y.Ω y) := by
  filter_upwards [wall_local_mem h.wall_open hx] with y hy
  rw [h.P_iff, ← h.ω_nonneg, ← h.ω_pos]
  exact ⟨⟨h.nonneg, hy⟩, ⟨And.right, fun hp => ⟨hy hp.le, hp⟩⟩⟩

end Ok

/-! ### Regularity and smooth patches -/

/-- Existence of a local solution around this point. -/
abbrev Warm (L : Layout j Y) (k : ℕ∞ω) (x : Y.N) : Prop :=
  ∃ U, L.wall.Local k U ∧ x ∈ U

/-- Smooth locally. -/
abbrev Hot (L : Layout j Y) (x : Y.N) : Prop := L.Warm ∞ x

/-- Behavior of a patch around `K`. -/
structure Place (L : Layout j Y) {M : Mfd 4} (W : Wall M) (k : ℕ∞ω)
    (K U : Set M) (f : M → Y.N) : Prop where
  warm : MapsTo f K {x | L.Warm k x}
  emb {V} : L.wall.Open V → MapsTo f K V →
    ∃ S, W.Good k S ∧ S ⊆ U ∧ K ⊆ S ∧ W.Emb L.wall k S V f

namespace Ok

/-- A patch is also a wall embedding around any set with the markings matching
on the zero locus as germs. We transfer regularity on the *ambient* patch,
so including beyond the wall. -/
lemma place [CurvatureAPI] (h : L.Ok a s)
    {M : Mfd 4} {W : Wall M} {k : ℕ∞ω} {U K : Set M}
    {e : OpenPartialHomeomorph M Y.N}
    (hu : W.Good k U) (he : (tab W j.ℓ).Copy Y k e)
    (hs : K ⊆ U) (hd : K ⊆ e.source)
    (hm : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, W.Ω y = 0 → L.wall.mark (e y) = W.mark y) :
    L.Place W k K U e := by
  let A := {x | W.Ω x = 0 → L.wall.mark (e x) = W.mark x}
  let S := U ∩ (e.source ∩ interior A)
  let T := e.target ∩ e.symm ⁻¹' S
  have hb : RelOpen S U := (RelOpen.refl U).inter_open (e.open_source.inter isOpen_interior)
  have hk : K ⊆ S := fun _ hx =>
    ⟨hs hx, hd hx, mem_interior_iff_mem_nhds.mpr (hm _ hx)⟩
  have hm {x} (hx : x ∈ W.face S) := (interior_subset hx.1.2.2) hx.2
  have src : S ⊆ e.source := fun _ hx => hx.2.1
  have tgt : T ⊆ e.target := inter_subset_left
  have maps : MapsTo e S T :=
    fun _ hx => ⟨e.map_source (src hx), mem_preimage.mpr (by rwa [e.left_inv (src hx)])⟩
  have hS := hu.mono hb
  have hop : RelOpen T (e.symm ⁻¹' S) := RelOpen.open_inter e.open_target (.refl _)
  let B := W.pullback Y.N e.symm
  have hp : B.Local k T :=
    hS.toLocal.pullback (h.reg.of_le (by decide)) hop ⟨_, e.open_target, tgt, he.symm.iso.cd⟩
      (fun _ hx => he.symm.iso.det _ hx.1)
  have eqh {x} (hx : x ∈ e.target) : L.wall.h.cone x = B.h.cone x :=
    (he.symm.iso.cone _ hx).symm
  have eqo {x} (hx : x ∈ e.target) : L.wall.Ω x = B.Ω x :=
    (div_eq_iff h.lower.pos.ne').mpr ((he.symm.omega _ hx).symm.trans (mul_comm ..))
  have g : B.GaugeChange L.wall k T := by
    refine ⟨RegNear.congr hp.regularNear (fun _ hx =>
        (e.open_target.eventually_mem hx.1).mono fun _ => eqh),
      hp.cdNear.congr (fun _ hx => (e.open_target.eventually_mem hx.1).mono fun _ => eqo),
      fun _ hx => ⟨1, zero_lt_one, (eqo hx.1).trans (one_mul _).symm,
        by rw [one_pow, Cone.scale_one, eqh hx.1]⟩, ?_⟩
    exact fun _ hx => (congrArg L.wall.mark (e.right_inv hx.1.1).symm).trans
      (hm ⟨hx.1.2, hx.2⟩)
  have hT := g.isLocal hp
  have i : W.Emb L.wall k S T e := by
    refine ⟨Wall.Imm.of_conformal hS.toBasic hT.toBasic maps
      ⟨_, e.open_source, src, he.iso.cd⟩ ?_ (fun _ => hm), e.injOn.mono src⟩
    intro x hx
    exact ⟨1, zero_lt_one, (div_eq_iff h.lower.pos.ne').mpr
      ((he.omega _ (src hx)).trans (by rw [one_mul, mul_comm])),
      by rw [one_pow, Cone.scale_one]; exact he.iso.cone _ (src hx)⟩
  refine ⟨fun _ hx => ⟨_, hT, maps (hk hx)⟩, ?_⟩
  intro V ho hv
  have hs := ho.preimage i.cdNear.continuousOn (fun _ hx => hT.nonneg (maps hx))
  exact ⟨_, hS.mono hs, hs.subset.trans hb.subset, fun _ hx => ⟨hk hx, hv hx⟩,
    i.mono hs.subset (fun _ hx => hx.2)⟩

variable (h : L.Ok a s) {x y : Y.N} {p : V 4} {k : ℕ∞ω} {U : Set Y.N}
include h

lemma k_low : 2 ≤ j.k := le_trans (by decide) h.low

lemma local_of_warm (hl : 2 ≤ k) (hk : k ≤ ∞) (ho : L.wall.Open U)
    (hu : ∀ x ∈ U, L.Warm k x) : L.wall.Local k U := by
  apply Wall.Local.of_cover hl hk (h.reg.of_le (by decide))
  intro x hx
  obtain ⟨V, hv, hxv⟩ := hu x hx
  have hm := (ho.inter hv.isOpen).mono inter_subset_right hv.isOpen.subset
  exact ⟨U ∩ V, ⟨hx, hxv⟩, inter_subset_left, hv.mono hm⟩

lemma warm_of_hot (hh : L.Hot x) : L.Warm j.k x := by
  obtain ⟨U, hu, hx⟩ := hh
  exact ⟨_, hu.of_le h.k_low j.high, hx⟩

lemma smooth_of_hot (hx : 0 < L.wall.Ω x) (hh : L.Hot x) : (ws).Smooth x := by
  obtain ⟨U, hu, hxu⟩ := hh
  exact ⟨_, hu.interior_iff.mpr ⟨hxu, hx⟩, hu.einstein.toRegular.scale
    (sq_pos_of_pos (inv_pos.mpr h.lower.pos))⟩

lemma smooth_ws [Lor.PathTheory] (hx : x ∈ (ws).P) (hh : L.Hot x) : (ws).Smooth x :=
  h.smooth_of_hot (h.P_iff.mp hx).2 hh

lemma region_panel : L.b.target ⊆ Y.Region univ :=
  fun _ hx => ⟨mem_univ _, h.ω_pos.mp (h.panel_pos hx)⟩

/-- On the panel we are purely physical. -/
lemma panel_local (hs : U ⊆ L.b.target) (hl : 2 ≤ k) (hk : k ≤ ∞)
    (hr : Y.g.Regular k U) : L.wall.Local k U := by
  have hp {x} (hx : x ∈ U) := h.panel_pos (hs hx)
  refine {
    low := hl
    high := hk
    isOpen := ⟨fun _ hx => (hp hx).le, fun _ hx =>
      mem_nhdsWithin_of_mem_nhds (hr.isOpen.mem_nhds hx)⟩
    regularNear := ⟨_, subset_rfl,
      hr.congr (fun _ hx => (Tab.g_eq (h.omega_target (hs hx))).symm)⟩
    cdNear := ⟨_, hr.isOpen, subset_rfl, ?_⟩
    transverse := fun _ hx => ((hp hx.1).ne' hx.2).elim
    param_exists := fun _ hx => ((hp hx.1).ne' hx.2).elim
    einstein := ?_ }
  · exact (cdOn_const (y := 1 / j.ℓ)).congr
      fun _ hx => congrArg (· / j.ℓ) (h.omega_target (hs hx))
  · have hy : Y.g.Einstein j.c.lam k U :=
      ⟨hr, fun _ hx => h.ok.einstein.ricci _ (h.region_panel (hs hx))⟩
    have he : (ws).g.Einstein j.c.lam k U :=
      hy.congr fun _ hx => h.g_eq (h.region_panel (hs hx)).2
    have eq : j.c.lam / j.ℓ ^ 2 = -3 := by
      rw [h.lower.lam, mul_div_cancel_right₀ _ (sq_pos_of_pos h.lower.pos).ne']
    rw [hr.isOpen.interior_eq, h.scale, ← eq]
    exact he.scale (sq_pos_of_pos h.lower.pos)

lemma warm_panel (hx : x ∈ L.b.target) : L.Warm j.k x :=
  ⟨_, h.panel_local subset_rfl h.k_low j.high
    (h.ok.einstein.toRegular.mono L.b.open_target h.region_panel), hx⟩

lemma hot_panel (hx : x ∈ L.b.target) (hr : ∃ U, x ∈ U ∧ Y.g.Regular ∞ U) :
    L.Hot x := by
  obtain ⟨U, hxU, hg⟩ := hr
  exact ⟨_, h.panel_local inter_subset_right (by decide) le_rfl
    (hg.mono (hg.isOpen.inter L.b.open_target) inter_subset_left), hxU, hx⟩

lemma hot_i (hx : x ∈ (ws).I) : L.Hot x :=
  h.hot_panel (h.i_panel hx) (h.smooth_i hx)

lemma hot_b (hx : x ∈ L.bTile.W) : L.Hot x :=
  h.hot_panel (h.b_panel hx) (h.smooth_b hx)

lemma hot_e (hx : x ∈ (ws).E) (hf : IsFineE j.c.repaired (L.ec x)) : L.Hot x := by
  apply h.hot_panel (h.e_panel hx)
  simpa only [L.ec.left_inv (h.ebox.source hx)] using h.smooth_e (h.ebox.mapsTo hx) hf

variable [CurvatureAPI]

lemma place_past : L.Place j.L.W ∞ (past j.L j.μ) j.L.U L.e := by
  obtain ⟨e, he, hd, eq⟩ := h.upgrade_past
  rw [← eq]
  apply h.place h.lower.mg.toGood he past_sub hd
  rw [eq]
  exact fun _ => h.e_germ

lemma place_cap : L.Place j.A.W j.k (j.cap a).D j.A.U L.q :=
  h.place h.upper.good h.patch.toCopy (fun _ hp => h.upper.sub hp.1)
    (fun _ hp => h.patch.source (Setup.box_of_D hp))
    (fun _ hp => h.q_germ (Setup.box_of_D hp))

variable [Lor.PathTheory] [LowerAPI]

lemma hot_past (hx : x ∈ (ws).Past) : L.Hot x := by
  obtain ⟨_, hp, rfl⟩ := h.past_eq.subset hx
  exact h.place_past.warm hp

lemma hot_cap (hp : p ∈ (j.cap a).D)
    (hn : ∀ v, Y.h.Causal (L.q '' j.A.box a) v (L.q p) → v ∉ L.fault s) :
    L.Hot (L.q p) := by
  have hb := Setup.box_of_D hp
  obtain ⟨_, _, hu, hp⟩ := h.lift_cap hp hn
  have hs := singleton_subset_iff.mpr hp
  obtain ⟨e, he, hd, eq⟩ := h.upgrade h.patch.toCopy hu.toBasic hs
    (singleton_subset_iff.mpr (h.patch.source hb))
    (mapsTo_singleton.mpr (hn _ (.refl (mem_image_of_mem _ hb))))
  have pl := h.place hu he hs hd
  rw [eq] at pl
  exact (pl (by rintro _ rfl; exact h.q_germ hb)).warm rfl

lemma good : L.wall.Good j.k (ws).D := by
  refine ⟨h.local_of_warm h.k_low j.high h.wall_open (fun x hx => ?_), h.inj⟩
  rcases h.cover hx with (hp | ⟨_, hp, rfl⟩) | hb
  · exact h.warm_of_hot (h.hot_past (h.past_eq.symm.subset hp))
  · exact h.place_cap.warm hp
  · exact h.warm_panel hb

lemma phys : (ws).P = interior (ws).D :=
  Set.ext fun _ => h.P_iff.trans h.good.interior_iff.symm

omit [CurvatureAPI] in
lemma smooth_part : L.wall.Good ∞ {x ∈ (ws).D | L.Hot x} := by
  let S := {x ∈ (ws).D | L.Hot x}
  have hs : S ⊆ (ws).D := fun _ => And.left
  refine ⟨h.local_of_warm (by decide) le_rfl ?_ (fun _ => And.right),
    h.inj.mono (Wall.face_mono hs)⟩
  refine ⟨hs.trans h.wall_open.subset, ?_⟩
  rintro x ⟨hx, U, hu, hxU⟩
  filter_upwards [h.wall_open.mem _ hx, hu.isOpen.mem _ hxU] with y hy hyU
  exact ⟨hy, _, hu, hyU⟩

/-- Smoothness lifts also at the wall in the upper tile. -/
lemma hot_upper (hy : y ∈ (ws).D ∩ (ws).Upper)
    (hf : ∀ ⦃x⦄, x ∈ (ws).E → (ws).fold x = 0 → (ws).h.Causal (ws).W x y →
      IsFineE j.c.repaired (L.ec x)) :
    L.Hot y := by
  rcases h.upper_eq.subset hy.2 with hb | ⟨p, hp, rfl⟩
  · exact h.hot_b hb
  apply h.hot_cap ((h.cap_D hp).mp hy.1)
  intro x hc hn
  have sub : L.q '' j.A.box a ⊆ (ws).Upper := image_subset_iff.mpr fun _ => h.cap_upper
  obtain ⟨he, hf'⟩ := h.fault_E hn
  exact hf' (hf he (le_antisymm (h.frame.fold_of_E he) (sub hc.left_mem).2)
    (hc.mono fun _ hx => (sub hx).1))

omit [CurvatureAPI] in
lemma fine_e (hx : x ∈ (ws).E) (hg : j.c.h.gap (L.ec x) ≤ 0)
    (hf : j.c.h.gap (L.ec x) = 0 → j.c.h.mark (L.ec x) ≠ j.c.h.star) :
    IsFineE j.c.repaired (L.ec x) :=
  h.core.smooth (h.frame.ann_sub (h.frame.ebox.mapsTo hx)) hg hf

/-- Common configuration, given a strip. -/
lemma shape {F : Sky Y.N} {σ : World.Strip Y.N}
    (hσ : (ws).IsStrip j.c.h.toRadGraph F σ) (eq : F.Ω = Y.Ω) :
    (ws).ShapeA j.r j.c.gi j.c.ge j.c.repaired j.c.h F σ where
  toFrame := h.frame
  regular_high := h.einstein.toRegular
  local_mem _ hx := by rw [eq]; exact h.local_mem hx
  cd_Ω _ _ := by rw [eq]; exact h.cd_Ω _
  conformal x hx := by
    have hp := h.reflect.pos hx
    rw [eq, Lor.mat, Lor.mat, h.g_eq hp]
    exact Tab.conformal hp
  past_smooth _ hx := h.smooth_ws hx.2 (h.hot_past hx.1)
  i_match := h.i_match
  i_smooth _ hx := h.smooth_ws (h.frame.i_subset hx) (h.hot_i hx)
  strip := hσ
  e_match := h.e_match
  e_full p hp hg := by
    have hm := h.wide.full hp hg
    have ha := s.phys_subset hm
    exact ⟨ha, (h.reflect.ec_symm_mem_P ha).mpr hm⟩
  e_smooth _ hx hf := h.smooth_of_hot (h.panel_pos (h.e_panel hx)) (h.hot_e hx hf)
  hr := le_trans (by decide) h.hr
  basic := h.core.basic
  null := h.core.null
  graph := h.core.graph
  reg_rp := h.core.reg_repaired
  null_ge := h.core.null_ge
  reg_ge := h.core.reg_ge
  brief := h.core.brief
  agrees := h.core.agrees
  smooth _ hx hg hf := h.smooth_of_hot (h.panel_pos (h.e_panel hx))
    (h.hot_e hx (h.fine_e hx hg hf))
  lift _ hy hf := h.smooth_ws hy.1 (h.hot_upper ⟨h.frame.PD hy.1, hy.2⟩
    (fun _ hx he hc => (hf hx he hc).elim (h.fine_e hx)))

end Ok

/-! ### Strip and model -/

/-- Optical strip in the layout, agreeing in sign with the upper coordinate. -/
structure Beam (L : Layout j Y) (a : ℝ) (s : Trim) (F : Sky Y.N)
    (σ : World.Strip Y.N) : Prop extends layout : L.Ok a s where
  strip : (L.world a s).IsStrip j.c.h.toRadGraph { F with Ω := Y.Ω } σ
  through : (L.world a s).Through j.r Y.Ω σ
  align : ∀ p ∈ j.A.box a,
    (σ.u (L.q p) < 0 ↔ j.A.u p < 0) ∧ (σ.u (L.q p) = 0 ↔ j.A.u p = 0)

abbrev model (L : Layout j Y) (a : ℝ) (s : Trim) (F : Sky Y.N) (σ : World.Strip Y.N) :
    Model :=
  ⟨L.world a s, { F with Ω := Y.Ω }, σ, L.wall.mark⟩

namespace Beam

variable {F : Sky Y.N} {σ : World.Strip Y.N}
variable (h : L.Beam a s F σ) {x y : Y.N} {p : V 4} {z : V 3} {q : cyl}
include h

local notation "sky" => Model.F (L.model a s F σ)
local notation "pre" => World.Workspace.preA (L.world a s) j.c.h σ
local notation "hz" => World.Workspace.hzA (L.world a s) j.c.h σ
local notation "cylinder" => World.Workspace.cylinder (L.world a s) j.c.h σ

variable [CurvatureAPI] [Lor.PathTheory] [LowerAPI]

lemma full : (ws).ShapeA j.r j.c.gi j.c.ge j.c.repaired j.c.h sky σ :=
  h.shape h.strip rfl

lemma cyl_facts [World.CylinderAPI] : (ws).ShapeCylinderFacts j.r j.c.h sky σ :=
  h.full.cyl_shape

lemma neq_star {θ : sph 2} (hne : θ ≠ (cylinder).star) : θ.val ≠ j.c.h.star := by
  rw [← World.Workspace.cylinder_star ws _ σ h.full.basic.rad_star]
  exact fun he => hne (Subtype.ext he)

/-- Smoothness in the chamber on the negative part of the cylinder. -/
lemma hot_neg (ht : q.1 < 0) (hne : q.2 ≠ (cylinder).star) :
    (cylinder).e q ∈ (ws).D ∧ L.Hot ((cylinder).e q) := by
  rw [World.Workspace.cylinder_e_neg _ _ _ ht]
  have hr := rad_eq_one.mpr q.2.property
  have hb := h.full.basic
  have hg := hb.gap_cyl ht.le hr
  obtain ⟨ha, hp⟩ := h.full.e_full (hb.cyl_mem ht.le hr) hg.le
  have box := h.frame.ebox
  have hx := box.image.subset (mem_image_of_mem _ ha)
  refine ⟨h.frame.PD hp, h.hot_e hx (h.fine_e hx ?_ ?_)⟩
  · rw [show L.ec = (ws).ec from rfl, (ws).ec.right_inv (box.target ha)]
    exact hg.le
  · rw [show L.ec = (ws).ec from rfl, (ws).ec.right_inv (box.target ha), hb.mark_cyl ht.le hr]
    exact fun _ => h.neq_star hne

variable [World.SignAPI]

lemma sign : (ws).SignFacts j.c.h σ := h.full.sign

lemma fine_pre (hx : x ∈ (ws).E) (hp : x ∈ pre) : IsFineE j.c.repaired (L.ec x) := by
  have hg := (h.sign.pre_e hx).mp hp
  exact h.fine_e hx hg.le fun e => (hg.ne e).elim

lemma hot_pre (hx : x ∈ pre) : L.Hot x := by
  rcases h.frame.cover hx.1 with hp | hi | he | hu
  · exact h.hot_past hp
  · exact h.hot_i hi
  · exact h.hot_e he (h.fine_pre he hx)
  · apply h.hot_upper ⟨h.sign.pre.subset hx, hu⟩
    exact fun _ he _ hc => h.fine_pre he (h.sign.pre.pastSet hc hx)

/-- Smoothness through the wall along the strip extension of the cylinder.
As on the physical side, to lift we check that any horizon foot reached in E
would have to have the same angle. -/
lemma hot_stripe (ht : q.1 ∈ Icc 0 1) (hne : q.2 ≠ (cylinder).star) :
    L.Hot (σ.F (0, q)) := by
  have hq := h.strip.central (q := q) ht
  have hy := h.strip.F_mem hq
  have hu : σ.u (σ.F (0, q)) = 0 := h.strip.u_F hq
  have hp := (h.sign.closure_upper hy).mpr hu.le
  apply h.hot_upper ⟨h.strip.mem_D_F hq, hy⟩
  intro x hx hfold hc
  have hg := (h.sign.closure_e hx).mp (h.sign.pastSet_closure hc hp)
  apply h.fine_e hx hg
  change j.c.h.gap ((ws).ec x) = 0 → j.c.h.mark ((ws).ec x) ≠ _
  intro he
  obtain ⟨_, _, cost⟩ := h.sign.strip_cost
  have hcost := cost x ⟨hx, hc.left_mem, hfold.ge⟩ hg _ hy hu hc
  rw [he, neg_zero, mul_zero, sq_nonpos_iff, dist_eq_zero, h.strip.L_F hq] at hcost
  have hx0 : (ws).ec x 0 = 0 := (h.frame.fold_e hx).mp hfold
  rw [Graph.Horizon.mark, hx0, h.full.basic.label_zero (mem_Iic.mpr le_rfl) (rad_angle _), hcost]
  exact h.neq_star hne

lemma hot_cylinder (ht : q ∈ Cylinder.domain) (hne : q.2 ≠ (cylinder).star) :
    (cylinder).e q ∈ (ws).D ∧ L.Hot ((cylinder).e q) := by
  rcases lt_or_ge q.1 0 with ht | ht0
  · exact h.hot_neg ht hne
  · rw [World.Workspace.cylinder_e_upper _ _ _ ht0]
    exact ⟨h.strip.mem_D_F (h.strip.central ⟨ht0, ht⟩), h.hot_stripe ⟨ht0, ht⟩ hne⟩

/-! #### Marks at pre and final cut -/

lemma cap_pre (hp : p ∈ j.A.box a) :
    L.q p ∈ pre ↔ j.A.u p < 0 :=
  (h.sign.pre_upper (h.cap_upper hp)).trans (h.align _ hp).1

lemma cap_hz (hp : p ∈ j.A.box a) :
    L.q p ∈ hz ↔ j.A.u p = 0 :=
  (h.sign.hz_upper (h.cap_upper hp)).trans (h.align _ hp).2

lemma dom_pre :
    L.wall.dom pre = L.wall.dom (ws).Past ∪ {q : cyl | q.1 ∈ Ico (j.b q.2) (j.d q.2)} := by
  rw [← h.upper.dom_pre]
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hω⟩, rfl⟩
    rcases h.face_cover ⟨h.sign.pre.subset hx, hω⟩ with hp | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨_, ⟨h.past_eq.symm.subset hp, hω⟩, rfl⟩
    · have hb := Setup.box_of_D hp
      rw [h.ω_q (h.patch.source hb)] at hω
      exact Or.inr ⟨_, ⟨⟨hb.1, (h.cap_pre hb).mp hx⟩, hω⟩,
        ((h.q_germ hb).self_of_nhds hω).symm⟩
  · apply union_subset (Wall.dom_mono h.sign.pre.past_subset)
    rintro _ ⟨p, ⟨⟨hp, hu⟩, hω⟩, rfl⟩
    have hb : p ∈ j.A.box a := ⟨hp, (hu.trans h.apos).le⟩
    exact ⟨_, ⟨(h.cap_pre hb).mpr hu, (h.ω_q (h.patch.source hb)).trans hω⟩,
      (h.q_germ hb).self_of_nhds hω⟩

lemma dom_hz : L.wall.dom hz = {q : cyl | q.1 = j.d q.2} := by
  rw [← h.upper.dom_end]
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hω⟩, rfl⟩
    obtain ⟨hc, hn⟩ := h.sign.hz_eq.subset hx
    rcases h.face_cover ⟨h.sign.pre.closure_subset hc, hω⟩ with hp | ⟨p, hp, rfl⟩
    · exact (hn (h.sign.pre.past_subset (h.past_eq.symm.subset hp))).elim
    · have hb := Setup.box_of_D hp
      rw [h.ω_q (h.patch.source hb)] at hω
      exact ⟨_, ⟨⟨hb.1, (h.cap_hz hb).mp hx⟩, hω⟩, ((h.q_germ hb).self_of_nhds hω).symm⟩
  · rintro _ ⟨p, ⟨⟨hp, hu⟩, hω⟩, rfl⟩
    have hb : p ∈ j.A.box a := ⟨hp, (hu.trans_lt h.apos).le⟩
    exact ⟨_, ⟨(h.cap_hz hb).mpr hu, (h.ω_q (h.patch.source hb)).trans hω⟩,
      (h.q_germ hb).self_of_nhds hω⟩

lemma end_mark [World.CylinderAPI] :
    range (fun θ => L.wall.mark ((cylinder).e (1, θ))) = {q : cyl | q.1 = j.d q.2} := by
  rw [← h.dom_hz]
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    refine ⟨_, ⟨h.cyl_facts.complete.subset ⟨(1, θ), ?_, rfl⟩, ?_⟩, rfl⟩
    · exact le_refl (1 : ℝ)
    rw [World.Workspace.cylinder_e_upper _ _ _ (p := (1, θ)) zero_le_one]
    have hp := h.strip.central (q := (1, θ)) ⟨zero_le_one, le_rfl⟩
    have hd := h.strip.mem_D_F hp
    apply le_antisymm _ (h.nonneg hd)
    apply le_of_not_gt
    exact fun hw => lt_irrefl _ ((h.strip.phys _ hp).mp (h.P_iff.mpr ⟨hd, hw⟩))
  · rintro _ ⟨x, ⟨hx, hω⟩, rfl⟩
    obtain ⟨⟨t, θ⟩, ht, rfl⟩ := h.cyl_facts.complete.symm.subset hx
    rcases (show t ≤ 1 from ht).lt_or_eq with ht | rfl
    · have hp := (h.cyl_facts.image.subset ⟨(t, θ), ht, rfl⟩).1
      exact ((h.P_iff.mp hp).2.ne' hω).elim
    · exact ⟨θ, rfl⟩

/-! #### Output -/

theorem correct [World.CylinderAPI] :
    (L.model a s F σ).Correct j.r j.c j.ℓ j.d where
  toShapeA := h.full
  pos := h.lower.pos
  wall_good := h.good
  smooth_part := ⟨_, h.smooth_part, fun _ => And.left,
    fun _ hx => ⟨h.sign.pre.subset hx, h.hot_pre hx⟩, fun _ => h.hot_cylinder⟩
  phys := h.phys
  scale := h.scale
  sw _ hx := L.switch_germ (h.ibox.source hx.1)
  no_reverse := h.reflect.no_reverse
  end_mark := h.end_mark
  end_regular θ := by
    apply h.cyl_facts.end_regular h.through
    have hd := h.strip.mem_D_F (h.strip.central (q := (1, θ)) ⟨zero_le_one, le_rfl⟩)
    obtain ⟨_, hs, hr⟩ := h.good.regularNear
    exact ⟨_, hs hd, hr⟩
  end_smooth θ hne := by
    obtain ⟨_, hu, hx⟩ := h.hot_stripe (q := (1, θ)) ⟨zero_le_one, le_rfl⟩ hne
    obtain ⟨_, hs, hr⟩ := hu.regularNear
    apply h.cyl_facts.end_smooth h.through θ hne ⟨_, hs hx, hr⟩
    have eq : (sky).Ω = fun y => j.ℓ * L.wall.Ω y :=
      funext fun _ => (mul_div_cancel₀ _ h.lower.pos.ne').symm
    rw [eq]
    exact (hu.cdNear.eventually hx).mono fun _ hy => cdAt_const.mul hy

theorem lower_emb :
    (L.model a s F σ).EmbedsLower j.c j.ℓ j.L j.μ j.b j.d L.e where
  emb := by
    have hp := h.sign.pre
    have ho : RelOpen pre (ws).D :=
      ⟨hp.subset, fun _ hx => nhdsWithin_mono _ h.frame.DW (hp.nhds_W hx)⟩
    exact h.place_past.emb (ho.trans h.wall_open)
      (mapsTo_iff_image_subset.mpr (h.past_eq.symm.subset.trans hp.past_subset))
  image := h.past_eq.symm
  slice := by
    change L.σ '' j.under.Z = range (L.σ ∘ j.under.clip)
    have eq : range j.under.clip = j.under.Z :=
      Subset.antisymm (range_subset_iff.mpr h.under.clip_mem)
        (fun _ hx => ⟨_, Under.clip_eq hx⟩)
    rw [range_comp, eq]
  chart z hd := by
    have hb : z ∈ baseDisk := (World.radClock_nonpos.mpr hd).trans (by norm_num)
    have hc := i_core s.ann (show tx 0 z ∈ World.iCoords from ⟨le_rfl, by rwa [sp_tx]⟩)
    exact (h.σ_disk hb).trans (h.ic_symm hc).symm
  dom := h.dom_pre

omit [World.SignAPI] in
theorem upper_emb :
    (L.model a s F σ).EmbedsUpper j.r j.ℓ j.A := by
  obtain ⟨_, hg, hs, hd, he⟩ :=
    h.place_cap.emb h.wall_open (fun _ hp => (h.cap_D (Setup.box_of_D hp)).mpr hp)
  exact ⟨_, _, hg, hs, fun _ hp => hd (Setup.D_of_zero h.apos hp), he⟩

theorem solved [World.CylinderAPI] : j.Solved :=
  ⟨_, _, h.correct, h.lower_emb, h.upper_emb⟩

end Beam

/-! ### Launching the beam -/

abbrev dye (L : Layout j Y) : Y.N → ℝ := j.A.u ∘ L.q.symm
abbrev tide (L : Layout j Y) : Y.N → ℝ := (fun p : V 4 => p 0) ∘ L.q.symm

lemma foliage (L : Layout j Y) (a : ℝ) :
    (L.outline a).foliage = L.q '' j.A.box a :=
  union_empty _

namespace Ok

variable (h : L.Ok a s) {x : Y.N} {p : V 4}
include h

lemma in_cap (hx : x ∈ (L.outline a).foliage) :
    x ∈ L.q.target ∧ L.q.symm x ∈ j.A.box a := by
  obtain ⟨p, hp, rfl⟩ := (L.foliage a).subset hx
  have hs := h.patch.source hp
  exact ⟨L.q.map_source hs, by rwa [L.q.left_inv hs]⟩

lemma dye_q (hp : p ∈ j.A.box a) : L.dye (L.q p) = j.A.u p :=
  congrArg j.A.u (L.q.left_inv (h.patch.source hp))

lemma dye_cont : ContinuousOn L.dye (L.outline a).foliage := by
  intro x hx
  obtain ⟨ht, hp⟩ := h.in_cap hx
  exact ((h.upper.cont _ hp.1).comp (L.q.symm.continuousAt ht)).continuousWithinAt

lemma active (hx : x ∈ (L.outline a).paint L.dye (a / 2)) :
    L.q.symm x ∈ (j.cap a).D ∧ -j.A.δ < L.dye x :=
  ⟨⟨(h.in_cap hx.1).2.1, (abs_le.mp hx.2).2.trans_lt (half_lt_self h.apos)⟩,
    (neg_lt_neg ((half_lt_self h.apos).trans h.alt)).trans_le (abs_le.mp hx.2).1⟩

lemma optical (hx : x ∈ (L.outline a).paint L.dye (a / 2)) :
    ∀ᶠ y in 𝓝 x, Y.h.OpticAt L.dye y := by
  obtain ⟨ht, hp⟩ := h.in_cap hx.1
  obtain ⟨hc, ho⟩ := h.upper.optical _ hp.1 (h.active hx).2
  obtain ⟨_, hs, hg⟩ := h.upper.good.regularNear
  have ev : ∀ᶠ p in 𝓝 (L.q.symm x), j.A.W.h.OpticAt j.A.u p := by
    filter_upwards [hg.isOpen.mem_nhds (hs (h.upper.sub hp.1)),
      hc.eventually reg_flat reg_line (by decide), ho] with p hm cd hb
    exact ⟨hg.good _ hm, cd, hb.1, hb.2.1, hb.2.2⟩
  have hi := h.patch.symm.iso
  filter_upwards [L.q.open_target.mem_nhds ht, (L.q.symm.continuousAt ht).eventually ev]
    with y hy ho
  exact ho.pull ((hi.cdAt hy).of_le (h.k_low.trans le_self_add)) (hi.det _ hy) (hi.cone _ hy)

lemma dye_entry {z} (hz : z ∈ j.joint s) :
    cap a (L.dye (L.mark z)) = cap a (wallLabel j.c.h.toRadGraph z) := by
  have hp := h.bottom.mpr hz
  rw [← h.bottom_match _ hz, h.dye_q hp, wallLabel_eq]
  have hs := (h.K_bottom hz).2
  have ha := hs.trans (h.asmall.trans (by norm_num : (1:ℝ)/1000 < 1/100)).le
  rw [min_eq_right ha, cap, min_eq_right hp.2, cap, min_eq_right hs]
  exact h.upper.label_trim h.alt.le hp.1

lemma outflow (hx : x ∈ (L.outline a).paint L.dye (a / 2)) (hω : Y.Ω x = 0) :
    (jac Y.N line Y.Ω x *ᵥ Y.h.optRay L.dye x) 0 < 0 := by
  obtain ⟨ht, hp⟩ := h.in_cap hx.1
  have ha := (h.active hx).2
  have hu := (h.upper.optical _ hp.1 ha).1.of_le (show 1 ≤ (2 : ℕ∞ω) by decide)
  have hi := h.patch.symm.iso
  have ho := Lor.optRay_pull hu (hi.cdAt_one ht) (hi.det _ ht) (hi.cone _ ht)
  have hc := (h.upper.good.cdNear.cdAt (h.upper.sub hp.1)).of_le le_add_self
  have eq : ∀ᶠ y in 𝓝 x, Y.Ω y = j.ℓ * (j.A.W.Ω ∘ L.q.symm) y :=
    (eventually_mem_set.mpr (L.q.open_target.mem_nhds ht)).mono
      fun _ hy => (h.patch.symm.omega _ hy).symm
  have he := (mul_eq_zero.mp (eq.self_of_nhds.symm.trans hω)).resolve_left h.lower.pos.ne'
  rw [jac_of_mul (n := 3) (hc.comp x (hi.cdAt_one ht)) cdAt_const he eq,
    Matrix.smul_mulVec, jac_comp x hc (hi.cdAt_one ht), ← Matrix.mulVec_mulVec, ho]
  exact mul_neg_of_pos_of_neg h.lower.pos (h.upper.transverse _ ⟨hp.1, he⟩ ha)

variable [Lor.PathTheory] [LowerAPI]

lemma paint_mem (hx : x ∈ (L.outline a).foliage) (hu : L.dye x < a) : x ∈ (ws).D := by
  obtain ⟨p, hp, rfl⟩ := (L.foliage a).subset hx
  rw [h.dye_q hp] at hu
  exact (h.cap_D hp).mpr ⟨hp.1, hu⟩

lemma paint_D (hx : x ∈ (L.outline a).paint L.dye (a / 2)) : x ∈ (ws).D :=
  h.paint_mem hx.1 (h.active hx).1.2

lemma brush [CurvatureAPI] [FrontLabelAPI] :
    (L.outline a).Brush j.r s j.c.h.toRadGraph L.dye L.tide a where
  pos := h.apos
  covers := h.wide
  cont := h.dye_cont
  entry := ⟨_, _, h.core.front, fun _ => h.dye_entry⟩
  mem_D _ := h.paint_mem
  compact := by
    have hc : IsCompact (L.outline a).foliage := (L.foliage a).symm ▸
      (h.upper.compact_box a).image_of_continuousOn (L.q.continuousOn.mono h.patch.source)
    exact hc.of_isClosed_subset
      (h.dye_cont.abs.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic) (fun _ hx => hx.1)
  optical _ := h.optical
  cd x hx := by
    unfold tide
    refine CdAt.comp (N := flat 4) x ?_ ?_
    · exact (cdAt_iff_contDiffAt (flat 4) line).mpr (contDiff_apply ℝ ℝ 0).contDiffAt
    · exact (h.patch.symm.iso.cdAt (h.in_cap hx.1).1).of_le (le_self_add.trans le_self_add)
  start x hx := by
    obtain ⟨ht, hp⟩ := h.in_cap hx.1
    refine ⟨h.time_nonneg hp, fun ho => ⟨_, ⟨hp, ho⟩, L.q.right_inv ht⟩, ?_⟩
    rintro ⟨p, ⟨hp', ho⟩, rfl⟩
    change L.q.symm (L.q p) 0 = 0
    rwa [L.q.left_inv (h.patch.source hp')]
  advance x hx := by
    obtain ⟨ht, hp⟩ := h.in_cap hx.1
    have ho := (h.optical hx).self_of_nhds
    exact (h.patch.symm.iso.pull_temporalAt ht (h.upper.temporal _ hp.1)).pos _ ho.causal ho.ne
  local_mem _ hx := (h.local_mem (h.paint_D hx)).mono fun _ => And.left
  terminal x hx hω := by
    have hd := h.paint_D hx
    obtain ⟨_, hs, hr⟩ := h.good.regularNear
    refine ⟨?_, h.outflow hx hω, (hr.of_le le_add_self).dirAt (hs hd)
      (h.optical hx).self_of_nhds.cd⟩
    have eq : Y.Ω = fun x => j.ℓ * L.wall.Ω x := funext fun _ =>
      (mul_div_cancel₀ _ h.lower.pos.ne').symm
    rw [eq]
    exact cdAt_const.mul ((h.good.cdNear.cdAt hd).of_le le_self_add)

lemma beam [CurvatureAPI] [FrontLabelAPI] [BrushAPI] :
    ∃ F σ, L.Beam a s F σ := by
  obtain ⟨ε, σ, he, hs, ⟨F, hΩ, hF⟩, ht⟩ :=
    (h.brush.launch (le_trans (by decide) h.hr) h.reflect.outline h.reflect.frame).exists
  refine ⟨F, σ, h, ?_, { ht with }, ?_⟩
  · rw [← hΩ]
    exact { hF with }
  · intro p hp
    rw [hs _ ((L.foliage a).symm.subset (mem_image_of_mem _ hp)), h.dye_q hp, ← he]
    exact ⟨cap_neg_iff hF.pos, cap_zero_iff hF.pos⟩

end Ok
end Layout

/-! ### Construction theorem -/

variable [ClockAPI] [Lor.LimitAPI] [Lor.PushAPI] [Wall.FullAPI] [Wall.CausalAPI]
variable [LowerAPI] [SpliceAPI] [SurfaceAPI] [Lor.PathTheory]
variable [CurvatureAPI] [FrontLabelAPI] [BrushAPI] [World.SignAPI] [World.CylinderAPI]

theorem Setup.Ready.solve (h : j.Ready) : j.Solved := by
  obtain ⟨_, _, hp⟩ := h.plan
  obtain ⟨_, _, ho⟩ := hp.pieces.layout
  obtain ⟨_, _, hb⟩ := ho.beam
  exact hb.solved

variable [Wall.AdhereAPI] [Wall.AdoptAPI]

theorem Setup.Valid.solve (h : j.Valid) : j.Solved := by
  obtain ⟨_, hr, he⟩ := h.normalize
  exact he hr.solve

public theorem makeAPI [CoreKit] [CoreClean] [FromKit] : API where
  build {R r} hr hR c hc ℓ L μ b d A hl hu mark := by
    apply Setup.Valid.solve (j := ⟨r, c, ℓ, b, d, L, μ, A⟩)
    exact ⟨hr, HasCore.of_le ⟨CoreClean.clean hc, FromKit.cert hc⟩ hR, hl, hu, mark⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Build.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build
