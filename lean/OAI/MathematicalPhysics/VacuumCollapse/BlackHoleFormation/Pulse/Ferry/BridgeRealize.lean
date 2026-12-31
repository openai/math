module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeHarbor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Pair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Building the auxiliary manifold
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Realizing the auxiliary manifold as a Tab

Glue where native checks apply. Both chart domains include the
overlap in this gluing (so regularity will hold from at least one
chart). The divergence at x = 0 ensures Hausdorffness.
-/

section
open Kerr

variable {b : Ferry} {z : V 4}

namespace Fair

private def nativeSet (g : Lor (flat 4)) : Set (V 4) :=
  {z | x z < 0.6 ∧ Port g z}

private lemma nativeOpen (g : Lor (flat 4)) : IsOpen (nativeSet g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact (continuous_x.continuousAt.eventually (gt_mem_nhds hz.1)).and hz.2.eventually_nhds

private def domP (b : Ferry) := nativeSet b.hP ∪ (strip ∩ b.toF ⁻¹' nativeSet b.hF)
private def domF (b : Ferry) := nativeSet b.hF ∪ (strip ∩ b.toP ⁻¹' nativeSet b.hP)

private lemma domP_lt (hz : z ∈ domP b) : x z < 0.6 :=
  hz.elim (fun h => h.1) (fun h => h.1.2)

private lemma domF_lt (hz : z ∈ domF b) : x z < 0.6 :=
  hz.elim (fun h => h.1) (fun h => h.1.2)

variable {d : ℝ} (h : b.Fair d)
include h

private lemma deck_native (hz : z ∈ deck) : z ∈ nativeSet b.hF :=
  ⟨deck_lt hz, h.late (.inl hz)⟩

private lemma domP_all : b.allP ⊆ domP b := by
  rintro z (he | ⟨hs, hd⟩)
  · rcases h.native he with hp | ⟨hs, hf⟩
    · exact .inl ⟨(x_earlyP he).2, hp.1⟩
    · exact .inr ⟨hs, (h.f_strip hs).2, hf.1⟩
  · exact .inr ⟨hs, h.deck_native hd⟩

private lemma domF_all : b.allF ⊆ domF b := by
  rintro z (he | hd)
  · rcases he.2 with hx | ⟨hs, hp⟩
    · exact .inl ⟨(x_earlyF he).2, h.late (.inr hx)⟩
    rcases h.domP_all (.inl hp) with hy | ⟨-, hy⟩
    · exact .inr ⟨hs, hy⟩
    rw [mem_preimage, h.toF_toP hs] at hy
    exact .inl hy
  · exact .inl (h.deck_native hd)

private lemma dom_ne : (domP b).Nonempty ∧ (domF b).Nonempty := by
  let n : V 3 := Pi.single 0 1
  let z := polar b.v0 0 n
  have hn : rad n = 1 := by
    rw [rad_eq_one, show n = Pi.single 0 1 from rfl, dotProduct_single, Pi.single_eq_same, mul_one]
  have hx : x z = 0 := x_polar _ (by norm_num) hn
  exact ⟨⟨z, h.domP_all (.inl (h.minus_sub ⟨le_rfl, hx⟩))⟩, z, h.domF_all (face_all hx)⟩

private def jump : OpenPartialHomeomorph (V 4) (V 4) where
  toFun := b.toF
  invFun := b.toP
  source := strip
  target := strip
  map_source' := fun _ hz => h.f_strip hz
  map_target' := fun _ hz => h.p_strip hz
  left_inv' := fun _ hz => h.toP_toF hz
  right_inv' := fun _ hz => h.toF_toP hz
  continuousOn_toFun := fun _ hz => (h.toF_cd hz).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hz => (h.toP_cd hz).continuousAt.continuousWithinAt
  open_source := open_strip
  open_target := open_strip

private lemma jump_copy : (card b.hP b.R).Copy (card b.hF b.R) 40 h.jump := by
  have hc : IsChart (flat 4) (40+1) h.jump.symm :=
    ⟨fun _ hz => (cdAt_flat_iff.mpr ((h.toP_cd hz).of_le (by decide))).cdWithinAt,
      fun _ hz => (cdAt_flat_iff.mpr ((h.toF_cd hz).of_le (by decide))).cdWithinAt⟩
  have hi : b.hP.LocalIso b.hF 40 strip strip h.jump :=
    (b.hF.isoEmb_chart_symm hc).toLocalIso.congr_cone
      (fun _ hz => h.agree hz) (fun _ _ => rfl)
  exact ⟨⟨hi, h.jump.injOn⟩, fun _ hz => congrArg (· / b.R) (h.toF_x hz)⟩

private lemma closed_jump (hz : z ∈ domP b) (y : V 4)
    (hn : ¬(z ∈ strip ∧ b.toF z = y)) :
    ∀ᶠ p in 𝓝 (z, y), ¬(p.1 ∈ strip ∧ b.toF p.1 = p.2) := by
  refine not_frequently.mp (fun hq => ?_)
  have h1 : Tendsto Prod.fst (𝓝 (z, y)) (𝓝 z) := continuous_fst.continuousAt
  have h2 : Tendsto Prod.snd (𝓝 (z, y)) (𝓝 y) := continuous_snd.continuousAt
  have hx : 0 ≤ x z := ge_of_tendsto_of_frequently (continuous_x.continuousAt.tendsto.comp h1)
    (hq.mono fun _ hp => hp.1.1.le)
  rcases hx.eq_or_lt with he|hp
  · obtain ⟨a, ha⟩ := exists_lt (y 0)
    have ev := h1.eventually (eventually_nhdsWithin_iff.mp
      (h.retarded_lim he.symm (eventually_lt_atBot a)))
    obtain ⟨p, hp, ht, ht'⟩ := (hq.and_eventually (ev.and
      ((cont_time.continuousAt.tendsto.comp h2).eventually (lt_mem_nhds ha)))).exists
    exact (show b.toF p.1 0 < a from ht hp.1).not_gt (by rw [hp.2]; exact ht')
  have hs : z ∈ strip := ⟨hp, domP_lt hz⟩
  exact hn ⟨hs, tendsto_nhds_unique_of_frequently_eq
    ((h.toF_cd hs).continuousAt.tendsto.comp h1) h2 (hq.mono fun _ hp => hp.2)⟩

private lemma glue :
    ∃ (X : Glue.Tab) (pp ff : OpenPartialHomeomorph (V 4) X.N),
      Reg X.N 41 ∧ (card b.hP b.R).Copy X 40 pp ∧ (card b.hF b.R).Copy X 40 ff ∧
      pp.source = domP b ∧ ff.source = domF b ∧
      (∀ z ∈ domP b, ∀ y ∈ domF b, pp z = ff y ↔ z ∈ strip ∧ b.toF z = y) ∧
      ∀ p, p ∈ pp.target ∨ p ∈ ff.target := by
  have hoP : IsOpen (domP b) :=
    (nativeOpen _).union
      (h.jump.continuousOn.isOpen_inter_preimage open_strip (nativeOpen _))
  have hoF : IsOpen (domF b) :=
    (nativeOpen _).union
      (h.jump.symm.continuousOn.isOpen_inter_preimage open_strip (nativeOpen _))
  exact Glue.glue_pair (X := card b.hP b.R) (Y := card b.hF b.R) (k := 40)
    reg_flat reg_flat hoP hoF h.dom_ne.1 h.dom_ne.2 h.jump_copy
    (fun _ hz y _ => h.closed_jump hz y)

lemma harbor [Lor.PushAPI] [CurvatureAPI] :
    ∃ (X : Glue.Tab) (r : Foot b X), r.Harbor d := by
  obtain ⟨X, pp, ff, hr, cP, cF, sP, sF, over, cov⟩ := h.glue
  have cov' p : p ∈ pp '' domP b ∨ p ∈ ff '' domF b := by
    rcases cov p with hp|hp
    · exact .inl ⟨_, sP.subset (pp.map_target hp), pp.right_inv hp⟩
    · exact .inr ⟨_, sF.subset (ff.map_target hp), ff.right_inv hp⟩
  have hr2 : Reg X.N 2 := hr.of_le (by decide)
  have lP z (hz : z ∈ nativeSet b.hP) : Live X (pp z) :=
    port_live hr2 h.length cP (sP.symm.subset (.inl hz)) (hz.1.trans six_two) hz.2
  have lF z (hz : z ∈ nativeSet b.hF) : Live X (ff z) :=
    port_live hr2 h.length cF (sF.symm.subset (.inl hz)) (hz.1.trans six_two) hz.2
  have live p : Live X p := by
    rcases cov' p with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
    · refine hz.elim (lP z) (fun hs => ?_)
      rw [(over z hz (b.toF z) (.inl hs.2)).mpr ⟨hs.1, rfl⟩]
      exact lF _ hs.2
    · refine hz.elim (lF z) (fun hs => ?_)
      rw [← (over (b.toP z) (.inl hs.2) z hz).mpr ⟨h.p_strip hs.1, h.toF_toP hs.1⟩]
      exact lP _ hs.2
  obtain ⟨hok, hreg⟩ := live_ok hr live
  refine ⟨X, ⟨pp, ff⟩, h, hok, hreg,
    h.domP_all.trans sP.symm.subset, h.domF_all.trans sF.symm.subset,
    cP, cF, fun hz hy => over _ (sP.subset hz) _ (sF.subset hy), ?_⟩
  intro p _
  rcases cov' p with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
  · exact .inl ⟨z, sP.symm.subset hz, rfl⟩
  · exact .inr ⟨z, ⟨sF.symm.subset hz, domF_lt hz⟩, rfl⟩

end Fair

end

/-!
## Curvature bound in the auxiliary slab
-/

open scoped VacuumCollapse.Extensions.Matrix
open Kerr

variable {b : Ferry} {z : V 4}

sb_fix_matrix

namespace Foot.Harbor

variable {X : Glue.Tab} {r : Foot b X} {d : ℝ} {p : X.N} (h : r.Harbor d)
include h

variable [KAPI] [KBoundAPI]

private lemma cap {g : Lor (flat 4)}
    {e : OpenPartialHomeomorph (V 4) X.N} (he : (card g b.R).Copy X 40 e)
    (hc : IsChart X.N 41 e.symm)
    (hz : z ∈ e.source) (hr : Rich g z (b.R^4 * b.Kmax))
    (hp : 0 < X.Ω (e z)) : |X.g.kretsch (e z)| ≤ b.Kmax := by
  have hx : 0 < x z := by
    rw [show X.Ω (e z) = x z / b.R from he.omega z hz, lt_div_iff₀ h.length,
      zero_mul] at hp
    exact hp
  have hmat : (X.g.inChart e.symm).mat =ᶠ[𝓝 z] (b.R^2) • unitMetric g := by
    filter_upwards [e.open_source.mem_nhds hz, continuous_x.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy hy'
    exact congrArg Cone.g ((he.phys.cone y hy).trans (physical_card h.length hy'))
  have h4 : 0 < b.R ^ 4 := pow_pos h.length _
  rw [KAPI.kretsch_chart (h.ok.einstein.toRegular.of_le (by decide)) ⟨trivial, hp⟩
      (hc.of_le (by decide)) (e.map_source hz),
    e.left_inv hz, K_congr hmat, K_smul _ _ (sq_pos_of_pos h.length).ne',
    inv_pow, ← pow_mul, show 2 * (2:ℕ) = 4 from rfl,
    abs_mul, abs_of_pos (inv_pos.mpr h4), inv_mul_le_iff₀ h4]
  exact hr.2 hx

lemma curvature (hp : p ∈ r.S) (ho : 0 < X.Ω p) :
    |X.g.kretsch p| ≤ b.Kmax := by
  rcases h.split hp with ⟨z, hz, rfl⟩|⟨z, hz, rfl⟩
  · rcases h.native hz with hr|⟨hs, hr⟩
    · exact h.cap h.copyP h.chartP (h.srcP' hz) hr ho
    rw [h.pp_change hz hs] at ho ⊢
    exact h.cap h.copyF h.chartF (h.srcF' (h.f_early hz hs)) hr ho
  · rw [h.omegaF (h.srcF' hz.1), hz.2, zero_div] at ho
    exact (lt_irrefl _ ho).elim

end Foot.Harbor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
