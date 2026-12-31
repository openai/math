module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall

/-!
# Sharp sheets

Local geometry of an intermediate winding:

* `Box F p h g`: behavior of the position on the sheet through the
  point, with longitudinal expansion norm g and horizontal shrink ratio
  h. Exact ultrametric distance formula, local inversion on a ball of
  radius h; analytic response on the sheet. These laws compose across
  compatible steps. `AxBox` for a sharp fold.
* Global consequences: separation and pairwise stability under small
  transverse motion, including across branches.
* Infinitesimal form of the exact distance; recover sharp jet bounds
  adapted to the sheet.

See Paper II, proposition RT:geo.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind

open Set Filter
open scoped FastCol Topology

variable [Scale]

/-! ## The local law -/

section

/-- Open anisotropic neighborhood. -/
def Close (p q : AsymptoticVector3) (g : ℝ) : Prop :=
  ‖q - p‖ < 1 ∧ g * ‖q 2 - p 2‖ < 1

def patch (p : AsymptoticVector3) (g : ℝ) := {q | Close p q g}

/-- Local law: exact anisotropic distance, filling and disc analyticity; see the introduction. -/
structure Box (F : AsymptoticVector3 → AsymptoticVector3)
    (p : AsymptoticVector3) (h g : ℝ) : Prop where
  fast : 1 ≤ g
  pos : 0 < h
  slow : h ≤ 1
  diff {q} : Close p q g →
    ‖F q - F p‖ = max (h * ‖q - p‖) (g * ‖q 2 - p 2‖)
  fill {y} : ‖y - F p‖ < h → ∃ q, Close p q g ∧ F q = y
  disc : RigOn F (patch p g)

/-- Local law with explicit axial expansion: useful when the target
is another lifted chart. -/
structure AxBox (F : AsymptoticVector3 → AsymptoticVector3)
    (p : AsymptoticVector3) (h g : ℝ) : Prop extends Box F p h g where
  axial {q} : Close p q g → ‖F q 2 - F p 2‖ = g * ‖q 2 - p 2‖

variable {F G : AsymptoticVector3 → AsymptoticVector3} {p q : AsymptoticVector3} {h g h' g' : ℝ}

@[simp] theorem close_self : Close p p g := by simp [Close]

theorem close_one : Close p q 1 ↔ ‖q - p‖ < 1 := by
  rw [Close, one_mul]
  exact ⟨And.left, fun t => ⟨t, (norm_le_pi_norm (q - p) 2).trans_lt t⟩⟩

theorem Close.mono (hc : Close p q g) (hle : g' ≤ g) : Close p q g' :=
  ⟨hc.1, (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt hc.2⟩

theorem Box.small (hf : Box F p h g) (hq : Close p q g) : ‖F q - F p‖ < 1 := by
  rw [hf.diff hq]
  exact max_lt ((mul_le_of_le_one_left (norm_nonneg _) hf.slow).trans_lt hq.1) hq.2

theorem Box.unit_diff (hf : Box F p 1 1) (hq : ‖q - p‖ < 1) :
    ‖F q - F p‖ = ‖q - p‖ := by
  rw [hf.diff (close_one.mpr hq), one_mul, one_mul]
  exact max_eq_left (norm_le_pi_norm (q - p) 2)

theorem Box.congr (hf : Box F p h g) (he : ∀ q, Close p q g → F q = G q) :
    Box G p h g where
  fast := hf.fast
  pos := hf.pos
  slow := hf.slow
  diff hq := by rw [← he _ hq, ← he _ close_self]; exact hf.diff hq
  fill hy := by
    rw [← he _ close_self] at hy
    obtain ⟨q, hq, h⟩ := hf.fill hy
    exact ⟨q, hq, (he _ hq).symm.trans h⟩
  disc := hf.disc.congr fun _ => he _

private theorem Close.split (c : Close p q (g' * g)) (hf : AxBox F p h g) (hg : 1 ≤ g') :
    Close p q g ∧ Close (F p) (F q) g' := by
  have c₁ := c.mono (le_mul_of_one_le_left (zero_le_one.trans hf.fast) hg)
  refine ⟨c₁, hf.small c₁, ?_⟩
  rw [hf.axial c₁, ← mul_assoc]
  exact c.2

/-- Compose across an intermediate lifted chart. -/
theorem Box.comp (hg : Box G (F p) h' g') (hf : AxBox F p h g) :
    Box (fun x => G (F x)) p (h' * h) (g' * g) where
  fast := one_le_mul_of_one_le_of_one_le hg.fast hf.fast
  pos := mul_pos hg.pos hf.pos
  slow := (mul_le_of_le_one_right hg.pos.le hf.slow).trans hg.slow
  diff c := by
    obtain ⟨c₁, c₂⟩ := c.split hf hg.fast
    rw [hg.diff c₂, hf.diff c₁, hf.axial c₁,
      mul_max_of_nonneg _ _ hg.pos.le, max_assoc, mul_assoc, mul_assoc]
    rw [max_eq_right (mul_le_mul_of_nonneg_right (hg.slow.trans hg.fast)
      (mul_nonneg (zero_le_one.trans hf.fast) (norm_nonneg _)))]
  fill hy := by
    obtain ⟨w, hw, rfl⟩ := hg.fill (hy.trans_le (mul_le_of_le_one_right hg.pos.le hf.slow))
    rw [hg.diff hw] at hy
    obtain ⟨q, hq, rfl⟩ := hf.fill ((mul_lt_mul_iff_right₀ hg.pos).mp (max_lt_iff.mp hy).1)
    exact ⟨q, ⟨hq.1, by rw [mul_assoc, ← hf.axial hq]; exact hw.2⟩, rfl⟩
  disc :=
    have m {x} (c : x ∈ patch p (g' * g)) := Close.split c hf hg.fast
    hg.disc.comp (hf.disc.mono fun _ c => (m c).1) fun _ c => (m c).2

/-- Apply a unit-scale isometry on the target. -/
theorem Box.post (hf : Box F p h g) (hg : Box G (F p) 1 1) :
    Box (fun x => G (F x)) p h g where
  fast := hf.fast
  pos := hf.pos
  slow := hf.slow
  diff c := (hg.unit_diff (hf.small c)).trans (hf.diff c)
  fill hy := by
    obtain ⟨w, hw, rfl⟩ := hg.fill (hy.trans_le hf.slow)
    rw [hg.unit_diff hw.1] at hy
    obtain ⟨q, hq, rfl⟩ := hf.fill hy
    exact ⟨q, hq, rfl⟩
  disc := hg.disc.comp hf.disc fun _ c => close_one.mpr (hf.small c)

theorem Box.one {p : AsymptoticVector3}
    (iso : ∀ ⦃q⦄, ‖q - p‖ < 1 → ‖F q - F p‖ = ‖q - p‖)
    (fill : ∀ ⦃y⦄, ‖y - F p‖ < 1 → ∃ q, ‖q - p‖ < 1 ∧ F q = y)
    (disc : ∀ ⦃Q⦄, Disc Q → (∀ z, ‖z‖ < 1 → ‖Q z - p‖ < 1) → Disc (F ∘ Q)) :
    Box F p 1 1 where
  fast := le_rfl
  pos := one_pos
  slow := le_rfl
  diff {q} h := by
    rw [iso h.1, one_mul, one_mul]
    exact (max_eq_left (norm_le_pi_norm (q - p) 2)).symm
  fill h := by simpa only [close_one] using fill h
  disc _ d c := disc d fun _ hz => (c _ hz).1

theorem box_iso (A : AsymptoticVector3 →L[𝓡] AsymptoticVector3) (ha : ∀ x, ‖A x‖ = ‖x‖) (x) :
    Box A x 1 1 := by
  have i : Isometry A := AddMonoidHomClass.isometry_of_norm A ha
  have e q : ‖A q - A x‖ = ‖q - x‖ := by rw [← map_sub, ha]
  refine .one (fun _ _ => e _) ?_ (fun _ d _ => (Disc.const A).clm_apply d)
  intro y h
  obtain ⟨q, rfl⟩ := A.toLinearMap.injective_iff_surjective.mp i.injective y
  exact ⟨q, (e _).symm.trans_lt h, rfl⟩

end

/-! ## The local law for a fold -/

namespace Fold.Good
open Metric

variable {F : Fold} {Z : Set 𝓡} (h : F.Good Z)

include h

theorem axBox {p : AsymptoticVector3} (hp : p 2 ∈ box Z) (hb : ‖hor p‖ ≤ 1) :
    AxBox F p ‖F.h (p 2)‖ ‖F.g (p 2)‖ := by
  have hg := h.fast _ hp
  have hg' := zero_lt_one.trans_le hg
  have eq (b : ℝ) : b < ‖F.g (p 2)‖⁻¹ ↔ ‖F.g (p 2)‖ * b < 1 := by
    rw [← lt_inv_mul_iff₀ hg', mul_one]
  refine {
    fast := hg
    pos := norm_pos_iff.mpr (h.h_pos _ hp).ne'
    slow := h.h_small hp
    diff := fun hq => h.diff hp hb ((eq _).mpr hq.2)
    axial := fun {q} hq => h.f_diff hp ((norm_le_pi_norm (q - p) 2).trans_lt hq.1)
    fill := ?_
    disc := ?_ }
  · intro y hy
    obtain ⟨q, a, b, c⟩ := h.fill hp hb hy
    exact ⟨q, ⟨a, (eq _).mp b⟩, c⟩
  · intro Q dQ close
    have small t ht := (norm_le_pi_norm (Q t - p) 2).trans_lt (close t ht).1
    have mem t ht := mem_ball_iff_norm.mpr (small t ht)
    have a := h.rig_h hp (dQ.apply 2) mem
    have c := h.rig_c hp (dQ.apply 2)
      (fun t ht => mem_ball_iff_norm.mpr ((eq _).mpr (close t ht).2))
    exact Disc.mk3 ((a.smul (dQ.map hor)).add c) (h.rig_f hp (dQ.apply 2) mem)

end Fold.Good

/-! ## Separation and stability -/

open IsUltrametricDist

/-- Sheet = local law also at all nearby points, same speeds. This gives
pairwise results as well as **sharp jets of derivatives**: on discs
we get the derivatives controlled analytically and, by differentiating
`diff` all along the disc, their exact size; hence also jet bounds
without any loss. -/
structure Sheet (F : AsymptoticVector3 → AsymptoticVector3)
    (p : AsymptoticVector3) (h g : ℝ) : Prop where
  near {q} : Close p q g → Box F q h g

variable {F : AsymptoticVector3 → AsymptoticVector3} {p q u v : AsymptoticVector3} {h g h' g' : ℝ}

theorem Sheet.center (s : Sheet F p h g) : Box F p h g := s.near close_self

theorem Box.pair_close (b : Box F p h g) (inj : Function.Injective F)
    (d : ‖F q - F p‖ < h) : Close p q g := by
  obtain ⟨_, c, e⟩ := b.fill d
  rwa [← inj e]

/-- Global separation, by uniqueness of lifts in a filled ball. -/
theorem Box.sep (b : Box F p h g) (inj : Function.Injective F)
    (d : ‖q - p‖ ≤ 1) : h * ‖q - p‖ ≤ ‖F q - F p‖ := by
  rcases le_or_gt h ‖F q - F p‖ with le | lt
  · exact (mul_le_of_le_one_right b.pos.le d).trans le
  · rw [b.diff (b.pair_close inj lt)]
    exact le_max_left ..

/-- An increment staying within a filled ball. -/
structure Nudge (h g : ℝ) (u : AsymptoticVector3) : Prop where
  lt : ‖u‖ < 1
  axial : g * ‖u 2‖ < h

theorem Nudge.close (d : Nudge h g u) (slow : h ≤ 1) : Close p (p + u) g := by
  simpa only [Close, Pi.add_apply, add_sub_cancel_left] using
    And.intro d.lt (d.axial.trans_le slow)

theorem Box.nudge (b : Box F p h g) (d : Nudge h g u) :
    ‖F (p + u) - F p‖ < h := by
  rw [b.diff (d.close b.slow), Pi.add_apply, add_sub_cancel_left, add_sub_cancel_left]
  exact max_lt (mul_lt_of_lt_one_right b.pos d.lt) d.axial

namespace Sheet

private theorem onBranch (s : Sheet F p h g) (d : Close p q g) (dp : Nudge h g u)
    (ax : v 2 = u 2) (dist : ‖q + v - (p + u)‖ = ‖q - p‖) :
    ‖F (q + v) - F (p + u)‖ = ‖F q - F p‖ := by
  have eq : (q + v) 2 - (p + u) 2 = q 2 - p 2 := by simp [ax]
  have d' : Close (p + u) (q + v) g := by
    rwa [Close, eq, dist]
  rw [(s.near (dp.close s.center.slow)).diff d', s.center.diff d, dist, eq]

private theorem branches (s : Sheet F p h g) (t : Sheet F q h' g')
    (dp : Nudge h g u) (dq : Nudge h' g' v)
    (fp : h ≤ ‖F q - F p‖) (fq : h' ≤ ‖F q - F p‖) :
    ‖F (q + v) - F (p + u)‖ = ‖F q - F p‖ := by
  apply um_eq_of_near
  rw [sub_sub_sub_comm]
  exact um_sub_lt ((t.center.nudge dq).trans_le fq) ((s.center.nudge dp).trans_le fp)

/-- For instance, a horizontal deformation small and Lip-small, or a
common tiny axial translation. -/
theorem pair (s : Sheet F p h g) (t : Sheet F q h' g')
    (inj : Function.Injective F)
    (dp : Nudge h g u) (dq : Nudge h' g' v)
    (ax : v 2 = u 2) (dist : ‖q + v - (p + u)‖ = ‖q - p‖) :
    ‖F (q + v) - F (p + u)‖ = ‖F q - F p‖ := by
  rcases lt_or_ge ‖F q - F p‖ h with close | fp
  · exact s.onBranch (s.center.pair_close inj close) dp ax dist
  rcases lt_or_ge ‖F q - F p‖ h' with close | fq
  · rw [norm_sub_rev] at close
    rw [norm_sub_rev, norm_sub_rev (F q)]
    exact t.onBranch (t.center.pair_close inj close) dq ax.symm
      (by rw [norm_sub_rev, dist, norm_sub_rev])
  exact s.branches t dp dq fp fq

/-- Variant for periodic parametrizations of constant speed, where
distance preservation is also required across the periodic seam. -/
theorem pair_periodic (s : Sheet F p h g) (t : Sheet F q h g)
    (per : Repeats F) (inj : ∀ x, Close p x g → F q = F x → Same q x)
    (dp : Nudge h g u) (dq : Nudge h g v)
    (ax : v 2 = u 2) (dist : ∀ k ∈ cInt,
      ‖shift k q + v - (p + u)‖ = ‖shift k q - p‖) :
    ‖F (q + v) - F (p + u)‖ = ‖F q - F p‖ := by
  rcases lt_or_ge ‖F q - F p‖ h with close | fp
  · obtain ⟨x, hx, he⟩ := s.center.fill close
    obtain ⟨k, hk, rfl⟩ := inj x hx he.symm
    rw [← he, ← per k hk (q + v), show shift k (q + v) = shift k q + v from add_right_comm ..]
    exact s.onBranch hx dp ax (dist k hk)
  exact s.branches t dp dq fp fp

end Sheet

/-! ## Jets -/

/-- Derivative directions adapted to the patch. Closed thresholds: for slopes pointwise
we can approach zero, for analytic discs use open unit parameter. -/
def sheetTile (g : ℝ) : Set AsymptoticVector3 := {v | ‖v‖ ≤ 1 ∧ g * ‖v 2‖ ≤ 1}

theorem patch_open : IsOpen (patch p g) :=
  (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
    (isOpen_lt (continuous_const.mul
      ((continuous_apply _).sub continuous_const).norm) continuous_const)

theorem patch_nhds : patch p g ∈ 𝓝 p := patch_open.mem_nhds close_self

theorem Close.trans (d : Close p q g) (e : Close q v g) : Close p v g := by
  refine ⟨um_trans_lt e.1 d.1, ?_⟩
  rcases le_or_gt 0 g with le | lt
  · rw [← sub_add_sub_cancel _ (q 2)]
    exact (mul_le_mul_of_nonneg_left (norm_add_le_max _ _) le).trans_lt
      (by rw [mul_max_of_nonneg _ _ le]; exact max_lt e.2 d.2)
  exact (mul_nonpos_of_nonpos_of_nonneg lt.le (norm_nonneg _)).trans_lt zero_lt_one

theorem sheetTile_nhds : sheetTile g ∈ 𝓝 (0 : AsymptoticVector3) := by
  apply mem_of_superset (patch_nhds (g := g))
  intro x hx
  simp only [patch, Close, sub_zero, Pi.zero_apply, mem_ofPred_eq] at hx
  exact ⟨hx.1.le, hx.2.le⟩

/-- Infinitesimal form of the metric. -/
theorem Box.norm_dirDerivWithin (b : Box F p h g)
    (hd : DifferentiableAt 𝓡 F p) (v : AsymptoticVector3) :
    ‖dirDerivWithin univ v F p‖ = max (h * ‖v‖) (g * ‖v 2‖) := by
  refine dirDerivWithin_homogeneous (p := fun v => max (h * ‖v‖) (g * ‖v 2‖)) hd ?_ ?_ v
  · intro t z
    rw [norm_smul, Pi.smul_apply, norm_smul, mul_left_comm h, mul_left_comm g,
      mul_max_of_nonneg _ _ (norm_nonneg _)]
  · filter_upwards [patch_nhds (g := g)] with _ hx
    exact b.diff hx

private theorem sheetRegion : DiscRegion 𝓡 (patch p g) (sheetTile g) where
  nhds := sheetTile_nhds
  add_smul x v hx hv t ht := by
    apply Close.trans hx
    rw [Close, add_sub_cancel_left, Pi.add_apply, Pi.smul_apply, add_sub_cancel_left,
      norm_smul, norm_smul, mul_left_comm g]
    exact ⟨(mul_le_of_le_one_right (norm_nonneg _) hv.1).trans_lt ht,
      (mul_le_of_le_one_right (norm_nonneg _) hv.2).trans_lt ht⟩

private theorem Box.discMap (b : Box F p h g) (hp : ‖F p‖ ≤ 1) :
    DiscMap 𝓡 (patch p g) (sheetTile g) F 1 :=
  b.disc.discMap (fun _ h => um_pass (b.small h).le hp) sheetRegion

theorem Box.jet (b : Box F p h g) (hi : NearlyInternalOn F (patch p g)) (hp : ‖F p‖ ≤ 1) :
    JetBound (sheetTile g) F p 1 :=
  (b.discMap hp).cjet sheetRegion hi close_self

/-- Jets of spatial columns. -/
theorem Sheet.jet_dirDerivWithin (s : Sheet F p h g)
    (hi : NearlyInternalOn F (patch p g)) (hp : ‖F p‖ ≤ 1) (v : AsymptoticVector3) :
    JetBound (sheetTile g) (dirDerivWithin univ v F) p (max (h * ‖v‖) (g * ‖v 2‖)) := by
  have m := s.center.discMap hp
  obtain ⟨_, mc, mi⟩ := m.exists_cds sheetRegion hi [v]
  exact (mc.rebind sheetRegion fun x hx =>
    ((s.near hx).norm_dirDerivWithin (m.differentiableAt sheetRegion hx) v).le).cjet
      sheetRegion mi close_self

end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
