module

public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Transit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Crown
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
public import OAI.Analysis.AsymptoticField.Chain
public import OAI.Analysis.AsymptoticField.Regular
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.JetTactic
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.JetScale
public import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Bore geometry and calculus tools

Includes a Taylor estimate after small spatial translation in jet norms.
Here and below, prefix `b_` on Col methods indicates helpers for Bore.
-/

open OAI.Analysis AsymptoticField.Tropical
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

/-! ## Geometry -/

theorem slow_norm {s} (hs : s ∈ slow) : ‖s‖ ≤ 1 := by
  trop [Time.norm_le hs]

theorem op_slow : IsOpen slow := timeTile.isOpen.preimage (continuous_const.mul continuous_id)

theorem op_region : IsOpen region := op_slow.prod Cap.op_bore

section
theorem op_norm_le {Z : Type} [TopologicalSpace Z] {f : Z → 𝓡}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) : IsOpen {x | ‖f x‖ ≤ r} := by
  exact (um_box_isOpen hr).preimage hf

theorem op_near : IsOpen near :=
  op_region.inter (op_norm_le (by fun_prop) (Real.exp_pos _))

theorem op_hub : IsOpen hub :=
  op_region.inter ((isOpen_lt (by unfold area; fun_prop) continuous_const).inter
    (op_norm_le (by fun_prop) zero_lt_one))

theorem hub_long : hub ⊆ long :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.trans (by trop)⟩

theorem long_near : long ⊆ near :=
  fun _ h => ⟨h.1, h.2.2.trans (by trop)⟩

theorem hub_near : hub ⊆ near := hub_long.trans long_near

variable {x y v : AsymptoticVector3} {p : BX}

theorem in_bore (hx : area x ≤ 1 / 2) : x ∈ bore :=
  ⟨.of_le (area_nonneg x), .of_le hx⟩

/-- Transverse valuation size. -/
def tradius (x : AsymptoticVector3) : ℝ := max ‖x 0‖ ‖x 1‖

@[scoped trop_rule]
theorem tradius_def (x : AsymptoticVector3) : tradius x = max ‖x 0‖ ‖x 1‖ := rfl

@[scoped trop_rule]
theorem area_norm (x : AsymptoticVector3) : ‖area x‖ = tradius x ^ 2 := norm_area_eq x

theorem norm3 (x : AsymptoticVector3) : ‖x‖ = max (tradius x) ‖x 2‖ := norm_asymptoticVector3_max x

theorem bore_tradius (hx : x ∈ bore) : tradius x ≤ 1 := by trop [Cap.norm_strip hx]

theorem area_lip (hx : x ∈ bore) (h : tradius (y - x) ≤ 1) :
    ‖area y - area x‖ ≤ tradius (y - x) := by
  have hx' := bore_tradius hx
  rw [area, area, ← sub_div, add_sub_add_comm, sq_sub_sq, sq_sub_sq]
  simp only [tradius_def, Pi.sub_apply] at h ⊢
  trop [h, hx']

theorem area_shift (hx : x ∈ bore) (hv : ‖v‖ ≤ 1) :
    ‖area (x + v) - area x‖ ≤ ‖v‖ := by
  have hv' : tradius (x + v - x) ≤ ‖v‖ := by
    rw [add_sub_cancel_left]; trop [norm3 v]
  exact (area_lip hx (hv'.trans hv)).trans hv'

theorem bore_shift (hx : x ∈ bore) (hv : ‖v‖ ≤ PhysicalExtension.depth) : x + v ∈ bore :=
  ⟨.of_le (area_nonneg _),
   (PhysicalExtension.Before.of_dist
     ((area_shift hx (hv.trans PhysicalExtension.depth_lt.le)).trans hv)).trans hx.2⟩

omit [Scale] in
@[scoped trop_rule]
theorem depth_eq : PhysicalExtension.depth = Real.exp (-0.19) := rfl

def offset (p : BX) (v : AsymptoticVector3) : BX := (p.1, p.2 + v)

@[scoped simp]
theorem offset_zero (p : BX) : offset p 0 = p := by simp [offset]

theorem near_shift (hp : p ∈ near) (hv : ‖v‖ ≤ PhysicalExtension.depth) : offset p v ∈ near := by
  refine ⟨⟨hp.1.1, bore_shift hp.1.2 hv⟩, ?_⟩
  simp only [offset, Pi.add_apply]
  trop [hp.2, norm_le_pi_norm v 2, hv]

theorem wall_shift (hx : x ∈ bore) (hv : ‖v‖ ≤ PhysicalExtension.depth) :
    wall (x + v) ↔ wall x := by
  have ha : ‖(area (x + v) - 1 / 2) - (area x - 1 / 2)‖ ≤ PhysicalExtension.depth := by
    rw [sub_sub_sub_cancel_right]
    exact (area_shift hx (hv.trans PhysicalExtension.depth_lt.le)).trans hv
  unfold wall
  rw [Pi.add_apply]
  refine and_congr ?_ ?_
  · constructor <;> intro h <;> trop [ha, h]
  · constructor <;> intro h <;> trop [hv, h, norm_le_pi_norm v 2]

theorem wall_area (hw : wall x) : ‖area x‖ = 1 := by trop [hw.1]

theorem gain_nonneg (x : AsymptoticVector3) : 0 ≤ kGain x := by unfold kGain; split_ifs <;> trop

theorem gain_out (hw : ¬wall x) : kGain x = 0 := by simp [kGain, hw]

@[scoped trop_rule]
theorem gain_le (x : AsymptoticVector3) :
    Trop.Trigger (kGain x) (0 ≤ kGain x ∧ kGain x ≤ je 10) := by
  refine ⟨gain_nonneg x, ?_⟩
  unfold kGain
  split_ifs <;> trop

theorem gain_outer (hz : Real.exp (0.1 * Ex.b) < ‖x 2‖) :
    kGain x ≤ Real.exp (-9 * Ex.b) := by
  unfold kGain
  rw [ite_eq_right hz.not_ge]
  split <;> trop

theorem op_nonwall : IsOpen {p : BX | ¬ wall p.2} := by
  change IsOpen ({p : BX | ‖area p.2 - 1 / 2‖ ≤ ‖K‖⁻¹} ∩
    {p | ‖p.2 2‖ ≤ Real.exp (0.75 * Ex.b)})ᶜ
  exact ((isClosed_le (by unfold area; fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)).isOpen_compl

@[scoped trop_rule]
theorem dRate_def : dRate = ‖kd‖ ^ 5 := rfl

end

/-! ## Directions and slicing -/

attribute [scoped trop_rule] norm_asymptoticUnitVec

section
variable {S : Set BX} {p : BX} {τ r M N : ℝ}

/-- Directions with temporal radius τ and spatial rate r. -/
abbrev pane (τ r : ℝ) : Set BX := {p | ‖p.1‖ ≤ τ ∧ ‖p.2‖ ≤ r⁻¹}

theorem pane_sub {τ' r' : ℝ} (ht : τ ≤ τ') (hx : r' ≤ r) (hx' : 0 < r') :
    pane τ r ⊆ pane τ' r' :=
  fun _ hp => ⟨hp.1.trans ht, hp.2.trans (inv_anti₀ hx' hx)⟩

theorem space_pane (r : ℝ) (h : 0 ≤ τ) : space r ⊆ pane τ r :=
  fun _ hp => ⟨by simpa only [hp.1, norm_zero], hp.2⟩

theorem box_sub {r' : ℝ} (h : r' ≤ r) (h' : 0 < r') : box r ⊆ box r' :=
  pane_sub le_rfl h h'

theorem space_box (r : ℝ) : space r ⊆ box r := space_pane _ (Real.exp_pos _).le

theorem pane_t (ht : 0 ≤ τ) :
    PositiveOrderJetBound (pane τ r) Prod.fst p {v | ‖v‖ ≤ τ} :=
  positiveOrderJetBound_fst (norm_zero.trans_le ht) fun _ h => h.1

theorem pane_x (hr : 0 ≤ r) :
    PositiveOrderJetBound (pane τ r) Prod.snd p {v | ‖v‖ ≤ r⁻¹} :=
  positiveOrderJetBound_snd (norm_zero.trans_le (inv_nonneg.mpr hr)) fun _ h => h.2

theorem pane_area (hx : p.2 ∈ bore) (hr : 1 ≤ r) :
    PositiveOrderJetBound (pane τ r) (fun q => area q.2) p {v | ‖v‖ ≤ r⁻¹} :=
  (Cap.jetMap_area hx (by trop) (by trop)).comp (pane_x (by trop)) (by
    simp only [mem_ofPred_eq]
    intro a ha b hb
    trop [ha, hb])

theorem pane_coord (hr : 0 ≤ r) (i) :
    PositiveOrderJetBound (pane τ r) (fun q => q.2 i) p {v | ‖v‖ ≤ r⁻¹} :=
  (pane_x hr).clm (.proj i) (fun v hv => (norm_le_pi_norm v i).trans hv)

theorem k_box : box ‖K‖ ⊆ kbox := by
  rintro v ⟨hv, hw⟩
  refine ⟨hv, ?_, ?_, ?_⟩ <;> trop [hw, norm3 v.2]

theorem k_box_one : kbox ⊆ box 1 := by
  rintro v ⟨hv, h0, h1, h2⟩
  exact ⟨hv, by trop [h0, h1, h2, norm3 v.2]⟩

theorem k_vertical : (0, asymptoticUnitVec 2) ∈ kbox := by
  refine ⟨by simp [je, Real.exp_nonneg], ?_, ?_, ?_⟩ <;> simp [asymptoticUnitVec, Real.exp_nonneg]

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : BX → E}
variable {P : Set BX}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_dx_of
    (hf : JetBound P f p M)
    (hr : 0 < r) (hp : space r ⊆ P) (j) : JetBound P (dx j f) p (M * r) := by
  refine hf.dirDerivWithin_of_cost _ hr fun _ hc => hp ⟨smul_zero _, ?_⟩
  simp only [Prod.smul_snd, norm_smul, hc, norm_asymptoticUnitVec, mul_one, le_rfl]

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_dx
    (hf : JetBound (space r) f p M)
    (hr : 0 < r) (j) : JetBound (space r) (dx j f) p (M * r) :=
  Asymptotic.CJet.b_dx_of hf hr (Subset.refl _) j

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.box_dx
    (hf : JetBound (box r) f p M)
    (hr : 0 < r) (j) : JetBound (box r) (dx j f) p (M * r) :=
  Asymptotic.CJet.b_dx_of hf hr (space_box _) j

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.pane_dx
    (hf : JetBound (pane τ r) f p M)
    (ht : 0 ≤ τ) (hr : 0 < r) (j) : JetBound (pane τ r) (dx j f) p (M * r) :=
  Asymptotic.CJet.b_dx_of hf hr (space_pane _ ht) j

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.pane_ds
    (hf : JetBound (pane τ r) f p M)
    (ht : 0 < τ) (hr : 0 ≤ r) : JetBound (pane τ r) (ds f) p (M * τ⁻¹) := by
  refine hf.dirDerivWithin_of_cost _ (inv_pos.mpr ht) fun _ hc => ?_
  simpa [pane, hc] using hr

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.box_ds
    (hf : JetBound (box r) f p M)
    (hr : 0 ≤ r) : JetBound (box r) (ds f) p (M * (je (-100))⁻¹) :=
  Asymptotic.CJet.pane_ds hf (Real.exp_pos _) hr

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.k_dx
    (hf : JetBound kbox f p M) (j) :
    JetBound kbox (dx j f) p (M * ‖K‖) :=
  Asymptotic.CJet.b_dx_of hf (by trop) ((space_box _).trans k_box) j

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_space
    (hf : JetBound (box r) f p M) :
    JetBound (space r) f p M := hf.mono_set (space_box _)

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_slice
    (hf : JetBound (space r) f p M) :
    JetBound {v | ‖v‖ ≤ r⁻¹} (fun x => f (p.1, x)) p.2 M :=
  JetBound.right (x := p.1) hf fun _ hv => ⟨rfl, hv⟩

end

section General
variable {Z E : Type} {Z₀ E₀ : ℕ → Type} [Model Z Z₀] [Model E E₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable {x : Z} {P : Set Z}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_eq
    {f g : Z → E}
    (hf : JetBound P f x M) (h : ∀ z, g z = f z) : JetBound P g x M :=
  (funext h).symm ▸ hf

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_dirDerivWithin
    {S : Set Z} {f : Z → E}
    (hf : RegularOn f S) (hs : IsOpen S) (v) :
      RegularOn (AsymptoticField.dirDerivWithin univ v f) S :=
  hf.cds_univ hs [v]

end General

/-! ## Real and complex spatial differentials -/

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : BX → E}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_dx
    (hf : RegularOn f S) (hs : IsOpen S) (j) :
    RegularOn (dx j f) S :=
  Asymptotic.RegOn.b_dirDerivWithin hf hs _

/-- Real spatial differential. -/
def pd (f : BX → E) (p : BX) : AsymptoticVector3 →ₗ[𝓡] E where
  toFun v := dirDerivWithin univ (0, v) f p
  map_add' v w := by simpa using dirDerivWithin_add_dir (S := univ) (f := f) (x := p) (0, v) (0, w)
  map_smul' x v := by simpa using dirDerivWithin_smul_dir (S := univ) (f := f) (x := p) x (0, v)

theorem dirDerivWithin_split (f : BX → E) (p : BX) (v : AsymptoticVector3) :
    dirDerivWithin univ (1, v) f p = ds f p + pd f p v := dirDerivWithin_prod_dir ..

theorem pd_eq (f : BX → E) (p : BX) (v : AsymptoticVector3) :
    pd f p v = ∑ j, v j • dx j f p := dirDerivWithin_eq_sum_asymptoticUnitVec_right ..

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_pd
    [ModelVectorSpace E E₀] {g : Flow}
    (hf : JetBound (space r) f p M) (hg : JetBound (space r) g p N) (hr : 0 < r) :
    JetBound (space r) (fun q => pd f q (g q)) p (N * (M * r)) := by
  simp only [pd_eq]
  exact .sum (mul_nonneg hg.nonneg (mul_nonneg hf.nonneg hr.le)) fun i _ =>
    (hg.apply i).smul (Asymptotic.CJet.b_dx hf hr i)

end

/-- Spatial differential in a complex direction, for spacetime fields
(`Mode`). Compare `der`, used instead for purely spatial modes. -/
def diff (v : Mode) (p : BX) : CV →ₗ[𝓒] CV where
  toFun h := ∑ j, h j • dx j v p
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]

theorem diff_eq (v : Mode) (p) (h) : diff v p h = ∑ j, h j • dx j v p := rfl

theorem diff_cVec (v : Mode) (p : BX) (h : AsymptoticVector3) :
    diff v p (cVec h) = pd v p h := by simp [diff_eq, cVec_apply, pd_eq]

theorem re_diff {v : Flow} (hv : RegularAt v p) (h : CV) :
    re (diff (fun q => cVec (v q)) p h) = pd v p (re h) := by
  simp only [diff_eq, pd_eq, dx, (Asymptotic.CDAt.b_cVec (hv.cdat _)).eqn, map_sum, re_smul_cVec]
  rfl

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_diff
    {v w : Mode}
    (hv : RegularOn v S) (hs : IsOpen S) (hw : RegularOn w S) :
    RegularOn (fun p => diff v p (w p)) S :=
  .sum (s := Finset.univ) fun i _ => Asymptotic.RegOn.b_mul
    (hw.apply i) (Asymptotic.RegOn.b_dx hv hs i)

end

/-!
## Jet estimate for a small spatial shift

Taylor with remainder in the jet norm by linear homotopy. We use this
when comparing fields under near-identity coordinate changes.
-/

section Homotopy
variable {Z E : Type} {Z₀ E₀ : ℕ → Type} [Model Z Z₀] [Model E E₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

variable {F : Z → E} {S P : Set Z} {x v : Z} {M τ : ℝ}

/-- Taylor along the direction v, with quadratic error controlled
in jet norm by jets along the segment and the cost τ of v.
Compare `RegularOn.translate_jetNorm` (first-order error). -/
theorem quadratic_translate (hF : RegularOn F S) (hs : IsOpen S)
    (hτ : 0 < τ) (hv : ∀ c : 𝓡, ‖c‖ = τ⁻¹ → c • v ∈ P)
    (h : ∀ t ∈ uIcc (0 : 𝓡) 1, x + t • v ∈ S ∧ JetBound P F (x + t • v) M) :
    JetBound P (fun y => F (y + v) - (F y + dirDerivWithin univ v F y)) x (M * τ * τ) := by
  have r (t) (ht : t ∈ uIcc (0 : 𝓡) 1) := (h t ht).2.reg
  have a : RegularAt F x := by simpa using r 0 left_mem_uIcc
  have b : RegularAt F (v + x) := by rw [add_comm]; simpa using r 1 right_mem_uIcc
  have d := a.cd v
  have e := b.comp (f := fun y => v + y) ((RegularAt.const v).add .id)
  simp only [add_comm _ v]
  refine ⟨e.sub (a.add d), fun vs hvs => ?_⟩
  -- Fix this jet entry. Translate the problem to a univariate Taylor
  -- step (with values in E), commuting through the linear term.
  rw [e.cdr.cds_sub (a.add d).cdr, a.cdr.cds_add d.cdr, a.cds_dirDerivWithin,
    b.cdr.cds_after_const_add v, add_comm v, ← sub_sub]
  exact (hF.cds_univ hs vs).quadratic_one hs (fun t ht => (h t ht).1) fun t ht =>
    ((((h t ht).2.cds vs hvs).dirDerivWithin_of_cost _ hτ hv).dirDerivWithin_of_cost _ hτ hv).norm

end Homotopy

section Translation

variable {r M ρ : ℝ}
variable {W : Flow} {S : Set BX} {p : BX}

/-- Second-order Taylor remainder in spatial jet norms. Uses regularity of
`W` and `d` on an open set; `W` estimates needed only in the displacement
window at one time. -/
theorem shift_remainder {d : Flow}
    (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r * ρ ≤ 1)
    (hd : JetBound (space r) d p ρ)
    (rd : RegularOn d S) (hW : RegularOn W S) (hs : IsOpen S)
    (hw : ∀ v : AsymptoticVector3, ‖v‖ ≤ ρ →
      offset p v ∈ S ∧ JetBound (space r) W (offset p v) M) :
    JetBound (space r) (fun q => W (offset q (d q)) - (W q + pd W q (d q))) p
      (M * (r * ρ) * (r * ρ)) := by
  -- Linear homotopy; rate in the last coordinate is r ρ.
  let ξ (a : BX × 𝓡) := offset a.1 (a.2 • d a.1)
  let F (a : BX × 𝓡) := W (ξ a)
  let U := (S ×ˢ univ) ∩ ξ ⁻¹' S
  have rξ : RegularOn ξ (S ×ˢ univ) :=
    RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.add (RegularOn.id.snd.smul
      (rd.comp RegularOn.id.fst fun _ h => h.1)))
  have ho : IsOpen U := rξ.continuousOn.isOpen_inter_preimage (hs.prod isOpen_univ) hs
  have rF : RegularOn F U := hW.comp (rξ.mono inter_subset_left) fun _ h => h.2
  -- Estimate F along segment from (p,0) to (p,1).
  let Q : Set BX := {s | s = 0} ×ˢ {x | ‖x‖ ≤ r⁻¹}  -- space r
  let P := Q ×ˢ {t : 𝓡 | ‖t‖ ≤ (r * ρ)⁻¹}
  have hp : p ∈ S := by simpa using (hw 0 (by simpa using hρ.le)).1
  have hz : 0 ∈ P :=
    ⟨⟨rfl, norm_zero.trans_le (inv_nonneg.mpr hr.le)⟩,
      norm_zero.trans_le (inv_nonneg.mpr (mul_pos hr hρ).le)⟩
  have hv : ∀ c : 𝓡, ‖c‖ = (r * ρ)⁻¹ → c • (0, 1) ∈ P := fun c hc =>
    ⟨show c • (0 : BX) ∈ Q by rw [smul_zero]; exact hz.1,
      show ‖c * 1‖ ≤ _ by rw [mul_one, hc]⟩
  have j (t) (ht : t ∈ uIcc (0 : 𝓡) 1) : (p, t) ∈ U ∧ JetBound P F (p, t) M := by
    have i := PositiveOrderJetBound.refl (p, t) hz
    have s := i.snd.cjet (by dsimp; trop [col_unit_le' ht, hrρ, hr, hρ])
    have hδ : JetBound P (fun a => a.2 • d a.1) (p, t) r⁻¹ :=
      (s.smul (hd.comp_fst fun _ h => h.1)).mono (by trop [hr, hρ])
    have hmap : PositiveOrderJetBound P ξ (p, t) Q :=
      i.fst.fst.prod (i.fst.snd.add hδ.map fun _ ha _ hb =>
        (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb))
    obtain ⟨hx, w⟩ := hw (t • d p) (by trop [col_unit_le' ht, hd.norm])
    exact ⟨⟨⟨hp, trivial⟩, hx⟩, JetBound.comp (f := ξ) w hmap⟩
  -- Translate by (0,1), take Taylor remainder, then slice.
  have h := quadratic_translate (x := (p, 0)) (M := M) rF ho (mul_pos hr hρ) hv
    (fun t ht => by simpa using j t ht)
  refine (h.left (fun _ hq => ⟨hq, hz.2⟩)).congr ?_
  -- Identify the linear part.
  filter_upwards [hs.mem_nhds hp] with q hq
  have hqξ : ξ (q, 0) = q := by simp [ξ]
  have hcdξ : HasRegularDerivAlongAt (q, 0) (0, 1) ξ (0, d q) := by
    unfold ξ offset
    jets [(HasRegularDerivAlongAt.id (x := (q, (0 : 𝓡)))
      (v := (0, 1))).fst.after d (rd.regAt (hs.mem_nhds hq))]
    simp
  have he := (hcdξ.after W (hW.regAt (hs.mem_nhds (by rwa [hqξ])))).eqn
  rw [hqξ] at he
  rw [he]
  simp [F, ξ, pd]

end Translation

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
