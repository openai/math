module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.ApplyingPaddingEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.KeyComponentsOfSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.PadEstimate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall.FastReturn

open Analysis.AsymptoticField Packet
open scoped FastPack

open Set ElasticDrive.Pad SpinPadding
open Applied (run load)
open Spool (returnMom)

section
variable [Scale] [Challenge]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X}

lemma scal {s : Set X} {k : ℝ} {f : Duo (Packet a)} (c : 𝓡) (h : DO f s k) :
    DO (fun w => c • f w) s (‖c‖ * k) := h.smul c

lemma charge {s : Set X} {k l m : ℝ} {f g h : Duo (Packet a)}
    (hf : DO f s k) (hg : DO g s l) (hm : max k l ≤ m)
    (eq : ∀ w, f w + g w = h w) : DO h s m := by
  rw [← show f + g = h from funext eq]
  exact (hf.cadd hg).le hm

lemma average {s : Set X} {k : ℝ} {f : Duo (Packet a)} (h : DO f s k) :
    DO (fun w => mean (f w)) s k := h.part _

end

lemma gross_mass {Y : Duo Qpkt} {r : Duo Run} (h : Sharp.Summary Y r) :
    DO (fun w => (r w).m) univ (prad 1.1) := by
  apply DWOver.cover
  intro x _
  let z := Frame.z x
  refine ⟨ZPatch z, ?_, (h.m z).le ?_⟩
  · exact mem_zPatch_self x
  · have : Sharp.span z ≤ ‖emissionTimescale‖ * ‖P‖ := max_le (by tfast) (min_le_left ..)
    exact (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans (by tfast)

variable [Layout] [KPop] [DPop] [PadPop] [LayoutPkt] [LayoutPktLaw]

omit [Challenge] in
lemma mean_population (b : Block) (f : Qpkt) :
    mean (popQ b .pad * f) = popQ b .pad * mean f := by
  refine Pack.ext fun i => ?_
  have h := (LayoutPktLaw.pop_base b .pad).sole
  rw [mean_apply, h.mul_apply, h.mul_apply, mean_apply]
  split <;> simp only [mul_zero]

lemma population (b : Block) : DO (fun _ => popQ b .pad) univ ‖S / P ^ 2‖ :=
  .const ((LayoutPktLaw.pop_base b .pad).sole.wOver (LayoutPktLaw.pop_pad_norm _))

variable [AxisymmetricTransport] [Applied] [Spool]

lemma thin {b p} (h : Applied.Return b p)
    (good : ∀ w : World, Mom.Good w.width (returnMom b .pad p w))
    (hs : Sharp.Summary (Applied.area b p) (run b p)) : Thin (returnMom b .pad p) := by
  refine ⟨⟨?_, fun w => (good w).n⟩, ⟨?_, fun w => (good w).j.mean⟩⟩
  · exact charge h.n (vert_intQ.dWOver ((population b).cmul (gross_mass hs))) (by tfast)
      (fun _ => sub_add_cancel ..)
  · apply charge (average h.j) (scal P (vert_intQ.dWOver ((population b).cmul hs.flux))) (by tfast)
    intro w
    rw [Pi.mul_apply, map_sub, ContinuousLinearMap.map_smul_of_tower,
      ← vert_intQ.mean, mean_population, sub_add_cancel]

end

public lemma buildThin :
    WStep (LayoutPktLaw Spool.ReturnGood Applied.ReturnLaw Applied.InputLaw) (: ThinLaw) := by
  filter_upwards
  intros
  exact {
    spin := fun _ h =>
      thin (Applied.ReturnLaw.spin _ h) (Spool.ReturnGood.good _ _ h)
        (Sharp.Admissible.summary (Applied.InputLaw.spin _ h))
    cap := fun _ h =>
      thin (Applied.ReturnLaw.cap _ h) (Spool.ReturnGood.good _ _ h)
        (Sharp.Admissible.summary (Applied.InputLaw.cap _ h)) }

/-!
## Removing the regularization

The ideal spin pad uses the exactly singular weight. The prototype pad
population in the actual layout instead uses a regularized density. The
same singular pressure formula works in this case too, if one inserts the
ratio of actual to ideal densities on the load.
-/

section
variable [Scale] [PadPop]

/-- The amount we take out of 1. -/
def missing : Ypk :=
  (shadeFloor / shadeCoeff) • energyPkt .spin

def ratio : Qpkt := 1 - liftQ missing

variable [PadPopBounds]

lemma rate_id {y} (hy : y ∈ yBand.dom) :
    (1 - y) * padEnergy .spin y = shadeCoeff * (1 - shadeFloor * shade y) := by
  have h0 : 1 - y + shadeFloor ≠ 0 := by
    intro e
    have h := PadPopBounds.norm_shade hy
    rw [PadPopBounds.shade_eq hy, e, inv_zero, norm_zero] at h
    exact (ne_of_lt (inv_pos.mpr (lt_of_lt_of_le (by tfast) (le_max_right ..)))) h
  rw [padEnergy]
  have h : (1 - y + shadeFloor) * shade y = 1 := by
    rw [PadPopBounds.shade_eq hy, mul_inv_cancel₀ h0]
  linear_combination shadeCoeff * h

variable [Layout] [KPop] [DPop] [LayoutPkt] [LayoutPktLaw]

omit [PadPopBounds] in
lemma sole_missing : Sole missing :=
  (LayoutPktLaw.energy_base .spin).sole.smul _

omit [PadPopBounds] in
lemma missing_apply {x} (hx : x ∈ ySlab.dom) :
    missing 0 x = algebraMap 𝓡 𝓒 (shadeFloor * shade x.2) := by
  rw [missing, Pack.smul_apply, TrigonometricField.smul_apply,
    LayoutPktLaw.energy_apply _ hx, padEnergy,
    Algebra.smul_def, ← map_mul, ← mul_assoc, div_mul_cancel₀ _ (by tfast)]

lemma missing_bound [Challenge] {s : Set _} {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ s, r ≤ max ‖1 - x.1.2‖ ‖shadeFloor‖) :
    DO (fun _ => liftQ missing) s (‖shadeFloor‖ * r⁻¹) := by
  refine .const fun x hx hm => (vert_liftQ.sole sole_missing).wAt ?_
  rw [liftQ_apply _ _ hx, missing_apply hx.1, norm_algebraMap', norm_mul,
    PadPopBounds.norm_shade hx.1.2]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (hs x hm)) (norm_nonneg _)

lemma missing_do [Challenge] : DO (fun _ => liftQ missing) univ 1 := by
  exact (missing_bound (by tfast) (fun _ _ => le_max_right ..)).le (by tfast)

lemma missing_outer [Challenge] : DO (fun _ => liftQ missing) rimᶜ (hrad (-0.002)) := by
  refine (missing_bound (r := hrad (-0.008)) (by tfast) ?_).le (by tfast)
  intro x hx
  change ¬ ‖1 - x.1.2‖ ≤ hrad (-0.008) at hx
  exact (lt_of_not_ge hx).le.trans (le_max_left ..)

lemma ratio_do [Challenge] : DO (fun _ => ratio) univ 1 :=
  DWOver.cone.sub_same missing_do

lemma price_id (u : Ypk) :
    shadeCoeff • singY ((1 - missing) * u) = priY (energyPkt .spin * u) := by
  rw [← ContinuousLinearMap.map_smul_of_tower]
  refine singY_mul _ _ fun i x hx y hy => ?_
  classical
  have h : (x, y) ∈ ySlab.dom := ⟨hx, hy⟩
  rw [(LayoutPktLaw.energy_base .spin).sole.mul_apply, Pack.smul_apply,
    (Sole.one.sub sole_missing).mul_apply, Pack.sub_apply,
    TrigonometricField.mul_apply, LayoutPktLaw.energy_apply _ h, TrigonometricField.smul_apply,
    TrigonometricField.mul_apply, TrigonometricField.sub_apply, missing_apply h,
      Pack.one_apply, ite_eq_left rfl, TrigonometricField.one_apply,
    Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, rate_id hy]
  rw [map_mul, map_sub, map_one, mul_assoc]

/-- Actual model pressure by the same `press` formula as for ideal elasticity. -/
lemma price (f : Qpkt) :
    press (ratio * f) = -priY (red (intQ (((P ^ 2) • popQ .spin .pad) * f))) := by
  have h (w : Ypk) : intQ (liftQ w * (wt * f)) = w * intQ (wt * f) := by
    rw [mul_comm, intQ_mul_liftQ, mul_comm]
  have hq : ratio = liftQ (1 - missing) := by
    rw [ratio, map_sub, liftQ_one]
  rw [press, hq, mul_left_comm wt, h, neg_smul,
    ← ContinuousLinearMap.map_smul_of_tower, price_id, ← vert_priY.red,
    LayoutPktLaw.pop_pad, smul_smul, mul_inv_cancel₀ (by tfast), one_smul, mul_assoc, h]
end

/-! ## Local pressure price

The ideal pressure operator consists of vertical operations followed by
reduction (price at most `‖K‖` here without assuming macro regularity)
and a compensating small coefficient.
-/

section
variable [Scale] [Challenge]

open HarmonicTransfer.Frame

lemma reduced {s : Set _} (hs : JetThick s ySlab.cap)
    {f : Duo Ypk} {k : ℝ} (hk : 0 ≤ k) (hf : DO f s k) :
    DO (fun w => red (f w)) s (‖K‖ * k) := by
  have hp : DO (fun w => pane (f w)) s k := hf.part _
  have hz : DO (fun w => relax (dz (mean (f w)))) s (‖K‖ * k) :=
    ((average hf).dz_cap hs).map _ fun _ h => h.relax
  exact charge hz hp (max_le le_rfl (le_mul_of_one_le_left hk (by tfast)))
    (fun _ => (red_eq _).symm)

variable [PadPop] [PadPopBounds]

lemma localized (s : Set 𝓡) (hs : JetThick (z ⁻¹' s) ySlab.cap)
    {f : Duo Qpkt} {k : ℝ} (hf : DO f (z ⁻¹' s) k) (hk : 0 ≤ k) :
    DO (fun w => press (f w)) (z ⁻¹' s) k := by
  have h := vert_collect.dWOver_local (S := z ⁻¹' s) hf
    (fun _ _ _ e => by simp only [mem_preimage, e, imp_self])
  apply (scal (-shadeCoeff) (reduced hs hk h)).le
  rw [norm_neg, ← mul_assoc]
  exact mul_le_of_le_one_left hk (by tfast)

omit [PadPop] [PadPopBounds] [Challenge] in
lemma outer {c : ℝ} (hc : ‖K‖⁻¹ ≤ c) :
    JetThick (z ⁻¹' {u | c < ‖u‖}) ySlab.cap := by
  intro x hx v hv t ht
  change c < ‖z x‖ at hx
  change c < ‖z (x + t • v)‖
  have h : ‖t • z v‖ < ‖z x‖ := by
    rw [norm_smul]
    calc
      _ ≤ ‖z v‖ := mul_le_of_le_one_left (norm_nonneg _) ht.le
      _ < _ := ((Panel.z_cap hv).trans hc).trans_lt hx
  rw [map_add, map_smul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne']
  exact hx.trans_le (le_max_left ..)

variable {f : Duo Qpkt} {k : ℝ}

lemma press_all (hf : DO f univ k) : DO (fun w => press (f w)) univ k :=
  localized univ (fun _ _ _ _ _ _ => trivial) hf hf.nonneg

lemma exterior {c : ℝ} (hc : ‖K‖⁻¹ ≤ c)
    (hf : DO f {x | c < ‖z x‖} k) (hk : 0 ≤ k) :
    DO (fun w => press (f w)) {x | c < ‖z x‖} k :=
  localized _ (outer hc) hf hk

end

/-! ## Ideal elastic pressure tails (independent of actual returns) -/

section
variable [Scale] [Challenge]

public abbrev elastic (s : Duo Scene) : Duo Ypk := fun w => (s w).engine.elastic

/-- The elastic pressure of a scene matches a load `L` with good tails. -/
structure Match [PadPop] (s : Duo Scene) (L : Duo Qpkt) : Prop where
  formula : elastic s = fun w => press (L w)
  good (w) : Good w.width (elastic s w)
  size : DO L univ (Real.exp 100)
  face : DO L rim (hrad (-0.002))
  mid : DO L Mid (hrad (-0.1))
  far : DO L Far (prad (-0.03))

wvariable SceneEngineLaw ElasticDrive.SolvedLaw
  FullFormula ModelTail PairedLaw ElasticDrive.FullBounds
omit [Params]

lemma estimate {s} (h : SceneRule.test s) :
    Match s (model (spinRow (fun w => (s w).engine.rows))) := by
  have hf := SceneEngineLaw.full h
  have hs := ElasticDrive.SolvedLaw.solved hf
  have hn := FullFormula.ample_of (ElasticDrive.nearbyRows.sub_elasticDomain hs.near_rows)
  exact {
    formula := hs.elastic.trans (funext (FullFormula.elastic _))
    good := (ElasticDrive.FullBounds.bounds hf).elastic.fits.good
    size := (PairedLaw.full hn).load
    face := ModelTail.face _ hn
    mid := ModelTail.mid _ hn
    far := ModelTail.far _ hn }

/-- Tails of elastic pressure. -/
public lemma tail [PadPopBounds] {s} (h : SceneRule.test s) :
    DO (elastic s) Mid (hrad (-0.1)) ∧ DO (elastic s) Far (prad (-0.03)) := by
  have m := estimate h
  rw [m.formula]
  exact ⟨exterior (by tfast) m.mid (by tfast), exterior (by tfast) m.far (by tfast)⟩

end

/-!
## Return of the spin padding

Paper II A12. Compare load to the idealized elastic response, in the
singular pressure formula. The ratio correction is charged by splitting
off a narrow strip at the singular face. Also estimate both terms
directly on the exterior (where the load is small).
-/

section
variable [Scale] [Challenge]

lemma outside {Y : Duo Qpkt} {r : Duo Run} (h : Sharp.Summary Y r)
    {k : ℝ} (hk : 0 < k) (h' : k ≤ ‖emissionTimescale‖ * ‖P‖) :
    DO (Sharp.load Y r) {x | k < ‖Frame.z x‖} (Real.exp 60 / k) := by
  apply DWOver.cover
  intro x hx
  let z := Frame.z x
  have hl : k ≤ Sharp.span z :=
    (le_min h' (show k < ‖z‖ from hx).le).trans (le_max_right ..)
  exact ⟨ZPatch z, mem_zPatch_self x,
    (h.load z).le (div_le_div_of_nonneg_left (by tfast) hk hl)⟩

variable [PadPop] {L : Duo Qpkt}

/-- Ratio-corrected actual load minus ideal load. -/
def residue (L f : Duo Qpkt) :=
  fun w => ratio * f w - L w

variable [Layout] [KPop] [DPop] [LayoutPkt] [LayoutPktLaw] [PadPopBounds]

lemma missing_error {s} (h : Match s L) :
    DO (fun w => liftQ missing * L w) univ (hrad (-0.0015)) := by
  apply DWOver.cover
  intro x _
  by_cases hx : x ∈ rim
  · exact ⟨_, hx, ((missing_do.restrict (subset_univ _)).cmul h.face).le (by tfast)⟩
  · exact ⟨rimᶜ, hx, (missing_outer.cmul (h.size.restrict (subset_univ _))).le (by tfast)⟩

lemma global {s} (h : Match s L) {f} (hf : DO (f - L) univ (hrad (-0.002))) :
    DO (residue L f) univ (hrad (-0.0015)) := by
  apply charge (ratio_do.cmul hf) (missing_error h).neg (by tfast)
  intro w
  rw [residue, Pi.mul_apply, Pi.sub_apply, mul_sub, Pi.neg_apply, ratio,
    sub_mul 1 _ (L w), one_mul]
  abel

lemma price_exterior {c k : ℝ} (hc : ‖K‖⁻¹ ≤ c) (hc' : c ≤ ‖emissionTimescale‖ * ‖P‖)
    (hL : DO L {x | c < ‖Frame.z x‖} k)
    {Y r} (hs : Sharp.Summary Y r) :
    DO (fun w => press (residue L (Sharp.load Y r) w)) {x | c < ‖Frame.z x‖}
      (max (Real.exp 60 / c) k) := by
  have cpos : 0 < c := lt_of_lt_of_le (by tfast) hc
  apply exterior hc _ (le_max_of_le_left (div_nonneg (Real.exp_pos _).le cpos.le))
  exact (((ratio_do.restrict (subset_univ _)).cmul (outside hs cpos hc')).le (one_mul _).le).csub hL

/-- Decompose the error in reduced pressure into:
the actual return error vs the actual model, and `press` on the residue. -/
lemma split_eq (f : Duo Qpkt) {s} (h : Match s L) (a : Ypk) (w) :
    priY (a + red (intQ (((P ^ 2) • popQ .spin .pad) * f w))) + press (residue L f w) =
      priY a - (s w).engine.elastic := by
  change _ = _ - elastic s w
  rw [h.formula, residue, press_sub, price, map_add]
  abel

lemma spin [AxisymmetricTransport] [Spool] [Applied] (p : Post) (h : Match p.scene L)
    (ht : Thin (returnMom .spin .pad p)) (hr : Applied.Return .spin p)
    (good : ∀ w : World, Mom.Good w.width (returnMom .spin .pad p w))
    (hs : Sharp.Summary (Applied.area .spin p) (run .spin p))
    (hf : DO (load .spin p - L) univ (hrad (-0.002))) :
    SpinReturn p.scene (returnMom .spin .pad p) := by
  have e := vert_priY.dWOver hr.g
  have eq := fun w => split_eq (load .spin p) h (returnMom .spin .pad p w).g w
  exact {
    toThin := ht
    g := {
      fits :=
        ⟨charge e (press_all (global h hf)) (by tfast) eq,
         fun w => (vert_priY.good (good w).g).sub (h.good w)⟩
      mid := charge (e.restrict (subset_univ _))
        (price_exterior (by tfast) (by tfast) h.mid hs) (by tfast) eq
      far := charge (e.restrict (subset_univ _))
        (price_exterior (by tfast) (by tfast) h.far hs) (by tfast) eq } }

end

public lemma buildSpin :
    WStep (SceneEngineLaw ElasticDrive.SolvedLaw FullFormula
      ModelTail PairedLaw ElasticDrive.FullBounds
      LayoutPktLaw PadPopBounds ThinLaw Applied.ReturnLaw
      Applied.InputLaw Spool.ReturnGood Applied.CompareLaw) (: SpinLaw) := by
  filter_upwards
  intros
  constructor
  intro p h
  exact spin p (estimate h.1) (ThinLaw.spin p h) (Applied.ReturnLaw.spin p h)
    (Spool.ReturnGood.good _ _ h)
    (Sharp.Admissible.summary (Applied.InputLaw.spin p h)) (Applied.CompareLaw.compare p h)

end HarmonicTransfer.Wall.FastReturn

end

end OAI.MathematicalPhysics.NavierStokes
