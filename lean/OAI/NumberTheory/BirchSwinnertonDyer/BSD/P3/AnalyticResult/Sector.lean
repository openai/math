module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.PV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Coat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Costs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Settle.Settle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Constant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SpecScalar

/-! # Sector bounds: specification proofs -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult

open _root_.CategoryTheory CategoryTheory Filter MeasureTheory Set
open scoped ENNReal Topology

open BSDSpec Ports.Appendix Ports.Disk Exact
open P4.Spec Vol Det _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Potential Jensen.Wedge

variable {α ρ : ℝ}

private lemma shape (h : Wedge.Shape α ρ) : Shape α ρ :=
  ⟨h.half,h.pos,h.lt,h.angle⟩

public def sectorConstants : SectorConstants where
  wedge h := ⟨(shape h).c, (shape h).C, (shape h).cp, (shape h).Cp, (shape h).powerC⟩
  propagation := Curve.diskC
  pos := Curve.diskCp

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} {q : B.Privacy}
  {I : Type} {X : I → Ban ℂ P} {a : ∀ i, Entry (B := gBoard q ℂ) (X i) (X i)}

private def pivots (a : ∀ i, Entry (B := gBoard q ℂ) (X i) (X i)) (i : I) :
    ℂ → (X i ⟶ X i) := (a i).plusId.val

private lemma cancel (i : I) (z : ℂ) : pivots a i z - 𝟙 _ = (a i).val z :=
  add_sub_cancel_right _ _

private lemma curve (ha : ∀ i, Expanded (a i) univ) : Curve (pivots a) := by
  choose f hf hw using fun i => recover (U := ⊤) (ha i)
  let p i := f i + 𝟙 _
  have e : pivots a = fun i z => (PV.atPt z).map (p i) := by
    funext i z
    exact ((hw i).plus.eval z trivial).symm
  rw [e]
  exact PV.Settle.curve (p := p) (by simpa [p] using hf)

private lemma weight_eq (z : ℂ) : Wedge.weight a z = weight (pivots a) z := by
  rw [Wedge.weight,weight]
  refine tsum_congr fun i => ?_
  rw [cancel]
  rfl

private lemma avg_eq (ρ H : ℝ) :
    Wedge.avg a ρ H = avg (pivots a) 0 ρ H := by
  rw [Jensen.Wedge.avg, zero_add]
  rfl

section sector

variable [Countable I] {g : ℝ → ℝ≥0∞}

variable (ha : Wedge.Sector a α g)
include ha

omit [Countable I] in
private lemma dec (z : ℂ) (hz : 0 < ‖z‖) (ht : |z.arg| < Real.pi / (2*α)) :
    weight (pivots a) (0+z) ≤ g ‖z‖ := by
  rw [zero_add, ← weight_eq]
  exact ha.bound z hz ht

private lemma estimates (h : Wedge.Shape α ρ) :
    Wedge.Estimates a sectorConstants α g
      (fun i => riesz (logd (pivots a) i)) ρ h := by
  have hf := curve ha.expanded
  constructor
  · intro H hH
    rw [avg_eq]
    have hp := mul_pos (shape h).cp hH
    exact (shape h).estimate hf hH ha.measurable
      (ha.decreasing.mono (fun _ hz => hp.trans_le hz))
      (fun z hz => dec ha z (hp.trans_le hz))
  · simp_rw [avg_eq]
    exact (shape h).decay hf ha.measurable ha.decreasing ha.integrable (dec ha)
  · intro H s M hH hs hM hd
    rw [avg_eq]
    have hp := mul_pos (shape h).cp hH
    exact (shape h).power_bound hf hH hs hM
      (fun z hz ht => (dec ha z (hp.trans_le hz) ht).trans (hd _ hz))
  · intro H hH
    rw [avg_eq]
    simp_rw [weight_eq]
    refine hf.disk 0 ⟨h.pos,h.lt⟩ hH (fun z hz => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact le_iSup₂_of_le z hz le_rfl

open Jensen.Scalar

private lemma output : ∃ μ, Wedge.Output a sectorConstants α g μ := by
  have hf := curve ha.expanded
  obtain ⟨m,hg⟩ := ha.growth
  simp_rw [weight_eq] at hg
  obtain ⟨b,hb⟩ := hf.pos_growth ⟨(2 + Growth.id)^m, fun z => by simpa using hg z⟩
  have good := good_of_growth hf.sub hb
  have hex : ∃ z, total (logd (pivots a)) z < ∞ :=
    hf.point ha.half ha.measurable ha.decreasing ha.integrable (dec ha)
  refine ⟨_, fun i z => (perturbs_iff q).mpr (hf.pivot i z), ?_, ?_, ?_, hf.meas,
    fun _ => good.total_integral hex, ?_, ?_, fun _ => estimates ha, ?_⟩
  · intro i
    exact (Local.riesz_spec isOpen_univ).mpr
      ((hf.sub i).riesz_univ (hex.imp fun _ hz => (finite_each hz i).2))
  · refine (Local.copolar_spec isOpen_univ _).mpr
      ⟨_, (good.subharmonic.riesz_univ (hex.imp fun _ => extended_ne_bot.mpr)).toProper,
        fun _ _ => extended_ne_bot.mp⟩
  · intro s
    have h := good.restrict (· ∈ s)
    exact ⟨_, subharmonic_iff.mpr h.subharmonic, fun z => h.hasSum z⟩
  · obtain ⟨p,hp⟩ := integral_growth hf.sub hb hex
    obtain ⟨n,hn⟩ := p.power
    exact ⟨n, fun r hr => (hp r hr).trans (ENNReal.ofReal_le_ofReal (hn r hr))⟩
  · obtain ⟨p,hp⟩ := mass_growth hf.sub hb hex
    obtain ⟨n,hn⟩ := p.power
    exact ⟨n, fun r hr => (hp r hr).trans (ENNReal.ofReal_le_ofReal (hn r hr))⟩
  · intro s z hz
    exact PV.Settle.diag_iso (f := fun i : s => pivots a i z)
      (fun i => hf.pivot i z)
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt
        ((hg z).trans_lt ENNReal.ofReal_lt_top))
      ((total_restrict_le (· ∈ s) z).trans_lt hz)

end sector

section

variable {Y : Ban ℂ P} (a b : Entry (B := gBoard q ℂ) Y Y)

private lemma coordinate [∀ z, IsIso (a.plusId.val z)]
    (ha : Expanded a univ) (hb : Expanded b univ)
    (e : ∀ z, b.plusId.val z = inv (a.plusId.val z)) :
    Ports.Appendix.Entire.Rule a := by
  let f : ℂ → (Y ⟶ Y) := a.plusId.val
  have hi (z) : IsIso (f z) := ‹∀ z, IsIso _› z
  have hf := curve (a := fun _ : Unit => a) (fun _ => ha)
  have hp : ∀ z, Pivot (f z) := hf.pivot ()
  have hs : Subharmonic (fun z => D (f z)) := hf.sub ()
  have hg : Subharmonic (fun z => D (inv (f z))) := by
    simp_rw [show ∀ z, inv (f z) = b.plusId.val z from fun z => (e z).symm]
    exact (curve (a := fun _ : Unit => b) (fun _ => hb)).sub ()
  have hc (z : ℂ) : f z - 𝟙 _ = a.val z := add_sub_cancel_right _ _
  refine ⟨fun z => (perturbs_iff q).mpr (hp z), fun C hC h => ?_, fun h => ?_, ?_⟩
  · exact D_affine_growth (f := f) hp hs hg hC (by simp_rw [hc]; exact h)
  · exact D_sublinear (f := f) hp hs hg (by simp_rw [hc]; exact h)
  · intro n h ε hε
    have := omega_sublinear (f := f) ((2 + Growth.id)^n) (by
      intro z t ht
      have hl : 0 ≤ Real.log (1+‖z‖) := Real.log_nonneg (by simp)
      simpa [hc,ell,add_nonneg hl ht] using h z t ht) ε hε
    simp_rw [hc] at this
    exact this

end

open WaterProof

public theorem sectorRules (q : B.Privacy) : SectorRules (spray q) sectorConstants where
  output a _ _ := output
  entire a b _ := coordinate a b
  disk F fm ga gb gc gk := by
    refine ⟨?_,endpoints_of_area q F fm ga gb gc gk⟩
    intro j d _ pos
    obtain ⟨m,hm⟩ := gk.bound d pos
    refine ⟨_,Iso.refl _, ⟨2^m,m,?_,by positivity,?_⟩,?_⟩
    · exact ocost_id _ le_rfl
    · intro t ht
      simp only [Iso.refl_hom, Category.id_comp]
      have term_le {f : ℤ → ℝ≥0∞} {c} (h : (∑' i, f i) ≤ c) : f j ≤ c :=
        (ENNReal.le_tsum j).trans h
      refine (term_le (hm t ht)).trans ?_
      rw [← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) _)
    · intro z hz
      simpa using gk.expands j d pos z hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
