module

public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.FocusAPI.RenewalFocusAPI
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Narrow profiles

Take a spectral cutoff for one point and then scale it down. The quadratic
scaling of energy makes cost small relative to mass.
-/

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable {f : Profile G}

namespace Prices

public theorem energy_smul (p : l.Prices m) (c : ℝ≥0) (f : Profile G) :
    l.energy (c • f).signal = (c : ℝ≥0∞)^2 * l.energy f.signal := by
  rw [Profile.signal_smul]
  exact p.spectral.smul f.signal.isSignal f.signal.nonneg c

public theorem regularLSC_smul (p : l.Prices m) (hf : l.RegularLSC f) (c : ℝ≥0) :
    l.RegularLSC (c • f) := by
  refine ⟨?_, ?_⟩
  · rw [← p.energy_ne_top, p.energy_smul]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ((p.energy_ne_top _).mpr hf.1)
  · have hc : Continuous ((c : ℝ) * ·) := by fun_prop
    exact hc.comp_lowerSemicontinuous hf.2 (fun _ _ hx => mul_le_mul_of_nonneg_left hx c.coe_nonneg)

public theorem cost_smul (p : l.Prices m) (hf : l.RegularLSC f) (c : ℝ≥0) :
    l.slotCost (c • f) = (c : ℝ)^2 * l.slotCost f := by
  rw [p.cost (p.regularLSC_smul hf c).eligible, p.cost hf.eligible,
    p.energy_smul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]

end Prices

open TimeGroup Multiplicative

private theorem mass_pos {z} (hf : LowerSemicontinuous f.toFun) (pos : 0 < f z) :
    0 < f.mass := by
  have nz : {x | f x ≠ 0} ∈ 𝓝 z :=
    mem_of_superset ((hf.isOpen_preimage _).mem_nhds pos) (fun _ hx => ne_of_gt hx)
  refine lt_of_le_of_ne f.mass_nonneg (Ne.symm fun e => ?_)
  exact ((kappa G).measure_pos_of_mem_nhds nz).ne' (f.mass_eq_zero_iff.mp e)

private theorem narrow_start (p : l.Prices m) (hL : 0 < L)
    {z} {V} (hv : V ∈ 𝓝 (z : TimeGroup G)) :
    ∃ (B : Box L) (f : Profile G), l.RegularLSC f ∧ f ≤ B.profile ∧
      0 < f.mass ∧ Function.support f.toFun ⊆ V := by
  let J : FBand L := ⟨z.1.toAdd - L/2, z.1.toAdd + L/2,
    by linarith only [hL], by linarith⟩
  have hz : z.1.toAdd ∈ J.interior := by
    constructor <;> dsimp [J] <;> linarith only [hL]
  let U := interior V ∩ (fun x : TimeGroup G => x.1.toAdd) ⁻¹' J.interior
  obtain ⟨g,cont,_,cs,supp,atZ,nn,_,fin⟩ := p.spectral.cutoff {z} U isCompact_singleton
    (isOpen_interior.inter (isOpen_Ioo.preimage (by fun_prop)))
    (singleton_subset_iff.mpr ⟨mem_interior_iff_mem_nhds.mpr hv,hz⟩)
  have one : g z = 1 := by
    rw [nhdsSet_singleton] at atZ
    exact atZ.self_of_nhds
  let s : Profile G := ⟨g,IsSignal.of_continuous cont cs,nn⟩
  let f := s.profile
  have reg : l.Regular f := by
    rw [← p.energy_ne_top, Profile.signal_profile]
    exact fin
  have cf : Continuous f.toFun :=
    Continuous.mul (by fun_prop) cont
  have pos : 0 < f z := mul_pos (Real.exp_pos _) (show 0 < g z by rw [one]; exact one_pos)
  have su : Function.support f.toFun ⊆ U := by
    rw [Profile.support_profile]
    exact (subset_tsupport g).trans supp
  obtain ⟨C,hC⟩ := f.isSignal.bdd
  let B : Box L := ⟨J, max C 1, lt_max_of_lt_right one_pos⟩
  refine ⟨B, f, ⟨reg, cf.lowerSemicontinuous⟩, ?_,
    mass_pos cf.lowerSemicontinuous pos, fun x hx => interior_subset (su hx).1⟩
  intro x
  by_cases hx : f x = 0
  · rw [hx]
    exact Profile.nonneg _ x
  have t : x.1.toAdd ∈ J.interior := (su hx).2
  rw [B.profile_apply, ite_eq_left (show x.1.toAdd ∈ B.band.region from ⟨t.1,t.2.le⟩)]
  exact (Real.le_norm_self _).trans ((hC x).trans (le_max_left ..))

public theorem Prices.narrow_thin (p : l.Prices m) (hL : 0 < L)
    {z} {V} (hv : V ∈ 𝓝 (z : TimeGroup G)) {ε : ℝ} (he : 0 < ε) :
    ∃ g, l.RegularLSC g ∧ l.SlotOK 0 g ∧ 0 < g.mass ∧ g.mass < ε ∧
      Function.support g.toFun ⊆ V ∧ l.slotCost g ≤ ε * g.mass ∧ (∀ x, g x < ε) := by
  obtain ⟨B,f,hf,fit,pos,supp⟩ := narrow_start p hL hv
  have small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] (0:ℝ), x * a < b :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const a)).eventually
      (gt_mem_nhds (by rwa [zero_mul]))
  obtain ⟨C,hC⟩ := f.isSignal.bdd
  obtain ⟨x,thin,mass,cost,hx,x1⟩ := ((small C he).and ((small f.mass he).and ((small (l.slotCost f)
    (mul_pos he pos)).and (Ioc_mem_nhdsGT one_pos)))).exists
  let c : ℝ≥0 := ⟨x,hx.le⟩
  have reg := p.regularLSC_smul hf c
  refine ⟨c • f,reg, p.slotOK_iff.mpr ⟨reg.eligible,.inr ⟨B,?_⟩⟩,?_⟩
  · intro z
    exact (mul_le_of_le_one_left (f.nonneg z) x1).trans (fit z)
  rw [Profile.mass_smul, p.cost_smul hf]
  refine ⟨mul_pos hx pos, mass, ?_, ?_, ?_⟩
  · intro y hy
    exact supp (right_ne_zero_of_mul (show x * f y ≠ 0 from hy))
  · change x^2 * _ ≤ ε * (x * _)
    rw [sq,mul_assoc, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left cost.le hx.le
  · exact fun y => lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hC y)) hx.le) thin

public theorem Prices.narrow (p : l.Prices m) (hL : 0 < L)
    {z} {V} (hv : V ∈ 𝓝 (z : TimeGroup G)) {ε : ℝ} (he : 0 < ε) :
    ∃ g, l.RegularLSC g ∧ l.SlotOK 0 g ∧ 0 < g.mass ∧ g.mass < ε ∧
      Function.support g.toFun ⊆ V ∧ l.slotCost g ≤ ε * g.mass := by
  obtain ⟨g,h,i,j,k,s,c,_⟩ := p.narrow_thin hL hv he
  exact ⟨g,h,i,j,k,s,c⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem FocusAPI.of_prices [SetupPricesAPI] : FocusAPI where
  narrow h := h.prices.narrow h.tape.pos

end OAI.NumberTheory.Langlands.FundamentalCurve
