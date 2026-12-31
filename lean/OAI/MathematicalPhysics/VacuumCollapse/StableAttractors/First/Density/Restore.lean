module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Gas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Horizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Rays
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.DensitySimilarity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvGronwall

/-!
# Radial evolution and constraint restoration

Combine the two parametrices and prove `Ctx.evolve`.
Then restore constraints by divergence, and the global
solution by cap stress: `Ctx.respond`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Accelerate FastCLM
open Switchboard
open SmoothStep

open Set Filter Topology Function Red

/-! ## Radial evolution

The wave from the metric parametrix gives an admissible pulse (`wave_pulse`):
on the short band see `wave_est` for the first jet control.
So the gas parametrix applies; together they yield the shrinking-interval
criterion (`reach`). -/

namespace Ctx
variable (s : Ctx) {c : Color}

section
variable {l : ℋ ℝ} {z : ℝ}

theorem field_pd {H : ℝ → c.Panel} (hH : Reg 1 H) {x : X 4} (hx : x.tail ≠ 0) (v) (j) :
    pd j (s.wave H v) x =
      (pd j s.waveOp x (H (s.p.yCoord x)) +
        pd j s.p.yCoord x • s.waveOp x (deriv H (s.p.yCoord x))) v := by
  have r := (s.waveOp_reg c hx).lower (s.low 1 30)
  have a := (s.yReg hx).lower (s.low 1 30)
  have k : CAt 1 (fun x => H (s.p.yCoord x)) x := hH.at'.chain a
  rw [funext (s.wave_apply H v),
    pd_const_eval j (CAt.diff1 (r.clm_apply k)),
    pd_profile (g := H) j r.diff1 (hH.diff' le_rfl) a.diff1]

variable {H : ℋ (ℝ → c.Panel)} (hs : Short l z) (hH : WaveSeq l z H)

include hH in
theorem wave_ok : Ev (c.IsField (s.k 8) (s.wave H) ∧ ∃ a > l, s.Quiet a (s.wave H)) := by
  evt [hH.reg] with k
  obtain ⟨a, ha, r⟩ := k.2.2
  exact ⟨s.wave_reg (s.le 8 30) (k.1.lower le_top) k.2.1, a, ha, s.wave_quiet r⟩

include hs hH

theorem wave_est {x : ℋ (X 4)} {x₀} (hx : x₀ ≠ 0) (cx : Cv x x₀)
    (hb : Ev (x ∈ s.band l z)) (v) :
    Tiny (s.wave H v x) ∧ Bound (air (s.wave H v) x) := by
  obtain ⟨t, n, _⟩ := s.band_limit hs hx cx hb
  have ev := cx.ev (ev_tail t)
  have r := s.waveOp_reg c t
  have b : Bound (s.waveOp (c := c) x) := .of_cv (cx.post r.continuousAt)
  have sm := hH.tiny _ n
  have w : Tiny (s.wave H v x) := ((b.apTiny sm).ap (.const v) :)
  refine ⟨w, w.bound.pair (Bound.pi (fun j => ?_))⟩
  have d : Bound (pd j (s.waveOp (c := c)) x) :=
    .of_cv (cx.post (r.pd j (l := 0) (s.low 1 30)).continuousAt)
  have y : Bound (pd j s.p.yCoord x) :=
    .of_cv (cx.post ((s.yReg t).pd j (l := 0) (s.low 1 30)).continuousAt)
  refine (((d.ap sm.bound).add (y.smul (b.ap (hH.bnd _ n)))).ap (.const v)).congr ?_
  evt [ev, hH.reg] with ev k
  exact (s.field_pd (k.1.lower le_top) ev v j).symm

theorem wave_pulse : s.Pulse l z (s.wave H) := by
  refine ⟨s.wave_ok hH, fun u hu hb => ?_⟩
  obtain ⟨u₀, h₀, cu⟩ := exists_cv_mem (unit_compact _) hu
  have k := unit_live h₀
  have d := cu.post (s.recept_cont k)
  have w (v) := (s.wave_est hs hH k.1 (cu.post continuousAt_fst) hb v).2
  have e (v : c.V) :
      Ev (s.recept u (air (s.wave H v) u.1) = lit 4 (s.adv (s.wave H)) u v) := by
    evt [hu, s.wave_ok hH] with hu ok
    rw [lit_unit hu.2]
    exact (s.adv_eq ok.1 (unit_live hu) v).symm
  refine ⟨bound_clm (fun v => ((Bound.of_cv d).ap (w v)).congr (e v)), fun t => ?_⟩
  have z0 := tendsto_nhds_unique (cu.post (s.brightness_reg k).continuousAt) t.cv
  rw [s.recept_dark s.b_nonneg z0] at d
  exact tiny_clm fun v => (Tiny.ap d (w v)).congr (e v)

end

theorem out_eq {a r} {h : c.Field} {f u} (p : s.Ready a r h f u) (y) :
    s.out h f y = s.panel (s.einLin h) y - s.panel (s.matter h f) y :=
  s.panel_sub (s.einLin_reg p.metric) (s.matter_reg p.metric p.gas p.rotates) _

theorem reach (a) : (s.budget c).Reach a s.p.d := by
  refine Budget.criterion _ ?_ a
  intro z hz l hs g hg bg r hr
  obtain ⟨H, hH, e⟩ := s.approxEin hz hs hg bg
  obtain ⟨f, u, p, t⟩ := s.fill hz hs (s.wave_pulse hs hH) hr
  refine ⟨s.out (s.wave H) f, p.mono fun k => ⟨_, _, _, k, rfl⟩, fun y hy => ?_⟩
  -- The matter term in the panel error is negligible on our interval.
  have cy := hs.limit hy
  have cx := cy.post s.sampleReg.continuous.continuousAt
  have hx := s.sample_ne z
  have hb := Ev.mono hy (fun k => s.band_sample.mpr k)
  have m := p.mono fun k => s.matter_reg k.metric k.gas k.rotates
  have err := s.panel_tiny m cy
    (s.matter_tiny hx cx (fun v => (s.wave_est hs hH hx cx hb v).1)
      (fun q => t (s.sample y, q) (hb.mono fun k => k.1)))
  apply ((e y hy).sub err).congr
  evt [p]
  rw [s.out_eq p]
  abel

/-- Radial evolution: approximate arbitrary Early continuous target panels
in sup norm through the final horizon, with arbitrarily small transport
error globally. -/
public theorem evolve {a} {g : ℝ → c.Panel}
    (hg : Continuous g) (eg : Early a g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ h f u, s.Ready a ε h f u ∧
      ∀ y ≤ s.p.d, ‖s.out h f y - g y‖ ≤ ε := by
  obtain ⟨_, ⟨h, f, u, p, rfl⟩, e⟩ := s.reach a hg eg he he
  exact ⟨h, f, u, p, fun y hy => by rw [norm_sub_rev]; exact e y hy⟩

end Ctx

/-! ## Divergence in profile variables

Here we study C (the flat part, i.e. without zero-order terms).
The only y derivative is of the normal row, with invertible
coefficient. The remaining terms are bounded linear on the profile.

We prove this directly via a pole neighborhood. Write

    f(x) = M(x) [F(y)]

for the stress profile F, with reconstruction operator M from
`cart`. Then

    ∂ⱼf(x) = (∂ⱼM)(x) [F(y)] + (∂ⱼy) M(x) [F'(y)].

M(x) at the sample equals fromStress. We exploit rotation
equivariance later to get off-sample estimates.
-/

namespace Ctx
open Mat
variable (s : Ctx) {c : Color}

def M (x : X 4) : c.Prof →L[ℝ] c.Prof :=
  (s.cart x).comp (s.fromStress (s.p.yCoord x))

theorem M_reg (c : Color) (y : ℝ) :
    CAt (s.k 30) (s.M (c := c)) (s.sample y) :=
  (s.cart_reg c (s.sample_tail y)).clm_comp
    ((s.fromStressReg c).at'.chain (s.yReg (s.sample_tail y)))

theorem M_val (c : Color) (y : ℝ) : s.M (c := c) (s.sample y) = s.fromStress y := by
  apply ContinuousLinearMap.ext; intro F
  rw [M, y_sample, ContinuousLinearMap.comp_apply, s.cart_sample]

variable {y : ℝ} {Q : ℝ → c.Prof} {f : Met} {v : c.V}

theorem stress_sample (Q : ℝ → c.Prof) (y) (v) :
    s.stress Q v (s.sample y) = s.fromStress y (Q y) v := by
  rw [stress, reconstruct, s.cart_sample, y_sample]

theorem pd_sample (hf : CAt 1 f (s.sample y)) (hQ : Reg 1 Q)
    (he : ∀ x : X 4, x.tail ≠ 0 → x ∈ s.past y → f x = s.stress Q v x) (j) :
    pd j f (s.sample y) =
      pd j s.M (s.sample y) (Q y) v +
      (s.basis y).inv 1 j • s.fromStress y (deriv Q y) v := by
  have hM := (s.M_reg c y).lower (s.low 1 30)
  have a := (s.yReg (s.sample_tail y)).lower (s.low 1 30)
  have h := hQ.at'.chain a
  have k : CAt 1 (fun x => s.M x (Q (s.p.yCoord x))) (s.sample y) :=
    hM.clm_apply h
  have e := s.pastPd ((s.past_sample _).mpr le_rfl) hf
    (k.clm_apply (contDiffAt_const (c := v))) (by
      filter_upwards [ev_tail (s.sample_tail y)] with x hx hx'
      exact he x hx (s.earlier_past hx')) j
  rw [e, pd_const_eval j k.diff1,
    pd_profile (g := Q) j hM.diff1 (hQ.diff' le_rfl) a.diff1,
    y_sample, y_pd, M_val, add_apply, smul_apply]

/-- Rows or other colored vectors. -/
abbrev Rows (c : Color) := c.V →L[ℝ] X 4

/-- The zeroth order term of C in profile variables. -/
def cLow (y : ℝ) : c.Prof →L[ℝ] Rows c :=
  let pick (j : Fin 4) : Mat 4 →L[ℝ] X 4 := .proj j
  len (s.sample y) • ∑ j, (c.post (pick j)).comp (pd j s.M (s.sample y))

theorem cLow_reg (c : Color) : Reg (s.k 29) (s.cLow (c := c)) :=
  (s.lenSampleReg.lower (s.le 29 30)).smul (ContDiff.sum fun j _ =>
    contDiff_const.clm_comp (reg_of fun y =>
      ((s.M_reg c y).pd j le_rfl).chain (s.sampleReg.at'.lower (s.le 29 30))))

theorem cLow_apply (y) (F : c.Prof) (v) (i) :
    s.cLow y F v i = len (s.sample y) *
      ∑ j, pd j s.M (s.sample y) F v j i := by
  simp only [cLow, smul_apply, Pi.smul_apply, smul_eq_mul, sum_apply,
    Finset.sum_apply]; rfl

def speed (y) := len (s.sample y) * (s.weight y)⁻¹

theorem speed_pos (y) : 0 < s.speed y :=
  mul_pos (s.sample_pos _) (inv_pos.mpr (s.weight_pos _))

theorem speedReg : Reg (s.k 30) s.speed :=
  s.lenSampleReg.mul (s.weight_reg.inv fun y => (s.weight_pos y).ne')

/-- Coefficient of the normal-row derivative in the sampled divergence. -/
def flux (y : ℝ) : Rows c →L[ℝ] Rows c :=
  c.post (s.speed y • (s.basis y).clm)

def unflux (y : ℝ) : Rows c →L[ℝ] Rows c :=
  c.post ((s.speed y)⁻¹ • (s.basis y).inv.clm)

theorem flux_apply (y) (W : Rows c) (v) :
    s.flux y W v = s.speed y • (s.basis y).mv (W v) := rfl

theorem unflux_flux (y) (W : Rows c) :
    s.unflux y (s.flux y W) = W := by
  apply ContinuousLinearMap.ext; intro v
  change (s.speed y)⁻¹ • (s.basis y).inv.mv (s.flux y W v) = _
  rw [flux_apply, mv_smul, inv_smul_smul₀ (s.speed_pos _).ne',
    ← mm_mv, inv_mm_self (s.basisNe _), one_mv]

theorem clmReg {k} {f : ℝ → Mat 4} (h : Reg k f) : Reg k (fun y => (f y).clm) :=
  regL fun v => reg_of fun _ => h.at'.mv (CAt.const v)

theorem fluxReg (c : Color) : Reg (s.k 30) (s.flux (c := c)) :=
  c.post_reg (s.speedReg.smul (clmReg s.basisReg))

theorem unfluxReg (c : Color) : Reg (s.k 30) (s.unflux (c := c)) :=
  c.post_reg ((s.speedReg.inv fun _ => (s.speed_pos _).ne').smul (clmReg s.ibasisReg))

def rowOp (c : Color) := c.post row

theorem flux_contraction (y) (F : c.Prof) (v) (i) :
    len (s.sample y) * (∑ j, (s.basis y).inv 1 j * s.fromStress y F v j i)
      = s.flux y (rowOp c F) v i := by
  rw [← mm_apply, fromStress, pullPro_apply, mm_smul, pull, tp_tp, ← mm_assoc,
    inv_mm_self (s.basisNe _), one_mm, flux_apply, speed, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  congr 2
  rw [mm_apply, mv_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Sampled flat divergence of a stress given by a profile Q. It suffices that
the description hold up to and including y (and off the axis), because even
partial derivatives are determined from that side (`pd_sample`). -/
theorem C_sample (hf : CAt 1 f (s.sample y)) (hQ : Reg 1 Q)
    (he : ∀ x : X 4, x.tail ≠ 0 → x ∈ s.past y → f x = s.stress Q v x) :
    Red.C f (s.sample y) =
      s.cLow y (Q y) v +
      s.flux y (rowOp c (deriv Q y)) v := by
  funext i
  simp only [Red.C, s.pd_sample hf hQ he, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, mul_add, s.flux_contraction, s.cLow_apply]

end Ctx

/-! ## Lower order connection terms -/

section
open scoped Est TensRing
variable {g f : Met} {x : X 4}

/-- The zero-order terms in D. -/
@[expose] public def drift (g : Met) (x : X 4) : Mat 4 →L[ℝ] X 4 :=
  cl (fun m i => -(∑ j, 2 * (x j / len x) * m j i) +
    ∑ j, ∑ k, Γ g x i j k * m j k) (by
      intro m n a b; funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      tens_ring)

public theorem D_drift (g : Met) (hf : x ≠ 0 → CAt 1 f x) :
    D g f x = Red.C f x + drift g x (f x) := by
  funext i
  rw [Pi.add_apply, D_eq hf, drift, cl_apply, sub_eq_add_neg, add_assoc]

theorem drift_reg {k} (hx : x ≠ 0) (hg : MetricAt (k+1) g x) : CAt k (drift g) x := by
  have hl : CAt k len x := contDiffAt_len hx
  have hn := len_ne_zero.mpr hx
  have hΓ : CAt k (Γ g) x := hl.smul (christ_reg hg.reg hg.det)
  apply atL; intro m
  simp only [drift, cl_apply]
  est
  exact hn
end

namespace Ctx
variable (s : Ctx) {c : Color}

public theorem driftReg {x} (hx : x ≠ 0) : CAt (s.k 29) (drift s.g) x :=
  drift_reg hx (s.metric hx)

/-- dLow is to D as cLow is to C. -/
def dLow (y : ℝ) : c.Prof →L[ℝ] Rows c :=
  s.cLow y + (c.post (drift s.g (s.sample y))).comp (s.fromStress y)

theorem dLowReg (c : Color) : Reg (s.k 29) (s.dLow (c := c)) := by
  have hd : Reg (s.k 29) (drift s.g ∘ s.sample) := reg_of fun y =>
    (s.driftReg (s.sample_ne y)).comp y (s.sampleReg.lower (s.le ..)).at'
  exact (s.cLow_reg c).add ((c.post_reg hd).clm_comp
    ((s.fromStressReg c).lower (s.le ..)))

abbrev place (c : Color) := c.post placeRow

def rowDer (q : ℝ → c.Prof) (y : ℝ) : Rows c := rowOp c (deriv q y)

variable {f : c.Field} {y : ℝ}

theorem assemble_profile (f : c.Field) (y) :
    c.val (s.panel f y) + place c (rowOp c (s.profile f y)) = s.profile f y := by
  apply ContinuousLinearMap.ext; intro v
  rw [add_apply, s.panel_val]
  exact evol_row ((s.profile_stable f y).symm v)

/-- Sampled divergence of a color field, up to the final horizon. -/
theorem D_sample (hf : c.IsField 1 f) (hy : y ≤ s.p.d) (v) :
    D s.g (f v) (s.sample y) =
      (s.dLow y (s.profile f y) + s.flux y (rowDer (s.profile f) y)) v := by
  have e : ∀ x : X 4, x.tail ≠ 0 → x ∈ s.past y →
      f v x = s.stress (s.profile f) v x :=
    fun _ hx hd => (s.stress_profile hf hx (s.past_mono hy hd) rfl _).symm
  rw [D_drift _ (hf.reg v),
    s.C_sample (hf.reg v (s.sample_ne y)) (s.profile_reg hf (s.low 1 _)) e,
    e _ (s.sample_tail y) ((s.past_sample y).mpr le_rfl), stress_sample,
    add_right_comm]
  rfl

/-! ## Constraint propagation on [a, d] -/

structure Small (a b : ℝ) (q : ℋ (ℝ → c.Prof)) : Prop where
  val : TinyOn a b q
  der : TinyOn a b (rowDer q)

variable {a : ℝ}

/-- Constraint propagation by divergence. -/
theorem constrained (f : ℋ c.Field)
    (hf : Ev (c.IsField 1 f ∧ s.Quiet a f))
    (hp : TinyOn a s.p.d (s.panel f))
    (hd : ∀ v, TinyOn a s.p.d (fun y => D s.g (f v) (s.sample y))) :
    Small a s.p.d (s.profile f) := by
  let u : ℋ (ℝ → Rows c) := fun y => rowOp c (s.profile f y)
  -- Low term acting on the y-row part alone; multiply through by unflux.
  let A := fun y => (s.unflux y).comp ((s.dLow y).comp (place c))
  have hA : Continuous A := (s.unfluxReg c).continuous.clm_comp
    ((s.dLowReg c).continuous.clm_comp continuous_const)
  have hi : Tiny (u a) := by
    apply Tiny.of_eq
    evt [hf]
    dsimp only [u]
    rw [hf.2.profile le_rfl, map_zero]
  have tr (t : ℋ ℝ) (ht : Near a s.p.d t) :
      Tiny (u t) ∧ Tiny (rowDer (s.profile f) t) := by
    refine cv_gronwall_linear (F := u) (f' := rowDer (s.profile f))
      ht hi (fun y => -(A y)) hA.neg (fun y hy => ?_)
    constructor
    · evt [hf]
      exact (rowOp c).hasFDerivAt.comp_hasDerivAt y
        ((s.profile_reg hf.1 (s.low 1 _)).diff' le_rfl).hasDerivAt
    have div : Tiny (s.dLow y (s.profile f y) + s.flux y (rowDer (s.profile f) y)) := by
      apply tiny_clm; intro v
      refine (hd v y hy).congr ?_
      evt [hf, hy]
      exact s.D_sample hf.1 hy.2 v
    -- Subtract the panel contribution.
    have b := Bound.of_mem isCompact_Icc hy
    have low := (b.post (s.dLowReg c).continuous).apTiny ((hp y hy).map c.val)
    refine ((b.post (s.unfluxReg c).continuous).apTiny (div.sub low)).congr ?_
    refine Ev.all ?_; intro
    rw [add_sub_right_comm, ← map_sub, map_add, s.unflux_flux,
      sub_eq_of_eq_add' (s.assemble_profile f y).symm,
      neg_apply, sub_neg_eq_add, add_comm]
    rfl
  refine ⟨fun y hy => ?_, fun y hy => (tr y hy).2⟩
  have val := (hp y hy).map c.val
  have rest := (tr y hy).1.map (place c)
  exact (val.add rest).congr (Ev.all (s.assemble_profile f y))

/-! ## Extending the error past the horizon

We can preserve smallness in value *and* y-row derivative; no bound needed for
higher derivatives. Smoothly reflect in y (using at most an arbitrarily
thin layer past the horizon; bounded first derivative). -/

variable {b d : ℝ}

/-- Tiny through d → tiny through a slightly larger threshold.
No uniformity in the width; mere continuity of each member suffices. -/
theorem pad {E : Type} [NormedAddCommGroup E] {f : ℋ (ℝ → E)}
    (h : TinyOn a d f) (hf : Ev (Continuous f ∧ Early a f)) :
    ∃ b : ℋ ℝ, Ev (d < b) ∧ ∀ y : ℋ ℝ, Ev (y ≤ b) → Tiny (f y) := by
  have past (y : ℋ ℝ) (hy : Ev (y ≤ d)) : Tiny (f y) := by
    by_cases lo : Ev (a ≤ y)
    · exact h y (lo.and hy)
    refine Tiny.of_eq ?_
    evt [hf, Ev.not_iff.mpr lo] with hf lo
    exact hf.2 y (le_of_not_ge lo)
  let r : ℋ ℝ := ‖f d‖ + smallSeq
  have t : Tiny r := (past d (.all le_rfl)).norm.add smallSeq_tiny
  have ex : Ev (∃ b > d, ∀ y ∈ Icc d b, ‖f y‖ ≤ r) := by
    evt [hf]
    have e : ∀ᶠ y in 𝓝 d, ‖f y‖ ≤ r :=
      hf.1.norm.continuousAt (ge_mem_nhds (lt_add_of_pos_right _ smallSeq_pos))
    exact mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds e)
  obtain ⟨b, hb⟩ := Ev.exists_iff.mp ex
  refine ⟨b, hb.mono And.left, fun y hy => ?_⟩
  by_cases lo : Ev (y ≤ d)
  · exact past y lo
  refine Tiny.of_le t ?_
  evt [hb, hy, Ev.not_iff.mpr lo] with hb hy lo
  exact hb.2 y ⟨le_of_not_ge lo, hy⟩

/-- Smooth approximate reflection at d (no change before d). -/
def fold (d b : ℝ) (y : ℝ) := y - 2 * prim d (step d b) y

theorem fold_reg : Reg ⊤ (fold d b) :=
  contDiff_id.sub (contDiff_const.mul (prim_reg d (step_contDiff ..)))

theorem fold_der (y) : deriv (fold d b) y ∈ Icc (-1) 1 := by
  have hc := (step_contDiff d b (n := ⊤)).continuous
  have e : HasDerivAt (fold d b) (1 - 2 * step d b y) y :=
    (hasDerivAt_id' y).sub ((prim_has d hc y).const_mul 2)
  rw [e.deriv]
  obtain ⟨lo, hi⟩ := step_mem d b y
  constructor <;> linarith only [lo, hi]

theorem fold_eq (h : d < b) {y} (hy : y ≤ d) : fold d b y = y := by
  have e : Early d (step d b) := fun _ => step_zero h
  simp [fold, e.prim le_rfl y hy]

theorem fold_le (h : d < b) (y) : fold d b y ≤ y := by
  rcases le_total y d with l | l
  · exact (fold_eq h l).le
  exact sub_le_self _ (mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg l (fun t _ => (step_mem ..).1)))

theorem fold_late (h : d < b) (y) : fold d b y ≤ 2 * b - y := by
  rcases le_total y b with l | l
  · linarith only [l, fold_le h y]
  have e : prim d (step d b) y - prim d (step d b) b = y - b := by
    have hc := (step_contDiff d b (n := ⊤)).continuous
    rw [prim, prim, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable ..)
      (hc.intervalIntegrable ..), intervalIntegral.integral_congr (g := fun _ => 1)]
    · simp
    · rw [uIcc_of_le l]
      exact fun _ ht => step_one h ht.1
  have k := fold_le h b
  rw [fold] at k ⊢
  linarith only [k, e]

theorem fold_max (h : d < b) (y) : fold d b y ≤ b := by
  linarith only [fold_le h y, fold_late h y]

/-- A stable profile of bounded support, ready for reconstruction. -/
structure Patch (a b : ℝ) (q : ℝ → c.Prof) : Prop where
  reg : Reg (s.k 6) q
  stable (y : ℝ) : c.Stable (q y)
  early : Early a q
  late : ∀ y, b ≤ y → q y = 0

theorem Small.extend {p : ℋ (ℝ → c.Prof)} (h : Small a d p)
    (hp : Ev (Reg (s.k 6) p ∧ (∀ y, c.Stable (p y)) ∧ Early a p)) :
    ∃ (k : ℝ) (q : ℋ (ℝ → c.Prof)), Ev (s.Patch a k q ∧ ∀ y ≤ d, q y = p y) ∧
      Small a k q := by
  -- Work with a layer where value and row derivative are still tiny.
  obtain ⟨b, hb, t⟩ := pad h.val (hp.mono fun k => ⟨k.1.continuous, k.2.2⟩)
  obtain ⟨z, hz, u⟩ := pad h.der (by
    evt [hp]
    refine ⟨(rowOp c).continuous.comp (Reg.der (k := s.k 5) hp.1).continuous, fun y hy => ?_⟩
    have e : deriv p y = 0 := unique_left
      (hp.1.diff' (s.low 1 _)).hasDerivAt (hasDerivAt_const _ _)
      (fun x hx => hp.2.2 x (hx.trans hy))
    rw [rowDer, e, map_zero])
  let w : ℋ ℝ := min (d+1) (min b z)
  have hw : Ev (d < w) := (hb.and hz).mono fun k => lt_min (lt_add_one _) (lt_min k.1 k.2)
  have L (y : ℋ ℝ) : Ev (fold d w y ≤ b ∧ fold d w y ≤ z) :=
    hw.mono fun h => (le_min_iff.mp (le_min_iff.mp (fold_max h y)).2)
  -- Fold back, so the extension has support in a fixed interval.
  refine ⟨2 * (d + 1) - a, p ∘ fold d w, ?_, ⟨fun y _ => ?_, fun y _ => ?_⟩⟩
  · evt [hp, hw]
    refine ⟨⟨hp.1.comp (fold_reg.lower le_top), fun _ => hp.2.1 _,
      fun y hy => hp.2.2 _ ((fold_le hw y).trans hy), fun y hy => hp.2.2 _ ?_⟩,
      fun y hy => congrArg p (fold_eq hw hy)⟩
    linarith only [hy, fold_late hw y, show w ≤ d + 1 from min_le_left ..]
  · exact t _ ((L y).mono And.left)
  · have v := u _ ((L y).mono And.right)
    have dr : Bound (deriv (fold d w) y) := Bound.of_mem isCompact_Icc (Ev.all (fold_der y))
    refine (dr.smul_tiny v).congr ?_
    evt [hp]
    rw [rowDer, rowDer, deriv.scomp y (hp.1.diff' (s.low 1 _)) (fold_reg.diff' le_top),
      map_smul]

/-! ## Estimating the extended stress globally

After reconstruction we need estimates even on the cap, where the
background metric need not be rotationally symmetric. So first work
with just C; on the patch this is controlled everywhere by dilation and
rotation (`Patch.divergence`). -/

namespace Patch
open Similarity Mat
variable {s} {p : ℝ → c.Prof} (hf : s.Patch a b p)
include hf

theorem field : c.IsField (s.k 6) (s.stress p) :=
  s.stress_reg (s.le ..) hf.reg ⟨⟨_, hf.early⟩, ⟨_, hf.late⟩⟩ hf.stable

theorem outside {x} (hx : x ∉ s.band a b) (v) :
    s.stress p v x = 0 ∧ Red.C (s.stress p v) x = 0 := by
  have e : s.stress p v =ᶠ[𝓝 x] fun _ => 0 := by
    by_cases h : x ∈ s.past b
    · have hi : x ∈ s.earlier a := by_contra fun n => hx ⟨h, n⟩
      filter_upwards [(s.open_earlier a).mem_nhds hi] with y hy
      exact s.stress_quiet hf.early (s.earlier_past hy) v
    filter_upwards [(s.closed_past b).isOpen_compl.mem_nhds h] with y hy
    exact s.stress_future hf.late hy v
  refine ⟨e.self_of_nhds, ?_⟩
  funext i
  simp [Red.C, pd, e.fderiv_eq]

variable {q : X 4} (hq : len q = 1) (r y : ℝ)
include hq

theorem value (v) :
    s.stress p v (s.p.event r y (Spin.act q pole)) =
      (s.fromStress y (p y) (c.act q (c.phase r v))).pull (rot q).tp := by
  rw [stress, s.reconstruct_event _ _ (s.fromStress_stable (hf.stable _)) hq]

theorem divergence (v) :
    Red.C (s.stress p v) (s.p.event r y (Spin.act q pole)) =
      (rot q).mv ((s.cLow y (p y) + s.flux y (rowDer p y)) (c.act q (c.phase r v))) := by
  have e : pullG (R q) (s.stress p (c.phase r v)) = s.stress p (c.act q (c.phase r v)) :=
    funext fun x => by rw [pullG, rot_mv, s.stress_rot hf.stable hq]
  have d (w) : Red.C (s.stress p w) (s.sample y) =
      (s.cLow y (p y) + s.flux y (rowDer p y)) w :=
    s.C_sample ((hf.field.reg w (s.sample_ne y)).lower (s.low 1 _))
      (hf.reg.lower (s.low 1 _)) (fun _ _ _ => rfl)
  rw [← d, ← e, C_pull (spin hq), ← mm_mv, rot_right hq, one_mv, rot_mv,
    ← hf.field.dilation, C_scale (Real.exp_pos _), s.event_rot]
  rfl

end Patch

variable {p : ℋ (ℝ → c.Prof)}

theorem patch_tiny (hf : Ev (s.Patch a b p)) (h : Small a b p)
    (v : c.V) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    Tiny (s.stress p v x) ∧ Tiny (Red.C (s.stress p v) x) := by
  by_cases hi : Ev (x ∈ s.band a b)
  case neg =>
    replace hi := Ev.not_iff.mpr hi
    exact ⟨Tiny.of_eq (by evt [hi, hf]; exact (hf.outside hi v).1),
      Tiny.of_eq (by evt [hi, hf]; exact (hf.outside hi v).2)⟩
  have E : Ev (∃ q r y, len q = 1 ∧ y ∈ Icc a b ∧ x = s.p.event r y (Spin.act q pole)) := by
    evt [hi, hx]
    have ht := s.band_tail hx hi
    obtain ⟨q, hq, r, y, e⟩ := s.exists_event ht
    rw [s.band_iff ht, e, s.y_event _ _ ((Spin.len_act_of_mem hq _).trans len_pole)] at hi
    exact ⟨q, r, y, hq, hi, e⟩
  simp only [Ev.exists_iff, Ev.and_iff] at E
  obtain ⟨q, r, y, hq, hy, e⟩ := E
  have yb := Bound.of_mem isCompact_Icc hy
  have qb := Bound.of_mem (isCompact_shell 4) hq
  obtain ⟨m, cm⟩ := (qb.post (smooth_rot (n := 0)).continuous).cv
  let w : ℋ c.V := c.act q (c.phase r v)
  have bp : Bound (c.phase r) := (Bound.const _).of_le (Ev.all (norm_swing ..))
  have hw : Bound w :=
    (qb.post (c.smooth_act (n := 0)).continuous).ap (bp.ap (.const v))
  have tv := ((yb.post (s.fromStressReg c).continuous).apTiny (h.val y hy)).ap hw
  have td := (((yb.post (s.cLow_reg c).continuous).apTiny (h.val y hy)).ap hw).add
    (((yb.post (s.fluxReg c).continuous).apTiny (h.der y hy)).ap hw)
  constructor
  · have t := Cv.post (tv.cv.prodMk_nhds (cm.post Mat.smooth_tp.continuous.continuousAt))
      Mat.smooth_pull.continuous.continuousAt
    rw [Mat.zero_pull] at t
    refine t.congr_ev ?_
    evt [e, hf, hq]
    rw [e, hf.value hq]
  · have t := Cv.post (cm.prodMk_nhds td.cv) Mat.smooth_mv.continuous.continuousAt
    rw [Mat.mv_zero] at t
    refine t.congr_ev ?_
    evt [e, hf, hq]
    rw [e, hf.divergence hq]
    rfl

theorem patchD_tiny (hf : Ev (s.Patch a b p)) (h : Small a b p)
    (v : c.V) {x : ℋ (X 4)} {x₀} (hx : x₀ ≠ 0) (cx : Cv x x₀) :
    Tiny (s.stress p v x) ∧ Tiny (D s.g (s.stress p v) x) := by
  obtain ⟨t, u⟩ := s.patch_tiny hf h v (cx.ev (eventually_ne_nhds hx))
  have b := Bound.of_cv (cx.post (s.driftReg hx).continuousAt)
  refine ⟨t, (u.add (b.apTiny t)).congr ?_⟩
  evt [hf]
  exact (D_drift _ ((hf.field.lower (s.low 1 _)).reg v)).symm

/-- Extend the field error, with value and divergence locally tiny. -/
theorem extension {f : ℋ c.Field}
    (hf : Ev (c.IsField (s.k 6) f ∧ s.Quiet a f))
    (h : Small a s.p.d (s.profile f)) :
    ∃ F : ℋ c.Field, Ev (c.IsField (s.k 6) F ∧ s.Quiet s.p.d (f - F)) ∧
      ∀ v, LocalTiny (F v) ∧ LocalTiny (D s.g (F v)) := by
  obtain ⟨k, q, hq, sm⟩ := h.extend s (by
    evt [hf]
    exact ⟨s.profile_reg hf.1 (s.le ..), s.profile_stable f, fun _ => hf.2.profile⟩)
  have tq := s.patchD_tiny (hq.mono And.left) sm
  refine ⟨s.stress q, ?_, fun v => ⟨fun _ _ hx cx => (tq v hx cx).1,
    fun _ _ hx cx => (tq v hx cx).2⟩⟩
  evt [hf, hq]
  refine ⟨hq.1.field, fun x hx v => ?_⟩
  by_cases ht : x.tail = 0
  · exact (hf.2.sub (s.stress_quiet hq.1.early)) ((s.past_center ht).mpr
      ((s.past_center ht).mp hx)) v
  · exact sub_eq_zero.mpr (s.stress_profile hf.1 ht hx
      (hq.2 _ ((s.past_iff ht).mp hx)) v).symm

end Ctx

/-! ## Full colored response -/

namespace Ctx
variable (s : Ctx) {c : Color} {a : ℝ}

public structure Target (a : ℝ) (m : c.Field) : Prop where
  reg : c.IsField (s.k 6) m
  quiet : s.Quiet a m
  conserved (v) {x} : x ∈ through → D s.g (m v) x = 0

public structure SetUp (a r : ℝ) (h : c.Field) (f : c.Spectrum 4) (u : c.Spectrum 3) (Δ : c.Field) :
    Prop extends s.Ready a r h f u where
  cap : c.IsField (s.k 6) Δ
  support : s.Quiet s.p.d Δ

theorem D_minus' {m n : c.Field} (hm : c.IsField (s.k 6) m)
    (hn : c.IsField (s.k 6) n) (v) :
    D s.g ((m - n) v) = D s.g (m v) - D s.g (n v) :=
  D_minus ((hm.lower (s.low 1 _)).on v) ((hn.lower (s.low 1 _)).on v)

/-- Respond globally, including cap variation, to any colored target
conserved through the final horizon and vanishing near past center.

In addition to tiny transport error (part of `SetUp`), we get:

* Approximate the target by the linearized defect, minus the cap control.
* Approximate minus its divergence by the response in the cap equation. -/
public theorem respond {m : c.Field} (hm : s.Target a m) :
    ∃ (h : ℋ c.Field) (f : ℋ (c.Spectrum 4)) (u : ℋ (c.Spectrum 3)) (Δ : ℋ c.Field),
      Ev (s.SetUp a smallSeq h f u Δ) ∧
        ∀ v, LocalTiny (s.defect h f v - Δ v - m v) ∧
          LocalTiny (dD s.g (h v) s.S + D s.g (Δ v) + D s.g (m v)) := by
  have r := Ev.all (s.evolve (s.panel_reg hm.reg (s.le ..)).continuous
    (fun _ => hm.quiet.panel) smallSeq_pos)
  simp only [Ev.exists_iff, Ev.and_iff] at r
  obtain ⟨h, f, u, p, err⟩ := r
  let W : ℋ c.Field := s.defect h f - m
  have hw : Ev (c.IsField (s.k 6) W ∧ s.Quiet a W) :=
    p.mono fun k => ⟨k.reg.sub hm.reg, k.quiet.sub hm.quiet⟩
  -- Control through final horizon by propagation (panel error and divergence tiny).
  have sm : Small a s.p.d (s.profile W) := by
    refine s.constrained W (hw.mono fun k => ⟨k.1.lower (s.low 1 _), k.2⟩)
      (fun y hy => Tiny.of_le smallSeq_tiny ?_) (fun v y hy => ?_)
    · evt [hy, p, err]
      dsimp only [W]
      rw [s.panel_sub p.reg hm.reg]
      exact err y hy.2
    · obtain ⟨_, cy⟩ := (Bound.of_mem isCompact_Icc hy).cv
      refine (s.conserve_tiny (s.sample_ne _) (cy.post s.sampleReg.continuous.continuousAt)
        p smallSeq_tiny v).congr ?_
      evt [hy, p]
      have hp := (s.through_sample _).mpr hy.2
      dsimp only [W]
      rw [s.dD_through hp, s.D_minus' p.reg hm.reg, Pi.sub_apply, hm.conserved _ hp,
        sub_zero, add_zero]
  -- F extends W; use cap control W − F so the final main error is just F.
  obtain ⟨F, reg, t⟩ := s.extension hw sm
  obtain ⟨patch, supp⟩ := Ev.and_iff.mp reg
  refine ⟨h, f, u, W - F, ?_, fun v => ⟨fun x _ hx cx => ?_, fun x _ hx cx => ?_⟩⟩
  · evt [p, hw, patch, supp]
    exact ⟨p, hw.1.sub patch, supp⟩
  · refine ((t v).1 x hx cx).congr (Ev.all ?_)
    intro _
    simp only [W, Pi.sub_apply]
    abel
  · refine ((s.conserve_tiny hx cx p smallSeq_tiny v).sub
      ((t v).2 x hx cx)).congr ?_
    evt [p, hw, patch]
    rw [s.D_minus' hw.1 patch, s.D_minus' p.reg hm.reg]
    simp only [Pi.sub_apply, Pi.add_apply]
    abel

end Ctx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
