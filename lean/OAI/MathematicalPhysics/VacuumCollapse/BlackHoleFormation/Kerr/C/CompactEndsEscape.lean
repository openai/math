module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactCurrent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrAxis
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.Ends
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactTrapMixed

/-!
# Exterior escape by exhaustion

Obtain `Scene.Escape`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

open SmoothBranching
open scoped SmoothBranching.RealArith

/-! ## Stokes and exhaustion on the exterior -/

namespace Ends
section
open scoped SmoothBranching.Ultra.Grow

/-!
### Monotone exhaustion for test integrals

This is the elementary passage to the limit used twice to show energy
vanishes. Test by a family of cutoffs `χ δ` exhausting the limiting
exterior. Suppose we have, modulo infinitesimals,

* positivity
* total bounded by δ times a fixed limited quantity.

Then the total with any fixed such cutoff is negligible, and hence
the energy vanishes on the exterior.
-/

section

variable {d : Drum}

/-- The exhaustion cutoff on the actual spacetime. -/
def mask (d : Drum) (δ : ℝ) : Jet d.zone ℝ :=
  d.radial (χ δ) (χ_smooth δ)

lemma mask_bd (p : Probe d.zone) (δ : ℝ) : mask d δ p.x ≲ 1 :=
  (lead_one.mpr (p.near_radial _ (χ_smooth δ))).bound_real

lemma mask_zero {p : Probe d.zone} {δ : ℝ} (hδ : 0 < δ) (hp : p.rad ∉ outside) :
    Ev (mask d δ p.x = 0) := by
  have e : τ p.rad < δ := (not_lt.mp (mt τ_pos.mp hp)).trans_lt hδ
  refine ((p.near_rad.map_nhds τ_smooth.continuous.continuousAt).ev
    (gt_mem_nhds e)).mono ?_
  exact fun h => χ_eq_zero hδ (le_of_lt h)

/-- Truncated integral. -/
def scan (μ : Test d.zone) (f : Jet d.zone ℝ) (δ : ℝ) : Hy ℝ :=
  μ.total (mask d δ * f)

/-- Exterior lower bound. -/
def Positive (μ : Test d.zone) (f : Jet d.zone ℝ) : Prop :=
  ∀ᶠ p in μ.probes, p.rad ∈ outside → Lower (f p.x) (p.A^2)

/-- Exterior vanishing. -/
def Dark (μ : Test d.zone) (f : Jet d.zone ℝ) : Prop :=
  ∀ᶠ p in μ.probes, p.rad ∈ outside → f p.x ≺₀ p.A^2

lemma lower_mul {x y r : Hy ℝ} (h : Lower x r) (hy : y ≲ 1)
    (p : Ev (0 ≤ y)) : Lower (y*x) r := by
  simpa only [mul_comm, mul_one, one_mul] using h.mul hy p

lemma lower_limit {x M : Hy ℝ} (hm : M ≲ 1)
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), Lower (δ*M - x) 1) :
    Lower (-x) 1 := by
  refine ⟨min (-x) 0, ?_, .of_forall (min_le_left ..)⟩
  intro ε hε
  obtain ⟨C,hC,b⟩ := hm
  obtain ⟨δ,⟨e,l,he⟩,p,q⟩ := (h.and (Ioo_mem_nhdsGT (div_pos (half_pos hε) hC))).exists
  have d := (lt_div_iff₀ hC).mp q
  filter_upwards [he, l (half_pos hε), b] with i hi li bi
  rw [abs_one] at li bi ⊢
  rw [abs_of_nonpos (min_le_right ..), neg_le]
  apply le_min
  · rarith [hi, (abs_le.mp li).1, d, p.le * (abs_le.mp bi).2]
  · rarith [hε]

variable {μ : Test d.zone} {f : Jet d.zone ℝ}

lemma Dark.scan_tiny (h : Dark μ f) {δ : ℝ} (hδ : 0 < δ) :
    scan μ f δ ≺₀ 1 := by
  refine μ.total_real_one _ (h.mono fun p hp => ?_)
  simp only [Jet.run_mul]
  by_cases out : p.rad ∈ outside
  · ugrow [hp out, mask_bd p δ]
  · ugrow [mask_zero hδ out]

lemma Positive.lower (h : Positive μ f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in μ.probes, Lower ((mask d δ * f) p.x) (p.A^2) := by
  refine h.mono fun p hp => ?_
  simp only [Jet.run_mul]
  by_cases out : p.rad ∈ outside
  · exact lower_mul (hp out) (mask_bd p δ) (.of_forall (χ_nonneg ..))
  · exact .of_little (by ugrow [mask_zero hδ out])

lemma Positive.scan_lower (h : Positive μ f) {δ : ℝ} (hδ : 0 < δ) :
    Lower (scan μ f δ) 1 :=
  μ.total_lower_one _ (h.lower hδ)

lemma Positive.compare (h : Positive μ f) {δ δ' : ℝ} (hδ : 0 < δ)
    (le : δ ≤ δ') : Lower (scan μ f δ - scan μ f δ') 1 := by
  unfold scan
  simp only [← Test.total_sub, ← sub_mul]
  refine μ.total_lower_one _ (h.mono fun p hp => ?_)
  simp only [Jet.run_mul, Jet.run_sub]
  by_cases out : p.rad ∈ outside
  · exact lower_mul (hp out) ((mask_bd p δ).sub (mask_bd p δ'))
      (.of_forall (sub_nonneg.mpr (χ_anti hδ le _)))
  · exact .of_little (by ugrow [mask_zero hδ out, mask_zero (hδ.trans_le le) out])

lemma Positive.dark (h : Positive μ f) {M : Hy ℝ} (hm : M ≲ 1)
    (cost : ∀ᶠ δ in 𝓝[>] (0:ℝ), Lower (δ*M - scan μ f δ) 1) :
    Dark μ f := by
  have l (δ' : ℝ) (p : 0 < δ') : Lower (-(scan μ f δ')) 1 := by
    refine lower_limit hm ?_
    filter_upwards [cost, Ioo_mem_nhdsGT p] with δ c q
    simpa only [sub_add_sub_cancel] using c.add (h.compare q.1 q.2.le)
  refine eventually_local (fun r hr => ?_)
  have pos := τ_pos.mpr hr
  let δ := τ r / 3
  have pd : 0 < δ := by unfold δ; rarith [pos]
  have big : 2*δ < τ r := by unfold δ; rarith [pos]
  have v := μ.vanish_one _ (h.lower pd) (l δ pd)
  refine ⟨_, τ_smooth.continuous.continuousAt (lt_mem_nhds big),
    v.mono fun p hp (hr : 2*δ < τ p.rad) => ?_⟩
  have e : Ev (mask d δ p.x = 1) :=
    ((p.near_rad.map_nhds τ_smooth.continuous.continuousAt).ev (lt_mem_nhds hr)).mono
      fun l => χ_eq_one pd (le_of_lt l)
  simp only [Jet.run_mul] at hp
  ugrow [hp, e]

end

/-!
### Two-current exhaustion argument

First the final energy flux becomes negligible via the time current
alone, then the endpoint cost of the mixed current may be ignored.
`clear_exterior` below performs the two vanishing steps, assuming
the individual current balances and a combined collar flux estimate.
-/

section

variable {d : Drum}

/-- Endpoint charge. The current includes the spacetime density. -/
def charge (J : Jet d.zone (V 4)) : Jet d.zone ℝ :=
  - J.get 0

/-- The collar term in Stokes. -/
def edge (J : Jet d.zone (V 4)) (δ : ℝ) : Jet d.zone ℝ :=
  J.D (mask d δ)

/-- Individual balance with bulk term g. -/
def Accounts (t : d.Time) (J : Jet d.zone (V 4)) (g : Jet d.zone ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    scan t.slice (charge J) δ + scan t.bulk g δ + t.bulk.total (edge J δ) ≺₀ 1

end

variable {d : Drum} {t : d.Time}
  {J K : Jet d.zone (V 4)} {g P : Jet d.zone ℝ}

/-- The combined collar charge, with a small allowance paid by P. -/
def due (J K : Jet d.zone (V 4)) (P : Jet d.zone ℝ) (η δ : ℝ) : Jet d.zone ℝ :=
  weight δ • edge J δ + η • edge K δ + δ • P

lemma time_cost
    (acc : Accounts t J 0) (pos : Positive t.slice (charge J))
    {δ : ℝ} (pd : 0 < δ) (bd : δ ≤ 1) :
    Lower (-scan t.slice (charge J) δ - weight δ * t.bulk.total (edge J δ)) 1 := by
  have a := acc δ pd
  have z [UIdx] : scan t.bulk 0 δ = 0 := by rw [scan, mul_zero, Test.total_zero]
  simp only [z, add_zero] at a
  have b := lower_mul (pos.scan_lower pd) (Bound.const (weight δ - 1))
    (.of_forall (sub_nonneg.mpr (weight_ge pd bd)))
  have c : (-(weight δ)) * (scan t.slice (charge J) δ + t.bulk.total (edge J δ)) ≺₀ 1 := by
    ugrow [a]
  exact (b.add (.of_little c)).congr (.of_forall (by intro; rarith))

theorem clear_exterior
    (time : Accounts t J 0) (pos : Positive t.slice (charge J))
    (mixed : Accounts t K g) (pos' : Positive t.bulk g)
    (drop : Dark t.slice (charge J) → Dark t.slice (charge K))
    (cost : t.bulk.total P ≲ 1)
    (pay : ∀ η : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Lower (t.bulk.total (due J K P η δ)) 1) :
    Dark t.slice (charge J) ∧ Dark t.bulk g := by
  simp only [due, Test.total_add, Test.total_smul, smul_eq_mul] at pay
  have interval : Set.Ioo 0 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT one_pos
  -- time alone
  have dark : Dark t.slice (charge J) := by
    apply pos.dark cost
    filter_upwards [pay 0, interval] with δ p d
    exact (p.add (time_cost time pos d.1 d.2.le)).congr (.of_forall (by intro; rarith))
  -- (weight δ) times the time current absorbs any mixed collar loss,
  -- and the endpoint costs are now zero.
  refine ⟨dark, pos'.dark cost ?_⟩
  filter_upwards [pay 1, interval] with δ p d
  have m : Lower (-scan t.bulk g δ - t.bulk.total (edge K δ)) 1 :=
    (Lower.of_little (((drop dark).scan_tiny d.1).sub (mixed δ d.1))).congr
      (.of_forall (by intro; rarith))
  exact (((p.add (time_cost time pos d.1 d.2.le)).add (pos.scan_lower d.1)).add m).congr
    (.of_forall (by intro; rarith))

end

/-! ## From the two current balances to exterior escape -/

/-!
### Probes on compact exterior annuli
-/

def Input (s : Scene) (p : Probe s.d.zone) (F : Tensor s.n) : Prop :=
  Lead (s.F s.n p.x) p.A F

lemma input_full {s : Scene} {p : Probe s.d.zone} (hf : s.Full p false) :
    ∃ F, Input s p F :=
  Lead.exists p.pos hf

lemma input_zero {s : Scene} {p : Probe s.d.zone} (hf : s.Full p true) :
    Input s p 0 :=
  Lead.of_little p.pos hf

lemma grad_lim {e : Hy (Mat 4 4)} {E : Mat 4 4} {x : Hy (V 4)} {v : V 4}
    (he : Near (𝓝 E) e) (hv : Near (𝓝 v) x) :
    Near (𝓝 (grad E v)) (grad e x) :=
  ((Near.const gradL).clm_apply he).clm_apply hv

end Ends

namespace Scene.Site

open Ends

variable {s : Scene} {p : Probe s.d.zone} {F : Tensor s.n} (h : Site s p)

lemma slot (v : Hy (V 4)) {w : V 4} (hv : Near (𝓝 w) v) (hf : Input s p F) :
    Lead (evalSlot v (s.F s.n p.x)) p.A (evalSlot w F) := by
  simpa only [one_mul] using ((lead_one.mpr hv).clm evalSlot).clm_apply hf

include h

lemma vX (hf : Input s p F) :
    Lead (s.slot s.X p.x) p.A (evalSlot (Geo.Xi 0 p.pole) F) :=
  slot _ (h.X_lim h.ext) hf

lemma vY (hf : Input s p F) :
    Lead (s.slot s.Y p.x) p.A (evalSlot (Geo.Yi 0 p.pole) F) :=
  slot _ (h.Y_lim h.ext) hf

lemma vL (hf : Input s p F) :
    Lead (s.VL p.x) p.A (evalSlot (Geo.Li 0 p.pole) F) :=
  (h.boundedL h.ext).lead h.toStart (slot _ (h.L_lim h.ext) hf)

variable {u w : Jet s.d.zone (Tensor s.m)} {U W : Tensor s.m}

lemma edge_lead (hu : Lead (u p.x) p.A U) (hw : Lead (w p.x) p.A W) (δ : ℝ) :
    Lead (edge (s.fr.current s.L u w) δ p.x) (p.A^2) (flux δ p.pole U W) := by
  have near : Near (𝓝 (dχ δ p.pole)) (dχ δ p.x.val) := by
    rw [dχ, p.x_pole]
    exact (p.near_rad.map_nhds ((χ_smooth δ).continuous_deriv (by simp)).continuousAt).smul
      p.near_covX
  refine (h.term_lead hu hw (grad_lim h.e_lim near)).congr (.of_forall ?_)
  intro i
  rw [← FrameFields.run_current_dot, dotProduct_comm, dχ, smul_dotProduct, smul_eq_mul,
    edge, mask, Drum.D_radial]

lemma charge_lead (hu : Lead (u p.x) p.A U) (hw : Lead (w p.x) p.A W) :
    Lead (charge (s.fr.current s.L u w) p.x) (p.A^2)
      (term p.pole (-grad (Geo.e 0 p.pole) (e4 0)) U W) := by
  have near := (grad_lim h.e_lim (.const (e4 0))).neg
  refine (h.term_lead hu hw near).congr (.of_forall ?_)
  intro i
  rw [map_neg, neg_apply, neg_apply, neg_apply, mul_neg, ← FrameFields.run_current_dot,
    e4, dotProduct_single, mul_one]
  rfl

lemma endpoint (hf : s.Full p false) :
    Lower (charge s.Jtime p.x) (p.A^2) ∧
    (charge s.Jtime p.x ≺₀ p.A^2 →
      charge s.Jxy p.x ≺₀ p.A^2 ∧ ‖evalSlot (s.L p.x) (s.F s.n p.x)‖ ≺₀ p.A) := by
  obtain ⟨F,hF⟩ := input_full hf
  have a := h.term_strict h.here.timelike_t
    (evalSlot (Geo.Li 0 p.pole) F)
  have t := h.charge_lead (h.vL hF) (h.vL hF)
  refine ⟨t.lower a.1, fun tiny => ?_⟩
  have z := a.2 (t.eq_zero_real tiny)
  have mix := h.charge_lead (h.vX hF) (h.vY hF)
  rw [Geo.Yi_zero, map_smul, smul_apply, z, smul_zero, term, map_zero, mul_zero] at mix
  have t' := slot _ (h.L_lim h.ext) hF
  rw [z] at t'
  exact ⟨mix.little_real, t'.little⟩

lemma initial (hf : s.Full p true) :
    charge s.Jtime p.x ≺₀ p.A^2 ∧ charge s.Jxy p.x ≺₀ p.A^2 := by
  have hF := input_zero hf
  have t := h.charge_lead (h.vL hF) (h.vL hF)
  have mix := h.charge_lead (h.vX hF) (h.vY hF)
  simp only [term, map_zero, mul_zero] at t mix
  exact ⟨t.little_real, mix.little_real⟩

end Scene.Site

namespace Ends

open Scene

/-!
### Construction of an integrable potential

Take the rim surrogates from the far-region bound. They have the
required leading values throughout the end regions. Localize to
avoid trapping: then the energies are bounded all the way out.
-/

section

variable {s : Scene} {t : s.d.Time}

lemma frame_lim {p : Probe s.d.zone} (h : s.Start p) :
    Near (𝓝 (G p.pole)) (fun a => s.fr.θ p.x *ᵥ a.vec p.x.val) := by
  refine near_pi.mpr fun a => ?_
  have v : Near (𝓝 (a.vec p.pole)) (a.vec p.x.val) := by
    have c : x p.pole < 2 := h.here.hx'.trans (by rarith)
    refine (p.near_pole.map_nhds (a.diff_vec c).continuousAt).congr (.of_forall ?_)
    intro i
    cases a with
    | time => rfl
    | radial => rw [Axis.vec, Axis.vec, x_tx, ang_tx]; rfl
    | ang => rw [Axis.vec, Axis.vec, sp_tx]
  exact ((Near.const mvL).clm_apply h.θ_lim).clm_apply v

lemma actual_lead {p : Probe s.d.zone} (h : s.Start p)
    {n : ℕ} {F : Tensor n} (hf : Lead (s.F n p.x) p.A F) (l : Mark n) :
    Lead (x p.x.val ^ 11 •
        plug l.1 (fun a => s.fr.θ p.x *ᵥ a.vec p.x.val) (s.F _ p.x))
      p.A (p.rad^11 • sample l (G p.pole) F) := by
  rcases l with ⟨l,rfl⟩
  have m := lead_one.mpr ((frame_lim h).map_nhds
    (plug_smooth l).continuous.continuousAt)
  simpa only [one_mul, one_pow] using!
    ((lead_one.mpr p.near_rad).pow 11).smul (m.clm_apply hf)

lemma marker (ready : s.Ready t) (rim : s.Rim t.bulk) (l : Mark s.n) :
    ∃ u : Jet s.d.zone Spin, ∀ᶠ p in t.bulk.probes,
      ‖u p.x‖ ≲ p.A ∧ (End p.rad → ∀ F, Input s p F →
        Lead (u p.x) p.A (p.rad^11 • sample l (G p.pole) F)) := by
  obtain ⟨v,hv⟩ := rim l.1 l.2
  obtain ⟨f,hf,hs,hf1⟩ := exists_radial_cutoff
    (Ioo_mem_nhds (by norm_num : (1:ℝ)/50 < 1/3) (by norm_num : (1:ℝ)/3 < 45/100))
  let w := 1 - s.d.radial f hf
  refine ⟨w • v, ?_⟩
  filter_upwards [Test.compact_iff.mp ready.bulk, hv] with p b far
  have lead (hp : 0 < p.rad) {F} (hF : Input s p F) :=
    (actual_lead (b hp).toStart hF l).congr_little (far.2 hp)
  have wl : Lead (w p.x) 1 (1 - f p.rad) :=
    (Lead.const (1:ℝ)).sub (lead_one.mpr (p.near_radial f hf))
  simp only [Jet.run_smul]
  constructor
  · by_cases he : p.rad = 1/3
    · refine Bound.trans (.of_ev_eq ?_) .zero
      rw [← he] at hf1
      filter_upwards [p.near_rad.ev hf1] with _ h
      change ‖(1 - f (x p.x.val)) • v p.x‖ = 0
      simp only [h, Pi.one_apply, sub_self, zero_smul, norm_zero]
    refine Rel.norm_smul (b := false) (Rel.mul_unit wl.bound ?_)
    rcases p.rad_nonneg.eq_or_lt with e|hp
    · exact far.1 e.symm
    obtain ⟨_,hF⟩ := input_full ((b hp).off he)
    exact (lead hp hF).bound
  · intro e F hF
    have z : f p.rad = 0 := by
      by_contra h
      have i := hs (subset_tsupport f h)
      exact e.two.elim i.1.asymm i.2.asymm
    simpa only [z, sub_zero, one_smul, one_mul] using wl.smul (lead e.out.1 hF)

variable (u : Mark s.n → Jet s.d.zone Spin)

def sumSquares : Jet s.d.zone ℝ :=
  ∑ l, let v := (Jet.const s.d.zone ofSpin).ap (u l)
       ((Jet.const _ refForm).ap v).ap v

lemma run_sumSquares [UIdx] (q : s.d.zone.Loc) :
    sumSquares u q = ∑ l, square (u l q) :=
  Jet.run_sum ..

lemma lead_sum {p : Probe s.d.zone} {v : Mark s.n → Spin}
    (h : ∀ l, Lead (u l p.x) p.A (v l)) :
    Lead (sumSquares u p.x) (p.A^2) (∑ l, square (v l)) := by
  simp only [run_sumSquares]
  refine Lead.sum (p.pos.mono fun c => pow_pos c 2) _ (fun l _ => ?_)
  have m := (h l).clm ofSpin
  simpa only [square, sq] using (m.clm refForm).clm_apply m

lemma potential (ready : s.Ready t) (rim : s.Rim t.bulk) :
    ∃ P : Jet s.d.zone ℝ, t.bulk.total P ≲ 1 ∧
      ∀ᶠ p in t.bulk.probes, Ev (0 ≤ P p.x) ∧ (End p.rad → ∀ F, Input s p F →
        Lead (P p.x) (p.A^2) (pot (x p.pole) (G p.pole) F)) := by
  choose v hv using marker ready rim
  have m := eventually_all.mpr hv
  refine ⟨sumSquares v, t.bulk.total_real_one _ (m.mono fun p a => ?_), m.mono fun p a => ?_⟩
  · choose w hw using fun l => Lead.exists p.pos (a l).1
    exact (lead_sum v hw).bound_real
  · constructor
    · simp only [run_sumSquares]
      exact .of_forall (Finset.sum_nonneg fun _ _ => square_nonneg _)
    · intro e F hF
      rw [p.x_pole, pot]
      exact lead_sum v fun l => (a l).2 e F hF

end

/-!
### Exterior escape

This is the end game on the compact exterior for the high curvature energy
improvement. The two currents of `Scene.Law` are combined to eliminate
the spatial cutoff errors up to a small multiple of an integrable potential.
-/

variable {s : Scene} {t : s.d.Time} {p : Probe s.d.zone} {δ : ℝ}

lemma jac_zero {d : Drum} (p : Probe d.zone) (pd : 0 < δ)
    (hp : p.rad ∉ band δ) :
    Ev ((mask d δ).jac p.x = 0) := by
  refine (p.near_rad.ev (band_closed.isOpen_compl.mem_nhds hp)).mono ?_
  intro i hi
  apply ContinuousLinearMap.ext
  intro v
  change (Jet.const d.zone v).D (mask d δ) p.x = 0
  rw [mask, Drum.D_radial, χ_deriv_zero pd hi, zero_mul]

lemma edge_zero (pd : 0 < δ) (hp : p.rad ∉ band δ)
    (J : Jet s.d.zone (V 4)) :
    Ev (edge J δ p.x = 0) :=
  (jac_zero p pd hp).mono fun e => by
    change (mask s.d δ).jac p.x _ = _
    rw [e]
    rfl

lemma mask_cut (s : Scene) (pd : 0 < δ) : s.Cut (mask s.d δ) where
  cap p l hl := by
    match l with
    | [] => exact (lead_one.mpr (p.near_radial _ (χ_smooth δ))).bound
    | [i] => exact (lead_one.mpr (p.near_P_radial _ (χ_smooth δ) i)).bound
    | _::_::_ => simp at hl
  support p hp := (mask_zero pd hp).and (jac_zero p pd fun b => hp (band_sub pd b))

lemma accounts {J : Jet s.d.zone (V 4)} {g : Jet s.d.zone ℝ}
    (law : s.Law t J g) (init : Dark (0 : s.d.Time).slice (charge J)) :
    Accounts t J g := by
  intro δ pd
  refine (Bound.of_ev_eq (.of_forall ?_)).trans_little
    ((init.scan_tiny pd).add (law _ (mask_cut s pd)))
  intro
  let w := mask s.d δ
  have a : face w J = -(w * charge J) := by rw [charge, mul_neg, neg_neg]; rfl
  have b : body w J g = edge J δ + w * g := rfl

  rw [Scene.residual, a, b, Test.total_add, Test.total_neg, Test.total_neg]
  unfold scan; dsimp only [w]; abel

lemma pole_zero {d : Drum} (p : Probe d.zone) : p.pole 0 = 0 :=
  (p.near_pole.apply 0).unique (Near.const 0)

lemma payment (ready : s.Ready t) (rim : s.Rim t.bulk) :
    ∃ P : Jet s.d.zone ℝ, t.bulk.total P ≲ 1 ∧
      ∀ η : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ),
        Lower (t.bulk.total (due s.Jtime s.Jxy P η δ)) 1 := by
  obtain ⟨P,cost,h⟩ := potential ready rim
  refine ⟨P,cost,fun η => ?_⟩
  filter_upwards [paid s.large η, end_eventually, self_mem_nhdsWithin] with δ pay side pd
  apply t.bulk.total_lower_one
  filter_upwards [Test.compact_iff.mp ready.bulk, h] with p imp hP
  simp only [due, Jet.run_add, Jet.run_real_smul]
  by_cases e : p.rad ∈ band δ
  · have near := side _ e
    have k : Site s p := ⟨(imp near.out.1).toStart, near.out.2⟩
    obtain ⟨F,hF⟩ := input_full ((imp near.out.1).off near.not_trap)
    have a := k.edge_lead (k.vL hF) (k.vL hF) δ
    have b := k.edge_lead (k.vX hF) (k.vY hF) δ
    have c := hP.2 near F hF
    exact (((a.const_smul (weight δ)).add (b.const_smul η)).add (c.const_smul δ)).lower
      (pay p.pole (pole_zero p) (by rw [p.x_pole]; exact e) F)
  · apply Lower.of_nonneg
    filter_upwards [edge_zero pd e s.Jtime, edge_zero pd e s.Jxy, hP.1] with i f g h
    rw [f, g, smul_zero, smul_zero, add_zero, zero_add]
    exact mul_nonneg (le_of_lt pd) h

/-- From exterior balances to exterior vanishing of both escaped defects. -/
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.Scene.escape
    (ready : s.Ready t) (rim : s.Rim t.bulk)
    (time : s.Law t s.Jtime 0) (mix : s.Law t s.Jxy s.gain) :
    s.Escape t := by
  have site {p : Probe s.d.zone} (e : p.rad ∈ outside) (h : s.Start p) : Site s p :=
    ⟨h, e.2⟩
  have start := (Test.compact_iff.mp ready.init).mono fun p h (e : p.rad ∈ outside) =>
    (site e (h e.1).1.toStart).initial (h e.1).2
  have stop := (Test.compact_iff.mp ready.last).mono fun p h (e : p.rad ∈ outside) =>
    (site e (h e.1).toStart).endpoint (h e.1).full
  have gain := (Test.compact_iff.mp ready.bulk).mono fun p h (e : p.rad ∈ outside) =>
    (site e (h e.1).toStart).bulk_gain
  have drop : Dark t.slice (charge s.Jtime) → Dark t.slice (charge s.Jxy) :=
    fun d => (stop.and d).mono fun _ hp e => ((hp.1 e).2 (hp.2 e)).1

  obtain ⟨P,cost,pay⟩ := payment ready rim
  obtain ⟨dark_time,dark_gain⟩ := clear_exterior
    (accounts time (start.mono fun _ h e => (h e).1))
    (stop.mono fun _ h e => (h e).1)
    (accounts mix (start.mono fun _ h e => (h e).2))
    (gain.mono fun _ h e => (h e).1)
    drop cost pay

  constructor
  · refine Test.compact_iff.mpr ((gain.and dark_gain).mono fun p hp r => ?_)
    have m (l : p.rad < 1/2) := (hp.1 ⟨r,l⟩).2 (hp.2 ⟨r,l⟩)
    exact ⟨fun l => (m l).x l, fun l => (m l).y l⟩
  · exact Test.compact_iff.mpr ((stop.and dark_time).mono fun _ hp r l =>
      ((hp.1 ⟨r,l⟩).2 (hp.2 ⟨r,l⟩)).2)

end Ends

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C
