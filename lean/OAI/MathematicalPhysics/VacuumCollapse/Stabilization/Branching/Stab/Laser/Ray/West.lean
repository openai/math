module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Jacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

open scoped Names

open_stabilization_methods

/-!
# Short road through the shrinking zone

From a full fleet one can construct the shrinking-side jacket. Its age is
the chamber time of the *fundamental* visit, giving exact time advance;
this age is not bounded below in general. On closed periodic pieces of
the good region the rays have bounded age and all label-chart costs are
bounded.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set Filter Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next SmoothBranching.Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

variable {n : ℕ}

private def number (f : Fleet n) (x : Sp) : ℤ :=
  Classical.epsilon fun k => ∃ i s l, f.Echo i k s l x

open Classical in
public def coat (f : Fleet n) : Beam where
  ρ x := if x ∈ f.lanes then trim (f.size (f.label x)) else 14
  φ x := if x ∈ f.lanes then amp (f.size (f.label x)) * f.phase x else 0
  age x := if x ∈ f.lanes then
    amp (f.size (f.label x)) * (x 0 - f.step (number f x) 0) else 0

namespace Fleet
open SmoothBranching.Stab.Laser.Ray.Fleet
namespace Full
open SmoothBranching.Extensions
open SmoothBranching.Stab.Laser.Ray.Fleet.Full

variable {f : Fleet n} {m : ℕ} {red : Set Sp} (H : f.Full m red)
variable {x : Sp} {i : Fin n} {k : ℤ} {s : Half} {l : Label}

theorem wears (f : Fleet n) : Wears f (coat f) where
  lane h := by simp [coat, h]
  bare _ h := by simp [coat, h]

include H

lemma number_eq (e : f.Echo i k s l x) : number f x = k := by
  obtain ⟨_, _, _, e'⟩ := (Classical.epsilon_spec (p := fun k => ∃ i s l, f.Echo i k s l x)
    ⟨_, _, _, _, e⟩)
  exact (H.unique e' e).2.1

lemma age_eq (e : f.Echo i k s l x) :
    (coat f).age x = amp (f.size (f.label x)) * (x 0 - f.step k 0) := by
  simp only [coat, ite_eq_left e.lanes, H.number_eq e]

lemma periodic_step (x : Sp) (j : ℤ) :
    (coat f).ρ (x + f.step j) = (coat f).ρ x ∧
    (coat f).φ (x + f.step j) = (coat f).φ x ∧
    (coat f).age (x + f.step j) = (coat f).age x := by
  by_cases h : x ∈ f.lanes
  · obtain ⟨_, _, _, e⟩ := label_spec h
    have e' := e.add j
    rw [((wears f).lane h).1, ((wears f).lane h).2, ((wears f).lane e'.lanes).1,
      ((wears f).lane e'.lanes).2, H.age_eq e, H.age_eq e', label_add, phase_add,
      step_add, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    exact ⟨rfl, rfl, rfl⟩
  · have h' : x + f.step j ∉ f.lanes := fun e => h (by simpa using add_mem_lanes e (-j))
    simp [coat, h, h']

lemma periodic : BeamPer (coat f) f.P := by
  have e : tx f.P 0 = f.step 1 := by simp [step]
  constructor <;> rw [e]
  · exact fun x => (H.periodic_step x 1).1
  · exact fun x => (H.periodic_step x 1).2.1
  · exact fun x => (H.periodic_step x 1).2.2

/-! ## Transported labels -/

lemma one : (1 : ℕ∞ω) ≤ m := (by decide : (1 : ℕ∞ω) ≤ 3).trans H.smooth.order

lemma dne : (m : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le H.one).ne'

lemma labelCD (hx : x ∈ f.lanes) : ContDiffAt ℝ m f.label x :=
  H.smooth.label hx (f.lanes_subset_field hx)

lemma lock0 (e : f.On i s l x) :
    fderiv ℝ f.label x (f.nullVec x) = 0 := by
  have d := H.place_deriv e.toPass
  have lck : HasDerivAt (f.label ∘ f.place i l) 0 (x 0) := by
    apply (hasDerivAt_const (x 0) l).congr_of_eventuallyEq
    have near := (H.pass_open i s).mem_nhds (show (l, x 0) ∈ _ from e.toPass)
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (show ∀ᶠ z : Label × ℝ in 𝓝 (l, x 0), f.Pass i s z.1 z.2 from near)] with t h
    exact H.toGeometry.on_label h.on
  have cd := H.labelCD e.lanes
  rw [← e.eq] at cd
  have eq := ((cd.differentiableAt H.dne).hasFDerivAt.comp_hasDerivAt _ d).unique lck
  rw [e.eq, velocity, map_smul] at eq
  exact (smul_eq_zero_iff_right (inv_ne_zero (H.toGeometry.nullVec_pos e.lanes).ne')).mp eq

omit H in
lemma k_period (x : Sp) (j : ℤ) : f.k (x + f.step j) = f.k x := by
  funext i
  rw [Fleet.k, grad, pd, ← fderiv_comp_add_right,
    show (fun y => f.phase (y + f.step j)) = f.phase from funext fun y => f.phase_add y j]
  rfl

lemma lock (hx : x ∈ f.lanes) : fderiv ℝ f.label x (f.nullVec x) = 0 := by
  obtain ⟨_, j, _, _, e⟩ := hx
  change f.On _ _ _ (x - f.step j) at e
  rw [← sub_add_cancel x (f.step j), nullVec, k_period, H.per e.field,
    ← fderiv_comp_add_right,
    show (fun y => f.label (y + f.step j)) = f.label from funext fun y => f.label_add y j]
  exact H.lock0 e

omit H in
lemma inv_jac_per (x : Sp) (j : ℤ) :
    jacmat f.inv (x + f.step j) = jacmat f.inv x := by
  have e : (fun y => f.inv (y + f.step j)) = (fun y => f.inv y + f.step j) := by
    funext y
    rw [Fleet.inv, Fleet.inv, label_add, Label.pack, Label.pack, Pi.add_apply, step, ← tx_add, add_zero]
    rfl
  ext
  rw [jacmat_apply, pd, ← fderiv_comp_add_right, e, fderiv_add_const]
  rfl

lemma inv_jac_ne (hx : x ∈ f.lanes) : (jacmat f.inv x).det ≠ 0 := by
  obtain ⟨_, j, _, _, e⟩ := hx
  change f.On _ _ _ (x - f.step j) at e
  rw [← sub_add_cancel x (f.step j), inv_jac_per]
  have cd := H.smooth.map e e.field
  rw [← H.toGeometry.inv_eq e] at cd
  have eq := congrArg Matrix.det (H.toGeometry.germ_map_inv e).jacmat_eq
  rw [jacmat_comp (cd.differentiableAt H.dne)
    ((H.smooth.inv e.lanes e.field).differentiableAt H.dne), Matrix.det_mul,
    jacmat_id, Matrix.det_one] at eq
  exact right_ne_zero_of_mul (eq.symm ▸ one_ne_zero)

/-! ## Age and optics -/

lemma ageCD (hx : x ∈ f.field) (he : x ∈ f.exterior) (hs : x ∉ red) :
    ContDiffAt ℝ m (coat f).age x := by
  by_cases hl : x ∈ f.lanes
  · obtain ⟨_, j, _, e⟩ := label_spec hl
    have c := f.cd_size.contDiffAt.comp x (H.labelCD hl)
    exact (((cd_amp (m := (m : ℕ∞))).contDiffAt.comp x c).mul
      ((contDiff_apply ℝ ℝ 0).contDiffAt.sub contDiffAt_const)).congr_of_eventuallyEq
      ((H.near e).mono fun _ hy => H.age_eq hy)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [H.toGeometry.off_ext hx (H.finite ⟨hx, hs⟩) he hl
      (c := 14) (by norm_num)] with y h
    by_cases l : y ∈ f.lanes
    · simp only [coat, ite_eq_left l, amp_large (h l).le, zero_mul]
    · simp only [coat, ite_eq_right l]

omit H in
lemma clear (hx : x ∈ f.field) (low : (coat f).ρ x < 13) : x ∈ f.lanes :=
  ((wears f).clear hx low.le).1

lemma small_near (hx : x ∈ f.field) (low : (coat f).ρ x < 13) :
    ∀ᶠ y in 𝓝 x, y ∈ f.lanes ∧ f.size (f.label y) ≤ 13 := by
  obtain ⟨l, t⟩ := ((wears f).lt hx le_rfl).mp low
  have c := f.cd_size.contDiffAt.comp x (H.labelCD l)
  exact (H.toGeometry.lanes_open.eventually_mem l).and
    ((c.continuousAt.eventually (eventually_lt_nhds t)).mono fun _ h => h.le)

lemma phaseGrad (hx : x ∈ f.field) (low : (coat f).ρ x < 13) :
    grad (coat f).φ x = f.k x := by
  have eq : (coat f).φ =ᶠ[𝓝 x] f.phase :=
    (H.small_near hx low).mono fun _ h => ((wears f).low h.1 h.2).2
  funext i
  rw [grad, pd, eq.fderiv_eq]
  rfl

lemma duration (hx : x ∈ f.field) (low : (coat f).ρ x < 13) (v : Sp) :
    fderiv ℝ (coat f).age x v = v 0 := by
  obtain ⟨_, j, _, e⟩ := label_spec (clear hx low)
  have eq : (coat f).age =ᶠ[𝓝 x] fun y => y 0 - f.step j 0 := by
    filter_upwards [H.near e, H.small_near hx low] with y e h
    rw [H.age_eq e, amp_small h.2, one_mul]
  rw [eq.fderiv_eq, fderiv_sub_const, fderiv_apply differentiableAt_id, fderiv_fun_id]
  rfl

lemma west (hx : x ∈ f.field) (he : x ∈ f.exterior) (hs : x ∉ red) :
    At (coat f) f.g m x := by
  obtain ⟨c, p⟩ := (wears f).cd H.toGeometry hx (H.finite ⟨hx, hs⟩) he H.labelCD
  refine ⟨c, p, H.ageCD hx he hs, ?_, fun low => ?_, fun low => ?_, fun low => ?_⟩
  · by_cases l : x ∈ f.lanes
    · rw [((wears f).lane l).1]
      exact (le_min (by unfold size; positivity) (by norm_num)).trans trim_ge
    · rw [((wears f).bare hx l).1]; norm_num
  · rw [H.phaseGrad hx low]; exact H.wav (clear hx low)
  · have eq : (coat f).ρ =ᶠ[𝓝 x] f.size ∘ f.label :=
      (H.small_near hx low).mono fun _ h => ((wears f).low h.1 h.2).1
    rw [H.phaseGrad hx low, eq.fderiv_eq,
      fderiv_comp _ (f.cd_size.contDiffAt.differentiableAt H.dne)
        ((H.labelCD (clear hx low)).differentiableAt H.dne),
      ContinuousLinearMap.comp_apply, ← nullVec, H.lock (clear hx low), map_zero]
  · rw [H.duration hx low, H.phaseGrad hx low]
    exact H.toGeometry.nullVec_pos (clear hx low)

/-! ## Uniform costs -/

def coord (f : Fleet n) : Sp → V 3 :=
  fun x => tx (f.label x).1 (f.label x).2

omit H in
lemma coord_per (x : Sp) (j : ℤ) : coord f (x + f.step j) = coord f x := by
  rw [coord, label_add]
  rfl

lemma coordCD (l : x ∈ f.lanes) : ContDiffAt ℝ m (coord f) x :=
  (H.labelCD l).fst.tx (H.labelCD l).snd

lemma coord_lock (l : x ∈ f.lanes) :
    fderiv ℝ (coord f) x (f.nullVec x) = 0 := by
  change fderiv ℝ ((fun z : Label => tx z.1 z.2) ∘ f.label) x _ = 0
  rw [fderiv_comp _ ((contDiffAt_fst.tx contDiffAt_snd).differentiableAt H.dne)
    ((H.labelCD l).differentiableAt H.dne), ContinuousLinearMap.comp_apply, H.lock l, map_zero]

abbrev factor (f : Fleet n) (x : Sp) : ℝ := (-(f.g x)⁻¹ 0 0)⁻¹
abbrev speed (f : Fleet n) (x : Sp) : ℝ := -factor f x * f.nullVec x 0

lemma factor_ne (hx : x ∈ f.field) : factor f x ≠ 0 :=
  inv_ne_zero (neg_ne_zero.mpr (H.reg hx).sliced.inv_neg.ne)

lemma speed_ne (l : x ∈ f.lanes) : speed f x ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (H.factor_ne (f.lanes_subset_field l)))
    (H.toGeometry.nullVec_pos l).ne'

lemma speed_per (hx : x ∈ f.field) (j : ℤ) : speed f (x + f.step j) = speed f x := by
  simp only [speed, factor, nullVec, H.per hx, k_period]

lemma speed_ct (l : x ∈ f.lanes) : ContinuousAt (speed f) x := by
  have hx := f.lanes_subset_field l
  have hn := (H.reg hx).sliced.inv_neg.ne
  have det : (f.g x).det ≠ 0 := by
    intro e
    apply hn
    rw [Matrix.inv_def, e, Ring.inverse_zero, zero_smul]
    rfl
  have hi := ((H.reg hx).cd.matrix_inv det).of_le (by decide : (0 : ℕ∞ω) ≤ 2)
  have hk : ContDiffAt ℝ 0 f.k x :=
    contDiffAt_pi.mpr fun i => (H.smooth.phase l hx).pd i (by rw [zero_add]; exact H.one)
  have fac : ContDiffAt ℝ 0 (factor f) x :=
    (hi.matrix_elem 0 0).neg.inv (neg_ne_zero.mpr hn)
  exact (fac.neg.mul (contDiffAt_pi.mp (hi.matrix_mulVec hk).neg 0)).continuousAt

def fee (f : Fleet n) (q : ℕ) (x : Sp) : ℝ :=
  let b := coat f
  max (-(b.age x)) (
    max
      (max (jnorm q b.ρ x) (jnorm q b.φ x))
      (max
        (max (jnorm q b.age x) (jnorm q (coord f) x))
        (max |speed f x|⁻¹ |(jacmat f.inv x).det|⁻¹))
      / Real.exp (Tiny q * b.age x))

variable {q : ℕ}

lemma fee_ct (le : q ≤ m) (hx : x ∈ f.field) (he : x ∈ f.exterior) (hs : x ∉ red)
    (low : (coat f).ρ x < 13) : ContinuousAt (fee f q) x := by
  have le' : (q : ℕ∞ω) ≤ m := by exact_mod_cast le
  have a := H.west hx he hs
  have l := clear hx low
  have d := ((H.smooth.inv l hx).jacmat
    (by rw [zero_add]; exact H.one : (0 : ℕ∞ω) + 1 ≤ m)).matrix_det.continuousAt
  refine a.cd_age.continuousAt.neg.max (ContinuousAt.div ?_
    (continuousAt_const.mul a.cd_age.continuousAt).rexp (Real.exp_ne_zero _))
  exact (((a.cd_ρ.of_le le').continuousAt_jnorm).max
    (a.cd_φ.of_le le').continuousAt_jnorm).max <|
    ((a.cd_age.of_le le').continuousAt_jnorm.max
      ((H.coordCD l).of_le le').continuousAt_jnorm).max <|
      ((H.speed_ct l).abs.inv₀ (abs_ne_zero.mpr (H.speed_ne l))).max
      (d.abs.inv₀ (abs_ne_zero.mpr (H.inv_jac_ne l)))

lemma fee_per (hx : x ∈ f.field) (j : ℤ) : fee f q (x + f.step j) = fee f q x := by
  have jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Sp → E}
      (hp : Function.Periodic p (f.step j)) :
      jnorm q p (x + f.step j) = jnorm q p x := by
    rw [← jnorm_comp_add_right, funext hp]
  unfold fee
  dsimp only
  rw [jet (fun y => (H.periodic_step y j).1), jet (fun y => (H.periodic_step y j).2.1),
    jet (fun y => (H.periodic_step y j).2.2), (H.periodic_step x j).2.2,
    jet (fun y => coord_per y j), H.speed_per hx, inv_jac_per]

variable {A : Set Sp} {a : Met}
variable (sit : ∀ x ∈ closure A, x ∈ f.field ∧ x ∈ f.exterior ∧ x ∉ red)
include sit

lemma west_closure (x) (hx : x ∈ closure A) : At (coat f) f.g m x :=
  H.west (sit x hx).1 (sit x hx).2.1 (sit x hx).2.2

lemma closed (r : ℝ) : IsClosed {x ∈ closure A | (coat f).ρ x ≤ r} :=
  isClosed_closure.isClosed_le
    (fun x hx => (H.west_closure sit x hx).cd_ρ.continuousAt.continuousWithinAt)
    continuousOn_const

lemma cheap (le : q ≤ m) (per : Function.Periodic (· ∈ A) (tx f.P 0)) :
    ∃ C > 0, ∀ x ∈ closure A, (coat f).ρ x < 10 → fee f q x ≤ C := by
  let K := {x ∈ closure A | (coat f).ρ x ≤ 10} ∩ {x | x 0 ∈ Icc 0 f.P}
  have kc : IsCompact K := by
    refine (isCompact_closedBall 0 (max f.P f.radI)).of_isClosed_subset
      ((H.closed sit 10).inter (isClosed_Icc.preimage (continuous_apply _))) ?_
    rintro x ⟨⟨hx, -⟩, t⟩
    rw [mem_closedBall_zero_iff, ← tx_sp x, norm_tx, Real.norm_eq_abs, abs_of_nonneg t.1]
    exact max_le_max t.2 ((norm_le_rad _).trans (le_of_lt (sit x hx).1))
  have ct : ContinuousOn (fee f q) K := by
    rintro x ⟨⟨hx, l⟩, -⟩
    obtain ⟨hf, he, hs⟩ := sit x hx
    exact (H.fee_ct le hf he hs (l.trans_lt (by norm_num))).continuousWithinAt
  obtain ⟨C, h⟩ := (kc.image_of_continuousOn ct).bddAbove
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun x hx hl => ?_⟩
  obtain ⟨j, hj⟩ := (existsUnique_add_zsmul_mem_Ico H.P_pos (x 0) 0).exists
  rw [zero_add, zsmul_eq_mul] at hj
  have add : MapsTo (· + f.step j) A A := by
    intro y hy
    rw [show f.step j = j • tx f.P 0 by
          rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]; rfl]
    exact (per.zsmul j y).symm.mp hy
  rw [← H.fee_per (sit x hx).1 j]
  refine le_trans (h ⟨_, ?_, rfl⟩) (le_max_left ..)
  exact ⟨⟨add.closure (continuous_id.add continuous_const) hx,
    (H.periodic_step x j).1.le.trans hl.le⟩, hj.1, hj.2.le⟩

variable (eq : EqOn a (beamSymbol f.g) (closure A))
include eq

lemma valid (le : q ≤ m) : (coat f).Valid A a f.P q :=
  H.periodic.valid le (H.west_closure sit)
    (fun x hx => ⟨_, H.factor_ne (sit x hx).1, eq hx⟩)

lemma paved (le : q ≤ m) {C : ℝ} (ha : x ∈ closure A) (low : (coat f).ρ x < 13)
    (c : fee f q x ≤ C) :
    (coat f).Paved a (coord f) q (Tiny q) C x := by
  have le' : (q : ℕ∞ω) ≤ m := by exact_mod_cast le
  have p := H.west_closure sit x ha
  have hx := (sit x ha).1
  have l := clear hx low
  have v : (coat f).vec a x = (-factor f x) • f.nullVec x := by
    rw [Beam.vec, eq ha, beamSymbol, H.phaseGrad hx low, Matrix.smul_mulVec]
    exact (neg_smul_neg _ _).symm
  rw [fee, max_le_iff, div_le_iff₀ (Real.exp_pos _)] at c
  simp only [max_le_iff] at c
  obtain ⟨c₀, ⟨cρ, cφ⟩, ⟨ca, cc⟩, ct, cd⟩ := c
  refine {
    toOptical := p.optical low ⟨_, H.factor_ne hx, eq ha⟩
    cd_ρ := p.cd_ρ.of_le le'
    cd_φ := p.cd_φ.of_le le'
    cd_age := p.cd_age.of_le le'
    cd_L := (H.coordCD l).of_le le'
    nonneg := p.nonneg
    age := neg_le.mp c₀
    lifetime := H.duration hx low _
    station := by rw [v, map_smul, H.coord_lock l, smul_zero]
    phase := ((wears f).clear hx low.le).2.2.symm
    j_ρ := cρ
    j_φ := cφ
    j_age := ca
    j_L := cc
    time := by rw [v]; exact ct
    det_ne := H.inv_jac_ne l
    det := cd }

omit sit eq in
public theorem jacket : Jacket f (coat f) m red where
  toWears := wears f
  toBeamPer := H.periodic
  west := H.west
  west_road {q} le {A B a} per sub sit eq := by
    refine ⟨H.valid sit eq le, H.valid
      (fun _ h => sit _ (closure_mono sub h)) (eq.mono (closure_mono sub)) le,
      fun r _ M => ?_, ?_⟩
    · simp_rw [← and_assoc]
      exact (H.closed sit r).isClosed_le
        (fun x hx => (H.west_closure sit x hx.1).cd_age.continuousAt.continuousWithinAt)
        continuousOn_const
    · obtain ⟨C, pos, c⟩ := H.cheap sit le per
      refine ⟨_, C, pos, ?_, fun x hx low =>
        H.paved sit eq le hx (low.trans (by norm_num)) (c x hx low)⟩
      rw [show tx f.P 0 = f.step 1 by simp [step]]
      exact fun x => coord_per x 1

end Full
end Fleet

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
