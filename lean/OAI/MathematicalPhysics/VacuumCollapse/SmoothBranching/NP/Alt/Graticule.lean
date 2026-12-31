module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GeometryLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Quiet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Aspect
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Latitude and static anchor for the spatial-end model

There are three steps: local frame change,
rates by smooth profiles, and aspect identification in the reference solution.
We stay in the same marking throughout (including angular labels).

Relate the cone frame slots to radial and angular derivatives in the y-chart.
This will let us use the original marking (parametrized by all of the round
sphere), keeping the exact radiality of one slot, without
having to transform aspect formulas under changes of marking.

Here d is the radial scale, U is to define a rose, α is scaled marked time:

    y = d s U(n),   p = (α(s,n) / d, n),

with `s` an auxiliary parameter near 1. Differentiating the marking
relation at `s=1` gives formulas for all tangential slots; the last slot
then follows algebraically.

For such parametrizations smooth in the mass and entropy parameters
(`Dial`) we identify the resulting zero-scale frame as a valid rose
and prove `Latitude`: matching at the cone in this frame is accurate
to order 0.62, with *exact* radiality on the generator slot.

Then we build this dial for the reference marking from `News.R` and
rig from `News.Geometry`. We also read off two mass-aspect slots via
`Static.Aspect`: any compatible charges have the expected static values
(`Charge.Static`). This last step gives an anchor for comparing perturbed
charges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Graticule

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set News Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Marking at a cut -/

section
open Ultra.Extensions

/-- The marked label. -/
def P (d : ℝ) (α : V 4 → ℝ) (x : V 4) : V 4 :=
  tx (d⁻¹ * α x) (sp x)

/-- The spatial-chamber coordinate. -/
def Y (d : ℝ) (U : V 3 → V 4) (x : V 4) : V 4 :=
  d • (x 0 • U (sp x))

/-- Generator slot scalar at s=1. -/
def a (α : V 4 → ℝ) (n : V 3) : ℝ :=
  (pd 0 α (tx 1 n))⁻¹

def L (U : V 3 → V 4) (α : V 4 → ℝ) (n : V 3) : V 4 :=
  a α n • U n

def E (U : V 3 → V 4) (α : V 4 → ℝ) (n : V 3) (i : Fin 3) : V 4 :=
  da3 i U n - da i α (tx 1 n) • L U α n

/-- The point at s=1 is matched, including germs; slots not yet matched. -/
structure Cut (r : Rig) (k : Reference) (U : V 3 → V 4) (d : ℝ) (α : V 4 → ℝ)
    (n : V 3) : Prop where
  rig : r.Good
  par : Parametrizes k.z
  round : Round r.g0 r.Ω0 k.z k.w k.v
  hd : 0 < d
  hn : n ∈ sky
  dfU : DifferentiableAt ℝ U n
  dfα : DifferentiableAt ℝ α (tx 1 n)
  pos : 0 < pd 0 α (tx 1 n)
  mem : d • U n ∈ r.buffer
  germ : k.z ∘ P d α =ᶠ[𝓝[cyl] tx 1 n] r.YZ ∘ Y d U
  weight : k.w (P d α (tx 1 n)) = d⁻¹

section
variable {r : Rig} {k : Reference} {U : V 3 → V 4} {d : ℝ} {α : V 4 → ℝ} {n : V 3}

lemma P_sp : sp (P d α (tx 1 n)) = n := by simp [P]
lemma P_q : q (P d α (tx 1 n)) = q (tx 1 n) := by simp [q, P_sp]
lemma Y_eq : Y d U (tx 1 n) = d • U n := by simp [Y]

def seed0 : V 4 := Pi.single 0 1

lemma tx_time (t : ℝ) : tx t 0 = t • seed0 := by
  rw [seed0, ← tx_single_zero, ← tx_smul, smul_zero, mul_one]

namespace Cut
open scoped TangentTactic

variable (h : Cut r k U d α n)
include h

lemma base : tx 1 n ∈ cyl := tx_mem_cyl.mpr h.hn
lemma pmem : P d α (tx 1 n) ∈ cyl := by rw [mem_cyl, P_sp]; exact h.hn

lemma point : k.z (P d α (tx 1 n)) = r.YZ (d • U n) := by
  rw [← Y_eq]
  exact h.germ.self_of_nhdsWithin h.base

lemma zmem : k.z (P d α (tx 1 n)) ∈ scri := (h.par.bij.mapsTo h.pmem).1

lemma a_pos : 0 < a α n := inv_pos.mpr h.pos

lemma rb : RoundAt r.g0 r.Ω0 k.z k.w k.v (P d α (tx 1 n)) := h.round _ h.pmem

lemma dfz : DifferentiableAt ℝ k.z (P d α (tx 1 n)) :=
  (h.par.cd _ h.pmem).differentiableAt (by simp)

lemma dfYZ : DifferentiableAt ℝ r.YZ (d • U n) :=
  (h.rig.cd_YZ _ h.mem).differentiableAt (by simp)

lemma dfYZ' : DifferentiableAt ℝ r.YZ (Y d U (tx 1 n)) := by rw [Y_eq]; exact h.dfYZ

/-- Infinitesimal version of the marking germ, on generators and angle fields. -/
lemma relation {v : V 4} (hv : v = Pi.single 0 1 ∨ ∃ i, v = ea i (tx 1 n)) :
    fderiv ℝ k.z (P d α (tx 1 n)) (tx (d⁻¹ * fderiv ℝ α (tx 1 n) v) (sp v)) =
      fderiv ℝ r.YZ (d • U n) (d • (v 0 • U n + fderiv ℝ U n (sp v))) := by
  have t : HasTan (tx 1 n) v (P d α) (tx (d⁻¹ * fderiv ℝ α (tx 1 n) v) (sp v)) := by
    unfold P
    tangent_deriv
    · simp
    · exact h.dfα
  have u : HasTan (tx 1 n) v (Y d U) (d • (v 0 • U n + fderiv ℝ U n (sp v))) := by
    unfold Y
    tangent_deriv
    · simp
    · rw [sp_tx]; exact h.dfU
  have f := t.comp (.of_diff h.dfz)
  have g := u.comp (.of_diff h.dfYZ')
  rw [← Y_eq, ← f.eq, ← g.eq]
  rcases hv with rfl | ⟨i, rfl⟩
  · exact pd0_congr h.base h.germ f.diff g.diff
  · exact da_congr h.base h.germ f.diff g.diff i

/-! Read off the time slot, then use it to decipher the angle slots. -/

lemma time :
    pd 0 k.z (P d α (tx 1 n)) = d^2 • fderiv ℝ r.YZ (d • U n) (L U α n) := by
  have hh := h.relation (.inl rfl)
  rw [sp_single_zero, tx_time, map_smul, map_zero, add_zero, Pi.single_eq_same,
    one_smul, map_smul] at hh
  change (d⁻¹ * pd 0 α (tx 1 n)) • pd 0 k.z (P d α (tx 1 n)) = _ at hh
  have hz := (mul_pos (inv_pos.mpr h.hd) h.pos).ne'
  rw [← inv_smul_smul₀ hz (pd 0 k.z (P d α (tx 1 n))), hh, L, a, map_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_inv, inv_inv]
  ring

lemma angle (i) :
    da i k.z (P d α (tx 1 n)) = d • fderiv ℝ r.YZ (d • U n) (E U α n i) := by
  have hp (a : ℝ) : tx a (sp (ea i (tx 1 n))) =
      ea i (P d α (tx 1 n)) + a • seed0 := by
    rw [ea, ea, ← tx_time, ← tx_add, zero_add, add_zero, P_q, sp_tx]
  have hsp : sp (ea i (tx 1 n)) = (proj n).col i := by
    simp only [ea, sp_tx, proj, q]
    rfl
  have hh := h.relation (.inr ⟨i, rfl⟩)
  rw [hp, hsp, ea_zero, zero_smul, zero_add, ← da3,
    map_add, map_smul, map_smul, ← da, ← da] at hh
  change da i k.z (P d α (tx 1 n)) + _ • pd 0 k.z (P d α (tx 1 n)) = _ at hh
  rw [h.time, smul_smul] at hh
  rw [eq_sub_of_add_eq hh, E, map_sub, map_smul, smul_sub, smul_smul]
  have hd := h.hd.ne'
  rw [show d⁻¹ * da i α (tx 1 n) * d ^ 2 = d * da i α (tx 1 n) by field_simp]

/-! The last slot is algebraic. Indeed the dropped scale factors (d²
for generator, d for angular slots) are precisely those needed to make
this a null frame in the original y-chart. Thus the matching last slot
just completes the frame; use the standard formula from a seed. -/

lemma bil_eq (v w : V 4) :
    bil (yMetric r r.A0 (d • U n)) v w =
      bil (r.g0 (k.z (P d α (tx 1 n)))) (fderiv ℝ r.YZ (d • U n) v) (fderiv ℝ r.YZ (d • U n) w) := by
  rw [h.point, yMetric, Rig.g0, bil_pull, jacmat_mulVec, jacmat_mulVec]

lemma dfΩ : DifferentiableAt ℝ r.Ω0 (k.z (P d α (tx 1 n))) := by
  have hi := h.rig.cd_I0 _ (h.rig.sub (h.rig.lower h.zmem))
  exact differentiableAt_pi.mp (hi.differentiableAt (by simp)) 0

lemma dΩ (v) :
    fderiv ℝ (yScale r r.I0) (d • U n) v =
      fderiv ℝ r.Ω0 (k.z (P d α (tx 1 n))) (fderiv ℝ r.YZ (d • U n) v) := by
  change fderiv ℝ (r.Ω0 ∘ r.YZ) _ _ = _
  rw [fderiv_comp _ (h.point ▸ h.dfΩ) h.dfYZ, ContinuousLinearMap.comp_apply, h.point]

lemma gradient (v) :
    fderiv ℝ (yScale r r.I0) (d • U n) v = d * bil (yMetric r r.A0 (d • U n)) (L U α n) v := by
  rw [h.dΩ, h.rb.gradient, h.bil_eq, h.weight, h.time, bil_smul_left, ← mul_assoc]
  have hd := h.hd.ne'
  rw [show d⁻¹ * d^2 = d by field_simp]

lemma zero : r.Ω0 ∘ k.z =ᶠ[𝓝[cyl] P d α (tx 1 n)] 0 :=
  eventually_mem_nhdsWithin.mono fun _ hz => h.rig.zero _ (h.par.bij.mapsTo hz).1

lemma ll : bil (yMetric r r.A0 (d • U n)) (L U α n) (L U α n) = 0 := by
  have hh := pd0_congr h.pmem h.zero (h.dfΩ.comp _ h.dfz) (by fun_prop)
  rw [pd_comp h.dfΩ h.dfz, h.time, map_smul, ← h.dΩ, h.gradient] at hh
  simpa [pd, h.hd.ne'] using hh

lemma le (i) : bil (yMetric r r.A0 (d • U n)) (L U α n) (E U α n i) = 0 := by
  have hh := da_congr h.pmem h.zero (h.dfΩ.comp _ h.dfz) (by fun_prop) i
  rw [da, fderiv_comp _ h.dfΩ h.dfz, ContinuousLinearMap.comp_apply,
    ← da, h.angle, map_smul, ← h.dΩ, h.gradient] at hh
  simpa [da, h.hd.ne'] using hh

lemma ld (i) : bil (yMetric r r.A0 (d • U n)) (L U α n) (da3 i U n) = 0 := by
  simpa only [E, bil_sub_right, bil_smul_right, h.ll, mul_zero, sub_zero] using h.le i

lemma Ω_da (i) : fderiv ℝ (yScale r r.I0) (d • U n) (da3 i U n) = 0 := by
  rw [h.gradient, h.ld, mul_zero]

lemma ee (i j) : bil (yMetric r r.A0 (d • U n)) (E U α n i) (E U α n j) = q (tx 1 n) i j := by
  have he := h.rb.cut i j
  rw [h.weight, h.angle, h.angle, bil_smul_left, bil_smul_right, ← h.bil_eq, P_q] at he
  rwa [← mul_assoc d, ← mul_assoc, ← sq, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ h.hd.ne'), one_mul] at he

lemma unit : IsUnit (jacmat r.YZ (d • U n)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h.rig.det_YZ _ h.mem))

lemma screen : G.Screen (tx 1 n) (yMetric r r.A0 (d • U n)) (L U α n) (E U α n) := by
  refine ⟨h.base, (Cartan.isSymm_metric _).pull _, h.ll, h.le, h.ee, ?_⟩
  apply Matrix.mulVec_injective_of_isUnit h.unit
  rw [jacmat_mulVec, jacmat_mulVec, map_zero]
  apply smul_right_injective _ h.hd.ne'
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_comm d (sp (tx 1 n) _), ← h.angle]
  simpa only [P_sp, sp_tx, smul_zero] using da_tangent k.z h.pmem

lemma last (v : V 4) (hv : fderiv ℝ r.YZ (d • U n) v = k.v (P d α (tx 1 n))) :
    G.LastSlot (yMetric r r.A0 (d • U n)) (L U α n) (E U α n) v := by
  constructor
  · have he := h.rb.transverse
    rw [h.weight, h.time, bil_smul_right, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ h.hd.ne'), one_mul] at he
    rwa [h.bil_eq, hv]
  · intro i
    have he := h.rb.normal i
    rw [h.angle, bil_smul_right, mul_eq_zero, or_iff_right h.hd.ne'] at he
    rwa [h.bil_eq, hv]
  · rw [h.bil_eq, hv]
    exact h.rb.null

lemma matched [G.GAPI] (hs : bil (yMetric r r.A0 (d • U n)) seed0 (L U α n) ≠ 0) :
    Match r k d (d • U n) (P d α (tx 1 n)) (L U α n)
      (G.lastSlot (yMetric r r.A0 (d • U n)) (L U α n) (E U α n) seed0) (E U α n) := by
  refine ⟨h.point, h.weight, ?_, ?_, ?_⟩
  · rw [jacmat_mulVec, h.time]
  · intro i; rw [jacmat_mulVec, h.angle]
  let v := (jacmat r.YZ (d • U n))⁻¹ *ᵥ k.v (P d α (tx 1 n))
  have hv : fderiv ℝ r.YZ (d • U n) v = k.v (P d α (tx 1 n)) := by
    rw [← jacmat_mulVec]
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit),
      Matrix.one_mulVec]
  rw [G.GAPI.lastSlot_unique h.screen (G.GAPI.lastSlot_valid h.screen _ hs) (h.last v hv),
    jacmat_mulVec, hv]

end Cut

end

/-! ## Profiles through zero mass

We will use `End.Profile` smoothness in mass d·m with entropy as a
second parameter, where m > 0 is the fixed reference static mass.
It suffices to know this for g and α. -/

/-- A parametrization with clock and metric sampled on the ray, extended
through mass zero. The mass argument to `α` and `g` is the scaled mass. -/
structure Dial where
  m : ℝ
  U : V 3 → V 4
  α : ℝ → V 4 → ℝ
  g : ℝ → V 3 → Mat 4 4

/-- Sampling the spatial end. -/
structure Sample (base : V 3) (d : Hy ℝ) (n : Hy (V 3)) : Prop where
  sky : base ∈ News.sky
  near : Near (𝓝 base) n
  hn : Ev (n ∈ News.sky)
  pos : Ev (0 < d)
  small : d ≺ 1

namespace Dial

variable (D : Dial)

def spin (m : ℝ) (n : V 3) := pd 0 (D.α m) (tx 1 n)
def speed (m : ℝ) := a (D.α m)
def beam (m : ℝ) := L D.U (D.α m)
def slots (m : ℝ) := E D.U (D.α m)
def last (m : ℝ) (n : V 3) := G.lastSlot (D.g m n) (D.beam m n) (D.slots m n) seed0
def rose : Rose := ⟨D.U, D.last 0⟩

/-- Regularity of the two profiles, and data at zero mass. -/
structure Flat (n : V 3) : Prop where
  cd : ContDiffAt ℝ ∞ D.U n
  past : D.U n 0 < 0
  clock : End.Profile D.α 0 (tx 1 n)
  clock0 : D.α 0 =ᶠ[𝓝 (tx 1 n)] fun x => -(x 0)⁻¹
  tensor : End.Profile D.g 0 n
  tensor0 : D.g 0 n = eta 4

/-- When the profiles match the actual reference marking and geometry. -/
structure Tick (r : Rig) (k : Reference) (d : ℝ) (n : V 3) : Prop where
  cut : Cut r k D.U d (D.α (d * D.m)) n
  tensor : D.g (d * D.m) n = yMetric r r.A0 (d • D.U n)

/-- Regular profiles matching the reference for all samples at the spatial end. -/
structure Runs (r : Rig) (k : Reference) : Prop where
  rig : r.Good
  ref : k.Valid r
  mass : 0 < D.m
  angle : SkyDiffeo (fun n => dir (sp (D.U n)))
  flat : ∀ n ∈ sky, D.Flat n
  tick {base} {d : Hy ℝ} {n : Hy (V 3)} : Sample base d n → Ev (D.Tick r k d n)

/-! ### Slot profiles

The formulas only need one derivative on the clock and on U.
Build the slots including the transverse, as profiles themselves. -/

namespace Flat

variable {D} {n : V 3} (h : D.Flat n)
include h

lemma clock_start : D.α 0 (tx 1 n) = -1 := by rw [h.clock0.eq_of_nhds]; simp

lemma d_clock (v : V 4) : fderiv ℝ (D.α 0) (tx 1 n) v = v 0 := by
  rw [h.clock0.fderiv_eq]
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have ht : t (tx 1 n) = 1 := rfl
  have hf : HasDerivAt (fun r : ℝ => -r⁻¹) 1 (t (tx 1 n)) := by
    rw [ht]
    simpa using! (hasDerivAt_inv (one_ne_zero (α := ℝ))).neg
  have eq := DFunLike.congr_fun (hf.hasFDerivAt.comp _ t.hasFDerivAt).fderiv v
  change _ = (v 0) * 1 at eq
  rw [mul_one] at eq
  exact eq

lemma spin_start : D.spin 0 n = 1 := by rw [spin, pd, h.d_clock, Pi.single_eq_same]

lemma speed_start : D.speed 0 n = 1 := by rw [speed, a, ← spin, h.spin_start, inv_one]

lemma beam_start : D.beam 0 n = D.U n := by rw [beam, L, ← speed, h.speed_start, one_smul]

lemma slots_start : D.slots 0 n = D.rose.e n := by
  funext i
  rw [slots, E, da, h.d_clock, ea_zero, zero_smul, sub_zero]
  rfl

lemma seed_pos : 0 < bil (D.g 0 n) seed0 (D.beam 0 n) := by
  rw [h.tensor0, h.beam_start, bil_eta, seed0, Pi.single_eq_same, sp_single_zero,
    zero_dotProduct, one_mul, add_zero, neg_pos]
  exact h.past

variable [Static.API]

lemma dial_profile : End.Profile (fun m x => D.α m (tx 1 x)) 0 n :=
  End.Profile.comp (f := fun _ x => tx 1 x) h.clock (.fixed (contDiffAt_const.tx contDiffAt_id))

lemma map_profile : End.Profile (fun m x => fderiv ℝ (D.α m) (tx 1 x)) 0 n :=
  End.Profile.comp (f := fun _ x => tx 1 x) h.clock.fd
    (.fixed (contDiffAt_const.tx contDiffAt_id))

lemma spin_profile : End.Profile D.spin 0 n :=
  h.map_profile.post (fun f => f (Pi.single 0 1))
    (contDiffAt_id.clm_apply contDiffAt_const)

lemma speed_profile : End.Profile D.speed 0 n :=
  h.spin_profile.post (·⁻¹) (contDiffAt_id.inv (by change D.spin 0 n ≠ 0; rw [h.spin_start]; simp))

lemma beam_profile : End.Profile D.beam 0 n :=
  (h.speed_profile.zip (.fixed h.cd)).post (fun z => z.1 • z.2)
    (contDiffAt_fst.smul contDiffAt_snd)

lemma slots_profile : End.Profile D.slots 0 n := by
  have hp := h.map_profile.zip (h.beam_profile.zip (.fixed (contDiffAt_id (𝕜 := ℝ))))
  apply hp.post (fun z i =>
    da3 i D.U z.2.2 - z.1 (ea i (tx 1 z.2.2)) • z.2.1)
  refine contDiffAt_pi.mpr fun i => ?_
  have ce (t : ℝ) : ContDiffAt ℝ ∞ (fun y => ea i (tx t y)) n :=
    (cd_ea i).contDiffAt.comp n (contDiffAt_const.tx contDiffAt_id)
  have cp : ContDiffAt ℝ ∞ (fun y => (proj y).col i) n := by
    simpa only [ea, sp_tx, proj] using! (ce 0).sp
  have cd' : ContDiffAt ℝ ∞ (da3 i D.U) n :=
    (h.cd.fderiv_right (by decide)).clm_apply cp
  let x := (fderiv ℝ (D.α 0) (tx 1 n), D.beam 0 n, n)
  exact (cd'.comp x contDiffAt_snd.snd).sub ((contDiffAt_fst.clm_apply
    ((ce 1).comp x contDiffAt_snd.snd)).smul contDiffAt_snd.fst)

lemma last_profile : End.Profile D.last 0 n := by
  apply (h.tensor.zip (h.beam_profile.zip h.slots_profile)).post
    (fun z => G.lastSlot z.1 z.2.1 z.2.2 seed0)
  let x := (D.g 0 n, D.beam 0 n, D.slots 0 n)
  have cg : ContDiffAt ℝ ∞ Prod.fst x := contDiffAt_fst
  have cl : ContDiffAt ℝ ∞ (fun z => z.2.1) x := contDiffAt_snd.fst
  have ce := contDiffAt_pi.mp
    (show ContDiffAt ℝ ∞ (fun z => z.2.2) x from contDiffAt_snd.snd)
  have cs : ContDiffAt ℝ ∞ (fun _ => seed0) x := contDiffAt_const
  have ct := ((cg.bil cs cl).inv h.seed_pos.ne').smul cs
  have cu := ct.sub (ContDiffAt.sum (s := Finset.univ)
    (fun i _ => (cg.bil ct (ce i)).smul (ce i)))
  exact cu.sub (((cg.bil cu cu).div_const 2).smul cl)

end Flat
end Dial

/-! ### Slot limits

All slots therefore extend continuously and the null frame identities
pass to the limit. -/

variable {x : V 3} {d : Hy ℝ} {n : Hy (V 3)} {D : Dial}

lemma fixed_sample (hx : x ∈ sky) : ∃ δ : Hy ℝ, Sample x δ x := by
  obtain ⟨δ, h⟩ := exists_near (𝓝[>] (0:ℝ))
  exact ⟨@δ, hx, .const _, Eventually.of_forall fun _ => hx, h.mem_of_within,
    near_zero_iff.mp h.of_within⟩

lemma sample_some (hp : Ev (0 < d)) (hs : d ≺ 1) (hn : Ev (n ∈ sky)) :
    ∃ x, Sample x d n := by
  have c : IsCompact sky := isCompact_rad_eq _
  obtain ⟨x, hx, h⟩ := c.exists_near hn
  exact ⟨x, hx, h, hn, hp, hs⟩

lemma near_bil {g : Hy (Mat 4 4)} {u v : Hy (V 4)} {g₀ : Mat 4 4} {u₀ v₀ : V 4}
    (hg : Near (𝓝 g₀) g) (hu : Near (𝓝 u₀) u) (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (bil g₀ u₀ v₀)) (bil g u v) :=
  hg.tendsto.bil hu hv

namespace Sample

variable (s : Sample x d n)
include s

lemma near_d : Near (𝓝 0) d := near_zero_iff.mpr s.small

lemma scaled (m : ℝ) : Near (𝓝 (0, x)) (d * m, n) := by
  simpa only [zero_mul] using (s.near_d.mul (.const m)).prodMk s.near

variable [Static.API]

lemma by_profile {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (m : ℝ)
    {f : ℝ → V 3 → B} (hf : End.Profile f 0 x) :
    Near (𝓝 (f 0 x)) (f (d * m) n) :=
  (s.scaled m).map_nhds hf.continuous

lemma spin_pos (h : D.Flat x) : Ev (0 < D.spin (d * D.m) n) :=
  (s.by_profile D.m h.spin_profile).ev_pos (h.spin_start.symm ▸ zero_lt_one)

lemma tensor (h : D.Flat x) : Near (𝓝 (eta 4)) (D.g (d * D.m) n) :=
  h.tensor0 ▸ s.by_profile D.m h.tensor

lemma seed (h : D.Flat x) : Ev (bil (D.g (d * D.m) n) seed0 (D.beam (d * D.m) n) ≠ 0) :=
  (near_bil (s.by_profile D.m h.tensor) (.const _) (s.by_profile D.m h.beam_profile)).ev_ne
    (.const 0) h.seed_pos.ne'

end Sample

variable {r : Rig} {k : Reference}

namespace Dial.Tick

variable {y : V 3} {δ : ℝ} (t : D.Tick r k δ y)
include t

lemma screen : G.Screen (tx 1 y) (D.g (δ * D.m) y) (D.beam (δ * D.m) y)
    (D.slots (δ * D.m) y) := by
  rw [t.tensor]
  exact t.cut.screen

variable [G.GAPI]
variable (hs : bil (D.g (δ * D.m) y) seed0 (D.beam (δ * D.m) y) ≠ 0)
include hs

lemma valid_last : G.LastSlot (D.g (δ * D.m) y) (D.beam (δ * D.m) y)
    (D.slots (δ * D.m) y) (D.last (δ * D.m) y) :=
  G.GAPI.lastSlot_valid t.screen _ hs

lemma matched : Match r k δ (δ • D.U y) (tx (δ⁻¹ * D.α (δ * D.m) (tx 1 y)) y)
    (D.speed (δ * D.m) y • D.U y) (D.last (δ * D.m) y) (D.slots (δ * D.m) y) := by
  rw [last, t.tensor]
  rw [t.tensor] at hs
  have h := t.cut.matched hs
  rwa [P, sp_tx] at h

end Dial.Tick

namespace Dial.Runs

variable [Static.API] [G.GAPI] (g : D.Runs r k)
include g

lemma frame (hx : x ∈ sky) : D.rose.At x := by
  obtain ⟨δ, s⟩ := fixed_sample hx
  have h := g.flat _ hx
  have ht := s.tensor h
  have hb : Near (𝓝 (D.rose.U x)) (D.beam (δ * D.m) x) := by
    have w := s.by_profile D.m h.beam_profile
    rwa [h.beam_start] at w
  have he := s.by_profile D.m h.slots_profile
  rw [h.slots_start] at he
  have hl : Near (𝓝 (D.rose.N x)) (D.last (δ * D.m) x) := s.by_profile D.m h.last_profile
  have hc := g.tick s
  have hs := s.seed h
  refine ⟨h.past, (near_bil ht hb hb).eq_of_const ?_,
    fun i => (near_bil ht hb (he.apply i)).eq_of_const ?_, (near_bil ht hb hl).eq_of_const ?_,
    fun i j => (near_bil ht (he.apply i) (he.apply j)).eq_of_const ?_,
    fun i => (near_bil ht (he.apply i) hl).eq_of_const ?_, (near_bil ht hl hl).eq_of_const ?_⟩
  · filter_upwards [hc] with _ t using t.screen.ll
  · filter_upwards [hc] with _ t using t.screen.le i
  · filter_upwards [hc, hs] with _ t p
    rw [bil_comm t.screen.symm]
    exact (t.valid_last p).vl
  · filter_upwards [hc] with _ t
    simpa only [proj, q, sp_tx] using t.screen.ee i j
  · filter_upwards [hc, hs] with _ t p
    rw [bil_comm t.screen.symm]
    exact (t.valid_last p).ve i
  · filter_upwards [hc, hs] with _ t p using (t.valid_last p).vv

lemma valid : D.rose.Valid :=
  ⟨fun _ => g.frame, fun x hx => (g.flat x hx).cd,
    fun x hx => (g.flat x hx).last_profile.cd, g.angle⟩

end Dial.Runs

/-! ### Approximation

Read off from the profiles: the error is of size the entropy
parameter or better. -/

variable [Static.API]

lemma Sample.error {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (s : Sample x d n) {m : ℝ} (hm : 0 < m) {f : ℝ → V 3 → B}
    (hf : End.Profile f 0 x) :
    ‖f (d * m) n - f 0 n‖ ≲ d ^ (0.62 : ℝ) := by
  apply Bound.trans (Budget.bound_base.mp (profile_estimate hf s.near s.pos s.near_d hm.le).2.val)
  refine Bound.of_le (s.pos.mono fun h => Real.rpow_nonneg h.le _) ?_
  filter_upwards [s.pos, s.near_d.ev_lt (.const 1) zero_lt_one] with i h h'
  exact Real.rpow_le_rpow_of_exponent_ge h h'.le (by norm_num)

lemma Dial.Runs.latitude [G.GAPI] (g : D.Runs r k) : Latitude r k D.rose := by
  refine ⟨g.rig, g.ref, g.valid, ?_⟩
  intro d n hp hd hn
  obtain ⟨x, s⟩ := sample_some hp hd hn
  have h := g.flat _ s.sky
  refine ⟨d⁻¹ * D.α (d * D.m) (tx 1 n), D.speed (d * D.m) n, D.last (d * D.m) n,
    D.slots (d * D.m) n, ?_, ?_, ?_, s.error g.mass h.last_profile, ?_⟩
  · filter_upwards [g.tick s, s.seed h] with _ t p using t.matched p
  · refine Bound.trans (.of_abs_le ?_) (s.error g.mass h.dial_profile)
    filter_upwards [hp, hn] with _ dp m
    rw [← mul_assoc, mul_inv_cancel₀ dp.ne', one_mul,
      (g.flat _ m).clock_start, sub_neg_eq_add, Real.norm_eq_abs, abs_abs]
  · refine Bound.trans (.of_abs_le ?_) (s.error g.mass h.speed_profile)
    filter_upwards [hn] with _ m
    rw [(g.flat _ m).speed_start, Real.norm_eq_abs, abs_abs]
  · refine Bound.trans (.of_ev_eq ?_) (s.error g.mass h.slots_profile)
    filter_upwards [hn] with _ m
    rw [(g.flat _ m).slots_start]

end

/-! ## Building the dial

Compare static and vertex markings. The weights have a fixed angle-dependent
ratio; consequently the parameters have a fixed affine relation. Use this to
dial up vertex time on each ray through `U`, normalized so that the vertex
marking weight there is simply the reciprocal scale. -/

structure Terminal (r : Rig) (m : ℝ) : Prop where
  rig : r.Good
  mass : 0 < m
  clock : r.h = Leg.retTime m
  valid : ∀ y ∈ r.buffer, End.Valid m y
  metric : ∀ y ∈ r.buffer, yMetric r r.A0 y = End.G m y
  scale : ∀ y ∈ r.buffer, yScale r r.I0 y = End.omega m y

/-- Calibration for a marking of such an end. -/
structure Glass where
  m : ℝ
  κ : V 3 → ℝ
  offset : V 3 → ℝ
  χ : V 3 → V 3
  cap : ℝ

/-- On the cone, with strict gap margin. -/
structure Edge (r : Rig) (y : V 4) : Prop where
  radius : 0 < rad (sp y)
  cone : y 0 = -rad (sp y)
  margin : gap y < r.cap

namespace Edge
variable {r : Rig} {y : V 4} (e : Edge r y) (h : r.Good)
include e h

lemma high : y 0 < r.wall * rad (sp y) := by
  rw [e.cone]
  exact (neg_neg_of_pos e.radius).trans (mul_pos h.wall_pos e.radius)

lemma sector_mem : y ∈ sector r.wall r.cap :=
  ⟨⟨e.radius, e.cone.ge, (e.high h).le⟩, e.margin.le⟩

lemma buffer : y ∈ r.buffer := h.sector_subset (h.sector_wall (e.sector_mem h))
end Edge

namespace Glass
variable (g : Glass)

def u (R : ℝ) (n : V 3) := g.κ n * Leg.retTime g.m R + g.offset n

structure Calibrated (r : Rig) (k : Reference) : Prop extends Terminal r g.m where
  ref : k.Valid r
  round : Round r.g0 r.Ω0 k.z k.w k.v
  positive : ∀ n ∈ sky, 0 < g.κ n
  cd : ∀ n ∈ sky, ContDiffAt ℝ ∞ g.κ n
  cd_offset : ∀ n ∈ sky, ContDiffAt ℝ ∞ g.offset n
  maps : MapsTo g.χ sky sky
  cd_χ : ∀ n ∈ sky, ContDiffAt ℝ ∞ g.χ n
  left : LeftInvOn g.χ r.ψ sky
  right : LeftInvOn r.ψ g.χ sky
  cap_pos : 0 < g.cap
  late : ∀ n ∈ sky, ∀ R ∈ Ioo 0 g.cap, 1.4 * R < topTime →
    k.z (tx (g.u R n) n) = Vertex.put (Developed.tEnd R, n) ∧
    k.w (tx (g.u R n) n) = g.κ n / R

lemma make {r : Rig} {k : Reference} {m : ℝ} (h : Terminal r m) (hk : k.Valid r)
    (hr : Round r.g0 r.Ω0 k.z k.w k.v)
    {F : V 4 → Mat 6 6} (dev : Developed r.A0 r.I0 F) (hz : k.z = Vertex.param F)
    (hw : k.w = Vertex.weight F) :
    ∃ g : Glass, g.m = m ∧ g.Calibrated r k := by
  obtain ⟨a, ha, κ, l, H⟩ := dev.late h.rig.sky h.rig.stationary
  obtain ⟨χ, maps, cd, left, right⟩ := h.rig.sky.2.2
  refine ⟨⟨m, κ, l, χ, a⟩, rfl, h, hk, hr, fun n hn => (H n hn).1,
    fun n hn => (H n hn).2.1, fun n hn => (H n hn).2.2.1, maps, cd, left, right, ha, ?_⟩
  intro n hn R hR ht
  have mem : Developed.tEnd R ∈ Ioo 0 topTime :=
    ⟨sub_pos.mpr ht, sub_lt_self _ (mul_pos (by norm_num) hR.1)⟩
  obtain ⟨w, t⟩ := (H n hn).2.2.2 R hR
  dsimp only [u]
  rw [← h.clock, ← t, hz, hw, Vertex.weight, dev.param_left mem hn]
  exact ⟨rfl, w⟩

/-! ### The dial formula

Use stationary radius `d * size`, giving weight `1/(d*s)`. Use the
explicit scaling law for retarded time to write α, which is scaled
vertex time, in terms of scaled mass (recover d via the positive
original mass). This gives a profile indeed: the scaling law is only
invoked for matching, not needed to establish profile regularity. -/

def U (n : V 3) := g.κ n • tx (-1) (g.χ n)
def size (x : V 4) := x 0 * g.κ (sp x)
def α (m : ℝ) (x : V 4) :=
  g.κ (sp x) * Leg.retTime m (g.size x) + m / g.m * g.offset (sp x)

def dial : Dial := ⟨g.m, g.U, g.α, fun m n => End.G m (g.U n)⟩

lemma time (n) : g.U n 0 = -g.κ n := by simp [U]

lemma size_one (n) : g.size (tx 1 n) = g.κ n := by simp [size]

variable {g} {r : Rig} {k : Reference} {n : V 3} {x : V 4}

namespace Calibrated
variable (h : g.Calibrated r k)
include h

lemma rad_U (hn : n ∈ sky) : rad (sp (g.U n)) = g.κ n := by
  rw [U, sp_smul, sp_tx, rad_smul, abs_of_pos (h.positive _ hn),
    show rad (g.χ n) = 1 from h.maps hn, mul_one]

lemma cd_U (hn : n ∈ sky) : ContDiffAt ℝ ∞ g.U n :=
  (h.cd _ hn).smul (contDiffAt_const.tx (h.cd_χ _ hn))

lemma angle : SkyDiffeo (fun y => dir (sp (g.U y))) := by
  have eq (y) (hy : y ∈ sky) : dir (sp (g.U y)) = g.χ y := by
    rw [U, sp_smul, sp_tx, dir_smul (h.positive _ hy), dir_eq (h.maps hy)]
  obtain ⟨maps, cd, -⟩ := h.rig.sky
  refine ⟨?_, ?_, r.ψ, maps, cd, ?_, ?_⟩
  · intro y hy
    dsimp only
    rw [eq y hy]
    exact h.maps hy
  · intro y hy
    have nz : sp (g.U y) ≠ 0 :=
      rad_pos_iff.mp ((h.rad_U hy).symm ▸ h.positive _ hy)
    exact (contDiffAt_dir nz).comp y (h.cd_U hy).sp
  · intro y hy
    dsimp only
    rw [eq y hy]
    exact h.right hy
  · intro y hy
    dsimp only
    rw [eq _ (maps hy)]
    exact h.left hy

lemma cd_size (hx : sp x ∈ sky) : ContDiffAt ℝ ∞ g.size x :=
  (contDiffAt_apply ..).mul ((h.cd _ hx).comp _ contDiff_sp.contDiffAt)

lemma angle_U (hn : n ∈ sky) : End.Angle (g.U n) := by
  have pos := h.positive _ hn
  constructor
  · rw [End.U, End.Vv, h.rad_U hn, time]
    linarith only [pos]
  · rw [End.U, End.Vv, h.rad_U hn, time]
    linarith only [pos]
  · rw [End.U, h.rad_U hn, time]; linarith only [pos]

lemma α_zero (hn : n ∈ sky) :
    g.α 0 =ᶠ[𝓝 (tx 1 n)] fun y => -(y 0)⁻¹ := by
  have pos : 0 < g.size (tx 1 n) := by rw [size_one]; exact h.positive _ hn
  have mem : sp (tx 1 n) ∈ sky := by rw [sp_tx]; exact hn
  filter_upwards [(h.cd_size mem).continuousAt.eventually (lt_mem_nhds pos)] with y hy
  rw [α, zero_div, zero_mul, add_zero, Leg.Tiny.ret_flat hy]
  have nz : g.κ (sp y) ≠ 0 := right_ne_zero_of_mul hy.ne'
  rw [mul_neg, size, mul_inv, mul_left_comm, mul_inv_cancel₀ nz, mul_one]

variable [Static.API]

lemma α_profile (hx : sp x ∈ sky) {m} (tiny : Leg.Tiny m (g.size x)) :
    End.Profile g.α m x := by
  have t := tiny.profile.comp (End.Profile.fixed (h.cd_size hx))
  have p : End.Profile (fun m (_ : V 4) => m) m x :=
    ⟨fun a => a.1.1, contDiffAt_fst.fst, Eventually.of_forall fun _ => rfl⟩
  have pe := ((h.cd _ hx).prodMk (h.cd_offset _ hx)).comp x contDiff_sp.contDiffAt
  exact ((t.zip p).zip (.fixed pe)).post (fun z => z.2.1 * z.1.1 + z.1.2 / g.m * z.2.2)
    ((contDiffAt_snd.fst.mul contDiffAt_fst.fst).add
      ((contDiffAt_fst.snd.div_const _).mul contDiffAt_snd.snd))

lemma flat (hn : n ∈ sky) : g.dial.Flat n := by
  have v := (h.angle_U hn).flat
  refine ⟨h.cd_U hn, ?_, h.α_profile ?_ (.flat ?_), h.α_zero hn,
    v.profile_G.comp (f := fun _ => g.U) (.fixed (h.cd_U hn)), End.G_flat v⟩
  · change g.U n 0 < 0
    rw [time, neg_lt_zero]
    exact h.positive _ hn
  · rwa [sp_tx]
  · rw [size_one]; exact h.positive _ hn

end Calibrated

/-! ### Actual matching in the sector -/

/-- An open interval of usable stationary radii. -/
def span (g : Glass) (r : Rig) : Set ℝ :=
  Ioo 0 g.cap ∩ {R | 1.4 * R < r.cap} ∩ {R | 20000 * g.m * R < 1}

lemma open_span : IsOpen (g.span r) :=
  (isOpen_Ioo.inter (isOpen_lt (continuous_const.mul continuous_id) continuous_const)).inter
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const)

/-- `Y` is on this null ray with `R = d * size`. -/
def ray (g : Glass) (n : V 3) (R : ℝ) := R • tx (-1) (g.χ n)

lemma Y_ray (d) : Y d g.U x = g.ray (sp x) (d * g.size x) := by
  rw [Y, U, ray, size, smul_smul (x 0), smul_smul]

lemma ray_time (R) : g.ray n R 0 = -R := by simp [ray]

variable {R : ℝ}

structure Spot (g : Glass) (r : Rig) (k : Reference) (n : V 3) (R : ℝ) : Prop where
  glass : g.Calibrated r k
  hn : n ∈ sky
  ok : R ∈ g.span r

namespace Spot

variable (s : g.Spot r k n R)
include s

lemma pos : 0 < R := s.ok.1.1.1
lemma tiny : Leg.Tiny g.m R := ⟨s.pos, s.glass.mass.le, s.ok.2⟩

lemma radius : rad (sp (g.ray n R)) = R := by
  rw [ray, sp_smul, sp_tx, rad_smul, abs_of_pos s.pos,
    show rad (g.χ n) = 1 from s.glass.maps s.hn, mul_one]

lemma gap_ray : gap (g.ray n R) = 1.4 * R := by
  rw [gap, s.radius, ray_time]; ring

lemma edge : Edge r (g.ray n R) where
  radius := by rw [s.radius]; exact s.pos
  cone := by rw [ray_time, s.radius]
  margin := by rw [s.gap_ray]; exact s.ok.1.2

lemma point :
    k.z (tx (g.u R n) n) = r.YZ (g.ray n R) ∧ k.w (tx (g.u R n) n) = g.κ n / R := by
  have h := s.glass.late _ s.hn _ s.ok.1.1 (s.ok.1.2.trans s.glass.rig.cap_lt)
  refine ⟨?_, h.2⟩
  have id : 1.4 / (1.4 * R) * R = 1 := by
    have hn := s.pos.ne'; field_simp
  rw [h.1, Rig.YZ, late, s.gap_ray, ray, sp_smul, sp_tx, smul_smul, id, one_smul,
    s.glass.right s.hn]
  rfl

end Spot

variable {d : ℝ}

namespace Calibrated

variable (h : g.Calibrated r k)
include h

lemma param (hd : 0 < d) (hx : sp x ∈ sky)
    (ok : d * g.size x ∈ g.span r) :
    k.z (P d (g.α (d * g.m)) x) = r.YZ (Y d g.U x) ∧
    k.w (P d (g.α (d * g.m)) x) = g.κ (sp x) / (d * g.size x) := by
  have s : g.Spot r k (sp x) (d * g.size x) := ⟨h, hx, ok⟩
  have ht : g.α (d * g.m) x = d * g.u (d * g.size x) (sp x) := by
    rw [α, ← s.tiny.scale hd, u, mul_div_cancel_right₀ d h.mass.ne', mul_add,
      mul_left_comm d (g.κ _)]
  rw [Y_ray, P, ht, inv_mul_cancel_left₀ hd.ne']
  exact s.point

lemma edge (hn : n ∈ sky) (ok : d * g.κ n ∈ g.span r) : Edge r (d • g.U n) := by
  have s : g.Spot r k n (d * g.κ n) := ⟨h, hn, ok⟩
  rw [U, smul_smul]
  exact s.edge

lemma tick [Static.API] (hn : n ∈ sky) (hd : 0 < d) (ok : d * g.κ n ∈ g.span r)
    (spin : 0 < g.dial.spin (d * g.m) n) : g.dial.Tick r k d n := by
  have hx : sp (tx 1 n) ∈ sky := by rwa [sp_tx]
  have ok' : d * g.size (tx 1 n) ∈ g.span r := by rwa [size_one]
  have pos := h.positive _ hn
  have buf := (h.edge hn ok).buffer h.rig
  constructor
  · change Cut r k g.U d (g.α (d * g.m)) n
    refine ⟨h.rig, h.ref.parametrizes, h.round, hd, hn,
      (h.cd_U hn).differentiableAt (by decide), ?_, spin, buf, ?_, ?_⟩
    · refine (h.α_profile hx ?_).cd.differentiableAt (by decide)
      rw [size_one]
      refine ⟨pos, (mul_pos hd h.mass).le, ?_⟩
      rw [mul_comm d, ← mul_assoc, mul_assoc (20000 * g.m)]
      exact ok.2
    · have c : ContinuousAt (fun t => d * g.size t) (tx 1 n) :=
        continuousAt_const.mul (h.cd_size hx).continuousAt
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (c (open_span.mem_nhds ok'))] with t ht o
      exact (h.param hd ht o).1
    · rw [(h.param hd hx ok').2, size_one, sp_tx]
      have nz := pos.ne'
      field_simp
  · change End.G (d * g.m) (g.U n) = yMetric r r.A0 (d • g.U n)
    rw [h.metric _ buf, End.G_smul hd (h.valid _ buf)]

lemma window {δ : Hy ℝ} {y : Hy (V 3)} (s : Sample n δ y) :
    Ev (δ * g.κ y ∈ g.span r) := by
  have nr := s.near_d.mul (s.near.map_nhds (h.cd _ s.sky).continuousAt)
  rw [zero_mul] at nr
  have cap := nr.ev_lt (.const g.cap) h.cap_pos
  have cap' := (Near.const 1.4).mul nr
  have small := (Near.const (20000 * g.m)).mul nr
  rw [mul_zero] at cap' small
  filter_upwards [s.pos, s.hn, cap, cap'.ev_lt (.const _) h.rig.cap_pos,
    small.ev_lt (.const _) zero_lt_one] with _ p q c c' t
  exact ⟨⟨⟨mul_pos p (h.positive _ q), c⟩, c'⟩, t⟩

lemma runs [Static.API] : g.dial.Runs r k where
  rig := h.rig
  ref := h.ref
  mass := h.mass
  angle := h.angle
  flat _ := h.flat
  tick s := by
    filter_upwards [s.hn, s.pos, h.window s, s.spin_pos (h.flat s.sky)] with _ using h.tick

lemma sample_edge {δ : Hy ℝ} {y : Hy (V 3)} (s : Sample n δ y) :
    Ev (Edge r (δ • g.dial.U y)) := by
  filter_upwards [s.hn, h.window s] with _ using h.edge

end Calibrated
end Glass

/-! ## The static anchor

On a reference dial we can read off exactly the electric and magnetic
mass slots for any divided Weyl tensor. Indeed locally in the sector it
is just the static end, so we can invoke the static aspect calculation.
The slots used by `Etched` here are in the limiting frame; at nonzero d
we use that same fixed frame. The generator slot still has no tilt, the
angular slots remain tangent, and thus readings in the electric and
magnetic slots just involve insertions with generator and transverse,
and their inner product (which converges to one). -/

section

variable {r : Rig} {k : Reference} {m : ℝ} {y : V 4}

namespace Terminal

variable [Static.API] (h : Terminal r m)
include h

lemma metricAt (hy : y ∈ r.buffer) : Coord.IsMetricAt 2 (yMetric r r.A0) y := by
  constructor
  · refine ((h.valid _ hy).profile_G.cd.of_le (by decide)).congr_of_eventuallyEq ?_
    filter_upwards [r.isOpen_buffer.mem_nhds hy] using h.metric
  · exact Eventually.of_forall fun _ => (Cartan.isSymm_metric _).pull _
  · rw [yMetric, det_pull]
    exact mul_ne_zero (pow_ne_zero _ (h.rig.det_YZ _ hy))
      (h.rig.sliced _ (h.rig.maps_YZ hy)).det_ne

lemma endAt {W} (w : Division r r.A0 r.I0 W) (e : Edge r y) :
    Static.EndAt m (End.φ m) (fun z => End.U z / 2)
      (yMetric r r.A0) (yScale r r.I0) W y := by
  have hy := e.buffer h.rig
  have v := h.valid _ hy
  have b := r.isOpen_buffer.mem_nhds hy
  have o : yScale r r.I0 =ᶠ[𝓝 y] End.omega m := by filter_upwards [b] using h.scale
  refine ⟨v.profile_φ.cd.of_le (by decide), (v.cd_U.div_const 2).of_le (by decide), h.metricAt hy,
    (v.profile_omega.cd.of_le (by decide)).congr_of_eventuallyEq o,
    (w.maxwell _ (e.sector_mem h.rig)).cd.continuousAt, ?_, ?_, v.2.2, half_pos v.1, ?_⟩
  · rw [o.eq_of_nhds, v.omega_zero, End.Vv, e.cone, add_neg_cancel]
  · rw [o.fderiv_eq]
    exact fun he => v.d_omega_out.ne' (DFunLike.congr_fun he _)
  · have high : ∀ᶠ z in 𝓝 y, z 0 < r.wall * rad (sp z) :=
      (isOpen_lt (continuous_apply _) (continuous_const.mul
        (continuous_rad.comp continuous_sp))).mem_nhds (e.high h.rig)
    filter_upwards [b, high, continuous_gap.continuousAt.eventually
      (gt_mem_nhds e.margin)] with z hz hi cap pos
    have vz := h.valid _ hz
    have low : -rad (sp z) < z 0 := by
      rw [h.scale _ hz, vz.omega_pos] at pos
      rw [neg_lt_iff_pos_add, add_comm]; exact pos
    refine ⟨?_, h.metric _ hz,
      w.divides _ ⟨⟨rad_pos_iff.mpr vz.2.1, low.le, hi.le⟩, cap.le⟩⟩
    rw [h.scale _ hz, vz.far, End.omega]

end Terminal

lemma grad_eq {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} (hg : Coord.IsMetricAt 2 g y)
    {u : V 4} {t : ℝ} (h : ∀ v, fderiv ℝ Ω y v = t * bil (g y) u v) :
    Coord.gradUp g Ω y = t • u := by
  have eq : (fun j => pd j Ω y) = g y *ᵥ (t • u) := by
    funext j
    rw [pd, h, ← bil_smul_left, bil_comm hg.isSymm, bil_single_left]
  rw [Coord.gradUp, eq, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_ne), Matrix.one_mulVec]

lemma eval_scale (d : ℝ) (W : T4 4) (a b c e : V 4) :
    eval4 (d • W) a b c e = d * eval4 W a b c e := by
  simp only [eval4, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma slot_scale1 (W : T4 4) (t : ℝ) (a b c e : V 4) :
    eval4 W (t • a) b c e = t * eval4 W a b c e :=
  eval4_linear1.map_smul t a

lemma slot_scale3 (W : T4 4) (t : ℝ) (a b c e : V 4) :
    eval4 W a b (t • c) e = t * eval4 W a b c e :=
  eval4_linear3.map_smul t c

variable [Static.AspectTheory] {W : V 4 → T4 4}

lemma scaled_aspect {p q g Ω} {t d R : ℝ} {u : V 4}
    (h : Static.EndAt m p q g Ω W y)
    (hu : ∀ v, fderiv ℝ Ω y v = t * bil (g y) u v)
    (ht : t ≠ 0) (hd : d ≠ 0) (hq : q y = d * R) (N : V 4) :
    eval4 (d^3 • W y) u N u N = -2 * m / R^3 * bil (g y) u N ^ 2 ∧
    ∀ a b, fderiv ℝ Ω y a = 0 → fderiv ℝ Ω y b = 0 →
      eval4 (d^3 • W y) u N a b = 0 := by
  have eq := grad_eq h.metric hu
  constructor
  · have e := h.electric N
    rw [eq, slot_scale1, slot_scale3, hu, mul_pow, mul_left_comm _ (t^2),
      ← mul_assoc t, ← sq] at e
    rw [eval_scale, mul_left_cancel₀ (pow_ne_zero _ ht) e, hq, mul_pow]
    rw [← mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hd)]
  · intro a b a0 b0
    have e := h.magnetic N a0 b0
    rw [eq, slot_scale1, mul_eq_zero, or_iff_right ht] at e
    rw [eval_scale, e, mul_zero]

def reading (i : Ink) : ℝ × Mat 3 3 := (i.2.2.1, i.2.2.2.1)

variable [Static.API] {D : Dial} {n : V 3}

/-- The gradient is a nonzero multiple of the specified slot.
Exactly the same scalar is used up in reading the transverse covector
on the electric side; the `q` factor accounts for both d and cut radius. -/
lemma Dial.Tick.read {d} (tick : D.Tick r k d n) (e : Edge r (d • D.U n))
    (h : Terminal r D.m) (w : Division r r.A0 r.I0 W) :
    reading (D.rose.slots n (d ^ 3 • W (d • D.U n))) =
      (-2 * D.m / rad (sp (D.U n)) ^ 3 *
        bil (D.g (d * D.m) n) (D.U n) (D.rose.N n) ^ 2, 0) := by
  have hu (v) :
      fderiv ℝ (yScale r r.I0) (d • D.U n) v =
        (d * D.speed (d * D.m) n) *
          bil (yMetric r r.A0 (d • D.U n)) (D.U n) v := by
    rw [tick.cut.gradient, L, bil_smul_left, speed, mul_assoc]
  have hd := tick.cut.hd
  have hq : End.U (d • D.U n) / 2 = d * rad (sp (D.U n)) := by
    rw [End.U, e.cone, sp_smul, rad_smul, abs_of_pos hd]
    ring
  have a := scaled_aspect (h.endAt w e) hu (mul_pos hd tick.cut.a_pos).ne' hd.ne' hq (D.rose.N n)
  rw [tick.tensor]
  refine Prod.ext a.1 ?_
  ext i j
  exact a.2 _ _ (tick.cut.Ω_da i) (tick.cut.Ω_da j)

end

/-! Taking the limits for each fixed angle forces `Charge.Static`. -/

section

variable {n : V 3} {c : Charge} {W : V 4 → T4 4}

lemma Sample.etched {d : Hy ℝ} (s : Sample n d n) {o : Rose} (he : Etched o c W) :
    Near (𝓝 (reading (c.palette n)))
      (reading (o.slots n (d ^ 3 • W (d • o.U n)))) := by
  have p : d ^ (0.615 : ℝ) ≺ 1 := by
    have h := s.near_d.map_nhds (Real.continuousAt_rpow_const _ 0.615 (.inr (by norm_num)))
    apply near_zero_iff.mp
    simpa only [Real.zero_rpow (by norm_num : (0.615 : ℝ) ≠ 0)] using h
  have h0 := near_zero_iff.mpr ((he d n s.pos s.small s.hn).trans_strict p)
  have h : Near (𝓝 (c.palette n)) (o.slots n (d ^ 3 • W (d • o.U n))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr h0
  exact h.snd.snd.fst.prodMk h.snd.snd.snd.fst

variable [Static.API] [Static.AspectTheory] [G.GAPI] {r : Rig} {k : Reference}

lemma Dial.Runs.anchor {D : Dial} (g : D.Runs r k) (h : Terminal r D.m) (hn : n ∈ sky)
    {d : Hy ℝ} (s : Sample n d n) (e : Ev (Edge r (d • D.U n)))
    (w : Division r r.A0 r.I0 W) (he : Etched D.rose c W) :
    c.C n = 2 * D.m / rad (sp (D.U n)) ^ 3 ∧ c.M n = 0 := by
  have ht := s.tensor (g.flat n hn)
  have b := near_bil ht (.const (D.rose.U n)) (.const (D.rose.N n))
  rw [(g.frame hn).un] at b
  have l := ((Near.const (-2 * D.m / rad (sp (D.U n)) ^ 3)).mul
    (b.pow 2)).prodMk (.const (0 : Mat 3 3))
  rw [one_pow, mul_one] at l
  have eq := (s.etched he).eq_of_eq l (by
    filter_upwards [g.tick s, e] with _ t edge using t.read edge h w)
  change (-c.C n, -c.M n) = _ at eq
  rwa [neg_mul, neg_div, Prod.mk.injEq, neg_inj, neg_eq_zero] at eq

lemma Glass.Calibrated.static {g : Glass} (h : g.Calibrated r k)
    (w : Division r r.A0 r.I0 W) (he : Etched g.dial.rose c W) :
    c.Static g.dial.rose g.m := by
  intro y hy
  obtain ⟨_, s⟩ := fixed_sample hy
  exact h.runs.anchor h.toTerminal hy s (h.sample_edge s) w he

end

/-! ## Assembly -/

variable [Static.API] [CurvatureAPI] [SecondAPI]
  [Cartan.GeometryAPI] [Cartan.GaugeAPI]
  [G.GAPI] [Cartan.YMAPI] [Static.AspectTheory]

/-- Produce a reference geometry with controlled cone framing
in the spatial end. Any matching charges in the reference solution
must be the static ones. -/
public theorem reference {l : Leg} (hm : 0 < l.m) (c : l.Collar) :
    ∃ k o, Latitude c.rig k o ∧
      (∃ a, ∀ p ∈ cyl, p 0 < a → k.f p = 0) ∧
      ∀ D b, Division c.rig c.rig.A0 c.rig.I0 D → Etched o b D → b.Static o l.m := by
  have h : Terminal c.rig l.m :=
    ⟨c.good, hm, rfl, fun _ hy => (c.land hy).late_leg.valid,
      fun _ => c.g0_YZ, fun _ => c.omega_YZ⟩
  obtain ⟨F, dev⟩ := h.rig.developed
  have t : Quiet c.rig F := ⟨h.rig, dev⟩
  obtain ⟨k, hk, hz, hw, hv, -, silent⟩ := t.marked
  have round : Round c.rig.g0 c.rig.Ω0 k.z k.w k.v := by
    rw [hz, hw, hv]
    exact fun _ hp => (dev.mark t.len hp).round
  obtain ⟨g, e, hg⟩ := Glass.make h hk round dev hz hw
  rw [← e]
  exact ⟨k, _, hg.runs.latitude, silent, fun _ _ => hg.static⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Graticule
