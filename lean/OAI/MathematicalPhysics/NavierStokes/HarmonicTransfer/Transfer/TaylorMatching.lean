module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.MetricSpace.Ultra.Pi
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp

/-!
# Taylor matching in the transfer cavity

Write the velocity sampled in the previous slot (`plate`) as a regular
field plus a Taylor remainder. At a time $s$, it suffices that the
coefficients of the regular field satisfy the return identity at $s$.
Then spatial derivatives of both fields agree through order `degree`
at the origin, and the remainder has a uniform jet bound on the scope
ball. If the coefficients are regular on the collar and the identity
holds on the whole slot, this gives the two near-field comparisons
in `nearField_of_return_eq`.

Two steps:
* Convert the Match solution and delivery equations to exact port matches.
* Use the regular match for precision in observations on the side deck,
  and to compare fields (for return diagnostics).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Transfer

open Analysis.AsymptoticField Slot Set Filter Metric
open scoped Topology FastNormed FastCol FastVector FastRealJet FastVJet

/-!
## The cavity

We will compare two fields in child coordinates:

* Actual parent velocity and its incident regular part (`plate`).
* Matched regular port in the child (`regular`).

Through the clock image this comparison reduces to the Taylor residual
when reading the parent velocity in the cavity.
-/

section
variable [Scale] [p : Params]

/-- A solenoidal source, inducing a given velocity. -/
structure Induced (s : 𝓡) (f u : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular f
  support : ∀ x, ¬ Slot.clearance s x → f x = 0
  div : cdiv univ f = 0
  bs : u = NearlyInternal.cBs f

namespace Induced

variable {s : 𝓡} {f g u v : AsymptoticVector3 → AsymptoticVector3}

theorem bounded (h : Induced s f u) : BoundedSupport f :=
  ⟨1, fun x hx => h.support x fun h => hx.not_ge h.1⟩

variable [NearlyInternal.ColKernelTheory]

theorem add (h : Induced s f u) (i : Induced s g v) :
    Induced s (f + g) (u + v) where
  reg := h.reg.add i.reg
  support x hx := by rw [Pi.add_apply, h.support _ hx, i.support _ hx, add_zero]
  div := by
    funext x
    refine ((h.reg.regAt univ_mem).cdiv_add (i.reg.regAt univ_mem)).trans ?_
    rw [h.div, i.div, Pi.zero_apply, add_zero]
  bs := by rw [h.bs, i.bs, NearlyInternal.cBs_op.add h.reg i.reg h.bounded i.bounded]

theorem smul (h : Induced s f u) (a : 𝓡) : Induced s (a • f) (a • u) where
  reg := (RegularOn.const a).smul h.reg
  support x hx := by rw [Pi.smul_apply, h.support x hx, smul_zero]
  div := by
    funext x
    refine (cdiv_smul_post f a x).trans ?_
    rw [h.div, Pi.zero_apply, smul_zero]
  bs := by rw [h.bs, NearlyInternal.cBs_op.smul a h.reg h.bounded]

theorem v_regular (h : Induced s f u) :
    Regular u := h.bs.symm ▸ NearlyInternal.cBs_op.reg h.reg h.bounded

theorem v_div (h : Induced s f u) : cdiv univ u = 0 :=
    h.bs.symm ▸ NearlyInternal.cdiv_cBs h.reg h.bounded

theorem v_curl (h : Induced s f u) : ccurl univ u = f := by
  rw [h.bs, NearlyInternal.ccurl_cBs h.reg h.bounded,
    NearlyInternal.cLeray_of_cdiv_zero h.reg h.bounded h.div]

end Induced

open Event
variable [Capacity] [Stress] [Event]

/-- Cavity reading space (in terminal variables). Includes the moving frame
boost in the velocity that is read. -/
def reading (s : 𝓡) (x : AsymptoticVector3) :=
  Nscl⁻¹ • (combo (phi s) (center (phi s) + rStar • x) + boost)

theorem inhale_reading (d s) :
    inhale d (phi s) (combo (phi s)) = VJet.cin d (1 / 8) 1 (reading s) := by
  simp only [inhale, lab_term]
  rfl

theorem plate_split [HarmColShift] (s x) :
    plate s x = reading s (Rc⁻¹ • x) + regField (down (phi s) (Event.H (phi s))) x := by
  have loc : rStar • Rc⁻¹ • x = Nscl⁻¹ • x := by
    rw [smul_smul, rStar, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ Rc_pos.ne', one_mul]
  rw [plate, reading, loc]
  rw [regular, regField, smul_add Rc⁻¹, smul_comm Rc⁻¹ Nscl⁻¹, regField, down,
    VJet.ceval_cdown, ← smul_add, add_right_comm]

variable [Nominal] [Foundation]

theorem combo_reg : RegularOn (Function.uncurry combo) (Event.domain ×ˢ univ) :=
  Foundation.equations.regB.add ((RegularOn.const tau).smul Foundation.equations.regδb)

theorem combo_induced [NearlyInternal.ColKernelTheory] {s} (hs : s ∈ Icc Nominal.launch last) :
    Induced s ((body s).ω + tau • omega1 s) (combo s) := by
  have ht := Foundation.interval hs
  have h₀ : Induced s (body s).ω (body s).b := {
    reg := (Foundation.equations.reg.holdLeft ht).fst
    support := fun x hx => by
      have hz : body s x = 0 :=
        by_contra fun hn => hx (Foundation.support s hs x (Or.inl hn))
      rw [Raw.ω, hz]; rfl
    div := funext (Foundation.equations.div s ht)
    bs := rfl
  }
  have h₁ : Induced s (omega1 s) (b1 s) :=
    ⟨Foundation.equations.regδω.holdLeft ht,
     fun x hx => by_contra fun hn => hx (Foundation.support s hs x (Or.inr hn)),
     funext (Foundation.equations.divδ s ht),
     Foundation.equations.induced s ht⟩
  exact h₀.add (h₁.smul tau)

/-- Interior on which the Taylor weights are read. -/
abbrev cavityBall := VJet.eball (1 / 8)

abbrev readBound := Real.exp (p.B 301)

/-- Properties of the cavity reading. -/
structure ClearReading (s : 𝓡) : Prop where
  reg : Regular (reading s)
  div : ∀ x, cdiv univ (reading s) x = 0
  curl : ∀ x ∈ cavityBall, ccurl univ (reading s) x = 0
  bound : ∀ x ∈ cavityBall, ‖reading s x‖ ≤ readBound

theorem clear [NearlyInternal.ColKernelTheory] [Proper] [FarApart] {s} (hs : s ∈ Icc 0 last) :
    ClearReading s := by
  have h := combo_induced (reading_mem hs)
  have hr : Regular (fun x => combo (phi s) (center (phi s) + rStar • x)) :=
    h.v_regular.after (by fun_prop)
  have cavity {x} (hx : x ∈ cavityBall) : cmag x < 1 / 8 := (cmag_le_clen x).trans_lt hx
  refine ⟨(RegularOn.const _).smul (hr.add (.const _)), fun x => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · unfold reading
    rw [cdiv_smul_post, (hr.regAt univ_mem).cdiv_add (.const _), cdiv_const, add_zero,
      cdiv_on_affine, h.v_div, Pi.zero_apply, smul_zero, smul_zero]
  · unfold reading
    rw [ccurl_smul_post, (hr.regAt univ_mem).ccurl_add (.const _), ccurl_const, add_zero,
      ccurl_on_affine, h.v_curl, h.support _ ?_, smul_zero, smul_zero]
    intro ha
    have bad := ha.2 (phi_zero ▸ phi_mono hs.1)
    rw [add_sub_cancel_left, cmag_smul, abs_of_pos rStar_pos, div_eq_mul_inv,
      mul_le_mul_iff_right₀ rStar_pos] at bad
    exact (cavity hx).not_ge (le_trans (by norm_num) bad)
  · have hx := Foundation.coarse s hs x ((cavity hx).le.trans (by norm_num))
    rw [reading]
    trop [hx, norm_boost]

/-! ## Spatial jets of the reading residual -/

section Tails
omit [Foundation] [Nominal]

/-- Moment recovered from within the cavity. -/
def sample (d : ℕ) (s : 𝓡) := VJet.cin d (1 / 8) 1 (reading s)

/-- Error in cavity after Taylor approximation. -/
def readTail (d : ℕ) (s : 𝓡) (X : AsymptoticVector3) :=
  reading s X - VJet.ceval (sample d s) X

/-- Pulled back to child position. -/
def viewTail (d : ℕ) (s : 𝓡) (x : AsymptoticVector3) :=
  readTail d s (Rc⁻¹ • x)

namespace ClearReading
variable {s : 𝓡}

theorem vacuum (h : ClearReading s) : VJet.Vacuum (reading s) cavityBall :=
  ⟨h.reg.mono (subset_univ _), fun x _ => h.div x, h.curl⟩

theorem jet [HarmColRecovery] (h : ClearReading s) (d) {x : AsymptoticVector3} {b : ℝ}
    (hb : b < ‖Rc‖) (hx : ‖x‖ ≤ b) :
    JetBound (closedBall 0 b) (viewTail d s) x (readBound * (b / ‖Rc‖) ^ (d + 1)) := by
  have pr := norm_pos_iff.mpr Rc_pos.ne'
  have ht (y : AsymptoticVector3) (hy : ‖y‖ ≤ b) : ‖Rc⁻¹ • y‖ ≤ b / ‖Rc‖ := by
    rw [norm_smul, norm_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr pr.le)
  have hu : ‖(1 : 𝓡) / 8‖ = 1 := by rw [norm_div, norm_one, norm_ofNat_col, div_one]
  have g := VJet.cin_tail d (by norm_num) h.vacuum h.bound
    (by rwa [hu, div_lt_one pr]) (ht _ hx)
  rw [hu, div_one] at g
  exact g.comp_linear (Rc⁻¹ • ContinuousLinearMap.id 𝓡 _)
    (fun _ hy => ht _ (mem_closedBall_zero_iff.mp hy))

variable [HarmCol]

private theorem regular_tail (h : ClearReading s) (d) : Regular (readTail d s) :=
  h.reg.sub (VJet.regular_ceval_at_jetNorm _)

theorem regular_view (h : ClearReading s) (d) : Regular (viewTail d s) :=
  (h.regular_tail d).after ((RegularOn.const _).smul RegularOn.id)

private theorem div_tail (h : ClearReading s) (d X) : cdiv univ (readTail d s) X = 0 := by
  unfold readTail
  rw [(h.reg.regAt univ_mem).cdiv_sub ((VJet.regular_ceval_at_jetNorm _).regAt univ_mem),
    h.div, VJet.cdiv_ceval, sub_zero]

theorem div_view (h : ClearReading s) (d x) : cdiv univ (viewTail d s) x = 0 := by
  simpa only [zero_add, h.div_tail, smul_zero] using!
    cdiv_on_affine (readTail d s) 0 Rc⁻¹ x

variable [HarmColRecovery]

theorem view_cds_zero (h : ClearReading s) (d) {vs : List AsymptoticVector3} (hv : vs.length ≤ d) :
    cds univ vs (viewTail d s) 0 = 0 := by
  let L := Rc⁻¹ • ContinuousLinearMap.id 𝓡 AsymptoticVector3
  have eq := CDR.cds_comp_affine 0 L (x := 0) ((h.regular_tail d).regAt univ_mem).cdr vs
  simp only [zero_add, map_zero] at eq
  refine eq.trans ?_
  unfold readTail
  rw [(h.reg.regAt univ_mem).cdr.cds_sub ((VJet.regular_ceval_at_jetNorm _).regAt univ_mem).cdr,
    sample, VJet.cds_cin_one d (by norm_num) h.vacuum (by simpa), sub_self]

end ClearReading
end Tails

/-! ## Comparing to the matched port -/

variable [HarmCol]

omit [Foundation] [Stress] [Nominal] in
/-- Joint regularity of the regular field follows from regularity of its coefficients. -/
theorem regularOn_regular (reg : RegularOn Event.H collar) :
    RegularOn (Function.uncurry regular) (collar ×ˢ univ) :=
  NearlyInternal.RegOn.ceval
    (reg.comp RegularOn.id.fst (fun _ hx => hx.1))
    ((RegularOn.const Rc⁻¹).smul RegularOn.id.snd)

/-- A regular history of coefficients gives a plate field regular in space and time. -/
theorem regularOn_plate [Proper] (reg : RegularOn Event.H collar) :
    RegularOn (Function.uncurry plate) (Icc 0 last ×ˢ univ) := by
  let S := Icc 0 last ×ˢ (univ : Set AsymptoticVector3)
  let a (p : 𝓡 × AsymptoticVector3) := phi p.1
  let y (p : 𝓡 × AsymptoticVector3) := Slot.center (a p) + Nscl⁻¹ • p.2
  have ha : RegularOn a S := regular_phi.after RegularOn.id.fst
  have hy : RegularOn y S :=
    (((RegularOn.const 1).sub ha).smul (RegularOn.const boost)).add
      ((RegularOn.const Nscl⁻¹).smul RegularOn.id.snd)
  have h₁ := combo_reg.comp (ha.prod hy)
    (fun _ hp => ⟨Foundation.interval (reading_mem hp.1), trivial⟩)
  have h₂ := (regularOn_regular reg).comp (ha.prod hy)
    (fun _ hp => ⟨le_mem_collar (reading_mem hp.1).2, trivial⟩)
  exact (RegularOn.const Nscl⁻¹).smul ((h₁.add h₂).add (RegularOn.const boost))

variable [HarmColShift]

omit [Foundation] [Nominal] in
/-- The return identity at one time identifies the difference of the two
fields with the Taylor remainder at that time. -/
theorem plate_sub_regular_eq_viewTail {s}
    (h : Event.H s = delivered s + down (phi s) (Event.H (phi s))) :
    plate s - regular s = viewTail degree s := by
  funext x
  rw [Pi.sub_apply, regular, regField, h, VJet.ceval_add,
    plate_split, regField, add_sub_add_right_eq_sub, delivered, inhale_reading]
  rfl

variable [HarmColRecovery] [Proper] [NearlyInternal.ColKernelTheory] [FarApart]

/-- The Taylor coefficients at the origin agree through order `degree`.
This matches spatial derivatives using only the values of the regular return
at $s$ and $φ(s)$. There is no time regularity assumption on that return. -/
theorem cds_plate_eq_cds_regular {s} (hs : s ∈ Icc 0 last)
    (h : Event.H s = delivered s + down (phi s) (Event.H (phi s)))
    (vs : List AsymptoticVector3) (hv : vs.length ≤ degree) :
    cds univ vs (plate s) 0 = cds univ vs (regular s) 0 := by
  have hr : Regular (regular s) := NearlyInternal.RegOn.ceval (.const (Event.H s))
    ((RegularOn.const Rc⁻¹).smul .id)
  rw [sub_eq_iff_eq_add.mp (plate_sub_regular_eq_viewTail h), Pi.add_def,
    (((clear hs).regular_view degree).regAt univ_mem).cdr.cds_add (hr.regAt univ_mem).cdr,
    (clear hs).view_cds_zero degree hv, zero_add]

end

section
variable [p : Params]

abbrev portRatio := Real.exp (-p.S 1050)

theorem portRatio_lt : portRatio < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (p.S_pos _))

variable [FarApart] [Capacity] [Capacity.PortLaw]

/-- A tail starting above port degree is tiny at radial ratio ≤ `portRatio`. -/
theorem tiny_decay {A r : ℝ} {k : ℕ} (ha : A ≤ readBound)
    (hp : 0 ≤ r) (hr : r ≤ portRatio) (hk : degree + 1 ≤ k) :
    A * r ^ k ≤ liftError := by
  refine le_trans (b := readBound * portRatio ^ (degree + 1))
    (mul_le_mul ha ?_ (pow_nonneg hp _) (Real.exp_pos _).le) ?_
  · exact (pow_le_pow_left₀ hp hr _).trans
      (pow_le_pow_of_le_one (hp.trans hr) portRatio_lt.le hk)
  · rw [Capacity.PortLaw.degree_eq, portRatio, ← Real.exp_nat_mul]
    unfold Ex.port
    push_cast
    trop []

end

open TwoRegionControl

section
variable [Scale] [p : Params] [FarApart]

private theorem scope_lt : scopeRadius < ‖Rc‖ := by trop []
private theorem side_le : ‖rSide‖ ≤ scopeRadius := by trop []

variable [Capacity] [Capacity.PortLaw]

private theorem scope_bound :
    readBound * (scopeRadius / ‖Rc‖) ^ (degree + 1) ≤ liftError := by
  have hr : scopeRadius / ‖Rc‖ = Real.exp (-p.S 1050) := by
    rw [scopeRadius, Real.exp_neg, div_right_comm,
      div_self (norm_ne_zero_iff.mpr Rc_pos.ne'), one_div]
  rw [hr]
  exact tiny_decay le_rfl (Real.exp_pos _).le le_rfl le_rfl

variable [HarmCol] [HarmColShift] [HarmColRecovery] [NearlyInternal.ColKernelTheory]
  [Nominal] [Stress] [Event] [Foundation] [Proper]

/-- The Taylor remainder estimate holds throughout the scope ball whenever
the two regular ports match at time $s$. -/
theorem jetBound_plate_sub_regular (s) (hs : s ∈ Icc 0 last)
    (h : Event.H s = delivered s + down (phi s) (Event.H (phi s)))
    (x) (hx : ‖x‖ ≤ scopeRadius) :
    JetBound (closedBall 0 scopeRadius) (plate s - regular s) x liftError := by
  rw [plate_sub_regular_eq_viewTail h]
  exact ((clear hs).jet _ scope_lt hx).mono scope_bound

variable (reg : RegularOn Event.H collar)
  (eq : ∀ s ∈ Icc 0 last, Event.H s = delivered s + down (phi s) (Event.H (phi s)))
include eq

include reg in
private theorem near_sound :
    Return.Sound (Icc 0 last) (fun _ => closedBall 0 ‖rSide‖)
      (Return.fee 265)⁻¹ liftError (plate - regular) where
  ni := ((regularOn_plate reg).ni.mono (fun _ h => ⟨h.1, trivial⟩)).sub
    ((regularOn_regular reg).ni.mono (fun _ h => ⟨le_mem_collar h.1.2, trivial⟩))
  reg s hs := by
    rw [Pi.sub_apply, plate_sub_regular_eq_viewTail (eq s hs)]
    exact ((clear hs).regular_view _).mono (subset_univ _)
  div s hs x _ := by
    rw [Pi.sub_apply, plate_sub_regular_eq_viewTail (eq s hs)]
    exact (clear hs).div_view _ x
  jet s hs x hx := (jetBound_plate_sub_regular s hs (eq s hs) x
      ((mem_closedBall_zero_iff.mp hx).trans side_le)).mono_set
    (closedBall_subset_closedBall (by trop []))

private theorem near_side : DeckDist Event.wind neighbor accuracy := by
  intro t ht x hx
  have ht' : t ∈ Icc 0 last :=
    ⟨(watch.load_pos.trans watch.load_turn).le.trans ht.1,
     ht.2.trans (watch.back_one.trans one_lt_last).le⟩
  rw [norm_sub_rev, Foundation.observation t ht x hx]
  unfold neighbor
  rw [smul_add, add_sub_cancel_left, norm_smul]
  have h : ‖ofSide x‖ ≤ scopeRadius := le_trans (le_of_eq hx) side_le
  exact (mul_le_mul_of_nonneg_left (jetBound_plate_sub_regular t ht' (eq t ht') _ h).norm
    (norm_nonneg _)).trans (by trop [])

include reg in
/-- A regular history satisfying the return identity on the slot gives a uniform
comparison of the plate velocity with the regular field. It also bounds
the discrepancy on the side deck. -/
theorem nearField_of_return_eq : NearField where
  sound := near_sound reg eq
  side := near_side eq

end

end HarmonicTransfer.Transfer

end

end OAI.MathematicalPhysics.NavierStokes
