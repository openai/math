module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.PosSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.State
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Euler Hol Filter Set
open scoped Topology ContDiff

variable (m : Wedge) (D M : Wall)

def shape (h : ℝ) (p : Plane) : Plane :=
  (h * rad m p ^ 2, p.2)

/-- Inverse on negative energies (positive radius coordinate, negative q). -/
def launchOf (h : ℝ) (x : Plane) : Plane :=
  (2 * m.bStar * √(x.1 / h), x.2)

/-- Domain used for the hyperbolic atlas. Note that it does *not* stipulate the
marked code or direct escape already starting at a mark; direct escapes
may begin arbitrarily late as far as the definition goes. -/
def domain : Set (ℝ × Plane) :=
  {p | Hyper m D M p.1 (reverse p.2) ∧ Hyper m D M p.1 p.2}

def Marked (h : ℝ) (p : Plane) : Prop :=
  0 < p.1 ∧ m.HalfGate D M (shape m h p).1 p.2

/-- Safe positions on the symmetric axis -/
def safe (h : ℝ) : Set ℝ :=
  {r | Marked m D M h (r, 0) ∧ Hyper m D M h (r, 0)}

/-- At negative energy: parabolic half-gate -/
def HalfPara (h : ℝ) (p : Plane) : Prop :=
  Marked m D M h p ∧ ¬ Hyper m D M h p

/-- At negative energy: double-parabolic gates -/
def doubles (h : ℝ) : Set Plane :=
  {p | HalfPara m D M h p ∧ HalfPara m D M h (reverse p)}

@[simp] theorem reverse_axis (r : ℝ) : reverse (r, 0) = (r, 0) := Prod.ext rfl neg_zero

theorem smooth_reverse : ContDiff ℝ ω reverse :=
  contDiff_fst.prodMk contDiff_snd.neg

theorem smooth_rad : ContDiff ℝ ω (rad m) :=
  contDiff_fst.div_const _

theorem smooth_shape : ContDiff ℝ ω (Function.uncurry (shape m)) :=
  (contDiff_fst.mul (((smooth_rad m).comp contDiff_snd).pow 2)).prodMk contDiff_snd.snd

theorem continuous_shape (h : ℝ) : Continuous (shape m h) :=
  (smooth_shape m).continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_launch : Continuous (fun x : Plane => m.launch M x.1 x.2) :=
  continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.prodMk continuous_const))

theorem continuous_start : Continuous (Function.uncurry (start m M)) :=
  (continuous_launch m M).comp (smooth_shape m).continuous

theorem continuous_launchOf (h : ℝ) : Continuous (launchOf m h) :=
  (continuous_const.mul (continuous_fst.div_const h).sqrt).prodMk continuous_snd

variable {m D M} {p : Plane} {r h : ℝ}

theorem domain_of_safe (hr : r ∈ safe m D M h) : (h, r, 0) ∈ domain m D M :=
  ⟨by simpa only [reverse_axis] using hr.2, hr.2⟩

private def gates (m : Wedge) (D M : Wall) : Set Plane :=
  {x | x.1 ≤ 0 ∧ m.Gate D M x.1 x.2}

private theorem gate_of_safe (hh : h < 0) (hr : r ∈ safe m D M h) :
    shape m h (r, 0) ∈ gates m D M :=
  ⟨mul_nonpos_of_nonpos_of_nonneg hh.le (sq_nonneg _),
    hr.1.2, by simpa only [shape, neg_zero] using hr.1.2⟩

variable (hm : m.Pos)
include hm

theorem valid_start : m.Valid (start m M h p) := hm.valid_launch ..

theorem b_pos : 0 < 2 * m.bStar := mul_pos two_pos hm.bStar_pos

theorem rad_pos (hp : 0 < p.1) : 0 < rad m p := div_pos hp (b_pos hm)

theorem mul_rad (p : Plane) : 2 * m.bStar * rad m p = p.1 :=
  mul_div_cancel₀ _ (b_pos hm).ne'

theorem launchOf_shape (hh : h ≠ 0) (hp : 0 < p.1) :
    launchOf m h (shape m h p) = p := by
  simp only [launchOf, shape, mul_div_cancel_left₀ _ hh,
    Real.sqrt_sq (rad_pos hm hp).le, mul_rad hm]

theorem shape_launchOf (hh : h < 0) (hp : p.1 ≤ 0) :
    shape m h (launchOf m h p) = p := by
  simp only [shape, rad, launchOf, mul_div_cancel_left₀ _ (b_pos hm).ne',
    Real.sq_sqrt (div_nonneg_of_nonpos hp hh.le), mul_div_cancel₀ _ hh.ne]

variable (t : TailSpec) (g : GateSpec)

theorem safe_bdd (g : GateSpec) (hh : h < 0) : BddAbove (safe m D M h) := by
  refine ((g.compact hm D M).image (continuous_launchOf m h).fst).bddAbove.mono ?_
  exact fun r hr => ⟨_, gate_of_safe hh hr, congrArg Prod.fst (launchOf_shape hm hh.ne hr.1.1)⟩

theorem frontier_double (g : GateSpec) (hh : h < 0)
    (hr : r ∈ closure (safe m D M h)) (hn : r ∉ safe m D M h) (hp : 0 < r) :
    (r, 0) ∈ doubles m D M h := by
  have c := (g.compact hm D M).isClosed.preimage
    ((continuous_shape m h).comp (continuous_id.prodMk (continuous_const (y := 0))))
  have hx := closure_minimal (fun _ hs => gate_of_safe hh hs) c hr
  have e : Marked m D M h (r, 0) := ⟨hp, hx.2.forward⟩
  have ha : HalfPara m D M h (r, 0) := ⟨e, fun he => hn ⟨e, he⟩⟩
  exact ⟨ha, by rwa [reverse_axis]⟩

include t

theorem isOpen_launchHyper :
    IsOpen {x : Plane | m.Hyper D (m.launch M x.1 x.2)} :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    ((continuous_launch m M).continuousAt.eventually
      (t.open_hyper (hm.valid_launch ..) hx)).mono fun _ h => h (hm.valid_launch ..)

theorem Hyper.eventually (hp : Hyper m D M h p) :
    ∀ᶠ x in 𝓝 (h, p), Hyper m D M x.1 x.2 := by
  filter_upwards [(continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hp.pos)),
    (smooth_shape m).continuous.continuousAt.eventually
      ((isOpen_launchHyper hm t).eventually_mem hp.hyper)] with _ e g
  exact ⟨e, g⟩

theorem isOpen_domain : IsOpen (domain m D M) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    (((continuous_fst.prodMk (smooth_reverse.continuous.comp continuous_snd)).continuousAt.eventually
      (Hyper.eventually hm t hx.1))).and (Hyper.eventually hm t hx.2)

include g

theorem half_eventually {q v : ℝ} (hp : m.HalfGate D M q v)
    (hh : m.Hyper D (m.launch M q v)) :
    ∀ᶠ x in 𝓝 (q, v), m.HalfGate D M x.1 x.2 := by
  obtain ⟨s, hs, hd⟩ := hp
  obtain ⟨s', hs'⟩ := exists_gt s
  filter_upwards [g.local_test hm hs hd hs',
    (continuous_launch m M).continuousAt.eventually
      (t.open_direct (hm.valid_launch ..) hh (hd.clear.mono hs'.le) (hd.clear _ hs'))]
    with x e d
  exact e.mpr (d (hm.valid_launch ..))

theorem isOpen_safe : IsOpen (safe m D M h) := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have e : Tendsto (fun x => shape m h (x, 0)) (𝓝 r) (𝓝 (shape m h (r, 0))) :=
    ((continuous_shape m h).comp (continuous_id.prodMk continuous_const)).continuousAt
  have d : Tendsto (fun x => (h, x, (0 : ℝ))) (𝓝 r) (𝓝 (h, r, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [e.eventually (half_eventually hm t g hr.1.2 hr.2.hyper),
    d.eventually (Hyper.eventually hm t hr.2)] with x hm hh
  exact ⟨⟨hh.pos, hm⟩, hh⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate
