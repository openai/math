module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Snow.Opposition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exact
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Cold Gaussian law by exact Mellin, and thermal saturation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

open MeasureTheory ProbabilityTheory

def normal (v : ℝ) := gaussianReal 0 v.toNNReal

def target (v c : ℝ) := ∫ t, (t - -c)⁺ ∂normal v

@[simp] theorem normal_zero : normal 0 = Measure.dirac 0 := by simp [normal]

@[simp] theorem target_zero (c) : target 0 c = c⁺ := by simp [target]

namespace Snow

open H2 Fan

private theorem normal_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {v} (hv : 0 ≤ v)
    (h : ∀ x, mgf id μ x = Real.exp (v*x^2/2)) :
    μ = normal v := by
  symm
  unfold normal
  apply Measure.ext_of_complexMGF_id_eq
  show complexMGF id _ = _
  have e : mgf id (normal v) = mgf id μ := by
    ext x
    rw [normal,mgf_id_gaussianReal,h]
    simp [Real.coe_toNNReal v hv]
  unfold normal at e
  apply funext
  intro z
  apply eqOn_complexMGF_of_mgf e
  simp

private theorem normal_eq' {X} [Lattice X] [Shifted X] [FiniteArea X] {v} (hv : 0 ≤ v) (x y : X)
    (h : ∀ s > 0, (∫ t, Real.exp (t/s) ∂disp x y) = Real.exp (v/(2*s)/s))
    (k : ∀ s > 0, (∫ t, Real.exp (t/s) ∂disp y x) = Real.exp (v/(2*s)/s))
    [IsProbabilityMeasure (disp x y)] :
    disp x y = normal v := by
  refine normal_eq hv (fun r => ?_)
  rcases lt_trichotomy 0 r with hr|rfl|hr
  · have := h r⁻¹ (by positivity)
    simp only [div_inv_eq_mul, div_mul_eq_div_div, mul_comm _ r] at this
    exact this.trans (congrArg _ (by ring))
  · simp
  · have := k (-r)⁻¹ (inv_pos.mpr (neg_pos.mpr hr))
    rw [disp_swap,integral_map (by fun_prop) (by fun_prop)] at this
    simp only [div_inv_eq_mul, div_mul_eq_div_div,neg_mul_neg,mul_comm _ r] at this
    exact this.trans (congrArg _ (by ring))

variable {K : Type} [Field K]

private theorem curve_eq {M : Menu ℕ} (v : Venue ℕ K M ℤ) (X : M.rig ℤ)
    {p q : v.Planes X} (hp : v.Pair p p) (hq : v.Pair q q)
    (o : wt X = 1) {r} (hr : 0 ≤ r)
    (h : ∀ s > 0, Q v.axis (v.lot X) s p q = Real.exp (r/(2*s)/s))
    (k : ∀ s > 0, Q v.axis (v.lot X) s q p = Real.exp (r/(2*s)/s)) :
    curve v.axis (v.lot X) q.sheet 1 p.sheet = target r := by
  have mp := hp.aligned.frayed
  have mq := hq.aligned.frayed
  have := disp_prob (v.room.mass_eq _) (v.point X p) (v.point X q)
  have law : disp (v.point X p) (v.point X q) = normal r := by
    refine normal_eq' hr _ _ (fun s hs => ?_) (fun s hs => ?_)
    · rw [(v.mellin hp mq hs).2,o,div_one,k s hs]
    · rw [(v.mellin hq mp hs).2,o,div_one,h s hs]
  funext t
  rw [target,← law,disp_call,Venue.point, Venue.point, ← Raw.cmp_shift,
    gap,← Raw.cmp_sup,Raw.vol_cmp,Raw.vol_cmp,← gap,
    (v.holds_sit mq).call (v.holds_sit mp),o,div_one,neg_neg]

variable {a : Ambient} {A : Slot} [Live A]
namespace Court

variable (c : Court a K) (ha : a.Rated A) (F G : Fan)
include ha

theorem curve_target :
    curve east (lot A) (c.paddle A G).sheet 1 (c.paddle A F).sheet =
      target (F.sep G (a.rate A)) := by
  let M : Menu ℕ := ⟨Unit,fun _ => A,fun _ => Live.pos⟩
  let X : M.rig ℤ := Reg.atom ()
  let v : Venue ℕ K M ℤ := ⟨c.m,east,id,Int.castRingHom K, fun _ _ => logVal_int ..⟩
  refine curve_eq v X (p:=c.paddle A F) (q:=c.paddle A G) (c.opp ha F) (c.opp ha G)
    ?_ (F.sep_nonneg G (a.rate_nonneg A)) (fun _ h => ?_) (fun _ h => ?_)
  · exact Nat.cast_one
  · exact qrate ha (c.shape_paddle A F) (c.shape_paddle A G) h
  · rw [sep_comm]; exact qrate ha (c.shape_paddle A G) (c.shape_paddle A F) h

include c

theorem upper (t) :
    call a A F G t ≤ target (F.sep G (a.rate A)) t := by
  rw [← c.curve_target ha,curve,raise_sheet,
    gain.sheets (((c.opp ha G).aligned.frayed).shift t)
      (c.opp ha F).aligned.frayed (c.m.limited_one _),
    Plane.act_one,c.value ha F,sub_zero]
  exact c.bound ha F G t

theorem saturated {x : ℝ} (e : F = wire x) :
    call a A F G = target (F.sep G (a.rate A)) := by
  rcases (a.rate_nonneg A).eq_or_lt with r|r
  · funext t
    apply (c.upper ha F G t).antisymm
    rw [← r,sep,zero_div,zero_mul,target_zero]
    refine max_le ?_ (call_nonneg a F G ha _)
    rw [call_comm a F G ha]
    exact le_add_of_nonneg_left (call_nonneg a G F ha _)
  have h := c.opp ha F
  have i := h.aligned.frayed
  have j := (c.opp ha G).aligned.frayed
  have k := c.m.limited_one A
  subst F
  refine call_eq ha x G r ?_ (c.upper ha _ _) ?_ ?_
  · rw [← c.curve_target ha]
    exact curve.continuous j.ready i.ready k
  · simpa only [kernel,div_one,one_pow,mul_comm (Real.exp _),c.curve_target ha] using
      curve.integrable j.ready i.ready k one_pos
  · have b := h.earnings_eq j k one_pos
    rw [Plane.act_one,qrate ha (c.shape_paddle A G)
      (c.shape_paddle A (wire x)) one_pos,sep_comm] at b
    simpa only [earnings,kernel,div_one,mul_one,one_pow,mul_comm (Real.exp _),
      c.curve_target ha] using b

end Court
end Snow

open Fan
variable {a : Ambient} {A : Slot} [Live A]

theorem call_upper (ha : a.Rated A) (F G t) :
    call a A F G t ≤ target (F.sep G (a.rate A)) t := by
  obtain ⟨_,_,⟨c⟩⟩ := Snow.get a
  exact c.upper ha F G t

theorem call_wire (ha : a.Rated A) (x G) :
    call a A (wire x) G = target ((wire x).sep G (a.rate A)) := by
  obtain ⟨_,_,⟨c⟩⟩ := Snow.get a
  exact c.saturated ha _ G rfl

end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
