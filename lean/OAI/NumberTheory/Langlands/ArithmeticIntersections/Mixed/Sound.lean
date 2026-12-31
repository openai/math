module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Cue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Soundness (tame inputs and restriction to smaller domains)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands Geometry.Langlands

open Filter Topology Arith BLine

open _root_.MeasureTheory in
private theorem tame_of_lc {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A} {x : K → S A}
    {U : Set (BLine K)} (hU : IsOpen U) {b : ℝ}
    (range : ∀ z, pt z ∈ U → x z ∈ Set.Icc 0 (shift 0 b))
    (lc : ∀ z, pt z ∈ U → ∀ᶠ y in 𝓝 z, x y = x z) :
    Jensen.TameOn U x where
  tail p hp := by
    refine ⟨1,zero_lt_one,Real.exp b,?_⟩
    filter_upwards [(tendsto_pt_cn p).eventually (hU.eventually_mem hp)] with z hz
    obtain ⟨lo,hi⟩ := range z hz
    let μ := displacement 0 (x z)
    have h : ∀ᵐ t ∂μ, Real.exp (1*|t|) ≤ Real.exp b := by
      have h₀ : ∀ᵐ t ∂μ, 0 ≤ t := (le_ae_displacement ..).mpr (by simpa)
      filter_upwards [h₀,(ae_displacement_le ..).mpr hi] with t hl hr
      rw [one_mul, abs_of_nonneg hl]
      exact Real.exp_le_exp.mpr hr

    have hi : Integrable (fun t => Real.exp (1*|t|)) μ := by
      refine (integrable_const (Real.exp b)).mono' (by fun_prop) ?_
      filter_upwards [h] with t ht using by simpa using ht
    refine ⟨hi,(integral_mono_ae hi (integrable_const (Real.exp b)) h).trans ?_⟩
    simp [μ]
  small z hz c _ M hM := by
    filter_upwards [lc z hz] with y hy
    simp [hy, displacement_self, Jensen.ExpBound, hM.le]
    exact integrable_dirac (by simp)

variable [BoxBranchAPI] [LMS.RevalueAPI.{0}] {p : Nat.Primes}

theorem Stream.Meets.tame {R : Arith} {X : R.Bundle} {v : R.Place}
    {s : Stream p v X} {e : v.Eval} {hx : 0 < X.rank} {F : GField}
    {ι} {r : Request F} {q a ε}
    (h : s.Meets e hx ι r q a ε) {S : Study (Tilt p (Cp p))} {U} (dom : S.Domain U)
    {w} (fit : r.Fits p w) (loc : r.Local ι) {c : Cue p} (hc : c.Good S U a) :
    Jensen.TameOn U (s.play e hx c) :=
  tame_of_lc dom.isOpen (fun _ => Stream.play_range hc)
    (fun _ hz => (hc.same dom fit loc hz).mono fun _ => h.same)

namespace Flow

variable {B : Base} {s : Spindle B.R} {T : PlaceTower} {d : Flow B s}

theorem Good.sound (h : d.Good T) : (d.marking T).Sound := by
  intro p
  constructor
  · rintro e S U dom _ _ ⟨_,ok,hx,hc⟩
    exact (h.meets ok hx _).tame dom ok.fits ok.uniform hc
  · rintro e S U V _ dom sub _ _ ⟨_,ok,hx,hc⟩
    exact Gen.play dom ok hx (hc.restrict sub)

theorem QuotLaw.sound (h : d.QuotLaw T p) : (d.quotients T).SoundAt p where
  tame := by
    rintro e S U dom _ _ ⟨_,ok,ex,_,hc⟩
    exact ((h.fulfills ok ex).meets _).tame dom ok.fits ok.uniform hc
  anti := by
    rintro e S U V _ dom sub _ _ ⟨_,ok,ex,hx,hc⟩
    exact QuotGen.play dom ok ex hx (hc.restrict sub)

end Flow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
