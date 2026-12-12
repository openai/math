module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
Radial estimate from size bound.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates

open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Protocol
open scoped Alphabet

open Real Adapter OAI.NumberTheory.Transcendence.Schanuel.Circuit
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

private lemma soft (L : TensorBand) {k} (s : ThermalData k)
    {J T e : ℝ} (j : 0 ≤ J) (t : 0 < T) (pos : 0 < e)
    {x : s.c.fuel.A L.X} (h : Arena.Caps 0 T x)
    (cheap : ((2*J + T)*T) *
      max 0 (s.c.fuel.A.length x / (T * log k) - width (Hi L) / log k) < e^2) :
    RadialCap L s J T x (volume L J T k + e) := by
  refine ⟨h, (sq_lt_sq₀ ?_ ?_).mp ?_⟩

  · positivity
  · unfold volume; positivity
  have k' := log_pos (one_lt_two.trans_le s.c.large)
  have a := width_nonneg (Lo L)
  have b := width_nonneg (Hi L)
  have w : width L.X = width (Lo L) + width (Hi L) :=
    ArithmeticLayout.width_low_high L.rack
  rw [add_sq, volume, sq_sqrt (by positivity), div_pow, sq_sqrt k'.le,
    Arena.dist_shift_sq, Arena.length_anchor, w]
  have cheap' := (mul_le_mul_of_nonneg_left (le_max_right ..)
    (show 0 ≤ (2*J+T)*T by positivity)).trans_lt cheap
  apply lt_of_lt_of_le _ (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  field_simp at cheap' ⊢
  linarith only [cheap', h.dist_lower]

lemma heard_gentle :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale} {P : Protocol S}
      {n : Ix} {R : ★ Region} {y : P.Sample (stereo n R)},
      (∀ q, ValuedLattice.size (y q) ≤ budget S.ρ n R) →
      ∀ {q θ x}, SampleMatch y q x θ → ∀ {J e : ★ ℝ}, Limited J → 0 ≤ J → 0 < st e →
        ☆(RadialCap ⟨n,R⟩ ⬡(q.thermalData) J ⬡(P.t.width) x (⬡(bellVol n R S.k J P.t.width) + e)) := by
  eventually M =>
  rintro _ S P n R y cheap q θ x ⟨z,-,rep⟩ J e lim j ep
  have c := rep.caps
  have t := P.good.width_pos
  have p := cheap ⟨q,z⟩
  rw [rep.size, budget, Wire.mass, zoom_apply, zoom_apply] at p

  have tiny {a b : ★ ℝ} (h : trim a ≤ trim b) : Tiny (max 0 (a - b)) := by
    rw [← trim_zero_iff, trim_max, map_zero, map_sub, max_eq_left (sub_nonpos.mpr h)]
  have ti := ((((Limited.ofNat 2).mul lim).add P.good.limited).mul
    P.good.limited).mul_tiny (tiny p)
  have ev := pos_of_st_pos ep
  have el := limited_of_st_ne_zero ep.ne'
  have done := ti.limited.lt_of_st_lt (el.pow 2) (by rw [ti.st_zero, el.st_pow]; positivity)
  transfer +merge [c,t,j,ev,done]

  rename_i T
  apply soft _ _ j t ev
  · simpa [Therm.width, Arena.shift_shift, sub_eq_add_neg] using c.shift (-T.l)
  · rw [Arena.length_shift, add_sub_cancel_right] at done
    have w : width (pairedTest (R.high 0) n).W = width (Hi ⟨n,R⟩) :=
      width_congr (duetRack n.α (R.high 0)).flat.toEquiv
    rw [w, Nat.cast_ofNat] at done
    exact done

lemma bellVol_limited :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good → ∀ {R : ★ Region}, Fit S R →
      ∀ (n : Ix), Finite n.E →
      ∀ {J T : ★ ℝ}, Limited J → Limited T → Limited (bellVol n R S.k J T) := by
  eventually M =>
  intro _ S g R f n hn J T j t
  have w := Wire.narrow_iff.mp (f.small n hn).narrow
  let lo := ☆(width (Lo ⟨n,R⟩)) / S.ρ
  let hi := ☆(width (Hi ⟨n,R⟩)) / S.ρ
  obtain ⟨a,b,e⟩ : 0 ≤ lo ∧ 0 ≤ hi ∧ (stereo n R).cost / S.ρ = lo + hi := by
    have p := g.k.log.nonneg
    transfer +zeta [p]
    refine ⟨div_nonneg (width_nonneg _) p, div_nonneg (width_nonneg _) p, ?_⟩
    rw [← add_div]
    exact congrArg (· / _) (ArithmeticLayout.width_low_high (duetRack n.α R))

  rw [e] at w
  convert (((j.pow 2).mul (w.of_le a (le_add_of_nonneg_right b))).add
    (((j.add t).pow 2).mul (w.of_le b (le_add_of_nonneg_left a)))).sqrt using 1
  transfer +zeta
  rw [volume, add_div, mul_div_assoc, mul_div_assoc]

end OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates
