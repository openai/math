module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Stair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Rect.Product

/-!
# Grading with translations

Given a board and arbitrary series, grade its arena and all scores,
then translate jointly in each component. This preserves validity
because the extension rectangle descends compatibly. The cost effect
is exact from interval mass increments, and allows a one-sided comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

open BSD.P2 BSD.P2.SimpleScore
open Filter hiding map_inf map_sup map_top map_bot
open scoped Topology

namespace Setup

universe uL

variable {s : Setup.{uL}} {ι : Type} [Fintype ι]

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Arena.grade (U : Arena.{uL}) (d : Series U.L ι) :
    Arena.{uL} where
  L := d.lat
  vol := d.grFn U.vol
  full := d.isFull_grFn U.full
  unit := by rw [Series.grFn_top, U.unit, U.full.vol.bot, sub_zero]

namespace Board

variable (B : s.Board) (d : Series B.amb.L ι) (z : ι → ℝ)

abbrev grade : s.Board where
  amb := B.amb.grade d
  X l := d.grShift z (B.X l)
  b := B.b

lemma pass_grade (h : B.Pass) : (B.grade d z).Pass := by
  have hj : (B.grade d z).join ≤ d.grShift z B.join :=
    Finset.sup'_le _ _ fun i _ => d.grShift_mono z
      (Finset.le_sup' (fun i => B.X (some i)) (Finset.mem_univ i))
  refine ⟨h.b_pos, ?_⟩
  exact (mgf_mono (d.isVol_grFn B.amb.full.vol) hj le_rfl).trans
    ((d.mgf_grShift _ _ z B.amb.full.vol).trans h.test)

section
variable {U : Arena.{uL}} (R : Rect B.amb.vol s.probe.vol U.vol)

abbrev rect_grade :
    Rect (d.grFn B.amb.vol) s.probe.vol ((d.map R.left).grFn U.vol) :=
  R.series d s.probe.full.vol.modular U.full.isSize

lemma pad_grade :
    (B.grade d z).pad (U.grade _) (B.rect_grade d R) =
    (B.pad U R).grade (d.map R.left) z := by
  symm
  exact congrArg (fun X => Board.mk (U.grade (d.map R.left)) X B.b)
    (funext fun l => R.grShift_left d s.probe.full.vol.modular U.full.isSize z (B.X l))

lemma append_grade (u H) :
    (B.grade d z).append (U.grade _) (B.rect_grade d R) u H =
    (B.append U R u H).grade (d.map R.left) z := by
  symm
  exact congrArg (fun X => Board.mk (U.grade (d.map R.left)) X (B.b*s.factor u))
    (funext fun l => R.grShift_sum d s.probe.full.vol.modular U.full.isSize
      B.amb.full.vol.modular z (B.X l) ((H l).scale u))

end

lemma valid_grade {t} (h : B.Valid t) : (B.grade d z).Valid t := by
  refine ⟨fun C => ∃ (Y : s.Board) (a : Series Y.amb.L ι), Y.Valid t ∧ C = Y.grade a z, ?_, B, d, h, rfl⟩
  constructor
  · rintro _ ⟨B, d, h, rfl⟩
    exact B.pass_grade d z (valid_game.pass _ h)
  · rintro _ ⟨B, d, h, rfl⟩
    obtain ⟨U, R, hp, he⟩ := valid_game.extend _ h
    refine ⟨U.grade (d.map R.left), B.rect_grade d R, ⟨_, _, hp, B.pad_grade d z R⟩, ?_⟩
    intro c hc
    obtain ⟨H, hM, hv⟩ := he c hc
    exact ⟨H, hM, _, _, hv, B.append_grade d z R ..⟩

lemma D_grade (l) (u : d.lat) :
    (B.grade d z).D l u =
      ∑ i, ((B.shift (z i)).D l (u i) - (B.shift (z i)).D l (d.band i).lo) := by
  have hd (z' x) : (B.shift z').D l x =
      (B.X l).localLaw B.amb.vol x (fun y => s.ψ l (y+z')) := by
    rw [D, X_shift, localLaw_shift, FiniteLaw.map_apply]
  simp_rw [hd]
  exact d.localLaw_grShift _ z B.amb.full.vol.modular u (s.ψ l)

lemma D_grade_shift (l y) (u : d.lat) :
    ((B.grade d z).shift y).D l u =
      ∑ i, ((B.shift (z i+y)).D l (u i) - (B.shift (z i+y)).D l (d.band i).lo) := by
  rw [D_shift, D_grade, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [D_shift, mul_add, Real.exp_add]
  ring

lemma F_grade_shift (y) (u : d.lat) :
    ((B.grade d z).shift y).F u =
      ∑ i, ((B.shift (z i+y)).F (u i) - (B.shift (z i+y)).F (d.band i).lo) := by
  simp_rw [F, D_grade_shift, Finset.mul_sum, ←Finset.sum_sub_distrib, ←mul_sub]
  rw [Finset.sum_comm]

lemma F_grade (u : d.lat) :
    (B.grade d z).F u =
      ∑ i, ((B.shift (z i)).F (u i) - (B.shift (z i)).F (d.band i).lo) := by
  simp_rw [F, D_grade, Finset.mul_sum, ←Finset.sum_sub_distrib, ←mul_sub]
  rw [Finset.sum_comm]

lemma stable_grade {t}
    (h : ∀ i, B.MaxAt (z i) (d.band i).lo ∧ B.MaxAt (z i+s.κ*t) (d.band i).hi) :
    (B.grade d z).Stable t where
  base x := by
    rw [F_grade]
    exact Finset.sum_nonpos fun i _ => sub_nonpos.mpr ((h i).1 _)
  tip x := by
    rw [F_grade_shift, F_grade_shift]
    exact Finset.sum_le_sum fun i _ => sub_le_sub ((h i).2 _) le_rfl

lemma D_top_grade (l) :
    (B.grade d z).D l ⊤ =
      ∑ i, Real.exp (s.a l * z i) * (d.band i).diff (B.D l) := by
  rw [D_grade]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_shift, D_shift, ← mul_sub]
  rfl

/-- Effect on cost of translating one band. -/
def effect (b : Band B.amb.L) (y : ℝ) :=
  ∑ l, s.v l * (((Real.exp (s.a l*y) - 1) / s.a l) * b.diff (B.D l))

lemma effect_compare {X : Option s.I → SimpleScore B.amb.L} (h : ∀ l, B.X l ≤ X l)
    (b : Band B.amb.L) {y} (hy : y ≤ 0) :
    (Board.mk B.amb X B.b).effect b y ≤ B.effect b y := by
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonpos_left
      (localLaw_incr_le B.amb.full.vol (h l) (s.ψ_mono l) b.le) ?_) (s.v_pos l).le
  rcases (s.a_ne l).lt_or_gt with ha|ha
  · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.one_le_exp
      (mul_nonneg_of_nonpos_of_nonpos ha.le hy))) ha.le
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ha.le hy))) ha.le

lemma cost_D :
    B.cost = ∑ l, s.v l * (B.D l ⊤ / s.a l) := by
  simp only [cost, D_eq, sq, div_mul_eq_div_div]

lemma cost_grade :
    (B.grade d z).cost - B.cost = ∑ i, B.effect (d.band i) (z i) := by
  unfold effect
  rw [cost_D, cost_D, ←Finset.sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : ∑ i, (d.band i).diff (B.D l) = B.D l ⊤ := by rw [d.tel, D_bot, sub_zero]
  rw [D_top_grade, ← he]
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma effect_single {a u y m d : ℝ} (ha : a ≠ 0) (hu : u ≠ 0) :
    ((Real.exp (a*-(u*y)) - 1)/a * (m/a)) / (d*u^2) =
      coeff₂ (a*u) (-y) * (m/d) - y*((m/a)/(d*u)) := by
  rw [← mul_neg, ← mul_assoc, exp_coeff, coeff₁]
  field_simp
  ring

lemma effect_expand (b : Band B.amb.L) (u y D₀) (hu : u ≠ 0) :
    B.effect b (-(u*y)) / (D₀*u^2) =
      (∑ l, s.v l * (coeff₂ (s.a l*u) (-y) * (b.diff (B.μ l) / D₀))) -
      y * (b.diff B.F / (D₀*u)) := by
  simp only [effect, Band.diff, F, D_eq, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_div_assoc, effect_single (s.a_ne l) hu]
  ring

/-! ### Cost of append and the finite growth bound -/

variable {U : Arena.{uL}} (R : Rect B.amb.vol s.probe.vol U.vol) {u : ℝ}

lemma μ_exp (l) :
    B.μ l ⊤ = s.w l * (B.X l).law B.amb.vol (fun x => Real.exp (s.a l*x)) := by
  rw [μ_top, ← FiniteLaw.eval_const_mul]
  rfl

lemma μ_top_append (hu : 0 ≤ u) (H l) :
    (B.append U R u H).μ l ⊤ =
      B.μ l ⊤ * (H l).law s.probe.vol (fun x => Real.exp (s.a l*u*x)) := by
  rw [μ_exp, μ_exp]
  change s.w l * (R.sum (B.X l) ((H l).scale u)).law U.vol _ = _
  rw [R.law_sum_exp _ _ B.amb.full.vol s.probe.full.vol U.full.vol.modular,
    law_scale _ _ hu, FiniteLaw.map_apply, ← mul_assoc]
  simp only [mul_assoc]

/-- Taylor lower term for relative gain on append (before grading). -/
def gain (u) :=
  (∑ l, s.v l * (((s.G l).sq s.probe.vol / 2 - s.δ) * (B.μ l ⊤ / B.d))) +
    s.A * (B.F ⊤ / (B.d*u))

private lemma gain_term {a u D : ℝ} (ha : a ≠ 0) (hu : u ≠ 0) (hD : D ≠ 0)
    (v m w A : ℝ) :
    v*(w*(m/D)) + A*((v*(m/a))/(D*u)) =
    (v*((m*(1+a*u*A+(a*u)^2*w))/a^2) - v*(m/a^2)) / (D*u^2) := by
  field_simp
  ring

lemma cost_append {H} (hu : 0 < u) (h : s.Move u H) :
    B.gain u ≤ ((B.append U R u H).cost - B.cost) / (B.d*u^2) := by
  simp only [gain, F, D_eq, cost, ← Finset.sum_sub_distrib, Finset.sum_div,
    Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  rw [gain_term (s.a_ne _) hu.ne' B.d_pos.ne', B.μ_top_append R hu.le]
  have := B.d_pos
  have := s.v_pos l
  have := B.μ_top_pos l
  gcongr
  exact h.gain l

lemma growth_bound {t c : ℝ} (best : B.Best t) (ht : 0 < t) (hc : s.Scale c)
    {H} (hm : s.Move (t*c) H) (hv : (B.append U R (t*c) H).Valid t)
    (a : Series U.L ι) (hz : ∀ i, z i ≤ 0)
    (h : ∀ i,
      (B.append U R (t*c) H).MaxAt (z i) (a.band i).lo ∧
      (B.append U R (t*c) H).MaxAt (z i+s.κ*t) (a.band i).hi) :
    B.gain (t*c) +
      (∑ i, (B.append U R (t*c) s.G).effect (a.band i) (z i) / (B.d*(t*c)^2)) ≤
      s.r*s.θ*(1/2+2*s.δ) := by
  let B' := B.append U R (t*c) H
  have den_pos := mul_pos B.d_pos (sq_pos_of_pos (mul_pos ht hc.pos))
  have hg := (div_le_iff₀ den_pos).mpr
    (best.growth c hc (B'.grade a z) (B'.valid_grade a z hv) (B'.stable_grade a z h) rfl)
  have he : ∑ i, (B.append U R (t*c) s.G).effect (a.band i) (z i) ≤
      (B'.grade a z).cost - B'.cost := by
    rw [cost_grade]
    refine Finset.sum_le_sum fun i _ =>
      B'.effect_compare (X := fun l => R.sum (B.X l) ((s.G l).scale (t*c)))
        (fun l => R.sum_mono le_rfl (scale_mono _ (hm.hi l))) _ (hz i)
  rw [← Finset.sum_div]
  linear_combination hg + B.cost_append R (mul_pos ht hc.pos) hm +
    div_le_div_of_nonneg_right he den_pos.le

end Board
end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
