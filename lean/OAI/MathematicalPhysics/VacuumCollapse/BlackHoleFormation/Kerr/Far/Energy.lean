module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.EnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.EnergyCurrent
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.ShapeBounds
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TestIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Pointwise control of the current

Near infinity:
* Coercivity. The main damping term is nonnegative and controls
  the bulk density: `x` times the squared norm plus `1/x` times
  that of the Q projection.
* Boundary forms. Small symmetric perturbations give good sign and
  control at the endpoint and the outer wall.
* Errors of the energy estimate for any word. With polarized errors
  small and lower orders already small, these are negligible (up to
  the extra damping).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Energy

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped SmoothBranching.RealArith SmoothBranching.Ultra.Grow
open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {s : Shape E} {K : Option Axis → Jet d.zone (End E)}
variable {m : V 4 → ℝ} {W : Jet d.zone ℝ}

/-- Bulk density (before weighting). -/
def density (s : Shape E) (u : E) [UIdx] (z : d.zone.Loc) : ℝ :=
  x z * ‖u‖^2 + (x z)⁻¹ * ‖s.Q (ang z) u‖^2

variable {z : ∀ [UIdx], d.zone.Loc}

/-! ## Coercivity -/

lemma Admissible.bounded (hW : Admissible s m W) (z : ∀ [UIdx], d.zone.Loc) (a : Axis) :
    speed W a z ≲ 1 := by
  refine bound_one_iff.mpr ⟨4, .of_forall ?_⟩
  intro i
  rw [abs_le]
  cases a with
  | time => constructor <;> rarith [hW.time z]
  | radial => constructor <;> rarith [hW.radial z]
  | ang i => rw [hW.sphere z]; constructor <;> rarith

private lemma beta_range (hW : Admissible s m W) (hx : x z ≺ 1) :
    Ev (1/16 ≤ beta W z ∧ beta W z ≤ 4) := by
  have hc : Ev (0 ≤ 2 * x z / (2 - x z) ∧ 2 * x z / (2 - x z) ≤ 1/16) := by
    ugrow [hx, (weight_x z).1]
  filter_upwards [hc] with i hc
  unfold beta
  constructor <;> rarith [hc, hW.radial z]

private lemma damping_lower [FiniteDimensional ℝ E]
    (hs : s.Good) (hW : Admissible s m W) (hx : x z ≺ 1) (u : Hy E) :
    Ev (x z * s.g u (s.T (ang z) u) / 2 + (x z)⁻¹ * s.g u (s.A (ang z) u) / 32 ≤
      damping s (s.mainJ d) W u z) := by
  -- In the Q block the time term can be paid easily from A/x.
  let v : Hy E := s.Q (ang z) u
  have hQ : Ev ((speed W .time z + x z / 2) * s.g v (s.T (ang z) v) ≤
      (x z)⁻¹ * s.g u (s.A (ang z) u) / 32) := by
    ugrow [hW.bounded z .time, hx, (weight_x z).1,
      (hs.scale_T z v).1.1, hs.scale_A z u]
  filter_upwards [hQ, beta_range hW hx, (weight_x z).1] with i hQ hb xp
  -- The P block requires more care; we use the slow time assumption.
  have hP : (speed W .time z + x z / 2) * s.g u (s.P (ang z) u) ≤
      (3 - beta W z / 2) * x z * s.g u (s.P (ang z) u) := by
    rcases hW.slow z with h|h
    · exact mul_le_mul_of_nonneg_right (by rarith [h, hb.2 * xp]) ((hs.loc z).nonnegP u)
    · rw [h]; simp
  rw [damping_model W z hs hW, (hs.loc z).g_T]
  rarith [hP, hQ, hb.1 * (inv_pos.mpr xp) * ((hs.loc z).nonnegA u)]

lemma coercive [FiniteDimensional ℝ E]
    (hs : s.Good) (hW : Admissible s m W) (hx : x z ≺ 1) (u : Hy E) :
    Ev (0 ≤ damping s (s.mainJ d) W u z) ∧
      density s u z ≲ damping s (s.mainJ d) W u z := by
  unfold density
  ugrow [damping_lower hs hW hx u, (weight_x z).1, hs.scale_T z u, hs.scale_A z u]

/-! ## Boundary forms -/

structure Compatible (s : Shape E) (K : Option Axis → Jet d.zone (End E))
    (z : ∀ [UIdx], d.zone.Loc) : Prop where
  sym : Ev (∀ a : Axis, s.Sym (K a z))
  face (u : Hy E) : Ev (0 ≤ endForm s K u z) ∧ endForm s K u z ≐ ‖u‖^2
  wall (u : Hy E) : Ev (0 ≤ wallForm s K u z)

private lemma form_tiny (s : Shape E) (u : Hy E) {L : Hy (End E)} (hL : ‖L‖ ≺ 1) :
    s.g u (L u) ≺₀ ‖u‖^2 :=
  (s.pairing_op u u L).trans_little (by ugrow [hL])

private lemma end_eq (s : Shape E) (K : Option Axis → Jet d.zone (End E))
    [UIdx] (z : d.zone.Loc) (u : E) :
    endForm s K u z = s.g u (s.T (ang z) u) + s.g u (K (some .time) z u) :=
  map_add _ _ _

lemma compatible [FiniteDimensional ℝ E] (hs : s.Good) (hx : x z ≺ 1)
    (hsym : ∀ a : Axis, Ev (s.Sym (K a z))) (ht : ‖K (some .time) z‖ ≺ 1)
    {b : ℝ} (hb : b < 1) (hr : ‖K (some .radial) z - b • s.T (ang z)‖ ≺ 1) :
    Compatible s K z where
  sym := eventually_all.mpr hsym
  face u := by
    simp only [end_eq]
    ugrow [hs.scale_T z u, form_tiny s u ht]
  wall u := by
    let err : Hy ℝ :=
      s.g u (K (some .time) z u) -
        s.g u ((K (some .radial) z - b • s.T (ang z)) u) -
        x z / 2 * s.g u (s.P (ang z) u)
    have herr : err ≺₀ ‖u‖^2 :=
      ((form_tiny s u ht).sub (form_tiny s u hr)).sub (by ugrow [hx, s.form_P z u u])
    have main : Ev (0 ≤ (1-b) * s.g u (s.T (ang z) u) + err) := by
      ugrow [hs.scale_T z u, herr, sub_pos.mpr hb]
    filter_upwards [main, (weight_x z).1] with i hm xp
    rw [wallForm, end_eq, symb]
    simp only [err, Jet.run_add, Shape.run_mainJ, Shape.main, add_apply, sub_apply, smul_apply,
      map_add, map_sub, map_smul, smul_eq_mul] at hm ⊢
    rarith [hm, (inv_pos.mpr xp) * ((hs.loc z).nonnegA u)]

/-! ## Paying for errors -/

lemma density_controls (s : Shape E) (u : Hy E) (z : ∀ [UIdx], d.zone.Loc) :
    x z * ‖u‖^2 ≲ density s u z ∧
    (x z)⁻¹ * ‖s.Q (ang z) u‖^2 ≲ density s u z := by
  unfold density
  ugrow [(weight_x z).1]

private lemma radial_tiny (hs : s.Good) {u v : Hy E} {r : Hy ℝ}
    (hu : density s u z ≲ r) (hv : density s v z ≺₀ r) (p q : ℝ) :
    s.g u (s.radial d p q z v) ≺₀ r := by
  simp only [form_radial]
  apply Little.add
  · ugrow [(density_controls s u z).1.trans hu,
      (density_controls s v z).1.trans_little hv, s.form_P z u v]
  · ugrow [(density_controls s u z).2.trans hu,
      (density_controls s v z).2.trans_little hv, hs.form_A z u v]

/-- Acceptable errors in the weighted current, before the cutoff cost. -/
structure Controlled (s : Shape E) (K : Option Axis → Jet d.zone (End E))
    (W : Jet d.zone ℝ) (v : Jet d.zone E)
    (z : ∀ [UIdx], d.zone.Loc) (r : Hy ℝ) : Prop where
  body : Lower (damping s K W (v z) z - 2 * s.g (v z) (s.Lj K v z)) r
  cutoff : density s (v z) z ≺₀ r →
    s.g (v z) (symb s K (some .radial) z (v z)) ≺₀ r

private lemma mul_tiny {a b r : Hy ℝ} (ha : a ≲ 1) (hb : b ≺₀ r) : a * b ≺₀ r := by
  simpa only [one_mul] using ha.mul_little hb

section
variable {n : ℕ} {w : Word} {u : Jet d.zone E} {h : Hy ℝ}
local notation "v" => s.spin.Ys w u

private lemma coeff_tiny (hp : s.Polar K u z n h) (hw : w.length ≤ n)
    (j : Option Axis) :
    s.g (v z) (K j z (v z)) ≺₀ h^2 :=
  hp.coeff j w [] w hw (Nat.zero_le _) hw (by simp; omega)

private lemma damping_tiny (hn : 0 < n) (hW : Admissible s m W)
    (hx : x z ≺ 1) (hp : s.Polar K u z n h) (hw : w.length ≤ n) :
    damping s K W (v z) z ≺₀ h^2 := by
  refine Little.sub (mul_tiny (.const 2) (coeff_tiny hp hw _)) (Little.sum fun a _ => ?_)
  have hd : (d.vec a).div z ≲ 1 := by
    by_cases ha : a = .radial
    · simp only [Drum.div_vec, ite_eq_left ha]
      ugrow [hx]
    · simp only [Drum.div_vec, ite_eq_right ha]
      exact .zero
  exact Little.add (hp.coeff a w [a] w hw hn hw (by simp; omega))
    (mul_tiny ((hW.bounded z a).add hd) (coeff_tiny hp hw _))

variable (hs : s.Good) (hp : s.Polar K u z n h) (hw : w.length ≤ n)
    (hv : density s (s.spin.Ys w u z) z ≲ h^2)
    (hlow : ∀ b : Word, b.length < w.length → density s (s.spin.Ys b u z) z ≺₀ h^2)
include hs hp hw hv hlow

private lemma error_tiny {e : Jet d.zone E} (he : s.Error K u w.length e) :
    s.g (v z) (e z) ≺₀ h^2 := by
  induction he with
  | zero =>
    simp only [Jet.run_zero, map_zero]
    exact .zero
  | add _ _ ha hb =>
    simp only [Jet.run_add, map_add]
    exact ha.add hb
  | smul c _ ha =>
    simp only [Jet.run_real_smul, map_smul, smul_eq_mul]
    exact mul_tiny (.const c) ha
  | lower p q b hb => exact radial_tiny hs hv (hlow b hb) p q
  | coeff j a b ha hb hab =>
    exact hp.coeff j w a b hw (ha.trans hw) (hb.trans hw) (by omega)

/-- Commutator and equation errors are acceptable. -/
lemma controlled (hn : 0 < n) (hW : Admissible s m W) (hx : x z ≺ 1) :
    Controlled s K W v z (h^2) where
  body := by
    obtain ⟨e, he, eqn⟩ := hs.Ys_Lj K u w
    refine ⟨_, (damping_tiny hn hW hx hp hw).sub (mul_tiny (.const 2)
      ((hp.source w hw).sub (error_tiny hs hp hw hv hlow he))), .of_forall ?_⟩
    intro i
    rw [eqn, Jet.run_add, Jet.run_add, Jet.run_real_smul, Jet.run_ap,
      map_add, map_add, map_smul, smul_eq_mul]
    have hb : 0 ≤ s.g (v z) (s.bonus d z (v z)) := by
      rw [Shape.bonus, form_radial]
      have xp := d.good.x_pos z.property
      rarith [xp * ((hs.loc z).nonnegP (v z)), (inv_pos.mpr xp) * ((hs.loc z).nonnegA (v z))]
    rarith [(Nat.cast_nonneg (α := ℝ) (w.count Axis.radial)) * hb]
  cutoff hv' := by
    simp only [symb, Shape.mainJ_radial, Jet.run_add, add_apply, map_add]
    exact (radial_tiny hs hv hv' _ _).add (coeff_tiny hp hw _)
end

/-! ## Radial cutoff and conclusion for a generic field -/

/-- A radial cutoff that confines us near infinity. -/
structure Screen (χ : Jet d.zone ℝ) : Prop where
  radial [UIdx] (z : d.zone.Loc) : ∀ a, a ≠ .radial → χ.Z a z = 0
  range (z : ∀ [UIdx], d.zone.Loc) : Ev (0 ≤ χ z) ∧ χ z ≲ 1
  bound (z : ∀ [UIdx], d.zone.Loc) : χ.Z .radial z ≲ 1
  support {z : ∀ [UIdx], d.zone.Loc} :
    ¬ x z ≺ 1 → Ev (χ z = 0 ∧ χ.Z .radial z = 0)

def Lit (χ : Jet d.zone ℝ) (z : ∀ [UIdx], d.zone.Loc) : Prop :=
  Ev (χ z = 1) ∧ Ev (χ.Z .radial z = 0)

/-- Bookkeeping: separate a positive main term in negative divergence. -/
private lemma collect {d e c t w j r R : Hy ℝ}
    (hw : Ev (0 < w)) (hc : Ev (0 ≤ c) ∧ c ≲ 1)
    (hd : Ev (0 ≤ d)) (he : Lower e r) (ht : t ≺₀ r)
    (scale : w * r ≐ R)
    (hj : Ev (-j = w * (c * (d + e) - t))) :
    Lower (-j) R ∧ (j ≺₀ R → c * d ≺₀ r) := by
  obtain ⟨f, hf, hfe⟩ := he
  let err : Hy ℝ := w * (c * f - t)
  have herr : err ≺₀ R :=
    (Bound.rfl.mul_little ((mul_tiny hc.2 hf).sub ht)).trans_bound scale.1
  have hpos : Ev (0 ≤ w * (c * d)) := by ugrow [hw, hc.1, hd]
  have hlo : Ev (w * (c * d) ≤ -j - err) := by
    filter_upwards [hj, hfe, hw, hc.1] with i hj hfe hw hc
    unfold err
    rw [hj]
    rarith [hw * hc * hfe]
  refine ⟨⟨err, herr, ?_⟩, fun hj' => ?_⟩
  · exact (hpos.and hlo).mono fun ⟨hp, hl⟩ => sub_nonneg.mp (hp.trans hl)
  · have hneg := (neg_same _).1.trans_little hj'
    ugrow [(Bound.of_le hpos hlo).trans_little (hneg.sub herr), hw, scale]

lemma Admissible.ev_pos (hW : Admissible s m W) (z : ∀ [UIdx], d.zone.Loc) :
    Ev (0 < W z) := .of_forall (hW.pos z)

namespace Screen
variable {χ : Jet d.zone ℝ} (hχ : Screen χ) {v : Jet d.zone E} {r R : Hy ℝ}
include hχ

/-- Bulk estimate and recovery criterion at a point. The cutoff must
cover the desired estimate (lit, or already small). We separate the local
scale `r` (density budget) from the probe scale `R` (after weighting). -/
lemma bulk [FiniteDimensional ℝ E] (hs : s.Good) (hW : Admissible s m W)
    (hK : x z ≺ 1 → Compatible s K z)
    (hv : x z ≺ 1 → Controlled s K W v z r)
    (cover : x z ≺ 1 → Lit χ z ∨ density s (v z) z ≺₀ r)
    (scale : W z * r ≐ R) :
    Lower (-(current s K W χ v).div z) R ∧
      ((current s K W χ v).div z ≺₀ R → x z ≺ 1 → density s (v z) z ≺₀ r) := by
  by_cases hx : x z ≺ 1
  · have fee : χ.Z .radial z * s.g (v z) (symb s K (some .radial) z (v z)) ≺₀ r := by
      rcases cover hx with h|h
      · ugrow [h.2]
      · exact mul_tiny (hχ.bound z) ((hv hx).cutoff h)
    obtain ⟨hpos, hd⟩ := coercive hs hW hx (v z)
    obtain ⟨hl, recover⟩ := collect (j := (current s K W χ v).div z)
      (hW.ev_pos z) (hχ.range z) hpos (hv hx).body fee scale (by
        filter_upwards [(hK hx).sym] with i hsym
        rw [neg_div K W χ v z hs (hW.pos z) (fun _ => hsym) (hχ.radial z),
          add_sub_assoc])
    refine ⟨hl, fun hj _ => ?_⟩
    rcases cover hx with h|h
    · ugrow [h.1, recover hj, hd]
    · exact h
  · refine ⟨.of_nonneg ?_, fun _ h => (hx h).elim⟩
    filter_upwards [hχ.support hx] with i hz
    rw [neg_div K W χ v z hs (hW.pos z) (fun h => (h hz.1).elim) (hχ.radial z),
      hz.1, hz.2, zero_mul, zero_mul, sub_self, mul_zero]

lemma face (hW : Admissible s m W)
    (hK : x z ≺ 1 → Compatible s K z)
    (cover : x z ≺ 1 → Lit χ z ∨ ‖v z‖^2 ≺₀ r)
    (scale : W z * r ≐ R) :
    Ev (0 ≤ current s K W χ v z 0) ∧
      (current s K W χ v z 0 ≺₀ R ↔ (x z ≺ 1 → ‖v z‖^2 ≺₀ r)) := by
  simp only [time_flux]
  by_cases hx : x z ≺ 1
  · obtain ⟨hp, hf⟩ := (hK hx).face (v z)
    have hw := hW.ev_pos z
    refine ⟨?_, fun hj _ => ?_, fun hv => ?_⟩
    · ugrow [(hχ.range z).1, hw, hp]
    · rcases cover hx with h|h
      · ugrow [hj, hf.2, scale, hw, h.1]
      · exact h
    · ugrow [(hχ.range z).2, hf.1.trans_little (hv hx), scale]
  · have hz := (hχ.support hx).mono fun h => h.1
    exact ⟨by ugrow [hz], fun _ h => (hx h).elim, fun _ => by ugrow [hz]⟩

lemma outer (hW : Admissible s m W) (hK : x z ≺ 1 → Compatible s K z)
    (v : Jet d.zone E) :
    Ev (0 ≤ tx (x z) (ang z) ⬝ᵥ current s K W χ v z) := by
  simp only [outer_flux]
  by_cases hx : x z ≺ 1
  · ugrow [(hχ.range z).1, hW.ev_pos z, (weight_x z).1, (hK hx).wall (v z)]
  · filter_upwards [hχ.support hx] with i hz
    rw [hz.1, zero_mul, zero_mul, zero_mul]

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Energy
