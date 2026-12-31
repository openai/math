module

public import OAI.MathematicalPhysics.NewtonianGravity.Frame
public import OAI.MathematicalPhysics.NewtonianGravity.Five.System.Classical
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Center
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Physical systems and units (Paper V)

* `powers`: any finite sum of pair interactions as in §1.
* `Gravity`: data of a Newtonian system, including its mass frame.
  `P.system` is the corresponding `System`. As throughout, coordinate spaces
  may be abstract Euclidean spaces. In particular, `Frame.lab` and its
  restriction `Frame.center` give laboratory and center-of-mass coordinates.
* `P.Reference m`: the corresponding units of Paper I, masses `m` summing to
  one and normalized gravitational constant one. We use these normalized
  coordinates to specify levels and reference volumes (Paper V §11); this
  convention also allows unnormalized system parameters (§12).
  Physical velocity and normalized time are obtained by multiplying normalized
  velocity and physical time, respectively, by `P.speed`.
* `P.embedPhase`, `P.readPhase`: convert from normalized phase coordinates
  (Paper I: positions, velocities) to physical mass coordinates (Paper V:
  `x`, `p`), and back.

Specialization of the abstract classical setup.

* `powers_pot`, `powers_reg`: this is exactly the desired power interaction.
* `powers_explosion`, `powers_super`: growth defined with diameter or with
  position norm is equivalent, by uniform motion of the center of mass.
* `Gravity.pot`: Newtonian potential.
* `Gravity.Reference` API: correspondence of dynamics in reference units
  and physical units on compatible launches (centered if necessary).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped FastNormed

section

/-- Parameters for one power interaction. `c` is the **signed** coefficient
(and we also allow zero). -/
structure Interaction (ι : Type) where
  i : ι
  j : ι
  ne : i ≠ j
  alpha : ℝ
  c : ℝ
  alpha_pos : 0 < alpha
  alpha_lt : alpha < 2

variable {ι : Type} [Fintype ι] {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : Mass ι}

section

variable [FiniteDimensional ℝ E]

/-- Normalizing the pair difference to a coisometry and absorbing the scale
into the coefficient. -/
def Interaction.pair (F : Frame m d E) (hd : 2 ≤ d) (a : Interaction ι) : Pair E d where
  hd := hd
  Q := F.pairMap a.i a.j
  Q_sq := F.pairMap_square a.ne
  alpha := a.alpha
  c := a.c * F.pairScale a.i a.j ^ (-a.alpha)
  alpha_pos := a.alpha_pos
  alpha_lt := a.alpha_lt

/-- The system given by any finite family of power interactions. -/
def powers (F : Frame m d E) (hd : 2 ≤ d)
    {I : Type} [Fintype I] (a : I → Interaction ι) : System E where
  d := d
  I := I
  pair n := (a n).pair F hd

end

/-- Data for Newtonian gravity. -/
structure Gravity (ι : Type) [Fintype ι] (d : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  mass : Mass ι
  frame : Frame mass d E
  G : ℝ
  G_pos : 0 < G
  count : 2 ≤ Fintype.card ι
  dim : 2 ≤ d

namespace Gravity

variable (P : Gravity ι d E)

/-- Per **ordered** pair; thus the factor of one half. -/
def interaction (ij : {ij : ι × ι // ij.1 ≠ ij.2}) : Interaction ι where
  i := ij.val.1
  j := ij.val.2
  ne := ij.property
  alpha := 1
  c := P.G * (P.mass ij.val.1 * P.mass ij.val.2 / 2)
  alpha_pos := zero_lt_one
  alpha_lt := one_lt_two

open Classical in
/-- Newtonian system in mass coordinates. -/
def system [FiniteDimensional ℝ E] : System E :=
  powers P.frame P.dim P.interaction

theorem total_pos : 0 < P.mass.total :=
  haveI := Fintype.one_lt_card_iff_nontrivial.mp P.count
  P.frame.positive.total_pos

include P in
theorem nontrivial [FiniteDimensional ℝ E] : Nontrivial E :=
  P.frame.nontrivial P.count (zero_lt_two.trans_le P.dim)

/-- The mass ratios `m` for normalized coordinates. -/
structure Reference (m : Mass ι) : Prop where
  total : m.total = 1
  scale : P.mass = P.mass.total • m

def normalized : Mass ι := P.mass.total⁻¹ • P.mass

theorem reference_normalized : P.Reference P.normalized where
  total := by
    change ∑ i, P.mass.total⁻¹ * P.mass i = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ P.total_pos.ne'
  scale := (smul_inv_smul₀ P.total_pos.ne' _).symm

theorem reference_self (h : P.mass.total = 1) : P.Reference P.mass :=
  ⟨h, by rw [h, one_smul]⟩

theorem Reference.positive {P : Gravity ι d E} (hr : P.Reference m) : m.Pos := by
  intro i
  have h : 0 < P.mass.total * m i := (P.frame.positive i).trans_eq (congrFun hr.scale i)
  exact pos_of_mul_pos_right h P.total_pos.le

/-- Conversion factor to normalized time, and from normalized velocity. -/
def speed : ℝ := √(P.G * P.mass.total)

theorem speed_pos : 0 < P.speed :=
  Real.sqrt_pos_of_pos (mul_pos P.G_pos P.total_pos)

theorem speed_of_normalized (hG : P.G = 1) (hM : P.mass.total = 1) : P.speed = 1 := by
  rw [speed, hG, hM, one_mul, Real.sqrt_one]

/-- Convert normalized coordinates (positions, velocities) to physical mass
coordinates, centering first if appropriate. -/
def embedPhase : Phase ι d →L[ℝ] E × E :=
  P.frame.embed.prodMap (P.speed • P.frame.embed)

/-- Convert back. Thus position is read as `P.frame.pos`, and normalized
velocity as the same map times `P.speed⁻¹`. -/
def readPhase : E × E →L[ℝ] Phase ι d :=
  P.frame.pos.prodMap (P.speed⁻¹ • P.frame.pos)

theorem embedPhase_apply (z) :
    P.embedPhase z = (P.frame.embed z.1, P.speed • P.frame.embed z.2) := rfl

theorem readPhase_apply (w) :
    P.readPhase w = (P.frame.pos w.1, P.speed⁻¹ • P.frame.pos w.2) := rfl

theorem embed_read (w) : P.embedPhase (P.readPhase w) = w := by
  simp only [P.embedPhase_apply, P.readPhase_apply, map_smul, P.frame.embed_pos,
    smul_inv_smul₀ P.speed_pos.ne', Prod.mk.eta]

end Gravity

end

/-! ## Power interactions -/

open Set Filter
open scoped Topology RealInnerProductSpace

variable {ι : Type} [Fintype ι] {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : Mass ι}

section Powers

variable (F : Frame m d E) (hd : 2 ≤ d)

private theorem interaction_pot (a : Interaction ι) (x : E) :
    (a.pair F hd).pot x = a.c * ‖F.pos x a.i - F.pos x a.j‖ ^ (-a.alpha) := by
  have hs := F.pairScale_pos a.i a.j
  change a.c * F.pairScale a.i a.j ^ (-a.alpha) * ‖F.pairMap a.i a.j x‖ ^ (-a.alpha) = _
  rw [mul_assoc, ← Real.mul_rpow hs.le (norm_nonneg _), F.pairMap_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_inv_cancel_left₀ hs.ne', F.diff_apply]

private theorem interaction_regular (a : Interaction ι) (x : E) :
    (a.pair F hd).Q x ≠ 0 ↔ F.pos x a.i ≠ F.pos x a.j := by
  change F.pairMap a.i a.j x ≠ 0 ↔ _
  have h := inv_ne_zero (F.pairScale_pos a.i a.j).ne'
  rw [F.pairMap_apply, F.diff_apply, Ne, smul_eq_zero, or_iff_right h, sub_eq_zero]

private theorem interaction_cm (a : Interaction ι) (x : E) :
    m.cm (F.pos ((a.pair F hd).force x)) = 0 := by
  have hm (y) : m.cm (F.pos ((F.pairMap a.i a.j).adjoint y)) = 0 := by
    rw [F.pairMap_adjoint, map_smul, map_smul, F.diff_adjoint_cm, smul_zero]
  rw [Pair.force, map_smul, map_smul]
  exact smul_eq_zero_of_right _ (hm _)

variable {I : Type} [Fintype I] (a : I → Interaction ι)

theorem powers_pot (x : E) :
    (powers F hd a).pot x =
      ∑ n, (a n).c * ‖F.pos x (a n).i - F.pos x (a n).j‖ ^ (-(a n).alpha) :=
  Finset.sum_congr rfl fun n _ => interaction_pot F hd (a n) x

theorem powers_reg (x : E) :
    x ∈ (powers F hd a).reg ↔ ∀ n, F.pos x (a n).i ≠ F.pos x (a n).j :=
  forall_congr' fun n => interaction_regular F hd (a n) x

private theorem powers_cm_force (x : E) : m.cm (F.pos ((powers F hd a).force x)) = 0 := by
  rw [System.force, map_sum, map_sum]
  exact Finset.sum_eq_zero fun n _ => interaction_cm F hd (a n) x

end Powers

/-! ## Growth

Pass from norm to diameter (and back) after dividing by a scale on which
the center of mass is bounded. Use scale 1 at a finite end; at the infinite
end we may use t in place of 1+t. -/

private theorem tendsto_of_affine_bound {l : Filter ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f l atTop) (A B : ℝ) (hA : 0 ≤ A)
    (h : ∀ᶠ t in l, f t ≤ A * (B + g t)) : Tendsto g l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h, hf.eventually (eventually_gt_atTop (A * (B + b)))] with t ht h'
  exact le_of_not_gt fun he =>
    (h'.trans_le ht).not_ge (mul_le_mul_of_nonneg_left (add_le_add_right he.le _) hA)

omit [FiniteDimensional ℝ E] in
private theorem growth_iff [Nonempty ι] (F : Frame m d E)
    (x : ℝ → E) (r : ℝ → ℝ) (l : Filter ℝ) (B : ℝ)
    (h : ∀ᶠ t in l, 0 ≤ r t ∧ ‖m.cm (F.pos (x t))‖ / r t ≤ B) :
    Tendsto (fun t => ‖x t‖ / r t) l atTop ↔
      Tendsto (fun t => diameter (F.pos (x t)) / r t) l atTop := by
  constructor
  · intro hx
    refine tendsto_of_affine_bound hx ‖F.embed‖ B (norm_nonneg _) (h.mono fun t ht => ?_)
    have hle := F.embed.le_opNorm_of_le (F.positive.norm_le_cm_add_diameter (F.pos (x t)))
    rw [F.embed_pos] at hle
    apply (div_le_div_of_nonneg_right hle ht.1).trans
    rw [mul_div_assoc, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add_left ht.2 _) (norm_nonneg _)
  · intro hd
    refine tendsto_of_affine_bound hd (2 * ‖F.pos‖) 0 (by positivity) (h.mono fun t ht => ?_)
    rw [zero_add, ← mul_div_assoc, mul_assoc]
    exact div_le_div_of_nonneg_right ((diameter_le_norm _).trans
      (mul_le_mul_of_nonneg_left (F.pos.le_opNorm _) zero_le_two)) ht.1

private theorem line_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (x v : G) (s : Side) {t r A : ℝ} (ht : 0 < t) (hr : 1 ≤ r) (h : t ≤ A * r) :
    ‖x + s.time t • v‖ / r ≤ ‖x‖ + A * ‖v‖ := by
  have hs : ‖s.time t‖ = t := by
    cases s
    · exact Real.norm_of_nonneg ht.le
    · exact (norm_neg _).trans (Real.norm_of_nonneg ht.le)
  rw [div_le_iff₀ (zero_lt_one.trans_le hr)]
  apply (norm_add_le ..).trans
  rw [norm_smul, hs, add_mul, mul_right_comm A]
  exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) hr)
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem mul_tendsto_iff {l : Filter ℝ} {f g p : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hp : Tendsto p l (𝓝 c)) (h : f =ᶠ[l] fun t => g t * p t) :
    Tendsto f l atTop ↔ Tendsto g l atTop := by
  rw [tendsto_congr' h]
  refine ⟨fun hf => ?_, fun hg => hg.atTop_mul_pos hc hp⟩
  apply (hf.atTop_mul_pos (inv_pos.mpr hc) (hp.inv₀ hc.ne')).congr'
  exact (hp.eventually_ne hc.ne').mono fun _ ht => mul_inv_cancel_right₀ ht _

omit [FiniteDimensional ℝ E] in
private theorem long_norm (x : ℝ → E) :
    Tendsto (fun t => ‖(1 + t)⁻¹ • x t‖) atTop atTop ↔
      Tendsto (fun t => ‖x t‖ / t) atTop atTop := by
  have hp : Tendsto (fun t : ℝ => t⁻¹ + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using tendsto_inv_atTop_zero.add_const (1 : ℝ)
  symm
  apply mul_tendsto_iff zero_lt_one hp
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hr := add_pos zero_lt_one ht
  have he : t⁻¹ + 1 = (1 + t) / t := by rw [add_div, one_div, div_self ht.ne']
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, he, mul_comm _ ‖x t‖,
    ← mul_div_assoc, inv_mul_cancel_right₀ hr.ne']

private theorem affine_proj {H G : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (X : VF H) {z : H} (L : H →L[ℝ] G) (c : G)
    (hc : ∀ s ∈ X.times z, L (X.vec (X.flow s z)) = c)
    {t} (ht : t ∈ X.times z) : L (X.flow t z) = L z + t • c := by
  have h0 := X.zero_mem_times.mpr (X.mem_dom ht)
  have hd (s) (hs : s ∈ X.times z) :
      HasDerivAt (fun t => L (X.flow t z) - t • c) 0 s := by
    have hl := L.hasFDerivAt.comp_hasDerivAt _ (X.hasDerivAt_flow hs)
    simpa only [hc s hs, one_smul, sub_self] using! hl.sub ((hasDerivAt_id' s).smul_const c)
  have h := (X.isOpen_times z).is_const_of_deriv_eq_zero
    (X.ordConnected_times z).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht h0
  rw [X.flow_zero, zero_smul, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

section Powers

variable (F : Frame m d E) (hd : 2 ≤ d) {I : Type} [Fintype I] (a : I → Interaction ι)
local notation "S" => powers F hd a

open ContinuousLinearMap in
/-- Uniform center motion, for lab or center-of-mass coordinates. -/
theorem powers_cm {t z} (ht : t ∈ (S).vf.times z) :
    m.cm (F.pos ((S).vf.flow t z).1) = m.cm (F.pos z.1) + t • m.cm (F.pos z.2) := by
  let L := m.cm.comp F.pos
  refine affine_proj (S).vf (L.comp (fst ℝ E E)) (L z.2) ?_ ht
  intro s hs
  have h := affine_proj (S).vf (L.comp (snd ℝ E E)) 0
    (fun _ _ => powers_cm_force F hd a _) hs
  rw [smul_zero, add_zero] at h
  exact h

variable [Nonempty ι]

private theorem powers_growth (s : Side) {z} (hz : z ∈ (S).omega)
    (r : ℝ → ℝ) (A : ℝ)
    (h : ∀ᶠ t in (S).vf.endFilter s z, 1 ≤ r t ∧ t ≤ A * r t) :
    Tendsto (fun t => ‖((S).vf.flow (s.time t) z).1‖ / r t) ((S).vf.endFilter s z) atTop ↔
    Tendsto (fun t => diameter (F.pos ((S).vf.flow (s.time t) z).1) / r t)
      ((S).vf.endFilter s z) atTop := by
  refine growth_iff F _ _ _ (‖m.cm (F.pos z.1)‖ + A * ‖m.cm (F.pos z.2)‖) ?_
  filter_upwards [h, (S).vf.eventually_time_mem_times s hz] with t hr ht
  refine ⟨zero_le_one.trans hr.1, ?_⟩
  rw [powers_cm F hd a ht.2]
  exact line_bound _ _ _ ht.1 hr.1 hr.2

/-- Equivalent diameter formulation of explosion. -/
theorem powers_explosion (s : Side) (z) :
    z ∈ (S).explosion s ↔
      z ∈ (S).omega ∧ (S).vf.life s z ≠ ⊤ ∧
      Tendsto (fun t => diameter (F.pos ((S).vf.flow (s.time t) z).1))
        ((S).vf.endFilter s z) atTop := by
  refine and_congr_right fun hz => and_congr_right fun hT => ?_
  have h : ∀ᶠ t in (S).vf.endFilter s z, 1 ≤ (1 : ℝ) ∧ t ≤ ((S).vf.life s z).toReal * 1 := by
    rw [mul_one, VF.endFilter, endFilter_of_ne_top hT]
    filter_upwards [self_mem_nhdsWithin] with _ ht using ⟨le_rfl, le_of_lt ht⟩
  simpa only [div_one] using powers_growth F hd a s hz (fun _ => 1) _ h

/-- Equivalent diameter formulation of superhyperbolicity. -/
theorem powers_super (s : Side) (z) :
    z ∈ (S).super s ↔
      z ∈ (S).omega ∧ (S).vf.life s z = ⊤ ∧
      Tendsto (fun t => diameter (F.pos ((S).vf.flow (s.time t) z).1) / t) atTop atTop := by
  refine and_congr_right fun hz => and_congr_right fun hT => (long_norm _).trans ?_
  have he : (S).vf.endFilter s z = atTop := by rw [VF.endFilter, hT, endFilter_top]
  have h : ∀ᶠ t in (S).vf.endFilter s z, 1 ≤ t ∧ t ≤ 1 * t := by
    rw [he]
    exact (eventually_ge_atTop 1).mono fun t ht => ⟨ht, (one_mul t).ge⟩
  simpa only [he] using powers_growth F hd a s hz (fun t => t) 1 h

end Powers

namespace Gravity

/-! ## Newtonian system -/

variable (P : Gravity ι d E)

open Classical in
private theorem offdiag (f : ι → ι → ℝ) (h : ∀ i, f i i = 0) :
    (∑ n : {ij : ι × ι // ij.1 ≠ ij.2}, f n.val.1 n.val.2) = ∑ i, ∑ j, f i j := by
  rw [← Fintype.sum_prod_type' f,
    ← Fintype.sum_subtype_add_sum_subtype (fun ij : ι × ι => ij.1 ≠ ij.2)]
  symm
  refine add_eq_left.mpr (Finset.sum_eq_zero ?_)
  rintro ⟨⟨i, j⟩, hij⟩ _
  obtain rfl : i = j := not_ne_iff.mp hij
  exact h i

open Classical in
theorem pot (x : E) : P.system.pot x = P.G * P.mass.U (P.frame.pos x) := by
  rw [system, powers_pot]
  let f (i j : ι) := P.G * (P.mass i * P.mass j / 2) *
    ‖P.frame.pos x i - P.frame.pos x j‖ ^ (-1 : ℝ)
  refine (offdiag f (fun i => ?_)).trans ?_
  · unfold f
    rw [sub_self, norm_zero, Real.rpow_neg_one, inv_zero, mul_zero]
  · simp only [f, Real.rpow_neg_one, Mass.U, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

open Classical in
theorem reg (x : E) : x ∈ P.system.reg ↔ P.frame.pos x ∈ regularConfig := by
  rw [system, powers_reg, mem_regularConfig]
  exact ⟨fun h i j hij => h ⟨(i, j), hij⟩, fun h n => h n.property⟩

theorem force {x : E} (hx : x ∈ P.system.reg) :
    P.system.force x = P.G • P.frame.embed (P.mass.accel (P.frame.pos x)) := by
  have hq := (P.reg x).mp hx
  have hu := ((P.mass.differentiableAt_U hq).hasFDerivAt.comp x
    P.frame.pos.hasFDerivAt).const_mul P.G
  refine ext_inner_right ℝ fun y => ?_
  rw [← P.system.fderiv_pot_apply hx, funext P.pot]
  simp only [Function.comp_apply] at hu
  rw [hu.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
    P.mass.fderiv_U_apply hq, real_inner_smul_left, P.frame.inner_embed_left]
  rfl

theorem omega_read (w) : w ∈ P.system.omega ↔ P.readPhase w ∈ ordinary :=
  P.reg w.1

theorem omega_embed (z) : P.embedPhase z ∈ P.system.omega ↔ z ∈ ordinary := by
  change P.frame.embed z.1 ∈ P.system.reg ↔ z.1 ∈ regularConfig
  rw [P.reg, mem_regularConfig, mem_regularConfig]
  have h (i j : ι) :
      P.frame.pos (P.frame.embed z.1) i = P.frame.pos (P.frame.embed z.1) j ↔ z.1 i = z.1 j := by
    rw [← sub_eq_zero, ← P.frame.diff_apply, P.frame.diff_embed, sub_eq_zero]
  simp only [Ne, h]

/-- A reference point which belongs to the chosen frame. -/
def Compatible (z : Phase ι d) : Prop :=
  P.readPhase (P.embedPhase z) = z

namespace Reference

variable {P} (R : P.Reference m)
include R

omit [FiniteDimensional ℝ E] in
theorem cm_mass (q : Config ι d) : P.mass.cm q = m.cm q := by
  rw [P.mass.cm_apply]
  have h i : P.mass i = P.mass.total * m i := congrFun R.scale i
  simp only [h, mul_smul, ← Finset.smul_sum]
  rw [inv_smul_smul₀ P.total_pos.ne', ← R.positive.smul_cm, R.total, one_smul]

omit [FiniteDimensional ℝ E] in
theorem compatible {z} (h : P.frame.centered → m.com z = 0) : P.Compatible z := by
  have := Fintype.one_lt_card_iff_nontrivial.mp P.count
  have h' (hc : P.frame.centered) :
      P.mass.cm z.1 = 0 ∧ P.mass.cm z.2 = 0 := by
    rw [R.cm_mass, R.cm_mass]
    exact R.positive.com_eq_zero.mp (h hc)
  simp only [Compatible, P.embedPhase_apply, P.readPhase_apply, map_smul,
    P.frame.pos_embed_fixed z.1 (fun hc => (h' hc).1),
    P.frame.pos_embed_fixed z.2 (fun hc => (h' hc).2),
    inv_smul_smul₀ P.speed_pos.ne', Prod.mk.eta]

omit [FiniteDimensional ℝ E] in
private theorem accel_mass (q : Config ι d) :
    P.mass.accel q = P.mass.total • m.accel q := by
  have h i : P.mass i = P.mass.total * m i := congrFun R.scale i
  funext i
  simp only [Pi.smul_apply, Mass.accel_apply, h, mul_smul, Finset.smul_sum]

private theorem force_scaled {x} (hx : x ∈ P.system.reg) :
    P.system.force x =
      P.speed • P.speed • P.frame.embed (m.accel (P.frame.pos x)) := by
  rw [P.force hx, R.accel_mass, map_smul, smul_smul, smul_smul, speed,
    Real.mul_self_sqrt (mul_pos P.G_pos P.total_pos).le]

private theorem scale_embed :
    (m.vf d).Scale P.system.vf P.speed P.embedPhase where
  dom := fun z hz => (P.omega_embed z).mpr hz
  vec z hz := by
    have hx : P.frame.embed z.1 ∈ P.system.reg := (P.omega_embed z).mpr hz
    apply Prod.ext
    · rfl
    · change P.system.force (P.frame.embed z.1) =
        P.speed • P.speed • P.frame.embed (m.accel z.1)
      rw [R.force_scaled hx]
      have he : m.accel (P.frame.pos (P.frame.embed z.1)) = m.accel z.1 := by
        funext i
        simp only [Mass.accel_apply, ← P.frame.diff_apply, P.frame.diff_embed]
      rw [he]

private theorem scale_read :
    P.system.vf.Scale (m.vf d) P.speed⁻¹ P.readPhase where
  dom := fun w hw => (P.omega_read w).mp hw
  vec w hw := by
    apply Prod.ext
    · rfl
    · have h : P.mass.cm (m.accel (P.frame.pos w.1)) = 0 := by
        rw [R.cm_mass, Mass.cm_accel]
      change m.accel (P.frame.pos w.1) =
        P.speed⁻¹ • P.speed⁻¹ • P.frame.pos (P.system.force w.1)
      rw [R.force_scaled hw, map_smul, map_smul,
        P.frame.pos_embed_fixed _ (fun _ => h),
        inv_smul_smul₀ P.speed_pos.ne', inv_smul_smul₀ P.speed_pos.ne']

variable {z : Phase ι d}

/-- Physical time t corresponds to normalized time speed * t. -/
theorem flow_bridge (hz : P.Compatible z) (t : ℝ) :
    (t ∈ P.system.vf.times (P.embedPhase z) ↔ P.speed * t ∈ (m.vf d).times z) ∧
    P.system.vf.flow t (P.embedPhase z) = P.embedPhase ((m.vf d).flow (P.speed * t) z) :=
  R.scale_embed.conjugate R.scale_read (mul_inv_cancel₀ P.speed_pos.ne') hz t

theorem read_flow (hz : P.Compatible z) (t) :
    P.readPhase (P.system.vf.flow t (P.embedPhase z)) = (m.vf d).flow (P.speed * t) z := by
  have h := (R.scale_read.conjugate R.scale_embed (inv_mul_cancel₀ P.speed_pos.ne')
    (P.embed_read (P.embedPhase z)) (P.speed * t)).2
  rw [hz, inv_mul_cancel_left₀ P.speed_pos.ne'] at h
  exact h.symm

theorem compatible_flow (hz : P.Compatible z) (t) :
    P.Compatible ((m.vf d).flow t z) := by
  obtain ⟨u, rfl⟩ : ∃ u, P.speed * u = t :=
    ⟨_, mul_inv_cancel_left₀ P.speed_pos.ne' t⟩
  rw [Compatible, ← (R.flow_bridge hz u).2, R.read_flow hz]

theorem life_bridge (hz : P.Compatible z) (s : Side) :
    (m.vf d).life s z = ENNReal.ofReal P.speed * P.system.vf.life s (P.embedPhase z) :=
  (m.vf d).life_scale P.system.vf s P.speed_pos fun t => (R.flow_bridge hz t).1

theorem life_top (hz : P.Compatible z) (s : Side) :
    (m.vf d).life s z = ⊤ ↔ P.system.vf.life s (P.embedPhase z) = ⊤ := by
  rw [R.life_bridge hz, ENNReal.mul_eq_top,
    and_iff_right (ENNReal.ofReal_pos.mpr P.speed_pos).ne']
  exact or_iff_left (fun h => ENNReal.ofReal_ne_top h.1)

private theorem pos_at (hz : P.Compatible z) (s : Side) (t) :
    P.frame.pos (P.system.vf.flow (s.time t) (P.embedPhase z)).1 =
      ((m.vf d).flow (s.time (P.speed * t)) z).1 := by
  rw [s.time_mul]
  exact congrArg Prod.fst (R.read_flow hz (s.time t))

theorem explosion_bridge (hz : P.Compatible z) (s : Side) :
    P.embedPhase z ∈ P.system.explosion s ↔ m.Explosive s z := by
  classical
  have := Fintype.one_lt_card_iff_nontrivial.mp P.count
  have hf :
      map (P.speed * ·) (P.system.vf.endFilter s (P.embedPhase z)) =
        (m.vf d).endFilter s z := by
    rw [VF.endFilter, VF.endFilter, map_mul_endFilter P.speed_pos, R.life_bridge hz]
  rw [Mass.Explosive, Ne, R.life_top hz, ← hf, tendsto_map'_iff]
  refine (powers_explosion P.frame P.dim P.interaction s _).trans ?_
  refine and_congr (P.omega_embed z) (and_congr Iff.rfl (tendsto_congr ?_))
  exact fun t => congrArg diameter (R.pos_at hz s t)

theorem super_bridge (hz : P.Compatible z) (s : Side) :
    P.embedPhase z ∈ P.system.super s ↔ m.Super s z := by
  classical
  have := Fintype.one_lt_card_iff_nontrivial.mp P.count
  have hf : map (P.speed * ·) atTop = atTop := (OrderIso.mulLeft₀ _ P.speed_pos).map_atTop
  rw [Mass.Super, R.life_top hz]
  conv_rhs => enter [2, 2, 2]; rw [← hf]
  rw [tendsto_map'_iff]
  refine (powers_super P.frame P.dim P.interaction s _).trans ?_
  refine and_congr (P.omega_embed z) (and_congr Iff.rfl
    (mul_tendsto_iff P.speed_pos tendsto_const_nhds (Eventually.of_forall fun t => ?_)))
  change diameter (P.frame.pos (P.system.vf.flow _ _).1) / t =
    diameter ((m.vf d).flow (s.time (P.speed * t)) z).1 / (P.speed * t) * P.speed
  rw [R.pos_at hz, mul_comm P.speed t, ← div_div, div_mul_cancel₀ _ P.speed_pos.ne']

end Reference
end Gravity

end OAI.MathematicalPhysics.NewtonianGravity.Five
