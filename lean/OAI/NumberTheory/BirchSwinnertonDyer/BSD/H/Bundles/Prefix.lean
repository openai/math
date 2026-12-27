module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Compat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Convolution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calls


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open BSD.SharedCat Filter Topology Degree Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
  [CompleteSpace X] [CompleteSpace Y]
  {D : Degree X} {E : Degree Y} {P : Degree Z}
  {l : X → Z} {r : Y → Z} (F : Frame D E P l r)

include F

/-- If z has the rank of a product with coefficient rank h, and is
not overweight at any prefix, charge its degree to the degree in the
first variable + the coefficient call. -/
theorem Frame.prefix_charge {z : Z} (hz : P.Rat z) {h : ℝ} (hh : 0 ≤ h)
    (hr : size z = h * size (⊤ : X)) (hp : ∀ x, size (z ⊓ l x) ≤ h * size x)
    (s : ℝ) :
    P.val z - s * size z ≤ h * D.val ⊤ + size (⊤ : X) * E.call s := by
  let g (t : ℝ) (x : X) :=
    P.val (z ⊓ l x) - (t+s) * size (z ⊓ l x) - size x * E.call s - h * D.call t
  -- Error on a slice, vanishing when a is the current prefix.
  have slice {a b : X} (ha : D.Rat a) (hb : D.Rat b) (hab : a ≤ b) (t : ℝ) :
      g t b - g t a ≤ (D.call t - (D.val a - t * size a)) * size (⊤ : Y) := by
    have : Fact (a ≤ b) := ⟨hab⟩
    have : Fact (l a ≤ l b) := ⟨F.l_mono hab⟩
    have c : (D.interval ha hb).call t ≤ D.call t - (D.val a - t * size a) :=
      interval_call_le _ _ (fun x _ _ hx ↦ by linarith only [le_call hx t])
    have bnd := ((charge (F.l_rat ha) (F.l_rat hb) (hz.inf (F.l_rat hb))
      inf_le_right (t+s)).trans (F.left_call ha hb _)).trans (conv_le_split _ _ t s)
    rw [inf_assoc, inf_eq_right.mpr (F.l_mono hab), size_Icc, Icc.coe_top] at bnd
    dsimp only [g]
    linarith only [bnd, mul_le_mul_of_nonneg_right c (size_nonneg (⊤ : Y))]
  let G t := g t (D.level t)
  have extend (t : ℝ) (x : X) (hx : D.Rat x) (h : D.level t ≤ x) : g t x ≤ G t := by
    simpa only [(D.wins_level t).2, sub_self, zero_mul, sub_nonpos] using
      slice (D.rat_level t) hx h t
  -- Summation by parts on slope slices; error proportional to mesh.
  have mono : Monotone G := by
    intro s₀ t₀ st
    rw [← sub_nonneg, ← sub_zero (0:ℝ)]
    apply P2.incr_le_incr (fun _ ↦ 0) G (fun t ↦ -h * size (D.level t)) st
    intro u t _ ut _
    have m := extend t (D.level u) (D.rat_level u) (D.level_anti ut.le)
    dsimp only [G, g] at m ⊢
    linarith only [m, mul_le_mul_of_nonneg_left (hp (D.level u)) (sub_nonneg.mpr ut.le),
      mul_le_mul_of_nonneg_left ((D.wins_level t).subgradient u) hh]
  -- Pay for both end pieces using vanishing tails.
  have nonpos (t : ℝ) : G t ≤ 0 := by
    rw [← zero_mul (size (⊤ : Y))]
    apply ge_of_tendsto (D.lim_call.mul_const _)
    filter_upwards [eventually_ge_atTop t] with u hu
    refine (mono hu).trans ?_
    have m := slice D.rat_bot (D.rat_level u) bot_le u
    have : g u ⊥ ≤ 0 := by simp [g,F.l_bot,mul_nonneg hh (D.call_nonneg u)]
    rw [val_bot, size_bot, mul_zero, sub_zero, sub_zero] at m
    dsimp only [G]
    linarith only [this,m]
  rw [← sub_nonpos, ← mul_zero h]
  refine ge_of_tendsto' (D.lim_put.const_mul h) fun t ↦ ?_
  have m := (extend t ⊤ D.rat_top le_top).trans (nonpos t)
  unfold g at m
  rw [F.l_top, inf_top_eq, hr] at m
  rw [put, hr]
  linarith only [m]


/-- The Lipschitz-penalized degree (n times rank distance). -/
public noncomputable def Degree.penalty (E : Degree Y) (y : Y) (n : ℝ≥0) : ℝ :=
  (E.tilt (gate y y n)).call n - n * size y

omit F in
public theorem Degree.penalty_limit {y : Y} (hy : E.Rat y) :
    Tendsto (fun n : ℕ ↦ E.penalty y n) atTop (𝓝 (E.val y)) := by
  have : Fact (y ≤ y) := ⟨le_rfl⟩
  have z : (E.interval hy hy).call 0 = 0 := le_antisymm
    (interval_call_le _ _ fun _ h k _ ↦ by simp [k.antisymm h])
    (call_nonneg _ _)
  simpa [penalty,z] using gate_limit hy hy 0

theorem Frame.prefix_penalty {z : Z} (hz : P.Rat z) (y : Y)
    (hr : size z = size y * size (⊤ : X))
    (hp : ∀ x, size (z ⊓ l x) ≤ size y * size x) (n : ℝ≥0) :
    P.val z ≤ size y * D.val ⊤ + size (⊤ : X) * E.penalty y n
      + 2 * (n:ℝ) * dirDist z (r y) := by
  have f : Frame D (E.tilt (gate y y n)) (P.tilt (gate (r y) (r y) n)) l r := by
    simpa using! F.tilt [] (gate y y n)
  have h := f.prefix_charge (hz.tilt _) (size_nonneg _) hr hp n
  rw [tilt_val _ _ hz, gate_score, hr] at h
  rw [penalty, dirDist, hr]
  linarith only [h]


public theorem Frame.prefix_interval {a b : X} (ha : D.Rat a) (hb : D.Rat b) (hab : a ≤ b)
    {z : Z} (hz : P.Rat z) (h : l a ≤ z) (k : z ≤ l b) (y : Y)
    (hr : size z - size (l a) = size y * (size b - size a))
    (hp : ∀ x, a ≤ x → x ≤ b →
      size (z ⊓ l x) - size (l a) ≤ size y * (size x - size a)) (n : ℝ≥0) :
    P.val z - P.val (l a) ≤ size y * (D.val b - D.val a) +
      (size b - size a) * E.penalty y n + 2 * (n:ℝ) * dirDist z (l a ⊔ r y) := by
  have : Fact (a ≤ b) := ⟨hab⟩
  have ab := h.trans k
  have : Fact (l a ≤ l b) := ⟨ab⟩
  let z' : Icc (l a) (l b) := ⟨z,h,k⟩
  have v := (F.restrict ha hb).prefix_penalty
    ((P.interval_rat _ _ z').mpr hz) y hr
    (fun x ↦ hp x x.property.1 x.property.2) n
  have leak : dirDist z' (F.right a b y) = dirDist z (l a ⊔ r y) := by
    change (size z - size (l a)) - (size (z ⊓ (l a ⊔ l b ⊓ r y)) - size (l a)) = _
    rw [inf_comm (l b), ← sup_inf_assoc_of_le _ ab, inf_comm _ (l b),
      ← inf_assoc, inf_eq_left.mpr k, dirDist]
    ring
  rw [interval_val _ _ _ hz, interval_top, leak] at v
  exact v

omit F [CompleteSpace Y]
namespace Degree

public lemma penalty_le_iff {y : Y} {n : ℝ≥0} {b : ℝ} :
    E.penalty y n ≤ b ↔ ∀ x, E.Rat x → E.val x - n * dist x y ≤ b := by
  rw [penalty, sub_le_iff_le_add]
  refine ⟨fun h x hx => ?_, fun h => call_le fun x hx => ?_⟩
  · have k := (le_call (hx.tilt (gate y y n)) n).trans h
    rw [tilt_val _ _ hx, gate_score] at k
    rw [dist_eq_dirDist_add, dirDist, dirDist, inf_comm y]
    linarith only [k]
  · replace hx := (E.tilt_rat ..).mp hx
    rw [tilt_val _ _ hx, gate_score]
    have k := h x hx
    rw [dist_eq_dirDist_add, dirDist, dirDist, inf_comm y] at k
    linarith only [k]

public lemma penalty_anti (E : Degree Y) (y) : Antitone (E.penalty y) :=
  fun _ _ h => penalty_le_iff.mpr fun x hx =>
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h)
      dist_nonneg)).trans (penalty_le_iff.mp le_rfl x hx)

public lemma penalty_lipschitz (E : Degree Y) (n : ℝ≥0) :
    LipschitzWith n (fun y => E.penalty y n) := by
  have oneWay (u v) : E.penalty u n ≤ E.penalty v n + n * dist u v := by
    apply penalty_le_iff.mpr
    intro x hx
    linarith only [penalty_le_iff.mp (le_refl (E.penalty v n)) x hx,
      mul_le_mul_of_nonneg_left (dist_triangle x u v) n.coe_nonneg]
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (oneWay _ _),
    sub_le_iff_le_add'.mpr (by rw [dist_comm]; exact oneWay _ _)⟩

end Degree
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
