module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Test cube, surrogate and error estimate

Near the center, interpolate from corners and truncate the model to
quadratic terms. Else use a crude bound. The error is bounded globally
by a sum of third powers of entry increments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

/-- Numeric laws of K needed even without fullness, for real widths. -/
structure KLaw (K : Duo → ℝ) : Prop where
  nonneg (u) : 0 ≤ K u
  bound (u) :
    K u ≤ max (u false).a 0 + max (u false).b 0 +
      max (u true).a 0 + max (u true).b 0
  mid (u d) : Duo.Cost ⊤ d → 2 * K (u + d) ≤ K u + K (u + d + d)

namespace TestBox

def center : Block := Block.ofEntries (1/1024) (7/8) (1/64)

def base : Duo := fun _ => center

def rad : ℝ := 1 / 65536

theorem rad_pos : 0 < rad := by unfold rad; norm_num

theorem rad_mem (S : Subfield ℝ) : rad ∈ S :=
  S.div_mem S.one_mem (ofNat_mem S _)

theorem center_mem (S : Subfield ℝ) : center.In S := by
  intro i
  have a := S.div_mem S.one_mem (ofNat_mem S 1024)
  have b := S.div_mem (ofNat_mem S 7) (ofNat_mem S 8)
  have x := S.div_mem S.one_mem (ofNat_mem S 64)
  fin_cases i
  · exact S.sub_mem a x
  · exact S.sub_mem b x
  · exact x

def cube (S : Subfield ℝ) : Cube S where
  lo i := center i - rad
  hi i := center i + rad
  lo_in i := S.sub_mem (center_mem S i) (rad_mem S)
  hi_in i := S.add_mem (center_mem S i) (rad_mem S)
  le i := by linarith only [rad_pos]

/-- End tests, independent of subfield. -/
def test : Cube.Ends → Duo := (cube ⊤).corner

theorem test_has (S) (e) : (cube S).Has (test e) := (cube S).has_corner e

private theorem small_of_bounds (U : Block)
    (ha : |U.a - 1/1024| ≤ 2/65536)
    (hb : |U.b - 7/8| ≤ 2/65536)
    (hx : |U.x - 1/64| ≤ 1/65536) :
    U.Small 5 := by
  rw [abs_le] at ha hb hx
  have p : 0 ≤ U.x := by linarith
  have m : (9/10000:ℝ) * (8/10) ≤ U.a * U.b :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have z : U.x ^ 2 ≤ (2/100:ℝ) ^ 2 := pow_le_pow_left₀ p (by linarith) _
  refine ⟨⟨by linarith, by linarith, ?_⟩, ?_, ?_⟩
  · unfold Block.det; linarith
  · rw [abs_of_nonneg p]; linarith
  · rw [abs_of_nonneg p]; linarith

theorem small {S} {u : Duo} (h : (cube S).Has u) : u.Small 5 := by
  intro b
  have band (i) : center i - rad ≤ u b i ∧ u b i ≤ center i + rad :=
    ⟨h.lo b i, h.hi b i⟩
  have a := band 0
  have d := band 1
  have x := band 2
  simp [center, Block.ofEntries, rad] at a d x
  apply small_of_bounds <;> rw [abs_le] <;> constructor
  all_goals simp only [Block.a, Block.b, Block.x]
  all_goals linarith

theorem step_upper {K : Duo → ℝ} (h : KLaw K) {p : ℝ}
    (ends : ∀ e, K (test e) - (test e).model ≤ p)
    {u} (hu : (cube ⊤).Has u) : K u - u.model ≤ p := by
  have m : (cube ⊤).Mid K := fun x d c _ _ _ => h.mid x d c
  apply Cube.maximum (m.sub (g := Duo.model) (fun x _ c => c.model x)) _ ends hu
  refine ⟨5, fun x a => ?_⟩
  have b := (small a).box a.mem (by norm_num)
  have ha (i) : max (x i).a 0 ≤ 1 := max_le (b.2 i).le_a zero_le_one
  have hd (i) : max (x i).b 0 ≤ 1 := max_le (b.2 i).le_b zero_le_one
  linarith only [ha false, ha true, hd false, hd true, h.bound x, b.model]

/-! ## The degree-2 surrogate -/

/-- Linear part of gap around center. -/
def lin (U : Block) : ℝ := (1 / 8) * U.a - (1 / 1024) * U.b + (1 / 32) * U.x

/-- Model at `base + d`, up to terms of degree 3 and 4. -/
def quad (d : Duo) : ℝ :=
  ((base + d) false).a * ((base + d) true).a +
    ((base + d) false).b * ((base + d) true).b -
    ((center.gap + lin (d false)) * (center.gap + lin (d true)) -
      center.gap * ((d false).det + (d true).det))

theorem quad_error (d : Duo) :
    (base + d).model - quad d =
      lin (d false) * (d true).det + (d false).det * lin (d true) -
      (d false).det * (d true).det := by
  have g (b) : ((base + d) b).gap = center.gap + lin (d b) - (d b).det := by
    simp only [Block.gap, Pi.add_apply, base, center, lin, Block.det,
      Block.add_a, Block.add_b, Block.add_x, Block.of_a, Block.of_b, Block.of_x]
    ring
  rw [Duo.model_eq, g, g, quad]
  ring

private theorem aa {x y a b : ℝ} (h : |x| ≤ a) (j : |y| ≤ b) : |x + y| ≤ a + b :=
  (abs_add_le _ _).trans (add_le_add h j)

private theorem ss {x y a b : ℝ} (h : |x| ≤ a) (j : |y| ≤ b) : |x - y| ≤ a + b := by
  rw [sub_eq_add_neg]; exact aa h (by simpa)

private theorem mm {x y a b : ℝ} (h : |x| ≤ a) (j : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul h j (abs_nonneg _) ((abs_nonneg _).trans h)

structure Bound (d : Duo) (n : ℝ) : Prop where
  a (b) : |(d b).a| ≤ n
  b (b) : |(d b).b| ≤ n
  x (b) : |(d b).x| ≤ n

def C : ℝ := 10000000000000000000

theorem C_pos : 0 < C := by unfold C; norm_num

variable {d : Duo} {n : ℝ}

theorem Bound.nonneg (h : Bound d n) : 0 ≤ n :=
  (abs_nonneg _).trans (h.a false)

theorem Bound.has (h : Bound d n) (hn : n ≤ rad / 2) :
    (cube ⊤).Has (base + d) := by
  have t (b i) : |d b i| ≤ rad := by
    fin_cases i
    · change |d b 0| ≤ _; rw [(d b).coord₀]
      exact (ss (h.a b) (h.x b)).trans (by linarith)
    · change |d b 1| ≤ _; rw [(d b).coord₁]
      exact (ss (h.b b) (h.x b)).trans (by linarith)
    · exact (h.x b).trans (by linarith [rad_pos])
  refine ⟨fun _ _ => trivial, fun b i => ?_, fun b i => ?_⟩
  · change center i - rad ≤ center i + d b i; linarith [(abs_le.mp (t b i)).1]
  · exact add_le_add le_rfl (abs_le.mp (t b i)).2

theorem Bound.lin_le (h : Bound d n) (b) : |lin (d b)| ≤ n := by
  rw [lin, abs_le]
  have := abs_le.mp (h.a b)
  have := abs_le.mp (h.b b)
  have := abs_le.mp (h.x b)
  constructor <;> linarith

theorem Bound.det_le (h : Bound d n) (b) : |(d b).det| ≤ 2 * n^2 := by
  rw [Block.det, sq, sq, two_mul]
  exact ss (mm (h.a b) (h.b b)) (mm (h.x b) (h.x b))

theorem Bound.inside (h : Bound d n) (hn : n ≤ rad / 2) :
    |(base + d).model - quad d| ≤ C * n^3 := by
  rw [quad_error]
  refine (ss (aa (mm (h.lin_le false) (h.det_le true))
    (mm (h.det_le false) (h.lin_le true))) (mm (h.det_le false) (h.det_le true))).trans ?_
  unfold C; unfold rad at hn
  have nn := pow_nonneg h.nonneg 3
  linarith [mul_le_mul_of_nonneg_left hn nn]

theorem Bound.outside {K : Duo → ℝ} (h : Bound d n) (hn : rad / 2 ≤ n) (k : KLaw K) :
    |K (base + d) - quad d| ≤ C * n^3 := by
  have a (b) : |((base + d) b).a| ≤ 1 + n := by
    simp only [Pi.add_apply, base, center, Block.add_a, Block.of_a]
    exact aa (by norm_num) (h.a b)
  have t (b) : |((base + d) b).b| ≤ 1 + n := by
    simp only [Pi.add_apply, base, center, Block.add_b, Block.of_b]
    exact aa (by norm_num) (h.b b)
  have q : |center.gap| ≤ 1 := by norm_num [Block.gap, center, Block.det]
  have gap (b) := aa q (h.lin_le b)
  have kk : |K (base + d)| ≤ 4 * (1+n) := by
    rw [abs_of_nonneg (k.nonneg _)]
    have p : 0 ≤ 1 + n := by linarith [h.nonneg]
    apply (k.bound _).trans
    rw [show 4 * (1+n) = (1+n)+(1+n)+(1+n)+(1+n) by ring]

    have f {x : ℝ} (h : |x| ≤ 1+n) : max x 0 ≤ 1+n := max_le (abs_le.mp h).2 p
    exact add_le_add (add_le_add (add_le_add (f (a _)) (f (t _))) (f (a _))) (f (t _))
  rw [quad]
  refine (ss kk (ss (aa (mm (a _) (a _)) (mm (t _) (t _)))
    (ss (mm (gap _) (gap _)) (mm q (aa (h.det_le _) (h.det_le _)))))).trans ?_
  unfold C; unfold rad at hn
  linarith only [hn, mul_le_mul_of_nonneg_left hn h.nonneg,
    mul_le_mul_of_nonneg_left hn (sq_nonneg n)]

def cost3 (U : Block) : ℝ := |U.a|^3 + |U.b|^3 + |U.x|^3

def fuel (d : Duo) : ℝ := cost3 (d false) + cost3 (d true)

private theorem max_cost3 {x y p q : ℝ} (nx : 0 ≤ x) (ny : 0 ≤ y) (a : x^3 ≤ p)
    (b : y^3 ≤ q) : (max x y)^3 ≤ p + q := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]; linarith [pow_nonneg nx 3]
  · rw [max_eq_left h]; linarith [pow_nonneg ny 3]

private def size (U : Block) := max (max |U.a| |U.b|) |U.x|

theorem fuel_bound (d : Duo) : ∃ n, Bound d n ∧ n^3 ≤ fuel d := by
  have nn (U : Block) : 0 ≤ size U := (abs_nonneg _).trans (le_max_right _ _)
  have cost (U : Block) : size U ^ 3 ≤ cost3 U :=
    max_cost3 ((abs_nonneg _).trans (le_max_right _ _)) (abs_nonneg _)
      (max_cost3 (abs_nonneg _) (abs_nonneg _) le_rfl le_rfl) le_rfl
  have s : ∀ b, size (d b) ≤ max (size (d false)) (size (d true)) :=
    fun | false => le_max_left _ _ | true => le_max_right _ _
  refine ⟨_, ?_, max_cost3 (nn _) (nn _) (cost _) (cost _)⟩
  constructor
  · exact fun b => (le_max_left _ _).trans ((le_max_left _ _).trans (s b))
  · exact fun b => (le_max_right _ _).trans ((le_max_left _ _).trans (s b))
  · exact fun b => (le_max_right _ _).trans (s b)

variable {K : Duo → ℝ}

theorem lane_lower (k : KLaw K)
    (exactK : ∀ u : Duo, u.Small 5 → K u = u.model) (d : Duo) :
    quad d ≤ K (base + d) + C * fuel d := by
  obtain ⟨n, h, e⟩ := fuel_bound d
  have f := mul_le_mul_of_nonneg_left e C_pos.le
  rcases le_total n (rad/2) with l|l
  · rw [exactK _ (small (h.has l))]
    linarith only [f, (abs_le.mp (h.inside l)).1]
  · linarith only [f, (abs_le.mp (h.outside l k)).1]

theorem step_bound (k : KLaw K) {p : ℝ} (hp : 0 ≤ p)
    (ends : ∀ e, K (test e) - (test e).model ≤ p) (d : Duo) :
    K (base + d) ≤ quad d + p + C * fuel d := by
  obtain ⟨n, h, e⟩ := fuel_bound d
  have f := mul_le_mul_of_nonneg_left e C_pos.le
  rcases le_total n (rad/2) with l|l
  · linarith only [f, (abs_le.mp (h.inside l)).2, step_upper k ends (h.has l)]
  · linarith only [f, (abs_le.mp (h.outside l k)).2, hp]


end TestBox

end OAI.NumberTheory.BSD.RADCOM.C05.Four
