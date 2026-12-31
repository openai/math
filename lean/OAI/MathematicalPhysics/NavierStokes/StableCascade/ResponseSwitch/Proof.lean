module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseSwitchStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseSwitch.Workshop.Calibrate


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ResponseSwitch

namespace Workshop

open PacketExpression LocalizedVorticity SDK
open Dim

variable {m : Dim} {p : Phase}

/-- Wire: an expression, stamped for cost. Each primitive operation
(including scaling and sum) costs two stamps over input costs. This
generous accounting means e.g. we don't even have to use subtree
sharing across summands to meet our budget.

This index is unrelated to the gain index, whose budget is determined
by how many through-gains one coefficient (or digit) sees, not by
how many previous stages feed into it. -/
structure Wire (s : Setup m) (p : Phase) (A : Alf) (n : ℕ) where
  expr : Expr (s.ctx p) A
  fits : expr.Fits s.pages
  cost : expr.cost ≤ (m.K : ℝ) ^ n

variable {s : Setup m} {A B : Alf} {n n' : ℕ} {b : m.Block p}

def Wire.val (x : Wire s p A n) (w : Scene s p) (v : Value s.signals) (i : A) : ℂ :=
  x.expr.eval w.toVox v i

/-! ## Budgeting -/

namespace Setup
variable (s)
include s

lemma many : 7 ≤ m.K := by have := s.ready.digits; omega

lemma one_le : (1 : ℝ) ≤ m.K := (by norm_num : (1 : ℝ) ≤ 10000).trans s.large

lemma double (n : ℕ) :
    (m.K : ℝ) ^ n + (m.K : ℝ) ^ n + 1 ≤ m.K * (m.K : ℝ) ^ n := by
  nlinarith only [s.large, one_le_pow₀ (n := n) s.one_le]

lemma grow (n : ℕ) :
    m.K * (m.K : ℝ) ^ n + m.K ≤ (m.K : ℝ) ^ (n + 2) := by
  rw [pow_succ', pow_succ', ← mul_add_one]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (s.double n)) (by positivity)
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

lemma pair (n : ℕ) :
    (m.K : ℝ) ^ n + (m.K : ℝ) ^ n + (m.K + 1) ≤ (m.K : ℝ) ^ (n + 2) := by
  linarith only [s.double n, s.grow n]

lemma single (x : Wire s p A n) : x.expr.cost + 1 ≤ (m.K : ℝ) ^ (n + 2) := by
  linarith only [x.cost, s.pair n, (one_le_pow₀ (n := n) s.one_le), s.one_le]

/-- Budgets for accumulated errors in long operations. -/
lemma factor {x : ℝ} (h : x ≤ m.K + (1 : ℝ)) :
    x * s.δ ≤ 1 / 2 ∧ x * s.δ * 2 ≤ s.fee 0 := by
  have h' : x * s.δ * 2 ≤ s.fee 0 := by
    rw [mul_right_comm]
    unfold fee
    rw [zero_add, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith only [h, s.one_le]) s.ready.pos.le
  exact ⟨by linarith only [h', s.fee_tiny (Nat.zero_le _)], h'⟩

lemma small : s.δ ≤ s.fee 0 := by
  linarith only [s.fee_delta, s.ready.pos]

end Setup

def Gain.post (i : m.Terminal p) : Gain s p 0 where
  val w := w.post i
  same hw := congrFun hw.post i
  test hw := hw.post i
  close _ hw := (hw.post i).trans s.small

namespace Wire

def ofInput (x : Expr (s.ctx p) A) (h : InCost s.toBudget x) : Wire s p A 1 :=
  ⟨x, h.1, (pow_one (m.K : ℝ)).symm ▸ h.2⟩

def pad (x : Wire s p A n) (h : n ≤ n') : Wire s p A n' :=
  ⟨x.expr, x.fits, x.cost.trans (pow_le_pow_right₀ s.one_le h)⟩

lemma out (x : Wire s p A n) (h : n ≤ 200) : OutCost s.toBudget x.expr :=
  ⟨x.fits, (x.pad h).cost⟩

/-! ## Public paths -/

/-- Public one source. -/
theorem one (s : Setup m) (p : Phase) :
    ∃ (y : Wire s p .unit 1) (g : Gain s p 0), ∀ w v, y.val w v () = g w := by
  let y : Wire s p ((s.ctx p).b.P (s.plus p)) 1 := {
    expr := .bit (s.plus p)
    fits := .bit (s.page_size s.ready.pages .one)
    cost := by rw [pow_one, Expr.cost_bit]; exact s.one_le }
  let g : Gain s p 0 := {
    val w := w.bit (s.plus p) ()
    same hw := hw.plus
    test hw := hw.bit ..
    close _ hw := hw.plus.trans s.small }
  have eq w v : y.val w v () = g w := by
    dsimp only [val, y, g]
    erw [Expr.eval]
  exact ⟨y, g, eq⟩

def factor (g : Air (s.ctx p) → ℂ)
    (test : ∀ {mode} {f : ℂ → Air (s.ctx p)},
      TestAir mode f → Test mode (fun z => g (f z)))
    (close : ∀ {a : Air (s.ctx p)}, a.Close s.δ → ‖g a - 1‖ ≤ s.fee 0) :
    Gain s p 0 where
  val w := g w.toAir
  same hw := congrArg _ hw.air
  test hw := test hw.air
  close _ hw := close hw.close.air

theorem broad (x : Wire s p A n) (f : B → A) (hb : B.size ≤ s.pages) (hf : Book.Proj f) :
    ∃ (y : Wire s p B (n + 2)) (g : B → Gain s p 0), ∀ w v j,
      y.val w v j = g j w * x.val w v (f j) := by
  refine ⟨⟨.broad f x.expr, .broad hb hf x.fits, (Expr.cost_broad ..).trans (s.single x)⟩,
    fun j => factor (fun a => a.gbroad f x.expr j) (fun h => h.gbroad ..)
      (fun h => (h.gbroad ..).trans s.small), ?_⟩
  intro w v j
  dsimp only [val, factor]
  rw [Expr.eval]

theorem mean (x : Wire s p (A.prod B) n) :
    ∃ (y : Wire s p A (n + 2)) (g : A → B → Gain s p 0), ∀ w v i,
      y.val w v i = (∑ j, g i j w * x.val w v (i, j)) / B.size := by
  refine ⟨⟨.mean x.expr, .mean x.fits, (Expr.cost_mean ..).trans (s.single x)⟩,
    fun i j => factor (fun a => a.gmean x.expr i j) (fun h => h.gmean ..)
      (fun h => (h.gmean ..).trans s.small), ?_⟩
  intro w v i
  dsimp only [val, factor]
  rw [Expr.eval]

theorem mix (x y : Wire s p A n) {c : ℝ} (hc : Book.Setting c) :
    ∃ (z : Wire s p A (n + 2)) (g h : A → Gain s p 0), ∀ w v i,
      z.val w v i = g i w * x.val w v i + c * h i w * y.val w v i := by
  let g b i := factor (fun a => a.gmix 1 c x.expr y.expr b i) (fun h => h.gmix ..)
    (fun h => (h.gmix ..).trans s.small)
  refine ⟨⟨.mix 1 c x.expr y.expr, .mix (by constructor <;> norm_num) hc x.fits y.fits,
      (Expr.cost_mix ..).trans ?_⟩, g false, g true, ?_⟩
  · linarith only [x.cost, y.cost, s.pair n, s.one_le]
  · intro w v i
    dsimp only [val, g, factor]
    rw [Expr.eval, Complex.ofReal_one, one_mul]

theorem add (x y : Wire s p A n) :
    ∃ (z : Wire s p A (n + 2)) (g h : A → Gain s p 0), ∀ w v i,
      z.val w v i = g i w * x.val w v i + h i w * y.val w v i := by
  simpa only [Complex.ofReal_one, one_mul] using
    x.mix y (c := 1) (by constructor <;> norm_num)

theorem bypass (x y : Wire s p A n) (b : Bool) :
    ∃ (z : Wire s p A (n + 2)) (g h : A → Gain s p 0), ∀ w v i,
      z.val w v i = g i w * x.val w v i - sign b * h i w * y.val w v i := by
  have hc : Book.Setting (-sign b) := by cases b <;> constructor <;> norm_num [sign]
  simpa only [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using x.mix y hc

theorem scale (x : Wire s p A n) {c : ℝ} (hc : gainOK m c) :
    ∃ (y : Wire s p A (n + 2)) (g : A → Gain s p 0), ∀ w v i,
      y.val w v i = c * g i w * x.val w v i := by
  have e : |c| = c := abs_of_nonneg ((by positivity : (0 : ℝ) ≤ (2 ^ m.K)⁻¹).trans hc.1)
  obtain ⟨y, g, h⟩ := x.expr.gain c m.K (e.symm ▸ hc.1) (e.symm ▸ hc.2)
  have b := s.factor le_rfl
  refine ⟨⟨y, h.fits x.fits, h.cost.trans ?_⟩,
    fun i => factor (fun a => g a i) (fun t => h.test t i)
      (fun t => (h.close t s.ready.pos.le b.1 i).trans b.2),
    fun w => h.eval w.toVox⟩
  linarith only [x.cost, s.pair n, (one_le_pow₀ (n := n) s.one_le)]

theorem sum {I : Type} [Fintype I] [Nonempty I] (x : I → Wire s p A n)
    (hI : Fintype.card I ≤ m.K) :
    ∃ (y : Wire s p A (n + 2)) (g : I → A → Gain s p 0), ∀ w v j,
      y.val w v j = ∑ i, g i j w * (x i).val w v j := by
  obtain ⟨y, g, h⟩ := Expr.sum (fun i => (x i).expr) _ Finset.univ_nonempty
  have ci : ((Finset.univ : Finset I).card : ℝ) ≤ m.K := by exact_mod_cast hI
  have b := s.factor (ci.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨⟨y, h.fits (fun i => (x i).fits), h.cost.trans ?_⟩,
    fun i j => factor (fun a => g a i j) (fun t => h.test t i j)
      (fun t => (h.close t s.ready.pos.le b.1 i j).trans b.2),
    fun w => h.eval w.toVox⟩
  apply le_trans _ (s.grow n)
  refine add_le_add ?_ ci
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (x i).cost)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ci (by positivity)

/-- A strand of geometric digit weights can even start with a tiny
attenuation. Only relative gain errors result. -/
theorem digits (x : m.Depth → Wire s p A n) :
    ∃ (y : Wire s p A (n + 4)) (g : m.Depth → A → Gain s p 1), ∀ w v j,
      y.val w v j = collect (fun k => g k j w * (x k).val w v j) := by
  have cheap (k : m.Depth) : gainOK m (weight k) := by
    constructor
    · refine le_trans (inv_anti₀ (show (0 : ℝ) < 2 ^ k.val by positivity)
        (pow_le_pow_right₀ (by norm_num) k.isLt.le)) ?_
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num [ratio]) _
    · exact (pow_le_one₀ (by norm_num [ratio]) (by norm_num [ratio])).trans
        (one_le_pow₀ (by norm_num))
  choose y g hy using fun k => (x k).scale (cheap k)
  obtain ⟨z, h, hz⟩ := sum y (by simp [Depth])
  refine ⟨z, fun k j => (g k j).join (h k j), fun w v j => ?_⟩
  rw [hz, collect]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hy, Gain.join_val]
  ring

/-! ## Private factors

One private path contributes one factor to the digit gain. It uses
a book on a single sheet; all the dependence of its multiplier is
under the Twin control for that sheet. `Expr.mul` need not use a
faithful pointwise bit multiplier.
-/

structure BitFactor (s : Setup m) (r : m.Row p) (i : m.Sheet) (j : m.Replica) where
  val : Scene s p → ℂ
  test {mode : Mode} {w : ℂ → Scene s p} :
    TestWind mode w → Test mode (fun z => val (w z))
  twin {w w' : Scene s p} :
    (∀ b : m.Book p, b.sheet.1 = i.1 → w.Twin w' b) → val w = val w'
  close {w : Scene s p} {σ} : w.Safe s.toBudget σ →
    ‖val w - sign (σ i (r, j))‖ ≤ 1 / 1000

theorem bit (x : Wire s p (s.full b) n) (k : m.Depth) (r : Role) (i : m.Sheet) :
    ∃ (y : Wire s p (s.full b) (n + 2))
      (f : (a : b.Cell) → (j : m.Replica) → BitFactor s (⟨b, a⟩, k, r) i j),
      ∀ w v a j, y.val w v (a, j) = (f a j).val w * x.val w v (a, j) := by
  let book := Book.fromKey b k r i
  let q := s.priv p book
  let x₀ : Wire s p ((s.ctx p).b.P q) n := x
  let y : Wire s p ((s.ctx p).b.P q) (n + 2) :=
    ⟨.mul q x₀.expr, .mul x₀.fits, (Expr.cost_mul ..).trans (s.single x₀)⟩
  have hy w v j : y.val w v j = w.multi q x₀.expr j * x₀.val w v j := by
    dsimp only [y, val]
    rw [Expr.eval]
  refine ⟨y, fun a j => {
    val w := w.multi q x₀.expr (a, j)
    test hw := hw.multi ..
    twin t := congrFun (congrFun (t book rfl) _) _
    close := ?_ }, fun w v a j => hy w v (a, j)⟩
  intro w σ hw
  have h₁ := hw.close.multi q x₀.expr (a, j)
  have h₂ := hw.bits book (a, j)
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add h₁ h₂).trans
    (by rw [← two_mul]; exact s.fee_delta.trans (s.fee_tiny (by decide))))

/-! ## Embedding digit knobs -/

/-- Product path contributing to correlation. -/
lemma pair_close {x y z : ℂ} {u v : Bool} (hx : ‖x - 1‖ ≤ 1 / 1000)
    (hy : ‖y - sign u‖ ≤ 1 / 1000) (hz : ‖z - sign v‖ ≤ 1 / 1000) :
    ‖x * y * z - (sign u * sign v : ℝ)‖ ≤ 1 / 20 := by
  have h : ‖x * y - sign u‖ ≤ (1 + 1 / 1000) * (1 / 1000) + (1 / 1000) * 1 := by
    simpa only [one_mul] using mul_err hx hy (norm_close hx norm_one.le) (sign_norm _).le
  rw [Complex.ofReal_mul]
  exact (mul_err h hz (norm_close h (sign_norm _).le) (sign_norm _).le).trans (by norm_num)

/-- One digit including public path factors (grouped into g). -/
def noise {r : m.Row p} {l : m.Depth}
    (f : (j : m.Replica) → BitFactor s r (l, false) j)
    (h : (j : m.Replica) → BitFactor s r (l, true) j)
    (g : m.Replica → Gain s p 2) : Digit s r l where
  val w := (∑ j, g j w * (f j).val w * (h j).val w) / (m.R : ℝ)
  test hw := Test.div_real (Test.sum _ fun j _ =>
    (((g j).test hw).mul ((f j).test hw)).mul ((h j).test hw)) _
  twin hw t := congrArg (· / _) <| Finset.sum_congr rfl fun j _ => by
    rw [(g j).same hw, (f j).twin t, (h j).twin t]
  close := by
    intro w σ hw
    rw [corr, Complex.ofReal_div, ← sub_div, Complex.ofReal_sum, ← Finset.sum_sub_distrib,
      norm_div, Complex.norm_real, Real.norm_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))]
    apply (norm_sum_le_of_le _ _).trans (show (∑ _ : m.Replica, (1 : ℝ) / 20) ≤ _
      by simp [Replica, mul_comm])
    intro j _
    exact pair_close (((g j).close (by decide) hw).trans (s.fee_tiny (by decide)))
      ((f j).close hw) ((h j).close hw)

/-- Insert a single digit path in array-wide parallel.
To absorb the fees from `digits`, calibrate any continuation
of this path by a further public gain. -/
theorem mint_one (x : Wire s p (s.cell b) n) (k : m.Depth) (r : Role) (l : m.Depth) :
    ∃ y : Wire s p (s.cell b) (n + 8), ∀ (a : b.Cell) (post : Gain s p 1),
      ∃ d : Digit s (⟨b, a⟩, k, r) l, ∀ w v, post w * y.val w v a = d.val w * x.val w v a := by
  obtain ⟨u, g, hu⟩ := x.broad (B := s.full b) Prod.fst (s.full_size s.ready.pages b)
    (@Book.Proj.fst _ _ (s.cell b).addr s.Replica.addr)
  obtain ⟨u', f, hu'⟩ := u.bit k r (l, false)
  obtain ⟨z, h, hz⟩ := u'.bit k r (l, true)
  obtain ⟨y, g', hy⟩ := z.mean
  refine ⟨y, fun a post => ⟨noise (f a) (h a)
    (fun j => ((g (a, j)).join (g' a j)).join post), fun w v => ?_⟩⟩
  have size : s.Replica.size = m.R := congrArg _ (Fintype.card_fin _)
  dsimp only [noise]
  rw [hy, size, ← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
  refine congrArg (· / _) <| Finset.sum_congr rfl fun j _ => ?_
  rw [hz, hu', hu, Gain.join_val, Gain.join_val]
  ring

/-- Mint knobs on an array of signals: `x` may be any wire
(including the whole arbitrary expression for that wire).
There is no claim that the very same knobs can be minted on
other inputs! -/
theorem mint (x : Wire s p (s.cell b) n) (k : m.Depth) (r : Role) :
    ∃ (y : Wire s p (s.cell b) (n + 12)) (f : (a : b.Cell) → Workshop.Knob s (⟨b, a⟩, k, r)),
      ∀ w v a, y.val w v a = (f a).val w * x.val w v a := by
  choose z hz using x.mint_one k r
  obtain ⟨y, post, hy⟩ := digits z
  choose d hd using fun a l => hz l a (post l a)
  refine ⟨y, fun a => ⟨d a⟩, fun w v a => ?_⟩
  rw [hy, Knob.val, collect_mul]
  exact collect_congr fun l => hd a l w v

/-! ## Switch and block construction -/

lemma pad_val (x : Wire s p A n) (h : n ≤ n') : (x.pad h).val = x.val := rfl

/-- Five knobs, two arms. Use the *same expression* `z` three times,
so semantics shares its exact knob formula in every occurrence.
Public, perturbed gains on all linear paths are charged to C,D,A. -/
theorem throwSwitch (x : Wire s p (s.cell b) n) (k : m.Depth) :
    ∃ (y : Wire s p (s.cell b) (n + 42)) (f : (a : b.Cell) → Switch s ⟨b, a⟩ k 2),
      ∀ w v a, y.val w v a = (f a).lit w * x.val w v a := by
  obtain ⟨z, fX, hz⟩ := x.mint k X
  choose branch d t hb using z.bypass (x.pad (Nat.le_add_right _ _))
  choose u fY hu using fun i => (branch i).mint k (Y i)
  choose arm fZ ha using fun i => (u i).mint k (Z i)
  obtain ⟨merger, g, hm⟩ := sum arm (by rw [Fintype.card_bool]; exact le_trans (by decide) s.many)
  have budget : n + 12 ≤ n + 40 := by omega
  obtain ⟨y, c, h, hy⟩ := (z.pad budget).add merger
  let f (a : b.Cell) : Switch s ⟨b, a⟩ k 2 := {
    C := (c a).pad (by decide)
    D i := (d i a).join ((g i a).join (h a))
    A i := (t i a).join ((g i a).join (h a))
    knob
      | .inl _ => fX a
      | .inr (.inl i) => fY i a
      | .inr (.inr i) => fZ i a }
  refine ⟨y, f, fun w v a => ?_⟩
  rw [hy, pad_val, hm, hz, Finset.mul_sum, Switch.lit, add_mul, Finset.sum_mul]
  refine congrArg₂ _ (mul_assoc ..).symm (Finset.sum_congr rfl fun i _ => ?_)
  rw [ha, hu, hb, hz, pad_val, Switch.arm]
  simp only [f, Gain.join_val, Switch.dial, X, Y, Z]
  ring

/-- Second, outer digit layer. -/
theorem panel (x : Wire s p (s.cell b) n) :
    ∃ (y : Wire s p (s.cell b) (n + 46)) (f : (a : b.Cell) → Seal s ⟨b, a⟩ 3),
      ∀ w v a, y.val w v a = (f a).lit w * x.val w v a := by
  choose u f hu using x.throwSwitch
  obtain ⟨y, g, hy⟩ := digits u
  refine ⟨y, fun a => ⟨fun k => (f k a).scale (g k a)⟩, fun w v a => ?_⟩
  rw [hy, Seal.lit, collect_mul]
  refine collect_congr fun k => ?_
  change _ = ((f k a).scale (g k a)).lit w * _
  rw [Switch.scale_lit, hu]
  ring

/-- A block on `x`, charging to the indicated coefficient labels. -/
def AsMatrix (A : Alf) (x : Wire s p B n) (c : ℝ) (e : A → B → m.Entry p) : Prop :=
  ∃ (y : Wire s p A (n + 52)) (f : (i : A) → (j : B) → Seal s (e i j) 4),
    ∀ w v i, y.val w v i = c * ∑ j, (f i j).lit w * x.val w v j

def Vec (s : Setup m) (A : Alf) (c : ℝ) (e : A → m.Entry p) : Prop :=
  ∃ (y : Wire s p A 53) (f : (i : A) → Seal s (e i) 5),
    ∀ w v i, y.val w v i = c * (f i).lit w

/-- Matrix on arbitrary input wire. The intentional gain also
compensates for using a column *mean* gadget instead of sum. -/
theorem matrix (b : m.Block p) (x : Wire s p (s.src b) n)
    {c : ℝ} (hc : gainOK m (c * (s.src b).size)) :
    AsMatrix (s.dst b) x c (fun i j => ⟨b, i, j⟩) := by
  obtain ⟨u, d, hu⟩ := x.broad (B := s.cell b) Prod.snd (s.cell_size s.ready.pages b)
    (@Book.Proj.snd _ _ (s.dst b).addr (s.src b).addr)
  obtain ⟨z, f, hz⟩ := u.panel
  obtain ⟨a, g, ha⟩ := z.mean
  obtain ⟨y, h, hy⟩ := a.scale hc
  have ne : ((s.src b).size : ℂ) ≠ 0 := by
    norm_cast
    exact (lt_of_lt_of_le zero_lt_one (Alf.one_le_size _)).ne'
  let F i j := (f (i, j)).scale (((d (i, j)).join (g i j)).join (h i))
  refine ⟨y, F, ?_⟩
  intro w v i
  rw [hy, ha, Complex.ofReal_mul, mul_right_comm (c : ℂ), mul_assoc,
    mul_div_cancel₀ _ ne, mul_assoc, Finset.mul_sum]
  refine congrArg (_ * ·) <| Finset.sum_congr rfl fun j _ => ?_
  change _ = (F i j).lit w * _
  dsimp only [F]
  rw [hz, hu, Seal.scale_lit, Gain.join_val, Gain.join_val]
  ring

/-- Constant vector (unit width for source). -/
theorem vector (s : Setup m) (b : m.Block p) (hb : b.src = .one)
    (j : b.B) {c : ℝ} (hc : gainOK m c) :
    Vec s (s.dst b) c (fun i => ⟨b, i, j⟩) := by
  have hs : s.src b = Alf.unit := by rw [Layout.src, hb]; rfl
  obtain ⟨x, g, hx⟩ : ∃ (x : Wire s p (s.src b) 1) (g : Gain s p 0),
      ∀ w v j, x.val w v j = g w := by
    rw [hs]
    obtain ⟨x, g, h⟩ := one s p
    exact ⟨x, g, fun _ _ _ => h ..⟩
  have hc' : gainOK m (c * (s.src b).size) := by rwa [hs, Alf.size_unit, mul_one]
  obtain ⟨y, f, hy⟩ := matrix b x hc'
  refine ⟨y, fun i => (f i j).scale g, fun w v i => ?_⟩
  have : Subsingleton b.B := by rw [Block.B, hb]; exact inferInstanceAs (Subsingleton Unit)
  rw [hy, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim), hx]
  change _ = _ * ((f i j).scale g).lit w
  rw [Seal.scale_lit]

end Wire

/-! # Compiling the consoles

It remains to connect all paths with prescribed intent,
and assemble a **single** receipt in each chamber. We charge all
remaining public gains into the seals (via `Seal.finish`) or directly
into a receipt's DR/DV.
-/

def Seal.finish {e : m.Entry p} (f : Seal s e n) (g : Gain s p n')
    (h : max n n' + 1 ≤ 40 := by decide) : Seal s e 40 :=
  (f.scale g).pad h

lemma Seal.finish_lit {e : m.Entry p} (f : Seal s e n) (g : Gain s p n')
    (h : max n n' + 1 ≤ 40) (w : Scene s p) :
    (f.finish g h).lit w = f.lit w * g w := by
  rw [finish, pad_lit, scale_lit]

open Wire

lemma basic (s : Setup m) {c : ℝ} (lo : 1 / 100 ≤ c) (hi : c ≤ 2) : gainOK m c := by
  have h : (100 : ℝ) ≤ 2 ^ m.K :=
    le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) s.many)
  exact ⟨(inv_anti₀ (by norm_num) h).trans (by simpa using lo),
    hi.trans (le_trans (by norm_num) h)⟩

lemma usize (s : Setup m) : s.U.size = m.u := congrArg _ (Fintype.card_fin _)
lemma ysize (s : Setup m) : s.Y.size = m.y := congrArg _ (Fintype.card_fin _)

/-! ## Early activation -/

theorem early (x : Wire s .early s.U 1) :
    ∃ o : Early s.toFrame, o.Spec s.toBudget x.expr := by
  have enough : gainOK m (s.launch * s.U.size) := by rw [usize]; exact s.ready.launch
  obtain ⟨u, f, hu⟩ : AsMatrix s.Z x s.launch .matrix := matrix .matrix x enough
  obtain ⟨y, g, hy⟩ : Vec s s.Z 2 .bias := vector s .bias rfl ()
    (basic s (by norm_num) le_rfl)
  obtain ⟨z, d, h, hz⟩ := u.add y

  let F i j := (f i j).finish ((d i).join (.post i))
  let G i := (g i).finish ((h i).join (.post i))
  let r : Receipt s .early := {
    stamp := fun e => Entry.early G F e
    dr _ := .one
    dv _ := .one }
  refine ⟨⟨z.expr, r.bill⟩, z.out (by decide), r.calibrated, ?_⟩
  suffices ∀ (w : Scene s .early) v (i : s.Z),
      w.post i * z.val w v i = s.launch * (∑ j, (F i j).lit w * x.val w v j)
        + 2 * (G i).lit w from by intro w _ _; exact this w
  intro w v i
  rw [hz, hu, hy, Complex.ofReal_ofNat, mul_add]
  refine congrArg₂ _ ?_ ?_
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, Seal.finish_lit, Gain.join_val, Gain.post]
    ring
  · simp only [G, Seal.finish_lit, Gain.join_val, Gain.post]
    ring

/-! ## Late activation -/

lemma unitGain (s : Setup m) : gainOK m 1 := basic s (by norm_num) (by norm_num)

theorem emit (s : Setup m) (c : Fin 3) :
    ∃ (y : Wire s .late s.J 53) (f : (i : s.J) → Seal s (.emit c i) 40), ∀ w v i,
      w.post (c, i) * y.val w v i = (f i).lit w := by
  obtain ⟨y, f, hy⟩ : Vec s s.J 1 (.emit c) := vector s (.emit c) rfl () (unitGain s)
  refine ⟨y, fun i => (f i).finish (.post (c, i)), fun w v i => ?_⟩
  rw [hy, Complex.ofReal_one, one_mul, mul_comm, Seal.finish_lit]
  rfl

theorem sensor (x : Wire s .late s.Y 1) :
    ∃ (y : Wire s .late s.Y 57) (d : s.Y → Gain s .late 40)
      (f : (c : Fin 3) → (i : s.Y) → Seal s (.tune c i) 40),
      ∀ w v i, y.val w v i = 1 / 100 * d i w * x.val w v i + ∑ c, (f c i).lit w := by
  obtain ⟨read, path, hread⟩ := x.scale (basic s le_rfl (by norm_num))
  have tune (c : Fin 3) : Vec s s.Y 1 (.tune c) :=
    vector s (.tune c) rfl () (unitGain s)
  unfold Vec at tune
  choose z f hz using tune
  obtain ⟨t, g, ht⟩ := sum z (by rw [Fintype.card_fin]; exact le_trans (by decide) s.many)
  obtain ⟨y, d, h, hy⟩ := (read.pad (by decide)).add t
  refine ⟨y, fun i => ((path i).join (d i)).pad (by decide),
    fun c i => (f c i).finish ((g c i).join (h i)), fun w v i => ?_⟩
  rw [hy, pad_val, hread, ht, Finset.mul_sum]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun c _ => ?_)
  · rw [Gain.pad_val, Gain.join_val]
    push_cast
    ring
  · rw [hz, Seal.finish_lit, Gain.join_val, Complex.ofReal_one]
    ring

theorem actuator (x : Wire s .late s.U 111) :
    ∃ (y : Wire s .late s.U 113) (d : s.U → Gain s .late 40)
      (f : (i : s.U) → Seal s (.static i) 40),
      ∀ w v i, y.val w v i = d i w * x.val w v i + s.static * (f i).lit w := by
  obtain ⟨z, f, hz⟩ : Vec s s.U s.static .static :=
    vector s .static rfl () s.ready.static
  obtain ⟨y, d, h, hy⟩ := x.add (z.pad (by decide))
  refine ⟨y, fun i => (d i).pad (by decide), fun i => (f i).finish (h i),
    fun w v i => ?_⟩
  rw [hy, pad_val, hz, Gain.pad_val, Seal.finish_lit]
  ring

abbrev src (s : Setup m) (t : m.Ctrl) : Alf := s.src (.ctrl t)

/-- All lags, calibrated even through the final sum's gains. -/
theorem controller (x : (t : m.Ctrl) → Wire s .late (src s t) 57) :
    ∃ (y : Wire s .late s.U 111)
      (f : (t : m.Ctrl) → (i : s.U) → (j : src s t) → Seal s ⟨.ctrl t, i, j⟩ 40),
      ∀ w v i, y.val w v i = s.ctrl * ∑ t, ∑ j, (f t i j).lit w * (x t).val w v j := by
  have block (t : m.Ctrl) :
      AsMatrix s.U (x t) s.ctrl (fun i j => ⟨.ctrl t, i, j⟩) := by
    refine matrix (.ctrl t) (x t) ?_
    cases t with
    | inl => change gainOK m (_ * s.Y.size); rw [ysize]; exact s.ready.ctrlY
    | inr => change gainOK m (_ * s.U.size); rw [usize]; exact s.ready.ctrlU
  unfold AsMatrix at block
  choose z f hz using block
  have few : Fintype.card m.Ctrl ≤ m.K := by
    simp only [Ctrl, Lag, Fintype.card_sum, Fintype.card_fin]
    have := s.ready.digits
    omega
  obtain ⟨y, g, hy⟩ := sum z few
  refine ⟨y, fun t i j => (f t i j).finish (g t i), fun w v i => ?_⟩
  rw [hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hz, mul_left_comm, Finset.mul_sum (a := g t i w)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Seal.finish_lit]
  ring

theorem late (s : Setup m) (a : Tape s.toFrame) (ha : a.Cost s.toBudget) :
    ∃ o : Late s.toFrame, o.Spec s.toBudget a := by
  choose e colors he using emit s
  obtain ⟨y, dr, tuner, hy⟩ := sensor (s := s) (ofInput a.r ha.r)

  have fits (t) : (a.ry y.expr t).Fits s.pages ∧
      (a.ry y.expr t).cost ≤ (m.K : ℝ) ^ 57 := by
    unfold Tape.ry
    cases t using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact ⟨y.fits, y.cost⟩
    | succ t =>
      let q : Wire s .late s.Y 57 := (ofInput _ (ha.qy t)).pad (by decide)
      rw [Fin.cons_succ]
      exact ⟨q.fits, q.cost⟩
  let input : (t : m.Ctrl) → Wire s .late (src s t) 57
    | .inl t => ⟨a.ry y.expr t, (fits t).1, (fits t).2⟩
    | .inr t => (ofInput _ (ha.qu t)).pad (by decide)
  obtain ⟨u, prog, hu⟩ := controller input
  obtain ⟨v, dv, bias, hv⟩ := actuator u

  let r : Receipt s .late := {
    stamp := fun i => Entry.late tuner colors bias
      (fun t => prog (.inl t)) (fun t => prog (.inr t)) i
    dr := dr
    dv := dv }
  let o : Late s.toFrame := ⟨y.expr, u.expr, v.expr, fun c => (e c).expr, r.bill⟩
  refine ⟨o, y.out (by decide), u.out (by decide), v.out (by decide),
    fun c => (e c).out (by decide), r.calibrated, ?_⟩
  intro w _ _ val
  refine ⟨hy w val, ?_, hv w val, fun c => he c w val⟩
  intro i
  have h := hu w val i
  rw [Fintype.sum_sum_type] at h
  exact h

end Workshop

public theorem synthesis : Synthesis where
  early {_ B} r {f a} ha := Workshop.early (s := ⟨f, B, r⟩) (.ofInput a ha)
  late {_ B} r {f a} := Workshop.late ⟨f, B, r⟩ a

/-!
# Reserving the script budget and bank redundancy

Paper IV (§GS and §GM). All counts below use true widths, not
the cardinalities of the set of *possible settings*. For instance,
depth K uses two sheets per digit; even though there are exponentially
many strings on a sheet, each correlation summand needs only
one bit from each of a pair of strings. This is reflected in the DSL
script budget separate from the programming-lemma entropy budget;
here we put these two budgets on common dimensions.
-/

open Analysis.AsymptoticField Filter MemoryGeometry

section

/-! ## Tails -/

variable [Scale] [p : Params] [Width] [Width.Sized]

lemma digits : Ev i, 10 ^ 4 * ((Width.panel i).d + 1) ≤ (Width.panel i).K := by
  obtain ⟨d, hd⟩ := Width.Sized.constant
  have h := holds_le_scalePower (p.S_pos 400) (10 ^ 4 * (d + 1))
  filter_upwards [h, Width.Sized.pins] with i hi hp
  rw [hd]
  have z : 10 ^ 4 * (d + 1 : ℝ) ≤ (Width.table i).K := hp.K.symm ▸ hi
  exact_mod_cast z

lemma decay (r : ℝ) (hr : |r| < 1) : Rapid fun i => r ^ (Width.table i).K :=
  rapid_geom hr (p.S_pos 400) (Width.Sized.pins.mono fun _ h => h.K.ge)

lemma tail : Rapid fun i => (Width.panel i).tail :=
  (decay ratio (by unfold ratio; norm_num)).mul (PolyGrowth.const _)

end

section

/-! ## Raw counts -/

open Fintype

lemma card_role : card Dim.Role = 5 := by simp [Dim.Role]

variable {m : Dim}

lemma blocks (D : 10 ^ 4 * (m.d + 1) ≤ m.K) (p : Phase) :
    (card (m.Block p) : ℝ) ≤ m.K := by
  rw [Nat.cast_le]
  cases p with
  | late =>
    change card (Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ (Fin (m.d + 1) ⊕ Fin (m.d + 1))) ≤ _
    simp only [card_sum, card_fin, card_unit]
    omega
  | early => change card Bool ≤ _; rw [card_bool]; omega

lemma books (D : 10 ^ 4 * (m.d + 1) ≤ m.K) (p : Phase) :
    (card (m.Book p) : ℝ) ≤ 10 * (m.K : ℝ) ^ 3 := by
  change (card (m.Block p × Fin m.K × Dim.Role × (Fin m.K × Bool)) : ℝ) ≤ _
  simp only [card_prod, card_fin, card_role, card_bool, Nat.cast_mul, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right (blocks D p) (by positivity)).trans ?_
  exact le_of_eq (by ring)

variable {p : Phase} {W : ℝ} (hW : ∀ w, (card (m.width w) : ℝ) ≤ W)

include hW

lemma cells (b : m.Block p) : (card b.Cell : ℝ) ≤ W ^ 2 := by
  rw [card_prod, Nat.cast_mul, sq]
  exact mul_le_mul (hW _) (hW _) (by positivity) ((Nat.cast_nonneg _).trans (hW b.dst))

lemma pages (b : m.Book p) : (card b.Page : ℝ) ≤ W ^ 2 * m.R := by
  rw [card_prod, Nat.cast_mul, card_fin]
  gcongr
  exact cells hW _

lemma rows (D : 10 ^ 4 * (m.d + 1) ≤ m.K) :
    (card (m.Row p) : ℝ) ≤ (m.K * W ^ 2) * (m.K * 5) := by
  rw [card_prod, card_prod, card_fin, card_role, card_sigma,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  gcongr
  exact (Finset.sum_le_card_nsmul _ _ _ (fun b _ => cells hW b)).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (blocks D p) (sq_nonneg _))

end

/-! ## Within-root estimates -/

structure HoldsPins (x : Root) (d : MemoryGeometry.Dim) : Prop where
  pins : x.Pins d
  y : (d.y : ℝ) = 4 * d.j
  digits : 10 ^ 4 * (d.d + 1) ≤ d.K
  large : x.high 940 ≤ (1.001 : ℝ) ^ d.K
  small : d.tail ≤ x.V⁻¹

namespace HoldsPins

abbrev W (x : Root) : ℝ := x.V ^ (0.0001 : ℝ)

variable {x : Root} [x.Tuned] {d : MemoryGeometry.Dim} (h : HoldsPins x d)
include h

lemma widths (w : Dim.Width) : (Fintype.card (d.width w) : ℝ) ≤ W x := by
  rw [← Nat.card_eq_fintype_card]
  cases w <;>
    simp only [Dim.width, Dim.Y, Dim.U, Dim.J, Dim.Z, Nat.card_fin, Nat.card_unique,
      Nat.cast_one, h.y, h.pins.j, h.pins.u, h.pins.z] <;>
    weave []

lemma page {p} (b : d.Book p) : (Fintype.card b.Page : ℝ) ≤ x.D .spec :=
  (pages h.widths b).trans (by weave [h.pins.R])

lemma book (p) : (Fintype.card (d.Book p) : ℝ) ≤ x.e 289 :=
  (books h.digits p).trans (by weave [h.pins.K])

lemma space (p) : (400 : ℝ) * Fintype.card (d.Row p) *
    x.power (0.009 * @Expo.visc x.p) < d.R := by
  weave [rows (p := p) h.widths h.digits, h.pins.K, h.pins.R]

omit [x.Tuned] in
lemma gain {a : ℝ} (lo : (x.high 940)⁻¹ ≤ a) (hi : a ≤ x.high 940) :
    gainOK d.toDim a := by
  have z : x.high 940 ≤ (2 : ℝ) ^ d.K :=
    h.large.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  exact ⟨by weave [lo, z], hi.trans z⟩

lemma ready {E : ℝ} (lo : x.n ≤ E) (hi : E ≤ x.V) :
    Ready d.toDim (x.consoleBudget E) := by
  constructor
  · exact h.digits
  · intro p b; exact (h.page b).trans (by weave [])
  · weave [lo]
  · weave [lo]
  · weave [lo, h.pins.K]
  · weave [lo, hi, h.small]
  · apply h.gain <;> weave []
  · apply h.gain <;> weave [h.y, h.pins.j]
  · apply h.gain <;> weave [h.pins.u]
  · apply h.gain <;> weave [h.pins.u]

lemma ok : x.ConsoleOK d where
  minus := h.ready (by weave []) (by weave [])
  main := h.ready (by weave []) (by weave [])
  slack := le_trans (by weave []) h.large
  pages := h.page
  books := h.book

end HoldsPins

/-! ## Reservation -/

section

variable [Scale] [q : Params] [Width] [Width.Sized]

lemma holdsPins : Ev i, HoldsPins (Root.system i) (Width.table i) := by
  have hsmall := rapid_iff_le_scalePower.mp tail (-Expo.visc)
  have hlarge := rapid_iff_le_scalePower.mp (decay (1.001)⁻¹ (by norm_num))
    (-(Expo.visc * q.B 940))
  rw [scalePower_neg] at hsmall hlarge
  filter_upwards [Width.Sized.pins, digits, hsmall, hlarge] with i hi hd hs hl
  refine ⟨hi, by exact_mod_cast Width.Sized.y i, hd, ?_, le_trans (le_abs_self _) hs⟩
  rw [inv_pow, Pi.inv_apply] at hl
  exact (inv_le_inv₀ (by positivity) (scalePower_pos ..)).mp (le_trans (le_abs_self _) hl)

variable [Root.TunedTable]

lemma feasible (p) : (bank p Width.panel).Feasible (0.004 * Expo.visc) (0.004 * Expo.visc) := by
  have hv : 0 < Expo.visc := q.B_pos _
  refine ⟨by positivity, ⟨0.009 * Expo.visc, by linarith only [hv], ?_⟩, decay _ (by norm_num)⟩
  filter_upwards [Root.TunedTable.tuned, holdsPins] with i hT hi using hi.space p

lemma stocked : Stocked where
  ok := by filter_upwards [Root.TunedTable.tuned, holdsPins] with i hT hi using hi.ok
  tail := tail
  feasible := feasible

end

public theorem issue : WStep (Width.Sized Root.TunedTable) (: Stocked) := by
  filter_upwards
  intros
  exact stocked

end StableCascade.ResponseSwitch

end

end OAI.MathematicalPhysics.NavierStokes
