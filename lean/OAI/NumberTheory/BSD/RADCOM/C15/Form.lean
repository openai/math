module
public import OAI.NumberTheory.BSD.RADCOM.C15.BinaryForm
public import OAI.NumberTheory.BSD.RADCOM.C15.ChargeBlocks
public import OAI.NumberTheory.BSD.RADCOM.LitMult.BracketTests
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-!
# Small polynomial into literal multiplier

Bounded cost independent of (finite set of primes, degrees).
Generically, a product of label tests is a multiple.
Locally, a block power is killed where the prime-field test is.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15
open LitMult AG

/-- A small polynomial on a finite pool. -/
structure Form where
  S : Finset Nat.Primes
  L : ℕ
  h : ℕ
  f : Polynomial ℤ
  small : SmallPolynomial S L h f

namespace Form

variable (F : Form) (d : Coord) (E : Curve) (i : ℕ)

def cost (E : Curve) := 9 + |pencilCost E|

def tick : ℚ := 1 / (d.deg * F.h)

def raw : E.world.Fn :=
  binary F.f F.h (d.pencil E i false) (d.pencil E i true)

def tickMult : LitMult E := bake (F.raw d E i) (F.tick d)

def word (l : List (Option KB)) : LitMult E :=
  (l.map fun α => d.ell E i α (F.tick d)).prod

abbrev tickKey : Key E :=
  ⟨(QMat.unitRow i).sq, F.tickMult d E i⟩

lemma cost_pos : 0 < cost E := by unfold cost; positivity

lemma pos : 0 < F.h := F.small.h_pos

lemma tick_pos : 0 < F.tick d := by
  have := d.pos
  have := F.pos
  unfold tick
  positivity

lemma tick_h : F.tick d * F.h = 1 / d.deg := by
  have := d.pos
  have := F.pos
  unfold tick
  field_simp

lemma deg_tick_h : d.deg * (F.tick d * F.h) = 1 := by
  have := d.pos
  rw [F.tick_h]
  field_simp

lemma paid : F.tick d • (F.h • d.baseWidth i) = (QMat.unitRow i).sq := by
  rw [← Nat.cast_smul_eq_nsmul ℚ F.h, ← mul_smul, ← d.width_eq,
    Coord.width, F.deg_tick_h, one_smul]

private lemma term {X : Space KB} [X.Group] {L : Line X} {x y : X.Fn} {c : ℝ}
    (hx : L.Nice x c) (hy : L.Nice y c) (i j : ℕ) (h : i+j = F.h) :
    (F.h • L).Nice ((F.f.coeff i : X.Fn) * (y^i * x^j)) (F.h*c + 8*F.h) := by
  have g := (hy.pow i).mul (hx.pow j)
  rw [← add_nsmul, ← add_mul, ← Nat.cast_add,h] at g
  rw [← map_intCast (algebraMap KB X.Fn), ← Algebra.smul_def]
  exact g.smul fun v => (v.int_le _).trans (archLoss_mono _ (F.small.coeff i))

lemma nice {d : Coord} {E : Curve} {i : ℕ} (hi : d.Sound E i) :
    (E.wLine (F.h • d.baseWidth i)).Nice (F.raw d E i) (F.h * cost E) := by
  have b (s) := (hi.nice s).mono (le_abs_self _)
  rw [E.wLine_nsmul hi.standard,
    show F.h * cost E = F.h * |pencilCost E| + 8*F.h + F.h by unfold cost; ring]
  exact Line.Nice.sum
    (fun ij h => F.term (b false) (b true) _ _ (Finset.mem_antidiagonal.mp h))
    (by simpa using Real.add_one_le_exp (F.h:ℝ))

lemma good [Arithmetic] {d : Coord} {E : Curve} {i : ℕ} (hi : d.Sound E i) :
    Good (QMat.unitRow i).sq (F.tickMult d E i) (cost E) := by
  rw [← F.paid d i]
  refine (good_bake (hi.standard.nsmul _) (F.nice hi) (F.tick_pos d).le).mono ?_
  rw [← mul_assoc]
  refine mul_le_of_le_one_left (cost_pos E).le ?_
  have h : F.tick d * F.h ≤ 1 := by
    rw [F.tick_h]
    exact one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast d.pos) |>.trans_eq (one_div_one)
  exact_mod_cast h

lemma word_apply (l D) :
    F.word d E i l D = (l.map (d.form E i)).prod ^ k (F.tick d) D := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    change (d.ell E i a (F.tick d) * F.word d E i l) D = _
    rw [Pi.mul_apply, ih, d.ell_apply, List.map_cons, List.prod_cons, mul_pow]

lemma factor : ∃ l, l.length = F.h ∧
    ∀ A, ImgLE A (QMat.unitRow i).sq (F.word d E i l)
      (fun _ : Unit => (QMat.unitRow i).sq) (fun _ => F.tickMult d E i) := by
  obtain ⟨l,c,hl,hc⟩ := F.small.binary_factor (algebraMap KB E.world.Fn)
    (d.pencil E i false) (d.pencil E i true) (d.form E i) rfl
    (fun a => ⟨_,by rw [d.form_some,Algebra.smul_def,Algebra.smul_def]⟩)
  refine ⟨l,hl,fun A => .of_forall fun D x hx => ⟨fun _ => c ^ k (F.tick d) D • x,
    fun _ => Submodule.smul_of_tower_mem _ _ hx, ?_⟩⟩
  rw [F.word_apply,hc,mul_pow,mul_comm _ (_ ^ _),mul_assoc,Fintype.sum_unique,
    Algebra.smul_def,map_pow]
  rfl

variable {q : Nat.Primes} {n D : ℕ}
open Filter

lemma budget (hq : q ∈ F.S) (hn : 0 < n) :
    ∀ᶠ D in divFilter,
      k (n/20) D + k 0.0001 D ≤
      F.h / (q.val * F.L) * (k (F.tick d) D * block n F.L q) := by
  filter_upwards [eventually_k (r := n/20) (by positivity),
    eventually_k (r := 0.0001) (by positivity), eventually_k (F.tick_pos d).le]
    with D ha hb hc
  rw [block,mul_assoc n, mul_comm n, mul_left_comm (k ..) (q.val * F.L),
    ← mul_assoc (F.h / _),Nat.div_mul_cancel (F.small.dvd q hq)]
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  rw [ha,hb,hc,← add_mul,mul_right_comm (F.tick d),← mul_assoc (F.h:ℚ),
      ← mul_assoc (F.h:ℚ),mul_comm (F.h:ℚ),F.tick_h]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have low : (1:ℚ)/3 ≤ 1/d.deg := one_div_le_one_div_of_le
    (by exact_mod_cast d.pos) (by exact_mod_cast d.le_three)
  apply le_trans _ (mul_le_mul_of_nonneg_right low (by positivity))
  linarith only [show 1 ≤ (n:ℚ) by exact_mod_cast hn]

lemma eval {S : Type*} [CommRing S] {u : SectionEval (HMat ℕ) E.world.Fn S} {p}
    (hk : (k (F.tick d) D : ℚ) = F.tick d * D^2) (hp : Pair u d i p) :
    Eval u D (F.tickKey d E i) (binary F.f F.h (p false) (p true) ^ k (F.tick d) D) := by
  refine ((binary_val (hp false) (hp true) F.f F.h).pow (k (F.tick d) D)).cast ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ (k ..), hk,mul_comm (F.tick d),
    mul_smul,F.paid,← Nat.cast_pow,Nat.cast_smul_eq_nsmul]

lemma against {d : Coord} {E : Curve} {i : ℕ} {v : Abs (some q)} {b : ℝ}
    (hi : d.Sound E i) (hq : q ∈ F.S) (hb : b ≤ 0.0001 * logPrime q) (hn : 0 < n) :
    Key.AgainstAt v b [d.brKey E i i q.val (n/20)]
      (F.tickKey d E i ^ block n F.L q) := by
  apply Key.AgainstAt.mini hb
  filter_upwards [eventually_k (F.tick_pos d).le,
    eventually_k (r := n/20) (by positivity), F.budget d hq hn]
    with D hk ha budget
  intro S _ u hc hz kill
  obtain ⟨p,hp⟩ := hc.pair hi
  refine ((F.eval d E i hk hp).pow _).eq_of ?_
  rw [← pow_mul]
  exact F.small.binary_pow hq (kill.head (hp.eval_br hp q.val ha)) hz budget

end Form
end OAI.NumberTheory.BSD.RADCOM.C15
