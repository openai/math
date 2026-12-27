module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Height.Height

/-!
# Playing on either half of the band
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.CategoryTheory CategoryTheory P2 P3 P3.Odd Phase Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped NNRat

variable {R : Realization} {p : Nat.Primes}

lemma two (p : Nat.Primes) : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le

lemma positive (p : Nat.Primes) : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos

def blaze (p : Nat.Primes) (r : ℚ≥0) := p.val * scorch p r

lemma le_blaze (p r) : scorch p r ≤ blaze p r :=
  le_mul_of_one_le_left (scorch_nonneg ..) (Height.gt p).le

lemma blaze_nonneg (p r) : 0 ≤ blaze p r :=
  (scorch_nonneg ..).trans (le_blaze p r)

structure Scene (R : Realization) (p : Nat.Primes) where
  w : Loom R p
  n : ℕ
  hn : 1 ≤ n
  r : ℚ≥0
  start : ℝ

namespace Scene

variable (s : Scene R p) (i : Bool)

abbrev L := blaze p s.r

def wider := s.w.twig.w (add_nonneg s.w.h (blaze_nonneg p s.r))

def early (p) : Stamp p :=
  ⟨period p / 2,by linarith [period_pos p],by linarith [period_pos p]⟩

def cell (t : Stamp p) (b : Bool) := cond b (cap p t)ᶜ (cap p t)

def half (p : Nat.Primes) := cell (early p)

def k := Ping.pick s.wider 0

abbrev f := Ping.freq p s.k

lemma pos : 0 < s.f := Ping.pos ..

def edge (p) (b : Bool) := cond b (period p) (period p/2)

def factor (p) (b) := Real.exp (-edge p b)

lemma factor_pos (p) (b) : 0 < factor p b := Real.exp_pos _

lemma factor_le (p) (b) : factor p b ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  cases b <;> simp [edge] <;> linarith [period_pos p]

lemma factor_band {b} {θ : Phase p} (h : θ ∈ (cell (early p) b).1) :
    Real.exp (-θ.time) ∈
      Set.Ico (factor p b) (p.val * factor p b - factor p b / 4) := by
  have range : -θ.time ∈ Set.Icc (-edge p b) (period p/2 + -edge p b) := by
    obtain ⟨l,u⟩ := θ.time_mem
    cases b
    · change θ.time ≤ period p/2 at h
      constructor <;> simp [edge] <;> linarith
    · change ¬θ.time ≤ period p/2 at h
      constructor <;> simp [edge] <;> linarith
  have sq : Real.exp (period p/2) ^ 2 = p.val := by
    rw [sq, ← Real.exp_add, add_halves, period, Real.exp_log (positive p)]
  have lt : Real.exp (period p/2) < p.val - 1/4 := by nlinarith [two p]
  refine ⟨Real.exp_le_exp.mpr range.1,(Real.exp_le_exp.mpr range.2).trans_lt ?_⟩
  rw [Real.exp_add]
  exact (mul_lt_mul_of_pos_right lt (factor_pos p b)).trans_le (by ring_nf; exact le_rfl)


def ruler : Ruler where
  m := p.val - 1
  s := s.f * factor p i
  e := (s.f * factor p i) / 4
  m_pos := Nat.sub_pos_of_lt p.prop.one_lt
  e_pos := div_pos (mul_pos s.pos (factor_pos ..)) (by norm_num)
  e_le := by linarith [mul_pos s.pos (factor_pos p i)]

def pan : Pan p := ⟨s.ruler i,rfl,(s.ruler i).band,le_rfl⟩

lemma rule_le : (s.pan i).r.s ≤ s.f :=
  mul_le_of_le_one_right s.pos.le (factor_le ..)

lemma on : On (half p i) s.k (s.pan i).I := by
  apply (s.pan i).on (s.pan i).le
  intro θ m
  obtain ⟨a,b⟩ := factor_band m
  rw [Ping.exp_val]
  refine ⟨mul_le_mul_of_nonneg_left a s.pos.le,?_⟩
  change _ < (s.pan i).r.top - _
  rw [Ruler.top,(s.pan i).m_add]
  exact (mul_lt_mul_of_pos_left b s.pos).trans_le (le_of_eq (by
    change _ = _ * (s.f * factor p i) - (s.f * factor p i)/4
    ring))


variable {I J : Type} {u : I → ℝ} {S : I → Set ℝ} {X : I → Scene R p}

structure OK (u : I → ℝ) (S : I → Set ℝ) (X : I → Scene R p) : Prop where
  stage : Stage u S (fun i => (X i).w) (fun i => (X i).n)
  start : Moderate u (fun i => (X i).start)
  span : ScaledModerate u 0 (fun i => (X i).L)

namespace OK
variable (h : OK u S X)
include h

lemma pull (r : J → I) : OK (u ∘ r) (S ∘ r) (X ∘ r) :=
  ⟨h.stage.pull r,h.start.comp r,h.span.comp r⟩


lemma f : ScaledModerate u 0 (fun j => (X j).f) :=
  Ping.cheap (B := .basic u) (W := fun j => (X j).wider) (ScaledModerate.add h.stage.ok h.span) (.const ..)

lemma pan : Pan.OK (.basic u) (fun j => (X j).pan i) where
  step := h.f.mul (.const ..)
  ratio := (ScaledModerate.const _ _ 4).congr fun j =>
    (eq_div_iff ((X j).pan i).r.e_pos.ne').mpr (by
      change 4 * (((X j).pan i).r.s/4) = _
      ring)

variable [R.World] (clear : Clear R p)
include clear

lemma cell (t : I → Stamp p) (b : Bool) :
    TicketShown u S (fun j => (X j).w) (fun j => (X j).n)
      (fun j => Scene.cell (t j) b) := by
  cases b
  · exact clear h.stage t
  · exact (clear h.stage t).compl h.stage

end OK

def part := slim p s.r
abbrev cost (m) := blaze p (s.part m)

lemma part_zero : s.part 0 = s.r := slim_zero ..

lemma cost_eq (m) : s.cost m = s.L / p.val^m := by
  simp only [cost, L, blaze, part, scorch, slim]
  push_cast
  ring

lemma cost_le (m) : s.cost m ≤ s.L := by
  rw [s.cost_eq]
  exact div_le_self (blaze_nonneg ..) (one_le_pow₀ (Height.gt p).le)

lemma large (m) : s.w.d + scorch p (s.part m) ≤ period p * p.val^s.k / p.val :=
  (add_le_add_right ((le_blaze ..).trans (s.cost_le m)) _).trans (Ping.large s.wider 0)


open Height Pole

abbrev Label (m) := Height.Label p s.k (s.part m)

def blue := (s.pan i).rent + (p.val * s.f) • beam p

def red (m) := (s.pan i).rent + s.cost m • atBase (.finite p)

abbrev fee (m) := s.red i m + s.blue i

lemma blue_nonneg : 0 ≤ s.blue i :=
  add_nonneg (Pan.rent_nonneg _)
    (smul_nonneg (mul_nonneg (positive p).le s.pos.le) (beam_nonneg _))

lemma red_nonneg (m) : 0 ≤ s.red i m :=
  add_nonneg (Pan.rent_nonneg _) (smul_nonneg (blaze_nonneg ..) (atBase_nonneg _))

lemma fee_nonneg (m) : 0 ≤ s.fee i m := add_nonneg (s.red_nonneg i m) (s.blue_nonneg i)


lemma pay (m) : Twig.Pays p (s.fee i m) (s.cost m) := by
  intro x hx
  simp [fee,red,blue,Pan.rent,Pan.toll_free _ x hx,beam,H,atBase_inl,hx]


lemma can {a : Pole} (ha : 0 ≤ a) {z} (hz : PGood p z) (g : growth z ≤ a) :
    (s.pan i).Can ((s.pan i).rent + (p.val * s.f) • a) z := by
  refine ⟨hz, ((s.pan i).r.tariff_bound (s.pan i).le ha g).trans ?_⟩
  rw [(s.pan i).m_add]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.rule_le i) (positive p).le) ha)

variable {m : ℕ}

lemma can_blue (l : s.Label m) : (s.pan i).Can (s.blue i) l.z :=
  s.can i (beam_nonneg _) l.gz l.bounded

lemma can_red (l : s.Label m) : (s.pan i).Can (s.red i m) l.v := by
  have e : p.val * s.f * scorch p (slim p (s.part m) s.k) = s.cost m := by
    simp only [scorch, slim, cost, blaze]
    unfold f Ping.freq
    push_cast
    have := positive p
    field_simp
  rw [red, ← e, ← smul_smul]
  exact s.can i (smoke_nonneg p _) l.gv l.polar


variable [R.World]

def op (l : s.Label m) : R.OSat s.w.dir (s.fee i m) :=
  ((s.pan i).hang s.w l.v (s.can_red i l)).comp
    ((s.pan i).hang s.w l.z (s.can_blue i l))


lemma plays (l : s.Label m) :
    (R.ops s.w.dir).Plays (PGood p) (s.op i l).motion (s.pan i).I (l.z*l.v) := by
  rw [op,SharedCat.Motion.motion_comp]
  exact ((s.pan i).plays ..).mul ((s.pan i).plays ..)


namespace OK
variable (h : OK u S X)
include h

omit [R.World] in
lemma blue : WidthOK (.basic u) (fun j => (X j).blue i) := by
  refine (h.pan i).rent.add (.of_sm ?_)
  change ScaledModerate _ _ (fun j => Pole.width (_ • beam p))
  simp only [width_smul]
  exact ((ScaledModerate.const ..).mul h.f).mul (.const ..)

variable {d : I → ℕ}

omit [R.World] in
lemma red : WidthOK (.basic u) (fun j => (X j).red i (d j)) := by
  refine (h.pan i).rent.add (.of_sm ?_)
  change ScaledModerate _ _ (fun j => Pole.width (_ • atBase (.finite p)))
  simp only [width_smul,width_atBase,mul_one]
  refine h.span.of_le' (fun j => ?_)
  rw [abs_of_nonneg (blaze_nonneg ..)]
  exact (X j).cost_le _

lemma op (l : ∀ j, (X j).Label (d j)) :
    TidySat R.plot (.basic u) (fun j => (X j).op i (l j)) :=
  .comp ((h.pan i).hang _ (fun j => (X j).red_nonneg i _) (h.red i) ..)
    ((h.pan i).hang _ (fun j => (X j).blue_nonneg i) (h.blue i) ..)

end OK
end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
