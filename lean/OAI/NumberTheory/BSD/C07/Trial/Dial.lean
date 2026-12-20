module

public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.BSD.C12.QBasis

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open scoped Quaternion RealInnerProductSpace

abbrev Sig := Fin 4 × Bool

/-- Encode a sign parameter as ±1 in ℝ (positive for true). -/
def sign (σ : Bool) : ℝ := if σ then 1 else -1
def qsign (σ : Bool) : ℚ := if σ then 1 else -1

@[simp] lemma sign_true : sign true = 1 := rfl
@[simp] lemma sign_false : sign false = -1 := rfl
@[simp] lemma qsign_true : qsign true = 1 := rfl
@[simp] lemma qsign_false : qsign false = -1 := rfl

@[simp, norm_cast]
lemma cast_qsign (σ : Bool) : (qsign σ : ℝ) = sign σ := by cases σ <;> simp

def δ : ℚ := 1/100

lemma δ_pos : 0 < δ := by norm_num [δ]

@[ext]
structure Dial where
  r : ℚ
  s : ℚ
  ell : ℝ
  r_pos : 0 < r
  s_pos : 0 < s

namespace Dial

instance : Inhabited Dial := ⟨⟨1,1,1,one_pos,one_pos⟩⟩

variable (d : Dial)

def aq : ℚ := d.r ^ 2
def cq : ℚ := d.s ^ 2
def a : ℝ := d.aq
def c : ℝ := d.cq

lemma aq_pos : 0 < d.aq := pow_pos d.r_pos _
lemma cq_pos : 0 < d.cq := pow_pos d.s_pos _
lemma a_pos : 0 < d.a := Rat.cast_pos.mpr d.aq_pos
lemma c_pos : 0 < d.c := Rat.cast_pos.mpr d.cq_pos
lemma a_eq : d.a = (d.r : ℝ) ^ 2 := Rat.cast_pow ..
lemma c_eq : d.c = (d.s : ℝ) ^ 2 := Rat.cast_pow ..

structure Good (B : Box) (e : ℝ) : Prop where
  pos : 0 < e
  slope : B.band.upper ≤ d.ell
  vert : 10^6 * (e + B.band.upper * B.h) < B.band.lower * d.a
  horiz : 10^6 * (e + B.band.upper * B.h) < d.c

lemma Good.mono {d : Dial} {B B' : Box} {e e' : ℝ}
    (h : d.Good B e) (hB : B' ≤ B) (hpos : 0 < e') (he : e' ≤ e) : d.Good B' e' := by
  have u := Band.upper_mono hB.1
  have hi := add_le_add he (mul_le_mul u hB.2 B'.pos.le B.band.upper_pos.le)
  have hi' := mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℝ) ≤ 10^6)
  exact ⟨hpos, u.trans h.slope,
    lt_of_le_of_lt hi' (h.vert.trans_le
      (mul_le_mul_of_nonneg_right (Band.lower_anti hB.1) d.a_pos.le)),
    lt_of_le_of_lt hi' h.horiz⟩

def Rational : Prop := ∃ q : ℚ, (q : ℝ) = d.ell

def b : ℝ := (δ : ℝ) ^ 2 / (64 * d.r * d.s)

lemma b_pos : 0 < d.b := by
  have hr := d.r_pos
  have hs := d.s_pos
  have := δ_pos
  unfold b
  positivity

def D (e t u : ℝ) : ℝ :=
  max (e - d.ell * u) 0 / Real.exp t

lemma D_nonneg (e t u : ℝ) : 0 ≤ d.D e t u :=
  div_nonneg (le_max_right _ _) (Real.exp_pos _).le

def A (e t u : ℝ) : ℝ :=
  d.D e t u * (2 + 4*(δ : ℝ) + (δ : ℝ)^2) * (d.c + Real.exp t * d.a) / (64*d.a*d.c)

def rate (e : ℝ) (k : Sig) (t u : ℝ) (γ : ℍ) : ℝ :=
  d.A e t u + sign k.2 * (2 * d.b * Real.sqrt (Real.exp t) * d.D e t u) * ⟪qb k.1, γ⟫

end Dial

/-- Permanent trials: every rational dial repeated infinitely. -/
abbrev Index := {d : Dial // d.Rational} × ℕ

def index (d : Dial) (h : d.Rational) (n : ℕ) : Index := (⟨d,h⟩, n)

instance : Countable {d : Dial // d.Rational} := by
  let f (d : {d : Dial // d.Rational}) := (d.val.r, d.val.s, d.property.choose)
  have hf : Function.Injective f := by
    intro d d' h
    refine Subtype.ext (Dial.ext (congrArg Prod.fst h)
      (congrArg Prod.fst <| congrArg Prod.snd h) ?_)
    rw [← d.property.choose_spec, ← d'.property.choose_spec]
    exact congrArg (fun x : ℚ × ℚ × ℚ ↦ (x.2.2 : ℝ)) h
  exact hf.countable

end OAI.NumberTheory.BSD.C07.Trial
