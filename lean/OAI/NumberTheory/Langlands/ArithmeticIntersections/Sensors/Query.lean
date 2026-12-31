module

public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.EN.Solar
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Noise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.API
public import OAI.NumberTheory.Langlands.CompletelySplitBasic
public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.LowAll
public import OAI.NumberTheory.Langlands.EN.Piece

/-!
# The `sensors:query` estimates in a physical world
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

structure Band where
  lo : ℝ
  hi : ℝ

def Band.len (I : Band) := I.hi - I.lo
def Band.volume (I : Band) := exp I.hi - exp I.lo

instance : LE Band where
  le I J := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

abbrev Letter := Lab finiteKit

variable {F : GField} {A C : Letter}

/-- A split place witnessing a band. Also allows zero-length bands and zero digits. -/
structure Witness (w : FinPlace F) (y : A → 𝓞 F) (I : Band) (b : ℕ) : Prop where
  split : w.Split
  len : 0 ≤ I.len
  cover : I.len ≤ b * log w.q
  even : UniformMod y w b

def Lit (y : A → 𝓞 F) (I : Band) : Prop :=
  ∃ w b, Witness w y I b

def pad (y : A → 𝓞 F) (z : C → 𝓞 F) : A.prod C → 𝓞 F :=
  fun p => y p.1 + z p.2

lemma Witness.lit {w : FinPlace F} {y : A → 𝓞 F} {I : Band} {b : ℕ}
    (h : Witness w y I b) : Lit y I := ⟨_, _, h⟩

/-- Our integrated places are finite places of F. -/
abbrev WorldF (F : GField) := World finiteKit (FinPlace F)

structure Query (W : WorldF F) where
  q {A : Letter} : (A → 𝓞 F) → Band → State W.gen A

/-- Supported on a function of the alphabet. In suitable coordinates (whose
first projection is equivalent as a partition to the function) the state
is a product, cold second factor and lower-cap-zero first factor. -/
def On {G : Geo finiteKit} (x : State G A) {α : Type} (r : A → α) : Prop :=
  ∃ (C : Letter) (p : Piece A C) (u : State G C),
    (∀ a b, p a = p b ↔ r a = r b) ∧ LowAll u 0 ∧ push p.coord x = u ⊗ₑ 0

abbrev residue (w : FinPlace F) (b : ℕ) (y : A → 𝓞 F) (a : A) :=
  Ideal.Quotient.mk (w.asIdeal ^ b) (y a)

/-- Embedding to ℚ_p at a split place. -/
def emb {w : FinPlace F} (h : w.Split) : F →+* ℚ_[w.p.val] :=
  (h.exists_padic rfl).choose

def ReadsDigit {w : FinPlace F} (h : w.Split) (y : A → 𝓞 F)
    (z : A.prod C → 𝓞 F) (n : ℕ) : Prop :=
  ∃ (u : ℚ_[w.p.val]) (v : C → ℚ_[w.p.val]), ‖u‖ = 1 ∧
    ∀ a c, emb h (z (a,c)) = (w.p.val : ℚ_[w.p.val]) ^ n * u * emb h (y a) + v c

namespace Query
variable {W : WorldF F} (Q : Query W)

/-- Sources allowed for prediction at `I`: generate finite products
and linear combinations in parallel. -/
inductive Source (I : Band) :
    {A : Letter} → State W.gen A → (A → 𝓞 F) → Prop
  | empty (A : Letter) : Source I (0 : State W.gen A) 0
  | query {A : Letter} {y : A → 𝓞 F} {J : Band}
      (h : Lit y J) (le : I ≤ J) (a : 𝓞 F) :
      Source I (Q.q y J) (fun i => a * y i)
  | pair {A C : Letter} {x : State W.gen A} {x' : State W.gen C} {y y'} :
      Source I x y → Source I x' y' →
      Source I (x ⊗ₑ x') (pad y y')

structure Laws : Prop where
  low {A : Letter} {I} {y : A → 𝓞 F} :
    Lit y I → LowAll (Q.q y I) 0
  relabel {A C : Letter} {I} {y : A → 𝓞 F} (e : Gate A C) :
    Lit y I → push e (Q.q y I) = Q.q (y ∘ e.symm) I
  duplicate {A : Letter} {I} {y : A → 𝓞 F} (C : Letter) :
    Lit y I → Q.q (fun p : A.prod C => y p.1) I = Q.q y I ⊗ₑ 0
  unit {A : Letter} {I} {y : A → 𝓞 F} (u : (𝓞 F)ˣ) :
    Lit y I → Q.q (fun a => (u : 𝓞 F) * y a) I = Q.q y I
  size {A : Letter} {I} {y : A → 𝓞 F} :
    Lit y I → dist (Q.q y I) 0 ^ 2 = I.len
  lon {A : Letter} {I} {y : A → 𝓞 F} :
    Lit y I → lon (Q.q y I) = I.len
  nested {A : Letter} {I J} {y : A → 𝓞 F} :
    Lit y I → Lit y J → I ≤ J → dist (Q.q y I) (Q.q y J) ^ 2 = J.len - I.len
  predict {A : Letter} {I} {y z : A → 𝓞 F} {x} :
    Lit y I → Q.Source I x z →
    I.len - 2 * ent (y - z) ≤ pairing x (Q.q y I)
  pad {A C : Letter} {I} {y : A → 𝓞 F} (z : C → 𝓞 F) :
    Lit y I →
    coneAdd (Q.q (pad y z) I) (0 ⊗ₑ anchor W.gen C 1) =
      Q.q y I ⊗ₑ anchor W.gen C 1
  early {A : Letter} {w b I} {y : A → 𝓞 F} :
    Witness w y I b →
    ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ Set.Ioc 0 δ,
      On (W.sun w (dilate T (Q.q y I))) (residue w b y)
  digit {A C : Letter} {w b I J} {y : A → 𝓞 F} {z : A.prod C → 𝓞 F}
      {n : ℕ} {T : ℝ} (h : Witness w z J b) :
    ReadsDigit h.split y z n → Nat.card C = w.q ^ n →
    0 ≤ I.len → J.lo = I.lo → J.hi = I.hi + n * log w.q →
    T ∈ Set.Icc 0 (log w.q * exp I.hi) →
    W.sun w (dilate T (Q.q z J)) =
      W.sun w (dilate T (Q.q y I)) ⊗ₑ anchor (W.loc w) C T

structure Good (K : ℝ) : Prop extends Q.Laws where
  height {A : Letter} {I} {y : A → 𝓞 F} {d} :
    Lit y I → 0 ≤ arch d → Moment y d →
    W.height (Q.q y I) ≤
      ↑(I.volume * (arch d - I.len / F.d) + K * exp I.hi : ℝ)

end Query

instance : Preorder Band where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.trans k.2⟩

variable {w : FinPlace F} {I J : Band} {y : A → 𝓞 F} {b : ℕ}

lemma Band.len_mono (h : I ≤ J) : I.len ≤ J.len := sub_le_sub h.2 h.1

lemma norm_emb (h : w.Split) (a : F) : ‖emb h a‖ = w.toPlace.abv a :=
  (h.exists_padic rfl).choose_spec a

lemma Witness.shorten (h : Witness w y I b) (hj : 0 ≤ J.len) (e : J.len ≤ I.len) :
    Witness w y J b := ⟨h.split, hj, e.trans h.cover, h.even⟩

lemma Witness.pad (h : Witness w y I b) (z : C → 𝓞 F) :
    Witness w (pad y z) I b := ⟨h.split, h.len, h.cover, h.even.add z⟩

lemma Witness.comp (h : Witness w y I b) {f : C → A} (hf : Equip f) :
    Witness w (y ∘ f) I b := ⟨h.split, h.len, h.cover, h.even.comp hf⟩

lemma Witness.gate (h : Witness w y I b) (e : Gate C A) :
    Witness w (y ∘ e) I b :=
  h.comp (Equip.equiv e.toEquiv)

lemma Lit.len (h : Lit y I) : 0 ≤ I.len := by
  obtain ⟨_, _, h⟩ := h; exact h.len

lemma Lit.shorten (h : Lit y I) (hj : 0 ≤ J.len) (e : J.len ≤ I.len) :
    Lit y J := by
  obtain ⟨_, _, h⟩ := h; exact (h.shorten hj e).lit

lemma Lit.pad (h : Lit y I) (z : C → 𝓞 F) : Lit (pad y z) I := by
  obtain ⟨_, _, h⟩ := h; exact (h.pad z).lit

lemma Lit.comp (h : Lit y I) {f : C → A} (hf : Equip f) : Lit (y ∘ f) I := by
  obtain ⟨_, _, h⟩ := h; exact (h.comp hf).lit

lemma Lit.gate (h : Lit y I) (e : Gate C A) : Lit (y ∘ e) I := by
  obtain ⟨_, _, h⟩ := h; exact (h.gate e).lit

lemma Lit.fst (h : Lit y I) (C : Letter) : Lit (fun p : A.prod C => y p.1) I :=
  h.comp Equip.prod_fst

variable {W : WorldF F} {Q : Query W} {K : ℝ}

lemma Query.Laws.diff (h : Q.Laws) {z : A → 𝓞 F} (hy : Lit y I) (hz : Lit z I) :
    dist (Q.q y I) (Q.q z I) ^ 2 ≤ 4 * ent (y - z) := by
  have s : Q.Source I (Q.q z I) z := by simpa using Source.query (Q := Q) hz le_rfl 1
  have r := h.predict hy s
  rw [pairing, h.size hy, h.size hz, dist_comm (Q.q z I)] at r
  linarith

lemma Query.Laws.zero (h : Q.Laws) (hy : Lit y I) (hl : I.len = 0) :
    Q.q y I = 0 :=
  dist_eq_zero.mp (sq_eq_zero_iff.mp ((h.size hy).trans hl))

/-- The log house consequence of (3); positive-part house of the list
is enough, not log(1 + max norm). -/
lemma Query.Good.house (h : Q.Good K) (hy : Lit y I)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ a, _root_.NumberField.house (y a : F) ≤ exp H) :
    W.height (Q.q y I) ≤ ↑(exp I.hi * (H - I.len / F.d + (K + 1)) : ℝ) := by
  have a := h.height hy (by rw [arch_const]; exact hH) (Moment.house_le hb)
  rw [arch_const] at a
  apply a.trans; rw [EReal.coe_le_coe_iff]
  have el : I.len / F.d ≤ I.len :=
    div_le_self hy.len (by exact_mod_cast F.d_pos)
  have ec : exp I.lo * I.len ≤ exp I.hi := by
    calc
      _ ≤ exp I.lo * exp I.len := mul_le_mul_of_nonneg_left
        (by linarith [add_one_le_exp I.len]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; simp [Band.len]
  unfold Band.volume
  nlinarith [mul_nonneg (exp_pos I.lo).le hH,
    mul_le_mul_of_nonneg_left el (exp_pos I.lo).le]

lemma exists_house (y : A → 𝓞 F) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ a, house (y a : F) ≤ exp H := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun a => house (y a : F))).bddAbove
  refine ⟨max M 0, le_max_right .., fun a =>
    le_trans (hM (Set.mem_range_self a)) ((le_max_left M 0).trans ?_)⟩
  linarith [add_one_le_exp (max M 0)]

lemma Query.Good.finite_height (h : Q.Good K) (hy : Lit y I) :
    W.height (Q.q y I) < ⊤ := by
  obtain ⟨_, hH, hb⟩ := exists_house y
  exact lt_of_le_of_lt (h.house hy hH hb) (EReal.coe_lt_top _)

/-- The `World` properties we need in addition to `Query` in the
sampling and Picard arguments. -/
class Standard (W : WorldF F) : Prop extends GoodWorld W where
  dense (A : Letter) : Dense {x : State W.gen A | W.height x < ⊤}
  hasRate : HasRate W.gen 1
  weight (w : FinPlace F) : W.wt w = w.toPlace.weight

namespace Standard
variable (W) [Standard W]

lemma rate (A : Letter) : W.gen.rate A = log (Nat.card A) :=
  (hasRate (W := W) A).trans (one_mul _)

lemma loc_rate (w) (A : Letter) : (W.loc w).rate A = log (Nat.card A) :=
  ((W.sun w).rate_target A).trans (rate W A)

lemma wt_pos (w) : 0 < W.wt w := by
  rw [weight]; exact w.toPlace.weight_pos

lemma wt (h : w.Split) : W.wt w = 1 / F.d := by
  rw [weight, Place.weight, FinPlace.split_iff_absDegree.mp h, Nat.cast_one]

end Standard

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
