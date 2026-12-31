module

public import OAI.NumberTheory.Langlands.ED.GeometryAPI
public import OAI.NumberTheory.Langlands.ED.FramedLaw
public import OAI.NumberTheory.Langlands.ED.RowLaws
public import OAI.NumberTheory.Langlands.ED.Width.WidthPSD

/-!
# Evaluation at offsets

Preparations for reconstructing a tower point from a framed point.
We use the multiplicative symbols, but evaluation depends on an offset width,
as we are *not* assuming evaluation preserves tensor products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG LineData Division
open Division (Arrow)

variable {d : Type} [Fintype d] [Division] [Laws]
variable {A B : CommAlgCat.{0} K0} {W V U H : Width d}

namespace Division.Sec

omit [Laws] in
lemma w_mul (s t : Sec d) : (s * t).width = s.width + t.width := rfl

omit [Laws] in
lemma w_one : (1 : Sec d).width = 0 := rfl

lemma w_pow (s : Sec d) (n : ℕ) : (s ^ n).width = n • s.width := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; rfl
  | succ n ih => rw [pow_succ, w_mul, ih, succ_nsmul]

omit [Laws] in
lemma w_symbol (a : Arrow W V) : (symbol a).width = V - W := by rw [sub_eq_add_neg]; rfl

end Division.Sec

structure Evaluator (d : Type) [Fintype d] [Division] (A : CommAlgCat.{0} K0) where
  coeff : Width d → Sec d → A
  coeff_one (W : Width d) : coeff W 1 = 1
  coeff_mul (W : Width d) (s t) : coeff W (s * t) = coeff W s * coeff (W + s.width) t
  coeff_add {W : Width d} (a b : Arrow 0 W) :
    coeff 0 ⟨_, a + b⟩ = coeff 0 ⟨_, a⟩ + coeff 0 ⟨_, b⟩
  coeff_smul {W : Width d} (r : K0) (a : Arrow 0 W) :
    coeff 0 ⟨_, r • a⟩ = algebraMap K0 A r * coeff 0 ⟨_, a⟩
  coprime (W : Width d) (x) : IsCoprime (coeff W (symbol (sqS W x))) (coeff W (symbol (sqT W x)))

namespace Framed

variable [Curve] [OriginData] [LineData] [Realize] [FiberLaw]

omit [Laws] in
lemma symbol_arr (s : Sec d) : symbol s.arr = s :=
  value_ext (by simp [Sec.w_symbol]) (fun _ => value_symbol_arr ..)

lemma symbol_shift (s : Sec d) (W : Width d) :
    ∃ a : Arrow W (W + s.width), symbol a = s := by
  refine ⟨castArrow (add_zero _) rfl (tensor (Division.id W) s.arr), ?_⟩
  rw [symbol_castArrow, Laws.symbol_tensor, Laws.symbol_id, symbol_arr, one_mul]

variable {k : Type} [Field k] [Algebra K0 k] {R : Type} [CommRing R] [Algebra k R]

def readScalar (p : Framed k d R) (W : Width d) (s : Sec d) : R :=
  p.eval (symbol_shift s W).choose

lemma readScalar_eq (p : Framed k d R) (s : Sec d) (a : Arrow W V) (h : symbol a = s) :
    p.readScalar W s = p.eval a := by
  have hw := congrArg Sec.width h
  rw [Sec.w_symbol] at hw
  obtain rfl : V = W + s.width := by rw [← hw]; abel
  unfold readScalar
  rw [Laws.symbol_injective ((symbol_shift s W).choose_spec.trans h.symm)]

lemma readScalar_symbol (p : Framed k d R) (a : Arrow W V) :
    p.readScalar W (symbol a) = p.eval a := readScalar_eq _ _ _ rfl

lemma readScalar_zero (p : Framed k d R) (a : Arrow 0 W) :
    p.readScalar 0 ⟨_, a⟩ = p.eval a := readScalar_eq _ _ _ (symbol_arr ⟨_, a⟩)

def evaluator (p : Framed k d R) : Evaluator d (overK0 k R) where
  coeff := p.readScalar
  coeff_one W := by rw [← Laws.symbol_id W, readScalar_symbol, eval_id]; rfl
  coeff_mul W s t := by
    obtain ⟨a, ha⟩ := symbol_shift s W
    obtain ⟨b, hb⟩ := symbol_shift t (W + s.width)
    rw [readScalar_eq p s a ha, readScalar_eq p t b hb]
    exact (readScalar_eq p _ (comp a b) (by rw [Laws.symbol_comp, ha, hb])).trans (p.eval_comp ..)
  coeff_add a b := by simp only [readScalar_zero, eval_add]; rfl
  coeff_smul r a := by simp only [readScalar_zero, eval_smul, Algebra.smul_def]; rfl
  coprime W x := by simp only [readScalar_symbol]; exact p.coprime W x

end Framed

namespace Evaluator

def map (F : Evaluator d A) (φ : A ⟶ B) : Evaluator d B where
  coeff W s := φ (F.coeff W s)
  coeff_one W := by simp [coeff_one]
  coeff_mul W s t := by simp [coeff_mul]
  coeff_add a b := by simp [coeff_add]
  coeff_smul r a := by rw [coeff_smul, map_mul, show φ _ = _ from φ.hom.commutes r]
  coprime W x := (F.coprime W x).map φ.hom.toRingHom

omit [Laws] in
lemma map_coeff (F : Evaluator d A) (φ : A ⟶ B) (W : Width d) (s : Sec d) :
    (F.map φ).coeff W s = φ (F.coeff W s) := rfl

omit [Division] [Laws] in
lemma twice_induction {P : Width d → Prop} (h : W.Nonneg)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) (basic : ∀ x, P (twice x)) : P W := by
  let S : AddSubmonoid (Width d) :=
    ⟨⟨{a | P ((2:ℚ) • a)}, fun {a b} ha hb =>
      show P ((2:ℚ) • (a + b)) from by rw [smul_add]; exact add _ _ ha hb⟩,
      show P ((2:ℚ) • 0) from by simpa⟩
  have : P ((2:ℚ) • ((2:ℚ)⁻¹ • W)) :=
    (h.smul (by positivity)).mem_of_sq_mem S basic
  simpa using this

variable (F : Evaluator d A)

omit [Laws] in
lemma exists_coeff_unit [IsLocalRing A] (h : W.Nonneg) :
    ∀ V, ∃ s : Sec d, s.width = W ∧ IsUnit (F.coeff V s) := by
  refine twice_induction (P := fun W => ∀ V, ∃ s : Sec d, s.width = W ∧ IsUnit (F.coeff V s))
    h (fun V => ⟨1, rfl, by simp [coeff_one]⟩) ?_ ?_
  · intro _ _ ha hb V
    obtain ⟨s, rfl, hs⟩ := ha V
    obtain ⟨t, rfl, ht⟩ := hb (V + s.width)
    exact ⟨s*t, rfl, by rw [coeff_mul]; exact hs.mul ht⟩
  · intro x V
    obtain ⟨a, b, e⟩ := F.coprime V x
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one e with h | h <;>
      exact ⟨_, by simp [Sec.w_symbol], (IsUnit.mul_iff.mp h).2⟩

omit [Division] [Laws] in
lemma common (W V : Width d) : ∃ U, (U - W).Nonneg ∧ (U - V).Nonneg := by
  classical
  obtain ⟨n, a, b⟩ := ((Width.positive_one.eventually_nsmul_sub W).and
    (Width.positive_one.eventually_nsmul_sub V)).exists
  exact ⟨_, a.nonneg, b.nonneg⟩

omit [Laws] in
lemma span (W : Width d) (h : H.Nonneg) :
    Ideal.span (F.coeff W '' {s | s.width = H}) = ⊤ := by
  by_contra ne
  obtain ⟨I, hI, le⟩ := Ideal.exists_le_maximal _ ne
  let := Ideal.Quotient.field I
  let B := CommAlgCat.of K0 (A ⧸ I)
  have : IsLocalRing B := inferInstanceAs (IsLocalRing (A ⧸ I))
  let φ : A ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ K0 I)
  obtain ⟨s, rfl, hs⟩ := (F.map φ).exists_coeff_unit h W
  exact hs.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span ⟨_, rfl, rfl⟩)))

omit [Laws] in
lemma coeff_induction (W : Width d) (h : H.Nonneg)
    (P : A → Prop) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (scale : ∀ a b, P b → P (a * b))
    (basic : ∀ s : Sec d, s.width = H → P (F.coeff W s)) : P 1 := by
  have h' : (1 : A) ∈ Ideal.span (F.coeff W '' {s | s.width = H}) := by rw [F.span _ h]; trivial
  exact Submodule.span_induction (p := fun a _ => P a)
    (by rintro _ ⟨s, rfl, rfl⟩; exact basic _ rfl)
    zero (fun _ _ _ _ => add _ _) (fun _ _ _ => scale _ _) h'

lemma square (W : Width d) (s t : Sec d) :
    F.coeff W s * F.coeff (W + s.width) t = F.coeff W t * F.coeff (W + t.width) s := by
  rw [← coeff_mul, ← coeff_mul, mul_comm s]

lemma advance (h : (V - W).Nonneg) (H : Width d) :
    ∃ a : A, ∀ s : Sec d, s.width = H → F.coeff V s = a * F.coeff W s := by
  suffices ∃ a : A, ∀ s : Sec d, s.width = H → 1 * F.coeff V s = a * F.coeff W s by simpa
  refine F.coeff_induction W h (fun b =>
    ∃ a : A, ∀ s : Sec d, s.width = H → b * F.coeff V s = a * F.coeff W s) ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro b c ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x+y, fun s e => by rw [add_mul, hx s e, hy s e, add_mul]⟩
  · rintro b c ⟨x, hx⟩
    exact ⟨b*x, fun s e => by rw [mul_assoc, hx s e, mul_assoc]⟩
  · intro t ht
    exact ⟨F.coeff (W + H) t, fun s e =>
      by simpa [ht, e, mul_comm] using F.square W t s⟩

lemma advance_unit (h : (V - W).Nonneg) (hH : H.Nonneg) :
    ∃ a : Aˣ, ∀ s : Sec d, s.width = H → F.coeff V s = (a : A) * F.coeff W s := by
  obtain ⟨a, ha⟩ := F.advance h H
  have hd : a ∣ 1 := F.coeff_induction V hH (a ∣ ·) (dvd_zero _)
    (fun _ _ => dvd_add) (fun b _ hx => dvd_mul_of_dvd_right hx b)
    (fun s e => by rw [ha s e]; exact dvd_mul_right ..)
  exact ⟨(isUnit_of_dvd_one hd).unit, ha⟩

lemma offset (V W : Width d) (hH : H.Nonneg) :
    ∃ a : Aˣ, ∀ s : Sec d, s.width = H → F.coeff V s = (a : A) * F.coeff W s := by
  obtain ⟨U, h₁, h₂⟩ := common W V
  obtain ⟨a, ha⟩ := F.advance_unit h₁ hH
  obtain ⟨b, hb⟩ := F.advance_unit h₂ hH
  refine ⟨b⁻¹*a, fun s e => ?_⟩
  rw [Units.val_mul, mul_assoc, ← ha s e, hb s e, Units.inv_mul_cancel_left]

lemma coeff_pow_unit {s : Sec d} (h : s.width.Nonneg) (hu : IsUnit (F.coeff 0 s)) (n : ℕ) :
    IsUnit (F.coeff 0 (s ^ n)) := by
  induction n with
  | zero => rw [pow_zero, coeff_one]; exact isUnit_one
  | succ n ih =>
    obtain ⟨a, ha⟩ := F.offset (s ^ n).width 0 h
    rw [pow_succ, coeff_mul, zero_add, ha s rfl]
    exact ih.mul (a.isUnit.mul hu)

end Evaluator
end OAI.NumberTheory.Langlands.ED
