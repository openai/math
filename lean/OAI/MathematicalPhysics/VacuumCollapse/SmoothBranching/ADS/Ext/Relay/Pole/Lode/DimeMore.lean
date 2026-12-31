module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode.Dime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ

/-!
# Further calculus for cost bounds

Vector operations, square roots, and auxiliary bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix
open Dime ZoomCalc.BigZ

attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart

variable [Zoom] {X Y Z : Type} [Pouch X] [Pouch Y] [Pouch Z]
  {x : X} {b : Board} {i j k l : Grade}
  {m n : ℕ}
  {ι μ ν : Type}

/-! ## Component operations -/

section
variable [GenericTheory] [ArcTheory]

namespace Cost
open scoped PairLift
variable {p q : K}

lemma fst {f : X → Y × Z} (h : Cost x f p) : Cost x (fun y => (f y).1) p := by
  refine ⟨h.hol.fst, fun v hv => ?_⟩
  rw [(h.hol.hasDifZ v).fst.difZ]
  exact (add_le_add (size_fst_le _) (size_fst_le _)).trans (h.sum v hv)

lemma snd {f : X → Y × Z} (h : Cost x f p) : Cost x (fun y => (f y).2) p := by
  refine ⟨h.hol.snd, fun v hv => ?_⟩
  rw [(h.hol.hasDifZ v).snd.difZ]
  exact (add_le_add (size_snd_le _) (size_snd_le _)).trans (h.sum v hv)

lemma pair {f : X → Y} {g : X → Z} (h : Cost x f p) (h' : Cost x g q) :
    Cost x (fun y => (f y, g y)) (p + q) := by
  refine ⟨h.hol.pair h'.hol, fun v hv => ?_⟩
  rw [((h.hol.hasDifZ v).pair (h'.hol.hasDifZ v)).difZ, size_prod, size_prod]
  simp only
  pairlift [h.sum v hv, h'.sum v hv, Cart.size_nonneg (f x), Cart.size_nonneg (g x),
    Cart.size_nonneg (difZ f x v), Cart.size_nonneg (difZ g x v)]

variable [Finite ι]

lemma apply {f : X → ι → Y} (h : Cost x f p) (a : ι) : Cost x (fun y => f y a) p := by
  refine ⟨h.hol.apply a, fun v hv => ?_⟩
  rw [((h.hol.hasDifZ v).apply a).difZ]
  exact (add_le_add (size_apply_le ..) (size_apply_le ..)).trans (h.sum v hv)

lemma pi {f : X → ι → Y} (pn : 0 ≤ p) (h : ∀ a, Cost x (fun y => f y a) p) :
    Cost x f (2 * p) := by
  have hol : HolAt f x := holAt_pi_iff.mpr fun a => (h a).hol
  refine ⟨hol, fun v hv => ?_⟩
  rw [two_mul]
  refine add_le_add (size_pi_le pn fun a => (h a).val) (size_pi_le pn fun a => ?_)
  rw [← ((hol.hasDifZ v).apply a).difZ]
  exact (h a).dif v hv

variable [Finite μ]

lemma row {f : X → Matrix ι μ Y} (h : Cost x f p) (a : ι) : Cost x (fun y => f y a) p :=
  apply (f := fun y a => f y a) h a

lemma matrix {f : X → Matrix ι μ Y} (pn : 0 ≤ p) (h : ∀ a d, Cost x (fun y => f y a d) p) :
    Cost x f (2 * (2 * p)) :=
  pi (f := fun y a => f y a) (by positivity) fun a => pi pn (h a)

lemma transpose {f : X → Matrix ι μ Y} (h : Cost x f p) :
    Cost x (fun y => (f y)ᵀ) (2 * (2 * p)) :=
  matrix h.nonneg fun a d => (h.row d).apply a

end Cost

namespace Dime.Paid

@[dime_rule] lemma fst {f : X → Y × Z} (h : Paid b x f i) :
    Paid b x (fun y => (f y).1) i :=
  h.cost.fst

@[dime_rule] lemma snd {f : X → Y × Z} (h : Paid b x f i) :
    Paid b x (fun y => (f y).2) i :=
  h.cost.snd

@[dime_rule diff] lemma fstDiff {f f' : X → Y × Z}
    (h : Paid b x (fun y => f y - f' y) i) :
    Paid b x (fun y => (f y).1 - (f' y).1) i :=
  h.fst

@[dime_rule diff] lemma sndDiff {f f' : X → Y × Z}
    (h : Paid b x (fun y => f y - f' y) i) :
    Paid b x (fun y => (f y).2 - (f' y).2) i :=
  h.snd

@[dime_rule] lemma pair {f : X → Y} {g : X → Z}
    (h : Paid b x f i) (h' : Paid b x g j) :
    Paid b x (fun y => (f y, g y)) (i.both j) :=
  (h.cost.pair h'.cost).mono (b.both ..)

@[dime_rule diff] lemma pairDiff {f f' : X → Y} {g g' : X → Z}
    (h : Paid b x (fun y => f y - f' y) i)
    (h' : Paid b x (fun y => g y - g' y) j) :
    Paid b x (fun y => (f y, g y) - (f' y, g' y)) (i.both j) :=
  h.pair h'

-- Wildcards: projection at a finite index. Matrix row and plain Pi.

@[dime_rule] lemma row {f : X → Matrix (Fin n) (Fin m) Y}
    (h : Paid b x f i) (a : Fin n) :
    Paid b x (fun y => f y a) i :=
  h.cost.row a

@[dime_rule diff] lemma rowDiff {f f' : X → Matrix (Fin n) (Fin m) Y}
    (h : Paid b x (fun y => f y - f' y) i) (a : Fin n) :
    Paid b x (fun y => f y a - f' y a) i :=
  h.row a

@[dime_rule] lemma apply {f : X → Fin n → Y}
    (h : Paid b x f i) (a : Fin n) :
    Paid b x (fun y => f y a) i :=
  h.cost.apply a

@[dime_rule diff] lemma applyDiff {f f' : X → Fin n → Y}
    (h : Paid b x (fun y => f y - f' y) i) (a : Fin n) :
    Paid b x (fun y => f y a - f' y a) i :=
  h.apply a

section
variable [Finite μ] [Finite ν]

@[dime_rule] lemma transpose {f : X → Matrix μ ν Y}
    (h : Paid b x f i) :
    Paid b x (fun y => (f y)ᵀ) (i + 1) := by
  refine h.cost.transpose.mono ?_
  rw [b.add, b.one]
  karith [b.pos i]

@[dime_rule diff] lemma transposeDiff {f f' : X → Matrix μ ν Y}
    (h : Paid b x (fun y => f y - f' y) i) :
    Paid b x (fun y => (f y)ᵀ - (f' y)ᵀ) (i + 1) :=
  h.transpose

end

section
variable [Finite μ] [Finite ν]
omit [GenericTheory] [ArcTheory]

@[dime_rule] lemma matrix {f : X → μ → ν → Y}
    (h : Paid b x f i) :
    Paid b x (fun y => Matrix.of (f y)) i :=
  h

@[dime_rule diff] lemma matrixDiff {f f' : X → μ → ν → Y}
    (h : Paid b x (fun y => f y - f' y) i) :
    Paid b x (fun y => Matrix.of (f y) - Matrix.of (f' y)) i :=
  h

end

omit [ArcTheory] in
@[dime_rule] lemma empty : Paid b x (fun _ => (![] : Fin 0 → Y)) Grade.abyss := by
  rw [show (![] : Fin 0 → Y) = 0 from funext fun a => Fin.elim0 a]
  exact zero b x

@[dime_rule] lemma cons {f : X → Y} {g : X → Fin n → Y}
    (h : Paid b x f i) (h' : Paid b x g j) :
    Paid b x (fun y => Matrix.vecCons (f y) (g y)) (i.both j + 1) := by
  rw [Paid, b.add, b.one]
  have l : b.tick i ≤ b.tick (i.both j) := by karith [b.both i j, b.pos j]
  have r : b.tick j ≤ b.tick (i.both j) := by karith [b.both i j, b.pos i]
  refine (Cost.pi (b.pos (i.both j)).le ?_).mono (by karith [b.pos (i.both j)])
  intro a
  cases a using Fin.cases with
  | zero => simpa [Matrix.vecCons] using h.cost.mono l
  | succ a => simpa [Matrix.vecCons] using (h'.cost.apply a).mono r

@[dime_rule diff] lemma consDiff {f f' : X → Y} {g g' : X → Fin n → Y}
    (h : Paid b x (fun y => f y - f' y) i)
    (h' : Paid b x (fun y => g y - g' y) j) :
    Paid b x (fun y => Matrix.vecCons (f y) (g y) -
      Matrix.vecCons (f' y) (g' y)) (i.both j + 1) := by
  refine (h.cons h').congr (Filter.Eventually.of_forall fun _ => funext fun a => ?_)
  cases a using Fin.cases <;> simp [Matrix.vecCons]

end Dime.Paid

/-! ## Matrix algebra -/
namespace Cost
variable [Fintype ι] {p q : K}

lemma dot {f g : X → ι → K} (h : Cost x f p) (h' : Cost x g q) :
    Cost x (fun y => f y ⬝ᵥ g y) (Fintype.card ι * (p * q)) := by
  classical
  suffices ∀ s : Finset ι, Cost x (fun y => ∑ a ∈ s, f y a * g y a) (s.card * (p * q)) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact const (by rw [Cart.size_zero])
  | @insert a s na ih =>
    simp only [Finset.sum_insert na, Finset.card_insert_of_notMem na,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm (_ * (p * q))]
    exact ((h.apply a).mul (h'.apply a)).add ih

variable [Finite μ] [Finite ν]

lemma mv {f : X → Matrix μ ι K} {g : X → ι → K}
    (h : Cost x f p) (h' : Cost x g q) :
    Cost x (fun y => f y *ᵥ g y) (2 * (Fintype.card ι * (p * q))) :=
  pi (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.nonneg h'.nonneg))
    fun a => (h.row a).dot h'

lemma mm {f : X → Matrix μ ι K} {g : X → Matrix ι ν K}
    (h : Cost x f p) (h' : Cost x g q) :
    Cost x (fun y => f y * g y) (2 * (2 * (Fintype.card ι * (p * (2 * (2 * q)))))) :=
  matrix (by have := h.nonneg; have := h'.nonneg; positivity)
    fun a d => (h.row a).dot (h'.transpose.row d)

end Cost

namespace Dime.Paid
variable [Finite μ] [Finite ν]

-- Rules specialized to small dimension.

omit [GenericTheory] [ArcTheory] in
private lemma small (s : decide (n ≤ 10) = true) :
    (Fintype.card (Fin n) : K) ≤ 10 := by
  rw [Fintype.card_fin]
  exact_mod_cast of_decide_eq_true s

@[dime_rule] lemma dot {f : X → Fin n → K} {g : X → Fin n → K}
    (h : Paid b x f i) (h' : Paid b x g j) (s : decide (n ≤ 10) = true) :
    Paid b x (fun y => f y ⬝ᵥ g y) (i + j + 3) := by
  refine (h.cost.dot h'.cost).mono ?_
  rw [b.add, b.add, show b.tick 3 = 1000 from (b.decade 3).trans (by norm_num)]
  karith [small s * mul_pos (b.pos i) (b.pos j), b.pos i * b.pos j]

@[dime_rule] lemma mv {f : X → Matrix μ (Fin n) K} {g : X → Fin n → K}
    (h : Paid b x f i) (h' : Paid b x g j) (s : decide (n ≤ 10) = true) :
    Paid b x (fun y => f y *ᵥ g y) (i + j + 3) := by
  refine (h.cost.mv h'.cost).mono ?_
  rw [b.add, b.add, show b.tick 3 = 1000 from (b.decade 3).trans (by norm_num)]
  karith [small s * mul_pos (b.pos i) (b.pos j), b.pos i * b.pos j]

@[dime_rule] lemma mm {f : X → Matrix μ (Fin n) K} {g : X → Matrix (Fin n) ν K}
    (h : Paid b x f i) (h' : Paid b x g j) (s : decide (n ≤ 10) = true) :
    Paid b x (fun y => f y * g y) (i + j + 3) := by
  refine (h.cost.mm h'.cost).mono ?_
  rw [b.add, b.add, show b.tick 3 = 1000 from (b.decade 3).trans (by norm_num)]
  karith [small s * mul_pos (b.pos i) (b.pos j), b.pos i * b.pos j]

def spread (i j k l : Grade) := (i + l + 3).both (i.both k + j + 3)

@[dime_rule diff] lemma dotDiff {f f' : X → Fin n → K} {g g' : X → Fin n → K}
    (h : Paid b x (fun y => f y - f' y) i)
    (h' : Paid b x (fun y => g y - g' y) j)
    (f₀ : Paid b x f' k) (g₀ : Paid b x g' l) (s : decide (n ≤ 10) = true) :
    Paid b x (fun y => f y ⬝ᵥ g y - f' y ⬝ᵥ g' y) (spread i j k l) := by
  refine ((h.dot g₀ s).add ((h.first f₀).dot h' s)).congr ?_
  exact Filter.Eventually.of_forall fun _ => by beta_reduce; rw [sub_dotProduct, dotProduct_sub]; abel

@[dime_rule diff] lemma mvDiff {f f' : X → Matrix μ (Fin n) K} {g g' : X → Fin n → K}
    (h : Paid b x (fun y => f y - f' y) i)
    (h' : Paid b x (fun y => g y - g' y) j)
    (f₀ : Paid b x f' k) (g₀ : Paid b x g' l) (s : decide (n ≤ 10) = true) :
    Paid b x (fun y => f y *ᵥ g y - f' y *ᵥ g' y) (spread i j k l) := by
  refine ((h.mv g₀ s).add ((h.first f₀).mv h' s)).congr ?_
  exact Filter.Eventually.of_forall fun _ => by
    beta_reduce; rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel

@[dime_rule diff] lemma mmDiff {f f' : X → Matrix μ (Fin n) K} {g g' : X → Matrix (Fin n) ν K}
    (h : Paid b x (fun y => f y - f' y) i)
    (h' : Paid b x (fun y => g y - g' y) j)
    (f₀ : Paid b x f' k) (g₀ : Paid b x g' l) (s : decide (n ≤ 10) = true) :
    Paid b x (fun y => f y * g y - f' y * g' y) (spread i j k l) := by
  refine ((h.mm g₀ s).add ((h.first f₀).mm h' s)).congr ?_
  exact Filter.Eventually.of_forall fun _ => by beta_reduce; rw [Matrix.sub_mul, Matrix.mul_sub]; abel

end Dime.Paid
end

/-! ## Square roots -/

lemma Cost.sqrt [GenericTheory] [ArcTheory] [ElemTheory] {p q : K} {f : X → K}
    (h : Cost x f p) (hp : 0 < f x) (qp : 0 < q) (l : q ≤ K.sqrt (f x)) :
    Cost x (fun y => K.sqrt (f y)) (p * q⁻¹) := by
  obtain ⟨w, hw⟩ := exists_low hp.ne'
  have sh : HolAt K.sqrt (f x) := ⟨w, hol_sqrt hw⟩
  have pos := K.sqrt_pos.mpr hp
  refine ⟨sh.comp h.hol, fun v hv => ?_⟩
  rw [((h.hol.hasDifZ v).sqrt hp).difZ]
  simp only [Cart.size_k, abs_of_pos pos, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)]
  calc
    _ ≤ K.sqrt (f x) + |difZ f x v| / K.sqrt (f x) := by
      gcongr
      karith [pos]
    _ = (size (f x) + size (difZ f x v)) / K.sqrt (f x) := by
      rw [Cart.size_k, Cart.size_k, abs_of_pos hp]
      field_simp
      karith [K.sq_sqrt hp.le]
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      have := h.nonneg
      gcongr
      exact h.sum v hv

namespace Dime

def Zed.half (a : Zed) : Zed := ⟨Nat.div (Nat.add a.p a.q) 2, a.q⟩

omit [Zoom] in
lemma Zed.half_bound (a : Zed) : a.half.val * 2 ≤ a.val := by
  change ((↑((a.p + a.q) / 2) : Int) - ↑a.q) * 2 ≤ _
  unfold val
  omega

/-- Half exponents, rounded down. -/
def Grade.half (i : Grade) := i.map Zed.half

@[dime_rule] lemma Below.sqrt {a : K} (h : Below b a j) :
    Below b (K.sqrt a) j.half := by
  have s : (b.tick j.half) ^ 2 ≤ a := by
    rw [← b.times]
    refine (b.fits ?_).trans h
    simp [Grade.fits, Grade.times, Grade.half, Grade.map, Zed.val_mul, Zed.half_bound]
  rw [← K.sq_sqrt h.pos.le] at s
  exact le_of_sq_le_sq s (K.sqrt_nonneg _)

section
variable [GenericTheory] [ArcTheory] [ElemTheory] {f g : X → K}

@[dime_rule] lemma Paid.sqrt (h : Paid b x f i) (d : Below b (f x) j) :
    Paid b x (fun y => K.sqrt (f y)) (i + -j.half) := by
  rw [Paid, b.add, b.neg]
  exact h.cost.sqrt d.pos (b.pos _) d.sqrt

@[dime_rule diff] lemma Paid.sqrtDiff (h : Paid b x (fun y => f y - g y) i)
    (hg : Paid b x g j) (d : Below b (f x) k) (d' : Below b (g x) l) :
    Paid b x (fun y => K.sqrt (f y) - K.sqrt (g y))
      (i + ((i.both j + -k.half).both (j + -l.half) + -l.half + -l.half)) := by
  have hf := h.first hg
  have ds : Below b (K.sqrt (f x) + K.sqrt (g x)) l.half :=
    d'.sqrt.map (le_add_of_nonneg_left (K.sqrt_nonneg _))
  refine (h.mul (((hf.sqrt d).add (hg.sqrt d')).inv ds.under)).congr ?_
  filter_upwards [germ_pos hf.cost.hol d.pos, germ_pos hg.cost.hol d'.pos] with y hy hy'
  have ne := (add_pos (K.sqrt_pos.mpr hy) (K.sqrt_pos.mpr hy')).ne'
  field_simp
  karith [K.sq_sqrt hy.le, K.sq_sqrt hy'.le]

end
end Dime

/-! ## Trigonometric functions -/
section
variable [GenericTheory] [ArcTheory] [ElemTheory] {f g : X → K} {p : K}

lemma Cost.sin (h : Cost x f p) : Cost x (fun y => K.sin (f y)) p := by
  have hh : HolAt K.sin (f x) := ⟨_, hol_sin _⟩
  refine ⟨hh.comp h.hol, fun v hv => ?_⟩
  rw [(h.hol.hasDifZ v).sin.difZ]
  apply le_trans _ (h.sum v hv)
  simp only [Cart.size_k, abs_mul]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) (K.abs_cos_le_one _))
  simpa using K.abs_sin_sub_sin_le (f x) 0

lemma Cost.cos_sub_one (h : Cost x f p) :
    Cost x (fun y => K.cos (f y) - 1) p := by
  have hh : HolAt K.cos (f x) := ⟨_, hol_cos _⟩
  refine ⟨(hh.comp h.hol).sub (HolAt.const _), fun v hv => ?_⟩
  rw [((h.hol.hasDifZ v).cos.sub (HasDifZ.const 1)).difZ, sub_zero]
  apply le_trans _ (h.sum v hv)
  simp only [Cart.size_k, abs_mul, abs_neg]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) (K.abs_sin_le_one _))
  simpa using K.abs_cos_sub_cos_le (f x) 0

lemma Cost.cos_quad (h : Cost x f p) :
    Cost x (fun y => K.cos (f y) - 1) (p ^ 2) := by
  have t : Cost x (fun y => K.sin (f y / 2)) (p / 2) := by
    simp only [div_eq_mul_inv]
    exact (h.mul (.const (by rw [Cart.size_k]; norm_num))).sin
  have hh := ((t.pow 2).add (t.pow 2)).neg
  refine (hh.mono (b := p ^ 2) ?_).congr (Filter.Eventually.of_forall fun y => ?_)
  · karith [sq_nonneg p]
  have e := K.cos_add (f y / 2) (f y / 2)
  rw [add_halves] at e
  beta_reduce
  karith [e, K.sin_sq_add_cos_sq (f y / 2)]

namespace Dime.Paid

@[dime_rule] lemma sin (h : Paid b x f i) :
    Paid b x (fun y => K.sin (f y)) i := h.cost.sin

lemma cos_sub_one (h : Paid b x f i) :
    Paid b x (fun y => K.cos (f y) - 1) i := h.cost.cos_sub_one

@[dime_rule] lemma cos (h : Paid b x f i) :
    Paid b x (fun y => K.cos (f y)) (i.both 0) :=
  h.cos_sub_one.first (one b x)

@[dime_rule diff] lemma sinDiff (h : Paid b x (fun y => f y - g y) i)
    (hg : Paid b x g j) :
    Paid b x (fun y => K.sin (f y) - K.sin (g y))
      ((i + j.both 0).both (i + j)) := by
  refine ((h.sin.mul hg.cos).add (h.cos_sub_one.mul hg.sin)).congr ?_
  refine Filter.Eventually.of_forall fun y => ?_
  beta_reduce
  have e := K.sin_add (f y - g y) (g y)
  rw [sub_add_cancel] at e
  karith [e]

@[dime_rule diff] lemma cosDiff (h : Paid b x (fun y => f y - g y) i)
    (hg : Paid b x g j) :
    Paid b x (fun y => K.cos (f y) - K.cos (g y))
      ((i + j.both 0).both (i + j)) := by
  refine ((h.cos_sub_one.mul hg.cos).sub (h.sin.mul hg.sin)).congr ?_
  refine Filter.Eventually.of_forall fun y => ?_
  beta_reduce
  have e := K.cos_add (f y - g y) (g y)
  rw [sub_add_cancel] at e
  karith [e]

end Dime.Paid
end

/-! ## Derivative and composition -/
section
variable [GenericTheory] [ArcTheory] {p q : K} {f : X → Y} {g : Y → Z}

lemma Cost.dif_le (h : Cost x f p) (v : X) :
    size (difZ f x v) ≤ p * size v := by
  by_cases hv : v = 0
  · subst v
    have h0 : difZ f x 0 = 0 := map_zero h.hol.difZLinear
    rw [h0, Cart.size_zero, Cart.size_zero, mul_zero]
  have pos := size_pos.mpr hv
  have k : size ((size v)⁻¹ • v) ≤ 1 := by
    rw [Cart.size_smul, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  have d := h.dif _ k
  rw [h.hol.difZ_dir_smul, Cart.size_smul, abs_of_pos (inv_pos.mpr pos)] at d
  rwa [inv_mul_le_iff₀ pos, mul_comm] at d

lemma Cost.comp' (h : Cost (f x) g p) (hf : HolAt f x)
    (d : ∀ v, size v ≤ 1 → size (difZ f x v) ≤ q) :
    Cost x (fun y => g (f y)) (p + p * q) := by
  refine ⟨h.hol.comp hf, fun v hv => ?_⟩
  rw [h.hol.difZ_comp hf]
  exact add_le_add h.val ((h.dif_le _).trans (mul_le_mul_of_nonneg_left (d v hv) h.nonneg))

lemma Cost.comp (h : Cost (f x) g p) (hf : Cost x f q) :
    Cost x (fun y => g (f y)) (p + p * q) :=
  h.comp' hf.hol hf.dif

namespace Dime.Paid

@[dime_rule] lemma dif (z : Z) {v : X} (h : Paid b x f i)
    (hv : Paid b (0 : K) (fun _ => v) j) :
    Paid b z (fun _ => difZ f x v) (i + j) := by
  apply Cost.const
  rw [b.add]
  exact (h.cost.dif_le _).trans (mul_le_mul_of_nonneg_left hv.cost.val h.cost.nonneg)

omit [ArcTheory] in
@[dime_rule] lemma size {v : X} (z : Z)
    (hv : Paid b (0 : K) (fun _ => v) i) :
    Paid b z (fun _ => Cart.size v) i := by
  apply Cost.const
  rw [Cart.size_k, abs_of_nonneg (Cart.size_nonneg _)]
  exact hv.cost.val

omit [ArcTheory] in
@[dime_rule] lemma abs {v : K} (z : Z)
    (hv : Paid b (0 : K) (fun _ => v) i) :
    Paid b z (fun _ => |v|) i := by rw [← Cart.size_k]; exact size z hv

end Dime.Paid
end

/-! ## Examples -/

section
variable [GenericTheory] [ArcTheory] [ElemTheory]
variable (b)
include b

example (r : K) (h : b.tick ⟨0, 0, -1, 0, -10⟩ = r) :
    |r * (1 / r)^2 + 97 * r| ≤ 1e3 / r := by
  dime b [h]

example (f g : X → K)
    (h : Cost x (fun y => f y - g y) 1e-30) (k : Cost x g 10)
    (lf : 1 ≤ f x) (lg : 1 ≤ g x) :
    Cost x (fun y => K.sqrt (f y) - K.sqrt (g y)) 1e-10 := by
  dime b [h, k, lf, lg]

example (f g : X → Matrix (Fin 2) (Fin 2) K)
    (h : Cost x (fun y => f y - g y) 1e-20) (k : Cost x g 10) :
    Cost x (fun y => f y 0 1 - g y 0 1) 1e-19 ∧
    Cost x (fun y => (f y)ᵀ * f y - (g y)ᵀ * g y) 1e-10 := by
  dime b [h, k]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
