module

public import OAI.NumberTheory.Langlands.LMS.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bounded valuations on an array presentation

Here we describe restrictions of an LMS to any collection of arrays, each
given by a row. Along with these choose the allowable symmetries, block
sums, and tensor products among them. We require that there be at least
one tensor product for each pair. We do *not* require this presentation to
be a groupoid, etc.: this allows proving our result for any particular
choice of symmetries and operations, such as those of SP's arrays within
an LMS. We define the corresponding simultaneous valuations and show that
they form a compact convex set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge

open Filter Topology

universe u w
variable {C : Ac.{u}} [Tensor C] [Rows C]

/-- Presentation by rows, with selected symmetries, block sums and tensor products. -/
structure Arrays (C : Ac.{u}) [Tensor C] [Rows C] where
  ι : Type w
  nonempty : Nonempty ι
  row : ι → Row C
  sym {i j : ι} (e : (row i).Iso (row j)) : Prop
  sum {i j k : ι} (h : (row i).Same (row j)) (e : h.sum.Iso (row k)) : Prop
  mul {i j k : ι} (e : (row i * row j).Iso (row k)) : Prop
  products (i j : ι) : ∃ (k : ι) (e : (row i * row j).Iso (row k)), mul e

variable {S : LMS C} {A B D : Row C}

/-- Scalar bounded point. -/
structure BPt (S : LMS C) (A : Row C) where
  val : S A
  bd : IsScalarBound 0 val

namespace BPt

def origin (S : LMS C) (A : Row C) : BPt S A := ⟨0, .refl _⟩

def tr (x : BPt S A) (t : ℝ) : BPt S A :=
  ⟨shift x.val t, x.bd.shift t⟩

def meet (x y : BPt S A) : BPt S A :=
  ⟨x.val ⊓ y.val, x.bd.inf y.bd⟩

def join (x y : BPt S A) : BPt S A :=
  ⟨x.val ⊔ y.val, x.bd.sup y.bd⟩

def act (x : BPt S A) (e : A.Iso B) : BPt S B where
  val := S.act e x.val
  bd := by
    obtain ⟨t, l, r⟩ := x.bd
    exact ⟨t, by simpa [S.act_shift] using S.act_mono e l,
      by simpa [S.act_shift] using S.act_mono e r⟩

def sum (x : BPt S A) (y : BPt S B) (h : A.Same B) : BPt S h.sum where
  val := S.sum h x.val y.val
  bd := by
    obtain ⟨t, l, r⟩ := x.bd
    obtain ⟨u, l', r'⟩ := y.bd
    refine ⟨max t u, ?_, ?_⟩
    · simpa [S.sum_shift] using S.sum_mono h
        ((shift_mono_right _ (neg_le_neg (le_max_left t u))).trans l)
        ((shift_mono_right _ (neg_le_neg (le_max_right t u))).trans l')
    · simpa [S.sum_shift] using S.sum_mono h
        (r.trans (shift_mono_right _ (le_max_left t u)))
        (r'.trans (shift_mono_right _ (le_max_right t u)))

def mul (x : BPt S A) (y : BPt S B) : BPt S (A * B) where
  val := S.mul x.val y.val
  bd := by
    obtain ⟨t, l, r⟩ := x.bd
    obtain ⟨u, l', r'⟩ := y.bd
    have lo := S.mul_mono l l'
    have hi := S.mul_mono r r'
    rw [S.mul_shift, S.shift_mul, S.mul_zero_zero, shift_shift] at lo hi
    exact .of_le lo hi

end BPt

namespace Arrays

variable (R : Arrays C) (S : LMS C)

abbrev Pt (i : R.ι) := BPt S (R.row i)

/-- Coordinates for studying valuations on bounded lattices. -/
abbrev Col := Σ i, R.Pt S i

/-- Conditions on a valuation (cf. SP, "Evaluation of local lengths").
Block averaging is written here with row dimension weights. In particular for
arrays on the same register this averages by number of copies, as in SP. -/
structure IsVal (v : R.Col S → ℝ) : Prop where
  mono {i} (x y : R.Pt S i) : x.val ≤ y.val → v ⟨i, x⟩ ≤ v ⟨i, y⟩
  lattice {i} (x y : R.Pt S i) :
    v ⟨i, x.join y⟩ + v ⟨i, x.meet y⟩ = v ⟨i, x⟩ + v ⟨i, y⟩
  origin (i) : v ⟨i, BPt.origin ..⟩ = 0
  tr {i} (x : R.Pt S i) (t : ℝ) : v ⟨i, x.tr t⟩ = v ⟨i, x⟩ + t
  sym {i j} (e : (R.row i).Iso (R.row j)) (x : R.Pt S i) :
    R.sym e → v ⟨j, x.act e⟩ = v ⟨i, x⟩
  sum {i j k} (h : (R.row i).Same (R.row j)) (e : h.sum.Iso (R.row k))
    (x : R.Pt S i) (y : R.Pt S j) :
    R.sum h e → h.sum.dim * v ⟨k, (x.sum y h).act e⟩ =
      (R.row i).dim * v ⟨i, x⟩ + (R.row j).dim * v ⟨j, y⟩
  mul {i j k} (e : (R.row i * R.row j).Iso (R.row k))
    (x : R.Pt S i) (y : R.Pt S j) :
    R.mul e → v ⟨k, (x.mul y).act e⟩ = v ⟨i, x⟩ + v ⟨j, y⟩

def vals : Set (R.Col S → ℝ) := {v | R.IsVal S v}

lemma convex_vals : Convex ℝ (R.vals S) := by
  intro v hv w hw a b ha hb hab
  change IsVal .. at hv hw
  constructor
  · intro i x y hy
    exact add_le_add (mul_le_mul_of_nonneg_left (hv.mono x y hy) ha)
      (mul_le_mul_of_nonneg_left (hw.mono x y hy) hb)
  · intro i x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hv.lattice x y + b * hw.lattice x y
  · intro i
    simp [hv.origin, hw.origin]
  · intro i x t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.tr, hw.tr]
    linear_combination t * hab
  · intro i j e x he
    simp [hv.sym e x he, hw.sym e x he]
  · intro i j k h e x y he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hv.sum h e x y he + b * hw.sum h e x y he
  · intro i j k e x y he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.mul e x y he, hw.mul e x y he]
    ring

lemma closed_vals : IsClosed (R.vals S) := by
  refine isClosed_iff_frequently.mpr fun v hv => ?_
  have c (i) : Tendsto (fun w => w i) (𝓝 v) (𝓝 (v i)) :=
    (continuous_apply i).continuousAt
  change ∃ᶠ w in 𝓝 v, R.IsVal S w at hv
  constructor
  · intro i x y hy
    exact le_of_tendsto_of_tendsto_of_frequently (c _) (c _) (hv.mono fun _ h => h.mono x y hy)
  · intro i x y
    exact tendsto_nhds_unique_of_frequently_eq ((c _).add (c _)) ((c _).add (c _))
      (hv.mono fun _ h => h.lattice x y)
  · intro i
    exact tendsto_nhds_unique_of_frequently_eq (c _) tendsto_const_nhds
      (hv.mono fun _ h => h.origin i)
  · intro i x t
    exact tendsto_nhds_unique_of_frequently_eq (c _) ((c _).add tendsto_const_nhds)
      (hv.mono fun _ h => h.tr x t)
  · intro i j e x he
    exact tendsto_nhds_unique_of_frequently_eq (c _) (c _) (hv.mono fun _ h => h.sym e x he)
  · intro i j k hh e x y he
    exact tendsto_nhds_unique_of_frequently_eq ((c _).const_mul _)
      (((c _).const_mul _).add ((c _).const_mul _))
      (hv.mono fun _ h => h.sum hh e x y he)
  · intro i j k e x y he
    exact tendsto_nhds_unique_of_frequently_eq (c _) ((c _).add (c _))
      (hv.mono fun _ h => h.mul e x y he)

lemma compact_vals : IsCompact (R.vals S) := by
  have bd : ∀ c, ∃ t : ℝ, ∀ v ∈ R.vals S, -t ≤ v c ∧ v c ≤ t := by
    rintro ⟨i, x⟩
    obtain ⟨t, l, r⟩ := x.bd
    refine ⟨t, fun v hv => ?_⟩
    change IsVal .. at hv
    constructor
    · simpa [hv.tr, hv.origin] using hv.mono ((BPt.origin ..).tr (-t)) x l
    · simpa [hv.tr, hv.origin] using hv.mono x ((BPt.origin ..).tr t) r
  choose t ht using bd
  have sub : R.vals S ⊆ Set.Icc (-t) t :=
    fun v hv => ⟨fun c => (ht c v hv).1, fun c => (ht c v hv).2⟩
  exact isCompact_Icc.of_isClosed_subset (R.closed_vals S) sub

/-- Original valuation. -/
def rank : R.vals S := ⟨fun c => rk c.2.val, {
  mono := fun _ _ h => rk_mono h
  lattice := fun _ _ => rk_sup_add_rk_inf ..
  origin := fun _ => S.rk_zero _
  tr := fun x t => by simpa [BPt.tr] using rk_shift x.val t
  sym := fun e x _ => S.rk_act e x.val
  sum := fun h e x y _ => by simpa [BPt.sum, BPt.act] using S.rk_sum h x.val y.val
  mul := fun e x y _ => by simpa [BPt.mul, BPt.act] using S.rk_mul x.val y.val
}⟩

end Arrays

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge
