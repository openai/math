module

public import OAI.NumberTheory.Langlands.ProtoAdd.ProtoDefs
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Data.Finsupp.Order
public import OAI.NumberTheory.Langlands.AR.Stationary
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.ProtoAdd.Determinant

/-! # Regularity and shift action, windows on a degree proto-system -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

variable {I : Type} {n : I → ℝ}

def weight (n : I → ℝ) : (I →₀ ℝ) →+ ℝ :=
  Finsupp.liftAddHom (fun v => AddMonoidHom.mulLeft (n v))

lemma weight_sum (n : I → ℝ) (p : I →₀ ℝ) : weight n p = ∑ v ∈ p.support, n v * p v :=
  rfl

lemma weight_strict (pos : ∀ v, 0 < n v) : StrictMono (weight n) := by
  intro p q lt
  rw [← sub_pos, ← map_sub, weight_sum]
  have hp := sub_pos.mpr lt
  exact Finset.sum_pos (fun v h => mul_pos (pos v)
    (lt_of_le_of_ne (hp.le v) (Ne.symm (Finsupp.mem_support_iff.mp h))))
    (Finsupp.support_nonempty_iff.mpr hp.ne')

lemma weight_single (n : I → ℝ) (v : I) (t : ℝ) :
    weight n (Finsupp.single v t) = n v * t := by simp [weight]

open Filter Topology

variable {G : Ac.{0}} [Abel G] [Measured G]

structure Regular (P : ProtoAdd G) : Prop where
  bdd {X} (x : P.Sym X) : ∃ c : ℝ, ∀ U, P.d x U ≤ c
  usc {X} (x : P.Sym X) (U : Sb X) (r : ℝ) : P.d x U < r → ∀ᶠ V in 𝓝 U, P.d x V < r

/-- Shift action on symbols. `sort` is our hypothesis to handle
coprime shifts: two shifts sort to min/max, giving the same sum of degrees,
even in direct sums with fixed context. -/
structure Stamp (n : I → ℝ) (P : ProtoAdd G) where
  t {X} : P.Sym X → (I →₀ ℝ) → P.Sym X
  zero {X} (x : P.Sym X) : t x 0 = x
  add {X} (x : P.Sym X) a b : t (t x a) b = t x (a + b)
  plus {X Y} (x : P.Sym X) (y : P.Sym Y) a : t (P.plus x y) a = P.plus (t x a) (t y a)
  d {X} (x : P.Sym X) a U : P.d (t x a) U = P.d x U + (weight n a * rk U : ℝ)
  grows {X} (x : P.Sym X) {a b} : a ≤ b → P.Intg (t x a) (t x b) (aid _)
  sort {X Y} (x : P.Sym X) (y : P.Sym Y) a b U :
    P.d (P.plus x (t y a)) U + P.d (P.plus x (t y b)) U =
      P.d (P.plus x (t y (a ⊓ b))) U + P.d (P.plus x (t y (a ⊔ b))) U

namespace Stamp
variable {P : ProtoAdd G} (S : Stamp n P)
variable {X Y : G} {x : P.Sym X} {y : P.Sym Y} {f : Mor X Y}

lemma intg_iff (a : I →₀ ℝ) : P.Intg (S.t x a) (S.t y a) f ↔ P.Intg x y f := by
  unfold ProtoAdd.Intg
  rw [← S.plus, S.d, S.d, Mor.rk_graph, Sb.rk_eq, Length.sb_top,
    (EReal.addLECancellable_coe _).add_le_add_iff_right]

lemma meet {a b : I →₀ ℝ} (ha : P.Intg x (S.t y a) f) (hb : P.Intg x (S.t y b) f) :
    P.Intg x (S.t y (a ⊓ b)) f := by
  rw [ProtoAdd.Intg, ← (P.cancellable _ (P.d_top_ne_bot x)).add_le_add_iff_right]
  exact le_trans (add_le_add ha hb) ((S.sort ..).trans_le (add_le_add le_rfl (P.d_graph_le ..)))

end Stamp

lemma weight_sort (n : I → ℝ) (a b : I →₀ ℝ) :
    weight n a + weight n b = weight n (a ⊓ b) + weight n (a ⊔ b) := by
  rw [← map_add, ← map_add, inf_add_sup]

/-! ## Blueprint: row/window symbols in a proto-system -/

variable {R : AR n}

/-- Symbols for every row and window modification.
`vary`: variation of any cut degree in a direct sum is through
intersection with a fixed window subobject. It's the key to
getting actual **full** window lattices: all symbols between
the two window endpoints belong to the window (`Plan.full`).
-/
structure Plan (S : R.Stationary) {P : ProtoAdd R.G} (A : Stamp n P) where
  core (X) : P.Sym (R.gen X)
  draw (v) {X} {a b} : Sb (R.win v X a b) → P.Sym (R.gen X)
  arrow {X Y} (f : Mor X Y) : P.Intg (core X) (core Y) (R.gen.map f)
  d_core (X U) : P.d (core X) U = R.d X U
  draw_bot (v X a b) : draw v (⊥ : Sb (R.win v X a b)) = A.t (core X) (Finsupp.single v a)
  draw_top (v X) {a b} : a ≤ b →
    draw v (⊤ : Sb (R.win v X a b)) = A.t (core X) (Finsupp.single v b)
  move (v t) {X a b} (z : Sb (R.win v X a b)) :
    draw v ((S.clock v X).move t z) = A.t (draw v z) (Finsupp.single v t)
  push (v) {X Y} (f : Mor X Y) {a b} (z : Sb (R.win v X a b)) w :
    P.Intg (draw v z) (draw v w) (R.gen.map f) ↔ (((R.win v).map f).seg a b).push z ≤ w
  change (v) {X a b c d} (h : a ≤ c) (k : b ≤ d) (z w) :
    P.Intg (draw v z) (draw v w) (aid _) ↔ ((R.win v X).ch a b c d).push z ≤ w
  d_draw (v) {X a b} (z : Sb (R.win v X a b)) U :
    P.d (draw v z) U = R.d X U + (n v * (a * rk U + rk (z ⊓ R.sp v U a b)) : ℝ)
  vary (v) {X Y} (a b) (y : P.Sym Y) U :
    ∃ w, ∀ z : Sb (R.win v X a b),
      P.d (P.plus (draw v z) y) U =
      P.d (P.plus (draw v (⊥ : Sb (R.win v X a b))) y) U + (n v * rk (z ⊓ w) : ℝ)

namespace Plan
variable {S : R.Stationary} {P : ProtoAdd R.G} {A : Stamp n P} (L : Plan S A)
variable (v : I) {X : R.C} {a b : ℝ}

lemma aid_draw (z w : Sb (R.win v X a b)) :
    P.Intg (L.draw v z) (L.draw v w) (aid _) ↔ z ≤ w := by
  rw [← R.gen.map_aid, L.push, (R.win v).map_aid]
  change ((aid _).push z ≤ w) ↔ _
  rw [Mor.aid_push]

lemma volume (z : Sb (R.win v X a b)) :
    P.d (L.draw v z) ⊤ =
    P.d (L.draw v (⊥ : Sb (R.win v X a b))) ⊤ + (n v * rk z : ℝ) := by
  rw [L.d_draw, L.d_draw, R.sp_top, inf_top_eq, inf_top_eq, mul_add, EReal.coe_add]
  simp [add_assoc]

lemma full {y : P.Sym (R.gen X)}
    (l : P.Intg (L.draw v (⊥ : Sb (R.win v X a b))) y (aid _))
    (r : P.Intg y (L.draw v (⊤ : Sb (R.win v X a b))) (aid _)) :
    ∃ z : Sb (R.win v X a b), P.Respects (L.draw v z) y (.refl _) := by
  let F := (aid (R.gen X)).graph
  obtain ⟨w,h⟩ := L.vary v a b y F
  have swap (s) : P.d (P.plus s y) F = P.d (P.plus y s) F := by
    have g : (bip.swap (R.gen X) (R.gen X)).hom.push F = F :=
      ProtoAdd.swap_graph (.refl _)
    rw [← P.d_swap, g]
  have mid := h w
  have top := h ⊤
  rw [inf_idem] at mid
  rw [top_inf_eq, ← mid, swap, r.graph] at top
  refine ⟨w, ?_, ?_⟩
  · change _ ≤ P.d _ F
    rw [mid, l.graph, L.volume]
  · change _ ≤ P.d _ F
    rw [← swap, ← top]

end Plan
end OAI.NumberTheory.Langlands.AddEnv
