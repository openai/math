module

public import OAI.NumberTheory.BSD.C06.Poly.Tests
public import OAI.NumberTheory.BSD.C13.Frame.Defs
import OAI.NumberTheory.BSD.AG.FMat.PDLift
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C13.Frame.Good
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.NumberTheory.BSD.C13.CashRat

@[expose] public section
noncomputable section
set_option maxSynthPendingDepth 2
namespace OAI.NumberTheory.BSD.C13.Conserve

open EP Filter Topology
open scoped CashRat ComplexOrder

section

private theorem linear {a b : ℝ} (h : ∀ t : ℚ, a + t*b ≤ 0) : b = 0 := by
  by_contra hb
  rcases lt_or_gt_of_ne hb with hb|hb
  · obtain ⟨t, ht⟩ := exists_rat_lt (-a/b)
    cash only [hb, ht, h t]
  · obtain ⟨t, ht⟩ := exists_rat_gt (-a/b)
    cash only [hb, ht, h t]

theorem radical {X Y : Op} {p : Poly} {W : Width}
    (h : ∀ t : ℚ, ((Y + (t:ℝ) • X)^2 • p) W ≤ 0)
    (hz : (X^2 • p) W = 0) :
    ((X * Y) • p) W = 0 := by
  have g : 2 * ((X * Y) • p) W = 0 := by
    apply linear (a := (Y^2 • p) W)
    intro t
    specialize h t
    rw [pow_two, add_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_comm Y X,
      ← pow_two, ← pow_two] at h
    simp only [add_smul, smul_assoc, Poly.add_apply, Poly.smul_apply, hz] at h
    cash only [h]
  cash only [g]

/-- Pointwise convergence on a locus. -/
def Conv (S : Width → Prop) (P : ℕ → Poly) (p : Poly) : Prop :=
  ∀ W, S W → Tendsto (fun n => P n W) atTop (𝓝 (p W))

/-- A locus closed under a square step. -/
def Steps (S : Width → Prop) (x : MarkRow) : Prop :=
  SqRow x ∧ ∀ W, S W → S (W + FMat.outer x)

variable {S : Width → Prop} {x y : MarkRow} {P : ℕ → Poly} {p : Poly}

theorem Conv.u_step (h : Conv S P p) (hx : Steps S x) :
    Conv S (fun n => u x • P n) (u x • p) := by
  intro W hW
  rw [u_eq hx.1]
  simp only [sub_smul, one_smul, Poly.sub_apply, shift_apply, add_comm _ W]
  exact (h _ (hx.2 _ hW)).sub (h _ hW)

theorem Conv.e_step (h : Conv S P p)
    (hx : Steps S x) (hy : Steps S y) (hxy : Steps S (x+y)) :
    Conv S (fun n => e x y • P n) (e x y • p) := by
  intro W hW
  rw [e, crossW, map_sub, map_sub]
  simp only [neg_smul, sub_smul, Poly.neg_apply, Poly.sub_apply]
  exact (((h.u_step hxy W hW).sub (h.u_step hx W hW)).sub (h.u_step hy W hW)).neg

/-- In a nonpositive square-affine polynomial, any zero on an open
locus propagates across square steps there. -/
theorem Steps.zero (hx : Steps S x)
    (hopen : ∀ W, S W → ∃ t : ℚ, t < 0 ∧ S (W + t • FMat.outer x))
    (hp : ∀ W, S W → p W ≤ 0) :
    Steps (fun W => S W ∧ p W = 0) x := by
  refine ⟨hx.1, fun W ⟨hW, h0⟩ => ⟨hx.2 _ hW, ?_⟩⟩
  obtain ⟨t, ht, htW⟩ := hopen W hW
  have h₁ := hp _ htW
  have e : t • FMat.outer x = (t : ℝ) • FMat.outer x := by rw [Rat.cast_smul_eq_qsmul]
  rw [e, p.affine hx.1, h0] at h₁
  cash only [h₁, ht, hp _ (hx.2 W hW)]

/-- Derivatives from behavior on rational rays. -/
theorem ray
    {W V : Width} (a b c : ℝ)
    (h : ∀ t : ℚ, p (W + t • V) = a + t*b + (t:ℝ)^2*c) :
    (D V • p) W = b ∧ ((D V)^2 • p) W = 2*c := by
  have h₁ : (fun t : ℝ => p (W + t • V)) = (fun t => a + t*b + t^2*c) := by
    apply Rat.denseRange_cast.equalizer
    · exact continuous_iff_continuousAt.mpr fun t => (Poly.hasDerivAt _ _ _ t).continuousAt
    · exact (continuous_const.add (continuous_id'.mul continuous_const)).add
        ((continuous_id'.pow 2).mul continuous_const)
    · funext t
      simp only [Function.comp_apply, Rat.cast_smul_eq_qsmul, h]
  have h₂ : (fun t : ℝ => (D V • p) (W + t • V)) = (fun t => b + t * (2*c)) := by
    funext t
    apply (Poly.hasDerivAt p W V t).unique
    rw [h₁]
    simp only [sq]
    have f := hasDerivAt_id' t
    exact (by ring : b+t*(2*c) = 1*b + (1*t+t*1)*c) ▸
      (((f.mul_const b).const_add a).add ((f.mul f).mul_const c))
  refine ⟨by simpa using congrFun h₂ 0, ?_⟩
  have j := Poly.hasDerivAt (D V • p) W V 0
  rw [h₂, zero_smul, add_zero, ← mul_smul, ← pow_two] at j
  apply j.unique
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (2*c)).const_add b

end

/-! ### Width bookkeeping -/

variable {J M U : Scope} {A B T : Width}

/-- Marker width in the open tail with threshold `T`. -/
structure Marker (M : Scope) (T A : Width) : Prop where
  good : GoodWidthIn M A
  pd : (A - T).PD M

/-- Purely mixed width. -/
structure Off (M U : Scope) (B : Width) : Prop where
  good : GoodWidthIn (M ∪ U) B
  mm : BSD.Split.block M B = 0
  uu : BSD.Split.block U B = 0

lemma Off.neg (h : Off M U B) : Off M U (-B) where
  good := h.good.neg
  mm := by rw [map_neg, h.mm, neg_zero]
  uu := by rw [map_neg, h.uu, neg_zero]

lemma Off.add (ha : Off M U A) (hb : Off M U B) : Off M U (A+B) where
  good := ha.good.add hb.good
  mm := by rw [map_add, ha.mm, hb.mm, add_zero]
  uu := by rw [map_add, ha.uu, hb.uu, add_zero]

lemma Off.smul (h : Off M U B) (d : AllDiv (M ∪ U)) (r : ℚ) : Off M U (r • B) where
  good := h.good.qsmul d r
  mm := by rw [map_smul, h.mm, smul_zero]
  uu := by rw [map_smul, h.uu, smul_zero]

variable {x y : MarkRow}

lemma Off.crossW (d : Disjoint M U)
    (hx : GoodRowIn M .E x) (hy : GoodRowIn U .E y) :
    Off M U (crossW x y) where
  good := (hx.mono Finset.subset_union_left).crossW (hy.mono Finset.subset_union_right)
  mm := by rw [BSD.Split.block_crossW, BSD.Split.rowBlock_zero hy.2 d, crossW_zero_right]
  uu := by rw [BSD.Split.block_crossW, BSD.Split.rowBlock_zero hx.2 d.symm, crossW_zero_left]

lemma marker_steps (hx : GoodRowIn M .E x) : Steps (Marker M T) x := by
  refine ⟨hx.1.toRealRow.sqRow, fun W h => ⟨h.good.add hx.outer, ?_⟩⟩
  rw [← sub_add_eq_add_sub]
  exact h.pd.add_psd hx.outer.2 (FMat.PSD.outer x)

lemma Marker.back (h : Marker M T A) (hx : GoodRowIn M .E x) :
    ∃ t : ℚ, t < 0 ∧ Marker M T (A + t • FMat.outer x) := by
  have hp := h.pd.perturb hx.outer.2 (FMat.star_outer x)
  obtain ⟨l,r,⟨hl,hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨t,hlt,ht⟩ := exists_rat_btwn hl
  refine ⟨t, Rat.cast_lt_zero.mp ht, h.good.add (hx.smul_outer t), ?_⟩
  rw [← sub_add_eq_add_sub, ← Rat.cast_smul_eq_qsmul ℝ]
  exact hsub ⟨hlt,ht.trans hr⟩

/-! ### A fresh test of color E -/

variable {r t : Test}

structure Fresh (J : Scope) (t : Test) : Prop where
  disj : Disjoint J t.scope
  a : t.a.color = .E
  b : t.b.color = .E

/-- Width where both test axes have unit width. -/
def node (t : Test) := t.diag 1 1

namespace Fresh

lemma mono (h : Fresh J t) (s : M ⊆ J) : Fresh M t :=
  { h with disj := h.disj.mono_left s }

lemma goodA (h : Fresh J t) : GoodRowIn t.scope .E t.a.row :=
  .axis t.a_mem h.a t.div_a
lemma goodB (h : Fresh J t) : GoodRowIn t.scope .E t.b.row :=
  .axis t.b_mem h.b t.div_b

lemma uniform (h : Fresh J t) : Uniform t.scope .E := by
  refine ⟨fun i hi => ?_, t.allDiv⟩
  rcases t.mem_scope.mp hi with rfl|rfl
  · exact h.a
  · exact h.b

lemma good (h : Fresh J t) : GoodWidthIn t.scope (node t) := by
  rw [node, Test.diag, one_smul, one_smul]
  exact h.goodA.outer.add h.goodB.outer

lemma node_eq (h : Fresh J t) : node t = projW t.scope := by
  let S := BSD.Split.allM t.scope h.uniform
  change _ = projW S.m
  rw [← S.diag_one, BSD.Split.diag, show S.m = {t.a,t.b} from rfl]
  simp [node, Test.diag, t.ne]

lemma lift (h : Fresh M t) (hA : Marker M T A) :
    Marker (M ∪ t.scope) T (A + node t) where
  good := (hA.good.mono Finset.subset_union_left).add (h.good.mono Finset.subset_union_right)
  pd := by
    rw [← sub_add_eq_add_sub, h.node_eq]
    exact hA.pd.add_union .proj

lemma ok (h : Fresh J t) : OK {.E} J {t} :=
  ok_singleton.mpr ⟨h.disj, fun _ hi _ => h.uniform.1 hi⟩

/-- Independence of test width after both brackets. -/
lemma op (h : Fresh J t) (hx : GoodRow .E x) (hy : GoodRow .E y) (p : Poly) (W : Width) :
    (t.op x y • p) (W + node t) = (t.op x y • p) W := by
  rw [← shift_apply', ← mul_smul, mul_comm, node, Test.diag, shift_add,
    Test.op, mul_mul_mul_comm, e_comm x,
    e_mul_shift h.goodA.1.toRealRow hx.toRealRow,
    e_mul_shift h.goodB.1.toRealRow hy.toRealRow]

end Fresh

/-! ### The reference defect

At auxiliary test `t`, compare mixed displacements `a⊗x` and `b⊗y`.
We will ultimately use this for `x,y` horizontal reference axes with
labels 1 and `t.q` respectively.
-/

/-- Directional operator of the difference displacement (minus sign). -/
def diff (t : Test) (x y : MarkRow) : Op := e x t.a.row - e t.b.row y

lemma Fresh.on_diff (h : Fresh J t)
    (hx : x.support ⊆ J) (hy : y.support ⊆ J) :
    (diff t x y).On (J ∪ t.scope) :=
  .sub
    (.e (hx.trans Finset.subset_union_left) (h.goodA.2.trans Finset.subset_union_right))
    (.e (h.goodB.2.trans Finset.subset_union_right) (hy.trans Finset.subset_union_left))

/-- Characteristic equations on adjoining one more test. -/
structure Probed (J : Scope) (t : Test) (p p' : Poly) extends Fresh J t where
  op₀ {L : Op} {A : Width} : L.On J → A.In J →
    (L • p') (A + node t) = (L • p) A * 2
  opA {L : Op} {A : Width} : L.On J → A.In J →
    ((L * u t.a.row) • p') (A + node t) = (L • p) A
  opB {L : Op} {A : Width} : L.On J → A.In J →
    ((L * u t.b.row) • p') (A + node t) = (L • p) A

variable {p p' : Poly} {z : MarkRow}

/-- Squared displacement at the probe node.
This will be the defect whose vanishing we check. -/
lemma Probed.sq (h : Probed J t p p') (hA : A.In J)
    (hx : GoodRowIn J .E x) (hy : GoodRowIn J .E y) :
    ((diff t x y)^2 • p') (A + node t) =
      -2 * ((u x • p) A + (u y • p) A + (t.op x y • p') A) := by
  have e : (diff t x y)^2 =
      -(u x * u t.a.row + u y * u t.b.row + t.op x y +
        (u x * u t.a.row + u y * u t.b.row + t.op x y)) := by
    rw [diff, sub_sq, Test.op,
      e_sq hx.1.toRealRow h.goodA.1.toRealRow,
      e_sq h.goodB.1.toRealRow hy.1.toRealRow]
    ring
  rw [e]
  simp only [neg_smul, add_smul, Poly.neg_apply, Poly.add_apply,
    h.opA (.u hx.2) hA, h.opB (.u hy.2) hA, h.op hx.1 hy.1, neg_mul, two_mul]

/-- Pairing against another mixed direction. -/
lemma Probed.pair (h : Probed J t p p') (hA : A.In J)
    (hx : GoodRowIn J .E x) (hy : GoodRowIn J .E y) (hz : GoodRowIn J .E z) :
    ((diff t x y * e t.b.row z) • p') (A + node t) =
      (t.op x z • p') A - (e y z • p) A := by
  rw [diff, sub_mul, e_fork h.goodB.1.toRealRow hy.1.toRealRow hz.1.toRealRow,
    mul_comm (u _), sub_smul, Poly.sub_apply, ← Test.op,
    h.op hx.1 hz.1, h.opB (.e hy.2 hz.2) hA]

/-! ### Hessian bounds throughout the marker tail -/

/-- Hessian inequality. `d` is ambient degree and `p` the leading
mixed energy of a packet. -/
def Bounds (M U : Scope) (T : Width) (p d : Poly) : Prop :=
  ∀ ⦃A B⦄, Marker M T A → Off M U B →
    ((D B)^2 • d) A ≤ ((D B)^2 • p) A ∧ ((D B)^2 • p) A ≤ 0

private def OffOp (M U : Scope) (L : Op) := ∃ B, Off M U B ∧ D B = L

private theorem off_op (d : Disjoint M U)
    (hx : GoodRowIn M .E x) (hy : GoodRowIn U .E y) : OffOp M U (e x y) :=
  ⟨_, (Off.crossW d hx hy).neg, map_neg D _⟩

private theorem OffOp.sub {L K} (h : OffOp M U L) (k : OffOp M U K) :
    OffOp M U (L - K) := by
  obtain ⟨_,h,rfl⟩ := h
  obtain ⟨_,k,rfl⟩ := k
  exact ⟨_, h.add k.neg, by rw [map_add, map_neg, ← sub_eq_add_neg]⟩

private lemma Fresh.union_gap (h : Fresh (M ∪ U) t)
    (div : AllDiv (M ∪ U)) (disj : Disjoint M U) :
    AllDiv ((M ∪ t.scope) ∪ U) ∧ Disjoint (M ∪ t.scope) U := by
  refine ⟨?_, Finset.disjoint_union_left.mpr
    ⟨disj, h.disj.symm.mono_right Finset.subset_union_right⟩⟩
  rw [Finset.union_right_comm]
  exact fun _ hi => (Finset.mem_union.mp hi).elim (fun v => div v) (fun v => t.allDiv v)

/-- A priori convergence of the reference energy at prior tests,
plus the ambient null relation at one point with a probe,
bootstraps to a convergence of oriented contractions on an
intermediate locus stable under positive marker steps.
-/
lemma lift_convergence {d' : Poly} {P : ℕ → Poly}
    (h : Probed (M ∪ U) t p p') (hA : Marker M T A)
    (div : AllDiv (M ∪ U)) (disj : Disjoint M U)
    (hx : GoodRowIn U .E x) (hy : GoodRowIn U .E y) (hz : GoodRowIn U .E z)
    (b : Bounds (M ∪ t.scope) U T p' d')
    (cal : ((diff t x y)^2 • d') (A + node t) = 0)
    (lim : Conv (Marker M T) P (e y z • p)) :
    ∃ S, S A ∧ (∀ ⦃v⦄, GoodRowIn M .E v → Steps S v) ∧ Conv S P (t.op x z • p') := by
  obtain ⟨all,dis⟩ := h.union_gap div disj
  have hM := h.mono Finset.subset_union_left
  have ha := h.goodA.mono (Finset.subset_union_right (s₁ := M))
  have hb := h.goodB.mono (Finset.subset_union_right (s₁ := M))
  obtain ⟨B,hB,eB⟩ : OffOp _ _ (diff t x y) := by
    rw [diff, e_comm x]
    exact (off_op dis ha hx).sub (off_op dis hb hy)
  let q := shift (node t) • ((D B)^2 • p')
  have nonpos (W) (hw : Marker M T W) : q W ≤ 0 := by
    rw [show q W = _ from shift_apply' ..]
    exact (b (hM.lift hw) hB).2
  have zero : q A = 0 := by
    refine le_antisymm (nonpos A hA) ?_
    rw [show q A = _ from shift_apply' .., ← cal, ← eB]
    exact (b (hM.lift hA) hB).1
  refine ⟨fun W => Marker M T W ∧ q W = 0, ⟨hA,zero⟩, fun v hv => ?_, ?_⟩
  · exact (marker_steps hv).zero (fun _ hw => hw.back hv) nonpos
  intro W hw
  obtain ⟨C,hC,eC⟩ := off_op dis hb hz
  have rad : ((D B * D C) • p') (W + node t) = 0 := by
    refine radical (fun r => ?_) ((shift_apply' ..).symm.trans hw.2)
    rw [← map_smul, Rat.cast_smul_eq_qsmul, ← map_add]
    exact (b (hM.lift hw.1) (hC.add (hB.smul all _))).2
  have s : U ⊆ M ∪ U := Finset.subset_union_right
  rw [eB, eC, h.pair (hw.1.good.2.mono Finset.subset_union_left)
    (hx.mono s) (hy.mono s) (hz.mono s)] at rad
  rw [sub_eq_zero.mp rad]
  exact lim W hw.1

/-- Main orientation transfer with two probes: first lift convergence
using the null relation of test t; then differentiate against r.
Node 1,1 of r disappears on both sides (both use both r-brackets). -/
theorem via_pair {d d' : Poly} {P : ℕ → Poly} {v w : MarkRow}
    (h : Probed (M ∪ U ∪ r.scope) t p p')
    (g : Probed (M ∪ U ∪ t.scope) r d d')
    (hA : Marker M T A) (div : AllDiv (M ∪ U)) (disj : Disjoint M U)
    (hx : GoodRowIn U .E x) (hy : GoodRowIn U .E y) (hz : GoodRowIn U .E z)
    (hv : GoodRowIn M .E v) (hw : GoodRowIn M .E w)
    (b : Bounds (M ∪ (r.scope ∪ t.scope)) U T p' d')
    (cal : ((diff t x y)^2 • d) (A + node t) = 0)
    (lim : Conv (Marker (M ∪ r.scope) T) P (e y z • p)) :
    Tendsto (fun n => (r.op v w • P n) A) atTop
      (𝓝 (((r.op v w * t.op x z) • p') A)) := by
  have hr := g.mono Finset.subset_union_left
  have ht := h.mono Finset.subset_union_left
  have cal' : ((diff t x y)^2 • d') (A + node r + node t) = 0 := by
    have on := ht.on_diff (hx.2.trans Finset.subset_union_right)
      (hy.2.trans Finset.subset_union_right)
    rw [add_right_comm, g.op₀ (by simpa [pow_two] using (on.mul on)) ?_, cal, zero_mul]
    exact (hA.good.2.mono
      (Finset.subset_union_left.trans Finset.subset_union_left)).add
      (ht.good.2.mono Finset.subset_union_right)
  rw [Finset.union_right_comm] at h
  rw [← Finset.union_assoc] at b
  obtain ⟨div',disj'⟩ := hr.union_gap div disj
  obtain ⟨S,hS,step,f⟩ := lift_convergence h
    ((hr.mono Finset.subset_union_left).lift hA) div' disj' hx hy hz b cal' lim
  have v' : GoodRowIn (M ∪ r.scope) .E v := hv.mono Finset.subset_union_left
  have w' : GoodRowIn (M ∪ r.scope) .E w := hw.mono Finset.subset_union_left
  have ha := hr.goodA.mono (Finset.subset_union_right (s₁ := M))
  have hb := hr.goodB.mono (Finset.subset_union_right (s₁ := M))
  have final := (f.e_step (step hb) (step w') (step (hb.add w'))).e_step
    (step v') (step ha) (step (v'.add ha)) _ hS
  rw [mul_smul]
  simpa only [← mul_smul (e v r.a.row) (e r.b.row w),
    ← show r.op v w = e v r.a.row * e r.b.row w from rfl,
    hr.op hv.1 hw.1] using final

end OAI.NumberTheory.BSD.C13.Conserve
