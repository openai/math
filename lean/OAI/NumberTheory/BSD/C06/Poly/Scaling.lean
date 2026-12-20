module

public import OAI.NumberTheory.BSD.C06.Poly.LinkAPI
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.AG.Widths.Positive
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Scaling and parity

Suppose a positive polynomial has a degree-d scaling law on a
PD input. Then the same law holds on **all** inputs: by monotonicity
comparing on small widths we can bound growth, which forces a polynomial
function of the scaling parameter to be monomial.

In particular if using nonnegative test extensions, `sym` in the
linking argument is redundant. See `IsXP.sym_eq`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

public section
noncomputable section

namespace OAI.NumberTheory.BSD.EP
open scoped ComplexOrder
open Filter Topology

section
open Polynomial

theorem IsPolynomial.eq_pow {f : ℝ → ℝ} (hf : IsPolynomial f) {c : ℝ} {d : ℕ}
    (h : ∀ r, 0 < r → |f r| ≤ r ^ d * c) (r : ℝ) :
    f r = r ^ d * f 1 := by
  obtain ⟨p, hp⟩ := hf
  simp only [hp] at h ⊢
  clear hp
  induction d generalizing p with
  | zero =>
    have hd : p.degree ≤ 0 := by
      rw [← isBoundedUnder_abs_atTop_iff]
      simp only [pow_zero, one_mul] at h
      exact ⟨c, (eventually_gt_atTop (0 : ℝ)).mono h⟩
    rw [eq_C_of_degree_le_zero hd, eval_C, eval_C, pow_zero, one_mul]
  | succ d ih =>
    have hz : p.IsRoot 0 := by
      have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have le := le_of_tendsto_of_tendsto ((p.continuous.tendsto 0).comp ht).abs
        ((ht.pow (d+1)).mul_const c) (Eventually.mono self_mem_nhdsWithin h)
      rw [pow_succ, mul_zero, zero_mul] at le
      exact abs_nonpos_iff.mp le
    have dvd := dvd_iff_isRoot.mpr hz
    rw [map_zero, sub_zero] at dvd
    obtain ⟨q, rfl⟩ := dvd
    simp only [eval_mul, eval_X, one_mul] at h ⊢
    rw [ih, pow_succ', mul_assoc]
    intro x hx
    have hx' := h x hx
    rw [abs_mul, abs_of_pos hx, pow_succ', mul_assoc] at hx'
    exact le_of_mul_le_mul_left hx' hx

end

/-- Polynomial path formed by a linear pencil of substitutions
(on any fixed width, no admissibility needed). -/
theorem PathPoly.pullW (A B W : Width) :
    PathPoly (fun r => pullW (A + r • B) W) := by
  intro P
  refine (P.isPolynomial_quad (BSD.pullW A W)
    (star B * W * A + star A * W * B) (BSD.pullW B W)).congr ?_
  intro r
  simp only [BSD.pullW, star_add, star_smul, star_trivial,
    FMat.add_mul, FMat.mul_add, FMat.smul_mul, FMat.mul_smul, smul_smul, smul_add, sq,
    add_assoc]

open FMat

variable {s : Scope} {P : Poly} {U V W A B : Width}

/-- A scaling upper bound on a PD input implies exact homogeneity. -/
theorem homogeneous {f : ℝ → Poly} {c : ℝ} {d : ℕ}
    (hf : ∀ r, (f r).On s)
    (hw : W.PD s) (hn : ∀ r, 0 < r → (f r).Nonneg 0)
    (hp : ∀ V, IsPolynomial (fun r => f r V))
    (hle : ∀ r, 0 < r → f r W ≤ r ^ d * c) (r : ℝ) :
    f r = r ^ d • f 1 := by
  refine (Samples.small hw).ext (hf r) ((hf 1).smul _) ?_
  rintro V ⟨_, hv, hd⟩
  rw [Poly.smul_apply]
  refine (hp V).eq_pow (c := c) (fun t ht => ?_) r
  rw [abs_of_nonneg ((hn t ht).eval hv.nonneg)]
  exact ((hn t ht).le hv.nonneg (sub_nonneg.mp hd.nonneg)).trans (hle t ht)

/-- Scaling estimate for precomposition. -/
theorem Poly.Nonneg.homogeneous_pre (h : P.Nonneg 0)
    (hs : ∀ r : ℝ, RealSubst (A + r • B)) (ha : A.Rows s) (hb : B.Rows s)
    (hw : W.PD s) {d : ℕ} {c : ℝ}
    (hle : ∀ r : ℝ, 0 < r → EP.pre (A + r • B) P W ≤ r ^ d * c) (r : ℝ) :
    EP.pre (A + r • B) P = r ^ d • EP.pre (A + B) P := by
  have hp (V : Width) : IsPolynomial (fun t : ℝ => EP.pre (A + t • B) P V) := by
    simp only [pre_apply (hs _)]
    exact PathPoly.pullW _ _ _ P
  simpa only [one_smul] using
    homogeneous (fun t => pre_on (hs t) (ha.add (hb.smul _)) P)
      hw (fun t _ => h.pre_zero (hs t)) hp hle r

lemma shift_injective (W : Width) : Function.Injective (fun P : Poly => shift W • P) := by
  intro P Q h
  simpa only [← mul_smul, ← shift_add, neg_add_cancel, shift_zero, one_smul] using
    congrArg (fun R : Poly => shift (-W) • R) h

variable {m : Scope}

/-- Scaling law in a distinguished sub-block `m`, deduced from a
growth bound on one split PD input (plus a fixed offset in the
old block). -/
theorem scaling
    (d : Disjoint s m)
    (hw : W.In s) (hn : P.Nonneg W) (hp : P.On (s ∪ m))
    (hu : U.PD s) (hv : V.PD m)
    {k : ℕ} {c : ℝ} (he : ∀ r : ℝ, 0 < r → P (W + U + r ^ 2 • V) ≤ r ^ k * c)
    (r : ℝ) :
    pre (projW s + r • projW m) P = r ^ k • P := by
  let M (x : ℝ) := projW s + x • projW m
  have hs (x : ℝ) : RealSubst (M x) :=
    .add_disjoint .proj (.smul .proj x) In.proj.1 (In.proj.1.smul x) d
  have hs' (x : ℝ) : RealSubst (star (M x)) := by
    unfold M
    rw [star_add, star_smul, star_trivial x, star_proj, star_proj]
    exact hs x
  have hle (x : ℝ) (hx : 0 < x) :
      pre (M x) (shift W • P) (U + V) ≤ x ^ k * c := by
    have ex : pullW (x • projW m) V = x ^ 2 • V := by
      calc
        _ = x ^ 2 • pullW (projW m) V := by
          rw [pullW, pullW, star_smul, star_trivial, FMat.smul_mul, FMat.smul_mul,
            FMat.mul_smul, smul_smul, sq]
        _ = _ := by rw [hv.supp.pullW_proj]
    rw [pre_star (hs x) (hs' x), shift_apply,
      pullW_sum_split d In.proj.1 (In.proj.1.smul x) hu.supp hv.supp, hu.supp.pullW_proj,
      ex, ← add_assoc]
    exact he x hx
  have f := (Poly.nonneg_shift_zero.mpr hn).homogeneous_pre hs
    (In.proj.1.mono Finset.subset_union_left) (In.proj.1.mono Finset.subset_union_right)
    (hu.add_union hv) hle r
  rw [← projW_disj_union d, pre_projW, (hp.op _).cut] at f
  have w : pullW (M r) W = W :=
    (pullW_sum_left d (In.proj.1.smul r) hw _).trans hw.pullW_proj
  have e : shift W • pre (M r) P = shift W • (r ^ k • P) := by
    rw [smul_comm (shift W), shift_pre_star (hs r) (hs' r), w]
    exact f
  exact shift_injective W e

/-! ## Inserting a test -/

private lemma one (i : Axis) : i.sq = projW {i} := by
  ext1 a b
  rw [Axis.sq_eq, single_apply, proj_apply]
  by_cases h : i = a
  · subst a; simp [eq_comm]
  simp [Ne.symm h]

lemma Test.diag_one_one (t : Test) : t.diag 1 1 = projW t.scope := by
  rw [Test.diag, one_smul, one_smul]
  change t.a.sq + t.b.sq = projW (insert t.a {t.b})
  rw [one, one, ← Finset.singleton_union, projW_disj_union (by simpa using t.ne)]

lemma Test.diag_pd_one (t : Test) : (t.diag 1 1).PD t.scope := by
  rw [t.diag_one_one]; exact PD.proj

theorem Split.scaling {t : Test} {L R : Poly} (h : Split s t.scope P L R)
    (d : Disjoint s t.scope) (hp : P.On (s ∪ t.scope)) (hs : Single t R)
    (hw : W.In s) (hn : P.Nonneg W) (r : ℝ) :
    EP.pre (projW s + r • projW t.scope) P = r ^ 2 • P := by
  refine EP.scaling d hw hn hp PD.proj t.diag_pd_one (c := 2 * L (W + projW s)) ?_ r
  intro x _
  rw [← t.diag_smul, mul_one, h (hw.add .proj) (t.diag_in _ _), hs.diag]
  exact le_of_eq (by rw [← two_mul]; ring)

theorem Split.parity {t : Test} {L R : Poly} (h : Split s t.scope P L R)
    (d : Disjoint s t.scope) (hp : P.On (s ∪ t.scope)) (hs : Single t R)
    (hw : W.In s) (hn : P.Nonneg W) :
    EP.pre (t.sign s) P = P := by
  simpa only [Test.sign, sub_eq_add_neg, neg_one_smul, neg_sq, one_pow, one_smul] using
    h.scaling d hp hs hw hn (-1)

variable {b : Scope} {K : Set Color} {τ f : Family} {t : Test} {T : Finset Test}

theorem IsXP.sym_eq (h : IsXP τ K b s f) (ht : OK K b {t})
    (hT : OK K (b ∪ t.scope) T)
    (hw : W.In (s ∪ axes T)) (hn : (f (Insert.insert t T)).Nonneg W) :
    sym s t f T = f (Insert.insert t T) := by
  obtain ⟨g, d⟩ := ok_block_union.mp hT
  have hp := h.on (g.insert ht d)
  rw [axes_insert, Finset.union_comm t.scope, ← Finset.union_assoc] at hp
  have hd := Finset.disjoint_union_left.mpr ⟨ht.disj_test.mono_left h.sub, d.symm⟩
  rw [sym_formula (h.disj g), (h.split_insert g ht d.symm).parity hd hp (h.qt.single t) hw hn,
    ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]

end OAI.NumberTheory.BSD.EP
