module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Einstein symbol: virtual inversion and propagation algebra

Proofs for `SW.Theory`. See the definitions in `SW.Core`.

Correspondence: F Section A2 ("The six tested equations", "Propagation on the cone")
and ADS bchirp ("Equations at successive frequency scales", "The phases of a single
family"). Here precisely the **pointwise polynomial identities**, valid over
any commutative ℚ-algebra. No field, reality/positivity or function class hypotheses.
Analytic estimates, integration of transport, etc., belong to applications.

### Symbol lemma (F)

F's $k, B/b, P$ are `p`, `v`, `proj`. Field projection `cut`; dual projection `test`.
Conventions: $p ⊙ a$ uses `sym` (no half); $:$ means `pair`; $g$ metric, $u$ inverse.
Abbreviate $k = u p$, $q = p·k$, $F =$ gauge symbol, $S =$ Einstein symbol.
Key identities, with trace reversal followed by raising denoted by $A$:

```
 A(y) p = u (F y)              F(p ⊙ a) = q a
 S y = A(q y - p ⊙ F y)
 z : S y = q A(z) : y - 2 (F y) · u (F z)   -- for z symmetric
```

This readily gives symmetry and gauge properties, virtual inverse, and the variation
formula between kernel vectors. The latter is written directly for square-zero
variations: in that pairing, both gauge symbols vanish to order zero, hence their product
is zero (and $q$ vanishes to order zero). Null kernel in slice is TT.

We don't infer dimension by representation theory: given screen coframe, expand it to
a TT frame; at null momentum `virtualTop` selects precisely TT in the form
`virtualTop_null`, our version of the rank-two residue.

At null momentum we also give the inverse `complement` on the complementary block
itself (not a limiting or asymptotic statement). It's $C = \mathrm{cut} ∘ J ∘
\mathrm{test}$ where $J$ is an explicit symmetric operator in terms of the screen metric
and partner covector. The key calculation is $F J S = F$ (`gauge_J_symbol`).
Thus $\mathrm{cut} - C S$ is TT-valued. Reading in the TT frame shows this is precisely
TT projection; transpose for $S C$.

### Screen transport (F)

`expanding`: for scalar phase factor $e$, $d e = e t p$, take the linearized
Einstein density on $e y$ and decompose by $t$-degree ($t$ formally $iN$).
`mid_transport` gives F at the level of the TT-tested subprincipal term.
We prove it by passing to covariant derivatives in the stencil for the linearized
Ricci; see `Hess`, `ricci_transport`. Also in TT frame coordinates (`mid_conn`).

Rosen plane: null momentum; coframe from orthonormal vectors; frame connection term
vanishes when these vectors solve the specified ODE and the frame is scaled by
an inverse square root volume factor. See `parallel_rosen`
(covectors parallel along ray), `div_rosen`, `conn_rosen`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Proof

set_option autoImplicit false

noncomputable section

open scoped TensorRing.Gen

open EE
open scoped Matrix

-- All identities here are stated uniformly for commutative ℚ-algebras
-- even where the stronger assumption isn't needed.

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {p v : Vec R} {g u : Mat R}

/-! ## Projection and test -/

lemma symm_symm (y : Mat R) : (symm y).IsSymm := by
  rw [symm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

lemma proj_vec (hp : p ⬝ᵥ v = 1) : proj p v *ᵥ v = 0 := by
  rw [proj, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hp,
    MulOpposite.op_one, one_smul, sub_self]

lemma cut_symm (p v : Vec R) (y : Mat R) : (cut p v y).IsSymm := by
  rw [cut, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (symm_symm y).eq, ← mul_assoc]

lemma slice_cut (hp : p ⬝ᵥ v = 1) (y) : Slice v (cut p v y) :=
  ⟨cut_symm .., by rw [cut, ← Matrix.mulVec_mulVec, proj_vec hp, Matrix.mulVec_zero]⟩

lemma test_alt (p v : Vec R) (y : Mat R) : test p v y = cut v p y := by
  simp only [test, cut, proj, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_vecMulVec]

lemma symm_eq {y : Mat R} (hy : y.IsSymm) : symm y = y := by
  rw [symm, hy.eq, smul_add, ← add_smul, half_add_half, one_smul]

local macro "components" : tactic =>
  `(tactic| simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply,
    Matrix.zero_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply,
    sq, half, pair, sym])

lemma pair_cut (p v : Vec R) (y f : Mat R) :
    pair (cut p v y) f = pair y (test p v f) := by
  unfold cut test symm
  components
  tensor_ring over ℚ

lemma cut_decomp (p v : Vec R) (y : Mat R) (hy : y.IsSymm) :
    cut p v y + sym p (y *ᵥ v - (half * sq y v) • p) = y := by
  rw [cut, symm_eq hy, proj]
  ext i j
  components
  tensor_ring over ℚ [hy.apply]

lemma test_decomp (p v : Vec R) (f : Mat R) (hf : f.IsSymm) :
    test p v f + sym v (f *ᵥ p - (half * sq f p) • v) = f := by
  rw [test_alt, cut_decomp v p f hf]

lemma cut_slice (p : Vec R) {v y} (hy : Slice v y) : cut p v y = y := by
  have h := cut_decomp p v y hy.1
  rwa [sq, hy.2, dotProduct_zero, mul_zero, zero_smul, sub_zero, (lin_sym p).map_zero,
    add_zero] at h

lemma slice_test (hp : p ⬝ᵥ v = 1) (y) : Slice p (test p v y) := by
  rw [dotProduct_comm] at hp
  rw [test_alt]
  exact slice_cut hp y

lemma test_slice (v : Vec R) {y} (hy : Slice p y) : test p v y = y := by
  rw [test_alt, cut_slice v hy]

lemma pair_test (p v : Vec R) (y f : Mat R) :
    pair (test p v f) y = pair f (cut p v y) := by
  rw [pair_comm, ← pair_cut, pair_comm]

lemma sym_symm (p w : Vec R) : (sym p w).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  components
  ring

lemma sym_vec (p w x : Vec R) :
    (sym p w) *ᵥ x = (w ⬝ᵥ x) • p + (p ⬝ᵥ x) • w := by
  ext
  components
  tensor_ring over ℚ

lemma dot_vec {y : Mat R} (hy : y.IsSymm) (w x : Vec R) :
    w ⬝ᵥ y *ᵥ x = x ⬝ᵥ y *ᵥ w := by
  components
  tensor_ring over ℚ [hy.apply]

lemma pair_sym {y : Mat R} (hy : y.IsSymm) (p w : Vec R) :
    pair y (sym p w) = 2 * (w ⬝ᵥ y *ᵥ p) := by
  components
  tensor_ring over ℚ [hy.apply]

lemma recover_sym (hp : p ⬝ᵥ v = 1) (w : Vec R) :
    (sym p w) *ᵥ v - (half * sq (sym p w) v) • p = w := by
  rw [sq, sym_vec, hp, one_smul, dotProduct_add, dotProduct_smul,
    dotProduct_comm v p, hp, smul_eq_mul, mul_one, dotProduct_comm v w,
    ← two_mul, ← mul_assoc, half_mul_two, one_mul, add_sub_cancel_left]

lemma cut_sym (hp : p ⬝ᵥ v = 1) (w) : cut p v (sym p w) = 0 := by
  have h := cut_decomp p v _ (sym_symm p w)
  rwa [recover_sym hp, add_eq_right] at h

lemma sym_nonzero (hp : p ⬝ᵥ v = 1) {w : Vec R} : sym p w = 0 ↔ w = 0 :=
  ⟨fun h => by
    rw [← recover_sym hp w, h, sq, Matrix.zero_mulVec, dotProduct_zero, mul_zero,
      zero_smul, sub_zero], fun h => h ▸ (lin_sym p).map_zero⟩

/-! ## Raising with trace reversal -/

lemma inverse_symm {ι : Type} [Fintype ι] [DecidableEq ι] {g u : Matrix ι ι R}
    (hg : g.IsSymm) (hi : g * u = 1) : u.IsSymm := by
  rw [← Matrix.inv_eq_right_inv hi]
  exact hg.inv

lemma hu (s : Setup g u p v) : u.IsSymm := inverse_symm s.g_symm s.inv

def A (u y : Mat R) : Mat R :=
  raise u y - (half * pair u y) • u

lemma A_rev (hi : g * u = 1) (y : Mat R) : A u y = raise u (rev g u y) := by
  have hh : raise u g = u := by rw [raise, mul_assoc, hi, mul_one]
  rw [A, rev, raise_sub, raise_smul, hh]

lemma A_A (hg : g.IsSymm) (hi : g * u = 1) (y : Mat R) : A g (A u y) = y := by
  have h : IsMetric g := ⟨hg, Matrix.isUnit_det_of_right_inverse hi⟩
  rw [A_rev (mul_eq_one_comm.mp hi), A_rev hi, ← Matrix.inv_eq_right_inv hi,
    h.rev_raise, h.rev_rev (Fintype.card_fin _), h.lower_raise]

lemma A_zero (u : Mat R) : A u 0 = 0 := by
  rw [A, raise_zero, pair_zero, mul_zero, zero_smul, sub_zero]

lemma A_sub (u y z : Mat R) : A u (y - z) = A u y - A u z := by
  rw [A, raise_sub, pair_sub, mul_sub, sub_smul, A, A, sub_sub_sub_comm]

lemma A_smul (u : Mat R) (r : R) (y : Mat R) : A u (r • y) = r • A u y := by
  rw [A, raise_smul, pair_smul, mul_left_comm, mul_smul, A, smul_sub]

lemma A_symm (hu : u.IsSymm) {y : Mat R} (hy : y.IsSymm) : (A u y).IsSymm :=
  (raise_isSymm hu hy).sub (hu.smul _)

lemma A_pair (hu : u.IsSymm) (y z : Mat R) : pair y (A u z) = pair (A u y) z := by
  rw [A, pair_sub, pair_raise hu, pair_smul, A, sub_pair, smul_pair, pair_comm y u,
    mul_right_comm]

lemma A_vec (u y : Mat R) (p : Vec R) :
    A u y *ᵥ p = u *ᵥ gaugeSymbol u p y := by
  rw [A, Matrix.sub_mulVec, Matrix.smul_mulVec, raise, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, gaugeSymbol, Matrix.mulVec_sub, Matrix.mulVec_smul]

lemma gauge_sym (hu : u.IsSymm) (p w : Vec R) :
    gaugeSymbol u p (sym p w) = sq u p • w := by
  rw [gaugeSymbol, sym_vec, pair_sym hu, ← mul_assoc, half_mul_two,
    one_mul, add_sub_cancel_left, sq]

lemma symbol_A (hi : g * u = 1) (p y) :
    symbol g u p y = A u (sq u p • y - sym p (gaugeSymbol u p y)) := by
  rw [A_rev hi]
  rfl

/-! ## Principal symbol -/

lemma symbol_form (hg : g.IsSymm) (hi : g * u = 1) (p : Vec R)
    {z : Mat R} (hz : z.IsSymm) (y : Mat R) :
    pair z (symbol g u p y) =
      sq u p * pair (A u z) y -
      2 * (gaugeSymbol u p y ⬝ᵥ u *ᵥ gaugeSymbol u p z) := by
  have hu := inverse_symm hg hi
  rw [symbol_A hi, A_pair hu, pair_sub, pair_smul, pair_sym (A_symm hu hz), A_vec]

lemma symbol_pair (hg : g.IsSymm) (hi : g * u = 1) (p : Vec R)
    {y z : Mat R} (hy : y.IsSymm) (hz : z.IsSymm) :
    pair (symbol g u p y) z = pair y (symbol g u p z) := by
  have hu := inverse_symm hg hi
  rw [pair_comm, symbol_form hg hi p hz, symbol_form hg hi p hy,
    dot_vec hu, pair_comm, A_pair hu]

lemma symbol_gauge (hg : g.IsSymm) (hi : g * u = 1) (p w) :
    symbol g u p (sym p w) = 0 := by
  rw [symbol_A hi, gauge_sym (inverse_symm hg hi), (lin_sym p).map_smul, sub_self, A_zero]

lemma symbol_slice (hg : g.IsSymm) (hi : g * u = 1) (p : Vec R)
    {y : Mat R} (hy : y.IsSymm) : Slice p (symbol g u p y) := by
  have hu := inverse_symm hg hi
  rw [symbol_A hi]
  refine ⟨A_symm hu ((hy.smul _).sub (sym_symm ..)), ?_⟩
  rw [A_vec, (gaugeSymbol_linear u p).map_sub, (gaugeSymbol_linear u p).map_smul,
    gauge_sym hu, sub_self, Matrix.mulVec_zero]

lemma symbol_cut (hg : g.IsSymm) (hi : g * u = 1) (p v : Vec R)
    {y : Mat R} (hy : y.IsSymm) :
    symbol g u p (cut p v y) = symbol g u p y := by
  have h := congrArg (symbol g u p) (cut_decomp p v y hy)
  rwa [(symbol_linear g u p).map_add, symbol_gauge hg hi, add_zero] at h

lemma test_symbol (hg : g.IsSymm) (hi : g * u = 1) (p v : Vec R)
    {y : Mat R} (hy : y.IsSymm) :
    test p v (symbol g u p y) = symbol g u p y :=
  test_slice v (symbol_slice hg hi p hy)

/-! ## Virtual inverse -/

lemma symbol_inv (s : Setup g u p v) {f} (hf : Slice p f) :
    symbol g u p (A g f) = sq u p • f := by
  have e := A_A (hu s) (mul_eq_one_comm.mp s.inv) f
  have h := congrArg (g *ᵥ ·) (A_vec u (A g f) p).symm
  change g *ᵥ u *ᵥ _ = g *ᵥ A u (A g f) *ᵥ p at h
  rw [Matrix.mulVec_mulVec, s.inv, Matrix.one_mulVec, e, hf.2, Matrix.mulVec_zero] at h
  rw [symbol_A s.inv, h, (lin_sym p).map_zero, sub_zero, A_smul, e]

lemma symbol_virtualTop (s : Setup g u p v) (f) :
    symbol g u p (virtualTop g p v f) = sq u p • test p v f := by
  have hf := slice_test s.gauge f
  change symbol g u p (cut p v (A g (test p v f))) = _
  rw [symbol_cut s.g_symm s.inv p v (A_symm s.g_symm hf.1), symbol_inv s hf]

lemma vt (g : Mat R) (p v : Vec R) (f) :
    virtualTop g p v f = cut p v (A g (test p v f)) := rfl

lemma virtualTop_symbol (s : Setup g u p v) {y : Mat R} (hy : y.IsSymm) :
    virtualTop g p v (symbol g u p y) = sq u p • cut p v y := by
  rw [vt, test_symbol s.g_symm s.inv p v hy, symbol_A s.inv, A_A s.g_symm s.inv,
    (lin_cut p v).map_sub, cut_sym s.gauge, sub_zero, (lin_cut p v).map_smul]

lemma symbol_virtual (s : Setup g u p v) {iq} (hi : iq * sq u p = 1) (f) :
    symbol g u p (virtual g p v iq f) = test p v f := by
  rw [virtual, (symbol_linear g u p).map_smul, symbol_virtualTop s, ← mul_smul,
    hi, one_smul]

lemma virtual_symbol (s : Setup g u p v) {iq} (hi : iq * sq u p = 1)
    {y : Mat R} (hy : y.IsSymm) :
    virtual g p v iq (symbol g u p y) = cut p v y := by
  rw [virtual, virtualTop_symbol s hy, ← mul_smul, hi, one_smul]

lemma slice_virtual (hp : p ⬝ᵥ v = 1) (g iq f) : Slice v (virtual g p v iq f) :=
  (slice_cut hp _).smul iq

lemma virtual_pair (s : Setup g u p v) (iq f f') :
    pair (virtual g p v iq f) f' = pair f (virtual g p v iq f') := by
  rw [virtual, smul_pair, vt, pair_cut, ← A_pair s.g_symm,
    pair_test, ← vt, virtual, pair_smul]

/-! ## Null: the kernel -/

lemma symbol_zero_iff_gauge (s : Setup g u p v) (hn : sq u p = 0) (y) :
    symbol g u p y = 0 ↔ gaugeSymbol u p y = 0 := by
  have hinj : Function.Injective (A u) := Function.LeftInverse.injective (A_A s.g_symm s.inv)
  rw [symbol_A s.inv, hn, zero_smul, zero_sub]
  conv => lhs; rhs; rw [← A_zero u]
  rw [hinj.eq_iff, neg_eq_zero, sym_nonzero s.gauge]

lemma gauge_tt {y} (hy : TT u p v y) : gaugeSymbol u p y = 0 := by
  rw [gaugeSymbol, hy.2.1, hy.2.2, mul_zero, zero_smul, sub_zero]

lemma tt_gauge (hp : p ⬝ᵥ v = 1) {y} (hy : Slice v y) (h : gaugeSymbol u p y = 0) :
    TT u p v y := by
  rw [gaugeSymbol, sub_eq_zero] at h
  have e : 0 = half * pair u y := calc
    0 = v ⬝ᵥ y *ᵥ u *ᵥ p := by rw [dot_vec hy.1, hy.2, dotProduct_zero]
    _ = _ := by rw [h, dotProduct_comm, smul_dotProduct, hp, smul_eq_mul, mul_one]
  refine ⟨hy, by rw [h, ← e, zero_smul], ?_⟩
  rw [← one_mul (pair u y), ← two_mul_half, mul_assoc, ← e, mul_zero]

lemma A_tt {y} (hy : TT u p v y) : A u y = raise u y := by
  rw [A, hy.2.2, mul_zero, zero_smul, sub_zero]

lemma slice_A (s : Setup g u p v) {y} (hy : TT u p v y) : Slice p (A u y) :=
  ⟨A_symm (hu s) hy.1.1, by rw [A_vec, gauge_tt hy, Matrix.mulVec_zero]⟩

lemma symbol_eq_zero (s : Setup g u p v) (hn : sq u p = 0) {y} (hy : Slice v y) :
    symbol g u p y = 0 ↔ TT u p v y :=
  (symbol_zero_iff_gauge s hn y).trans ⟨tt_gauge s.gauge hy, gauge_tt⟩

lemma pair_tt_symbol (s : Setup g u p v) (hn : sq u p = 0)
    {w} {y : Mat R} (hw : TT u p v w) (hy : y.IsSymm) :
    pair w (symbol g u p y) = 0 := by
  rw [← symbol_pair s.g_symm s.inv p hw.1.1 hy, (symbol_eq_zero s hn hw.1).mpr hw, zero_pair]

lemma pair_tt_top (s : Setup g u p v)
    {w} (hw : TT u p v w) (f) :
    pair (raise u w) (virtualTop g p v f) = pair w f := by
  rw [vt, ← A_tt hw, ← pair_test, test_slice v (slice_A s hw), A_pair s.g_symm,
    A_A s.g_symm s.inv, ← pair_cut, cut_slice p hw.1]

lemma virtualTop_null (s : Setup g u p v) (hn : sq u p = 0) {h} (hf : Frame u p v h)
    (f) : virtualTop g p v f = ∑ j, (half * pair (h j) f) • h j := by
  have hs : Slice v (virtualTop g p v f) := slice_cut s.gauge _
  have ht := (symbol_eq_zero s hn hs).mp (by rw [symbol_virtualTop s, hn, zero_smul])
  rw [← hf.of_tt ht]
  simp only [writeTT, readTT, pair_tt_top s (hf.tt _)]

lemma residue (s : Setup g u p v) (hn : sq u p = 0) {h} (hf : Frame u p v h)
    {f f'} (hs : Slice p f) (hs' : Slice p f') :
    pair (raise g (rev u g f)) f' = ∑ j, half * pair f (h j) * pair f' (h j) := by
  calc
    _ = pair (virtualTop g p v f) f' := by
      rw [vt, test_slice v hs, pair_cut, test_slice v hs',
        A_rev (mul_eq_one_comm.mp s.inv)]
    _ = _ := by
      rw [virtualTop_null s hn hf, sum_pair]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_pair, pair_comm f, pair_comm f']

/-! ## Variation between kernel vectors -/

def Mod (ε : R) : EE.Rel R R where
  r _ x x' := ∃ a, x' = x + ε * a
  mono h _ := h
  zero := ⟨0, by rw [mul_zero, add_zero]⟩
  one := ⟨0, by rw [mul_zero, add_zero]⟩
  half := ⟨0, by rw [mul_zero, add_zero]⟩
  neg := by
    rintro p x _ ⟨a, rfl⟩
    exact ⟨-a, by rw [mul_neg, neg_add]⟩
  add := by
    rintro p x y _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [mul_add, add_add_add_comm]⟩
  mul := by
    rintro p q x y _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * y + (x + ε * a) * b, by ring⟩

lemma sqzero_mul {ε x y y' : R} (h : ε * ε = 0)
    (hx : (Mod ε).r 0 0 x) (hy : (Mod ε).r 0 y y') : x * y' = x * y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [zero_add, mul_add, mul_mul_mul_comm ε a ε, h, zero_mul, add_zero]

lemma symbol_tt_variation (s : Setup g u p v) (hn : sq u p = 0)
    {y z} (hy : TT u p v y) (hz : TT u p v z)
    {ε : R} (h : ε * ε = 0)
    (dg du dy dz : Mat R) (dp : Vec R)
    (hg : dg.IsSymm) (_ : du.IsSymm) (_ : dy.IsSymm) (hd : dz.IsSymm)
    (hi : (g + ε • dg) * (u + ε • du) = 1) :
    pair (z + ε • dz) (symbol (g + ε • dg) (u + ε • du)
        (p + ε • dp) (y + ε • dy)) =
      sq (u + ε • du) (p + ε • dp) * pair (raise u z) y := by
  let P := Mod ε
  let u' := u + ε • du
  let p' := p + ε • dp
  let y' := y + ε • dy
  let z' := z + ε • dz
  have U : P.mat 0 u u' := fun i j => ⟨du i j, rfl⟩
  have K : P.vec 0 p p' := fun i => ⟨dp i, rfl⟩
  have Y : P.mat 0 y y' := fun i j => ⟨dy i j, rfl⟩
  have Z : P.mat 0 z z' := fun i j => ⟨dz i j, rfl⟩
  have A' : P.mat 0 (A u z) (A u' z') :=
    P.sub_mat (P.raise U Z) (P.smul_mat (P.mul P.half (P.pair U Z)) U)
  have q : P.r 0 (sq u p) (sq u' p') := P.dotProduct K (P.mulVec U K)
  rw [hn] at q
  have G := P.gaugeSymbol U K Y
  have F := P.mulVec U (P.gaugeSymbol U K Z)
  rw [gauge_tt hy] at G
  rw [gauge_tt hz, Matrix.mulVec_zero] at F
  have err : gaugeSymbol u' p' y' ⬝ᵥ u' *ᵥ gaugeSymbol u' p' z' = 0 :=
    Finset.sum_eq_zero (fun i _ => (sqzero_mul h (G i) (F i)).trans (mul_zero _))
  rw [symbol_form (s.g_symm.add (hg.smul _)) hi _ (hz.1.1.add (hd.smul _)), err,
    mul_zero, sub_zero, ← A_tt hz]
  exact sqzero_mul h q (P.pair A' Y)

/-! ## Complementary inverse -/

local infixr:80 " ⨂₀ " => Matrix.vecMulVec

lemma outer_symm (r : Vec R) : (r ⨂₀ r).IsSymm :=
  Matrix.transpose_vecMulVec _ _

lemma outer_vec (a b x : Vec R) : (a ⨂₀ b) *ᵥ x = (b ⬝ᵥ x) • a := by
  ext
  components
  tensor_ring over ℚ

lemma pair_outer (y : Mat R) (a b : Vec R) :
    pair y (a ⨂₀ b) = a ⬝ᵥ y *ᵥ b := by
  components
  tensor_ring over ℚ

def J (r : Vec R) (e z : Mat R) : Mat R :=
  (half * pair e z) • (r ⨂₀ r)
  - sym r (e *ᵥ (z *ᵥ r))
  + (half * sq z r) • e

lemma J_symm (r : Vec R) {e : Mat R} (he : e.IsSymm) (z) : (J r e z).IsSymm :=
  (((outer_symm r).smul _).sub (sym_symm ..)).add (he.smul _)

lemma J_pair (r : Vec R) {e : Mat R} (he : e.IsSymm)
    {x y : Mat R} (hx : x.IsSymm) (hy : y.IsSymm) :
    pair (J r e x) y = pair x (J r e y) := by
  rw [pair_comm, J, J]
  simp only [pair_add, pair_sub, pair_smul, pair_outer, pair_sym hx, pair_sym hy, sq]
  rw [dotProduct_comm (e *ᵥ x *ᵥ r), dot_vec he, dotProduct_comm (x *ᵥ r),
    pair_comm e x, pair_comm e y, mul_right_comm, mul_right_comm half _ (pair y e)]
  abel

lemma slice_complement (hp : p ⬝ᵥ v = 1) (g f) : Slice v (complement g p v f) :=
  slice_cut hp _

section

variable (s : Setup g u p v)

local notation "r" => partner g p v
local notation "E" => screen g p v

lemma complement_J (g : Mat R) (p v : Vec R) (f) :
    complement g p v f = cut p v (J (partner g p v) (screen g p v) (test p v f)) := rfl

include s

lemma E_symm : (E).IsSymm :=
  s.g_symm.sub (sym_symm ..)

lemma complement_pair (_ : sq u p = 0) (f f') :
    pair (complement g p v f) f' = pair f (complement g p v f') := by
  rw [complement_J, complement_J, pair_cut, ← pair_test]
  exact J_pair r (E_symm s) (slice_test s.gauge _).1 (slice_test s.gauge _).1

lemma ray_r : u *ᵥ r = v - (half * sq g v) • (u *ᵥ p) := by
  rw [partner, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp s.inv, Matrix.one_mulVec, Matrix.mulVec_smul]

lemma E_vec (a : Vec R) :
    E *ᵥ u *ᵥ a = a - ((a ⬝ᵥ u *ᵥ r) • p + (a ⬝ᵥ u *ᵥ p) • r) := by
  rw [screen, Matrix.sub_mulVec, sym_vec, Matrix.mulVec_mulVec, s.inv, Matrix.one_mulVec,
    dot_vec (hu s) r, dot_vec (hu s) p]

lemma trace_ug : pair u g = 4 := by
  have h : IsMetric g := ⟨s.g_symm, Matrix.isUnit_det_of_right_inverse s.inv⟩
  rw [← Matrix.inv_eq_right_inv s.inv, h.pair_inv_self, Fintype.card_fin, Nat.cast_ofNat]

variable (hn : sq u p = 0)
include hn

lemma rp : r ⬝ᵥ u *ᵥ p = 1 := by
  rw [sq] at hn
  rw [dot_vec (hu s), ray_r s, dotProduct_sub, s.gauge, dotProduct_smul, hn,
    smul_zero, sub_zero]

lemma rr : r ⬝ᵥ u *ᵥ r = 0 := by
  rw [ray_r s, dotProduct_sub, dotProduct_smul, rp s hn, smul_eq_mul, mul_one,
    partner, sub_dotProduct, smul_dotProduct, s.gauge, smul_eq_mul, mul_one, dotProduct_comm, sq,
    sub_sub, ← add_mul, half_add_half, one_mul, sub_self]

lemma E_r : E *ᵥ u *ᵥ r = 0 := by
  rw [E_vec s, rr s hn, rp s hn, zero_smul, one_smul, zero_add, sub_self]

lemma E_p : E *ᵥ u *ᵥ p = 0 := by
  rw [sq] at hn
  rw [E_vec s, hn, dot_vec (hu s), rp s hn, zero_smul, one_smul, add_zero, sub_self]

lemma trace_E : pair u E = 2 := by
  rw [screen, pair_sub, trace_ug s, pair_sym (hu s), rp s hn, mul_one]
  ring

lemma gauge_E : gaugeSymbol u p E = -p := by
  rw [gaugeSymbol, E_p s hn, trace_E s hn, half_mul_two, one_smul, zero_sub]

lemma gauge_rr : gaugeSymbol u p (r ⨂₀ r) = r := by
  rw [gaugeSymbol, outer_vec, pair_outer, rr s hn, rp s hn, one_smul,
    mul_zero, zero_smul, sub_zero]

lemma gauge_screen (w : Vec R) : gaugeSymbol u p (sym r (E *ᵥ w)) = E *ᵥ w := by
  rw [gaugeSymbol, sym_vec, pair_sym (hu s), rp s hn, one_smul,
    dotProduct_comm, dot_vec (E_symm s), E_p s hn, dotProduct_zero,
    zero_smul, zero_add, dotProduct_comm, dot_vec (E_symm s), E_r s hn,
    dotProduct_zero, mul_zero, mul_zero, zero_smul, sub_zero]

omit s hn in
lemma raise_sym (hu : u.IsSymm) (p' a : Vec R) :
    raise u (sym p' a) = sym (u *ᵥ p') (u *ᵥ a) := by
  rw [raise]
  ext
  components
  tensor_ring over ℚ [hu.apply]

lemma screen_symbol (y) :
    E *ᵥ symbol g u p y *ᵥ r = -(E *ᵥ u *ᵥ gaugeSymbol u p y) := by
  rw [symbol_A s.inv, hn, zero_smul, A_sub, A_zero, zero_sub,
    A, raise_sym (hu s), Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.sub_mulVec,
    Matrix.smul_mulVec, sym_vec, dotProduct_comm (u *ᵥ p), rp s hn, one_smul,
    Matrix.mulVec_sub, Matrix.mulVec_smul, E_r s hn, smul_zero, sub_zero,
    Matrix.mulVec_add, Matrix.mulVec_smul, E_p s hn, smul_zero, zero_add]

lemma E_symbol (y) : half * pair E (symbol g u p y) = gaugeSymbol u p y ⬝ᵥ u *ᵥ p := by
  rw [symbol_form s.g_symm s.inv p (E_symm s), hn, zero_mul, gauge_E s hn, Matrix.mulVec_neg,
    dotProduct_neg, mul_neg, sub_neg_eq_add, zero_add, ← mul_assoc, half_mul_two, one_mul]

lemma r_symbol (y) : half * sq (symbol g u p y) r = -(gaugeSymbol u p y ⬝ᵥ u *ᵥ r) := by
  rw [sq, ← pair_outer, pair_comm, symbol_form s.g_symm s.inv p (outer_symm r), hn, zero_mul,
    gauge_rr s hn, zero_sub, mul_neg, ← mul_assoc, half_mul_two, one_mul]

lemma gauge_J_symbol (y) :
    gaugeSymbol u p (J r E (symbol g u p y)) = gaugeSymbol u p y := by
  have h := gaugeSymbol_linear u p
  rw [J, h.map_add, h.map_sub, h.map_smul, h.map_smul, gauge_E s hn, gauge_rr s hn,
    gauge_screen s hn, screen_symbol s hn, E_symbol s hn, r_symbol s hn, E_vec s,
    sub_neg_eq_add, neg_smul_neg]
  abel

lemma gauge_cut {y : Mat R} (hy : y.IsSymm) :
    gaugeSymbol u p (cut p v y) = gaugeSymbol u p y := by
  have h := congrArg (gaugeSymbol u p) (cut_decomp p v y hy)
  rwa [(gaugeSymbol_linear u p).map_add, gauge_sym (hu s), hn, zero_smul, add_zero] at h

lemma tt_sub_complement {y : Mat R} (hy : y.IsSymm) :
    TT u p v (cut p v y - complement g p v (symbol g u p y)) := by
  apply tt_gauge s.gauge ((slice_cut s.gauge y).sub (slice_complement s.gauge _ _))
  rw [(gaugeSymbol_linear u p).map_sub, gauge_cut s hn hy, complement_J,
    test_symbol s.g_symm s.inv p v hy, gauge_cut s hn (J_symm r (E_symm s) _),
    gauge_J_symbol s hn, sub_self]

omit hn

lemma slice_raise_tt {y} (hy : TT u p v y) : Slice p (raise u y) :=
  (A_tt hy) ▸ slice_A s hy

lemma tt_r {y} (hy : TT u p v y) : raise u y *ᵥ r = 0 := by
  rw [raise, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ray_r s,
    Matrix.mulVec_sub, hy.1.2, Matrix.mulVec_smul, hy.2.1, smul_zero, sub_zero, Matrix.mulVec_zero]

lemma pair_tt_E {y} (hy : TT u p v y) : pair (raise u y) E = 0 := by
  have h : raise u g = u := by rw [raise, mul_assoc, s.inv, mul_one]
  have ht := slice_raise_tt s hy
  rw [screen, pair_sub, pair_sym ht.1, ht.2, dotProduct_zero, mul_zero, sub_zero,
    ← pair_raise (hu s), h, pair_comm, hy.2.2]

include hn

lemma pair_tt_complement {w} (hw : TT u p v w) (f) :
    pair (raise u w) (complement g p v f) = 0 := by
  have ht := slice_raise_tt s hw
  rw [complement_J, ← pair_test, test_slice v ht, J,
    pair_add, pair_sub, pair_smul, pair_smul, pair_outer, pair_sym ht.1,
    tt_r s hw, dotProduct_zero, dotProduct_zero, pair_tt_E s hw,
    mul_zero, mul_zero, mul_zero, sub_zero, add_zero]

lemma complement_symbol {h} (hf : Frame u p v h) {y : Mat R} (hy : y.IsSymm) :
    complement g p v (symbol g u p y) = cut p v y - writeTT h (readTT u h y) := by
  have e : readTT u h (cut p v y - complement g p v (symbol g u p y)) = readTT u h y := by
    ext j
    rw [readTT, readTT, pair_sub, pair_tt_complement s hn (hf.tt j), sub_zero,
      ← pair_test, test_slice v (slice_raise_tt s (hf.tt j))]
  rw [← e, hf.of_tt (tt_sub_complement s hn hy), sub_sub_cancel]

lemma symbol_complement_pair {h} (hf : Frame u p v h) (f) {y : Mat R} (hy : y.IsSymm) :
    pair (symbol g u p (complement g p v f)) y =
      pair (test p v f - ∑ j, (half * pair (h j) f) • raise u (h j)) y := by
  rw [symbol_pair s.g_symm s.inv p (slice_complement s.gauge g f).1 hy,
    complement_pair s hn, complement_symbol s hn hf hy, pair_sub, writeTT, pair_sum,
    sub_pair, pair_test, sum_pair]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pair_smul, smul_pair, pair_comm f, readTT, mul_right_comm]

omit s hn in
lemma symm_ext {x y : Mat R} (hx : x.IsSymm) (hy : y.IsSymm)
    (h : ∀ z : Mat R, z.IsSymm → pair x z = pair y z) : x = y := by
  ext i j
  have e := h _ (sym_symm (Pi.single j 1) (Pi.single i half))
  rwa [pair_sym hx, pair_sym hy, single_dotProduct, single_dotProduct, Matrix.mulVec,
    dotProduct_single, Matrix.mulVec, dotProduct_single, mul_one, mul_one,
    ← mul_assoc, ← mul_assoc, two_mul_half, one_mul, one_mul] at e

lemma symbol_complement {h} (hf : Frame u p v h) (f) :
    symbol g u p (complement g p v f) =
      test p v f - ∑ j, (half * pair (h j) f) • raise u (h j) := by
  apply symm_ext
  · exact (symbol_slice s.g_symm s.inv p (slice_complement s.gauge g f).1).1
  · have e := fun j => (slice_raise_tt s (hf.tt j)).1
    rw [Fin.sum_univ_two]
    exact (slice_test s.gauge f).1.sub (((e 0).smul _).add ((e 1).smul _))
  · exact fun _ => symbol_complement_pair s hn hf f

end

/-! ## Frame from screen coframe -/

lemma mul_sym (y : Mat R) (a b : Vec R) :
    y * sym a b = ((y *ᵥ a) ⨂₀ b) + ((y *ᵥ b) ⨂₀ a) := by
  ext
  components
  tensor_ring over ℚ

lemma screen_tt (s : Setup g u p v) {y} (hy : TT u p v y) :
    screen g p v * raise u y * screen g p v = y := by
  have hz := slice_raise_tt s hy
  have hr : raise u y * screen g p v = raise u y * g := by
    rw [screen, mul_sub, mul_sym, hz.2, tt_r s hy,
      Matrix.zero_vecMulVec, Matrix.zero_vecMulVec, add_zero, sub_zero]
  have hl := congrArg Matrix.transpose hr
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (E_symm s).eq, s.g_symm.eq, hz.1.eq] at hl
  rw [hl, mul_assoc, hr, raise, mul_assoc _ u g, mul_eq_one_comm.mp s.inv,
    mul_one, ← mul_assoc, s.inv, one_mul]

lemma expand_two (c : Fin 2 → Vec R) {z : Mat R} (hz : z.IsSymm) :
    let e := ∑ i, c i ⨂₀ c i
    e * z * e =
      writeTT (pols c) (fun j => half * pair (pols c j) z) +
      (half * pair z e) • e := by
  dsimp
  rw [Fin.sum_univ_two, writeTT, Fin.sum_univ_two, pols, ite_eq_left rfl, pols, ite_eq_right one_ne_zero]
  generalize c 0 = a, c 1 = b
  ext
  components
  tensor_ring over ℚ [hz.apply]

lemma expand_tt (s : Setup g u p v) {c} (hc : Coframe g u p v c)
    {y} (hy : TT u p v y) :
    writeTT (pols c) (readTT u (pols c) y) = y := by
  have h := expand_two c (slice_raise_tt s hy).1
  dsimp at h
  rw [hc.sum, screen_tt s hy, pair_tt_E s hy, mul_zero, zero_smul, add_zero] at h
  simp only [pair_raise (hu s)] at h
  exact h.symm

lemma tt_pols (s : Setup g u p v) {c} (hc : Coframe g u p v c)
    (i) : TT u p v (pols c i) := by
  rw [pols]
  split
  · refine ⟨⟨(outer_symm _).sub (outer_symm _), ?_⟩, ?_, ?_⟩
    · rw [Matrix.sub_mulVec, outer_vec, outer_vec, hc.v_dot, hc.v_dot,
        zero_smul, zero_smul, sub_zero]
    · rw [Matrix.sub_mulVec, outer_vec, outer_vec, hc.ray_dot, hc.ray_dot,
        zero_smul, zero_smul, sub_zero]
    · rw [pair_sub, pair_outer, pair_outer, hc.pair, hc.pair, ite_eq_left rfl, ite_eq_left rfl, sub_self]
  · refine ⟨⟨sym_symm .., ?_⟩, ?_, ?_⟩
    · rw [sym_vec, hc.v_dot, hc.v_dot, zero_smul, zero_smul, add_zero]
    · rw [sym_vec, hc.ray_dot, hc.ray_dot, zero_smul, zero_smul, add_zero]
    · rw [pair_sym (hu s), hc.pair, ite_eq_right one_ne_zero, mul_zero]

lemma outer_raise_pair (u : Mat R) (a b c d : Vec R) :
    pair (raise u (a ⨂₀ b)) (c ⨂₀ d) =
      (c ⬝ᵥ u *ᵥ a) * (b ⬝ᵥ u *ᵥ d) := by
  rw [pair_outer, raise, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, outer_vec,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

lemma sym_outer (a b : Vec R) : sym a b = (a ⨂₀ b) + (b ⨂₀ a) := rfl

lemma frame_pols (s : Setup g u p v) (_ : sq u p = 0) {c}
    (hc : Coframe g u p v c) : Frame u p v (pols c) where
  tt := tt_pols s hc
  read i j := by
    fin_cases i <;> fin_cases j <;>
      simp [readTT, pols, sym_outer, raise_add, raise_sub, add_pair, sub_pair, pair_add, pair_sub,
        outer_raise_pair, hc.pair, one_add_one_eq_two, half_mul_two]
  of_tt := expand_tt s hc

/-! ## Oscillatory expansion -/

local notation "I" => Fin 4

lemma linChrist_center (u : Mat R) (dg dh : I → Mat R) :
    linChrist u dg 0 dh = christ u dh := by
  rw [linChrist, (linInv_linear u).map_zero, (christ_linear_left dg).map_zero, add_zero]

lemma linDChrist_center (u : Mat R) (dg : I → Mat R) (ddg dh ddh) :
    linDChrist u dg ddg 0 dh ddh = linDChrist u dg 0 0 dh ddh := by
  funext i
  rw [linDChrist, linDChrist, linChrist_center, linChrist_center]

lemma linRicci_center (u : Mat R) (dg : I → Mat R) (ddg dh ddh) :
    linRicci u dg ddg 0 dh ddh = linRicci u dg 0 0 dh ddh := by
  unfold linRicci linRiemannUp
  rw [linDChrist_center]

lemma linDensity_center (Λ μ : R) (g u : Mat R) (dg : I → Mat R) (ddg dh ddh) :
    linDensity Λ μ g u dg ddg 0 dh ddh =
      (2 * μ) • raise u (rev g u (linRicci u dg 0 0 dh ddh)) := by
  rw [linDensity, linRaise_zero, (linVol_linear μ u).map_zero,
    density, mul_zero, zero_smul, add_zero, linEinstein, smul_zero, add_zero,
    linScalar, (linInv_linear u).map_zero, zero_pair, add_zero, linRicci_center, rev]

def dh (p : Vec R) (y : Mat R) (i : I) : Mat R := p i • y

def ddh (p : Vec R) (dp : I → Vec R) (y : Mat R) (dy : I → Mat R)
    (i j : I) : Mat R := dp j i • y + p i • dy j + p j • dy i

lemma expanding (Λ μ : R) {g u : Mat R} (hg : g.IsSymm) (hi : g * u = 1)
    (dg ddg) (p : Vec R) (dp : I → Vec R) (hs : ∀ i j, dp i j = dp j i)
    {y : Mat R} (hy : y.IsSymm) (dy ddy) (e t : R) :
    linDensity Λ μ g u dg ddg (e • y)
      (fun i => e • (dy i + (t * p i) • y))
      (fun i j => e • (ddy i j +
        t • (dp i j • y + p i • dy j + p j • dy i) +
        (t ^ 2 * p i * p j) • y)) =
    e • (linDensity Λ μ g u dg ddg y dy ddy +
      (t * μ) • mid g u dg p dp y dy -
      (t ^ 2 * μ) • symbol g u p y) := by
  have h : μ • mid g u dg p dp y dy =
      linDensity Λ μ g u dg ddg 0 (dh p y) (ddh p dp y dy) := by
    rw [mid, linDensity_center, linDensity_center, mul_one, ← mul_smul, mul_comm]
    rfl
  have L := linDensity_linear Λ μ g u dg ddg
  rw [mul_smul t μ, h, ← L.smul, ← L.add, mul_smul (t ^ 2) μ,
    ← linDensity_plane Λ μ g (inverse_symm hg hi) dg ddg p hy,
    ← L.smul, ← L.sub, ← L.smul]
  simp only [smul_zero, add_zero, sub_zero]
  congr 1
  · funext i
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, dh, mul_smul]
  · funext i j
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, plane, ddh]
    rw [hs, neg_smul, smul_neg, sub_neg_eq_add, mul_assoc, mul_smul]

/-! ## Subprincipal transport -/

section

variable (u : Mat R) (dg : I → Mat R) (p : Vec R) (dp : I → Vec R)
variable (y : Mat R) (dy : I → Mat R)

local notation "Γ" => christ u dg
local notation "P" => nablaCov Γ p dp
local notation "Y" => nabla Γ y dy
local notation "d₁" => dh p y
local notation "d₂" => ddh p dp y dy

/-- Covariant second derivative of the variation jet, differentiating indices first.
The `P b a` order here results from the choice `dp b a` in `ddh`. -/
def Hess (a b : I) : Mat R :=
  P b a • y + p a • Y b + p b • Y a

local notation "T" => Hess u dg p dp y dy
local notation "D" => linDChrist u dg 0 0 d₁ d₂
local notation "C" => christ u d₁

variable (hu : u.IsSymm) (hs : ∀ i, (dg i).IsSymm) (hy : y.IsSymm)
include hu hs hy

/-- Christoffel stencil on the Hessian is the covariant derivative of the
variation of the Christoffels. -/
lemma nabla_var (i j a b : I) :
    christ u (T a) i b j =
      D a i b j + ∑ k, (Γ i a k * C k b j - Γ k a b * C i k j - Γ k a j * C i b k) := by
  rw [linDChrist, linChrist_center, linRaise_zero]
  unfold Hess nablaCov nabla christ linInv ddh dh raise
  components
  tensor_ring over ℚ [hu.apply, fun i => (hs i).apply, hy.apply]

lemma linRicci_cov (j l : I) :
    linRicci u dg 0 0 d₁ d₂ j l =
      ∑ i, (christ u (T i) i l j - christ u (T l) i i j) := by
  simp only [linRicci, contract, Matrix.of_apply, linRiemannUp, linChrist_center, Pi.add_apply,
    curl, wedge, nabla_var u dg p dp y dy hu hs hy]
  tensor_ring over ℚ [christ_symm u hs]

omit hu hs in
lemma nabla_symm (hd : ∀ i, (dy i).IsSymm) (i) : (Y i).IsSymm := by
  unfold Matrix.IsSymm nabla
  ext
  components
  tensor_ring over ℚ [hy.apply, (hd i).apply]

omit hy in
lemma stays_cov (hr : y *ᵥ u *ᵥ p = 0) (ht : stays u dg p dp y dy) (l : I) :
    y *ᵥ u *ᵥ P l + Y l *ᵥ u *ᵥ p = 0 := by
  ext j
  calc
    _ = ((dy l) *ᵥ u *ᵥ p + y *ᵥ dRay u dg p dp l) j -
        ∑ a, Γ a l j * (y *ᵥ u *ᵥ p) a := by
      unfold nablaCov nabla christ dRay linInv raise
      components
      tensor_ring over ℚ [hu.apply, fun i => (hs i).apply]
    _ = 0 := by simp only [ht l, hr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Modulo a gauge, twice the linearized Ricci here is minus the transport. -/
lemma ricci_transport (hd : ∀ i, (dy i).IsSymm)
    (hr : y *ᵥ u *ᵥ p = 0) (htr : pair u y = 0) (ht : stays u dg p dp y dy) :
    ∃ a, (2 : R) • linRicci u dg 0 0 d₁ d₂ =
      sym p a - transport u dg p dp y dy := by
  let a (j : I) := (∑ i, ∑ k, u i k * Y i j k) - pair u (Y j)
  refine ⟨a, ?_⟩
  ext j l
  calc
    _ = (sym p a - transport u dg p dp y dy) j l +
        (y *ᵥ u *ᵥ P l + Y l *ᵥ u *ᵥ p) j +
        (y *ᵥ u *ᵥ P j + Y j *ᵥ u *ᵥ p) l -
        P j l * pair u y := by
      rw [Matrix.smul_apply, linRicci_cov u dg p dp y dy hu hs hy]
      -- Contract the Hessian stencil.
      simp only [christ, a, Hess, transport, Matrix.sub_apply, Matrix.add_apply,
        Matrix.sum_apply]
      components
      tensor_ring over ℚ [hu.apply, hy.apply,
        fun i => (nabla_symm u dg y dy hy hd i).apply]
    _ = _ := by
      simp only [stays_cov u dg p dp y dy hu hs hr ht, Pi.zero_apply, add_zero,
        htr, mul_zero, sub_zero]

end

lemma mid_transport (s : Setup g u p v) (_ : sq u p = 0)
    {dg} (hs : ∀ i, (dg i : Mat R).IsSymm)
    {dp w y dy} (hw : TT u p v w) (hy : TT u p v y)
    (hd : ∀ i, (dy i : Mat R).IsSymm) (ht : stays u dg p dp y dy) :
    pair w (mid g u dg p dp y dy) =
      - pair (raise u w) (transport u dg p dp y dy) := by
  obtain ⟨a, ha⟩ := ricci_transport u dg p dp y dy (hu s) hs hy.1.1 hd hy.2.1 hy.2.2 ht
  have hw' := slice_raise_tt s hw
  change pair w (linDensity 0 1 g u dg 0 0 (dh p y) (ddh p dp y dy)) = _
  rw [linDensity_center, mul_one, ← A_rev s.inv, ← A_smul, ha, A_pair (hu s),
    A_tt hw, pair_sub, pair_sym hw'.1, hw'.2, dotProduct_zero, mul_zero, zero_sub]

lemma transport_write (u : Mat R) (dg : I → Mat R) (p : Vec R) (dp : I → Vec R)
    (h : Fin 2 → Mat R) (dh : I → Fin 2 → Mat R)
    (d : R) (dd : Vec R) (t : Lane R) (dt : I → Lane R) :
    transport u dg p dp (d • writeTT h t)
      (fun i => dd i • writeTT h t + d • (writeTT (dh i) t + writeTT h (dt i))) =
      (∑ i, (d * 2 * (u *ᵥ p) i) • writeTT h (dt i)) +
      ∑ k, t k • transport u dg p dp (d • h k)
        (fun i => dd i • h k + d • dh i k) := by
  ext
  simp only [transport, writeTT, nabla, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply]
  tensor_ring over ℚ

lemma read_sum {ι : Type} [Fintype ι] (u : Mat R) (h : Fin 2 → Mat R) (f : ι → Mat R) :
    readTT u h (∑ i, f i) = ∑ i, readTT u h (f i) :=
  map_sum (lin_readTT u h).mk' _ _

lemma mid_conn (s : Setup g u p v) (hn : sq u p = 0)
    {h} (hf : Frame u p v h) {dg} (hs : ∀ i, (dg i : Mat R).IsSymm)
    {dp y dy} (hy : TT u p v y)
    (hd : ∀ i, (dy i : Mat R).IsSymm) (ht : stays u dg p dp y dy)
    {r d} (hi : r * d = 1) (dd dh t) (dt : I → Lane R) (he : y = d • writeTT h t)
    (he' : ∀ i, dy i = dd i • writeTT h t + d • (writeTT (dh i) t + writeTT h (dt i)))
    (b j) :
    (-(half * half) * r * b) * pair (h j) (mid g u dg p dp y dy) =
      b * (∑ i, (u *ᵥ p) i * dt i j) +
      ((conn u dg p dp h dh d dd r b) *ᵥ t) j := by
  rw [mid_transport s hn hs (hf.tt j) hy hd ht]
  calc
    _ = r * b * half * readTT u h (transport u dg p dp y dy) j := by
      rw [readTT]
      ring
    _ = _ := by
      have L := lin_readTT u h
      rw [he, funext he', transport_write, L.map_add]
      simp only [read_sum, L.map_smul, hf.read_write, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, conn, Matrix.mulVec, dotProduct, Matrix.of_apply, half]
      tensor_ring over ℚ [hi]

/-! ## Rosen -/

open Rosen

lemma vec_surj (w : Vec R) : ∃ x y z, w = vec x y z := by
  refine ⟨w 0, ![w 1, w 2], w 3, ?_⟩
  funext i
  fin_cases i <;> rfl

lemma dot_vec4 (x : R) (y : Vec2 R) (z x' : R) (y' : Vec2 R) (z' : R) :
    vec x y z ⬝ᵥ vec x' y' z' = x * x' + (y ⬝ᵥ y') + z * z' := by
  rw [dotProduct, Fin.sum_univ_four, dotProduct, Fin.sum_univ_two, ← add_assoc]
  rfl

lemma vec_row (G : Mat2 R) (x y z i) :
    vec 0 (G i) 0 ⬝ᵥ vec x y z = (G *ᵥ y) i := by
  rw [dot_vec4, zero_mul, zero_mul, zero_add, add_zero]
  rfl

lemma metric_vec (G : Mat2 R) (x y z) :
    metric G *ᵥ vec x y z = vec (-z) (G *ᵥ y) (-x) := by
  funext i
  fin_cases i
  · change vec 0 0 (-1) ⬝ᵥ vec x y z = -z
    rw [dot_vec4, zero_mul, zero_dotProduct, add_zero, zero_add, neg_one_mul]
  · exact vec_row G x y z 0
  · exact vec_row G x y z 1
  · change vec (-1) 0 0 ⬝ᵥ vec x y z = -x
    rw [dot_vec4, zero_mul, zero_dotProduct, add_zero, add_zero, neg_one_mul]

lemma block_vec (G : Mat2 R) (x y z) :
    block G *ᵥ vec x y z = vec 0 (G *ᵥ y) 0 := by
  funext i
  fin_cases i
  · exact zero_dotProduct _
  · exact vec_row G x y z 0
  · exact vec_row G x y z 1
  · exact zero_dotProduct _

variable {Γ G : Mat2 R}

lemma metric_symm (h : Γ.IsSymm) : (metric Γ).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  · exact h.apply 0 1
  · exact h.apply 1 0

lemma setup_rosen (hg : Γ.IsSymm) (hi : Γ * G = 1) {l il} (hl : il * l = 1) (v) :
    Setup (metric Γ) (metric G) (mom G v l) (gauge il) where
  g_symm := metric_symm hg
  inv := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨x, y, z, h⟩ := vec_surj (Pi.single i (1 : R))
    rw [h, ← Matrix.mulVec_mulVec, metric_vec, metric_vec, Matrix.mulVec_mulVec,
      hi, Matrix.one_mulVec, Matrix.one_mulVec, neg_neg, neg_neg]
  gauge := by
    rw [mom, gauge, smul_dotProduct, dot_vec4, dotProduct_zero, mul_zero, add_zero, add_zero,
      one_mul, smul_eq_mul, mul_comm, hl]

lemma ray (G : Mat2 R) (v l) :
    metric G *ᵥ mom G v l = l • vec (-omega G v) (G *ᵥ v) (-1) := by
  rw [mom, Matrix.mulVec_smul, metric_vec]

lemma sq_rosen (G : Mat2 R) (v l) : sq (metric G) (mom G v l) = 0 := by
  rw [sq, ray, mom, smul_dotProduct, dotProduct_smul, dot_vec4, omega, half]
  tensor_ring over ℚ

variable {pol : Mat2 R}

lemma raised_co (hi : Γ * G = 1) (pol : Mat2 R) (v i) :
    metric G *ᵥ co Γ pol v i = vec (-(polᵀ i ⬝ᵥ v)) (polᵀ i) 0 := by
  simp only [co, metric_vec, neg_zero]
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hi, Matrix.one_mulVec]

lemma partner_rosen (Γ : Mat2 R) (p il) :
    partner (metric Γ) p (gauge il) = vec 0 0 (-il) := by
  rw [partner, sq, gauge, metric_vec, neg_zero, Matrix.mulVec_zero, dot_vec4,
    mul_zero, dotProduct_zero, zero_mul, add_zero, add_zero, mul_zero, zero_smul, sub_zero]

lemma bilinear_ext {x y : Mat R}
    (h : ∀ a b c d e f, vec a b c ⬝ᵥ x *ᵥ vec d e f = vec a b c ⬝ᵥ y *ᵥ vec d e f) :
    x = y := by
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  obtain ⟨a, b, c, hi⟩ := vec_surj (Pi.single i (1 : R))
  obtain ⟨d, e, f, hj⟩ := vec_surj (Pi.single j (1 : R))
  have hh := h a b c d e f
  rwa [← hi, ← hj, single_dotProduct, single_dotProduct, one_mul, one_mul] at hh

lemma pol_complete (hi : Γ * G = 1) (hp : polᵀ * Γ * pol = 1)
    (i j) : ∑ k, pol i k * pol j k = G i j := by
  have h := mul_eq_one_comm.mp hp
  have e : pol * polᵀ = G := calc
    _ = pol * (polᵀ * Γ) * G := by rw [mul_assoc pol, mul_assoc, hi, mul_one]
    _ = _ := by rw [h, one_mul]
  exact congrFun (congrArg (fun x : Mat2 R => x i) e) j

lemma block_inv (hi : Γ * G = 1) (i j) :
    ∑ k, Γ i k * G k j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, hi, Matrix.one_apply]

lemma co_sum (hg : Γ.IsSymm) (hi : Γ * G = 1) (hp : polᵀ * Γ * pol = 1)
    {l il} (hl : il * l = 1) (v) :
    ∑ i, co Γ pol v i ⨂₀ co Γ pol v i = screen (metric Γ) (mom G v l) (gauge il) := by
  apply bilinear_ext
  intro a b c d e f
  rw [Matrix.sum_mulVec, dotProduct_sum, screen, partner_rosen, mom, Matrix.sub_mulVec,
    metric_vec, sym_vec]
  simp only [outer_vec, co, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_dotProduct,
    dot_vec4, omega]
  components
  tensor_ring over ℚ [hg.apply, (inverse_symm hg hi).apply, pol_complete hi hp, block_inv hi, hl]

lemma coframe_rosen (hg : Γ.IsSymm) (hi : Γ * G = 1) (hp : polᵀ * Γ * pol = 1)
    {l il} (hl : il * l = 1) (v) :
    Coframe (metric Γ) (metric G) (mom G v l) (gauge il) (co Γ pol v) where
  v_dot i := by
    simp only [co, gauge, dot_vec4, zero_mul, dotProduct_zero, mul_zero, add_zero]
  ray_dot i := by
    rw [dot_vec (metric_symm (inverse_symm hg hi)), raised_co hi, mom, smul_dotProduct,
      dot_vec4, mul_zero, add_zero, one_mul, dotProduct_comm, neg_add_cancel, smul_zero]
  pair i j := by
    rw [raised_co hi, ← Matrix.one_apply, ← hp]
    simp only [co, dot_vec4]
    components
    tensor_ring over ℚ [hg.apply]
  sum := co_sum hg hi hp hl v

/-! ### Parallel transport -/

def sigma : Vec R := vec 0 0 1

lemma atS_smul {M : Type} [AddCommGroup M] [Module R M] (a : M) (i) :
    atS a i = (sigma i : R) • a := by
  have h : sigma i = if i = 3 then (1 : R) else 0 := by fin_cases i <;> rfl
  rw [h, atS]
  split
  · rw [one_smul]
  · rw [zero_smul]

/-- Covariant derivative for jets varying only with `s`. -/
def cov (u H : Mat R) (w w' : Vec R) : Mat R :=
  Matrix.of (nablaCov (christ u (atS H)) w (atS w'))

lemma cov_formula (hu : u.IsSymm) (H : Mat R) (w w' : Vec R) :
    cov u H w w' =
      sigma ⨂₀ w' -
      (half : R) • (sym sigma (H *ᵥ u *ᵥ w) - (sigma ⬝ᵥ u *ᵥ w) • H) := by
  ext
  simp only [cov, Matrix.of_apply, nablaCov, christ, atS_smul (R := R)]
  components
  tensor_ring over ℚ [hu.apply]

lemma transport_pols (u H : Mat R) (p p' : Vec R)
    (c c' : Fin 2 → Vec R) (d d' : R) (j) :
    let k := u *ᵥ p
    transport u (atS H) p (atS p') (d • pols c j)
        (fun i => atS d' i • pols c j + d • atS (dPols c c') i j) =
      (2 * (sigma ⬝ᵥ k) * d' + pair u (cov u H p p') * d) • pols c j +
      (2 * d) • dPols c (fun a => k ᵥ* cov u H (c a) (c' a)) j := by
  dsimp [transport]
  change _ + pair u (cov u H p p') • _ = _
  generalize u *ᵥ p = k, pair u (cov u H p p') = q
  ext
  simp only [atS_smul (R := R), Pi.smul_apply]
  unfold pols dPols
  split <;>
    simp only [nabla, cov, Matrix.of_apply, nablaCov, atS_smul (R := R), Matrix.vecMul,
      dotProduct, sym, Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply] <;>
    tensor_ring! over ℚ

lemma parallel_rosen (hg : Γ.IsSymm) (hi : Γ * G = 1) {Γ' : Mat2 R} (hd : Γ'.IsSymm)
    (pol : Mat2 R) (v l i) :
    ((metric G *ᵥ mom G v l) ᵥ* cov (metric G) (block Γ') (co Γ pol v i)
      (dCo Γ pol v Γ' (evolve G Γ' pol) i)) = 0 := by
  have hu := metric_symm (inverse_symm hg hi)
  suffices h : ∀ x y z, metric G *ᵥ mom G v l ⬝ᵥ
      cov (metric G) (block Γ') (co Γ pol v i)
      (dCo Γ pol v Γ' (evolve G Γ' pol) i) *ᵥ vec x y z = 0 by
    ext j
    obtain ⟨x, y, z, e⟩ := vec_surj (Pi.single j (1 : R))
    specialize h x y z
    rwa [← e, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at h
  intro x y z
  rw [cov_formula hu, raised_co hi, ray]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, outer_vec, sym_vec, dotProduct_sub,
    dotProduct_add, smul_dotProduct, dotProduct_smul, sigma, dCo, evolve, block_vec, dot_vec4]
  components
  tensor_ring over ℚ [hg.apply, (inverse_symm hg hi).apply, hd.apply, block_inv hi]

lemma trace_block (G Γ' : Mat2 R) : pair (metric G) (block Γ') = pair G Γ' := by
  simp [pair, metric, block, vec, Fin.sum_univ_two, Fin.sum_univ_four]

lemma div_rosen (h : G.IsSymm) (Γ' : Mat2 R) (v l) :
    pair (metric G) (cov (metric G) (block Γ') (mom G v l) (dMom G Γ' v l)) =
      2 * (sigma ⬝ᵥ metric G *ᵥ mom G v l) * slope G Γ' := by
  have hu := metric_symm h
  rw [cov_formula hu, pair_sub, pair_outer, dot_vec hu, pair_smul, pair_sub, pair_sym hu,
    pair_smul, trace_block, sigma, metric_vec, dMom, ray, Matrix.mulVec_smul, block_vec,
    Matrix.mulVec_zero]
  simp only [smul_dotProduct, dotProduct_smul, dot_vec4, slope, half,
    dotProduct_zero, zero_dotProduct]
  tensor_ring over ℚ

lemma dPols_zero (c : Fin 2 → Vec R) (j) : dPols c (fun _ => 0) j = 0 := by
  unfold dPols
  split <;> simp [sym_outer]

lemma conn_rosen {Γ G pol Γ' : Mat2 R} (hg : Γ.IsSymm) (hi : Γ * G = 1)
    (_ : polᵀ * Γ * pol = 1) (hd : Γ'.IsSymm) (v l d r b) :
    conn (metric G) (atS (block Γ')) (mom G v l) (atS (dMom G Γ' v l))
      (pols (co Γ pol v)) (atS (dPols (co Γ pol v)
        (dCo Γ pol v Γ' (evolve G Γ' pol))))
      d (atS (-slope G Γ' * d)) r b = 0 := by
  ext i j
  simp only [conn, Matrix.of_apply, transport_pols, parallel_rosen hg hi hd, dPols_zero,
    div_rosen (inverse_symm hg hi), Matrix.zero_apply]
  rw [neg_mul, mul_neg, ← mul_assoc _ _ d, neg_add_cancel, zero_smul, smul_zero, add_zero,
    (lin_readTT ..).map_zero, Pi.zero_apply, mul_zero]

/-! ## Assembly -/

public theorem provider : Theory where
  slice_cut := slice_cut
  cut_slice := cut_slice
  pair_cut := pair_cut
  cut_decomp := cut_decomp
  test_decomp := test_decomp
  symbol_pair := symbol_pair
  symbol_gauge := symbol_gauge
  symbol_slice := symbol_slice
  symbol_cut := symbol_cut
  test_symbol := test_symbol
  symbol_virtualTop := symbol_virtualTop
  virtualTop_symbol := virtualTop_symbol
  symbol_virtual := symbol_virtual
  virtual_symbol := virtual_symbol
  slice_virtual := slice_virtual
  virtual_pair := virtual_pair
  symbol_eq_zero := symbol_eq_zero
  pair_tt_symbol := pair_tt_symbol
  slice_complement := slice_complement
  complement_pair := complement_pair
  tt_sub_complement := tt_sub_complement
  pair_tt_complement := pair_tt_complement
  frame_pols := frame_pols
  complement_symbol := complement_symbol
  symbol_complement := symbol_complement
  symbol_zero_iff_gauge := symbol_zero_iff_gauge
  virtualTop_null := virtualTop_null
  residue := residue
  symbol_tt_variation := symbol_tt_variation
  mid_transport := mid_transport
  expanding := expanding
  mid_conn := mid_conn
  setup_rosen := setup_rosen
  sq_rosen := sq_rosen
  coframe_rosen := coframe_rosen
  conn_rosen := conn_rosen

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.SW.Proof.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Proof
