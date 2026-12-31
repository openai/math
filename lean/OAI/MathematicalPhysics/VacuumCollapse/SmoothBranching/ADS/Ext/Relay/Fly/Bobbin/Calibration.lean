module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shaft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Calibration by literal estimates

From `Engine`: the switch to unit measurements produces very
stable torque readings despite narrow tile bands. Here we get
all the way up through quantitative calibration estimates.

* `Couple`: stability to order ε, with cost.
* `Sound` diagrams: well conditioned. `Close` pairs: also
  stability of entries.
* `Strip` assumptions even before matching. `Valid`:
  all inputs for pointwise estimates. `Link`: for stability.
* `Valid.sound` — valid inputs lead to sound torque diagrams,
  and links to close pairs of diagrams.
* Heading, gradient and explicit gap formulas — including
  costed stability for links. Stability of many more than
  just the quantities in the sharp-motion test.
* `seat`, `resolution` and `tracks`: calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open scoped KSolve ZoomCalc.KRing
open Ultra Set ZoomCalc DSL Geod
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise T.Glide.Swift

-- Invoke ksolve with the rates on scene scales.

local macro "sb_scene" c:ident " [" t:term,* "]" : tactic =>
  `(tactic| ksolve (dial := ($c).base.dial) [$t,*])

/-!
## Coupling

A small literal stability calculus.
-/

section
open scoped KArith

variable [Zoom]
open ZoomCalc.Cart ZoomCalc.BigZ

section
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {ε p q : K}

/-- Lipschitz certificate; no floor on ε. -/
structure Couple (ε p : K) (x y : A) : Prop where
  ok : 0 ≤ ε
  left : size x ≤ p
  right : size y ≤ p
  error : size (x - y) ≤ p * ε

namespace Couple

variable {x x' y y' : A}

theorem mono (h : Couple ε p x y) (hp : p ≤ q) : Couple ε q x y :=
  ⟨h.ok, h.left.trans hp, h.right.trans hp, h.error.trans (mul_le_mul_of_nonneg_right hp h.ok)⟩

variable [GenericTheory]

theorem nn (h : Couple ε p x y) : 0 ≤ p := (size_nonneg _).trans h.left

theorem same (ok : 0 ≤ ε) (h : size x ≤ p) : Couple ε p x x := by
  refine ⟨ok, h, h, ?_⟩
  rw [sub_self, size_zero]
  exact mul_nonneg ((size_nonneg _).trans h) ok

theorem neg (h : Couple ε p x y) : Couple ε p (-x) (-y) := by
  refine ⟨h.ok, (size_neg _).trans_le h.left, (size_neg _).trans_le h.right, ?_⟩
  rw [neg_sub_neg, size_sub_rev]
  exact h.error

theorem add (h : Couple ε p x x') (g : Couple ε q y y') : Couple ε (p + q) (x + y) (x' + y') := by
  refine ⟨h.ok, (size_add_le ..).trans (add_le_add h.left g.left),
    (size_add_le ..).trans (add_le_add h.right g.right), ?_⟩
  rw [add_mul, add_sub_add_comm]
  exact (size_add_le ..).trans (add_le_add h.error g.error)

theorem sub (h : Couple ε p x x') (g : Couple ε q y y') : Couple ε (p + q) (x - y) (x' - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add g.neg

theorem pair {y y' : B} (h : Couple ε p x x') (g : Couple ε p y y') :
    Couple ε p (x, y) (x', y') :=
  ⟨h.ok, size_prod_le h.left g.left, size_prod_le h.right g.right, size_prod_le h.error g.error⟩

theorem fst {x y : A × B} (h : Couple ε p x y) : Couple ε p x.1 y.1 :=
  ⟨h.ok, (size_fst_le x).trans h.left, (size_fst_le y).trans h.right,
    (size_fst_le (x - y)).trans h.error⟩

theorem snd {x y : A × B} (h : Couple ε p x y) : Couple ε p x.2 y.2 :=
  ⟨h.ok, (size_snd_le x).trans h.left, (size_snd_le y).trans h.right,
    (size_snd_le (x - y)).trans h.error⟩

theorem sum {ι : Type} [Fintype ι] {x y : ι → A} (ok : 0 ≤ ε)
    (h : ∀ i, Couple ε p (x i) (y i)) :
    Couple ε (Fintype.card ι * p) (∑ i, x i) (∑ i, y i) := by
  refine ⟨ok, size_sum_le_of_le (fun i _ => (h i).left),
    size_sum_le_of_le (fun i _ => (h i).right), ?_⟩
  rw [← Finset.sum_sub_distrib, mul_assoc]
  exact size_sum_le_of_le (fun i _ => (h i).error)

theorem smul {x x' : K} (h : Couple ε p x x') (g : Couple ε q y y') :
    Couple ε (2 * (p * q)) (x • y) (x' • y') := by
  have m {v : K} {z : A} {p q : K} (h : size v ≤ p) (g : size z ≤ q) :
      size (v • z) ≤ p * q := by
    rw [size_smul, ← size_k]
    exact mul_le_mul h g (size_nonneg _) ((size_nonneg _).trans h)
  have d : p * q ≤ 2 * (p * q) := by karith [h.nn * g.nn]
  refine ⟨h.ok, (m h.left g.left).trans d, (m h.right g.right).trans d, ?_⟩
  rw [← sub_add_sub_cancel (x • y) (x' • y), ← sub_smul, ← smul_sub]
  exact ((size_add_le ..).trans (add_le_add (m h.error g.left) (m h.right g.error))).trans
    (by karith)

end Couple
end

namespace Couple

variable [GenericTheory] {ε p q : K}
section
variable {x x' y y' : K}

theorem iff : Couple ε p x y ↔ 0 ≤ ε ∧ |x| ≤ p ∧ |y| ≤ p ∧ |x - y| ≤ p * ε := by
  simp only [← size_k]
  exact ⟨fun h => ⟨h.ok, h.left, h.right, h.error⟩, fun ⟨h, u, v, w⟩ => ⟨h, u, v, w⟩⟩

theorem abs_left (h : Couple ε p x y) : |x| ≤ p := (iff.mp h).2.1
theorem abs_error (h : Couple ε p x y) : |x - y| ≤ p * ε := (iff.mp h).2.2.2

theorem const (ok : 0 ≤ ε) (h : |x| ≤ p) : Couple ε p x x := same ok ((size_k _).trans_le h)

theorem one (ok : 0 ≤ ε) : Couple ε 1 (1 : K) 1 := const ok (abs_one.le)

theorem mul (h : Couple ε p x x') (g : Couple ε q y y') :
    Couple ε (2 * (p * q)) (x * y) (x' * y') := h.smul g

theorem sq (h : Couple ε p x y) : Couple ε (2 * (p * p)) (x ^ 2) (y ^ 2) := by
  rw [_root_.sq, _root_.sq]; exact h.mul h

theorem inv (h : Couple ε p x y) (s : 0 < q) (l : q ≤ |x|) (r : q ≤ |y|) :
    Couple ε (p / q ^ 2) x⁻¹ y⁻¹ := by
  have m := l.trans h.abs_left
  have b {z} (g : q ≤ |z|) : |z⁻¹| ≤ p / q ^ 2 := by ksolve [s, m, g]
  refine iff.mpr ⟨h.ok, b l, b r, ?_⟩
  rw [inv_sub_inv (abs_pos.mp (s.trans_le l)) (abs_pos.mp (s.trans_le r)),
    abs_div, abs_mul, abs_sub_comm]
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg h.nn h.ok) h.abs_error (sq_pos_of_pos s)
    (by rw [_root_.sq]; exact mul_le_mul l r s.le (abs_nonneg _))

theorem div {d} (h : Couple ε p x x') (g : Couple ε q y y')
    (s : 0 < d) (l : d ≤ |y|) (r : d ≤ |y'|) :
    Couple ε (2 * (p * (q / d ^ 2))) (x / y) (x' / y') := by
  rw [div_eq_mul_inv x, div_eq_mul_inv x']
  exact h.mul (g.inv s l r)

theorem half (h : Couple ε p x y) : Couple ε p (x / 2) (y / 2) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (h.mul (const h.ok (show |(2 : K)⁻¹| ≤ 1 / 2 by ksolve []))).mono (by karith)

end

section
variable {n : ℕ} {A A' B B' : Matrix (Fin n) (Fin n) K}

theorem entry (h : Couple ε p A A') (i j) : Couple ε p (A i j) (A' i j) :=
  ⟨h.ok, (size_entry_le A i j).trans h.left, (size_entry_le A' i j).trans h.right,
   (size_entry_le (A - A') i j).trans h.error⟩

theorem row (h : Couple ε p A A') (i) : Couple ε p (A i) (A' i) :=
  ⟨h.ok, (size_row_le A i).trans h.left, (size_row_le A' i).trans h.right,
   (size_row_le (A - A') i).trans h.error⟩

theorem transpose (h : Couple ε p A A') : Couple ε p Aᵀ A'ᵀ :=
  ⟨h.ok, (size_transpose _).trans_le h.left, (size_transpose _).trans_le h.right,
   (size_transpose (A - A')).trans_le h.error⟩

theorem col (h : Couple ε p A A') (i) : Couple ε p (A.col i) (A'.col i) :=
  h.transpose.row i

theorem matrix [NeZero n] (h : ∀ i j, Couple ε p (A i j) (A' i j)) : Couple ε p A A' :=
  ⟨(h 0 0).ok, size_matrix_le_iff.mpr fun i j => (h i j).left,
   size_matrix_le_iff.mpr fun i j => (h i j).right,
   size_matrix_le_iff.mpr fun i j => (h i j).error⟩

theorem matmul [NeZero n] (h : Couple ε p A A') (g : Couple ε q B B') :
    Couple ε (n * (2 * (p * q))) (A * B) (A' * B') := by
  refine matrix fun i j => ?_
  simpa only [Fintype.card_fin, Matrix.mul_apply] using
    sum h.ok (fun k => (h.entry i k).mul (g.entry k j))

theorem mix {a a' b b' : Mat2 K} (h : Couple ε p a a') (g : Couple ε q b b') :
    Couple ε (16 * p ^ 2 * q) (mix a b) (mix a' b') :=
  ((h.transpose.matmul g).matmul h).mono (by simp only [Nat.cast_ofNat]; karith)

private theorem prod {ι : Type} {x y : ι → K} (ok : 0 ≤ ε) (s : Finset ι)
    (h : ∀ i, Couple ε p (x i) (y i)) :
    Couple ε ((2 * p) ^ s.card) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one ok
  | insert i s hn ih =>
    rw [Finset.prod_insert hn, Finset.prod_insert hn, Finset.card_insert_of_notMem hn,
      pow_succ', mul_assoc]
    exact (h i).mul ih

theorem det (h : Couple ε p A A') : Couple ε (n.factorial * (2 * p) ^ n) A.det A'.det := by
  rw [Matrix.det_apply, Matrix.det_apply,
    show n.factorial = Fintype.card (Equiv.Perm (Fin n)) by
      rw [Fintype.card_perm, Fintype.card_fin]]
  refine sum h.ok fun σ => ?_
  have k := prod h.ok Finset.univ (fun i => h.entry (σ i) i)
  rw [Finset.card_univ, Fintype.card_fin] at k
  rcases Int.units_eq_one_or σ.sign with u|u <;> simp [u]
  · exact k
  · exact k.neg

theorem adjugate [NeZero n] (h : Couple ε p A A') (hp : 1 ≤ p) :
    Couple ε (n.factorial * (2 * p) ^ n) A.adjugate A'.adjugate := by
  refine matrix fun i j => ?_
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  refine det (matrix fun k l => ?_)
  rw [Matrix.updateRow_apply, Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    exact const h.ok (by split <;> ksolve [hp])
  · exact h.entry k l

theorem inverse [NeZero n] (h : Couple ε p A A') (hp : 1 ≤ p)
    (s : 0 < q) (l : q ≤ |A.det|) (r : q ≤ |A'.det|) :
    Couple ε (2 * ((n.factorial * (2 * p) ^ n) / q ^ 2 * (n.factorial * (2 * p) ^ n)))
      A⁻¹ A'⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact (h.det.inv s l r).smul (h.adjugate hp)

end

section
variable {A A' : Matrix (Fin 2) (Fin 2) K}

theorem det2 (h : Couple ε p A A') :
    Couple ε (2 * (2 * p) ^ 2) A.det A'.det := by
  have u := h.det
  rw [show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat] at u
  exact u

theorem inverse2 (h : Couple ε p A A') (hp : 1 ≤ p)
    (s : 0 < q) (l : q ≤ |A.det|) (r : q ≤ |A'.det|) :
    Couple ε (2 * ((2 * (2 * p) ^ 2) / q ^ 2 * (2 * (2 * p) ^ 2)))
      A⁻¹ A'⁻¹ := by
  have u := h.inverse hp s l r
  rw [show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat] at u
  exact u

end

section
variable {A A' : Matrix (Fin 4) (Fin 4) K}

theorem det4 (h : Couple ε p A A') :
    Couple ε (24 * (2 * p) ^ 4) A.det A'.det := by
  have u := h.det
  rw [show Nat.factorial 4 = 24 from rfl, Nat.cast_ofNat] at u
  exact u

theorem inverse4 (h : Couple ε p A A') (hp : 1 ≤ p)
    (s : 0 < q) (l : q ≤ |A.det|) (r : q ≤ |A'.det|) :
    Couple ε (2 * ((24 * (2 * p) ^ 4) / q ^ 2 * (24 * (2 * p) ^ 4)))
      A⁻¹ A'⁻¹ := by
  have u := h.inverse hp s l r
  rw [show Nat.factorial 4 = 24 from rfl, Nat.cast_ofNat] at u
  exact u

end

end Couple

end

/-!
## Stability of torque diagrams

Literal estimates.
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

namespace Scene

variable (c : Scene)

/-- A small allowance and its reciprocal. -/
abbrev tiny (q : ℚ) := c.h.d ^ s q
abbrev B (q : ℚ) := (c.tiny q)⁻¹

theorem tiny_pos (q : ℚ) : 0 < c.tiny q := pow_pos c.base.dial.1 _

/-- Well-conditioned input torque diagram. This is **before**
taking chirps with the rather smaller scales Q and P. -/
structure Sound (d : Diagram) : Prop where
  lo : size d.lo ≤ c.B 604
  lo_det : c.tiny 604 ≤ |d.lo.det|
  D : size d.D ≤ c.B 604
  twist : |d.twist| ≤ c.B 604
  twist_ne : c.tiny 604 ≤ |d.twist|
  b : c.tiny 604 ≤ d.b ∧ d.b ≤ c.B 604
  G : size d.G ≤ c.B 604
  G' : size d.G' ≤ c.B 604
  det : c.tiny 604 ≤ d.F.det
  diag : c.tiny 604 ≤ d.F 0 0
  torque : c.tiny 604 ≤ d.torque
  symm : d.G.IsSymm
  col : d.D.col 1 = d.lo.col 0

/-- Gluing two well-conditioned torque diagrams for comparison. -/
structure Close (ε : K) (d d' : Diagram) : Prop where
  left : c.Sound d
  right : c.Sound d'
  lo : Couple ε (c.B 604) d.lo d'.lo
  D : Couple ε (c.B 604) d.D d'.D
  twist : Couple ε (c.B 604) d.twist d'.twist
  b : Couple ε (c.B 604) d.b d'.b
  G : Couple ε (c.B 604) d.G d'.G
  G' : Couple ε (c.B 604) d.G' d'.G'

variable {c} {d d' : Diagram} {ε : K}

theorem Sound.lo_ne (h : c.Sound d) : d.lo.det ≠ 0 :=
  abs_pos.mp ((c.tiny_pos _).trans_le h.lo_det)

theorem Sound.b_abs (h : c.Sound d) : |d.b| ≤ c.B 604 := by sb_scene c [h.b]

variable [GenericTheory]

theorem Sound.self (h : c.Sound d) : c.Close 0 d d :=
  ⟨h, h, .same le_rfl h.lo, .same le_rfl h.D, .const le_rfl h.twist, .const le_rfl h.b_abs,
    .same le_rfl h.G, .same le_rfl h.G'⟩

namespace Close
variable (h : c.Close ε d d')
include h

omit [GenericTheory] in
theorem ok : 0 ≤ ε := h.lo.ok

theorem linv : Couple ε (c.B 604.1) d.lo⁻¹ d'.lo⁻¹ :=
  (h.lo.inverse2 (by sb_scene c []) (c.tiny_pos _) h.left.lo_det h.right.lo_det).mono
    (by sb_scene c [])

theorem H : Couple ε (c.B 604.2) d.H d'.H :=
  (h.linv.matmul h.D).mono (by rw [Nat.cast_ofNat]; sb_scene c [])

theorem F : Couple ε (c.B 604.3) d.F d'.F :=
  (h.H.mix h.G).mono (by sb_scene c [])

theorem F' : Couple ε (c.B 604.3) d.F' d'.F' :=
  (h.H.mix h.G').mono (by sb_scene c [])

theorem gamma : Couple ε (c.B 604.3) d.gamma d'.gamma :=
  (h.linv.mix h.G).mono (by sb_scene c [])

theorem gamma' : Couple ε (c.B 604.3) d.gamma' d'.gamma' :=
  (h.linv.mix h.G').mono (by sb_scene c [])

theorem torque : Couple ε (c.B 604.4) d.torque d'.torque :=
  (((h.F.entry _ _).mul (h.F'.entry _ _)).sub ((h.F.entry _ _).mul (h.F'.entry _ _))).mono
    (by sb_scene c [])

theorem shear : Couple ε (c.B 604.4) d.shear d'.shear :=
  ((h.F.entry _ _).div (h.F.entry _ _) (c.tiny_pos _)
    (h.left.diag.trans (le_abs_self _)) (h.right.diag.trans (le_abs_self _))).mono
    (by sb_scene c [])

end Close

namespace Sound

variable (h : c.Sound d)
include h

theorem Gdet : c.tiny 604.4 ≤ d.G.det := by
  sb_scene c [h.det, d.det_F, h.self.H.det2.abs_left]

theorem G00 : c.tiny 604.4 ≤ d.G 0 0 := by
  rw [← d.diag_F h.lo_ne h.col]
  sb_scene c [h.det, h.diag, (h.self.F.entry 0 0).abs_left, Diagram.diag_prod (d.symm_F h.symm)]

theorem G11 : c.tiny 604.5 ≤ d.G 1 1 := by
  sb_scene c [h.Gdet, h.G00, (h.self.G.entry 0 0).abs_left, Diagram.diag_prod h.symm]

theorem gamma_det : c.tiny 604.5 ≤ d.gamma.det := by
  rw [d.det_gamma]
  sb_scene c [h.Gdet, h.self.lo.det2.abs_left, h.lo_det]

theorem gamma_inv : size d.gamma⁻¹ ≤ c.B 605 := by
  have j := h.gamma_det.trans (le_abs_self _)
  exact (h.self.gamma.inverse2 (by sb_scene c []) (c.tiny_pos _) j j).left.trans
    (by sb_scene c [])

theorem gamma_00 {ct : K} (k : d.lo = !![0, ct; 1, 0]) : c.tiny 605 ≤ d.gamma 0 0 := by
  have p : d.gamma 0 0 = d.G 1 1 / d.lo.det ^ 2 := by
    rw [Diagram.gamma, mix, k, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    kring
  rw [p]
  sb_scene c [h.G11, h.self.lo.det2.abs_left, h.lo_det]

theorem shape : c.tiny 605 ≤ d.shape := by
  unfold Diagram.shape
  have b : c.tiny 604.6 ≤ d.b ^ 2 * d.G 0 0 := by sb_scene c [h.b.1, h.G00]
  sb_scene c [b, h.Gdet, h.self.G.det2.abs_left]

theorem gap : c.tiny 605 ≤ d.gap := by
  unfold Diagram.gap
  have a : c.tiny 604.2 ≤ d.b ^ 2 * d.twist ^ 2 := by sb_scene c [h.b.1, h.twist_ne]
  have b : c.tiny 604.6 ≤ d.b ^ 2 * d.twist ^ 2 * d.G 1 1 := by sb_scene c [a, h.G11]
  sb_scene c [b, h.Gdet, h.self.G.det2.abs_left]

theorem charge : c.tiny 607.1 ≤ d.charge c.Q := by
  unfold Diagram.charge Q
  sb_scene c [h.diag, h.det, h.self.F.det2.abs_left]

theorem rate : c.tiny 606.1 ≤ d.rate c.P := by
  unfold Diagram.rate P
  sb_scene c [h.diag, h.torque, (h.self.F.entry 0 0).abs_left]

end Sound

namespace Close

variable (h : c.Close ε d d')
include h

theorem shape : Couple ε (c.B 605) d.shape d'.shape :=
  ((h.b.sq.mul (h.G.entry _ _)).div h.G.det2 (c.tiny_pos _)
    (h.left.Gdet.trans (le_abs_self _)) (h.right.Gdet.trans (le_abs_self _))).mono
    (by sb_scene c [])

theorem gap : Couple ε (c.B 605) d.gap d'.gap :=
  (((h.b.sq.mul h.twist.sq).mul (h.G.entry _ _)).div h.G.det2 (c.tiny_pos _)
    (h.left.Gdet.trans (le_abs_self _)) (h.right.Gdet.trans (le_abs_self _))).half.mono
    (by sb_scene c [])

theorem Q : Couple ε (c.tiny 607) c.Q c.Q :=
  .const h.ok (abs_of_pos c.q_pos).le

theorem P : Couple ε (c.tiny 606) c.P c.P :=
  .const h.ok (abs_of_pos c.p_pos).le

theorem charge : Couple ε (c.tiny 606.9) (d.charge c.Q) (d'.charge c.Q) :=
  ((h.Q.mul (h.F.entry _ _)).div h.F.det2 (c.tiny_pos _)
    (h.left.det.trans (le_abs_self _)) (h.right.det.trans (le_abs_self _))).half.mono
    (by sb_scene c [])

theorem rate : Couple ε (c.tiny 605.9) (d.rate c.P) (d'.rate c.P) :=
  ((h.P.mul h.torque).div (h.F.entry _ _).sq (c.tiny_pos 604.1)
    (by sb_scene c [h.left.diag]) (by sb_scene c [h.right.diag])).mono (by sb_scene c [])

theorem tilt : Couple ε 1 (d.tilt c.P) (d'.tilt c.P) :=
  (h.P.mul h.shear).mono (by sb_scene c [])

theorem gain : Couple ε 1 (d.gain c.Q c.P) (d'.gain c.Q c.P) :=
  (h.charge.div h.rate (c.tiny_pos _) (h.left.rate.trans (le_abs_self _))
    (h.right.rate.trans (le_abs_self _))).mono (by sb_scene c [])

end Close

theorem Sound.gain (h : c.Sound d) : c.tiny 607.2 ≤ d.gain c.Q c.P := by
  unfold Diagram.gain
  sb_scene c [h.charge, h.rate, h.self.rate.abs_left]

end Scene

end

/-!
## Comparing axes

For sharp stability of the glider torque reading we need
Lipschitz motion of CT, the Killing tail coordinate.
Reconstruct it from the exact twist formula.
-/

section

variable [Zoom]
open T.Glide Filter ZoomCalc.Cart

namespace Scene
variable [Request] [Design] [Block] (c : Scene)

abbrev height (r : Roll) := c.rise r.a.1
abbrev axial (r : Roll) := c.p.axial (c.height r)
abbrev kappa := c.h.ann.vz / c.h.ann.ut
abbrev j (r : Roll) := (c.d r).j r.a.1 0

theorem kappa_range : Between (c.B 603) c.kappa := by
  unfold kappa Between; sb_scene c
    [c.base.coarse.vz.1, c.base.coarse.vz.2, c.base.coarse.ut.1, c.base.coarse.ut.2]

theorem axial_range (r) : c.tiny 603 ≤ |c.axial r| ∧ |c.axial r| ≤ c.B 603 := by
  have u : Between (c.B 603) (-c.axial r) := c.op.clipped.axial _
  sb_scene c [u.1, u.2]

theorem height_sub [GenericTheory] (r s') :
    |c.height r - c.height s'| ≤ size (r.a - s'.a) := by
  change |c.h.ann.x _ - c.h.ann.x _| ≤ _
  rw [Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right, neg_sub_neg, abs_mul, abs_sub_comm]
  have k : |r.a.1 2 - s'.a.1 2| ≤ size (r.a - s'.a) :=
    (BigZ.abs_apply_le_size _ (2 : Fin 3)).trans (BigZ.size_fst_le (r.a - s'.a))
  ksolve [c.base.regular.a.pos, c.base.regular.a_le, k]

variable [ArcTheory]

theorem axial_lip [GenericTheory] [IntegrationTheory] (x y) :
    |c.p.axial x - c.p.axial y| ≤ c.B 603 * |x - y| := by
  wlog u : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this _ _ (le_of_not_ge u)
  rcases u.eq_or_lt with rfl|u
  · simp
  have h (z) : HolAt c.p.moves z := ⟨_, c.op.clipped.shifts.hol _⟩
  obtain ⟨z, _, h'⟩ := mean_valueZ u
    (c.op.clipped.shifts.lifts.snd.snd.mono (subset_univ _))
    (fun z _ => (h z).snd.snd.hasDifZ _)
  rw [(h z).snd.difZ_snd, (h z).difZ_snd] at h'
  change c.p.axial x - c.p.axial y = _ at h'
  rw [h', abs_mul]
  gcongr
  rw [← size_k]
  exact (BigZ.size_snd_le _).trans ((BigZ.size_snd_le _).trans (c.op.clipped.speed _))

abbrev direction (l : Launch K) := -c.h.ann.uz / c.h.ann.ut + l 2 * c.kappa

omit [ArcTheory] in
theorem slope_dir (l) : slope c.h.ann (c.rise l) = -c.direction l := by
  change slope _ (c.h.ann.x _) = _
  rw [slope, c.h.ann.atDepth_x c.base.regular.a.pos.ne']
  unfold direction kappa
  kring +merge

omit [ArcTheory] in
theorem j_time (r l) : (c.d r).j l 1 = (c.d r).j l 0 * c.direction l := by
  change _ * -slope c.h.ann (c.rise l) = (_ * 1) * _
  rw [c.slope_dir, neg_neg, mul_one]

theorem dj_time (r l) (h : HolAt (c.d r).j l) (v) :
    difZ (c.d r).j l v 1 = difZ (c.d r).j l v 0 * c.direction l +
      (c.d r).j l 0 * (v 2 * c.kappa) := by
  rw [← h.difZ_apply, ← h.difZ_apply]
  simp only [c.j_time, direction]
  have a := HolAt.id (x := l)
  have b := a.apply 2
  rw [(h.apply 0).difZ_mul (.add (.const _) (b.mul (.const _))),
    (HolAt.const _).difZ_add (b.mul (.const _)), b.difZ_mul (.const _), a.difZ_apply, difZ_id,
    difZ_const, difZ_const, zero_add, mul_zero, add_zero]

omit [ArcTheory] in
theorem j_end (r l) : (c.d r).j l 2 = 0 := mul_zero _

theorem dj_end (r l) (h : HolAt (c.d r).j l) (v) :
    difZ (c.d r).j l v 2 = 0 := by
  rw [← h.difZ_apply]
  simp only [c.j_end, difZ_const]

omit [ArcTheory] in
theorem cz (r) :
    c.h.ann.cz (-r.a.1 2) = -c.direction r.a.1 * c.ct r := by
  rw [← c.slope_dir]
  exact c.base.cz _

variable {c} {r : Roll}

theorem SetUp.twist (k : c.SetUp r) :
    (c.diagram r).twist = c.j r * c.kappa * c.ct r := by
  have h : HolAt (c.d r).j r.a.1 := k.shoots.ready.wide.holAt.snd.snd
  let u := (c.shaft r).u
  let v := (c.shaft r).v
  change difZ (c.d r).j r.a.1 u ⬝ᵥ ![c.h.ann.cz _, c.ct r, 0] -
    difZ (c.d r).j r.a.1 v ⬝ᵥ ![0, 0, 1] = _
  simp [dotProduct, Fin.sum_univ_three, c.dj_end _ _ h]
  rw [c.dj_time _ _ h, show u 2 = 1 from rfl, c.cz r]
  unfold j
  kring +merge

theorem Rated.ct_ratio (k : c.Rated r) :
    c.ct r = -(c.h.ann.len ^ 2) / (c.axial r * c.kappa) := by
  have m : c.j r = c.strength r * c.axial r := c.j_zero r
  have h := k.toSetUp.twist
  rw [m, k.twist] at h
  have n := c.kappa_range
  apply (eq_div_iff (by sb_scene c [(c.axial_range r).1, n.1])).2
  apply mul_left_cancel₀ k.exact.low.ne_zero
  rw [mul_neg, h]; kring

end Scene
end

/-!
## From a marked strip to lens readings
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

open Lens (Shot)
namespace Scene

/-- In a comparison, these parameters from the pitch will be
common even if the modulated speed varies slightly.
Scale for non-collapse of tile angles; tile coefficients;
time slip. -/
structure Pitch where
  σ : K
  z : K
  t : K
  slip : K

abbrev angle (r : Roll) := r.f.tilt r.a.1
abbrev offset (c : Scene) (p : Pitch) (r : Roll) := (c.shaft r).tv / p.σ

variable (c : Scene)

/-- Tile conditions, even before shaft matching. -/
structure Strip (p : Pitch) (r : Roll) : Prop extends c.SetUp r where
  pos_σ : 0 < p.σ
  slip : p.σ / 2 ≤ |p.slip| ∧ |p.slip| ≤ 2 * p.σ
  tick : |p.t| ≤ c.B 604
  small : |angle r - 1| ≤ 0.01
  d_tile (v) : difZ r.f.tile r.a.1 v = p.z * v 0 + p.t * v 1
  launch : (c.d r).j r.a.1 = ![0, -p.slip, 0] + angle r • ![p.z, p.t, 0]

abbrev jac (r : Roll) := (c.unit r.g).jac (c.up r)
abbrev head (r : Roll) := (c.unit r.g).heading (c.up r)

/-- Inputs for pointwise calibration. -/
structure Valid (π₀ : Pitch) (r : Roll) (o : Shot K) : Prop extends c.Book r o, c.Strip π₀ r where
  time : c.tiny 604 ≤ |c.head r 0|
  bound : size (c.jac r) ≤ c.B 603

abbrev report (r : Roll) := r.report c.h c.p c.e

/-- Comparing samples. In addition to launch proximity we use
estimates directly on torque reports and retimed unit Jacobians
(for which we'll have Lipschitz estimates for these comparisons,
which involve only launches with still prefixes). -/
structure Link (ε : K) (p : Pitch) (r s' : Roll) (o o' : Shot K) : Prop where
  left : c.Valid p r o
  right : c.Valid p s' o'
  label : size (r.a - s'.a) ≤ ε
  speed : |c.strength r - c.strength s'| ≤ ε
  report : size (c.report r - c.report s') ≤ c.B 603 * ε
  jac : size (c.jac r - c.jac s') ≤ c.B 604 * ε

variable {c : Scene} {p : Pitch} {r s' : Roll} {o o' : Shot K} {ε : K}

theorem SetUp.band_abs (k : c.SetUp r) :
    |c.strength r| ≤ 2 := by ksolve [k.band.1, k.band.2]

theorem SetUp.j_range (k : c.SetUp r) :
    c.tiny 603.1 ≤ |c.j r| ∧ |c.j r| ≤ c.B 603.1 := by
  have i : c.j r = c.strength r * c.axial r := c.j_zero r
  rw [i]
  sb_scene c [k.band.1, k.band_abs, c.axial_range r]

theorem SetUp.ct_range (k : c.SetUp r) :
    c.tiny 603 ≤ c.ct r ∧ |c.ct r| ≤ c.B 603 := by
  have i : Between (c.B 603) (c.ct r) := k.ct_paid
  sb_scene c [i.1, i.2]

namespace Strip
variable (k : c.Strip p r)
include k

theorem z_angle : angle r * p.z = c.j r := by
  rw [j, k.launch]; simp

theorem angle_paid : 1 / 2 ≤ |angle r| ∧ |angle r| ≤ 2 :=
  by ksolve [k.small]

theorem z_range : c.tiny 604 ≤ |p.z| ∧ |p.z| ≤ c.B 604 := by
  sb_scene c [k.z_angle, k.angle_paid, k.j_range]

theorem phase (v) : angle r * difZ r.f.tile r.a.1 v =
    (c.d r).j r.a.1 ⬝ᵥ v + p.slip * v 1 := by
  rw [k.d_tile, k.launch]
  simp [dotProduct, Fin.sum_univ_three]
  kring +merge

omit k in
theorem jv (c : Scene) (r) : (c.d r).j r.a.1 ⬝ᵥ (c.shaft r).v = 0 := by
  change _ ⬝ᵥ ![c.h.ann.cz _, c.ct r, 0] = _
  simp [dotProduct, Fin.sum_univ_three, c.cz r, c.j_time, direction]
  kring +merge

theorem tv : angle r * (c.shaft r).tv = p.slip * c.ct r := by
  change _ * difZ r.f.tile r.a.1 (c.shaft r).v = _
  rw [k.phase, jv, zero_add]
  rfl

theorem offset_eq : c.offset p r = (p.slip / p.σ) * c.ct r / angle r := by
  apply (eq_div_iff (by ksolve [k.small])).mpr
  rw [div_mul_eq_mul_div p.slip, ← k.tv]
  unfold offset
  kring

theorem offset_range : c.tiny 604 ≤ |c.offset p r| := by
  rw [k.offset_eq]
  have b : (1 : K) / 2 ≤ |p.slip / p.σ| := by ksolve [k.slip, k.pos_σ]
  generalize p.slip / p.σ = y at *
  sb_scene c [b, k.ct_range.1, k.angle_paid]

theorem tv_ne : (c.shaft r).tv ≠ 0 := by
  have i := abs_pos.mp ((c.tiny_pos _).trans_le k.offset_range)
  exact (div_ne_zero_iff.mp i).1

theorem axes : (c.shaft r).Axes := by
  refine ⟨k.j_low.ne_zero, ?_, jv .., ?_, ?_, k.tv_ne⟩
  · change (c.d r).j r.a.1 ⬝ᵥ ![0, 0, 1] = 0
    simp [dotProduct, Fin.sum_univ_three, c.j_end]
  · change difZ r.f.tile r.a.1 ![0, 0, 1] = 0
    rw [k.d_tile]; simp
  · intro e
    exact one_ne_zero (congrFun e 2 : (1 : K) = 0)

end Strip

open Lens (Shot)
variable [LensTheory]

theorem Book.gradient (k : c.Book r o) : o.gradient r.a = (c.shaft r).grad r.t := by
  rw [Lens.Shot.gradient, k.tile, k.core]
  rfl

theorem Book.norm [Geod.Theory] (k : c.Book r o) :
    o.norm r.a = (c.shaft r).tv ^ 2 * (c.diagram r).shape := by
  have i : o.chart.pos r.a = (c.d r).Z r.a := (mem_nhdsZ.mp k.pos).mem
  rw [Lens.Shot.norm, k.gradient, k.g, i]
  exact diagram_norm k.matched.ready k.jac_low.ne_zero
    (c.base.paid_pos k.turns.ratio).ne' _

namespace Valid
variable (k : c.Valid p r o)
include k

theorem sep : o.separation r.a * p.σ ^ 2 = (c.diagram r).gap / c.offset p r ^ 2 := by
  rw [k.toBook.sep, offset, div_pow, div_div_eq_mul_div]
  kring

variable [Geod.Theory]

theorem norm : o.norm r.a / p.σ ^ 2 = c.offset p r ^ 2 * (c.diagram r).shape := by
  rw [k.toBook.norm, offset, div_pow]
  kring

variable [ArcTheory]

theorem gradient : o.gradient r.a = p.z • c.back r 0 + p.t • c.back r 1 := by
  rw [k.toBook.gradient]
  simpa only [one_smul, zero_smul, zero_add] using k.grad (k := 1) (p := 0) (z := p.z) (t := p.t)
    (fun v => by rw [k.d_tile, one_mul, zero_mul, zero_add])

theorem gradient_error :
    angle r • o.gradient r.a - c.strength r • ((c.unit r.g).ride (c.up r)).2 =
      p.slip • c.back r 1 := by
  rw [k.toBook.gradient, k.grad (k := angle r) (p := 1) (z := 0) (t := p.slip)
    (fun v => by rw [k.toStrip.phase, one_mul, zero_mul, add_zero]), one_smul, zero_smul, add_zero]
  rw [add_sub_right_comm]
  rw [sub_eq_zero.mpr (show _ = c.strength r • _ from k.shoots.momentum), zero_add]

theorem head : o.head 0 r.a = c.strength r • c.head r := k.toBook.head.trans k.heading

theorem time_low : c.tiny 605 ≤ |o.time r.a| := by
  rw [Lens.Shot.time, k.head, Pi.smul_apply, smul_eq_mul]
  sb_scene c [k.time, k.band.1]

end Valid

omit [LensTheory] in
theorem head_jac (c : Scene) (r) :
    c.head r = (c.jac r).col 3 := by
  funext i
  simp only [Matrix.col_apply, jac, Guide.jac, basis4, Matrix.of_apply, pack,
    show (3:Fin 4) = Fin.last _ from rfl, Fin.snoc_last]

end Scene
end

/-!
## Sharp stability through certification
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

open Lens (Shot)
namespace Scene

variable {c : Scene} {p : Pitch} {r s' : Roll} {o o' : Shot K} {ε : K}

theorem SetUp.det_jac (k : c.SetUp r) : c.tiny 603 ≤ |(c.jac r).det| := by
  have u : Between (c.B 603) |(c.jac r).det| := (k.wet.shoot k.there).jac
  ksolve [u.1]

theorem Book.core_low [LensTheory] (k : c.Book r o) : c.tiny 603 ≤ |(o.core r.a).det| := by
  have u : Between (c.B 603) |(o.core r.a).det| := by rw [k.core]; exact k.shoots.jac
  ksolve [u.1]

theorem Rated.twist_low (k : c.Rated r) : c.tiny 604 ≤ |(c.diagram r).twist| := by
  rw [k.twist]
  sb_scene c [k.band.1, c.base.coarse.len.1]

theorem Rated.lo_det (k : c.Rated r) : c.tiny 604 ≤ |(c.diagram r).lo.det| := by
  simp [k.lo, Matrix.det_fin_two]
  sb_scene c [k.ct_range]

variable [GenericTheory]
theorem Valid.self (k : c.Valid p r o) : c.Link 0 p r r o o :=
  ⟨k, k, by simp [Cart.size_zero], by simp, by simp [Cart.size_zero], by simp [Cart.size_zero]⟩

namespace Link
variable (h : c.Link ε p r s' o o')
include h

theorem ok : 0 ≤ ε := (Cart.size_nonneg _).trans h.label

theorem strength : Couple ε 2 (c.strength r) (c.strength s') :=
  Couple.iff.mpr ⟨h.ok, h.left.band_abs, h.right.band_abs, by ksolve [h.speed]⟩

theorem len : Couple ε (c.B 603) c.h.ann.len c.h.ann.len :=
  .const h.ok (by sb_scene c [c.base.coarse.len.1, c.base.coarse.len.2])

theorem twist : Couple ε (c.B 604) (c.diagram r).twist (c.diagram s').twist := by
  rw [h.left.twist, h.right.twist]
  exact (h.strength.mul h.len.sq).neg.mono (by sb_scene c [])

theorem reports : Couple ε (c.B 604) (c.report r) (c.report s') :=
  (show Couple ε (c.B 603) _ _ from
    ⟨h.ok, h.left.turns.bound, h.right.turns.bound, h.report⟩).mono
    (by sb_scene c [])

theorem jacobian : Couple ε (c.B 604) (c.jac r) (c.jac s') :=
  have j : c.B 603 ≤ c.B 604 := by sb_scene c []
  ⟨h.ok, h.left.bound.trans j, h.right.bound.trans j, h.jac⟩

theorem back : Couple ε (c.B 605) (c.back r) (c.back s') :=
  (h.jacobian.inverse4 (by sb_scene c []) (c.tiny_pos _)
    h.left.det_jac h.right.det_jac).mono (by sb_scene c [])

theorem z : Couple ε (c.B 604) p.z p.z := .const h.ok h.left.z_range.2

theorem slip : Couple ε 2 (p.slip / p.σ) (p.slip / p.σ) :=
  .const h.ok (by ksolve [h.left.slip, h.left.pos_σ])

variable [ArcTheory] [IntegrationTheory]

theorem axial : Couple ε (c.B 603) (c.axial r) (c.axial s') :=
  Couple.iff.mpr ⟨h.ok, (c.axial_range _).2, (c.axial_range _).2,
   (c.axial_lip _ _).trans (mul_le_mul_of_nonneg_left ((c.height_sub ..).trans h.label)
      (inv_pos.mpr (c.tiny_pos _)).le)⟩

theorem j : Couple ε (c.B 604) (c.j r) (c.j s') := by
  rw [Scene.j, Scene.j, c.j_zero, c.j_zero]
  exact (h.strength.mul h.axial).mono (by sb_scene c [])

theorem angle : Couple ε (c.B 604.1) (angle r) (angle s') := by
  have j := h.left.z_range.1
  have n := abs_pos.mp ((c.tiny_pos _).trans_le j)
  rw [(eq_div_iff n).mpr h.left.z_angle, (eq_div_iff n).mpr h.right.z_angle]
  exact (h.j.div h.z (c.tiny_pos _) j j).mono (by sb_scene c [])

theorem ct : Couple ε (c.B 604) (c.ct r) (c.ct s') := by
  have t := c.kappa_range
  have u : Couple ε (c.B 603) c.kappa c.kappa :=
    .const h.ok (by sb_scene c [t.1, t.2])
  have v r : c.tiny 603.1 ≤ |c.axial r * c.kappa| := by
    sb_scene c [t.1, c.axial_range r]
  rw [h.left.ct_ratio, h.right.ct_ratio]
  exact (h.len.sq.neg.div (h.axial.mul u) (c.tiny_pos _) (v _) (v _)).mono
    (by sb_scene c [])

theorem offset : Couple ε (c.B 605) (c.offset p r) (c.offset p s') := by
  rw [h.left.offset_eq, h.right.offset_eq]
  exact ((h.slip.mul h.ct).div h.angle (by ksolve []) h.left.angle_paid.1 h.right.angle_paid.1).mono
    (by sb_scene c [])

theorem lo : Couple ε (c.B 604) (c.diagram r).lo (c.diagram s').lo := by
  rw [h.left.lo, h.right.lo]
  refine .matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;>
    first | exact h.ct | exact .const h.ok (by sb_scene c [])

end Link

theorem D_bound (c : Scene) : size c.D ≤ c.B 604 := by
  have k : Between (c.B 603) c.p.knob := c.op.clipped.knob
  unfold D Table.chirp
  split <;> rw [BigZ.size_matrix_le_iff] <;> intro i j <;> rw [Cart.size_k] <;>
    fin_cases i <;> fin_cases j <;> simp <;>
    sb_scene c [k.1, k.2]

omit [GenericTheory] in
theorem loosen (c : Scene) {x} (h : Between (toll c.h) x) :
    c.tiny 604 ≤ x ∧ x ≤ c.B 604 := by
  change Between (c.B 603) x at h
  sb_scene c [h.1, h.2]

variable [ArcTheory] [IntegrationTheory]

theorem Valid.sound (k : c.Valid p r o) : c.Sound (c.diagram r) where
  lo := k.self.lo.left
  lo_det := k.lo_det
  D := c.D_bound
  twist := k.self.twist.abs_left
  twist_ne := k.twist_low
  b := c.loosen k.turns.ratio
  G := k.self.reports.snd.fst.left
  G' := k.self.reports.snd.snd.left
  det := (c.loosen k.turns.det).1
  diag := (c.loosen k.turns.diagonal).1
  torque := (c.loosen k.turns.torque).1
  symm := symm_gram _ _ (k.board.air.symm _)
  col := by
    rw [k.lo]; change c.D.col 1 = _
    unfold D Table.chirp
    split <;> funext i <;> fin_cases i <;> rfl

theorem Link.close (h : c.Link ε p r s' o o') : c.Close ε (c.diagram r) (c.diagram s') :=
  ⟨h.left.sound, h.right.sound, h.lo, .same h.ok c.D_bound, h.twist, h.reports.fst,
    h.reports.snd.fst, h.reports.snd.snd⟩

end Scene
end

/-!
## Numeric readings
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

open Lens (Shot)
namespace Scene

variable {c : Scene} {p : Pitch} {r s' : Roll} {o o' : Shot K} {ε : K}

variable [GenericTheory] [LensTheory]

namespace Link

variable (h : c.Link ε p r s' o o')
include h

theorem core : Couple ε (c.B 605) (o.core r.a).det (o'.core s'.a).det := by
  have j {r o} (k : c.Valid p r o) : (o.core r.a).det = c.strength r * (c.jac r).det := by
    rw [k.core]; exact k.shoots.det
  rw [j h.left, j h.right]
  exact (h.strength.mul h.jacobian.det4).mono (by sb_scene c [])

variable [ArcTheory] [Geod.Theory]

theorem head : Couple ε (c.B 605) (o.head 0 r.a) (o'.head 0 s'.a) := by
  rw [h.left.head, h.right.head, c.head_jac, c.head_jac]
  exact (h.strength.smul (h.jacobian.col _)).mono (by sb_scene c [])

theorem time : Couple ε (c.B 605) (o.time r.a) (o'.time s'.a) := by
  rw [Lens.Shot.time, Lens.Shot.time, h.left.head, h.right.head, c.head_jac, c.head_jac]
  exact (h.strength.mul (h.jacobian.entry 0 3)).mono (by sb_scene c [])

theorem dir : Couple ε (c.B 606) (o.dir r.a) (o'.dir s'.a) :=
  ((h.time.inv (c.tiny_pos _) h.left.time_low h.right.time_low).smul h.head).mono
    (by sb_scene c [])

theorem gradient : Couple ε (c.B 606) (o.gradient r.a) (o'.gradient s'.a) := by
  rw [h.left.gradient, h.right.gradient]
  exact ((h.z.smul (h.back.row _)).add
    ((Couple.const h.ok h.left.tick).smul (h.back.row _))).mono (by sb_scene c [])

theorem pointers : Couple ε (c.B 610) (pointers o r.a) (pointers o' s'.a) := by
  refine (h.gradient.pair (h.dir.pair (h.head.mono ?_))).mono ?_
  all_goals sb_scene c []

variable [IntegrationTheory]

omit [Geod.Theory] in
theorem calibration : Couple ε (c.B 610) (calibration o r.a) (calibration o' s'.a) := by
  rw [Fly.calibration, Fly.calibration, h.left.gain, h.right.gain, h.left.tilt, h.right.tilt,
    h.left.rate, h.right.rate, h.left.charge, h.right.charge]
  refine (h.close.gain.pair (h.close.tilt.pair ((h.close.rate.mono ?_).pair
    (h.close.charge.mono ?_)))).mono ?_
  all_goals sb_scene c []

omit [Geod.Theory] in
theorem imprint : Couple ε (c.B 610) (imprint o r.a) (imprint o' s'.a) := by
  rw [Fly.imprint, Fly.imprint, h.left.opt, h.right.opt, h.left.ratio, h.right.ratio]
  refine (h.j.mono ?_).pair ((h.close.b.mono ?_).pair (h.core.mono ?_))
  all_goals sb_scene c []

omit [Geod.Theory] in
theorem gram : Couple ε (c.B 610) (Fly.gram o r.a) (Fly.gram o' s'.a) := by
  rw [Fly.gram, Fly.gram, h.left.screen, h.right.screen, h.left.screen', h.right.screen']
  exact (h.close.gamma.pair h.close.gamma').mono (by sb_scene c [])

theorem openings : Couple ε (c.B 610) (openings o r.a p.σ) (openings o' s'.a p.σ) := by
  rw [Fly.openings, Fly.openings, h.left.sep, h.right.sep, h.left.norm, h.right.norm]
  have b {x} (k : c.tiny 604 ≤ |x|) : c.tiny 605 ≤ |x ^ 2| :=
    by sb_scene c [k]
  refine ((h.close.gap.div h.offset.sq (c.tiny_pos 605)
    (b h.left.offset_range) (b h.right.offset_range)).mono ?_).pair
    ((h.offset.sq.mul h.close.shape).mono ?_)
  all_goals sb_scene c []

theorem tracks : Tracks o r.a o' s'.a p.σ (allowance c.h * ε) :=
  ⟨h.calibration.error, h.imprint.error, h.gram.error, h.pointers.error, h.openings.error⟩

end Link

variable [ArcTheory] [Geod.Theory]

namespace Valid

variable (k : c.Valid p r o)
include k

omit [GenericTheory] in
theorem velocity :
    o.head 0 r.a = c.strength r • Geod.vel r.g ((c.unit r.g).ride (c.up r)) := by
  rw [k.head]
  exact congrArg _ (heading (k.wet.shoot k.there).ready)

theorem error :
    size (angle r • o.gradient r.a - c.strength r • ((c.unit r.g).ride (c.up r)).2)
      ≤ allowance c.h * p.σ := by
  rw [k.gradient_error, Cart.size_smul]
  change _ ≤ c.B 610 * p.σ
  exact (mul_le_mul k.slip.2 (k.self.back.row 1).left (Cart.size_nonneg _)
    (by ksolve [k.pos_σ])).trans (by sb_scene c [k.pos_σ])

variable [IntegrationTheory]

theorem norm_range : Between (c.B 610) (o.norm r.a / p.σ ^ 2) := by
  refine ⟨?_, (le_abs_self _).trans k.self.openings.snd.abs_left⟩
  rw [k.norm]
  sb_scene c [k.offset_range, k.sound.shape]

theorem separation_range : Between (c.B 610) (o.separation r.a * p.σ ^ 2) := by
  refine ⟨?_, (le_abs_self _).trans k.self.openings.fst.abs_left⟩
  rw [k.sep]
  sb_scene c [k.offset_range, k.sound.gap, k.self.offset.abs_left]

theorem resolution : Resolution o r.a p.σ (c.B 610) where
  calibration := k.self.calibration.left
  imprint := k.self.imprint.left
  gram := k.self.gram.left
  pointers := k.self.pointers.left
  separation := k.separation_range
  norm := k.norm_range
  gain := by
    rw [k.gain, Between]
    sb_scene c [k.sound.gain, k.sound.self.gain.abs_left]
  time := by
    rw [Between]
    sb_scene c [k.time_low, k.self.time.abs_left]
  rate := by
    rw [k.rate, Between]
    sb_scene c [k.sound.rate, k.sound.self.rate.abs_left]
  charge := by
    rw [k.charge, Between]
    sb_scene c [k.sound.charge, k.sound.self.charge.abs_left]
  opt := by
    rw [k.opt, Between]
    sb_scene c [k.j_range]
  ratio := by
    rw [k.ratio, Between]
    sb_scene c [k.sound.b]
  core := by
    rw [Between]
    sb_scene c [k.core_low, k.self.core.abs_left]
  screen := by
    rw [k.screen, Between]
    sb_scene c [k.sound.gamma_det, k.sound.self.gamma.det2.abs_left]
  diagonal := by
    rw [k.screen, Between]
    sb_scene c [k.sound.gamma_00 k.lo, (k.sound.self.gamma.entry 0 0).abs_left]
end Valid

end Scene
end

/-!
## Seat pricing
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

open Lens (Shot)
namespace Scene

open Stave

variable (c : Scene)

abbrev due := c.dw * s 610

structure CanSeat (g : Gear) : Prop where
  bid : c.due ≤ bid g
  eta : c.due ≤ g.η
  cost : c.due ≤ g.cost

theorem chirp_symm :
    (Chirp.q c.D c.Q).IsSymm ∧ (Chirp.p c.D c.Q c.P).IsSymm := by
  have k {A G : Mat2 K} (h : G.IsSymm) : (mix A G).IsSymm := by
    simp only [mix, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, h.eq,
      Matrix.mul_assoc]
  constructor <;> apply k <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem entry_pos {x} (k : Between (c.B 610) x) : 0 < x := by
  sb_scene c [k.1]

theorem entry_low {x} (k : Between (c.B 610) x) : Low c.due x :=
  (c.base.at_power _).low.of_abs_le (by sb_scene c [k.1])

theorem ratio {x} (k : Between (c.B 610) x) :
    10 ^ 6 * c.tiny 611 ≤ x ∧ 10 ^ 6 * c.tiny 611 * x ≤ 1 := by
  sb_scene c [k.1, k.2]

variable {c : Scene} {p : Pitch} {r s' : Roll} {o o' : Shot K} {ε : K}

variable {g : Gear}

theorem CanSeat.ask (h : c.CanSeat g) : c.due ≤ ask g := by
  have u := h.bid
  unfold Relay.bid at u; unfold Relay.ask
  price [u, c.weight]

variable [GenericTheory]

theorem CanSeat.screen (h : c.CanSeat g) {x : Mat2 K} (k : size x ≤ c.B 605) :
    Price (-min g.η (Relay.ask g)) x :=
  Cart.price_size.mp <| ((c.base.at_power _).inv.price.of_le (Cart.size_nonneg _) k).mono
    (by price [h.eta, h.ask, c.weight])

variable [ArcTheory] [IntegrationTheory] [LensTheory] [Geod.Theory]

namespace Valid

theorem center (k : c.Valid p r o) (h : c.CanSeat g) (hp : o.port = c.tiny 611) :
    o.Center (ask g) g r.a where
  zero := k.token.facts.zero
  core_low := (low_abs_iff.mp (c.entry_low k.resolution.core)).mono h.ask
  opt_low := (low_abs_iff.mp (c.entry_low k.resolution.opt)).mono h.ask
  ratio_lower := by rw [hp]; exact (c.ratio k.resolution.ratio).1
  ratio_upper := by rw [hp]; exact (c.ratio k.resolution.ratio).2
  det_pos := c.entry_pos k.resolution.screen
  diagonal := c.entry_pos k.resolution.diagonal
  screen := by
    rw [k.screen]
    exact h.screen (k.sound.self.gamma.left.trans (by sb_scene c []))
  screen_inv := by rw [k.screen]; exact h.screen k.sound.gamma_inv
  q := by rw [k.q]; exact c.q_cheap.mono (by price [h.ask, c.weight])
  p := by rw [k.p]; exact c.p_cheap.mono (by price [h.ask, c.weight])
  q_symm := by rw [k.q]; exact c.chirp_symm.1
  p_symm := by rw [k.p]; exact c.chirp_symm.2
  charge_pos := c.entry_pos k.resolution.charge
  charge_low := (c.entry_low k.resolution.charge).mono h.ask
  tilt _ := by rw [k.tilt]; exact abs_le.mp k.sound.self.tilt.abs_left
  rate_pos := c.entry_pos k.resolution.rate
  rate_low := (c.entry_low k.resolution.rate).mono h.ask
  gain := by
    rw [k.gain]
    exact Price.one.of_abs_le (k.sound.self.gain.abs_left.trans (le_abs_self _))
  gain_low := (c.entry_low k.resolution.gain).mono h.cost

theorem norm_good (k : c.Valid p r o) (h : c.CanSeat g) (hl : Low (bid g) p.σ) :
    0 < o.norm r.a ∧ Low (ask g) (o.norm r.a) := by
  have q := k.resolution.norm
  rw [← div_mul_cancel₀ (o.norm r.a) (pow_ne_zero 2 k.pos_σ.ne')]
  refine ⟨mul_pos (c.entry_pos q) (pow_pos k.pos_σ _), ?_⟩
  refine ((c.entry_low q).mul (hl.pow 2)).mono ?_
  have j := h.bid; unfold ask; unfold bid at *
  price [j, c.weight]

theorem seat {f : Half K} (k : c.Valid p r f.shot) (h : c.CanSeat g)
    (hp : f.port = c.tiny 611)
    (hd : f.guide = c.d r) (hf : f.fringe = r.f)
    (hb : r.w = bid g)
    (hl : Low (bid g) p.σ) :
    f.Seat g r.a where
  pos := by rw [hd]; exact k.pos
  guide := by rw [hd, ← hb]; exact k.token.guide
  fringe := by rw [hd, hf, ← hb]; exact k.token.fringe
  center := k.center h hp
  time := by
    rw [hd, ← k.toBook.head]
    exact (low_abs_iff.mp (c.entry_low k.resolution.time)).mono h.ask
  square _ := by
    have j : f.shot.chart.pos r.a = (c.d r).Z r.a := (mem_nhdsZ.mp k.pos).mem
    have i : f.shot.norm r.a = f.square r.a := by
      rw [Lens.Shot.norm, j, k.g, k.toBook.gradient, Half.square, Half.grad, hd, hf]
      rfl
    rw [← i]; exact k.norm_good h hl
  space := by rw [hd]; exact k.space

end Valid

end Scene
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin
