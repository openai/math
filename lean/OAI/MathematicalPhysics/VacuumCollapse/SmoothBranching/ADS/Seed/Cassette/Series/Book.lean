module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.APILoom

/-!
# Formal iteration of the radial hierarchy

We construct series by a Picard scheme. The feedback variables are H
(metric), E (lapse), and T (second-form variable). Each iterate is obtained
by explicit formal solves for the high coefficients; these iterates stabilize
coefficientwise, for free from the structure. No size restrictions yet.

* `Book`: given feedback tails and an edge; assemble the whole step and the
  next feedback tails.
* `picard_through`: stabilization, via contraction in a filtration where
  H is measured one order further. H advances because the integrand has a
  factor v, and E,T advance because their self-dependence involves the
  shear S which starts at positive order.
* `book`: solution by taking stabilized coefficients. It satisfies
  `Book.Fixed`, so the feedbacks close exactly.
* `Seam`: comparison of data between a pair of parameter slices with
  a frame transformation. The construction preserves these comparisons,
  even through just a given time; see `Seam.Joined.book`.
* `Start`: smoothness and exact early coefficients, by comparison
  with an explicit quiet solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
open scoped FastInstances

/-- Feedback tails. -/
structure Tails where
  h : Two PS
  e : PS
  t : Two PS

instance : Zero Tails := ⟨⟨0, 0, 0⟩⟩

structure Book where
  edge : Edge Base
  old : Tails

namespace Book
variable (b : Book)

def shear := rows (rows (mon 1)) b.edge.C
def shift := rows (mon 1) b.edge.c
def spin := rows (mon 2) b.edge.j
def mass := mon 1 b.edge.n

/- Prescribe low coefficients. -/

def lowH := rd + b.shear + rows (rows (mon 2)) b.edge.H2
def lowB := mon 2 b.edge.b2
def lowE := 1 + b.lowB
def lowZ := b.shift + b.spin
def lowQ := -b.shift
def lowY := -half + b.mass
def lowT := rows (rows (mon 0)) b.edge.t + rows (rows (mon 1)) b.edge.T1

/- Reassemble feedback inputs. -/

def H := b.lowH + b.old.h
def oldE := b.lowE + b.old.e
def oldT := b.lowT + b.old.t

/- Radial solves. -/

def S := (half : PS) • rows (rows euler) b.H
def focusing := rhsB b.H b.S
def B := b.lowB + radialSolve 3 0 b.focusing
def newE := radialSolve 3 0 (b.oldE * b.focusing)
def E := b.lowE + b.newE
def z := b.lowZ + rows (radialSolve 3 2) (rhsZ b.H b.S b.B)
def W := tors b.B b.z
def Q := b.lowQ + rows (radialSolve 2 (-1)) (rhsQ b.H b.E b.z b.W)
def y := b.lowY + radialSolve 2 1 (rhsY b.H b.E b.W)
def F := packF b.Q b.y
def newT := rows (rows (radialSolve 2 0)) (rhsT b.H b.S b.E b.y b.W b.oldT)
def T := b.lowT + b.newT

/- Now for H evolution. Use **new** T. -/

def integrand := v • rhsH b.H b.S b.Q b.F b.T
def newH := rows (rows clockSolve) b.integrand

def next : Tails := ⟨b.newH, b.newE, b.newT⟩
def Fixed : Prop := b.old = b.next

lemma Fixed.H {b : Book} (h : b.Fixed) : b.H = b.lowH + b.newH :=
  congrArg (fun t => b.lowH + t.h) h

lemma Fixed.E {b : Book} (h : b.Fixed) : b.oldE = b.E :=
  congrArg (fun t => b.lowE + t.e) h

lemma Fixed.T {b : Book} (h : b.Fixed) : b.oldT = b.T :=
  congrArg (fun t => b.lowT + t.t) h

end Book

def step (e : Edge Base) (t : Tails) := (Book.mk e t).next

def picard (e : Edge Base) : ℕ → Tails
  | 0 => 0
  | n + 1 => step e (picard e n)

/-! ## Coefficient stability -/

variable {n : ℕ} {f f' g g' : PS}

def Same (n : ℕ) (f g : PS) := ∀ k < n, coef f k = coef g k

lemma Same.self (n) (f : PS) : Same n f f := fun _ _ => rfl

lemma Same.add (hf : Same n f f') (hg : Same n g g') :
    Same n (f + g) (f' + g') := fun k hk => by
  rw [coef_add, coef_add, hf k hk, hg k hk]

lemma Same.mul (hf : Same n f f') (hg : Same n g g') :
    Same n (f * g) (f' * g') := by
  intro k hk
  rw [coef_mul, coef_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_antidiagonal] at hr
  rw [hf _ (by omega), hg _ (by omega)]

lemma Same.mul_boost (hf : Same (n + 1) f f') (h : coef f 0 = 0) (hg : Same n g g') :
    Same (n + 1) (f * g) (f'*g') := by
  intro k hk
  rw [coef_mul, coef_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_antidiagonal] at hr
  rw [← hf _ (by omega)]
  by_cases hz : r.1 = 0
  · rw [hz, h, zero_mul, zero_mul]
  · rw [hg _ (by omega)]

lemma Same.mul_boost' (hf : Same n f f') (hg : Same (n + 1) g g') (h : coef g 0 = 0) :
    Same (n + 1) (f * g) (f'*g') := by
  rw [mul_comm, mul_comm f']
  exact hg.mul_boost h hf

lemma Same.advance (hf : Same n f f') : Same (n + 1) (v * f) (v * f') :=
  (Same.self _ _).mul_boost (by rw [v_mon, coef_mon, ite_eq_right (by decide)]) hf

lemma Same.radial (h : Same n f f') (m s) :
    Same n (radialSolve m s f) (radialSolve m s f') := fun k hk => by
  rw [coef_radial, coef_radial, h k hk]

lemma Same.clock (h : Same n f f') : Same n (clockSolve f) (clockSolve f') :=
  fun k hk => by rw [coef_clock, coef_clock, h k hk]

lemma Same.euler (h : Same n f f') : Same n (euler f) (euler f') :=
  fun k hk => by rw [coef_euler, coef_euler, h k hk]

lemma Same.ang (h : Same n f f') (i) : Same n (ang f i) (ang f' i) :=
  fun k hk => by rw [coef_ang, coef_ang, h k hk]

lemma coef_head (f g) : coef (f * g) 0 = coef f 0 * coef g 0 := by
  simp [coef_mul]

lemma Book.head_S (b : Book) (i j) : coef (b.S i j) 0 = 0 := by
  change coef (half * euler _) 0 = _
  rw [coef_head, coef_euler, Nat.cast_zero, neg_zero, zero_smul, mul_zero]

lemma Book.head_focusing (b : Book) : coef b.focusing 0 = 0 := by
  simp [Book.focusing, rhsB, contract, dotR, sumD, outer, innerR_eq, coef_head, coef_add, b.head_S]

lemma Book.head_raise (b : Book) (i j) : coef (raise b.H b.S i j) 0 = 0 := by
  simp [raise, mm, outer, flp, innerR_eq, coef_head, coef_add, b.head_S]

lemma Same.contract_boost {x x' y y' : Two PS}
    (hx : ∀ i j, Same (n + 1) (x i j) (x' i j)) (hh : ∀ i j, coef (x i j) 0 = 0)
    (hy : ∀ i j, Same n (y i j) (y' i j)) : Same (n + 1) (contract x y) (contract x' y') :=
  let h := fun i j => (hx i j).mul_boost (hh i j) (hy i j)
  ((h _ _).add (h _ _)).add ((h _ _).add (h _ _))

/-- Mixed truncation: for feedback in H, match one coefficient further. -/
structure Through (n : ℕ) (a b : Tails) : Prop where
  H (i j) : Same (n + 1) (a.h i j) (b.h i j)
  E : Same n a.e b.e
  T (i j) : Same n (a.t i j) (b.t i j)

open scoped LoomFast

lemma Same.rel (n) : AngRel rd (Same n) :=
  .of_id (fun _ => .self _ _) (fun _ _ _ _ => add) (fun _ _ _ _ => mul) (fun _ _ => ang)

abbrev rowId {A B : Type} [Add A] [SMul ℝ A] (r : A → B → Prop) := rowsRel rd r

section
variable {A B : Type} [AddCommGroup A] [Module ℝ A] {r : A → B → Prop}

lemma rowId.mk {x y} (h : ∀ i, r (x i) (y i)) : rowId r x y := rowsRel_rd.mpr h

lemma rowId.app {x y} (h : rowId r x y) : ∀ i, r (x i) (y i) := rowsRel_rd.mp h

lemma rowId.mk2 {x y} (h : ∀ i j, r (x i j) (y i j)) : rowId (rowId r) x y :=
  mk fun i => mk (h i)

lemma rowId.app2 {x y} (h : rowId (rowId r) x y) (i j) : r (x i j) (y i j) :=
  (h.app i).app j
end

abbrev SameR (n) := rowId (Same n)
abbrev SameB (n) := rowId (SameR n)

lemma Through.advance (e : Edge Base) {a a' : Tails} (h : Through n a a') :
    Through (n + 1) (step e a) (step e a') := by
  let b := Book.mk e a
  let c := Book.mk e a'
  have r := Same.rel (n + 1)
  have H : SameB (n + 1) b.H c.H :=
    rowId.mk2 fun i j => (Same.self _ (b.lowH i j)).add (h.H i j)
  have S : SameB (n + 1) b.S c.S :=
    r.timesBlock.app r.half (rowId.mk2 fun i j => (H.app2 i j).euler)
  have focus : Same (n + 1) b.focusing c.focusing := r.rhsB H S
  have B : Same (n + 1) b.B c.B := (Same.self _ b.lowB).add (focus.radial _ _)
  have oldE : Same n b.oldE c.oldE := (Same.self _ b.lowE).add h.E
  have newE : Same (n + 1) b.newE c.newE := (oldE.mul_boost' focus b.head_focusing).radial _ _
  have E : Same (n + 1) b.E c.E := (Same.self _ b.lowE).add newE
  have z : SameR (n + 1) b.z c.z := rowId.mk fun i =>
    (Same.self _ (b.lowZ i)).add ((rowId.app (r.rhsZ H S B) i).radial _ _)
  have W : SameR (n + 1) b.W c.W := r.tors B z
  have Q : SameR (n + 1) b.Q c.Q := rowId.mk fun i =>
    (Same.self _ (b.lowQ i)).add ((rowId.app (r.rhsQ H E z W) i).radial _ _)
  have y : Same (n + 1) b.y c.y := (Same.self _ b.lowY).add ((r.rhsY H E W).radial _ _)
  have F : Same (n + 1) b.F c.F := r.packF Q y
  have boost : Same (n + 1) (contract (raise b.H b.S) b.oldT)
      (contract (raise c.H c.S) c.oldT) :=
    Same.contract_boost (rowId.app2 (r.raise H S)) b.head_raise
      (fun i j => (Same.self _ (b.lowT i j)).add (h.T i j))
  have rhs : SameB (n + 1) (rhsT b.H b.S b.E b.y b.W b.oldT)
      (rhsT c.H c.S c.E c.y c.W c.oldT) :=
    r.block.add (r.block.add (r.block.neg (r.timesBlock.app y S)) (r.timesBlock.app boost H))
      (r.timesBlock.app E (r.tf H (r.wind H W)))
  have newT : SameB (n + 1) b.newT c.newT :=
    rowId.mk2 fun i j => (rhs.app2 i j).radial _ _
  have T : SameB (n + 1) b.T c.T :=
    rowId.mk2 fun i j => (Same.self _ (b.lowT i j)).add (newT.app2 i j)
  have integrand : SameB (n + 2) b.integrand c.integrand :=
    rowId.mk2 fun i j => (rowId.app2 (r.rhsH H S Q F T) i j).advance
  exact ⟨fun i j => (integrand.app2 i j).clock, newE, newT.app2⟩

variable {k m : ℕ}

lemma picard_head (e : Edge Base) (n i j) : coef ((picard e n).h i j) 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    change coef (clockSolve _) 0 = _
    rw [coef_clock, ite_eq_right (by decide)]

lemma picard_through (e : Edge Base) (h : k ≤ m) (h' : k ≤ n) :
    Through k (picard e m) (picard e n) := by
  induction k generalizing m n with
  | zero =>
    refine ⟨?_, fun k hk => (Nat.not_lt_zero _ hk).elim,
      fun _ _ k hk => (Nat.not_lt_zero _ hk).elim⟩
    intro i j k hk
    rw [show k = 0 by omega, picard_head, picard_head]
  | succ k ih =>
    obtain _|m := m
    · omega
    obtain _|n := n
    · omega
    exact (ih (by omega) (by omega)).advance _

/-- Sample Picard coefficientwise, at iterations sufficiently late. -/
def stable (e : Edge Base) : Tails where
  h i j := PowerSeries.mk fun k => coef ((picard e (k + 1)).h i j) k
  e := PowerSeries.mk fun k => coef (picard e (k + 1)).e k
  t i j := PowerSeries.mk fun k => coef ((picard e (k + 1)).t i j) k

def book (e : Edge Base) := Book.mk e (stable e)

lemma stable_through (e : Edge Base) (n) : Through n (stable e) (picard e n) := by
  unfold stable
  constructor
  · intro i j k hk
    rw [coef_mk]
    exact (picard_through e (Nat.le_succ k) (by omega)).H i j k (Nat.lt_succ_self _)
  · intro k hk
    rw [coef_mk]
    exact (picard_through e le_rfl hk).E k (Nat.lt_succ_self _)
  · intro i j k hk
    rw [coef_mk]
    exact (picard_through e le_rfl hk).T i j k (Nat.lt_succ_self _)

lemma Tails.ext {a b : Tails} (h : a.h = b.h) (e : a.e = b.e) (t : a.t = b.t) : a = b := by
  cases a; cases b; cases h; cases e; cases t; rfl

lemma fixed (e) : (book e).Fixed := by
  have h (n) : Through (n + 1) (step e (stable e)) (picard e (n + 1)) :=
    (stable_through e n).advance e
  apply Tails.ext
  · funext i j; refine coef_ext fun k => ?_
    have hk : k < k + 1 + 1 := by omega
    exact ((stable_through e _).H i j k hk).trans ((h k).H i j k hk).symm
  · exact coef_ext fun k => ((stable_through e _).E k (Nat.lt_succ_self _)).trans
      ((h k).E k (Nat.lt_succ_self _)).symm
  · funext i j
    exact coef_ext fun k => ((stable_through e _).T i j k (Nat.lt_succ_self _)).trans
      ((h k).T i j k (Nat.lt_succ_self _)).symm

/-! ## A comparison on a fixed pair of parameter slices

Change frame on the left and right, i.e. rotate Cartesian and screen
indices independently (the former need not even be orthogonal).
Angular differentiation respects comparisons on these slices. -/

structure Seam where
  A : V 3 →ₗ[ℝ] V 3
  O : Two ℝ
  orth : OrthB O
  p : V 4
  q : V 4
  t : ℝ
  nn : 0 ≤ t

namespace Seam

variable (s : Seam)

def map : Fr →ₗ[ℝ] Fr where
  toFun R k := s.A (turn s.O R k)
  map_add' R R' := by
    funext k
    cases k using Fin.cases
    · simp [turn_head]
    · simp [turn_screen, smul_add, add_add_add_comm]
  map_smul' r R := by
    funext k
    cases k using Fin.cases
    · simp [turn_head]
    · simp [turn_screen, smul_add, smul_comm r]

def tilt (R : Fr) (i) := s.O 0 i • frAng R 0 + s.O 1 i • frAng R 1

lemma tilt_screen (R : Fr) (i) (j : Fin 2) :
    s.tilt R i j.succ = -s.O j i • R 0 := by
  simp only [tilt, Pi.add_apply, Pi.smul_apply, frAng_screen]
  fin_cases j <;> simp [rd]

lemma map_tilt (R : Fr) (i) : s.map (s.tilt R i) = frAng (s.map R) i := by
  funext j
  change s.A (turn _ _ j) = _
  cases j using Fin.cases with
  | zero =>
    rw [turn_head, frAng_head]
    change _ = s.A (turn _ _ _)
    simp [tilt, frAng_head, turn_screen]
  | succ j =>
    erw [turn_screen, frAng_screen, s.tilt_screen R i 0, s.tilt_screen R i 1,
      smul_smul, smul_smul, ← add_smul, mul_neg, mul_neg, ← neg_add_rev]
    rw [add_comm, s.orth.cols, map_smul]
    have he : (rd j i : ℝ) = rd i j := by simp [rd, eq_comm]
    rw [he]
    rfl

structure Joins (a b : Base) : Prop where
  left : Silk a
  right : Silk b
  eq (u R) : u ≤ s.t → a (u, R, s.p) = b (u, s.map R, s.q)

variable {s} {a a' b b' : Base}

lemma Joins.add (ha : s.Joins a a') (hb : s.Joins b b') : s.Joins (a + b) (a'+b') :=
  ⟨ha.left.add hb.left, ha.right.add hb.right, fun u R hu =>
    congrArg₂ (· + ·) (ha.eq u R hu) (hb.eq u R hu)⟩

lemma Joins.mul (ha : s.Joins a a') (hb : s.Joins b b') : s.Joins (a * b) (a'*b') :=
  ⟨ha.left.mul hb.left, ha.right.mul hb.right, fun u R hu =>
    congrArg₂ (· * ·) (ha.eq u R hu) (hb.eq u R hu)⟩

lemma Joins.const (c : ℝ) : s.Joins (fun _ => c) (fun _ => c) :=
  ⟨.const c, .const c, fun _ _ _ => rfl⟩

lemma Joins.primitive (h : s.Joins a b) : s.Joins (primitive a) (primitive b) := by
  refine ⟨h.left.primitive, h.right.primitive, fun u R hu =>
    intervalIntegral.integral_congr fun v hv => h.eq v R ?_⟩
  exact hv.2.trans (max_le s.nn hu)

lemma df_slice {a} (ha : Silk a) (u p R d) :
    fderiv ℝ (fun R => a (u, R, p)) R d = fderiv ℝ a (u, R, p) (0, d, 0) :=
  DFunLike.congr_fun ((ha.diff _).hasFDerivAt.comp R
    ((hasFDerivAt_const ..).prodMk ((hasFDerivAt_id R).prodMk (hasFDerivAt_const ..)))).fderiv d

lemma angle_slice (ha : Silk a) (u p R i) :
    ang a i (u, R, p) = fderiv ℝ (fun R => a (u, R, p)) R (frAng R i) :=
  (df_slice ha ..).symm

lemma Joins.ang (h : s.Joins a b) : rowsRel s.O s.Joins (ang a) (ang b) := by
  intro i
  refine ⟨((h.left.ang _).scale _).add ((h.left.ang _).scale _), h.right.ang i, ?_⟩
  intro u R hu
  have he : (fun R => a (u, R, s.p)) = (fun R => b (u, R, s.q)) ∘ s.map :=
    funext fun R => h.eq u R hu
  have hd : DifferentiableAt ℝ (fun R => b (u, R, s.q)) (s.map R) :=
    (h.right.diff _).comp _ ((differentiableAt_const _).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const _)))
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, angle_slice h.left, angle_slice h.left,
    angle_slice h.right, ← map_smul, ← map_smul, ← map_add, he]
  have hm := s.map.toContinuousLinearMap.hasFDerivAt (x := R)
  rw [← s.map_tilt]
  exact DFunLike.congr_fun (hd.hasFDerivAt.comp _ hm).fderiv (s.tilt R i)

def Weft (s : Seam) (f g : PS) := ∀ k, s.Joins (coef f k) (coef g k)

lemma Weft.add (hf : s.Weft f f') (hg : s.Weft g g') : s.Weft (f + g) (f'+g') :=
  fun k => (hf k).add (hg k)

lemma Weft.mul (hf : s.Weft f f') (hg : s.Weft g g') : s.Weft (f * g) (f'*g') := by
  intro k
  rw [coef_mul, coef_mul]
  induction (Finset.antidiagonal k) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert r s' hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    exact ((hf r.1).mul (hg r.2)).add ih

lemma Joins.mon (h : s.Joins a b) (n) : s.Weft (mon n a) (mon n b) := by
  intro k
  rw [coef_mon, coef_mon]
  split
  · exact h
  · exact .const 0

lemma Weft.v : s.Weft v v := by rw [v_mon]; exact (Joins.const 1).mon _

lemma Weft.ang (h : s.Weft f g) : rowsRel s.O s.Weft (ang f) (ang g) := by
  intro i k
  rw [coef_add, coef_scale, coef_scale, coef_ang, coef_ang, coef_ang]
  exact (h k).ang i

lemma Weft.clock (h : s.Weft f g) : s.Weft (clockSolve f) (clockSolve g) := by
  intro k
  rw [coef_clock, coef_clock]
  split
  · exact (h k).primitive
  · exact .const 0

lemma Weft.radial (h : s.Weft f g) (m r) :
    s.Weft (radialSolve m r f) (radialSolve m r g) := by
  intro k
  rw [coef_radial, coef_radial]
  split
  · exact (Joins.const _).mul (h k)
  · exact .const 0

lemma Weft.euler (h : s.Weft f g) : s.Weft (euler f) (euler g) := by
  intro k
  rw [coef_euler, coef_euler]
  exact (Joins.const _).mul (h k)

lemma ang_combo (ha : Silk a) (hb : Silk b) (r t : ℝ) (i) :
    ang (r • a + t • b) i = r • ang a i + t • ang b i := by
  funext x
  rw [X.ang_apply, fderiv_add (((ha.scale _).diff _)) ((hb.scale _).diff _),
    fderiv_const_smul (ha.diff _), fderiv_const_smul (hb.diff _)]
  rfl

lemma clock_combo (hf : s.Weft f f') (hg : s.Weft g g') (r t : ℝ) :
    clockSolve (r • f + t • g) = r • clockSolve f + t • clockSolve g := by
  apply coef_ext
  intro k
  rw [coef_clock, coef_add, coef_add, coef_scale, coef_scale, coef_scale, coef_scale,
    coef_clock, coef_clock]
  split
  · rw [primitive_add ((hf k).left.scale _) ((hg k).left.scale _),
      primitive_smul, primitive_smul]
  · simp

end Seam

lemma mon_add (n) (a b) : mon n (a + b) = mon n a + mon n b := map_add _ _ _
lemma mon_zero (n) : mon n 0 = 0 := map_zero _
lemma mon_scale (n) (r : ℝ) (a) : mon n (r • a) = r • mon n a := by
  apply coef_ext
  intro k
  rw [coef_mon, coef_scale, coef_mon]
  split
  · rfl
  · exact (smul_zero _).symm

lemma radial_sub (m r f g) :
    radialSolve m r (f - g) = radialSolve m r f - radialSolve m r g := by
  apply coef_ext
  intro k
  simp only [coef_sub, coef_radial]
  split <;> simp [smul_sub]

lemma radial_combo (m r) (a b : ℝ) (f g) :
    radialSolve m r (a • f + b • g) = a • radialSolve m r f + b • radialSolve m r g := by
  apply coef_ext
  intro k
  simp only [coef_add, coef_radial, coef_scale]
  split
  · rw [smul_add, smul_comm _ a, smul_comm _ b]
  · simp

lemma euler_combo (a b : ℝ) (f g) :
    euler (a • f + b • g) = a • euler f + b • euler g := by
  apply coef_ext
  intro k
  simp only [coef_add, coef_euler, coef_scale]
  rw [smul_add, smul_comm _ a, smul_comm _ b]

/-! ## The quiet solution -/

namespace Quiet

def blank : Edge Base := ⟨0, 0, 1, 0⟩
def flat : Book := ⟨blank, 0⟩

variable {R : Type} [CommRing R]

lemma flp_zero {A : Type} [Zero A] : flp (0 : Two A) = 0 := rfl
lemma sumD_zero {A : Type} [AddZeroClass A] : sumD (0 : Two A) = 0 := add_zero _

lemma rows_zero {A B : Type} [Zero A] [Zero B] {f : A → B} (h : f 0 = 0) :
    rows f 0 = 0 := funext fun _ => h

lemma dot_zero {A B C : Type} [Zero A] [AddZeroClass C] {f : A → B → C}
    (h : ∀ b, f 0 b = 0) (y) : dotR f 0 y = 0 := by simp [dotR, sumD, outer, h]

lemma zero_inner (x : Row R) : innerR 0 x = 0 := by rw [innerR_comm, innerR_zero]

lemma mm_zero (u : Two R) : mm u 0 = 0 := funext fun _ => funext fun _ => innerR_zero _
lemma zero_mm (u : Two R) : mm 0 u = 0 := funext fun _ => funext fun _ => zero_inner _
lemma zero_contract (u : Two R) : contract 0 u = 0 := dot_zero zero_inner u
lemma contract_zero (u : Two R) : contract u 0 = 0 := by
  simp [contract, dotR, sumD, outer, innerR_zero]
lemma raise_zero (u : Two R) : raise u 0 = 0 := by rw [raise, zero_mm, mm_zero]

lemma adj_rd : adjB (rd : Two R) = rd := by
  rw [adjB, show sumD (rd : Two R) = 1 + 1 from rfl, add_smul, one_smul, add_sub_cancel_right]

variable [Algebra ℝ R]

lemma sym_zero : symB (0 : Two R) = 0 := by simp [symB, flp_zero]
lemma tf_zero (u : Two R) : tf u 0 = 0 := by simp [tf, sym_zero, contract_zero]

lemma ang_const (c : ℝ) : ang (fun _ : X => c) = 0 := by
  funext i x
  simp [X.ang_apply]

lemma ang_zero : ang (0 : PS) = 0 := by
  funext i
  refine coef_ext fun k => ?_
  rw [coef_ang]
  exact congrFun (ang_const 0) i

lemma ang_one : ang (1 : PS) = 0 := by
  funext i
  refine coef_ext fun k => ?_
  rw [← map_one (algebraMap ℝ PS), real_mon, coef_ang, coef_mon]
  split
  · exact congrFun (ang_const 1) i
  · exact congrFun (ang_const 0) i

lemma ang_rd : angB (rd : Two PS) = 0 := by
  funext i j k
  change ang (rd j k : PS) i = 0
  rw [rd]
  split <;> simp [ang_zero, ang_one]

lemma conn_rd : diffConn (rd : Two PS) = 0 := by
  funext i
  simp [diffConn, ang_rd, rows_zero flp_zero, flp_zero, dotR, sumD, outer]

lemma angR_zero {A : Type} [Zero A] [Ang A] (h : ang (0 : A) = 0) :
    angR (0 : Row A) = 0 := by rw [angR, rows_zero h, flp_zero]

lemma angB_zero {A : Type} [Zero A] [Ang A] (h : ang (0 : A) = 0) :
    angB (0 : Two A) = 0 := by rw [angB, rows_zero (angR_zero h), flp_zero]

lemma gauss_rd : gauss (rd : Two PS) = 1 := by
  have he : outer contract (0 : Three PS) 0 = 0 :=
    funext fun _ => funext fun _ => zero_contract _
  unfold gauss
  simp only [conn_rd, adj_rd, angT, rows_zero (angB_zero ang_zero), flp_zero, sumD_zero,
    rows_zero flp_zero, he, add_zero, sub_zero]
  have hc : contract (rd : Two PS) rd = 1 + 1 := by
    simp [contract, dotR, sumD, outer, rd_innerR, rd]
  rw [hc, half, ← map_one (algebraMap ℝ PS), ← map_add, ← map_mul]
  norm_num

lemma strain_zero (u : Two PS) : strain u 0 = 0 := by
  rw [strain, dot_zero (fun _ => zero_smul _ _), angR_zero ang_zero, sym_zero, sub_zero]

lemma wind_zero (u : Two PS) : wind u 0 = 0 := by
  rw [wind, strain_zero, zero_add]
  exact funext fun _ => funext fun _ => zero_mul _

lemma sphere_zero (u : Two PS) : divSphere u 0 = 0 := by
  have he : testAng u 0 = 0 := funext fun _ => contract_zero _
  simp [divSphere, mm_zero, divB, angB_zero ang_zero, sumD_zero, raise_zero, he]

lemma c : blank.c = 0 := by
  change littleC 0 = _
  rw [littleC, divB, angB_zero (show ang (0 : Base) = 0 from ang_const 0), sumD_zero, smul_zero]

lemma H2 : blank.H2 = 0 := by simp [Edge.H2, blank, contract_zero]
lemma b2 : blank.b2 = 0 := by simp [Edge.b2, blank, contract_zero]

lemma T1 : blank.T1 = 0 := by
  rw [Edge.T1, c, angR_zero (show ang (0 : Base) = 0 from ang_const 0), tf_zero]
  simp [blank, contract_zero]

lemma euler_zero : euler 0 = 0 :=
  coef_ext fun k => by rw [coef_euler, coef_zero, smul_zero]

lemma euler_one : euler 1 = 0 :=
  coef_ext fun k => by
    rw [coef_euler, ← map_one (algebraMap ℝ PS), real_mon, coef_mon, coef_zero]
    split
    · subst k; simp
    · exact smul_zero _

lemma radial_zero (m r) : radialSolve m r 0 = 0 := by
  simpa only [sub_self] using radial_sub m r 0 0

lemma clock_zero : clockSolve 0 = 0 :=
  coef_ext fun k => by
    rw [coef_clock, coef_zero]
    split
    · funext x; simp [primitive]
    · rfl

lemma H : flat.H = rd := by
  change rd + rows (rows (mon 1)) 0 + rows _ blank.H2 + 0 = _
  rw [H2, rows_zero (rows_zero (mon_zero _)), rows_zero (rows_zero (mon_zero _))]
  simp

lemma S : flat.S = 0 := by
  rw [Book.S, H]
  have he : rows (rows euler) rd = 0 := by
    funext i j
    change euler (rd i j) = 0
    rw [rd]
    split
    · exact euler_one
    · exact euler_zero
  rw [he, smul_zero]

lemma focusing : flat.focusing = 0 := by
  rw [Book.focusing, rhsB, S, contract_zero, mul_zero]

lemma lowB : flat.lowB = 0 := congrArg (mon 2) b2 |>.trans (mon_zero 2)

lemma B : flat.B = 0 := by rw [Book.B, lowB, focusing, radial_zero, add_zero]

lemma newE : flat.newE = 0 := by rw [Book.newE, focusing, mul_zero, radial_zero]
lemma E : flat.E = 1 := by rw [Book.E, newE, add_zero, Book.lowE, lowB, add_zero]

lemma shift : flat.shift = 0 :=
  (congrArg (rows (mon 1)) c).trans (rows_zero (mon_zero _))
lemma spin : flat.spin = 0 := rows_zero (mon_zero _)

lemma z : flat.z = 0 := by
  simp [Book.z, Book.lowZ, shift, spin, rhsZ, S, sphere_zero, B, ang_zero,
    rows_zero (radial_zero ..)]

lemma W : flat.W = 0 := by rw [Book.W, tors, z, B, ang_zero, add_zero]

lemma Q : flat.Q = 0 := by
  simp [Book.Q, Book.lowQ, shift, rhsQ, z, W, mv_zero, rows_zero (radial_zero ..)]

lemma y : flat.y = -half + v := by
  rw [Book.y, rhsY, E, H, W, wind_zero, contract_zero, gauss_rd,
    sub_zero, mul_one, mul_one]
  have he : radialSolve 2 1 (-half) = 0 :=
    coef_ext fun k => by
      rw [coef_radial, coef_zero]
      split
      · rw [coef_neg, half, real_mon, coef_mon, ite_eq_right (by omega), neg_zero, smul_zero]
      · rfl
  rw [he, add_zero, v_mon]
  rfl

lemma F : flat.F = half - v := by
  rw [Book.F, packF, Q, y, divR, angR_zero ang_zero, sumD_zero, mul_zero, add_zero]
  abel

lemma lowT : flat.lowT = 0 := by
  change rows (rows (mon 0)) 0 + rows _ blank.T1 = _
  rw [T1, rows_zero (rows_zero (mon_zero _)), rows_zero (rows_zero (mon_zero _)), add_zero]

lemma newT : flat.newT = 0 := by
  simp [Book.newT, rhsT, S, raise_zero, zero_contract, W, wind_zero, tf_zero,
    rows_zero (rows_zero (radial_zero ..))]

lemma T : flat.T = 0 := by rw [Book.T, lowT, newT, add_zero]

lemma newH : flat.newH = 0 := by
  simp [Book.newH, Book.integrand, rhsH, T, S, Q, mv_zero, strain_zero, tf_zero,
    rows_zero (rows_zero clock_zero)]

lemma step_zero : step blank 0 = 0 := Tails.ext newH newE newT

lemma picard_zero (n) : picard blank n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [picard, ih, step_zero]

lemma stable_zero : stable blank = 0 := by
  have h (k) := stable_through blank (k + 1)
  simp_rw [picard_zero] at h
  apply Tails.ext
  · funext i j; exact coef_ext fun k => (h k).H i j k (by omega)
  · exact coef_ext fun k => (h k).E k (by omega)
  · funext i j; exact coef_ext fun k => (h k).T i j k (by omega)

lemma book_flat : book blank = flat := by rw [book, stable_zero]; rfl

end Quiet

/-! ## Transfer through the Picard solution -/

namespace Seam
variable (s : Seam)

lemma joinRel : AngRel s.O s.Joins where
  orth := s.orth
  real := Joins.const
  add _ _ _ _ := Joins.add
  mul _ _ _ _ := Joins.mul
  ang _ _ := Joins.ang
  linear _ _ _ _ _ hf hg r t := funext (ang_combo hf.left hg.left r t)

lemma weftRel : AngRel s.O s.Weft where
  orth := s.orth
  real r := by rw [real_mon]; exact (Joins.const r).mon 0
  add _ _ _ _ := Weft.add
  mul _ _ _ _ := Weft.mul
  ang _ _ := Weft.ang
  linear _ _ _ _ _ hf hg r t := by
    funext i
    refine coef_ext fun k => ?_
    rw [coef_ang, coef_add, coef_scale, coef_scale, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      coef_add, coef_scale, coef_scale, coef_ang, coef_ang]
    exact ang_combo (hf k).left (hg k).left r t i

abbrev WeftR := rowsRel s.O s.Weft
abbrev WeftB := rowsRel s.O s.WeftR

lemma monComp (m) : Compares s.O s.Joins s.Weft (mon m) (mon m) where
  app _ _ h := h.mon m
  lin _ _ _ _ _ _ _ _ _ := by rw [mon_add, mon_scale, mon_scale]

lemma monR (m) : Compares s.O (rowsRel s.O s.Joins) s.WeftR
    (rows (mon m)) (rows (mon m)) :=
  (s.monComp m).rows s.joinRel.lin s.orth

lemma monB (m) : Compares s.O (rowsRel s.O (rowsRel s.O s.Joins)) s.WeftB
    (rows (rows (mon m))) (rows (rows (mon m))) :=
  (s.monR m).rows s.joinRel.row s.orth

lemma eulerComp : Compares s.O s.Weft s.Weft euler euler where
  app _ _ := Weft.euler
  lin _ _ _ _ _ _ _ r t := euler_combo r t _ _

lemma radialComp (m r) :
    Compares s.O s.Weft s.Weft (radialSolve m r) (radialSolve m r) where
  app _ _ h := h.radial m r
  lin _ _ _ _ _ _ _ _ _ := radial_combo ..

lemma clockComp : Compares s.O s.Weft s.Weft clockSolve clockSolve where
  app _ _ := Weft.clock
  lin _ _ _ _ _ := clock_combo

lemma indexR {d : PS → PS} (h : Compares s.O s.Weft s.Weft d d) {x y}
    (hx : s.WeftR x y) : s.WeftR (rows d x) (rows d y) :=
  (h.rows s.weftRel.lin s.orth).app hx

lemma indexB {d : PS → PS} (h : Compares s.O s.Weft s.Weft d d) {x y}
    (hx : s.WeftB x y) : s.WeftB (rows (rows d) x) (rows (rows d) y) :=
  ((h.rows s.weftRel.lin s.orth).rows s.weftRel.row s.orth).app hx

structure Threads (a b : Tails) : Prop where
  h : s.WeftB a.h b.h
  e : s.Weft a.e b.e
  t : s.WeftB a.t b.t

abbrev Joined := Edge.Match s.O s.Joins

structure Alike (a b : Book) : Prop where
  edge : s.Joined a.edge b.edge
  old : s.Threads a.old b.old

namespace Alike

variable {s} {a b : Book} (h : s.Alike a b)
include h

lemma shift : s.WeftR a.shift b.shift := (s.monR 1).app (s.joinRel.littleC h.edge.C_)

lemma H : s.WeftB a.H b.H :=
  s.weftRel.block.add (s.weftRel.block.add
    (s.weftRel.block.add s.weftRel.rd ((s.monB _).app h.edge.C_))
    ((s.monB _).app (s.joinRel.H2 h.edge))) h.old.h

lemma S : s.WeftB a.S b.S :=
  s.weftRel.timesBlock.app s.weftRel.half (s.indexB s.eulerComp h.H)

lemma focusing : s.Weft a.focusing b.focusing :=
  s.weftRel.rhsB h.H h.S

lemma lowB : s.Weft a.lowB b.lowB := (s.joinRel.b2 h.edge).mon _

lemma B : s.Weft a.B b.B := h.lowB.add (h.focusing.radial _ _)

lemma lowE : s.Weft a.lowE b.lowE := s.weftRel.one.add h.lowB

lemma oldE : s.Weft a.oldE b.oldE := h.lowE.add h.old.e

lemma newE : s.Weft a.newE b.newE := (h.oldE.mul h.focusing).radial _ _

lemma E : s.Weft a.E b.E := h.lowE.add h.newE

lemma z : s.WeftR a.z b.z :=
  s.weftRel.row.add (s.weftRel.row.add h.shift ((s.monR _).app h.edge.j))
    (s.indexR (s.radialComp _ _) (s.weftRel.rhsZ h.H h.S h.B))

lemma W : s.WeftR a.W b.W := s.weftRel.tors h.B h.z

lemma Q : s.WeftR a.Q b.Q :=
  s.weftRel.row.add (s.weftRel.row.neg h.shift)
    (s.indexR (s.radialComp _ _) (s.weftRel.rhsQ h.H h.E h.z h.W))

lemma y : s.Weft a.y b.y :=
  ((s.weftRel.lin.neg s.weftRel.half).add (h.edge.n.mon _)).add
    ((s.weftRel.rhsY h.H h.E h.W).radial _ _)

lemma F : s.Weft a.F b.F := s.weftRel.packF h.Q h.y

lemma lowT : s.WeftB a.lowT b.lowT :=
  s.weftRel.block.add ((s.monB _).app h.edge.t) ((s.monB _).app (s.joinRel.T1 h.edge))

lemma oldT : s.WeftB a.oldT b.oldT := s.weftRel.block.add h.lowT h.old.t

lemma newT : s.WeftB a.newT b.newT :=
  s.indexB (s.radialComp _ _) (s.weftRel.rhsT h.H h.S h.E h.y h.W h.oldT)

lemma T : s.WeftB a.T b.T := s.weftRel.block.add h.lowT h.newT

lemma integrand : s.WeftB a.integrand b.integrand :=
  s.weftRel.timesBlock.app .v (s.weftRel.rhsH h.H h.S h.Q h.F h.T)

lemma next : s.Threads a.next b.next :=
  ⟨s.indexB s.clockComp h.integrand, h.newE, h.newT⟩

end Alike

variable {s} {e e' : Edge Base}

lemma Joined.picard (h : s.Joined e e') (n) : s.Threads (picard e n) (picard e' n) := by
  induction n with
  | zero => exact ⟨s.weftRel.block.zero, s.weftRel.zero, s.weftRel.block.zero⟩
  | succ n ih =>
    have hh : s.Alike ⟨_, _⟩ ⟨_, _⟩ := ⟨h, ih⟩
    exact hh.next

lemma Joined.stable (h : s.Joined e e') : s.Threads (stable e) (stable e') := by
  unfold Series.stable
  constructor
  · intro i j k
    have hh := (h.picard (k + 1)).h i j k
    simpa only [Pi.add_apply, Pi.smul_apply, coef_add, coef_scale, coef_mk] using hh
  · intro k; simp only [coef_mk]
    exact (h.picard (k + 1)).e k
  · intro i j k
    have hh := (h.picard (k + 1)).t i j k
    simpa only [Pi.add_apply, Pi.smul_apply, coef_add, coef_scale, coef_mk] using hh

lemma Joined.book (h : s.Joined e e') : s.Alike (book e) (book e') :=
  ⟨h, h.stable⟩

lemma silk_face {x : Row Base} (hx : ∀ j, Silk (x j)) (O : Two ℝ) (i) :
    Silk (faceRow O x i) := ((hx _).scale _).add ((hx _).scale _)

lemma silk_face2 {x : Two Base} (hx : ∀ j k, Silk (x j k)) (O : Two ℝ) (i j) :
    Silk (faceRow O (faceRow O x i) j) :=
  silk_face (fun k => ((hx _ k).scale _).add ((hx _ k).scale _)) O j

lemma joined (he : Seeded e) (he' : Seeded e')
    (h : ∀ u R, u ≤ s.t →
      Edge.MatchAt s.O (u, R, s.p) (u, s.map R, s.q) e e') : s.Joined e e' where
  C_ i j := ⟨silk_face2 he.smoothC _ i j, he'.smoothC i j,
    fun u R hu => (h u R hu).C_ i j⟩
  t i j := ⟨silk_face2 he.smoothT _ i j, he'.smoothT i j,
    fun u R hu => (h u R hu).t i j⟩
  n := ⟨he.smoothN, he'.smoothN, fun u R hu => (h u R hu).n⟩
  j i := ⟨silk_face he.smoothJ _ i, he'.smoothJ i,
    fun u R hu => (h u R hu).j i⟩

def early (p : V 4) : Seam := ⟨.id, rd, .rd_orth, p, p, 0, le_rfl⟩

lemma early_map (p R) : (early p).map R = R := turn_rd R

lemma early_joined (he : Seeded e) (p) : (early p).Joined e Quiet.blank := by
  constructor
  · exact rowId.mk2 fun i j => ⟨he.smoothC i j, .const 0, fun u R hu => he.quietC _ hu i j⟩
  · exact rowId.mk2 fun i j => ⟨he.smoothT i j, .const 0, fun u R hu => he.quietT _ hu i j⟩
  · exact ⟨he.smoothN, .const 1, fun u R hu => he.quietN _ hu⟩
  · exact rowId.mk fun i => ⟨he.smoothJ i, .const 0, fun u R hu => he.quietJ _ hu i⟩

end Seam

/-- Smooth coefficients and early solution linear in v. -/
structure Start (f : PS) (c d : ℝ) : Prop where
  silky : Silky f
  eq (x : X) : x.u ≤ 0 → ∀ k, coef f k x = if k = 0 then c else if k = 1 then d else 0

open Seam Quiet

lemma Start.make (h : ∀ p, (early p).Weft f g) {c d}
    (hg : ∀ k x, coef g k x = if k = 0 then c else if k = 1 then d else 0) :
    Start f c d where
  silky k := (h 0 k).left
  eq x hx k := ((h x.par k).eq x.u x.frame hx).trans (hg _ _)

lemma Start.const (h : ∀ p, (early p).Weft f g) {c} (hg : g = algebraMap ℝ PS c) :
    Start f c 0 := by
  apply Start.make h
  intro k x
  rw [hg, real_mon, coef_mon]
  simp
  split <;> rfl

lemma Start.zero (h : ∀ p, (early p).Weft f g) (hg : g = 0) : Start f 0 0 :=
  Start.const h (by rw [hg, map_zero])

def Book.Starts (b : Book) := ∀ p, (early p).Alike b Quiet.flat

lemma starts {e} (h : Seeded e) : (book e).Starts := by
  intro p
  rw [← book_flat]
  exact (early_joined h p).book

lemma rd_real {R : Type} [CommRing R] [Algebra ℝ R] (i j) :
    algebraMap ℝ R (rd i j) = rd i j := by simp [rd]

namespace Book.Starts

variable {b : Book} (h : b.Starts)
include h

lemma H (i j) : Start (b.H i j) (rd i j) 0 :=
  Start.const (fun p => rowId.app2 (h p).H i j) (by rw [Quiet.H, rd_real])

lemma B : Start b.B 0 0 :=
  Start.zero (fun p => (h p).B) Quiet.B

lemma E : Start b.E 1 0 :=
  Start.const (fun p => (h p).E) (by rw [Quiet.E, map_one])

lemma z (i) : Start (b.z i) 0 0 :=
  Start.zero (fun p => rowId.app (h p).z i) (congrFun Quiet.z i)

lemma Q (i) : Start (b.Q i) 0 0 :=
  Start.zero (fun p => rowId.app (h p).Q i) (congrFun Quiet.Q i)

lemma T (i j) : Start (b.T i j) 0 0 :=
  Start.zero (fun p => rowId.app2 (h p).T i j) (by rw [Quiet.T]; rfl)

lemma y : Start b.y (-half) 1 := by
  apply Start.make (fun p => (h p).y)
  intro k x
  rw [Quiet.y, v_mon, coef_add, coef_neg]
  simp only [half, real_mon, coef_mon]
  rcases k with _|_|k <;> simp

lemma F : Start b.F half (-1) := by
  apply Start.make (fun p => (h p).F)
  intro k x
  rw [Quiet.F, v_mon, coef_sub]
  simp only [half, real_mon, coef_mon]
  rcases k with _|_|k <;> simp

end Book.Starts

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series
