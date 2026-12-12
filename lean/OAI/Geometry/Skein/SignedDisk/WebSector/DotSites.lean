import OAI.Geometry.Skein.SignedDisk.WebSector.Coherence

/-!
Dot sites of a composite web restrict to its factors and connect adjacent colorings.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam

namespace DotSite
open Finset
variable {C : Type}

def toggleDot (i : C) (a : Colors C) : Colors C := fun j => if j = i then !(a j) else a j

lemma toggleDot_toggleDot (i : C) (a : Colors C) : toggleDot i (toggleDot i a) = a := by
  funext j
  unfold toggleDot
  split <;> simp_all

variable [Fintype C]

lemma scale_toggleDot (i : C) (a p : Colors C) :
    monomial (toggleDot i a) p = Lee.sign (p i) * monomial a p := by
  conv_rhs =>
    rw [← show ∏ j, (if j=i then Lee.sign (p j) else 1) = Lee.sign (p i) by simp,
      monomial, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  unfold toggleDot
  split
  · cases a j
    · simp only [Bool.not_false, factor_dot, factor_unit, div_eq_mul_inv]
    · exact (sign_mul_dot _).symm
  · simp

lemma dotCount_toggleDot (i : C) (a : Colors C) :
    degree (toggleDot i a) = degree a + (if a i then -2 else 2) := by
  conv_rhs =>
    rw [← show ∑ j, (if j = i then (if a j then (-2 : ℤ) else 2) else 0) = _ from
      (sum_ite_eq' univ i (fun j => if a j then (-2 : ℤ) else 2)).trans (ite_eq_left (mem_univ i)),
      degree, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold toggleDot
  split <;> cases a j <;> rfl

lemma bias_toggleDot [d : DecidableEq C] (i : C) (a : Colors C) (x y : Amplitude (Colors C))
    (h : ∀ p, y p = Lee.sign (p i) * x p) :
    coeff a y = coeff (toggleDot i a) x := by
  rw [coeff_apply, coeff_apply]
  apply sum_congr rfl
  intro p _
  have eq : (fun j => !(toggleDot i a j)) = toggleDot i (fun j => !(a j)) := by
    funext j; unfold toggleDot; split <;> rfl
  rw [h, eq, scale_toggleDot]
  ring

end DotSite

variable {a b : BoundaryDegree}

structure DotSite (x : Web a b) where
  read : ∀ {X : Type}, x.Coloring X → X
  colorMap : ∀ {X Y : Type} (f : X → Y) (s), read (Coloring.recolor f s) = f (read s)

namespace DotSite
variable {x : Web a b}

def dot (n : DotSite x) : x.Matrix x :=
  Matrix.diagonal fun s => Lee.sign (n.read s)

lemma dot_entry (n : DotSite x) (t s : x.BinaryColoring) :
    n.dot t s = if t = s then Lee.sign (n.read t) else 0 :=
  Matrix.diagonal_apply _ _ _

theorem inDegree (n : DotSite x) : IsPolynomialAt 2 n.dot := by
  constructor
  · intro t s h
    rw [dot_entry]
    exact ite_eq_right (fun e => h (by cases e; exact ⟨rfl, rfl⟩))
  intro C _ c p hp
  let i := n.read ((c.equiv C id : CompatiblePair _ _ C).target)
  have eq :
      ∀ r, DiskBasis.normalizedEntries c n.dot r = Lee.sign (r i) *
        DiskBasis.normalizedEntries c 1 r := by
    intro r
    rw [DiskBasis.normalizedEntries_apply, DiskBasis.normalizedEntries_apply, dot_entry,
        Matrix.one_apply]
    have hi : n.read ((c.equiv Bool r : CompatiblePair _ _ _).target) = r i := by
      refine Eq.trans ?_ (n.colorMap r _)
      apply congrArg
      exact congrArg CompatiblePair.target (ColoringSystem.NaturalEquiv.natural c r id)
    rw [hi]
    split <;> ring
  rw [DiskBasis.coeff_apply, bias_toggleDot i p _ _ eq] at hp
  have h := x.one_inDegree.2 C c _ hp
  rw [DiskBasis.degree, dotCount_toggleDot, isParameterDegree_iff] at h
  rw [isParameterDegree_iff, DiskBasis.degree]
  split at h <;> omega

def SeparatesColors (P : DotSite x → Prop) : Prop :=
  ∀ s t : x.BinaryColoring, leftBoundary s = leftBoundary t → (∀ n, P n → n.read s = n.read t) → s = t

theorem separatesColors : SeparatesColors (fun _ : DotSite x => True) := by
  intro s t _ h
  ext
  · rename_i i; exact h ⟨fun v => v.L i, by intros; rfl⟩ trivial
  · rename_i i; exact h ⟨fun v => v.R i, by intros; rfl⟩ trivial
  · rename_i i; exact h ⟨fun v => v.inside i, by intros; rfl⟩ trivial

variable {V : Type} {ℓ : WebSector.Matching a b}

theorem SeparatesColors.circle {P : DotSite x → Prop} (h : SeparatesColors P)
    (w : Components x.diagram ℓ.arc V) (i : V) :
    ∃ n : DotSite x, P n ∧ ∀ t : x.BinaryColoring, n.read t = w.loop t i := by
  let C := BoundaryEnds a b ⊕ V
  let s := w.coloringEquiv C (Sum.inl, Sum.inr)
  have hn : ∃ n : DotSite x, P n ∧ n.read s = Sum.inr i := by
    by_contra! bad
    let f : C → Bool := fun _ => false
    let g : C → Bool := fun j => decide (j = Sum.inr i)
    have L : (s.recolor f).L = (s.recolor g).L := by
      simp [s, w.natural, w.left_extend]
      funext j
      simp [f, g]
    have al : SameEnds (s.recolor f) (s.recolor g) := ⟨L, by rw [w.right_eq, w.right_eq, L]⟩
    have eq := h _ _ ((WebSector.aligned_iff _ _).mp al).1 (fun n hn => by
      rw [n.colorMap, n.colorMap]; simp [f, g, bad n hn])
    have := congrArg (fun t => w.loop t i) eq
    simp [s, w.natural, w.loop_at, f, g] at this
  obtain ⟨n, p, u⟩ := hn
  refine ⟨n, p, ?_⟩
  intro t
  obtain ⟨⟨f, g⟩, rfl⟩ := (w.coloringEquiv _).surjective t
  have := n.colorMap (Sum.elim f g) s
  rw [u, w.natural] at this
  rw [w.loop_at]
  exact this

theorem dot_turn [Fintype V] (n : DotSite x) (w : Components x.diagram ℓ.arc V)
    (i : V) (h : ∀ t : x.BinaryColoring, n.read t = w.loop t i) (p : Colors V) :
    n.dot * ThroughMatching.loopMatrix ℓ.web.diagram w p = ThroughMatching.loopMatrix _ w
      (toggleDot i p) := by
  ext t s
  rw [dot, Matrix.diagonal_mul, h]
  simp only [ThroughMatching.loopMatrix, Matrix.of_apply, scale_toggleDot]
  split <;> simp

end DotSite

variable {c d e f : BoundaryDegree}

structure Restriction (z : Web e f) (x : Web a b) where
  restrict : ∀ {X}, z.Coloring X → x.Coloring X
  colorMap : ∀ {X Y} (p : X → Y) s, restrict (Coloring.recolor p s) = Coloring.recolor p (restrict s)

def Restriction.dotSite {z : Web e f} {x : Web a b} (w : Restriction z x) (n : DotSite x) :
    DotSite z where
  read s := n.read (w.restrict s)
  colorMap p s := by rw [w.colorMap,n.colorMap]

structure Restrictions (B : BinaryOp (webModel a b) (webModel c d) (webModel e f)) where
  left : ∀ {x : Web a b} {y : Web c d}, Restriction (B.obj x y) x
  right : ∀ {x : Web a b} {y : Web c d}, Restriction (B.obj x y) y
  view : ∀ {x : Web a b} {y : Web c d}
    (t s : Web.BinaryColoring (B.obj x y)),
    left.restrict t = left.restrict s → right.restrict t = right.restrict s → t = s
  leftBoundary : ∀ {x : Web a b} {y : Web c d}
    (t s : Web.BinaryColoring (B.obj x y)), leftBoundary t = leftBoundary s →
    leftBoundary (left.restrict t) = leftBoundary (left.restrict s) ∧
    (left.restrict t = left.restrict s → leftBoundary (right.restrict t) = leftBoundary (right.restrict s))
  entries : ∀ {x x' : Web a b} {y y' : Web c d}
    (p q) (F : x.Matrix x') (G : y.Matrix y'), ∃ u : ℂˣ, ∀ t s,
    B.matrixMap p q F G t s = (u : ℂ) *
      (F (left.restrict t) (left.restrict s) * G (right.restrict t) (right.restrict s))

def restrictionsX (a b c : BoundaryDegree) : Restrictions (stack a b c) where
  left := ⟨WebSector.leftColors, fun _ _ => leftColors_colorMap ..⟩
  right := ⟨WebSector.rightColors, fun _ _ => rightColors_colorMap ..⟩
  view _ _ := stack_ext
  leftBoundary {x y} t s h := by
    refine ⟨?_, ?_⟩
    · exact (leftBoundary_stack t).symm.trans (h.trans (leftBoundary_stack s))
    · intro (h : WebSector.leftColors t = WebSector.leftColors s)
      change leftBoundary (WebSector.rightColors t) = leftBoundary (WebSector.rightColors s)
      erw [← seam, ← seam, h]
  entries _ _ _ _ := ⟨1, fun _ _ => by rw [Units.val_one, one_mul]; rfl⟩

def restrictionsY (L : e = a+c) (R : f = b+d) : Restrictions (beside L R) where
  left := ⟨lo, fun _ _ => lo_colorMap ..⟩
  right := ⟨hi, fun _ _ => hi_colorMap ..⟩
  view _ _ := side_ext
  leftBoundary {x y} t s h := by
    replace h := (leftBoundary_side t).symm.trans (h.trans (leftBoundary_side s))
    obtain ⟨h, k⟩ := (List.append_inj h (by simp only [leftBoundary_length]))
    exact ⟨h, fun _ => k⟩
  entries p q F G := ⟨_, fun _ _ => sideMatrix_entry L R q F G _ _⟩

namespace Restrictions
variable {B : BinaryOp (webModel a b) (webModel c d) (webModel e f)} (P : Restrictions B)
variable {x : Web a b} {y : Web c d}

theorem separatesColors {U : DotSite x → Prop} {V : DotSite y → Prop}
    {W : DotSite (B.obj x y) → Prop}
    (u : DotSite.SeparatesColors U) (v : DotSite.SeparatesColors V)
    (f : ∀ n, U n → W (P.left.dotSite n)) (g : ∀ n, V n → W (P.right.dotSite n)) :
      DotSite.SeparatesColors W := by
  intro t s w read
  have k := P.leftBoundary t s w
  have q := u _ _ k.1 (fun n hn => read _ (f n hn))
  exact P.view _ _ q (v _ _ (k.2 q) fun n hn => read _ (g n hn))

theorem dot_l (n : DotSite x) :
    ∃ u : ℂˣ, B.matrixMap 2 0 n.dot (1 : y.Matrix y) =
      (u : ℂ) • (P.left.dotSite n).dot := by
  obtain ⟨u, h⟩ := P.entries 2 0 n.dot (1 : y.Matrix y)
  refine ⟨u, ?_⟩
  ext t s
  rw [h, DotSite.dot_entry, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, DotSite.dot_entry]
  congr 1
  by_cases g : t = s
  · subst s; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, mul_one]; rfl
  rw [ite_eq_right g]
  split
  · rename_i i; rw [ite_eq_right fun j => g (P.view _ _ i j), mul_zero]
  · exact zero_mul _

theorem dot_r (n : DotSite y) :
    ∃ u : ℂˣ, B.matrixMap 0 2 (1 : x.Matrix x) n.dot =
      (u : ℂ) • (P.right.dotSite n).dot := by
  obtain ⟨u, h⟩ := P.entries 0 2 (1 : x.Matrix x) n.dot
  refine ⟨u, ?_⟩
  ext t s
  rw [h, DotSite.dot_entry, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, DotSite.dot_entry]
  congr 1
  by_cases g : t = s
  · subst s; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, one_mul]; rfl
  rw [ite_eq_right g]
  split
  · rename_i i; rw [ite_eq_right fun j => g (P.view _ _ i j), mul_zero]
  · exact zero_mul _

end Restrictions

def positive (x : Web a b) : x.BinaryColoring :=
  ⟨fun _ => true, fun _ => true, fun _ => true, fun i => by
    cases e : x.diagram.strands i <;> cases i <;> rfl⟩

lemma colorMap_positive {x : Web a b} (s : x.BinaryColoring) :
    s.recolor (fun _ => true) = positive x := by ext <;> rfl

lemma Restriction.positive_eq {z : Web e f} {x : Web a b} (w : Restriction z x) :
    w.restrict (positive z) = positive x := by
  rw [← colorMap_positive (positive z), w.colorMap, colorMap_positive]

structure PreservesPositive {x y : Web a b} (F : x.Matrix y) : Prop where
  nonzero_entry : F (positive y) (positive x) ≠ 0
  source_unique : ∀ s, F (positive y) s ≠ 0 → s = positive x
  target_unique : ∀ t, F t (positive x) ≠ 0 → t = positive y

lemma Restrictions.preservesPositive {B : BinaryOp (webModel a b) (webModel c d) (webModel e f)}
    (P : Restrictions B)
    {x x' : Web a b} {y y' : Web c d}
    {F : x.Matrix x'} {G : y.Matrix y'}
    (hf : PreservesPositive F) (hg : PreservesPositive G) (p q : ℤ) :
    PreservesPositive (x := B.obj x y) (y := B.obj x' y') (B.matrixMap p q F G) := by
  obtain ⟨u, h⟩ := P.entries p q F G
  constructor
  · rw [h]
    simp only [Restriction.positive_eq]
    exact mul_ne_zero u.ne_zero (mul_ne_zero hf.nonzero_entry hg.nonzero_entry)
  · intro s nz
    simp only [h, Restriction.positive_eq, mul_ne_zero_iff] at nz
    apply P.view <;> rw [Restriction.positive_eq]
    · exact hf.source_unique _ nz.2.1
    · exact hg.source_unique _ nz.2.2
  · intro t nz
    simp only [h, Restriction.positive_eq, mul_ne_zero_iff] at nz
    apply P.view <;> rw [Restriction.positive_eq]
    · exact hf.target_unique _ nz.2.1
    · exact hg.target_unique _ nz.2.2

namespace PreservesPositive
variable {x y z : Web a b}

theorem nonzero {F : x.Matrix y} (h : PreservesPositive F) : F ≠ 0 :=
  fun e => h.nonzero_entry (by rw [e]; rfl)

theorem one (x : Web a b) : PreservesPositive (1 : x.Matrix x) := by
  constructor
  · simp
  · intro s h
    by_contra g; exact h (by simp [Ne.symm g])
  · intro t h
    by_contra g; exact h (by simp [g])

theorem transpose {F : x.Matrix y} (h : PreservesPositive F) :
    PreservesPositive (x := y) (y := x) F.transpose := ⟨h.nonzero_entry, h.target_unique,
        h.source_unique⟩

theorem mul {F : x.Matrix y} {G : y.Matrix z} (hg : PreservesPositive G)
    (hf : PreservesPositive F) :
    PreservesPositive (x := x) (y := z) (G*F) := by
  have left (s) : (G*F) (positive z) s = G (positive z) (positive y) * F (positive y) s := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single
    · intro u _ hu; rw [not_not.mp (mt (hg.source_unique _) hu), zero_mul]
    · simp
  have right (t) : (G*F) t (positive x) = G t (positive y) * F (positive y) (positive x) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single
    · intro u _ hu; rw [not_not.mp (mt (hf.target_unique _) hu), mul_zero]
    · simp
  constructor
  · rw [left]; exact mul_ne_zero hg.nonzero_entry hf.nonzero_entry
  · intro s h
    rw [left] at h
    exact hf.source_unique _ (right_ne_zero_of_mul h)
  · intro t h
    rw [right] at h
    exact hg.target_unique _ (left_ne_zero_of_mul h)

end PreservesPositive

/-! The bottom of a Hom. -/
namespace LeastDegree
variable {C : Type} [Fintype C]

lemma dotCount_lt {p : Colors C} (h : p ≠ undotted C) : degree (undotted C) < degree p := by
  apply Finset.sum_lt_sum
  · intro i _; simp [dotDegree, undotted]; split <;> decide
  · obtain ⟨i, w⟩ := Function.ne_iff.mp h
    refine ⟨i, Finset.mem_univ _, ?_⟩
    cases e : p i
    · exact False.elim (w e)
    · exact (by decide : (-1 : ℤ) < 1)

lemma dotCount_le (p : Colors C) : degree (undotted C) ≤ degree p := by
  by_cases h : p = undotted C
  · rw [h]
  · exact (dotCount_lt h).le

variable {A B : Type} [Fintype A] {M N : Complexes.Matching A B} {F : M.StateMatrix N}
    (c : (M.pairSystem N).Coordinates C)

abbrev minDegree := DiskBasis.degree c (undotted C)

abbrev mat := DiskBasis.basisMatrix c (undotted C)

lemma inDegree_cell (p : Colors C) :
    IsPolynomialAt (DiskBasis.degree c p) (DiskBasis.basisMatrix c p) := by
  refine (isPolynomialAt_iff_coeff c).mpr ⟨DiskBasis.basisMatrix_mem_weighted c p, ?_⟩
  intro b h
  rw [DiskBasis.coeff_apply, DiskBasis.normalizedEntries_basisMatrix, @coeff_monomial _ _
      (fun a b => Classical.propDecidable (a = b))] at h
  split at h
  · subst b; rw [isParameterDegree_iff]; omega
  · contradiction

lemma cell_nz (p : Colors C) {t s} (e : SameEnds s t) :
    DiskBasis.basisMatrix c p t s ≠ 0 := by
  unfold DiskBasis.basisMatrix DiskBasis.ofNormalizedEntries
  rw [extendByZero_apply e]
  exact mul_ne_zero (by simp) (monomial_ne_zero _ _)

theorem bound {q} (u : IsPolynomialAt q F) (hne : F ≠ 0) :
    minDegree c ≤ q := by
  by_contra! lt
  apply hne
  apply DiskBasis.eq_zero_of_coeff_eq_zero c u.1
  intro p
  by_contra nz
  have h := (isParameterDegree_iff _).mp (u.2 C c p nz)
  have := dotCount_le p
  unfold minDegree DiskBasis.degree at *
  omega

theorem least (u : IsPolynomialAt (minDegree c) F) : ∃ k : ℂ, F = k • mat c := by
  refine ⟨DiskBasis.coeff c (undotted C) F, (DiskBasis.sum_coeff_smul c u.1).symm.trans ?_⟩
  exact Finset.sum_eq_single (undotted C) (fun p _ h => by
    have zero : DiskBasis.coeff c p F = 0 := by
      by_contra nz
      have le := (isParameterDegree_iff _).mp (u.2 C c p nz)
      have := dotCount_lt h
      unfold minDegree DiskBasis.degree at *
      omega
    rw [zero,zero_smul]) (by simp)

theorem proportional {G : M.StateMatrix N} (u : IsPolynomialAt (minDegree c) F)
    (v : IsPolynomialAt (minDegree c) G) (nz : G ≠ 0) : ∃ k : ℂ, F = k • G := by
  obtain ⟨s, rfl⟩ := least c u
  obtain ⟨t, rfl⟩ := least c v
  have ht : t ≠ 0 := by rintro rfl; exact nz (zero_smul ..)
  exact ⟨s/t, by rw [smul_smul, div_mul_cancel₀ _ ht]⟩

end LeastDegree

namespace PreservesPositive
variable {x y : Web a b}

theorem nonneg_endo {F : x.Matrix x} (h : PreservesPositive F) {q} (u : IsPolynomialAt q F) :
    0 ≤ q := by
  let c := Matching.orbitCoordinates x.diagram x.diagram
  let G := LeastDegree.mat c
  have nz : F*G ≠ 0 := by
    suffices v : (F*G) (positive x) (positive x) ≠ 0 from fun z => v (by rw [z]; rfl)
    rw [Matrix.mul_apply, Finset.sum_eq_single (positive x)]
    · exact mul_ne_zero h.nonzero_entry (LeastDegree.cell_nz c _ ⟨rfl, rfl⟩)
    · intro s _ hs; rw [not_not.mp (mt (h.source_unique _) hs), zero_mul]
    · simp
  have le := LeastDegree.bound c ((LeastDegree.inDegree_cell c _).mul u) nz
  change LeastDegree.minDegree c ≤ q+LeastDegree.minDegree c at le
  omega

theorem nonneg {F : x.Matrix y} (h : PreservesPositive F) {q} (u : IsPolynomialAt q F) : 0 ≤ q := by
  have := (h.transpose.mul h).nonneg_endo (u.mul (inDegree_transpose u))
  omega

end PreservesPositive

namespace Matching
open BoundaryOrder

abbrev incomingColors (x : BoundaryEnds a b) := order a b (.inl x)

abbrev outlet (y : BoundaryEnds b a) := order a b (.inr y)

lemma intRec (e : BoundaryEnds a b ≃ BoundaryEnds b a) :
    PreservesProduct (arcDiagram e) ↔
      ∀ c : BoundaryOrder.Boundary a b → SymmetricGroupThree, (∀ x, c (outlet (e x)) =
          (c (Matching.incomingColors x))⁻¹) →
        (List.ofFn c).prod = 1 := by
  rw [intRec_home]
  refine forall_congr' fun c => imp_congr ?_ .rfl
  constructor
  · intro h x
    exact (congrArg c (at_left _ _)).symm.trans (h _)
  · intro h i
    obtain ⟨x|y,rfl⟩ := (order a b).surjective i
    · rw [at_left]; exact h _
    · obtain ⟨x, rfl⟩ := e.surjective y
      rw [at_right, Equiv.symm_apply_apply]
      change c (Matching.incomingColors x) = (c (outlet (e x)))⁻¹
      rw [h, inv_inv]

private lemma patch_prod {n : ℕ} {i j : Fin n} (ij : i.val+1 = j.val)
    (f g : Fin n → SymmetricGroupThree)
    (off : ∀ k, k ≠ i → k ≠ j → f k = g k)
    (on : f i * f j = g i * g j) :
    (List.ofFn f).prod = (List.ofFn g).prod := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show j ≠ 0 by rintro rfl; simp at ij)
    rw [List.ofFn_succ, List.ofFn_succ (f := g), List.prod_cons, List.prod_cons]
    by_cases h : i = 0
    · subst i
      cases n with
      | zero => exact Fin.elim0 j
      | succ n =>
        have hj : j = 0 := by simpa using ij.symm
        subst j
        rw [List.ofFn_succ, List.ofFn_succ (f := fun i => g i.succ),
          List.prod_cons, List.prod_cons, ← mul_assoc, on, mul_assoc]
        congr 4
        funext k; exact off _ (by simp) (Fin.succ_injective _ |>.ne (by simp))
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
      rw [off 0 (Ne.symm h) (Ne.symm (by simp))]
      exact congrArg (_ * ·) (ih (i := i) (j := j) (by simpa using ij) _ _
        (fun k h₁ h₂ => off _ (by simpa) (by simpa)) on)

lemma incomingColors_inj : Function.Injective (Matching.incomingColors (a := a) (b := b)) :=
  fun _ _ h => Sum.inl.inj ((order a b).injective h)

lemma outlet_inj : Function.Injective (outlet (a := a) (b := b)) :=
  fun _ _ h => Sum.inr.inj ((order a b).injective h)

lemma apart (x : BoundaryEnds a b) (y : BoundaryEnds b a) : Matching.incomingColors x ≠ outlet y :=
  fun h => by cases (order a b).injective h

theorem flip_preserves (ℓ : WebSector.Matching a b) (x y : BoundaryEnds a b)
    (adj : (Matching.incomingColors x).val+1 = (outlet (ℓ.arc y)).val) :
    PreservesProduct (arcDiagram ((Equiv.swap x y).trans ℓ.arc)) := by
  by_cases h : x = y
  · subst y; simpa using ℓ.planar
  rw [intRec]
  intro c hc
  simp only [Equiv.trans_apply] at hc
  let i := Matching.incomingColors x
  let j := outlet (ℓ.arc y)
  let d (k) :=
    if k = i then c (Matching.incomingColors y) else if k = j then (c (Matching.incomingColors y))⁻¹
      else c k
  have dl z :
      d (Matching.incomingColors z) = if z = x then c (Matching.incomingColors y) else c
        (Matching.incomingColors z) := by
    simp [d, i, j, incomingColors_inj.eq_iff]
  have dr z :
      d (outlet (ℓ.arc z)) = if z = y then (c (Matching.incomingColors y))⁻¹ else c
        (outlet (ℓ.arc z)) := by
    simp [d, i, j, outlet_inj.eq_iff, (apart _ _).symm]
  refine (patch_prod adj c d (by intros; unfold d i j; simp [*]) ?_).trans
    ((intRec ℓ.arc).mp ℓ.planar d ?_)
  · have u := hc x
    rw [Equiv.swap_apply_left] at u
    rw [u, dl, dr, ite_eq_left rfl, ite_eq_left rfl, mul_inv_cancel, mul_inv_cancel]
  · intro z
    rw [dr, dl]
    by_cases e : z = x
    · subst z; simpa [h] using hc y
    by_cases f : z = y
    · rw [ite_eq_left f, ite_eq_right e, f]
    simpa [Equiv.swap_apply_of_ne_of_ne e f, e, f] using hc z

open Finset

lemma flip_degree (ℓ m : WebSector.Matching a b) (x y : BoundaryEnds a b)
    (e : m.arc = (Equiv.swap x y).trans ℓ.arc)
    {C : Type} [Fintype C] (c : (ℓ.web.diagram.pairSystem m.web.diagram).Coordinates C) :
    LeastDegree.minDegree c ≤ 1 := by
  let f (z) := if z = x then y else z
  have fs z : f (Equiv.swap x y z) = f z := by
    by_cases g : z = x
    · simp [f, g]
    by_cases h : z = y
    · simp [f, h]
    rw [Equiv.swap_apply_of_ne_of_ne g h]
  have R : (ℓ.pairingEquiv.extend f).R = (m.pairingEquiv.extend f).R := by
    rw [ℓ.pairingEquiv.right_eq, m.pairingEquiv.right_eq, ThroughMatching.left_extend,
        ThroughMatching.left_extend, e]
    funext z
    simp [fs]
  let d : CompatiblePair ℓ.web.diagram m.web.diagram (BoundaryEnds a b) :=
    ⟨ℓ.pairingEquiv.extend f, m.pairingEquiv.extend f, (ThroughMatching.left_extend _ _).trans (ThroughMatching.left_extend _ _).symm, R⟩
  obtain ⟨p, hp⟩ := (c.equiv _).surjective d
  have le : (univ.erase x).card ≤ Fintype.card C := by
    have sub : univ.erase x ⊆ univ.image p := by
      intro z hz
      have h : ∀ z, d.source.L z = p ((c.equiv C id).source.L z) := by
        rw [← hp]
        intro z
        exact congrArg (fun (v : CompatiblePair _ _ _) => v.source.L z) (ColoringSystem.NaturalEquiv.natural c p id)
      refine mem_image.mpr ⟨_, mem_univ _, (h z).symm.trans ?_⟩
      exact (congrFun (ThroughMatching.left_extend ℓ.pairingEquiv f) z).trans
        (ite_eq_right (mem_erase.mp hz).1)
    exact (card_le_card sub).trans card_image_le
  have t := card_erase_add_one (mem_univ x)
  rw [card_univ] at t
  unfold LeastDegree.minDegree DiskBasis.degree
  rw [degree_undotted]
  change -(Fintype.card C : ℤ) + Fintype.card (BoundaryEnds a b) ≤ 1
  omega

def Adjacent (ℓ m : WebSector.Matching a b) : Prop :=
  ∃ q ≤ 1, ∃ F : ℓ.web.Matrix m.web, IsPolynomialAt q F ∧ PreservesPositive F

theorem adjacent_flip (ℓ m : WebSector.Matching a b) (x y : BoundaryEnds a b)
    (e : m.arc = (Equiv.swap x y).trans ℓ.arc) : Adjacent ℓ m := by
  let c := Matching.orbitCoordinates ℓ.web.diagram m.web.diagram
  have degreeBound := LeastDegree.inDegree_cell c (undotted _)
  refine ⟨_, flip_degree _ _ _ _ e c, _, degreeBound, ?_⟩
  constructor
  · exact LeastDegree.cell_nz c _ ⟨rfl, rfl⟩
  · intro s h; apply ThroughMatching.unique ℓ.pairingEquiv
    have u := not_not.mp (mt (degreeBound.1 _ _) h)
    exact u.1
  · intro t h; apply ThroughMatching.unique m.pairingEquiv
    have u := not_not.mp (mt (degreeBound.1 _ _) h)
    exact u.1.symm

lemma even_incomingColors (h : a.charge = b.charge) (x : BoundaryEnds a b) :
    (Matching.incomingColors x).val % 2 = 0 :=
  (sites (Matching.width h) x).property

lemma next (ℓ : WebSector.Matching a b) (x : BoundaryEnds a b) :
    ∃ y, (Matching.incomingColors x).val+1 = (outlet (ℓ.arc y)).val := by
  have e := even_incomingColors ℓ.balanced x
  have bound : (Matching.incomingColors x).val+1 < a.size+b.size := by
    have t := Matching.width ℓ.balanced
    have less : (Matching.incomingColors x).val < a.size+b.size := (Matching.incomingColors x).isLt
    omega
  obtain ⟨z|z,h⟩ := (order a b).surjective ⟨_, bound⟩
  · have h' : (Matching.incomingColors z).val = (Matching.incomingColors x).val+1 :=
      congrArg Fin.val h
    have t := even_incomingColors ℓ.balanced z
    omega
  · obtain ⟨y, rfl⟩ := ℓ.arc.surjective z
    exact ⟨y, congrArg Fin.val h.symm⟩

lemma install (ℓ : WebSector.Matching a b) (s : Finset (BoundaryEnds a b)) :
    ∃ m : WebSector.Matching a b, Relation.EqvGen Adjacent ℓ m ∧
      ∀ x ∈ s, (Matching.incomingColors x).val+1 = (outlet (m.arc x)).val := by
  induction s using Finset.induction with
  | empty => exact ⟨ℓ,.refl _,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨m, t, h⟩ := ih
    obtain ⟨y, e⟩ := next m x
    let n : WebSector.Matching a b := ⟨_, m.balanced, flip_preserves m x y e⟩
    refine ⟨n, .trans _ _ _ t (.rel _ _ (adjacent_flip m n x y rfl)), ?_⟩
    intro z hz
    change _ = (outlet (m.arc (Equiv.swap x y z))).val
    rcases mem_insert.mp hz with hz|hz
    · rw [hz, Equiv.swap_apply_left, e]
    have zx : z ≠ x := fun eq => hx (eq ▸ hz)
    have zy : z ≠ y := by
      rintro rfl
      apply zx
      exact incomingColors_inj (Fin.val_injective (Nat.succ.inj ((h z hz).trans e.symm)))
    rw [Equiv.swap_apply_of_ne_of_ne zx zy, h z hz]

theorem adjacent_connected (ℓ m : WebSector.Matching a b) : Relation.EqvGen Adjacent ℓ m := by
  obtain ⟨u, i, h⟩ := install ℓ univ
  obtain ⟨v, j, k⟩ := install m univ
  have eq : u = v := by
    apply Matching.ext
    ext x
    exact outlet_inj (Fin.val_injective
      ((h _ (mem_univ x)).symm.trans (k _ (mem_univ x))))
  subst u
  exact .trans _ _ _ i (.symm _ _ j)

end Matching

end

end OAI.Geometry.Skein.SignedDisk.WebSector
