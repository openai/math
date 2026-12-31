module

public import OAI.NumberTheory.Langlands.AG.ChargeRRAPI.ChargeRR
public import OAI.NumberTheory.Langlands.AG.FaceLength
public import OAI.NumberTheory.Langlands.AG.QPCycle
public import OAI.NumberTheory.Langlands.AG.QPPush

/-!
# Calibration of the Chow package

A convenient place for verification of statement semantics.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace ChowRat

open Space

variable {k : Type} [Field k] {X : Space k}

/-- This cycle has the indicated length coefficients. -/
def Lengths (M : QC X) (d : ℤ) (z : Cy X) : Prop :=
  z ∈ Cy.graded X d ∧ ∀ x : X.Pt, iDim x = d →
    M.stalkLength x ≠ ⊤ ∧ z x = M.qLength x

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]

/-- Inverse dévissage on a closed immersion. -/
def dev {Z : Space k} (i : Z ⟶ X) {s : Set X.Pt} (x : G s) : G.all Z :=
  Classical.epsilon fun z => G.push i _ s z = x

/-- Supported coherent class of a supported weak K class `P`. -/
def toG {Z : Space k} (i : Z ⟶ X) {s : Set X.Pt} (P : WK s) : G.all Z :=
  dev i (WK.gclass P)

/-- Todd multiplier for `X` smooth pure-dimensional QP, via Frobenius RR,
not a tangent-bundle formula. -/
def multiplier (X : Space k) [QP X] : A X :=
  Op.fromClass (fundamental X) (𝟙 X) (rrClass X)

variable (k)

open ProjLine

/-- Calibration, Chow portion. -/
structure Anchor : Prop where
  -- stalks and residues
  stalk {X : Space k} [QP X] (x : X.Pt) : IsStalk x (stalkPoint x)
  point {X : Space k} [QP X] (x : X.Pt) :
    ClosedImm (redPt x).ι ∧ QC.HasPush (redPt x).ι

  -- direct sum of graded Chow groups. Each graded piece is
  -- cycles modulo P¹-boundaries
  split (X : Space k) [Good X] : SplitGrading (grade X)
  image (X : Space k) [Good X] (d : ℤ) : (Cy.graded X d).map (Cy.classMap X) = grade X d
  kernel {X : Space k} [Good X] {d : ℤ} {z : Cy X} (hz : z ∈ Cy.graded X d) :
    Cy.classMap X z = 0 ↔
      ∃ w ∈ Cy.admissible X, w ∈ Cy.graded _ (d+1) ∧
        Cy.faceCut X 0 w - Cy.faceCut X 1 w = z
  -- proper
  proper {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} (h : Proper f) :
    (∀ x, Cy.push f (Cy.gen x) = (ptDegree f x : ℚ) • Cy.gen (ptMap f x)) ∧
    ∀ z, Cy.classMap Y (Cy.push f z) = push f (Cy.classMap X z)
  deg_pt : ptDeg k (Cy.classMap (pt k) (Cy.gen (basePt k))) = 1
  -- P¹ faces compute by coordinate Euler
  face_qp (X : Space k) [QP X] (i : Fin 2) : QP (ProjLine X) ∧ Proper (face X i) ∧
    (coord X i).zeroSet = Set.range (ptMap (face X i)) ∧
    ∀ x, Cy.push (face X i) (Cy.gen x) = Cy.gen (ptMap (face X i) x)
  face_euler {X : Space k} [Good X] {w : Cy (ProjLine X)} {d : ℤ}
      (hw : w ∈ Cy.graded _ d) (ha : w ∈ Cy.admissible X) (i : Fin 2) :
    Cy.push (face X i) (Cy.faceCut X i w) = Cy.eCut (coord X i) w

  -- line Euler
  cut {X : Space k} [QP X] (L : QC.Line X) (s : L.sheaf.Sec)
      (x : X.Pt) (hx : x ∉ s.zeroSet) :
    ∃ (N : QC X) (b : (pointSheaf x).tensor L.sheaf ⟶ N), SEPair (s.right (pointSheaf x)) b ∧
      Lengths N (iDim x - 1) (Cy.eCut s (Cy.gen x))
  cutting {X : Space k} [QP X] (L : QC.Line X) (s : L.sheaf.Sec) (z : Cy X) :
    QP s.zeros.space ∧ ClosedImm s.zeros.ι ∧
    ∃ w : Cy s.zeros.space,
      Cy.push s.zeros.ι w = Cy.eCut s z ∧
      Cy.classMap _ w = (euler s).eval (Cy.classMap X z) ∧
      Cy.classMap X (Cy.eCut s z) = (c1 L).eval (Cy.classMap X z)
  euler_base {X Y : Space k} (L : QC.Line X) (s : L.sheaf.Sec) (f : Y ⟶ X) :
    (euler s).base (s.zerosMap_pb f) = euler (s.pull f)
  -- flat
  flat {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} (h : Flat f) {d} (hd : FibersPureDim f d) :
    (∀ y, Lengths ((QC.pull f).obj (pointSheaf y)) (iDim y + d) (Cy.pull f (Cy.gen y))) ∧
    ∀ z, Cy.classMap X (Cy.pull f z) = (flatOp f).eval (Cy.classMap Y z)
  fundamental_cycle {X : Space k} [QP X] {d} (hd : PureDim X d) :
    ∃ z : Cy X, Lengths (QC.unit X) d z ∧ fundamental X = Cy.classMap X z

  -- Poincaré duality
  duality {X Z : Space k} [QP X] {d} (hs : Smooth (toPt X)) (hd : PureDim X d)
      [Good Z] (f : Z ⟶ X) :
    Function.Bijective (fun α : Op f => α.eval (fundamental X)) ∧
    ∀ (α : Op f) (j : ℤ),
      (α.HasDegree j ↔ α.eval (fundamental X) ∈ grade Z (d-j))

variable [ChowCharge k]

/-- Calibration, RR portion. -/
structure AnchorRR : Prop where
  rr_top {X : Space k} [QP X] {M : QC X} {i} (hm : M.CohOn (dimLE X i)) :
    let t := G.rr X (G.cl _ M)
    t ∈ gradeLE (grade X) i ∧ Lengths M i (M.cycle i) ∧
      gradeProj (grade X) i t = Cy.classMap X (M.cycle i)
  rr_char {X : Space k} [QP X] (z : G.all X) (i : ℤ) :
    G.rr X z ∈ grade X i ↔ G.fr _ z = (ringChar k : ℚ)^i • z
  fr {X : Space k} [QP X] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {M : QC X} (hm : M.IsFinite) :
    let N := ((QC.push (X.rootProjHom p)).obj ((QC.baseChange (rootTwist p)).obj M))
    QC.HasPush (X.rootProjHom p) ∧ N.IsFinite ∧
    G.fr _ (G.cl Set.univ M) = G.cl Set.univ N
  dev_eq {X Z : Space k} [QP X] [QP Z] {i : Z ⟶ X} {s : Set X.Pt}
      (hi : ClosedImm i) (e : Set.range (ptMap i) = s) (x : G s) :
    G.push i _ s (dev i x) = x

  smooth {X : Space k} [QP X] (hs : Smooth (toPt X)) (s : Set X.Pt) :
    Function.Bijective (WK.gclass (s := s)) ∧
    (∀ M : QC X, M.IsFinite → M.Res)
  multiplier_eval {X : Space k} [QP X] {d} (hs : Smooth (toPt X)) (hd : PureDim X d) :
    (multiplier X).eval (fundamental X) = rrClass X ∧ IsUnit (multiplier X)
  -- #charge:character
  character {X Z : Space k} [QP X] [QP Z] {d} (hs : Smooth (toPt X)) (hd : PureDim X d)
      {i : Z ⟶ X} {s : Set X.Pt} (hi : ClosedImm i) (e : Set.range (ptMap i) = s)
      (P : WK s) (m : A X) (hm : m * multiplier X = 1) :
    (charge i s P).eval (fundamental X) = (A.pull i m).eval (G.rr Z (toG i P))
  -- #charge:pullback, with arbitrary query to supported closed operation,
  -- no smoothness hypothesis
  pullback {X Z Y W : Space k}
      {i : Z ⟶ X} {s : Set X.Pt} (hi : ClosedImm i) (e : Set.range (ptMap i) = s)
      {f : Y ⟶ X} {j : W ⟶ Y} {g : W ⟶ Z} (q : IsPullback g j i f)
      [QP Y] (P : WK s) :
    QP W ∧ ClosedImm j ∧ Set.range (ptMap j) = ptMap f ⁻¹' s ∧
    (charge i s P).act q (rrClass Y) =
      G.rr W (toG j (WK.pull f Set.Subset.rfl P))

end ChowRat
end OAI.NumberTheory.Langlands.AG
