module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Configuration
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Incidence

/-! Realizing simultaneous configurations as stack tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

open scoped Matrix

variable [Fintype I]

namespace Stack

variable {w : I → ℤ} (s : Stack w)

def testLine (T : Matrix I I ℤ) (i : Fin s.k) : Line (M.prod (mp I)) :=
  family (path (s.a i) w) (s.twist T i)

end Stack

namespace Scene

structure Stage (I : Type) where
  A : Matrix I (Fin 2) ℤ
  D : BMat
  symm : D.IsSymm

namespace Stage
omit [Fintype I]

variable {u v : BVec} (s : Stage I)

def positive (P : Parallel u) (E : Finset Γ) : Stack (s.A *ᵥ u) where
  k := P.k
  a i := affT 0 s.A (P.a i)
  L i := (thetaMat s.D + P.Z).pull (P.g i)
  d _ := qval s.D u
  S _ := E

def negative (Q : Parallel v) (E : Finset Γ) : Stack (s.A *ᵥ v) where
  k := Q.k
  a i := affT 0 s.A (Q.a i)
  L i := (thetaMat s.D).pull (Q.g i) + divL E
  d _ := qval s.D v + E.card
  S _ := E

variable (P : Parallel u) (Q : Parallel v) (E : Finset Γ)

lemma positive_site (y : Sample P E) :
    (s.positive P E).site y = affT 0 s.A (site P y) :=
  (affT_pathT ..).symm

lemma negative_site (x : Sample Q E) :
    (s.negative Q E).site x = affT 0 s.A (site Q x) :=
  (affT_pathT ..).symm

variable {P Q E}

lemma coeff_zero (l : Link P Q E) (x : Sample Q E) (y : Sample P E)
    (h : (s.negative Q E).site x ≠ (s.positive P E).site y) :
    l.coeff x y = 0 := by
  by_contra k
  apply h
  rw [negative_site, positive_site, l.support k]

def incidence {p q : Bool → BVec} (C : Config p q) : Incidence s.A p q where
  pos i := s.positive (C.pos i) C.samples
  neg j := s.negative (C.neg j) C.samples
  coeff i j := (C.link i j).coeff
  coeff_zero i j := s.coeff_zero (C.link i j)

end Stage

structure Label (s : Stage I) where
  T : Matrix I I ℤ
  symm : T.IsSymm

namespace Label

variable {s : Stage I} (t : Label s)

def B : BMat := s.D + s.Aᵀ * t.T * s.A

def mainL : Line surf := thetaMat s.D + (thetaMat t.T).pull (aff 0 s.A)

lemma width : IsMat t.mainL t.B :=
  (isMat_thetaMat s.symm).add ((isMat_thetaMat t.symm).pull_aff ..)

lemma B_symm : t.B.IsSymm := t.width.symm

lemma value (u : BVec) :
    qval t.B u = qval s.D u + qval t.T (s.A *ᵥ u) := by
  rw [B, add_qval, qval_congr]

def line : Line (surf.prod (mp I)) := family (aff 0 s.A) t.mainL

variable {u v : BVec} (P : Parallel u) (Q : Parallel v) (E : Finset Γ)

lemma positive_deg (i : Fin P.k) :
    (s.positive P E).deg t.T i = qval t.B u :=
  (t.value u).symm

lemma negative_deg (j : Fin Q.k) :
    (s.negative Q E).deg t.T j = qval t.B v + E.card := by
  rw [value]; exact add_right_comm ..

lemma positive_line (i : Fin P.k) :
    (s.positive P E).testLine t.T i =
      (t.line + P.Z.pull (fst _ _)).pull ((P.g i).prod (𝟙 _)) := by
  rw [line, ← family_add, ← family_pull, mainL, add_right_comm, Line.pull_add,
    ← Line.pull_comp, Parallel.g, path_aff]
  rfl

lemma negative_pull (j : Fin Q.k) :
    t.line.pull ((Q.g j).prod (𝟙 _)) =
      family (path (affT 0 s.A (Q.a j)) (s.A *ᵥ v)) (t.mainL.pull (Q.g j)) := by
  rw [line, ← family_pull, Parallel.g, path_aff]

lemma negative_line (j : Fin Q.k) :
    (s.negative Q E).testLine t.T j =
      t.line.pull ((Q.g j).prod (𝟙 _)) + (divL E).pull (fst _ _) := by
  rw [negative_pull, ← family_add, mainL, Line.pull_add, add_right_comm,
    ← Line.pull_comp, Parallel.g, path_aff]
  rfl

variable {P Q E}

lemma positive_valid (h : Pos P E t.B) : (s.positive P E).ValidAt t.T where
  twist i := by
    have k := ((isMat_thetaMat s.symm).add P.width).pull_path (P.a i) u
    rw [add_qval, P.qzero, add_zero] at k
    exact k
  pos i := (t.positive_deg P E i).symm ▸ h.val_pos
  lt i := by rw [positive_deg]; exact h.large

lemma negative_valid (h : Neg Q E t.B) : (s.negative Q E).ValidAt t.T where
  twist j := ((isMat_thetaMat s.symm).pull_path (Q.a j) v).add (isTwist_divL E)
  pos j := by rw [negative_deg, add_comm]; exact neg_lt_iff_pos_add.mp h.large
  lt j := by rw [negative_deg]; exact add_lt_of_neg_left _ h.val_neg

end Label
end Scene
end OAI.NumberTheory.BSD.RADCOM.C11EC
