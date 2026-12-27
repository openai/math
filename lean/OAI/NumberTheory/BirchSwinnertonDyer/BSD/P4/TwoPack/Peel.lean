module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Fibres
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Collar.Collar

/-!
# Erasing packed scalar factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
open _root_.CategoryTheory CategoryTheory Log Pack

variable {R : Type*} [Ring R]

structure Peel (X Y : Raw R) where
  e : Y.shape ≃ X.shape
  sub : Y.proj = X.proj.submatrix e e

abbrev Peel.id (X : Raw R) : Peel X X :=
  ⟨Equiv.refl _, rfl⟩

def peel {X X' Y Y' : Raw R} (a : Peel X X') (b : Peel Y Y') (f : X ⟶ Y) : X' ⟶ Y' :=
  Raw.hom (f.matrix.submatrix b.e a.e)
    (by rw [a.sub, Matrix.submatrix_mul_equiv, f.right_matrix])
    (by rw [b.sub, Matrix.submatrix_mul_equiv, f.left_matrix])

variable {I : Type} {p : Budget I} {X X' Y Y' : I → Raw R}

lemma shows_peel {L : Plot R} {s : I → Subring R}
    (a : ∀ i, Peel (X i) (X' i)) (b : ∀ i, Peel (Y i) (Y' i))
    {f : ∀ i, X i ⟶ Y i} (h : L.Shows p s f) :
    L.Shows p s (fun i => peel (a i) (b i) (f i)) where
  over i := fun j k => h.over i ((b i).e j) ((a i).e k)
  good := .test
    (h.good.row.of_le fun i => (Fintype.card_congr (b i).e).le)
    (h.good.col.of_le fun i => (Fintype.card_congr (a i).e).le)
    fun r u v => (h.good.comp r).entry (fun j => (b _).e (u j)) (fun j => (a _).e (v j))

variable {C : Context} (V : Primary) (z : Duo C)

abbrev peelR : Peel (cloth (D C V) (S C) z) (z.P.D V).rational where
  e := (Equiv.prodPUnit _).symm
  sub := by
    ext i j
    change _ = _ * ((S C).X z.Q).proj () ()
    rw [(simple _).one, mul_one]
    rfl

abbrev peelL : Peel (cloth (S C) (D C V) z) (z.Q.D V).rational where
  e := (Equiv.punitProd _).symm
  sub := by
    ext i j
    change _ = ((S C).X z.P).proj () () * _
    rw [(simple _).one, one_mul]
    rfl

local notation "U" => (1 : Log.Shape)

lemma erase {m n : Log.Shape}
    (f : Matrix (U*n : Log.Shape) (m*U : Log.Shape) R)
    (a b : Matrix U U R) (ha : ∀ i j, a i j = 1) (hb : ∀ i j, b i j = 1)
    (x : Matrix m U R) (y : Matrix n U R)
    (h : f * mkron x b = mkron a y) :
    (f.submatrix (Equiv.punitProd n).symm (Equiv.prodPUnit m).symm) * x = y := by
  have xs : (mkron x b).submatrix (Equiv.prodPUnit m).symm (Equiv.prodPUnit U).symm = x := by
    ext
    change x _ _ * b _ _ = _
    rw [hb, mul_one]
    rfl
  erw [← xs, Matrix.submatrix_mul_equiv, h]
  ext
  rw [Matrix.submatrix_apply, mkron_apply, ha, one_mul]
  rfl

lemma simple' (P : Pool C) (g : Change (rack C) R) :
    Knot.Simple ((g.out (S C)).X P) :=
  (simple P).push _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
