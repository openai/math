module

public import OAI.NumberTheory.Langlands.Sb.ArraySb
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Repetition of scores on arrays

All unary constructions come from rank homomorphisms; unfold to
`RankHom.mapScore` to access preservation theorems uniformly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [Measured C]
  {I J K : Type*} [Finite I] [Finite J] [Finite K] {E : C}

namespace copies

variable (I E)

theorem len_eq : len C (copies I E) = Nat.card I * len C E := by
  let := Fintype.ofFinite I
  rw [Length.apply_bipro, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

def rankHom : RankHom (Sb E) (Sb (copies I E)) where
  toFun U := Sb.prodPi (fun _ => U)
  map_sup' U V := Sb.prodPi_sup (fun _ => U) (fun _ => V)
  map_inf' U V := Sb.prodPi_inf (fun _ => U) (fun _ => V)
  map_top' := Sb.prodPi_top _
  map_bot' := Sb.prodPi_bot _
  scale := Nat.card I
  scale_nonneg := Nat.cast_nonneg _
  rk_apply' U := by
    let := Fintype.ofFinite I
    change (len C).sb (Sb.prodPi (fun _ : I => U)) = _
    rw [Length.sb_prodPi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    rfl

@[simp] theorem scale_rankHom : (rankHom I E).scale = Nat.card I := rfl

theorem rankHom_apply (U : Sb E) : rankHom I E U = Sb.prodPi (fun _ => U) := rfl

end copies

namespace Sb

def tileHom (E : C) (e : J ≃ K × I) : RankHom (Sb (copies I E)) (Sb (copies J E)) :=
  (copies.packProd E e).rankHom.comp (copies.rankHom K _)

@[simp] theorem scale_tileHom (e : J ≃ K × I) : (tileHom E e).scale = Nat.card K := by
  simp [tileHom]

theorem tileHom_apply (e : J ≃ K × I) (V : Sb (copies I E)) : tileHom E e V = V.tile e := rfl

end Sb

namespace Score

variable [LengthComplete C]

/-- Diagonal repetition. -/
def diag (F : Score (Sb E)) (I : Type*) [Finite I] : Score (Sb (copies I E)) :=
  (copies.rankHom I E).mapScore F

@[simp] theorem ge_diag (F : Score (Sb E)) (t : ℝ) :
    (F.diag I).ge t = Sb.prodPi (fun _ => F.ge t) := rfl

@[simp] theorem gt_diag (F : Score (Sb E)) (t : ℝ) :
    (F.diag I).gt t = Sb.prodPi (fun _ => F.gt t) :=
  (copies.rankHom I E).gt_mapScore ..

variable (F : Score (Sb (copies I E)))

def reindex (e : I ≃ J) : Score (Sb (copies J E)) :=
  (copies.reindex E e).rankHom.mapScore F

@[simp] theorem ge_reindex (e : I ≃ J) (t : ℝ) :
    (F.reindex e).ge t = (F.ge t).reindex e := rfl

@[simp] theorem gt_reindex (e : I ≃ J) (t : ℝ) :
    (F.reindex e).gt t = (F.gt t).reindex e :=
  (copies.reindex E e).rankHom.gt_mapScore ..

/-- Repeat the whole flag in blocks indexed by K. -/
def tile (e : J ≃ K × I) : Score (Sb (copies J E)) :=
  (Sb.tileHom E e).mapScore F

@[simp] theorem ge_tile (e : J ≃ K × I) (t : ℝ) :
    (F.tile e).ge t = (F.ge t).tile e := rfl

@[simp] theorem gt_tile (e : J ≃ K × I) (t : ℝ) :
    (F.tile e).gt t = (F.gt t).tile e :=
  (Sb.tileHom E e).gt_mapScore ..

def replicate (K : Type*) [Finite K] : Score (Sb (copies (K × I) E)) :=
  F.tile (Equiv.refl _)

@[simp] theorem ge_replicate (t : ℝ) :
    (F.replicate K).ge t = (F.ge t).replicate K := rfl

@[simp] theorem gt_replicate (t : ℝ) :
    (F.replicate K).gt t = (F.gt t).replicate K := gt_tile ..

def group (e : I ≃ J × K) : Score (Sb (copies J (copies K E))) :=
  (copies.packProd E e).symm.rankHom.mapScore F

@[simp] theorem ge_group (e : I ≃ J × K) (t : ℝ) :
    (F.group e).ge t = (F.ge t).group e := rfl

@[simp] theorem gt_group (e : I ≃ J × K) (t : ℝ) :
    (F.group e).gt t = (F.gt t).group e :=
  (copies.packProd E e).symm.rankHom.gt_mapScore ..

end OAI.NumberTheory.Langlands.Score
