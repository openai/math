module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.ActIso
public import OAI.NumberTheory.BirchSwinnertonDyer.Descends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Leg

/-!
# Period matrices and definition of pole frames

A de Rham frame condition is tested against any matrix of invariant periods.
It is enough to test against any one such matrix. Such matrices exist for
de Rham representations: take the columns given by a basis.

The construction of invertible matrices from a basis applies also
in the crystalline and semistable cases of admissibility.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Hodge Module
open scoped _root_.Matrix

namespace Disk

abbrev incPlus (p : Nat.Primes) : BDRPlus p →+* BDR p := algebraMap _ _

abbrev galt {p : Nat.Primes} (g : Gp p) : BDR p →+* BDR p :=
  MulSemiringAction.toRingHom _ _ g

end Disk

open Disk

namespace MatRep

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι]

section General

variable (k : Kind) (K : Base p) (X : MatRep ℤ_[p] (GalAbs K) ι)

/-- Columns of a family of periods. -/
def columns (v : κ → D k K X.V) : Matrix ι κ (BDR p) :=
  Matrix.of fun i j => Periods.col p (v j).val i

lemma columns_col (v : κ → D k K X.V) (j : κ) :
    (X.columns k K v).col j = Periods.col p (v j).val := rfl

lemma columns_mem (v : κ → D k K X.V) (i j) : X.columns k K v i j ∈ k.ring p :=
  (v j).property.2 _

lemma columns_gal (v : κ → D k K X.V) (g : GalAbs K) :
    (X.act g).map (algebraMap _ (BDR p)) * (X.columns k K v).map (galt (K.iota g)) =
    X.columns k K v :=
  Matrix.ext_col fun j => X.act_col K (v j) g

variable [Fintype κ]

lemma col_sum (v : κ → D k K X.V) (c : κ → BDR p) :
    Periods.col p (∑ i, c i • (v i).val) = X.columns k K v *ᵥ c := by
  rw [_root_.map_sum]
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul]; exact mul_comm ..

variable (b : Basis κ (k.coeff K) (D k K X.V))

lemma col_repr (x : D k K X.V) :
    Periods.col p x.val = X.columns k K b *ᵥ (algebraMap _ _ ∘ b.repr x) := by
  rw [← col_sum]
  conv_lhs => rw [← b.sum_repr x, D.val_sum]
  simp only [D.val_smul, Function.comp_apply, IsScalarTower.algebraMap_smul]

lemma col_span (x : Periods p X.V) (hx : x ∈ D.span k K X.V) :
    ∃ c, X.columns k K b *ᵥ c = Periods.col p x ∧ ∀ i, c i ∈ k.ring p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,a,ha,rfl⟩ := hx
    let v : D k K X.V := ⟨y,hy⟩
    refine ⟨a • (algebraMap _ _ ∘ b.repr v), ?_, fun _ =>
      (k.ring p).mul_mem ha (k.coeff_mem K _)⟩
    rw [Matrix.mulVec_smul, ← col_repr, map_smul]
  | zero =>
    exact ⟨0, by rw [Matrix.mulVec_zero, map_zero], fun _ => (k.ring p).zero_mem⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨c,h,hc⟩ := ih
    obtain ⟨d,h',hd⟩ := ih'
    exact ⟨c+d, by rw [Matrix.mulVec_add, h, h', map_add],
      fun _ => (k.ring p).add_mem (hc _) (hd _)⟩
  | smul a _ _ ih =>
    obtain ⟨c,h,hc⟩ := ih
    exact ⟨a • c, by rw [Matrix.mulVec_smul, h]; rfl,
      fun _ => (k.ring p).smul_mem (hc _) _⟩

variable [DecidableEq κ]

lemma columns_invertible (h : IsAdm k K X.V) :
    ∃ M : MIso ι κ (BDR p), M.val = X.columns k K b ∧ ∀ i j, M.inv i j ∈ k.ring p := by
  have card : Fintype.card κ = Fintype.card ι :=
    (finrank_eq_card_basis b).symm.trans (h.finrank_eq.trans
      (Module.finrank_fintype_fun_eq_card ℚ_[p]))
  choose c hc mc using fun i => X.col_span k K b _
    (h.spans ((1 : Matrix ι ι ℚ_[p]).col i))
  let M := Matrix.of (fun i j => c j i)
  have e : X.columns k K b * M = 1 := by
    rw [← Matrix.map_one (algebraMap ℚ_[p] (BDR p)) (map_zero _) (map_one _)]
    exact Matrix.ext_col hc
  exact ⟨⟨_,M,e,(Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq card.symm)).mp e⟩,
    rfl, fun _ _ => mc _ _⟩

/-- Invertible matrix of columns for a basis. -/
@[no_expose] def colIso (h : IsAdm k K X.V) : MIso ι κ (BDR p) :=
  (X.columns_invertible k K b h).choose

variable (h : IsAdm k K X.V)

lemma val_colIso : (X.colIso k K b h).val = X.columns k K b :=
  (X.columns_invertible k K b h).choose_spec.1

lemma val_colIso_mem (i j) : (X.colIso k K b h).val i j ∈ k.ring p := by
  rw [val_colIso]; exact columns_mem ..

lemma inv_colIso_mem (i j) : (X.colIso k K b h).inv i j ∈ k.ring p :=
  (X.columns_invertible k K b h).choose_spec.2 ..

lemma galt_colIso (g : GalAbs K) :
    (X.actIso g).map (algebraMap _ (BDR p)) * (X.colIso k K b h).map (galt (K.iota g)) =
      X.colIso k K b h := by
  apply MIso.ext
  rw [MIso.val_mul, MIso.val_map, MIso.val_map, val_actIso, val_colIso]
  exact X.columns_gal k K ..

end General

variable [Fintype κ] [DecidableEq κ]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- An invariant invertible period matrix. -/
def IsPeriods (X : LocalRep p ι) (M : MIso ι κ (BDR p)) : Prop :=
  ∀ g, (X.actIso g).map (algebraMap _ (BDR p)) * M.map (galt g) = M

variable {X : LocalRep p ι} {Y : LocalRep p α} {M : MIso ι κ (BDR p)}

lemma colIso_isPeriods {k : Kind} (b : Basis κ (k.coeff (base p)) (D k (base p) X.V))
    (h : IsAdm k (base p) X.V) : X.IsPeriods (X.colIso k (base p) b h) := by
  intro g
  exact X.galt_colIso k (base p) b h g

namespace IsDR

/-- Matrix Λ for a de Rham basis. -/
def lambda (h : X.IsDR) (b : Basis κ ℚ_[p] (DR (base p) X.V)) : MIso ι κ (BDR p) :=
  X.colIso .dr (base p) b h.adm

lemma val_lambda (h : X.IsDR) (b : Basis κ ℚ_[p] (DR (base p) X.V)) :
    (h.lambda b).val = X.columns .dr (base p) b :=
  X.val_colIso .dr (base p) b h.adm

lemma isPeriods (h : X.IsDR) (b : Basis κ ℚ_[p] (DR (base p) X.V)) :
    X.IsPeriods (h.lambda b) :=
  colIso_isPeriods (X := X) (k := .dr) b h.adm

lemma lambda_repr (h : X.IsDR) (b : Basis κ ℚ_[p] (DR (base p) X.V))
    (x : DR (base p) X.V) :
    Periods.col p x.val = (h.lambda b).val *ᵥ (algebraMap _ _ ∘ b.repr x) := by
  rw [val_lambda]
  exact X.col_repr .dr (base p) b x

lemma exists_isPeriods (h : X.IsDR) : ∃ M : MIso ι ι (BDR p), X.IsPeriods M := by
  obtain ⟨b,_⟩ := h.exists_adapted
  exact ⟨_,h.isPeriods b⟩

end IsDR

namespace IsPeriods
variable (h : X.IsPeriods M)
include h

lemma action (g : Gp p) :
    (X.act g).map (algebraMap _ (BDR p)) * (M.map (galt g)).val = M.val :=
  congrArg MIso.val (h g)

lemma action_inv (g : Gp p) :
    M.inv * (X.act g).map (algebraMap _ (BDR p)) = (M.map (galt g)).inv := by
  apply (M.map (galt g)).mul_val_cancel
  rw [Matrix.mul_assoc, h.action, MIso.inv_val, MIso.inv_val]

lemma conjugate {N : MIso α β (BDR p)} (k : Y.IsPeriods N) {g : Gp p}
    (A : Matrix ι α (BDR p))
    (e : (X.act g).map (algebraMap _ (BDR p)) * A.map (galt g) =
      A * (Y.act g).map (algebraMap _ (BDR p))) :
    (M.inv * A * N.val).map (galt g) = M.inv * A * N.val := by
  rw [Matrix.map_mul, Matrix.map_mul, ← MIso.inv_map, ← MIso.val_map,
    ← h.action_inv, Matrix.mul_assoc _ _ (A.map _), e,
    ← Matrix.mul_assoc M.inv A, Matrix.mul_assoc _ _ (N.map _).val, k.action]

lemma transition {N : MIso ι α (BDR p)} (k : X.IsPeriods N) :
    (M.inv * N.val).Descends (algebraMap ℚ_[p] (BDR p)) := by
  refine .of_entry fun i j => BDR.invariant _ fun g => ?_
  have e : (M.inv * N.val).map (galt g) = M.inv * N.val := by
    rw [Matrix.map_mul, ← MIso.inv_map, ← MIso.val_map, ← h.action_inv, Matrix.mul_assoc, k.action]
  exact congrArg (fun A => A i j) e

lemma sameLattice_rat {N : MIso ι α (BDR p)} (k : X.IsPeriods N) :
    M.SameLattice (algebraMap ℚ_[p] (BDR p)) N :=
  MIso.Descends.of_injective (RingHom.injective _) (h.transition k) (k.transition h)

lemma sameLattice {N : MIso ι α (BDR p)} (k : X.IsPeriods N) :
    M.SameLattice (incPlus p) N :=
  (h.sameLattice_rat k).map_of_comm (algebraMap _ _) (RingHom.id _)
    (IsScalarTower.algebraMap_eq ℚ_[p] (BDRPlus p) (BDR p))

end IsPeriods

/-! ## Definition of pole frames -/

/-- A frame for the pole lattice, by tests. The low-legs test may be checked
with a single period matrix (`FrameTests.of_one`). -/
structure FrameTests (X : LocalRep p ι) (j : ℤ) (B : MIso ι ι (Mer p)) : Prop where
  isDR : X.IsDR
  low {κ : Type} [Fintype κ] [DecidableEq κ] {M : MIso ι κ (BDR p)} {i : ℤ} :
    X.IsPeriods M → i < j → (B.map (Mer.eval p i)).SameLattice (incPlus p) M
  high {i : ℤ} : j ≤ i → (B.map (Mer.eval p i)).Descends (incPlus p)

lemma FrameTests.of_one {j : ℤ} {B : MIso ι ι (Mer p)} (h : X.IsDR) (hM : X.IsPeriods M)
    (low : ∀ i < j, (B.map (Mer.eval p i)).SameLattice (incPlus p) M)
    (high : ∀ i ≥ j, (B.map (Mer.eval p i)).Descends (incPlus p)) :
    X.FrameTests j B :=
  ⟨h, fun k hij => (low _ hij).trans (hM.sameLattice k), high _⟩

end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
