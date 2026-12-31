module

public import OAI.Analysis.AsymptoticField.Array
public import OAI.Analysis.AsymptoticField.Magnitude
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Array services for Col

Hadamard action, pulling back along index maps, matrix actions by internal summation.
The size of the array only figures for the latter.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

variable [Scale]

/-! ## Index tools -/

namespace Ultra

omit [Scale]
variable {I J : ℕ → Type}

def pair (a : Ultra I) (b : Ultra J) : Ultra (fun i => I i × J i) :=
  mk fun i => (reprSeq a i, reprSeq b i)

lemma represents_pair {a : Ultra I} {b : Ultra J} {x y} (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => (x i, y i)) (pair a b) :=
  mk_eq_mk.mpr (((ev_eq hx (represents_reprSeq a)).and (ev_eq hy (represents_reprSeq b))).mono
    fun _ h => Prod.ext h.1 h.2)

lemma pair_mk (x : ∀ i, I i) (y : ∀ i, J i) :
    pair (mk x) (mk y) = mk fun i => (x i, y i) :=
  (represents_iff.mp (represents_pair (represents_mk x) (represents_mk y))).symm

lemma ni_pair : NearlyInternal (fun z : Ultra I × Ultra J => pair z.1 z.2) :=
  ⟨fun _ => id, fun _ _ _ h => represents_pair h.fst h.snd⟩

lemma pair_induction {motive : (Ultra fun i => I i × J i) → Prop}
    (h : ∀ a b, motive (pair a b)) : ∀ p, motive p := by
  intro p
  induction p using inductionOn with
  | _ z =>
    rw [← pair_mk (fun i => (z i).1) (fun i => (z i).2)]
    exact h ..

end Ultra

/-! ## Arrays -/

variable {I J E : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- An array of scalar entries. -/
abbrev ArrR (I : ℕ → Type) [∀ i, Fintype (I i)] := ColArray I (fun _ => ℝ)

/-- Pullback/reindexing of arrays. -/
@[no_expose]
def cpull (f : ∀ i, I i → J i) : ColArray J E →L[𝓡] ColArray I E :=
  cLin _ _ fun i x k => x (f i k)

lemma cpull_desc (f : ∀ i, I i → J i) :
    LinDesc (cpull (E := E) f) (fun i x k => x (f i k)) :=
  .contract (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ x =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => norm_le_pi_norm _ _)

lemma Represents.cpull {x} {a : ColArray J E} (hx : Represents x a) (f : ∀ i, I i → J i) :
    Represents (fun i k => x i (f i k)) (cpull f a) :=
  (cpull_desc f).rep hx

lemma cget_cpull (f : ∀ i, I i → J i) (a : ColArray J E) (k : Ultra I) :
    cget (cpull f a) k = cget a (Ultra.map f k) :=
  (((represents_reprSeq a).cpull f).cget (represents_reprSeq k)).eq
    ((represents_reprSeq a).cget (Ultra.represents_map f (represents_reprSeq k)))

/-- Hadamard scalar action. -/
@[no_expose]
def chad : ArrR I →L[𝓡] ColArray I E →L[𝓡] ColArray I E :=
  cBi _ _ _ fun _ => ContinuousLinearMap.lsmul ℝ _

lemma chad_desc : BiDesc (chad (I := I) (E := E)) (fun _ x y k => x k • y k) :=
  cBi_desc_one _ _ _ _ fun _ => ContinuousLinearMap.opNorm_lsmul_le

lemma norm_chad : ‖chad (I := I) (E := E)‖ ≤ 1 := chad_desc.norm

lemma ni_chad : NearlyInternal (fun z : ArrR I × ColArray I E => chad z.1 z.2) := chad_desc.ni

lemma Represents.chad {x y} {a : ArrR I} {b : ColArray I E}
    (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i k => x i k • y i k) (chad a b) :=
  chad_desc.rep hx hy

lemma cget_chad (a : ArrR I) (b : ColArray I E) (k : Ultra I) :
    cget (chad a b) k = cget a k • cget b k := by
  have ha := represents_reprSeq a
  have hb := represents_reprSeq b
  have hk := represents_reprSeq k
  exact ((ha.chad hb).cget hk).eq ((ha.cget hk).smul (hb.cget hk))

lemma cget_chad_real (a b : ArrR I) (k : Ultra I) :
    cget (chad a b) k = cget a k * cget b k := cget_chad ..

lemma chad_assoc (a b : ArrR I) (c : ColArray I E) :
    chad (chad a b) c = chad a (chad b c) :=
  let ha := represents_reprSeq a
  let hb := represents_reprSeq b
  let hc := represents_reprSeq c
  ((ha.chad hb).chad hc).eq_of_eq (ha.chad (hb.chad hc))
    (holds_of_all fun _ => funext fun _ => mul_smul ..)

lemma chad_comm (a b : ArrR I) : chad a b = chad b a :=
  ((represents_reprSeq a).chad (represents_reprSeq b)).eq_of_eq
    ((represents_reprSeq b).chad (represents_reprSeq a))
    (holds_of_all fun _ => funext fun _ => mul_comm ..)

/-! ## Diagonal units -/

/-- All ones. -/
def cones : ArrR I := DCol.lift fun _ _ => 1

lemma represents_cones : Represents (fun _ _ => 1) (cones (I := I)) :=
  DCol.represents_lift ((PolyGrowth.const (1 : ℝ)).mono (holds_of_all fun _ =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl))

lemma cget_cones (k : Ultra I) : cget cones k = 1 :=
  (represents_cones.cget (represents_reprSeq k)).eq Represents.one

lemma cones_chad (a : ColArray I E) : chad cones a = a :=
  (represents_cones.chad (represents_reprSeq a)).eq_of_eq (represents_reprSeq a)
    (holds_of_all fun _ => funext fun _ => one_smul ..)

lemma chad_cones (a : ArrR I) : chad a cones = a := (chad_comm ..).trans (cones_chad ..)

/-- Unit on each lane (coordinate). -/
def LaneUnit (a : ArrR I) : Prop := ∀ k, ‖cget a k‖ = 1

/-- Inverse when all lanes are nonzero and their inverses
have a common valuation bound, as in `LaneUnit`. -/
def laneInv (a : ArrR I) : ArrR I := ColArray.ofFn fun k => (cget a k)⁻¹

namespace LaneUnit

variable {a b : ArrR I}

lemma ones : LaneUnit (cones (I := I)) := fun _ => by rw [cget_cones, norm_one]

lemma ne (h : LaneUnit a) (k) : cget a k ≠ 0 :=
  norm_ne_zero_iff.mp ((h k).symm ▸ one_ne_zero)

lemma prod (ha : LaneUnit a) (hb : LaneUnit b) : LaneUnit (chad a b) :=
  fun _ => by rw [cget_chad_real, norm_mul, ha, hb, mul_one]

lemma pull {a : ArrR J} (h : LaneUnit a) (f : ∀ i, I i → J i) : LaneUnit (cpull f a) :=
  fun _ => by rw [cget_cpull]; exact h _

variable [∀ i, Nonempty (I i)]

lemma norm (h : LaneUnit a) : ‖a‖ = 1 := by
  obtain ⟨k, hk⟩ := ColArray.exists_norm_cget_eq a
  exact hk.symm.trans (h k)

lemma inv_get (h : LaneUnit a) (k) : cget (laneInv a) k = (cget a k)⁻¹ := by
  rw [laneInv, ColArray.cget_ofFn]
  exact ⟨fun i k => (reprSeq a i k)⁻¹, fun _ _ _ hx =>
    ((represents_reprSeq a).cget hx).inv (h.ne _)⟩

lemma inv (h : LaneUnit a) : LaneUnit (laneInv a) :=
  fun _ => by rw [h.inv_get, norm_inv, h, inv_one]

lemma inv_self (h : LaneUnit a) : chad (laneInv a) a = cones :=
  ColArray.ext fun _ => by rw [cget_chad_real, h.inv_get, cget_cones, inv_mul_cancel₀ (h.ne _)]

lemma inv_cancel (h : LaneUnit a) (x : ColArray I E) : chad (laneInv a) (chad a x) = x := by
  rw [← chad_assoc, h.inv_self, cones_chad]

lemma cancel_inv (h : LaneUnit a) (x : ColArray I E) : chad a (chad (laneInv a) x) = x := by
  rw [← chad_assoc, chad_comm, h.inv_self, cones_chad]

end LaneUnit

/-! ## Matrix operators -/

/-- A matrix represented as a table. -/
abbrev MatR (I J : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] :=
  ArrR (fun i => I i × J i)

namespace RawOp
omit [Scale]

variable (I J : Type) [Fintype I] [Fintype J]

private def mat : (I × J → ℝ) →L[ℝ] (J → ℝ) →L[ℝ] I → ℝ := by
  let m := LinearMap.mk₂ ℝ (fun (a : I × J → ℝ) (x : J → ℝ) i => ∑ j, a (i, j) * x j)
    (by intros; ext; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; ext; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (by intros; ext; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by intros; ext; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])
  refine m.mkContinuous₂ (Fintype.card J) fun a x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  calc
    _ = ‖∑ j, a (i, j) * x j‖ := rfl
    _ ≤ ∑ _j : J, ‖a‖ * ‖x‖ := norm_sum_le_of_le _ fun _ _ =>
      (norm_mul_le ..).trans (by gcongr <;> apply norm_le_pi_norm)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private lemma norm_mat : ‖mat I J‖ ≤ Fintype.card J := by
  unfold mat
  exact LinearMap.mkContinuous₂_norm_le _ (by positivity) _

end RawOp

/-- Matrix-vector product (row, column). Use when column count is polynomial. -/
@[no_expose]
def cmat : MatR I J →L[𝓡] ArrR J →L[𝓡] ArrR I :=
  cBi _ _ _ fun _ => RawOp.mat _ _

abbrev PolyCard (J : ℕ → Type) [∀ i, Fintype (J i)] : Prop :=
  PolyGrowth (fun i => (Fintype.card (J i) : ℝ))

def laneCount (J : ℕ → Type) [∀ i, Fintype (J i)] : 𝓡 :=
  DCol.lift fun i => Fintype.card (J i)

lemma PolyCard.rep (h : PolyCard J) :
    Represents (fun i => (Fintype.card (J i) : ℝ)) (laneCount J) := DCol.represents_lift h

lemma cmat_desc (h : PolyCard J) :
    BiDesc (cmat (I := I) (J := J)) (fun _ a x k => ∑ j, a (k, j) * x j) ‖laneCount J‖ :=
  cBi_desc_of_le _ _ _ _ h.rep
    (holds_of_all fun _ => RawOp.norm_mat ..)

lemma Represents.cmat {x y} {a : MatR I J} {b : ArrR J}
    (hx : Represents x a) (hy : Represents y b) (h : PolyCard J) :
    Represents (fun i k => ∑ j, x i (k, j) * y i j) (cmat a b) := (cmat_desc h).rep hx hy

lemma ni_cmat_apply (h : PolyCard J) (a : MatR I J) : NearlyInternal (cmat a) :=
  ⟨fun i x k => ∑ j, reprSeq a i (k, j) * x j, fun _ _ _ hx => (represents_reprSeq a).cmat hx h⟩

/-- Right multiplication by diagonal matrix. -/
def colScale (a : MatR I J) (b : ArrR J) : MatR I J :=
  chad a (cpull (fun _ => Prod.snd) b)

lemma Represents.colScale {x y} {a : MatR I J} {b : ArrR J}
    (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i k => x i k * y i k.2) (colScale a b) :=
  hx.chad (hy.cpull _)

lemma cmat_colScale (h : PolyCard J) (a : MatR I J) (b x : ArrR J) :
    cmat (colScale a b) x = cmat a (chad b x) := by
  have ha := represents_reprSeq a
  have hb := represents_reprSeq b
  have hx := represents_reprSeq x
  refine ((ha.colScale hb).cmat hx h).eq_of_eq (ha.cmat (hb.chad hx) h) ?_
  exact holds_of_all fun _ => funext fun _ => Finset.sum_congr rfl fun _ _ => mul_assoc ..

lemma cmat_cbasis (h : PolyCard J) (a : MatR I J) (i : Ultra I) (j : Ultra J) :
    cget (cmat a (cbasis j)) i = cget a (i.pair j) := by
  classical
  have ha := represents_reprSeq a
  have hi := represents_reprSeq i
  have hj := represents_reprSeq j
  exact ((ha.cmat hj.cbasis h).cget hi).eq_of_eq (ha.cget (Ultra.represents_pair hi hj))
    (holds_of_all fun _ => by simp [Pi.single_apply])

variable [∀ i, Nonempty (I i)] [∀ i, Nonempty (J i)]

/-- Nearly-internal linear maps are matrices. -/
lemma exists_cmat (h : PolyCard J) (f : ArrR J →L[𝓡] ArrR I) (hf : NearlyInternal f) :
    ∃ a : MatR I J, cmat a = f ∧ ‖a‖ ≤ ‖f‖ := by
  let A := fun p => cget (f (cbasis (Ultra.map (fun _ => Prod.snd) p)))
    (Ultra.map (fun _ => Prod.fst) p)
  have hn : NearlyInternal A := by
    classical
    obtain ⟨g, hg⟩ := hf
    exact ⟨fun i p => g i (Pi.single p.2 1) p.1, fun _ _ _ hp =>
      (hg trivial (Ultra.represents_map _ hp).cbasis).cget (Ultra.represents_map _ hp)⟩
  obtain ⟨a, ha⟩ := ColArray.exists_of_ni hn
  have e : cmat a = f := by
    refine NearlyInternalOn.ext_cbasis (ni_cmat_apply h a) hf h fun j => ColArray.ext fun i => ?_
    rw [cmat_cbasis h, ha]
    induction i using Ultra.inductionOn
    induction j using Ultra.inductionOn
    simp only [A, Ultra.pair_mk, Ultra.map_mk]
  refine ⟨a, e, ColArray.norm_le_iff.mpr fun k => ?_⟩
  rw [ha]
  refine (norm_cget_le ..).trans ((f.le_opNorm _).trans ?_)
  rw [norm_cbasis, mul_one]

end AsymptoticField

end

end OAI.Analysis
