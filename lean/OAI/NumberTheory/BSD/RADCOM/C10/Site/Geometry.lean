module

public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Word
public import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Site geometry

There are two anchors and one permanent pin per site. With site index `C`,
covariance depends affinely on `S` on `C`. It varies the second/second
block with fixed positive coupling second/first. The pin on the second
anchor then couples to individual queries on the first.
The permanent-cost matrix `1 + X.pull P` is `S` itself.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle

/-- Compact noise source. -/
structure Air where
  Ω : Samples
  θ : Ω → ℝ
  cont : Continuous θ
  nonneg : ∀ ω, 0 ≤ θ ω

def pinAt : Unit ↪ Bool := ⟨fun _ => true, fun _ _ _ => rfl⟩
abbrev post : Pins Bool where
  J := Unit
  mat := (1/2 : ℝ) • (QMat.select pinAt).adj

/-- At 3I. -/
def x0 : HMat Bool :=
  (6 : ℝ) • 1 + (2 : ℝ) • (QMat.unitCol false + QMat.unitCol true).cov

open scoped Quaternion

theorem x0_apply (i j : Bool) : x0 i j = ((if i = j then 8 else 2 : ℝ) : ℍ) := by
  cases i <;> cases j <;>
    norm_num [x0, QMat.one_apply, QMat.mul_apply, QMat.unitCol_apply,
      QMat.unitRow_apply, finsum_eq_sum_of_fintype,
      -Quaternion.coe_div] <;> ext <;> norm_num [-Quaternion.coe_div]

theorem x0_legal : post.Legal x0 := by
  let d : Bool → ℝ := fun i => if i then 3/4 else 1
  have hd : ∀ i, 0 < d i := by rintro (_|_) <;> norm_num [d]
  have hb : post.base = .diag d := by
    apply HMat.ext_apply
    rintro (_|_) (_|_) <;> norm_num [Pins.base, post, pinAt, d, QMat.one_apply,
      QMat.diag_apply, QMat.mul_apply, QMat.select_apply, finsum_eq_sum_of_fintype,
      -Quaternion.coe_div]
    ext <;> norm_num [-Quaternion.coe_div]
  have hb' : post.base.PosDef := hb ▸ HMat.posDef_diag.mpr hd
  refine ⟨hb', _, hb'.mul_inv, ?_⟩
  rw [hb, HMat.inv_diag (fun i => (hd i).ne'), x0, add_sub_right_comm]
  refine HMat.PosDef.of_le ?_ (le_add_of_nonneg_right
    (smul_nonneg (by norm_num) (QMat.cov_nonneg _)))
  rw [← HMat.diag_const, ← HMat.diag_sub, HMat.posDef_diag]
  rintro (_|_) <;> norm_num [d]

def b0 : QCol Bool := (2 : ℝ) • QMat.unitCol true

abbrev Air.geo (n : Air) : SiteGeo n.Ω where
  I := Bool
  P := post
  pos := pinAt
  c := fun _ => ()
  X := x0
  noise := fun ω => n.θ ω • b0.cov
  B := b0
  pins := rfl
  X_color := by constructor <;> simp
  B_color := by constructor <;> simp
  noise_nonneg ω := smul_nonneg (n.nonneg _) b0.cov_nonneg
  noise_cont _ _ := by simp only [HMat.mat_smul, QMat.smul_apply]; exact n.cont.smul continuous_const
  legal := x0_legal

/-- Anchor axes. -/
abbrev anc (C : Type) := C × Bool

variable (C : Type) [Fintype C]

abbrev P := post.repeat C

/-- First anchor directions. -/
def E : QMat (anc C) C := (QMat.select (·, false)).adj

/-- Second anchor directions. -/
def U : QMat (anc C) C := (QMat.select (·, true)).adj

/-- Variation directions. -/
def B : QMat (anc C) C := (2 : ℝ) • U C

/-- Reference parameter. -/
def base : HMat C := (3 : ℝ) • 1

variable {C}

def X (S : HMat C) : HMat (anc C) :=
  HMat.blockDiag (fun _ : C => x0) + (S - base C).push (B C)

theorem X_add (S Z : HMat C) : X (S + Z) = X S + Z.push (B C) := by
  rw [X, X, add_sub_right_comm, HMat.add_push, add_assoc]

variable (C)

/-- Pin axes reindexing (pin-column labels repeat with a unit). -/
def places : (P C).J ≃ C := Equiv.prodPUnit _

/-- Slot reindexing matrix. -/
def R : QMat C (P C).J := (QMat.select (places C)).adj

theorem Radj_mul : (R C).adj * R C = 1 := by
  rw [R, QMat.adj_adj, QMat.select_mul_adj (places C).injective]

theorem R_eq : R C = QMat.select (places C).symm := by
  classical
  apply QMat.ext
  intro i j
  by_cases h : i = places C j <;>
    simp [R, QMat.select_apply, Equiv.symm_apply_eq, h, @eq_comm _ (places C j) i]

theorem R_mul : R C * (R C).adj = 1 := by
  rw [R_eq, QMat.select_mul_adj (places C).symm.injective]

theorem P_mat : (P C).mat = (1/2 : ℝ) • (U C * R C) := by
  classical
  apply QMat.ext
  rintro ⟨i, b⟩ ⟨j, ⟨⟩⟩
  simp [P, post, QMat.blockDiag_apply, U, R, places, pinAt, QMat.select_apply, eq_comm]
  split_ifs <;> simp_all

theorem E_U : (E C).adj * U C = 0 := by
  classical
  apply QMat.ext
  simp [E, U, QMat.select_apply]

theorem U_U : (U C).adj * U C = 1 := by
  rw [U, QMat.adj_adj, QMat.select_mul_adj]
  exact fun _ _ h => congrArg Prod.fst h

theorem E_B : (E C).adj * B C = 0 := by
  unfold B; hmat [E_U C]

theorem P_B : (P C).mat.adj * B C = (R C).adj := by
  unfold B; hmat [P_mat C, U_U C]

private theorem pair_at (b b' : Bool) :
    QMat.select (fun i : C => (i, b)) * (HMat.blockDiag (fun _ : C => x0)).mat *
      (QMat.select (fun i : C => (i, b'))).adj =
      (if b = b' then 8 else 2 : ℝ) • (1 : QMat C C) := by
  classical
  apply QMat.ext
  intro i j
  simp only [QMat.mul_adj_select_apply, QMat.select_mul_apply, HMat.mat_blockDiag,
    QMat.blockDiag_apply, x0_apply, QMat.smul_apply, QMat.one_apply]
  split
  · exact (by simpa only [mul_one, Quaternion.coe_one] using
      (Quaternion.smul_coe (if b = b' then 8 else 2 : ℝ) 1).symm)
  · simp

variable {C}

theorem E_pull (S : HMat C) : (X S).pull (E C) = (8 : ℝ) • 1 := by
  have h : (E C).adj * (HMat.blockDiag (fun _ : C => x0)).mat * E C = (8 : ℝ) • (1 : QMat C C) := by
    simpa [E] using pair_at C false false
  unfold X; hmat [h, E_B C]

theorem EP (S : HMat C) : (E C).adj * (X S).mat * (P C).mat = R C := by
  have h : (E C).adj * (HMat.blockDiag (fun _ : C => x0)).mat * U C =
      (2 : ℝ) • (1 : QMat C C) := by
    simpa [E, U] using pair_at C false true
  rw [P_mat]; unfold X; hmat [h, E_B C]

theorem P_pull (S : HMat C) :
    1 + (X S).pull (P C).mat = S.pull (R C) := by
  have h : (U C).adj * (HMat.blockDiag (fun _ : C => x0)).mat * U C =
      (8 : ℝ) • (1 : QMat C C) := by
    simpa [U] using pair_at C true true
  rw [P_mat]; unfold X base B; hmat [h, Radj_mul C, U_U C]

variable {D : Type} [Fintype D]

theorem B_apply [DecidableEq C] (i : C) (b : Bool) (j : C) :
    B C (i,b) j = if i = j then b0 b () else 0 := by
  by_cases h : i = j <;> cases b <;>
    simp [B, U, QMat.select_apply, b0, QMat.unitCol_apply, h, eq_comm]

private theorem select_B_aux (e : D ↪ C) :
    QMat.select (post.repeatEmb e).anc * B C = B D * QMat.select e := by
  classical
  apply QMat.ext
  rintro ⟨i, b⟩ j
  rw [QMat.select_mul_apply, QMat.mul_apply]
  simp [B_apply, finsum_eq_sum_of_fintype]
  simp [QMat.select_apply]

theorem X_select (e : D ↪ C) (S : HMat C) :
    (X S).select (post.repeatEmb e).anc = X (S.select e) := by
  classical
  have h : (base C).select e = base D := by
    unfold base; hmat [QMat.select_mul_adj e.injective]
  rw [X, X, HMat.add_select]
  congr 1
  · apply HMat.ext_apply
    rintro ⟨i,b⟩ ⟨j,b'⟩
    simp [QMat.blockDiag_apply]
  · rw [HMat.select, ← HMat.push_mul, select_B_aux, HMat.push_mul]
    change ((S - base C).select e).push _ = _
    rw [HMat.sub_select, h]

theorem diag_B :
    QMat.blockDiag (fun _ : C => b0) = B C * R C := by
  classical
  apply QMat.ext
  rintro ⟨i,b⟩ ⟨j,⟨⟩⟩
  simp [QMat.blockDiag_apply, B_apply, R, places]

theorem Air.word_B (n : Air) (a : D ↪ C) :
    (n.geo.word a).B = B C * (QMat.select a).adj := by
  classical
  apply QMat.ext
  rintro ⟨i,b⟩ j
  rw [Geo.word_B_apply, QMat.mul_adj_select_apply, B_apply]

theorem Air.all_B (n : Air) :
    (n.geo.word (.refl C)).B = B C := by
  rw [n.word_B, select_emb_refl, QMat.adj_one, QMat.mul_one]

theorem diag_noise (w : C → ℝ) :
    HMat.blockDiag (fun i => w i • b0.cov) = (HMat.diag w).push (B C) := by
  classical
  simp only [← HMat.scalar_push, HMat.blockDiag_push, diag_B, HMat.push_mul]
  congr 1
  rw [R_eq]
  apply HMat.ext_apply
  intro i j
  have hv : w i • (1 : ℍ) = w i := by simpa using Quaternion.smul_coe (w i) 1
  simp [QMat.blockDiag_apply, places, QMat.diag_apply, QMat.one_apply, hv]

def level (a : D ↪ C) (Z : HMat D) (w : C → ℝ) : HMat C :=
  base C + Z.pull (QMat.select a) + HMat.diag w

theorem Air.word_cov (n : Air) (a : D ↪ C) (Z : HMat D) (ω) :
    (n.geo.word a).cov Z ω = X (level a Z (n.θ ∘ ω)) := by
  rw [Geo.cov, Geo.base, n.word_B, HMat.push_mul, HMat.push_adj, level,
    X_add, X_add, X, sub_self, HMat.zero_push, add_zero, ← diag_noise]
  rfl

theorem Air.all_cov (n : Air) (Z : HMat C) (ω) :
    (n.geo.word (.refl C)).cov Z ω = X (base C + Z + HMat.diag (n.θ ∘ ω)) := by
  rw [n.word_cov, level, select_emb_refl, HMat.pull_one]

def dry : Air := ⟨.point, fun _ => 0, continuous_const, fun _ => le_rfl⟩

/-- A noiseless stage geometry for deterministic estimates. -/
abbrev fixed (C : Type) [Fintype C] : Geo .point (id : C → C) where
  I := anc C
  P := P C
  pos := (dry.geo.word (.refl C)).pos
  c := Prod.fst
  X := HMat.blockDiag fun _ => x0
  noise := fun _ => 0
  B := B C
  pins := (dry.geo.word (.refl C)).pins
  X_color := (dry.geo.word (.refl C)).X_color
  B_color := by rw [← dry.all_B]; exact (dry.geo.word (.refl C)).B_color
  noise_nonneg := fun _ => le_rfl
  noise_cont := fun _ _ => continuous_const
  legal := (dry.geo.word (.refl C)).legal

def region (C : Type) [Fintype C] : Set (HMat C) := {S | (P C).Legal (X S)}

theorem fixed_dom (S : HMat C) : S - base C ∈ (fixed C).dom ↔ S ∈ region C := Iff.rfl

theorem fixed_cov (S : HMat C) (ω) : (fixed C).cov (S - base C) ω = X S :=
  add_zero _

theorem isOpen_region : IsOpen (region C) :=
  (fixed C).isOpen_dom.preimage (continuous_id.sub continuous_const)

theorem mem_region {S : HMat C} (hS : base C ≤ S) : S ∈ region C :=
  (fixed_dom S).mp ((fixed C).mem_dom (sub_nonneg.mpr hS))

end OAI.NumberTheory.BSD.RADCOM.C10.Isle
