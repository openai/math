module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.FieldEstimate
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Diff.TransverseSpan

/-!
# Slot layout
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

/-- PowerFrame slots arranged as controller J, power W, invariant tests. -/
abbrev Layout (T J W Y : Type) := T ≃ J ⊕ W ⊕ (J × Y)

variable {T J W Y : Type}

section
variable {R S : Type} [CommRing R] [CommRing S]
  (e : Layout T J W Y)

/-- Assemble template vector. -/
def glue (b : J → R) (z : W → R) (v : J × Y → R) :=
  (Sum.elim b (Sum.elim z v)) ∘ e

omit [CommRing R] in
lemma glue_surj (x : T → R) : ∃ b z v, x = glue e b z v := by
  refine ⟨fun j => x (e.symm (.inl j)), fun i => x (e.symm (.inr (.inl i))),
    fun i => x (e.symm (.inr (.inr i))), ?_⟩
  funext t
  obtain ⟨t,rfl⟩ := e.symm.surjective t
  rcases t with t|t|t <;> simp [glue]

/-- JetFlag coordinates. -/
def leaf :
    (T → R) →ₗ[R] Op.JetFlag J R (W → R) (Y → R) where
  toFun x := (fun j => x (e.symm (.inl j)), fun i => x (e.symm (.inr (.inl i))),
    fun j y => x (e.symm (.inr (.inr (j,y)))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def powerTerm (b : J → R) (z : W → R) (y : Y → R) : T → R :=
  glue e b z (vecTensor b y)

lemma leaf_glue (b : J → R) (z : W → R) (v : J × Y → R) :
    leaf e (glue e b z v) = (b,z,Function.curry v) := by
  simp [leaf,glue]
  rfl

lemma leaf_powerTerm {F : Type} [Field F] (b : J → F) (z : W → F) (y : Y → F) :
    leaf e (powerTerm e b z y) = Op.dot b z y := by
  rw [powerTerm,leaf_glue]; rfl

lemma powerTerm_map (f : R →+* S) (b z y) :
    f ∘ powerTerm e b z y = powerTerm e (f ∘ b) (f ∘ z) (f ∘ y) := by
  funext t
  simp only [powerTerm,glue,Function.comp_apply]
  rcases e t with j|w|i <;> simp [vecTensor_apply]

variable [DecidableEq J]

variable (J) in
def grip (y : Y → R) : Matrix (J × Y) J R :=
  of fun i j => if i.1 = j then y i.2 else 0

lemma grip_use [Fintype J] (y : Y → R) (b : J → R) :
    grip J y *ᵥ b = vecTensor b y := by
  funext i
  simp [mulVec, grip, dotProduct, vecTensor_apply, mul_comm]

def pump (p : W → R) (y : Y → R) :
    Matrix T (Unit ⊕ J) R :=
  (fromRows (fromCols 0 1)
    (fromRows (fromCols (replicateCol Unit p) 0) (fromCols 0 (grip J y)))).submatrix e id

variable [DecidableEq W] [DecidableEq Y]

def valve (y : Y → R) :
    Matrix (W ⊕ (J × Y)) T R :=
  (fromCols (fromRows 0 (-grip J y)) 1).submatrix id e

lemma valve_map (f : R →+* S) (y : Y → R) :
    (valve e y).map f = valve e (f ∘ y) := by
  ext i t
  simp only [map_apply,valve,submatrix_apply,id_eq]
  rcases e t with j|k
  · rcases i with w|k <;> simp [grip,apply_ite f]
  · simp [Matrix.one_apply,apply_ite f]

omit [DecidableEq W] [DecidableEq Y] in
lemma pump_map (f : R →+* S) (p : W → R) (y : Y → R) :
    (pump e p y).map f = pump e (f ∘ p) (f ∘ y) := by
  ext t i
  simp only [map_apply,pump,submatrix_apply,id_eq]
  rcases e t with j|w|k <;> rcases i with i|i <;>
    simp [grip, Matrix.one_apply,apply_ite f]

variable [Fintype J]

omit [DecidableEq W] [DecidableEq Y] in
lemma pump_use (p : W → R) (y : Y → R) (c : Unit → R) (b : J → R) :
    pump e p y *ᵥ Sum.elim c b = powerTerm e b ((replicateCol Unit p) *ᵥ c) y := by
  unfold pump
  rw [show (@id (Unit ⊕ J)) = (Equiv.refl _) from rfl,submatrix_mulVec_equiv]
  simp [fromRows_mulVec,fromBlocks_mulVec_sumElim_diag,grip_use,powerTerm,glue]

variable [Fintype T] [Fintype W] [Fintype Y]

lemma valve_glue (y : Y → R) (b z v) :
    valve e y *ᵥ glue e b z v = Sum.elim z (v - vecTensor b y) := by
  rw [valve, glue, submatrix_mulVec_equiv,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id, Function.comp_id,
    fromCols_mulVec_sumElim,fromRows_mulVec,neg_mulVec,grip_use,zero_mulVec,one_mulVec]
  ext (i|i) <;> simp [sub_eq_neg_add]

lemma valve_preimage (y : Y → R) (x z)
    (h : valve e y *ᵥ x = matInl W _ R *ᵥ z) :
    ∃ b, x = powerTerm e b z y := by
  obtain ⟨b,w,v,rfl⟩ := glue_surj e x
  rw [valve_glue, matInl_mulVec] at h
  have ez : w = z := congrArg (· ∘ Sum.inl) h
  have eu : v = vecTensor b y := sub_eq_zero.mp (congrArg (· ∘ Sum.inr) h)
  exact ⟨b, by rw [ez,eu]; rfl⟩

lemma valve_surj (y : Y → R) : Function.Surjective (valve e y).mulVec := by
  intro u
  refine ⟨glue e 0 (u ∘ Sum.inl) (u ∘ Sum.inr), ?_⟩
  rw [valve_glue,map_zero]
  ext (i|i) <;> simp

lemma valve_pump (p : W → R) (y : Y → R) :
    valve e y * pump e p y =
      matInl W (J × Y) R * replicateCol Unit p * matFst Unit J R := by
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : _ → R) = u
  have eu : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by ext (_|_) <;> rfl
  rw [← mulVec_mulVec, eu, pump_use,powerTerm,valve_glue, sub_self,
    ← mulVec_mulVec,matFst_mulVec, ← mulVec_mulVec, matInl_mulVec]
  rfl

variable [DecidableEq T]

variable (J) in def loom (y : GL Y R) : GL (J × Y) R := glTens (1,y)
variable (J) in def frame (g : GL W R) (y : GL Y R) : GL (W ⊕ J × Y) R := glSum (g, loom J y)
def slotData (g : GL W R) (y : GL Y R) : GL T R :=
  glReindex e.symm (glSum (1,frame J g y))

lemma loom_tensor (g : GL Y R) (b : J → R) (y : Y → R) :
    (loom J g).val *ᵥ vecTensor b y = vecTensor b (g.val *ᵥ y) := by
  simp [loom,glTens_val,kronecker_mulVec_vecTensor]

lemma slotData_glue (g : GL W R) (h : GL Y R) (b z v) :
    (slotData e g h).val *ᵥ glue e b z v =
      glue e b (g.val *ᵥ z) ((loom J h).val *ᵥ v) := by
  rw [slotData,glReindex_val,glSum_val,reindex_apply,submatrix_mulVec_equiv,glue,
    Function.comp_assoc]
  simp [glue,frame,glSum_val,fromBlocks_mulVec_sumElim_diag]

lemma slotData_powerTerm (g : GL W R) (h : GL Y R) (b z y) :
    (slotData e g h).val *ᵥ powerTerm e b z y =
      powerTerm e b (g.val *ᵥ z) (h.val *ᵥ y) := by
  rw [powerTerm,slotData_glue,loom_tensor]; rfl

lemma slotData_valve (g : GL W R) (h : GL Y R) {y y'} (same : h.val *ᵥ y = y') :
    (frame J g h).val * valve e y = valve e y' * (slotData e g h).val := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨b,z,v,c⟩ := glue_surj e (Pi.single i (1 : R))
  rw [← mulVec_mulVec,c,valve_glue, ← mulVec_mulVec,slotData_glue,valve_glue,
    frame,glSum_val,fromBlocks_mulVec_sumElim_diag,mulVec_sub,loom_tensor,same]

lemma frame_inl (g : GL W R) (h : GL Y R) :
    (frame J g h).val * matInl W _ R = matInl W _ R * g.val := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec,matInl_mulVec, ← mulVec_mulVec,matInl_mulVec,
    frame,glSum_val,fromBlocks_mulVec_sumElim_diag,mulVec_zero]

end

section
variable {R V : Type} [CommRing R] [Nontrivial R] [Field V] [LinearOrder V]
  [IsStrictOrderedRing V] [Readout V R] {c : V → Prop} [AddCut c] [OneCut c]
variable (e : Layout T J W Y) [DecidableEq J]

omit [OneCut c] [Nontrivial R] in
lemma grip_cost {y : Y → R} (h : ∀ i, Holds c (y i)) :
    MaxEntry c (grip J y) := by
  intro i j
  rw [grip,of_apply]
  split
  · exact h _
  · exact Holds.zero

lemma pump_cost {y : Y → R} (hy : ∀ i, Holds c (y i))
    {p : W → R} (hp : ∀ i, Holds c (p i)) :
    MaxEntry c (pump e p y) := by
  unfold pump
  apply MaxEntry.submatrix
  exact (MaxEntry.zero.fromCols .one).fromRows
    ((MaxEntry.fromCols (fun i _ => hp i) .zero).fromRows (.fromCols .zero (grip_cost hy)))

lemma valve_cost [DecidableEq W] [DecidableEq Y] {y : Y → R} (hy : ∀ i, Holds c (y i)) :
    MaxEntry c (valve e y) :=
  ((MaxEntry.zero.fromRows (grip_cost hy).neg).fromCols .one).submatrix _ _

end

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
