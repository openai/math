module

public import OAI.NumberTheory.Langlands.NFlag.ArrayDisp
import OAI.NumberTheory.Langlands.ArrayBlocks

/-!
# Motion across two registers

For a flag on copies indexed by a product I × J, we can switch
one register at a time. Each partial switching RMS is exactly
the switching statistic on the flag with the other register
absorbed in the coefficient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open Equiv

variable {C : Ac} [Abel C] {n : ℕ} {P : C}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]

def group (F : NFlag n (Sb (copies I P))) (e : I ≃ J × K) :
    NFlag n (Sb (copies J (copies K P))) :=
  F.along (copies.packProd P e).symm

@[simp] theorem ge_group (F : NFlag n (Sb (copies I P))) (e : I ≃ J × K) (t) :
    (F.group e).ge t = (F.ge t).group e := rfl

theorem reindex_group (F : NFlag n (Sb (copies (I × J) P))) (e : I ≃ K) :
    (F.group (Equiv.refl _)).reindex e = F.group (e.prodCongr (Equiv.refl _)) := by
  ext t : 1
  apply Sb.ext_tuple₂
  simp

variable [Measured C]

section
variable (F G : NFlag n (Sb (copies I P)))

@[simp] theorem rms_replicate [Nonempty J] :
    (F.replicate J).rms (G.replicate J) = F.rms G :=
  (F.pairScale_tile G (Equiv.refl _)).rms (by exact_mod_cast Nat.card_pos)

@[simp] theorem rms_group (e : I ≃ J × K) :
    (F.group e).rms (G.group e) = F.rms G := rms_along ..

@[simp] theorem rms_reindex (e : I ≃ J) :
    (F.reindex e).rms (G.reindex e) = F.rms G := rms_along ..

theorem switchRms_reindex (e : I ≃ J) :
    (F.reindex e).switchRms = F.switchRms := by
  have rp : (F.reindex e).replicate J = (F.replicate I).reindex (e.prodCongr e) := by
    ext t : 1
    apply Sb.ext_tuple
    intro x
    simp
    exact e.surjective.forall
  have ot : (F.reindex e).other = F.other.reindex (e.prodCongr e) := by
    rw [other, rp]
    ext t : 1
    apply Sb.ext_tuple
    simp [other]
  rw [switchRms, rp, ot, rms_reindex, switchRms]

end

variable (F : NFlag n (Sb (copies (I × J) P)))

/-- Subadditivity over registers. -/
theorem switchRms_prod_le [Nonempty I] [Nonempty J] :
    F.switchRms ≤ (F.group (Equiv.refl _)).switchRms + (F.group (prodComm ..)).switchRms := by
  let A := F.group (Equiv.refl _)
  let B := F.group (prodComm ..)
  let e : (I × J) × (I × J) ≃ (I × J) × (I × J) :=
    ⟨fun ((i,j),(k,l)) => ((k,j),(i,l)), fun ((i,j),(k,l)) => ((k,j),(i,l)),
      fun _ => rfl, fun _ => rfl⟩
  let a : (I × J) × (I × J) ≃ (J × (I × I)) × J :=
    ⟨fun ((i,j),(k,l)) => ((j,(i,k)),l), fun ((j,(i,k)),l) => ((i,j),(k,l)),
      fun _ => rfl, fun _ => rfl⟩
  let b : (I × J) × (I × J) ≃ (I × (J × J)) × I :=
    ⟨fun ((i,j),(k,l)) => ((k,(j,l)),i), fun ((k,(j,l)),i) => ((i,j),(k,l)),
      fun _ => rfl, fun _ => rfl⟩
  have aa : (F.replicate _).group a = (A.replicate I).replicate J := by
    ext : 1
    apply Sb.ext_tuple₂
    intro x
    simp [A,a, Prod.forall]

    exact forall_comm
  have ab : (F.tile e).group a = A.other.replicate J := by
    ext : 1
    apply Sb.ext_tuple₂
    intro x
    simp [A,other,a,e,Prod.forall]
    exact forall_comm
  have ba : (F.tile e).group b = (B.replicate J).replicate I := by
    ext : 1
    apply Sb.ext_tuple₂
    simp [B,b,e,Prod.forall]
  have bb : F.other.group b = B.other.replicate I := by
    ext : 1
    apply Sb.ext_tuple₂
    simp [B,other,b,Prod.forall]
  rw [switchRms]
  refine (rms_triangle _ (F.tile e) _).trans_eq ?_
  congr 1
  · rw [← rms_group _ _ a, aa, ab, rms_replicate]; rfl
  · rw [← rms_group _ _ b, ba, bb, rms_replicate]; rfl

variable [QLinear C]

theorem motion_le_add_rms (G H : NFlag n (Sb (copies I P))) (u : MatIso I I) :
    G.motion u ≤ H.motion u + 2 * G.rms H := by
  let e := u.iso P
  have h := H.rms_triangle (H.along e) (G.along e)
  rw [rms_along, rms_comm H G] at h
  change G.rms (G.along e) ≤ H.rms (H.along e) + 2 * G.rms H
  linarith only [h, G.rms_triangle H (G.along e)]

theorem motion_group (G : NFlag n (Sb (copies I P))) (e : I ≃ J × K) (u : MatIso J J) :
    (G.group e).motion u = G.motion ((u.kronecker (.refl K)).pull e e) := by
  let v := (u.kronecker (.refl K)).pull e e
  have he : (G.group e).along (u.iso _) = (G.along (v.iso P)).group e := by
    ext t : 1
    exact (u.group_kronecker_onCut e e (G.ge t)).symm
  rw [motion, disp, he, rms_group]
  rfl

theorem motion_group_replicate (G : NFlag n (Sb (copies J P))) [Nonempty I] (u : MatIso J J) :
    ((G.replicate I).group (prodComm ..)).motion u = G.motion u := by
  have he : (u.kronecker (.refl I)).pull (prodComm ..) (prodComm ..) =
      (MatIso.refl I).kronecker u := by
    apply MatIso.ext
    ext ⟨i,j⟩ ⟨k,l⟩
    exact mul_comm _ _
  rw [motion_group, he, motion_kronecker]

/-- Move the first register to the coefficient, test after replicating
by a fresh copy of that register. -/
theorem motion_outside [Nonempty I] (u : MatIso (I × J) (I × J)) :
    ((F.group (prodComm ..)).replicate I).motion u ≤
      F.motion u + 2 * (F.group (Equiv.refl _)).switchRms := by
  let A := F.group (Equiv.refl _)
  let e : I × (I × J) ≃ I × (I × J) :=
    ⟨fun (i,k,j) => (k,i,j), fun (i,k,j) => (k,i,j), fun _ => rfl, fun _ => rfl⟩
  have he : (F.group (prodComm ..)).replicate I = (F.tile e).group (prodComm ..) := by
    ext : 1
    apply Sb.ext_tuple₂
    simp [e]
  let a := (prodAssoc I I J).symm
  have ha : (F.replicate I).group a = A.replicate I := by
    ext : 1
    apply Sb.ext_tuple₂
    simp [A,a]
  have hb : (F.tile e).group a = A.other := by
    ext : 1
    apply Sb.ext_tuple₂
    simp [A,a,other,e]
  rw [he]
  refine (motion_le_add_rms _ ((F.replicate I).group (prodComm ..)) u).trans_eq ?_
  rw [motion_group_replicate, rms_group, ← rms_group _ _ a, ha, hb, rms_comm]
  rfl

end OAI.NumberTheory.Langlands.NFlag

namespace OAI.NumberTheory.Langlands
open bipro
open scoped Ac

variable {I J K X Y : Type*} (d : X ≃ I × K) (e : Y ≃ J × K)

/-- Amplify a matrix in a passive index. -/
def blockMat (M : Matrix J I ℚ) : Matrix Y X ℚ := by
  classical
  exact Matrix.of fun y x => if (d x).2 = (e y).2 then M (e y).1 (d x).1 else 0

theorem blockMat_apply [DecidableEq K] (M : Matrix J I ℚ) (y x) :
    blockMat d e M y x = if (d x).2 = (e y).2 then M (e y).1 (d x).1 else 0 := by
  simp only [blockMat, Matrix.of_apply]
  split <;> simp_all

variable [Finite I] [Finite J] [Finite K] [Finite X] [Finite Y]
  {C : Ac} [Abel C] [QLinear C]

theorem scalar_blockMat (P : C) (M : Matrix J I ℚ) :
    scalar P (blockMat d e M) ≫ₐ (copies.packProd P e).inv =
    (copies.packProd P d).inv ≫ₐ scalar (copies K P) M := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite K
  let := Fintype.ofFinite X
  apply Mor.ext; intro z
  rw [← tuple_eta z, Mor.seq_apply, Mor.seq_apply,
    scalar_tuple, copies.packProd_inv_tuple, copies.packProd_inv_tuple, scalar_tuple]
  rw [tuple_inj]
  funext j
  apply el_ext
  intro k
  simp [blockMat_apply]

  rw [← d.symm.sum_comp, Fintype.sum_prod_type, Mor.map_sum]
  simp

theorem NFlag.MatLoss.group {P : C} {n : ℕ} {F : NFlag n (Sb (copies X P))}
    {M : Matrix I I ℚ} {k : ℕ} (h : F.MatLoss (blockMat d d M) k) :
    (F.group d).MatLoss M k :=
  NFlag.Loss.along h _ _ (scalar_blockMat d d P M)

end OAI.NumberTheory.Langlands
