module

public import OAI.NumberTheory.BSD.C10.Local.Sites
import OAI.NumberTheory.BSD.C10.Local.Noise
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Local grammar operations and row intervals
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor]

namespace Sites

variable {s : Sites C}
variable {I : Type} [Finite I] {E : C.Obj}

theorem Adm.congr {U V : s.Family I E} (h : s.Adm U)
    (e : ∀ θ, U θ = V θ) : s.Adm V :=
  (funext e) ▸ h

theorem Adm.outside (U : E.Cut) :
    s.Adm (fun _ : I → Θ => ⊤ ⊗ₛ U) := by
  apply (Adm.map Adm.top U.incl).congr
  intro θ
  change (_ ⊗ₕ _).range = _
  rw [Hom.range_tens, Hom.range_id, Cut.range_incl]

variable [C.Full]

theorem Adm.iInf {α : Type*} [Finite α] {U : α → s.Family I E} (h : ∀ i, s.Adm (U i)) :
    s.Adm (⨅ i, U i) := by
  let := Fintype.ofFinite α
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction Adm.top (fun _ ha _ hb => ha.inf hb) (fun i _ => h i)

theorem Adm.iSup {α : Type*} [Finite α] {U : α → s.Family I E} (h : ∀ i, s.Adm (U i)) :
    s.Adm (⨆ i, U i) := by
  let := Fintype.ofFinite α
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction Adm.bot (fun _ ha _ hb => ha.sup hb) (fun i _ => h i)

theorem Adm.pi_iInf {α : Type*} [Finite α] {U : α → s.Family I E} (h : ∀ i, s.Adm (U i)) :
    s.Adm (fun θ => ⨅ i, U i θ) :=
  (Adm.iInf h).congr (fun _ => iInf_apply)

theorem Adm.pi_iSup {α : Type*} [Finite α] {U : α → s.Family I E} (h : ∀ i, s.Adm (U i)) :
    s.Adm (fun θ => ⨆ i, U i θ) :=
  (Adm.iSup h).congr (fun _ => iSup_apply)

theorem Good.avg_pos (hs : s.Good) : 0 < s.avg :=
  s.noise.E_pos
    (hs.continuous_success.comp (f := fun θ : Bool → Θ => (θ false, θ true))
      ((continuous_apply false).prodMk (continuous_apply true)))
    (fun _ => hs.success_pos _ _)

end Sites

namespace Letter

variable {pos row : Type} (L : Letter C pos row) (s : Sites C)

variable [C.Full] [Finite pos]

theorem Adm_rowT (r : row) :
    s.Adm (fun θ => L.rowT s θ r) :=
  Sites.Adm.pi_iInf (fun i => Sites.Adm.pair _ _ (by simp))

theorem Adm_rowK (r : row) :
    s.Adm (fun θ => L.rowK s θ r) :=
  (L.Adm_rowT s r).inf
    (Sites.Adm.pi_iSup (fun i => Sites.Adm.pair _ _ (by simp)))

theorem vol_rowObj_sub (θ : pos × Bool → Θ) (r : row) :
    (L.rowObj s θ r).vol = len (L.rowT s θ r) - len (L.rowK s θ r) :=
  (Cut.vol_interval _ _).trans (gap_of_ge (L.rowK_le_rowT s θ r))

variable {s}

theorem continuous_vol_rowObj (hs : s.Good) (r : row) :
    Continuous (fun θ => (L.rowObj s θ r).vol) := by
  simp only [vol_rowObj_sub]
  exact (hs.continuous_len (L.Adm_rowT s r)).sub (hs.continuous_len (L.Adm_rowK s r))

theorem continuous_vol_sumObj [Finite row] (hs : s.Good) :
    Continuous (fun θ => (L.sumObj s θ).vol) := by
  let := Fintype.ofFinite row
  simp only [sumObj, Obj.vol_pi]
  exact continuous_finsetSum _ (fun r _ => L.continuous_vol_rowObj hs r)

end Letter

end OAI.NumberTheory.BSD.C10
