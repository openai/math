module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Rise.Rise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Comm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
Lifting full residual image.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Rise

open Filter Function Matrix
open scoped Topology

local notation "M" => Matrix (Fin 2) (Fin 2)
variable {p : ℕ} [Fact p.Prime]


open scoped MatrixGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma perfect (large : 5 ≤ p) : commutator SL(2, ZMod p) = ⊤ := by
  have k (n : ℕ) (a : 0 < n) (b : n < p) : (n : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp (Nat.not_dvd_of_pos_of_lt a b)
  have h := k 2 (by omega) (by omega)
  have g := k 3 (by omega) (by omega)
  refine SL2.commutator_eq_top h (fun e => g ?_)
  push_cast at *
  linear_combination e

private lemma derive_two (large : 5 ≤ p) (ρ : G →* M ℤ_[p]) (hc : Continuous ρ)
    (hit : ∀ a : M (ZMod p), a.det = 1 → ∃ g, red (ρ g) = a)
    (x : M ℤ_[p]) (hx : x.det = 1) :
    ∃ g ∈ (commutator G).topologicalClosure, ρ g = x := by
  let f : G →* GL (Fin 2) (ZMod p) := (red.toMonoidHom.comp ρ).toHomUnits
  let i : SL(2, ZMod p) →* GL (Fin 2) (ZMod p) := Matrix.SpecialLinearGroup.toGL
  have r : i.range ≤ f.range := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨g,hg⟩ := hit _ a.2
    exact ⟨g, Units.ext hg⟩
  have rr : Subgroup.map i ⊤ ≤ Subgroup.map f (commutator G) := by
    rw [← perfect large, map_commutator_eq,map_commutator_eq]
    exact Subgroup.commutator_mono r r
  let d := detMonoidHom.comp ρ
  have kd : (commutator G).topologicalClosure ≤ d.ker := closedComm_le hc.matrix_det
  refine all ((commutator G).topologicalClosure.toSubmonoid.map ρ) large ?_ ?_ ?_ x hx
  · intro a ha
    obtain ⟨g,hg,e⟩ := rr (show i ⟨a,ha⟩ ∈ _ from ⟨_, Subgroup.mem_top _, rfl⟩)
    exact ⟨_, ⟨_, Subgroup.le_topologicalClosure _ hg, rfl⟩, congrArg Units.val e⟩
  · rintro _ ⟨g,hg,rfl⟩; exact kd hg
  · exact (((commutator G).isClosed_topologicalClosure).isCompact.image hc).isClosed

theorem derive {ι : Type*} [Fintype ι] [DecidableEq ι] (dim : Fintype.card ι = 2)
    (large : 5 ≤ p) (ρ : G →* Matrix ι ι ℤ_[p]) (hc : Continuous ρ)
    (hit : ∀ a : Matrix ι ι (ZMod p), a.det = 1 → ∃ g, (ρ g).map PadicInt.toZMod = a)
    (x : Matrix ι ι ℤ_[p]) (hx : x.det = 1) :
    ∃ g ∈ (commutator G).topologicalClosure, ρ g = x := by
  let e := Fintype.equivFinOfCardEq dim
  let m := reindexAlgEquiv ℤ_[p] ℤ_[p] e
  let s := m.toRingEquiv.toMulEquiv.toMonoidHom.comp ρ
  have l (a : M (ZMod p)) (ha : a.det = 1) : ∃ g, red (s g) = a := by
    obtain ⟨g,hg⟩ := hit _ ((det_reindex_self e.symm _).trans ha)
    exact ⟨g,(congrArg (reindex e e) hg).trans ((reindex e e).apply_symm_apply a)⟩
  obtain ⟨g,hg,q⟩ := derive_two large s (hc.matrix_reindex e e) l _ ((det_reindex_self e _).trans hx)
  exact ⟨_,hg,m.injective q⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Rise
