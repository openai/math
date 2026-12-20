module

public import OAI.NumberTheory.BSD.C02.Entropy.Atlas
import OAI.NumberTheory.BSD.C02.Entropy.FullOps

/-!
# Basic stencil operations
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Stencil

open HeckeWeil.AR

variable {s : Scale} {K : NF} {P : FullPages s.ent K} {v : K.Pl} {t : Tower v}
variable (S : Stencil P t)
variable {X : Coord s} {k : ℕ} {U V : t.Lat X k} {D : ℝ}

theorem display_anti : Antitone (S.display (X := X) (k := k)) := by
  intro U V h
  rw [← sup_eq_left, ← S.display_inf, inf_eq_left.mpr h]

theorem display_top : S.display (⊤ : t.Lat X k) = anchor 0 := by
  rw [← t.anchor_zero, S.display_anchor _ _ le_rfl]

theorem loc_cut (h : t.anchor X k D ≤ U) : P.loc (S.cut D U) = S.display U := by
  rw [S.loc_cut_eq, ← S.display_anchor X k (le_max_right D 0)]
  exact inf_eq_left.mpr (S.display_anti ((t.anchor_anti X k (le_max_left ..)).trans h))

theorem cut_top (D : ℝ) : S.cut D (⊤ : t.Lat X k) = ⊥ :=
  P.loc_injective (by rw [S.loc_cut le_top, P.loc_bot, S.display_top])

theorem len_cut (h : t.anchor X k D ≤ U) : len (S.cut D U) = U.col := by
  rw [← P.len_loc, S.loc_cut h, S.len_display]

theorem cut_antitone (D : ℝ) : Antitone (S.cut (X := X) (k := k) D) := by
  intro U V h
  rw [← P.loc_le_loc, S.loc_cut_eq, S.loc_cut_eq]
  exact inf_le_inf (S.display_anti h) le_rfl

theorem cut_inf (hu : t.anchor X k D ≤ U) (hv : t.anchor X k D ≤ V) :
    S.cut D (U ⊓ V) = S.cut D U ⊔ S.cut D V :=
  P.loc_injective (by
    rw [S.loc_cut (le_inf hu hv), P.loc_sup, S.loc_cut hu, S.loc_cut hv, S.display_inf])

theorem cut_sup (D : ℝ) (U V : t.Lat X k) :
    S.cut D (U ⊔ V) = S.cut D U ⊓ S.cut D V :=
  P.loc_injective (by
    rw [P.loc_inf, S.loc_cut_eq, S.loc_cut_eq, S.loc_cut_eq, S.display_sup]; ac_rfl)

theorem cut_finset_inf {ι : Type*} (s : Finset ι) {U : ι → t.Lat X k}
    (h : ∀ i ∈ s, t.anchor X k D ≤ U i) :
    S.cut D (s.inf U) = s.sup (fun i ↦ S.cut D (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.cut_top]
  | insert i s _ ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.inf_insert, Finset.sup_insert, S.cut_inf h.1 (Finset.le_inf h.2), ih h.2]

theorem len_send_le (D : ℝ) (N : Modulus) (U : t.Lat X k) :
    len (S.send D N U) ≤ U.col := by
  rw [send, ShaFiniteness.Stage.Obj.Hom.len_map, gap]
  apply le_trans (sub_le_self _ (len_nonneg _))
  rw [← P.len_loc, S.loc_cut_eq, ← S.len_display]
  exact len_mono inf_le_left

end OAI.NumberTheory.BSD.C02.Stencil
