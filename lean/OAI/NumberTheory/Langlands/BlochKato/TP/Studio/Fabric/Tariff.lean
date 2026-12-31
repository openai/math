module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Split
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Fee for joint detection and patching
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC Function

variable {R D ι : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

structure Tariff (F : Fabric R D) (K : Set D) (L : ι → Set D) (r : D) : Prop where
  cover (i) : F.Covers K (L i)
  nonneg : 0 ≤ r
  detect {d e} (h : d + r ≤ e) (le : d ≤ e) {z} :
    (∀ i, ((cover i).map d).f z = 0) → (F.up _ le).f z = 0
  patch {d e} (h : d + r ≤ e) (le : d ≤ e) :
    ∃ u : ∀ i, F.slot (L i) d ⟶d F.slot K e,
      (∀ i x, ((cover i).map e).f ((u i).f x) = (F.up _ le).f x) ∧
      (∀ i j, i ≠ j → ∀ x, ((cover j).map e).f ((u i).f x) = 0)

variable {F : Fabric R D} {K : Set D} {L : ι → Set D} {r : D}

lemma Split.tariff [Fintype ι] {c : D} {v : ι → D} (h : F.Split c v r) (K) :
    F.Tariff (insert c K) (fun i => insert (v i) K) r where
  cover i := (h.one i).outCut K
  nonneg := h.nonneg_fee
  detect k le _ hz := by rw [← map_zero (F.up _ le).f]; exact h.detect_cut k (by simpa)
  patch k _ := ⟨fun i => (h.one i).flash K k,
    fun i => (h.one i).out_flash K k, fun _ _ ne => h.out_flash_of_ne ne k⟩

namespace Tariff

variable (t : F.Tariff K L r)
include t

lemma patch_slot [Fintype ι] {d e} (h : d+r ≤ e) (le : d ≤ e) (z : ∀ i, F.slot (L i) d) :
    ∃ y, ∀ i, ((t.cover i).map e).f y = (F.up _ le).f (z i) := by
  obtain ⟨u,hu,hu'⟩ := t.patch h le
  refine ⟨∑ i, (u i).f (z i), fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single i]
  · exact hu i _
  · exact fun _ _ ne => hu' _ _ ne _
  · simp

lemma patch_cycles [Fintype ι] {d e} (h : d+r ≤ e) (le : d ≤ e)
    (n : ℤ) (z : ∀ i, (F.slot (L i) d).cycles n) :
    ∃ y, ∀ i, ((t.cover i).map e).cycles n y = (F.up _ le).cycles n (z i) := by
  obtain ⟨u,hu,hu'⟩ := t.patch h le
  refine ⟨∑ i, (u i).cycles n (z i), fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single i]
  · exact Subtype.ext (hu i _)
  · exact fun _ _ ne => Subtype.ext (hu' _ _ ne _)
  · simp

lemma discount {s w} (hw : F.Waive K w) (hs : 0 ≤ s) (hr : r ≤ s+w) :
    F.Tariff K L s where
  cover := t.cover
  nonneg := hs
  detect {d e} h le z hz := by
    have l : d+r ≤ e+w := (add_le_add_right hr d).trans
      ((add_assoc ..).symm.le.trans (add_le_add_left h w))
    have k := le_add_of_nonneg_right (a:=e) hw.nonneg
    apply (hw.bij_of k le_rfl).1
    rw [up_up,map_zero]
    exact t.detect l _ hz
  patch {d e} h le := by
    have l : d+r ≤ e+w := (add_le_add_right hr d).trans
      ((add_assoc ..).symm.le.trans (add_le_add_left h w))
    have k := le_add_of_nonneg_right (a:=e) hw.nonneg
    obtain ⟨u,hu,hu'⟩ := t.patch l (le.trans k)
    have sq i x :
        (F.up _ k).f (((t.cover i).map e).f x) =
          ((t.cover i).map _).f ((F.up _ k).f x) :=
      (((t.cover i).to _).map_trans (F.to_up _ k) x).trans
        ((F.to_up _ k).map_trans ((t.cover i).to _) x).symm
    refine ⟨fun i => ((F.up _ k).inv (hw.bij_of k le_rfl)).comp (u i), ?_, ?_⟩
    · intro i x
      apply ((hw.restrict (t.cover i)).bij_of k le_rfl).1
      rw [sq, Hom.comp_f, LinearMap.comp_apply, Hom.f_inv_f, hu, up_up]
    · intro i j ne x
      apply ((hw.restrict (t.cover j)).bij_of k le_rfl).1
      rw [sq, Hom.comp_f, LinearMap.comp_apply, Hom.f_inv_f, hu' _ _ ne, map_zero]

end Tariff
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
