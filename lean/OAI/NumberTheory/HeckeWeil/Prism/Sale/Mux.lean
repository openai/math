module

public import OAI.NumberTheory.HeckeWeil.Prism.Mux
public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Soft

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

namespace Feature

variable {S A : Type} [Zero S] {F G : Feature S A} {u : Finset S}

lemma mux_left {a} {x y : F.X} :
    (F.mux G u).v.rel a (.inl x) (.inl y) ↔ F.v.rel a x y := left_panel

lemma mux_right {a} {x y : G.X} :
    (F.mux G u).v.rel a (.inr x) (.inr y) ↔ G.v.rel a x y := right_panel

lemma mux_sep {a} (ha : a ∈ u) :
    (F.mux G u).v.Has a Sum.isRight := by
  classical
  rintro (_ | _) (_ | _) h
  · rfl
  · exact False.elim (h (.inr (Finset.mem_insert_of_mem ha)))
  · exact False.elim (h (.inr (Finset.mem_insert_of_mem ha)))
  · rfl

lemma Local.mux (hu : (0 : S) ∈ u) (hf : F.Local u) (hg : G.Local u) :
    (F.mux G u).Local u := by
  refine (local_iff ..).mpr ?_
  rintro a ha x y ((h | h) | h)
  · exact (ha (hf h)).elim
  · exact (ha (hg h)).elim
  · exact (ha (by simpa [hu] using h)).elim

end Feature

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [Price.ScoreRules] [SaleAPI]
variable (P : Price Site T)

lemma mass_mux {F G : Feat K} {u : Finset Site} (hu : 0 ∈ u) (pos : 0 < width u)
    (hf : F.Local u) (hg : G.Local u) :
    mass (width u) (sale P (F.mux G u)) =
      mass (width u) (sale P F) + mass (width u) (sale P G) := by
  rw [mass_sectors P ⟨_, hu⟩ (hf.mux hu hg) pos Sum.isRight (fun _ h => Feature.mux_sep h),
    Fintype.sum_bool, add_comm]
  refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)
  · symm
    refine sale_congr P (fun x => ⟨.inl x, rfl⟩) ?_
      (fun _ _ _ => Feature.mux_left.symm) (fun _ => rfl) (fun _ => rfl)
    rintro ⟨x | x, h⟩
    · exact ⟨_, rfl⟩
    · cases h
  · symm
    refine sale_congr P (fun x => ⟨.inr x, rfl⟩) ?_
      (fun _ _ _ => Feature.mux_right.symm) (fun _ => rfl) (fun _ => rfl)
    rintro ⟨x | x, h⟩
    · cases h
    · exact ⟨_, rfl⟩

end OAI.NumberTheory.HeckeWeil.Prism
