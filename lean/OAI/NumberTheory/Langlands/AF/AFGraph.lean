module

public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Graphs on sum-wires

A lattice criterion: a subobject is the graph of a morphism if and
only if it is complementary to the second factor.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {C D : Ac} [Abel D] (F : AF C D) {X Y : C}

theorem prodSb_le_prodSb {S S' : Sb (F X)} {T T' : Sb (F Y)} :
    F.prodSb S T ≤ F.prodSb S' T' ↔ S ≤ S' ∧ T ≤ T' := by
  constructor
  · intro h
    constructor
    · intro x hx
      have : F.pair x 0 ∈ F.prodSb S' T' := h (by simpa)
      simpa using this
    · intro y hy
      have : F.pair 0 y ∈ F.prodSb S' T' := h (by simpa)
      simpa using this
  · rintro ⟨hs, ht⟩ _ ⟨a, b⟩
    exact ⟨hs a, ht b⟩

theorem prodSb_inj {S S' : Sb (F X)} {T T' : Sb (F Y)} :
    F.prodSb S T = F.prodSb S' T' ↔ S = S' ∧ T = T' := by
  simp only [le_antisymm_iff, prodSb_le_prodSb]
  exact and_and_and_comm

theorem graphSb_inj {f g : Mor (F X) (F Y)} :
    F.graphSb f = F.graphSb g ↔ f = g :=
  ⟨fun h => F.graphSb_le_graphSb.mp h.le, congrArg F.graphSb⟩

theorem graphSb_inf (f : Mor (F X) (F Y)) :
    F.graphSb f ⊓ F.prodSb ⊥ ⊤ = ⊥ := by
  refine bot_unique fun v h => ?_
  rw [Sb.mem_inf, mem_graphSb, mem_prodSb, Sb.mem_bot] at h
  rw [Sb.mem_bot]
  exact F.pair_ext (by rw [h.2.1, Mor.map_zero]) (by rw [← h.1, h.2.1]; simp)

theorem graphSb_sup (f : Mor (F X) (F Y)) :
    F.graphSb f ⊔ F.prodSb ⊥ ⊤ = ⊤ := by
  apply top_unique
  intro v _
  let x := (F.map fst).act v
  let w := F.pair x (f x)
  exact ⟨w, (F.pair_mem_graphSb).mpr rfl, v - w, by simp [w, x], add_sub_cancel w v⟩

theorem of_total (S : Sb (F (bip X Y))) (h : ∀ x, ∃! y, F.pair x y ∈ S) :
    ∃ f : Mor (F X) (F Y), F.graphSb f = S := by
  let R := (desc (F.map inl) (F.map inr)).pull S
  have iff_pair (x : El (F X)) (y : El (F Y)) : bip.pair x y ∈ R ↔ F.pair x y ∈ S := by
    simp [R, pair]
  have hr : R.IsGraph := by simpa only [Sb.IsGraph, iff_pair]
  obtain ⟨f, hf⟩ := hr.exists_graph
  refine ⟨f, Sb.ext ((F.forall_pair _).mpr fun x y => ?_)⟩
  rw [← iff_pair, ← hf]
  simp

theorem of_complement (S : Sb (F (bip X Y)))
    (hd : S ⊓ F.prodSb ⊥ ⊤ = ⊥) (hu : S ⊔ F.prodSb ⊥ ⊤ = ⊤) :
    ∃ f : Mor (F X) (F Y), F.graphSb f = S := by
  refine F.of_total S fun x => ?_
  have : F.pair x 0 ∈ S ⊔ F.prodSb ⊥ ⊤ := hu.symm ▸ Sb.mem_top _
  obtain ⟨v, hv, w, hw, h⟩ := Sb.mem_sup.mp this
  rw [mem_prodSb, Sb.mem_bot] at hw
  have h' := congrArg (F.map fst).act h
  rw [Mor.map_add, hw.1, add_zero, fst_pair] at h'
  refine ⟨(F.map snd).act v, ?_, ?_⟩
  · simpa only [← h', pair_eta]
  · intro y hy
    have hdif : F.pair x y - v ∈ S ⊓ F.prodSb ⊥ ⊤ :=
      ⟨S.sub_mem hy hv, by simp [h']⟩
    rw [hd, Sb.mem_bot, sub_eq_zero] at hdif
    rw [← hdif, snd_pair]

end OAI.NumberTheory.Langlands.AF
