module

public import OAI.NumberTheory.Langlands.AF.AFGraph
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AbelShear
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Calculations on sum-wires

Product and graph subobjects. We also use `F.graphOver f U` for the graph restricted
to a subobject U of the source.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {C D : Ac} [Abel D] (F : AF C D) {X Y : C}

theorem prodSb_mono {U U' : Sb (F X)} {V V' : Sb (F Y)} (h : U ≤ U') (k : V ≤ V') :
    F.prodSb U V ≤ F.prodSb U' V' :=
  F.prodSb_le_prodSb.mpr ⟨h, k⟩

theorem pair_mem_prodSb {U : Sb (F X)} {V : Sb (F Y)} {x y} :
    F.pair x y ∈ F.prodSb U V ↔ x ∈ U ∧ y ∈ V := by simp

theorem prodSb_eq (U : Sb (F X)) (V : Sb (F Y)) :
    F.prodSb U V = (F.bipIso X Y).inv.push (U.prod V) := by
  rw [← IsoA.pull_eq_push]
  ext
  rw [mem_prodSb, Mor.mem_pull, Sb.mem_prod, ← Mor.seq_apply, ← Mor.seq_apply _ snd]
  simp

theorem graphSb_eq (f : Mor (F X) (F Y)) :
    F.graphSb f = (F.bipIso X Y).inv.push f.graph := by
  rw [← IsoA.pull_eq_push]
  ext
  rw [mem_graphSb, Mor.mem_pull, Mor.mem_graph,
    ← Mor.seq_apply _ fst, ← Mor.seq_apply _ snd]
  simp

theorem pair_zero_right (Y : C) (x : El (F X)) :
    F.pair x (0 : El (F Y)) = F.map inl x := by simp [pair]

theorem pair_zero_left (X : C) (y : El (F Y)) :
    F.pair (0 : El (F X)) y = F.map inr y := by simp [pair]

theorem prodSb_eq_sup (U : Sb (F X)) (V : Sb (F Y)) :
    F.prodSb U V = (F.map inl).push U ⊔ (F.map inr).push V := by
  apply le_antisymm
  · intro z h
    exact ⟨_, ⟨_, h.1, rfl⟩, _, ⟨_, h.2, rfl⟩, F.pair_eta z⟩
  · refine sup_le (Mor.push_le_iff.mpr ?_) (Mor.push_le_iff.mpr ?_)
    · intro x h
      rw [Mor.mem_pull, ← pair_zero_right, pair_mem_prodSb]
      exact ⟨h, V.zero_mem⟩
    · intro y h
      rw [Mor.mem_pull, ← pair_zero_left, pair_mem_prodSb]
      exact ⟨U.zero_mem, h⟩

theorem push_inl (Y : C) (U : Sb (F X)) :
    (F.map inl).push U = F.prodSb U (⊥ : Sb (F Y)) := by
  simp [prodSb_eq_sup]

theorem push_inr (X : C) (V : Sb (F Y)) :
    (F.map inr).push V = F.prodSb (⊥ : Sb (F X)) V := by
  simp [prodSb_eq_sup]

theorem pull_fst (Y : C) (U : Sb (F X)) :
    (F.map fst).pull U = F.prodSb U (⊤ : Sb (F Y)) := by
  simp [prodSb]

theorem pull_snd (X : C) (V : Sb (F Y)) :
    (F.map snd).pull V = F.prodSb (⊤ : Sb (F X)) V := by
  simp [prodSb]

@[simp]
theorem prodSb_bot (X Y : C) :
    F.prodSb (⊥ : Sb (F X)) (⊥ : Sb (F Y)) = ⊥ := by simp [prodSb_eq_sup]

@[simp]
theorem prodSb_top (X Y : C) :
    F.prodSb (⊤ : Sb (F X)) (⊤ : Sb (F Y)) = ⊤ := by simp [prodSb]

theorem prodSb_sup (U U' : Sb (F X)) (V V' : Sb (F Y)) :
    F.prodSb (U ⊔ U') (V ⊔ V') = F.prodSb U V ⊔ F.prodSb U' V' := by
  simp only [prodSb_eq_sup, Mor.push_sup]
  exact sup_sup_sup_comm ..

theorem prodSb_inf (U U' : Sb (F X)) (V V' : Sb (F Y)) :
    F.prodSb (U ⊓ U') (V ⊓ V') = F.prodSb U V ⊓ F.prodSb U' V' := by
  simp only [prodSb, Mor.pull_inf]
  exact inf_inf_inf_comm ..

@[simp]
theorem fst_push_prodSb (U : Sb (F X)) (V : Sb (F Y)) :
    (F.map fst).push (F.prodSb U V) = U := by
  simp [prodSb_eq_sup, Mor.push_sup, ← Mor.seq_push, ← F.map_seq]

@[simp]
theorem snd_push_prodSb (U : Sb (F X)) (V : Sb (F Y)) :
    (F.map snd).push (F.prodSb U V) = V := by
  simp [prodSb_eq_sup, Mor.push_sup, ← Mor.seq_push, ← F.map_seq]

@[simp]
theorem inl_pull_prodSb (U : Sb (F X)) (V : Sb (F Y)) :
    (F.map inl).pull (F.prodSb U V) = U := by
  simp [prodSb, Mor.pull_inf, ← Mor.seq_pull, ← F.map_seq]

@[simp]
theorem inr_pull_prodSb (U : Sb (F X)) (V : Sb (F Y)) :
    (F.map inr).pull (F.prodSb U V) = V := by
  simp [prodSb, Mor.pull_inf, ← Mor.seq_pull, ← F.map_seq]

/-- Graph restricted to a subobject. -/
def graphOver (f : Mor (F X) (F Y)) (U : Sb (F X)) : Sb (F (bip X Y)) :=
  (F.map fst).pull U ⊓ F.graphSb f

@[simp]
theorem mem_graphOver {f : Mor (F X) (F Y)} {U : Sb (F X)} {v} :
    v ∈ F.graphOver f U ↔ F.map fst v ∈ U ∧ f (F.map fst v) = F.map snd v :=
  Iff.rfl

theorem pair_mem_graphOver {f : Mor (F X) (F Y)} {U : Sb (F X)} {x y} :
    F.pair x y ∈ F.graphOver f U ↔ x ∈ U ∧ f x = y := by simp

@[simp]
theorem graphOver_top (f : Mor (F X) (F Y)) :
    F.graphOver f ⊤ = F.graphSb f := by simp [graphOver]

theorem graphOver_mono (f : Mor (F X) (F Y)) : Monotone (F.graphOver f) :=
  fun _ _ h => inf_le_inf ((F.map fst).pull_mono h) le_rfl

@[simp]
theorem fst_push_graphOver (f : Mor (F X) (F Y)) (U : Sb (F X)) :
    (F.map fst).push (F.graphOver f U) = U := by
  apply le_antisymm
  · exact Mor.push_le_iff.mpr inf_le_left
  · intro x hx
    exact ⟨F.pair x (f x), by simp [hx], F.fst_pair ..⟩

@[simp]
theorem snd_push_graphOver (f : Mor (F X) (F Y)) (U : Sb (F X)) :
    (F.map snd).push (F.graphOver f U) = f.push U := by
  apply le_antisymm
  · rintro _ ⟨v, ⟨hx, he⟩, rfl⟩
    exact ⟨_, hx, he⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨F.pair x (f x), by simp [hx], F.snd_pair ..⟩

theorem graphOver_inf_prodSb (f : Mor (F X) (F Y))
    (U : Sb (F X)) (V : Sb (F Y)) :
    F.graphOver f U ⊓ F.prodSb ⊤ V = F.graphOver f (U ⊓ f.pull V) := by
  rw [← pull_snd]
  ext
  rw [Sb.mem_inf, mem_graphOver, Mor.mem_pull, mem_graphOver, Sb.mem_inf, Mor.mem_pull]
  constructor
  · rintro ⟨⟨hx, e⟩, hy⟩
    exact ⟨⟨hx, e.symm ▸ hy⟩, e⟩
  · rintro ⟨⟨hx, hy⟩, e⟩
    exact ⟨⟨hx, e⟩, e ▸ hy⟩

theorem graphOver_sup_prodSb (f : Mor (F X) (F Y))
    (U : Sb (F X)) (V : Sb (F Y)) :
    F.graphOver f U ⊔ F.prodSb ⊤ V = F.prodSb ⊤ (f.push U ⊔ V) := by
  rw [← pull_snd, ← Mor.pull_sup_push, snd_push_graphOver, pull_snd]

theorem graphOver_inf_vertical (f : Mor (F X) (F Y)) (U : Sb (F X)) :
    F.graphOver f U ⊓ F.prodSb ⊥ ⊤ = ⊥ :=
  bot_unique ((inf_le_inf (show F.graphOver f U ≤ F.graphSb f from inf_le_right)
    le_rfl).trans_eq (F.graphSb_inf f))

theorem graphOver_sup_vertical (f : Mor (F X) (F Y)) (U : Sb (F X)) :
    F.graphOver f U ⊔ F.prodSb ⊥ ⊤ = F.prodSb U ⊤ := by
  rw [← pull_fst, ← Mor.pull_sup_push, fst_push_graphOver, sup_bot_eq, pull_fst]

@[simp]
theorem graphOver_bot (f : Mor (F X) (F Y)) : F.graphOver f ⊥ = ⊥ := by
  rw [graphOver, pull_fst, inf_comm, graphSb_inf]

theorem graphOver_map (f : Mor X Y) (U : Sb (F X)) :
    F.graphOver (F.map f) U = (F.map (lift (aid X) f)).push U := by
  apply le_antisymm
  · intro v h
    rw [mem_graphOver] at h
    exact ⟨_, h.1, by rw [map_lift_apply, map_aid, Mor.aid_apply, h.2, pair_eta]⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp [map_lift_apply, hx]

theorem push_shear (f : Mor X Y) (U : Sb (F X)) :
    (F.map (shear f).hom).push (F.prodSb U ⊥) = F.graphOver (F.map f) U := by
  have he : inl ≫ₐ (shear f).hom = lift (aid X) f := by simp [lift]
  rw [← push_inl, ← Mor.seq_push, ← F.map_seq, he, graphOver_map]

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length D G)

@[simp]
theorem len_prodSb (U : Sb (F X)) (V : Sb (F Y)) :
    ℓ.sb (F.prodSb U V) = ℓ.sb U + ℓ.sb V := by
  rw [prodSb_eq, ℓ.sb_push_monic (F.bipIso X Y).inv_monic, ℓ.sb_prod]

@[simp]
theorem len_graphOver (f : Mor (F X) (F Y)) (U : Sb (F X)) :
    ℓ.sb (F.graphOver f U) = ℓ.sb U := by
  rw [← ℓ.sb_push_add (F.map fst), fst_push_graphOver, ← Mor.pull_bot, pull_fst,
    graphOver_inf_vertical, ℓ.sb_bot, add_zero]

@[simp]
theorem len_graphSb (f : Mor (F X) (F Y)) : ℓ.sb (F.graphSb f) = ℓ (F X) := by
  rw [← graphOver_top, len_graphOver, ℓ.sb_top]

end OAI.NumberTheory.Langlands.AF
