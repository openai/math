module

public import OAI.NumberTheory.BSD.C10.Stage.Power
public import OAI.NumberTheory.BSD.C10.Stage.Supply
public import OAI.NumberTheory.BSD.C10.Stage.Slot
import OAI.NumberTheory.BSD.Cat.NVol

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage Transport
open scoped Transport.External

/-- A saturated stage system. -/
structure XSystem (e : Engine) (Ω : Sample) where
  supply : Supply e
  Sel : Type
  [pre : Preorder Sel]
  [bot : OrderBot Sel]
  [directed : IsDirectedOrder Sel]
  stage : Sel → XStage .unit Ω
  amp : Sel → e.External
  amp_mem (i : Sel) : supply.Has (amp i)
  amp_vol (i : Sel) : (amp i).lim.vol = 1
  step {i j : Sel} : i ≤ j → (stage i).Emb (stage j)
  slot {i j : Sel} : i ≤ j → (amp i).Slot (amp j)
  step_refl (i : Sel) : step (le_refl i) = .refl _
  slot_refl (i : Sel) : slot (le_refl i) = .id _
  step_trans {i j k : Sel} (h : i ≤ j) (g : j ≤ k) :
    (step h).trans (step g) = step (h.trans g)
  slot_comp {i j k : Sel} (h : i ≤ j) (g : j ≤ k) :
    (slot g).comp (slot h) = slot (h.trans g)
  saturate (i : Sel) {t} (f : (stage i).Emb t) :
    ∃ (j : Sel) (h : i ≤ j) (g : t.Emb (stage j)), f.trans g = step h
  saturate_pow (i : Sel) (I : Idx) [Nonempty I]
      {t : XStage I (Ω.pow I)} (f : ((stage i).pow I).Emb t)
      (loc : t.A → I)
      (ht : t.Split (.pow I Ω) loc)
      (hf : ∀ a, loc (f.anc a) = Prod.fst a) :
    ∃ (j : Sel) (h : i ≤ j) (g : t.Emb ((stage j).pow I)),
      f.trans g = (step h).pow I
  amplify (i : Sel) (F : e.External) (hF : supply.Has F)
      (hv : F.lim.vol = 1) :
    ∃ (j : Sel) (h : i ≤ j) (p : (amp i ⊗ₓ F).Slot (amp j)),
      p.comp (.left _ _) = slot h

namespace XSystem

attribute [instance] pre bot directed
attribute [simp] amp_vol step_refl slot_refl step_trans slot_comp

variable {e : Engine} {Ω : Sample} (S : XSystem e Ω)

abbrev space (i : S.Sel) (I : Idx) :=
  (S.stage i).pow I

abbrev ampPow (i : S.Sel) (I : Idx) :=
  External.tensor (fun _ : I => S.amp i)

abbrev total (i : S.Sel) (I : Idx) (E : e.External) :=
  S.ampPow i I ⊗ₓ E

theorem ampPow_mem (i : S.Sel) (I : Idx) :
    S.supply.Has (S.ampPow i I) :=
  .tensor (fun _ => S.amp_mem i)

theorem total_mem (i : S.Sel) (I : Idx) {E : e.External}
    (h : S.supply.Has E) : S.supply.Has (S.total i I E) :=
  (S.ampPow_mem i I).tens h

@[simp] theorem ampPow_vol (i : S.Sel) (I : Idx) :
    (S.ampPow i I).lim.vol = 1 := by
  simp [ampPow]

@[simp] theorem total_vol (i : S.Sel) (I : Idx) (E : e.External) :
    (S.total i I E).lim.vol = E.lim.vol := by
  rw [total, External.tens_lim, TensorVol.vol_tens, ampPow_vol, one_mul]

/-- On words, the step between selections. -/
abbrev stepPow {i j : S.Sel} (h : i ≤ j) (I : Idx) :
    (S.space i I).Emb (S.space j I) :=
  (S.step h).pow I

@[simp] theorem stepPow_refl (i : S.Sel) (I : Idx) :
    S.stepPow (le_refl i) I = .refl _ := by
  rw [stepPow, S.step_refl, XStage.Emb.refl_pow]

@[simp] theorem stepPow_trans {i j k : S.Sel} (h : i ≤ j) (g : j ≤ k) (I : Idx) :
    (S.stepPow h I).trans (S.stepPow g I) = S.stepPow (h.trans g) I := by
  simp only [stepPow, XStage.Emb.pow_trans, S.step_trans]

theorem split_space (i : S.Sel) (I : Idx) :
    (S.space i I).Split (.pow I Ω) Prod.fst :=
  (S.stage i).split_pow I

theorem stepPow_fst {i j : S.Sel} (h : i ≤ j) (I : Idx) (a) :
    Prod.fst ((S.stepPow h I).anc a) = Prod.fst a := rfl

/-! ## Existence -/

/-- Existence of systems, starting anywhere. -/
class Existence : Prop where
  exists_system {e : Engine} {Ω : Sample}
      (s : Supply e) (hs : s.EssentiallySmall) (r : XStage .unit Ω) :
    ∃ S : XSystem e Ω, S.supply = s ∧ Nonempty (r.Emb (S.stage ⊥))

export Existence (exists_system)

theorem exists_with [Existence] [e.Coherent] (r : XStage .unit Ω)
    {J : Type} (gen : J → e.External) :
    ∃ S : XSystem e Ω,
      (∀ j, S.supply.Has (gen j)) ∧ Nonempty (r.Emb (S.stage ⊥)) := by
  obtain ⟨s, hs, hg⟩ := Supply.exists_supply gen
  obtain ⟨S, rfl, h⟩ := exists_system s hs r
  exact ⟨S, hg, h⟩

end XSystem
end OAI.NumberTheory.BSD.C10
