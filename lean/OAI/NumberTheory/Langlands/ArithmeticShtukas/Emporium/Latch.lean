module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.AcToCategory
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! One-cube exactness. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open _root_.CategoryTheory Cube
open scoped Ac

namespace Once

public lemma low : level (⊥ : Vtx 1) = 0 := by simp [level]
public lemma high : level (⊤ : Vtx 1) = 1 := by simp [level]

public lemma either (v : Vtx 1) : v = ⊥ ∨ v = ⊤ := by
  cases h : v 0
  · left
    funext i
    rw [Subsingleton.elim i 0]; exact h
  · right
    funext i
    rw [Subsingleton.elim i 0]; exact h

lemma toEdge : Edge (⊥ : Vtx 1) ⊤ :=
  ⟨bot_le, by simp [codim]⟩

lemma one_sign : sign (⊥ : Vtx 1) ⊤ = 1 := by simp [sign,codim,parity]

variable {C : Ac}

lemma single {I : Type} [Finite I] [Subsingleton I] (X : I → C) (i : I) :
    bipro.proj X i ≫ₐ bipro.incl X i = aid _ := by
  apply bipro.ext_out
  intro j
  rw [Subsingleton.elim j i]; simp

lemma same (k) : Subsingleton (Layer 1 k) := by
  constructor
  rintro ⟨x,h⟩ ⟨y,h'⟩
  rcases either x with rfl | rfl <;> rcases either y with rfl | rfl <;> first
  | rfl
  | exfalso
    have l := low
    have u := high
    omega

variable [Abel C] (X : Vtx 1 → C) (e : ∀ s t, Edge s t → Mor (X s) (X t))

lemma exact_one (h : ∀ k,
    demand X e (fun _ => ⊤) (fun _ => ⊥) k ≤ supply X e (fun _ => ⊤) (fun _ => ⊥) k) :
    IsIso (e _ _ toEdge).cat := by
  have vz : diff X e 1 = 0 := by
    apply bipro.ext_in
    rintro ⟨x,hx⟩
    rcases either x with rfl|rfl <;> simp [low,high] at hx
  have m := h 0
  have n := h 1
  simp [demand,supply,layerCut,vz] at m n

  have d : (diff X e 0).IsIso :=
    Mor.isIso_iff.mpr ⟨Mor.monic_iff_ker.mpr m, Mor.epic_iff_range.mpr n⟩
  have := same 0
  have := same 1
  have di : (bipro.entry (diff X e 0) ⟨_,high⟩ ⟨_,low⟩).IsIso :=
    Mor.IsIso.seq ⟨_,bipro.incl_proj ..,single ..⟩ (d.seq ⟨_,single ..,bipro.incl_proj ..⟩)
  rw [entry_diff] at di
  change (inc (⊥ : Vtx 1) ⊤ (e _ _)).IsIso at di
  rw [inc_edge toEdge,one_sign,one_smul] at di
  exact ⟨di⟩

end Once

open LatticeModifications PIT

public lemma unlatch {I D : Type} {M : Machine I} {r : Reader M D}
    {X : Board M D 1} (h : r.Exact X) :
    IsIso (r.map (X.obj ⊥) (X.obj ⊤) (X.map bot_le)).cat :=
  Once.exact_one (fun v => r.obj (X.obj v))
    (fun _ _ e => r.map _ _ (X.map e.le)) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
