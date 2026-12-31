module

public import OAI.NumberTheory.Langlands.AG.Cup.Detailed
public import OAI.NumberTheory.Langlands.AG.ECy.Clip
import OAI.NumberTheory.Langlands.AG.Cup.Atom
import OAI.NumberTheory.Langlands.AG.Cup.NullLast
import OAI.NumberTheory.Langlands.AG.ECy.ClipPush

/-!
# Local positivity and vanishing on singleton clips
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

open GD
namespace Cup

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable [ChartDimAPI k] [ECyAPI k] [API k]
variable {O X : Space k} {G : GD O} {H : GD X} {f : X ⟶ O}
variable {d n : ℤ} {μ : Degree G d} {ls : List H.lineR} {z : ECy X n}
variable {x : X.Pt}

namespace Degree.Valid
open Atom ECy

section
omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] [ECyAPI k] [API k]

private lemma only (hx : Charted X) (hd : DimLE X n) (y : X.Pt) (hy : HasDim y n) :
    y ∈ Set.range (ptMap (inc x)) ↔ y ∈ ({x} : Set X.Pt) := by
  rw [inc, range_red, ← specializes_iff_mem_closure]
  have := hx.t0
  exact ⟨fun h => h.antisymm (top_min hd hy h) |>.symm.eq, by rintro rfl; rfl⟩

omit [ChartDimAPI k]

private lemma over (y : (obj x).Pt) : x ⤳ ptMap (inc x) y :=
  specializes_iff_mem_closure.mpr ((range_red _).le ⟨_,rfl⟩)

private lemma weak {L : H.lineR} (h : ∀ p, x ⤳ p → L ∈ H.weakAt p) :
    linePull (Atom.map H x) L ∈ (gd H x).weak :=
  mem_weak_iff.mpr fun y => weakAt_pull _ _ (h _ (over y))

private lemma weaks (h : ∀ L ∈ ls, ∀ p, x ⤳ p → L ∈ H.weakAt p) :
    ∀ L ∈ ls.map (linePull (Atom.map H x)), L ∈ (gd H x).weak := by
  intro L hL
  obtain ⟨L,hmem,rfl⟩ := List.mem_map.mp hL
  exact weak (h L hmem)
end

variable (h : μ.Valid)
include h


private lemma reduce (t : Ticket G d n H f ls) (hx : HasDim x n) (z : ECy X n) :
    Ticket G d n (gd H x) (inc x ≫ f) (ls.map (linePull (Atom.map H x))) ∧
    μ.cup.app H f ls (clip {x} z) =
      μ.cup.app (gd H x) (inc x ≫ f) (ls.map (linePull (Atom.map H x))) (part (inc x) z) := by
  have hy := Atom.charted t.charted x
  have hc := closed t.charted x
  have hd := Atom.dim t.charted t.dim x
  have hf := cart t.charted t.dim (t.toStage.fresh h.fresh) hx
  have st : Stage H (gd H x) (inc x) :=
    ⟨hy,.of_closedImm hy t.charted hc,_,hf⟩
  refine ⟨⟨st.comp t.toStage, hd, by rw [List.length_map, ← t.len],
    port_list_pull _ t.port⟩, ?_⟩
  rw [← clip_congr t.charted t.dim (only t.charted t.dim),
      clip_range t.charted hy hc t.dim]
  exact h.laws.push t.toStage t.dim hy hd st.proper _ hf t.port _

lemma clip_local (t : Ticket G d n H f ls) (hx : HasDim x n)
    (hp : ∀ L ∈ ls, ∀ p, x ⤳ p → L ∈ H.weakAt p)
    (hz : z.Effective) : 0 ≤ μ.cup.app H f ls (clip {x} z) := by
  obtain ⟨u,e⟩ := h.reduce t hx z
  rw [e]
  exact h.laws.nonneg u.toStage u.dim u.port (weaks hp)
    (hz.part t.charted u.charted (closed t.charted x) t.dim)

lemma clip_first [Detailed k] {L : H.lineR} (t : Ticket G d n H f (L :: ls))
    (hx : HasDim x n) (hL : L ∈ H.weakAt x)
    (hp : ∀ M ∈ ls, ∀ p, x ⤳ p → M ∈ H.weakAt p)
    (hz : z.Effective) : 0 ≤ μ.cup.app H f (L :: ls) (clip {x} z) := by
  obtain ⟨u,e⟩ := h.reduce t hx z
  rw [e]
  have hc := closed t.charted x
  refine h.first_pos u ?_ (weaks hp)
    (hz.part t.charted u.charted hc t.dim)
  intro y hy
  have ht := (u.charted.hasDim_immersion t.charted (ChartDimAPI.closed_immersion hc) y).mpr hy
  have : ptMap (inc x) y = x := (only t.charted t.dim _ ht).mp ⟨_,rfl⟩
  exact weakAt_pull _ _ (by rw [this]; exact hL)

lemma clip_null {L : H.lineR} (t : Ticket G d n H f (L :: ls))
    (hx : HasDim x n)
    (hp : ∀ p, x ⤳ p → L ∈ H.weakAt p) (hm : ∀ p, x ⤳ p → -L ∈ H.weakAt p) :
    μ.cup.app H f (L :: ls) (clip {x} z) = 0 := by
  obtain ⟨u,e⟩ := h.reduce t hx z
  rw [e]
  exact h.null_first u (weak hp) (by rw [← map_neg]; exact weak hm)


lemma clip_vanish {α : Type*} {xs : List α} {l : α → H.lineR} {s : α → Set X.Pt}
    (t : Ticket G d n H f (xs.map l ++ ls))
    (hx : HasDim x n)
    (hD : ∀ a ∈ xs, ∃ D : Stroke H, D.zeros ⊆ s a ∧ ∃ r : ℝ, l a = r • D.cl)
    (hs : ∀ p, x ⤳ p → ∃ a ∈ xs, p ∉ s a) :
    μ.cup.app H f (xs.map l ++ ls) (clip {x} z) = 0 := by
  obtain ⟨u,e⟩ := h.reduce t hx z
  rw [List.map_append,List.map_map] at u e
  rw [e]
  refine h.vanish (s := fun a => ptMap (inc x) ⁻¹' s a) u ?_
    (fun y => hs _ (over y)) _
  intro a ha
  obtain ⟨D,hD,r,hr⟩ := hD a ha
  exact ⟨D.pull (Atom.map H x), (D.zeros_pull _).le.trans (Set.preimage_mono hD),
    r, by rw [Function.comp_apply,D.cl_pull,hr,map_smul]⟩

end Degree.Valid
end Cup
end OAI.NumberTheory.Langlands.AG
