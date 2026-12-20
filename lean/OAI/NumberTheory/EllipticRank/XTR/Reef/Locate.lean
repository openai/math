module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Drag
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Reset

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

open Grid

theorem Dock.locate {s} (h : Dock f X m s)
    {U K : NSA.Obj.{0}} [locTier.Small U] (w : Grid U K A Reed Reed)
    (l : Menu U) (p : ∀ g, g ∈ l → push w g ∈ f)
    (off : ∀ a, Off s (block w a)) (c : ∀ a, HFinset.card (block w a) = HFinset.card a) :
    Located ledgerD locPrice locTier LocStep V l (drag w (reset X)) := by
  have lx : Legal X := h.surf.legal
  have lr : Legal (reset X) := by legal
  have z : drag w (reset X) ∅ = fun _ => 0 := by funext; simp [drag]
  have rd : Reads (reset X) := by
    intro a x y t; unfold reset; split
    · rfl
    exact h.surf.reads a x y t
  refine ⟨h.surf.mass,h.large,by legal,drag_reads w rd,by rw [z]; intros; rfl,
    ?_,?_,?_,?_,?_,?_⟩
  · intro a g v ok
    apply gate_of_focus (drag_reads w rd) ok
    intro u
    rw [drag_gate w rd lr]
    obtain ⟨v₁,v₂⟩ := push_focus w u
    exact h.gate _ _ (p g v) ⟨v₁,.inr v₂⟩
  · intro a q
    change Small _ _ (d2 (drag w _ a) _)
    rw [drag_perm w rd lr]
    exact h.perm _ _
  · intro a b v d r
    let y := drag w (reset X)
    rw [show ravg (fun x => (y a x).quadGap (y b x) (y v x) (y d x)) =
      gap (y a) (y b) (y v) (y d) by unfold gap d2; focus_sum; intro; rfl,
      drag_gap w rd lr]
    exact h.smooth _ _ _ _ ⟨rect w r,off _,off _,off _,off _⟩
  · intro i
    obtain ⟨j,e⟩ : ∃ j : A, block w {i} = {j} := by
      have u := c {i}
      standardize with u
      exact Finset.card_eq_one.mp (u.trans (by simp))
    change ¬ Small _ _ (d2 (drag w (reset X) {i}) (fun _ => 0))
    rw [← z,drag_d w rd lr,e,empty]
    exact h.active _
  · intro a
    change (d2 (drag w (reset X) a) (fun _ => 0) / V.dim).val ^ 2 ≼ₐ[locPrice.v] _
    rw [← z,drag_d w rd lr,empty,← c a]
    exact h.growth _
  · intro a _ _ u v
    change Small _ _ (ex (drag w (reset X) a) (fun _ => 0) _)
    rw [← z,drag_ex w rd lr]
    exact h.tail _ u (by rw [c]; exact v)
