module

public import OAI.NumberTheory.EllipticRank.Star.CV
public import OAI.NumberTheory.EllipticRank.Star.Twist.Transfer
public import OAI.NumberTheory.EllipticRank.Star.Twist.Wire

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Twist
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I A D : Type} {C : Cut S} {L : Layout S X} {M : Layout S Y} {a b : S}

private theorem diag {p : I → A} (h : shared I A ℚ p ≠ 0) (i j : I) : p i = p j := by
  unfold shared at h
  split at h
  · rename_i e
    exact e i j
  exact (h rfl).elim

private def pairSignal (f : I → S) (cover : C.wall ⊆ Set.range f) (A : Type) :
    Signal C ((Layout.shared f A).prod (Layout.shared f A))
      (tmul (shared I A ℚ) (shared I A ℚ)) (A × A) where
  read _ hs z := (z.1 (cover hs).choose, z.2 (cover hs).choose)
  at_site _ hs _ _ h :=
    Prod.ext (h.1 _ (cover hs).choose_spec.symm) (h.2 _ (cover hs).choose_spec.symm)
  agree _ _ _ h :=
    Prod.ext (diag (left_ne_zero_of_mul h) _ _) (diag (right_ne_zero_of_mul h) _ _)
  bit z := by
    have g x : OAI.NumberTheory.RankCircuits.Modular.Small 0 (shared I A ℚ x) := by
      unfold shared
      split
      · exact OAI.NumberTheory.RankCircuits.Modular.Small.one
      · exact OAI.NumberTheory.RankCircuits.Modular.Small.zero
    exact (g z.1).mul (g z.2)

theorem match_cv [Fintype S] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    [Fintype I] [Nonempty I] [Fintype D]
    {t : X → ℚ} {u : Y → ℚ}
    (ha : a ∉ C.right) (hb : b ∉ C.left)
    (f : I → S) (cover : C.wall ⊆ Set.range f)
    (cmp : Comparison (L.prod (Layout.wire a b (D ⊕ D))) (tmul t (wire _ ℚ)) M u)
    (F : Fork C L) (G : Fork C M) (ht : F.Fixed t) (hu : G.Fixed u)
    (wt : ∀ x, Whole (t x)) (wu : ∀ y, Whole (u y)) (unit : ∃ y, u y = 1)
    (v : A → D → ℚ) (hv : ∀ i d, Whole (v i d)) :
    Comparison
      (L.prod ((cvLay f a A D).prod (cvLay f b A D)))
      (tmul t (tmul (cv I v) (cv I v)))
      (M.prod ((Layout.shared f A).prod (Layout.shared f A)))
      (tmul u (tmul (shared I A ℚ) (shared I A ℚ))) := by
  classical
  obtain ⟨P⟩ := wireStage (fun i : A × A => v i.1) (fun i => v i.2)
    ha hb (fun _ _ => hv _ _) (fun _ _ => hv _ _)
  have hw d : Whole (wire (D ⊕ D) ℚ d) := by
    unfold wire; split
    · exact Whole.one
    · exact Whole.zero
  let c : I → A := fun _ => Classical.ofNonempty
  let T := pairSignal f cover A
  let payload (i : A × A) := tmul t (tmul (v i.1) (v i.2))
  have g := transfer cmp (fun x => (wt _).mul (hw _)) wu unit
    (P.carry F t ht) (fun i y => (wt _).mul ((hv _ _).mul (hv _ _))) T
    ⟨(c,c), by simp [c,shared]⟩ G hu
  let : Nonempty S := ⟨C.root⟩
  refine Comparison.trans (Comparison.of_res ?_) g
  let r (p : X × (((I → A) × D) × ((I → A) × D))) :=
    ((p.1,p.2.1.2,p.2.2.2),p.2.1.1,p.2.2.1)
  have e : tmul t (tmul (cv I v) (cv I v)) = fun p => T.play payload (r p) := by
    funext p
    simp only [r,T,Signal.play,tag,payload,tmul_apply,Signal.msg,pairSignal,
      cv_eq _ _ (cover C.on_wall).choose]
    ring
  rw [e]
  exact Layout.res_pull (T.play payload) (f := r)
    (fun _ _ _ h => ⟨⟨h.1,h.2.1.2,h.2.2.2⟩,h.2.1.1,h.2.2.1⟩)

end Twist
end OAI.NumberTheory.EllipticRank.Star
