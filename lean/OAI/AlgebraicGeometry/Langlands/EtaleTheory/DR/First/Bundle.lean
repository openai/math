module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Evaluate
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Kun
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Projective bundle theorem on filtered complexes -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.First

open CategoryTheory NumberTheory.Langlands.AG Space HTheory MVI Axis

variable {K : Type} [Field K] {d : ℕ} {X Y : Over (spec K)} (f : X ⟶ Y)

def OK (a : (δ K d).Hom (total X)) {U} (i : U ⟶ Y) : Prop :=
  ∀ ⦃V⦄ (j : V ⟶ X) (g : V ⟶ U), IsPullback j.left g.left f.left i.left →
    (evaluate g ((move j).comp a)).desc.Good

variable (a : (δ K d).Hom (total X))

lemma stable [Entree] : Stable (@OK K _ d X Y f a) := by
  intro V A B C i s t u v h _ _ _ _ _ R S T W j g sq
  obtain ⟨A',B',C',s',t',u',v',p,q,r,b,P,Q,D⟩ := h.base_over g
  have step {A A'} (z : A ⟶ V) (z' : A' ⟶ W) (g' : A' ⟶ A)
      (h' : OK f a (z ≫ i)) (sq' : IsPullback g'.left z'.left z.left g.left) :
      (evaluate g' ((move z').comp ((move j).comp a))).desc.Good := by
    have m : (move z').comp ((move j).comp a) = (move (z' ≫ j)).comp a := by
      rw [← move_comp]; rfl
    rw [m]
    exact h' (z' ≫ j) g' (sq'.flip.paste_horiz sq)
  refine ((mv h).tensor (δ K d)).good (mv b)
    (evaluate_natural g p s' s (Over.OverMorphism.ext P.w.symm) _)
    (evaluate_natural g q t' t (Over.OverMorphism.ext Q.w.symm) _)
    (evaluate_natural p r u' u (Over.OverMorphism.ext D.w.symm) _)
    (step s s' p R P) (step t t' q S Q) ?_
  rw [← Category.assoc] at T
  have z := step (u ≫ s) (u' ≫ s') r T (D.paste_vert P)
  rw [← move_comp] at z
  exact z

lemma trivialization {L : Pic X.left} (hpb : IsPB d f L) (y : Y.left.Pt) :
    ∃ s : Set Y.left.Pt, IsOpen s ∧ y ∈ s ∧
      ∀ ⦃U V⦄ (i : U ⟶ Y) (j : V ⟶ X) (g : V ⟶ U),
      Set.range (ptMap i.left) ⊆ s → IsPullback j.left g.left f.left i.left →
      ∃ q : V ⟶ proj K d, IsPullback g.left q.left U.hom (proj K d).hom ∧
        Pic.pull j.left L = Pic.pull q.left (projO K d) := by
  obtain ⟨_,_,j₀,g₀,i₀,q₀,h,m,F,P,l⟩ := hpb y
  refine ⟨_,h.pt.isOpen_range,m,?_⟩
  intro U V i j g sub sq
  obtain ⟨v,w⟩ := h.exists_lift _ sub
  have e : j.left ≫ f.left = (g.left ≫ v) ≫ i₀ := by rw [Category.assoc,w,sq.w]
  let u := F.lift _ _ e
  have J : u ≫ j₀ = j.left := F.lift_fst ..
  have G : u ≫ g₀ = g.left ≫ v := F.lift_snd ..
  have B : IsPullback u g.left g₀ v :=
    IsPullback.of_right (by rwa [J,w]) G F
  have C := B.paste_horiz P
  rw [← Category.assoc v,w,Over.w] at C
  refine ⟨Over.homMk (u ≫ q₀) (C.w.trans (Over.w g)),C.flip,?_⟩
  change _ = Pic.pull (u ≫ q₀) _
  rw [← J,Pic.pull_comp,Pic.pull_comp,l]

variable [Entree]

public theorem Proj.pb [QcSepScheme (proj K d).left] [QcSepScheme Y.left]
    [IsScheme X.left]
    {F : First K} (h : F.Proj) (hd : 0 < d) {L : Pic X.left}
    (hpb : IsPB d f L) (l : F.Labels L a) : (evaluate f a).desc.Good := by
  have o : OK f a (𝟙 Y) := by
    refine induction _ (stable f a) ?_ ?_
    · intro _ _ _ _ e _ _ g _
      exact evaluate_empty g _ e
    intro y
    obtain ⟨s,k,m,v⟩ := trivialization f hpb y
    refine ⟨s,k,m,?_⟩
    intro U i hi ha sub V j g sq
    obtain ⟨q,c,w⟩ := v i j g sub sq
    have := (hi.base sq.flip).representable.scheme
    have z := l.move j
    rw [w] at z
    obtain ⟨b,r⟩ := F.labels (projO K d) d
    have := ha.qcSepScheme
    exact evaluate_replace g (r.move q) z (evaluate_prod g q b (h.good hd r) (exterior_qi g q c))
  have sq : IsPullback (𝟙 X.left) f.left f.left (𝟙 Y.left) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have z := o (𝟙 X) f sq
  rw [move_id] at z
  exact z

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.First
