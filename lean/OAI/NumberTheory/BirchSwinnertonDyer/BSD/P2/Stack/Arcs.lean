module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Repair

/-!
# Passive-axis removal with all pins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat QSlot Grid P3 RefinesPole

variable {I J K : Type} [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J] [LinearOrder K]
variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
  [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
  [Abelian C] [Abelian D] [Abelian E] [Abelian A]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
  [HasColimitsOfShape (Cut ℝ) D] [HasExactColimitsOfShape (Cut ℝ) D]
  [HasColimitsOfShape (Cut ℝ) E] [HasExactColimitsOfShape (Cut ℝ) E]
variable {X : Sh I (Twist I P Seam) C} {Y : Sh J (Twist J P Seam) D} {Z : Sh K (Twist K P Seam) E}
variable {e : I ↪ K} {f : J ↪ K} {r : P}
variable {μ : BiAdd C D E} {S : Stack μ (Twist.joinMap r e f) X Y Z}
variable {Q : C ⥤ A} {R : E ⥤ A} [Q.Additive] [R.Additive]
variable {u v : Place ℚ}

lemma RectLinks.resolve (h : S.RectLinks Q R) (hx : Deck X) (hy : Deck Y) (hz : Deck Z)
    (ne : u ≠ v) (dis : Disjoint (Set.range e) (Set.range f))
    (cov : ∀ k, k ∈ Set.range e ∨ k ∈ Set.range f)
    {ps qs gs us vs} (p : Held u ps) (q : Held u qs) (g : Held v gs)
    (cp : us = gs.map (Twist.extCut f) ++ ps.map (Twist.extCut e))
    (cq : vs = gs.map (Twist.extCut f) ++ qs.map (Twist.extCut e))
    (a : Restr X ps qs) (b : Restr Z us vs) (x) :
    S.Links Q R a b (le_refl (Twist.restrict x e)) (le_refl x) := by
  subst us vs
  have z := h a b (hx.regular p) (hx.regular q) (hy.regular g)
    (hz.regular_pair p g dis) (hz.regular_pair q g dis) rfl rfl
    (le_refl (x.restrict e)) (hy.concentrated g (x.restrict f))
  have E := (Twist.restrict_joinMap₁ r dis (x.restrict e) (x.restrict f)).symm
  have F := (Twist.restrict_joinMap₂ r dis (x.restrict e) (x.restrict f)).symm
  obtain ⟨w,l,k,e1,e2⟩ := Twist.common_upper_restrict dis E F
  refine (z.slide (wz := le_refl w) k k ?_ ?_).back (.refl _ _) (.refl _ _) l l ?_
  all_goals rw [along_self]

  · have := hz.iso_slide p g ne cov (e1.trans E) (e2.trans F) (homOfLE k)
    infer_instance
  · have := hz.iso_slide q g ne cov (e1.trans E) (e2.trans F) (homOfLE k)
    infer_instance
  · have := hz.iso_slide q g ne cov e1 e2 (homOfLE l)
    infer_instance

open Sounder

lemma unpeg {J K : Type} [Finite J] [Finite K] [LinearOrder J] [LinearOrder K]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {v : Place ℚ}
    (f : J ↪ K) {ws gs} (p : List.Forall₂ (Peg (P := P) v) ws gs)
    (mem : ∀ k ∈ ws, k ∈ Set.range f) :
    ∃ ts bs, List.Forall₂ (Mark v) ts bs ∧ ws = ts.map f ∧ gs = bs.map (Twist.extCut f) := by
  induction p with
  | nil => exact ⟨[],[],.nil,rfl,rfl⟩
  | @cons k x ws gs peg _ ih =>
    obtain ⟨ts,bs,m,rfl,rfl⟩ := ih (fun _ h => mem _ (List.mem_cons_of_mem _ h))
    obtain ⟨j,rfl⟩ := mem k (by simp)
    obtain ⟨w,rfl⟩ := peg
    exact ⟨_,_,.cons (Mark.pin v j w) m,rfl,by simp⟩

lemma unpeg_other {I K : Type} [Finite I] [Finite K] [LinearOrder I] [LinearOrder K]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {v : Place ℚ}
    [Subsingleton I] (e : I ↪ K) (i : I) {ws gs}
    (p : List.Forall₂ (Peg (P := P) v) ws gs) (n : (ws++[e i]).Nodup)
    (full : ∀ k, k ∈ ws++[e i]) :
    ∃ bs, Held v bs ∧ gs = bs.map (Twist.extCut (other e)) := by
  obtain ⟨n,-,d⟩ := List.nodup_append.mp n
  obtain ⟨ts,bs,m,rfl,rfl⟩ := unpeg (other e) p (fun k h => (cover_other e k).resolve_left (by
    rintro ⟨i',rfl⟩
    exact d _ h _ (by simp [Subsingleton.elim i' i]) rfl))
  refine ⟨bs, ⟨ts,⟨0,n.of_map _,m.imp (fun _ _ => ArrowOK.mark)⟩, ?_⟩,rfl⟩
  intro j
  rcases List.mem_append.mp (full (other e j)) with w | w
  · obtain ⟨j',m',e'⟩ := List.mem_map.mp w
    exact (other e).injective e' ▸ m'
  · exact False.elim (j.2 ⟨i, (List.mem_singleton.mp w).symm⟩)

open TowerEnd

variable (Q) in
def Bounces {ps qs ts} (a : TowerEnd X ts)
    (lx : Live X ts ps) (p : Restr X ps qs) (t) :=
  ∀ {N : A} (x : N ⟶ _), x ≫ End.coeHom (probe Q ps lx t a) = 0 →
    x ≫ Q.map ((Γmap (res _ _ _ p)).app t) = 0

lemma Links.bounces
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
    {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
    [Abelian C] [Abelian D] [Abelian E] [Abelian A]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    [HasColimitsOfShape (Cut ℝ) D] [HasExactColimitsOfShape (Cut ℝ) D]
    [HasColimitsOfShape (Cut ℝ) E] [HasExactColimitsOfShape (Cut ℝ) E]
    {X : Sh I (Twist I P Seam) C} {Y : Sh J (Twist J P Seam) D} {Z : Sh K (Twist K P Seam) E}
    {e : I ↪ K} {f : J ↪ K} {r : P}
    {μ : BiAdd C D E} {S : Stack μ (Twist.joinMap r e f) X Y Z}
    {Q : C ⥤ A} {R : E ⥤ A} [Q.Additive] [R.Additive]
    {ps qs as' us vs bs}
    {p : Restr X ps qs} {q : Restr Z us vs} {t z}
    (h : S.Links Q R p q (le_refl t) (le_refl z))
    {a : TowerEnd X as'} {b : TowerEnd Z bs} {lx lz}
    (ra : Regular X as') (rb : Regular Z bs)
    (cut : bs = as'.map (Twist.extCut e))
    (rel : ∀ {u} (hc : Concentrated Y u), (S.right hc).TowerRel a b)
    (ok : Bounces Q a lx p t) : Bounces R b lz q z := by
  intro N x hx
  obtain ⟨n,f,g,m,-,c,j⟩ := h
  refine j _ (fun i => ?_)
  rw [← along_refl,Category.assoc,c, ←Category.assoc,along_refl]
  exact ok _ (by rw [Category.assoc, ← m i ra rb cut rel lx lz, ←Category.assoc, hx,zero_comp])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
