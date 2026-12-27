module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sliced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardSelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rule

/-!
# Shape of rule pairs and spectator-regularity
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

namespace Twist
omit [IsOrderedAddMonoid P] [Apart P] [IsOrderedAddMonoid S] [Apart S] [Nulls S]

variable {E : Cut S → Prop} {i j k : I} {s t : Cut S}

private lemma edge_arrow {r : I → ℕ} (h : r j < r i) (hs : E s) :
    ArrowOK MarkPred (EdgePred E) r i (seamCut (P := P) i j s) :=
  .edge j h ⟨_,hs,rfl⟩

private lemma back_arrow {r : I → ℕ} (h : r i < r j) (hs : E (revCut s)) :
    ArrowOK MarkPred (EdgePred E) r j (seamCut (P := P) i j s) :=
  .edge i h ⟨_,hs,(seamCut_rev ..).symm⟩

/-- Two-edge path rooted at the center. -/
lemma EdgeRooted.center (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hs : E (revCut s)) (ht : E (revCut t)) :
    EdgeRooted (P := P) E [seamCut i j s,seamCut i k t] [j,k] := by
  classical
  refine ⟨fun x => if i = x then 0 else 1,
    .cons (back_arrow (by simp [ij]) hs) (by simp [jk])
      (.cons (back_arrow (by simp [ik]) ht) (by simp) .nil)⟩
lemma EdgeRooted.first (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hs : E s) (ht : E (revCut t)) :
    EdgeRooted (P := P) E [seamCut i j s,seamCut i k t] [i,k] := by
  classical
  refine ⟨fun x => if i = x then 1 else if j = x then 0 else 2,
    .cons (edge_arrow (by simp [ij]) hs) (by simp [ik])
      (.cons (back_arrow (by simp [ik,jk]) ht) (by simp) .nil)⟩

lemma EdgeRooted.second (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hs : E (revCut s)) (ht : E t) :
    EdgeRooted (P := P) E [seamCut i j s,seamCut i k t] [j,i] := by
  classical
  refine ⟨fun x => if i = x then 1 else if j = x then 2 else 0,
    .cons (back_arrow (by simp [ij]) hs) (by simp [ij.symm])
      (.cons (edge_arrow (by simp [ik,jk]) ht) (by simp) .nil)⟩

lemma EdgeRooted.unary {ps : List (Cut (Twist I P S))} {vs}
    (f : EdgeRooted E ps vs) (h : i ∉ vs) (p : Cut P) :
    EdgeRooted E (unaryCut i p :: ps) (i :: vs) :=
  let ⟨_,f⟩ := f
  ⟨_,.cons (.mark ⟨p,rfl⟩) h f⟩

lemma EdgeForest.path_mark (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hs : E s) (ht : E t) (hs' : E (revCut s)) (ht' : E (revCut t)) (m : I) (p : Cut P) :
    EdgeForest E [unaryCut m p,seamCut i j s, seamCut i k t] := by
  by_cases mj : m = j
  · subst m
    exact ((EdgeRooted.first ij ik jk hs ht').unary (by simp [ij.symm,jk]) p).forest
  by_cases mk : m = k
  · subst m
    exact ((EdgeRooted.second ij ik jk hs' ht).unary (by simp [ik.symm,jk.symm]) p).forest
  exact ((EdgeRooted.center ij ik jk hs' ht').unary (by simp [mj,mk]) p).forest

end Twist

variable [Edges S] [GuardSite P S]
variable {a b g : Cut (Twist I P S)}

lemma CompactRule.contact {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [Edges S] [GuardSite P S]
    {a b g : Cut (Twist I P S)}
    (t : CompactRule a b g)
    (sep : ∀ s t : Cut S, edge s.val → edge t.val → apart s.val t.val →
      Separated s.val t.val) : Contact a b := by
  cases t with
  | costPin n => exact .seam n _ _
  | side n => exact .seam n _ _
  | covers n => exact .unary n _ _
  | costEdges n hs ht h => exact .separated n (sep _ _ hs ht h)

variable (P S) in
/-- Enough edges and guards for forest moves and rule-pair classification. -/
class ForestSite : Prop where
  rev_edge {s : S} : edge s → edge (rev s)
  costs {s t : Cut S} : edge s.val → edge t.val → apart s.val t.val →
    ∃ p : Cut P, costEdges s.val t.val p.val
  pays (s : Cut S) (h : edge s.val) (w : Cut W) :
    ∃ p q g h : Cut P,
      costPin s.val p.val g.val ∧ costPin s.val q.val h.val ∧ apart g.val h.val ∧
      w.val ≤ mass p.val ∧ w.val ≤ mass q.val

variable [ForestSite P S]

lemma Pays.of_site {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    [Edges S] [GuardSite P S] [ForestSite P S] :
    Pays (I := I) (P := P) CompactRule (fun s : Cut S => edge s.val) := by
  intro i j n s hs w
  obtain ⟨_,_,_,_,a,b,r⟩ := ForestSite.pays (P := P) s hs w
  exact ⟨_,_,_,_,.costPin n hs a,.costPin n hs b,r⟩

variable [Triangles S]

lemma Pays.edgeFrame :
    Pays (I := I) (P := P) FrameRule (fun s : Cut S => edge s.val) :=
  Pays.of_site.mono (fun _ _ _ => CompactRule.frame) (fun _ => id)

variable {C : Type*} [Category* C] [Abelian C]
variable {lo hi : I → W} {R : ChDiagram (Twist I P S) C}

variable [IsOrderedAddMonoid W]

omit [ForestSite P S] in
lemma IsFrame.compact (h : IsFrame lo hi FrameRule R) : IsFrame lo hi CompactRule R :=
  h.weaken_rules (fun _ _ _ => CompactRule.frame)

namespace IsFrame

variable [IsDirectedOrder W] [Finite I] [SeamSite S] [PoleSite P]

lemma frame_rule_pair (h : IsFrame lo hi CompactRule R) (t : FrameRule a b g) :
    Expected R [a,b] := by
  cases t with
  | costPin n => exact h.contact (.seam n _ _)
  | side n => exact h.contact (.seam n _ _)
  | covers n => exact h.contact (.unary n _ _)
  | costEdges n hs ht x y => exact h.pair (.costEdges n hs ht x y)
  | triangle ij ik jk hs ht =>
    exact h.forest .of_site (Twist.EdgeRooted.center ij ik jk
      (ForestSite.rev_edge P W hs) (ForestSite.rev_edge P W ht)).forest

lemma of_compact (h : IsFrame lo hi CompactRule R)
    (hg : ∀ ⦃a b g⦄, FrameRule a b g → IsGuard R [a,b] g) :
    IsFrame lo hi FrameRule R where
  toInertia := h.toInertia
  cr := h.cr
  single := h.single
  contact := h.contact
  pair t := h.frame_rule_pair t
  guard t := hg t

omit [Edges S] [GuardSite P S] [Triangles S] [ForestSite P S] in
lemma spectator_cases {G : Rules (Twist I P S)} (h : IsFrame lo hi G R)
    {i j : I} (n : i ≠ j) (hc : Clean R [a,b]) {p q}
    (gi : IsGuard R [a,b] (unaryCut i p)) (gj : IsGuard R [a,b] (unaryCut j q)) (k : I) :
    (∃ z, IsGuard R [a,b] (unaryCut k z)) ∨
      (∀ z, Expected R [unaryCut k z,a,b]) := by
  rcases eq_or_ne k i with rfl | ni
  · exact .inl ⟨_,gi⟩
  rcases eq_or_ne k j with rfl | nj
  · exact .inl ⟨_,gj⟩
  exact .inr (h.spectator hc n gi gj ni nj)

lemma spectator_rule (h : IsFrame lo hi FrameRule R) (t : FrameRule a b g) (k : I) :
    (∃ z, IsGuard R [a,b] (unaryCut k z)) ∨
      (∀ z, Expected R [unaryCut k z,a,b]) := by
  have hc := h.clean_guard t
  have hg := h.guard t
  cases t with
  | covers n =>
    exact h.spectator_cases n hc (.cons_self _ _ _)
      (.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)) k
  | side n | costPin n =>
    exact h.spectator_cases n hc
      (.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hg k
  | triangle ij ik jk hs ht =>
    exact .inr (fun _ => h.forest .edgeFrame (.path_mark ij ik jk hs ht
      (ForestSite.rev_edge P W hs) (ForestSite.rev_edge P W ht) _ _))
  | @costEdges i j n s t _ hs ht ha =>
    have hs' : edge (revCut s).val := ForestSite.rev_edge P W hs
    have ht' : edge (revCut t).val := ForestSite.rev_edge P W ht
    have ha' : apart (revCut s).val (revCut t).val := SeamSite.apart_rev ha
    obtain ⟨_,c⟩ := ForestSite.costs (P := P) W hs' ht' ha'
    have g := h.guard (.costEdges n.symm hs' ht' ha' c)
    rw [seamCut_rev,seamCut_rev] at g
    exact h.spectator_cases n hc g hg k

end IsFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
