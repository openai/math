module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT

/-!
# Detection by grids and the two-gate square (P3)

Proof via binary Chinese remainders and sections vanishing. The two-gate
pullback asks only a lower bound at the corner shifted by both marks.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

open scoped List
variable {C : Type*} [Category* C] [Abelian C]
variable {I P T : Type*} {W : Type}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
variable {e : (I → P) →+o T} {R : ChDiagram T C} {ps qs : List (Cut T)}
variable {vs ws : List I} {d : T} {V : Set I} {b : I → W} {i : I} {q : Cut T}
open QSlot
variable {J : Type*} [Finite J] [LinearOrder J] {X : Sh J T C}

section

variable (X) (d : T)

/-- Restriction on sections to a larger grid. Abbreviation. -/
abbrev gridRes (ps qs : List (Cut T)) (h : ps ⊆ qs) :
    (Γ (QSlot X ps)).obj d ⟶ (Γ (QSlot X qs)).obj d :=
  (Γmap (res X ps qs (killed_of_subset X h))).app d

@[simp]
lemma gridRes_self {J : Type*} [Finite J] [LinearOrder J]
    (X : Sh J T C) (d : T) : gridRes X d ps ps (List.Subset.refl _) = 𝟙 _ := by
  simp [gridRes, res_self]

@[reassoc]
lemma gridRes_trans {J : Type*} [Finite J] [LinearOrder J]
    (X : Sh J T C) (d : T) {rs} (h : ps ⊆ qs) (g : qs ⊆ rs) :
    gridRes X d ps qs h ≫ gridRes X d qs rs g = gridRes X d ps rs (fun _ hx => g (h hx)) := by
  rw [gridRes,gridRes,gridRes,← NatTrans.comp_app,← Γmap_comp,res_comp]

lemma gridRes_nil {J : Type*} [Finite J] [LinearOrder J]
    (X : Sh J T C) (d : T) :
    gridRes X d [] ps (List.nil_subset _) = (Γmap (π X ps)).app d := by
  have h := π_res X [] ps (killed_of_subset _ (List.nil_subset _))
  change 𝟙 X ≫ _ = _ at h
  rw [Category.id_comp] at h
  exact congrArg (fun f => (Γmap f).app d) h

lemma gridRes_cons {J : Type*} [Finite J] [LinearOrder J]
    (X : Sh J T C) (d : T) :
    gridRes X d ps (q::ps) (List.subset_cons_of_subset _ (.refl _)) =
      (Γmap (π (QSlot X ps) [q])).app d := by
  exact congrArg (fun f => (Γmap f).app d) (res_cons_pi X ps q)

end

open scoped Cut

section

set_option backward.isDefEq.respectTransparency false

private lemma res_right {J : Type*} [Finite J] [LinearOrder J]
    (X : Sh J T C) (ps : List (Cut T)) (p q : Cut T) :
    res X (p::ps) (p::q::ps) (killed_of_subset _ (by grind)) =
      res (QSlot X ps) [p] [p,q] (killed_of_subset _ (by simp)) := by
  rw [← cancel_epi (π X (p::ps)),π_res]
  simp only [π_cons,Category.assoc]
  congr 1
  have h := (π_res (QSlot X ps) [p] [p,q] (killed_of_subset _ (by simp))).symm
  simp only [π_cons,π_nil,Category.id_comp] at h
  exact h

private lemma map_pb {C : Type*} [Category* C] [Abelian C]
    {D : Type*} [Category* D] (F : D ⥤ C)
    {P X Y Z : D} {f : P ⟶ X} {g : P ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    [PreservesLimit (cospan a b) F]
    (h : IsPullback f g a b) {T : D} (u : T ⟶ P) (e : IsIso (F.map u))
    {f' : T ⟶ X} {g' : T ⟶ Y} (hf : u ≫ f = f') (hg : u ≫ g = g') :
    IsPullback (F.map f') (F.map g') (F.map a) (F.map b) := by
  subst f'; subst g'
  exact (h.map F).of_iso (asIso (F.map u)).symm (.refl _) (.refl _) (.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- The two-gate pullback: use binary CRT for the quotient by
the sum, and vanishing in degrees 0,1. -/
lemma gridRes_pullback {p q : Cut T} (h : Regular X (p::q::ps))
    (hl : ((KSlot (RΓ X) ps).obj (d - (p.val + q.val))).IsGE 2) :
    IsPullback (gridRes X d ps (p::ps) (by simp))
      (gridRes X d ps (q::ps) (by simp))
      (gridRes X d (p::ps) (p::q::ps) (by simp))
      (gridRes X d (q::ps) (p::q::ps) (by simp)) := by
  let Y := QSlot X ps
  have rq := h.tail.head
  have rp := (h.subperm (List.Perm.swap ..).subperm).tail.head
  rw [add_comm] at hl
  have ge : ((RΓ Y).obj (d - (q+p : Cut T).val)).IsGE 2 := h.tail.tail.isGE hl
  have iso := (rq.add rp).iso_sections
    (Γ_zero_of_ge ge (by decide)) ((Kge_iff _ _).mp ge _ (by decide))
  have hb := (isPullback_shrink Y h.head).flip
  rw [res_cons_pi] at hb
  rw [gridRes_cons,gridRes_cons,gridRes_cons,gridRes,res_right]
  exact map_pb ((evaluation T (Chart J ⥤ C)).obj d ⋙ sections J C)
    hb (π Y [q+p]) iso (π_res ..) (π_res ..)

end

private lemma toll_bound {I P T : Type*} {W : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup P] [PartialOrder P] [AddCommGroup W] [PartialOrder W] [Mass P W]
    [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I]
    {e : (I → P) →+o T} {qs : List (Cut T)} {ws : List I} {V : Set I} {b : I → W}
    (h : List.Forall₂ (Toll e V b) ws qs) :
    ∃ p : I → P, (qs.sum : T) = e p ∧ (∀ i, 0 ≤ mass (p i)) ∧
      ∀ i ∈ ws, i ∈ V ∧ b i ≤ mass (p i) := by
  induction h with
  | nil => exact ⟨0,by simp⟩
  | @cons i _ _ _ g _ ih =>
    obtain ⟨vi,z,rfl,hb⟩ := g
    obtain ⟨p,eq,hp,hb'⟩ := ih
    have hz (j : I) : 0 ≤ mass (unitVec i z.val j) := by
      unfold unitVec; split
      · exact map_nonneg _ z.property
      · simp
    refine ⟨unitVec i z.val + p,?_,fun j => ?_,?_⟩
    · rw [List.sum_cons,map_add,←eq]
      rfl
    · rw [Pi.add_apply,map_add]
      exact add_nonneg (hz _) (hp _)
    · intro j hj
      rw [Pi.add_apply,map_add]
      rcases List.mem_cons.mp hj with rfl|hj
      · simp only [unitVec, ↓reduceIte]
        exact ⟨vi,hb.trans (le_add_of_nonneg_right (hp _))⟩
      · exact (hb' j hj).imp_right (fun l => l.trans (le_add_of_nonneg_left (hz _)))


namespace LowerBand

lemma toll (h : LowerBand e R ps vs d V b) (g : List.Forall₂ (Toll e V b) ws qs)
    (n : (ws ++ vs).Nodup) :
    ((KSlot R ps).obj (d - (qs.sum : T))).IsGE qs.length := by
  obtain ⟨_,eq,pos,bnd⟩ := toll_bound g
  rw [eq,←g.length_eq]
  exact h _ (fun _ _ => pos _) _ n bnd

variable (h : LowerBand e (RΓ X) ps vs d V b)
include h

lemma detect_π (g : Toll e V b i q) (n : (i :: vs).Nodup) (hr : Regular X (q::ps)) :
    Mono ((Γmap (π (QSlot X ps) [q])).app d) := by
  apply hr.head.mono_sections
  apply hr.tail.Γ_zero_iff.mpr
  simpa using h.toll (.cons g .nil) n

lemma detect (g : Toll e V b i q) (n : (i :: vs).Nodup) (hr : Regular X (q::ps)) :
    Mono (gridRes X d ps (q::ps) (by simp)) := by
  rw [gridRes_cons]
  exact h.detect_π g n hr

lemma pullback {p q : Cut T} {i j : I} (gp : Toll e V b i p) (gq : Toll e V b j q)
    (n : (i :: j :: vs).Nodup) (hr : Regular X (p::q::ps)) :
    IsPullback (gridRes X d ps (p::ps) (by simp))
      (gridRes X d ps (q::ps) (by simp))
      (gridRes X d (p::ps) (p::q::ps) (by simp))
      (gridRes X d (q::ps) (p::q::ps) (by simp)) := by
  apply gridRes_pullback hr
  simpa using h.toll (.cons gp (.cons gq .nil)) n

lemma after (f : FreePoles e (RΓ X)) (g : List.Forall₂ (Toll e V b) ws qs) :
    LowerBand e (RΓ X) (qs++ps) (ws++vs) d V b := by
  induction g with
  | nil => exact h
  | cons gp _ ih => exact ih.cons f gp.1 gp.gate

lemma detect_all (f : FreePoles e (RΓ X)) (g : List.Forall₂ (Toll e V b) ws qs)
    (n : (ws ++ vs).Nodup) (hr : Regular X (qs++ps)) :
    Mono (gridRes X d ps (qs++ps) (by simp)) := by
  induction g with
  | nil => simp only [List.nil_append,gridRes_self]; infer_instance
  | @cons i p _ qs gp g ih =>
    simp only [List.cons_append]
    have := ih (List.nodup_cons.mp n).2 hr.tail
    have := (h.after f g).detect gp n hr
    rw [← gridRes_trans _ _ (qs := qs++ps) (by simp) (by simp)]
    infer_instance

lemma detect_π_all (f : FreePoles e (RΓ X)) (g : List.Forall₂ (Toll e V b) ws qs)
    (n : (ws ++ vs).Nodup) (hr : Regular X (qs++ps)) :
    Mono ((Γmap (π (QSlot X ps) qs)).app d) := by
  refine @mono_of_mono _ _ _ _ _ _ ((Γmap (appendIso X qs ps).inv).app d) ?_
  rw [← NatTrans.comp_app,← Γmap_comp]
  rw [π_appendIso_inv]
  exact h.detect_all f g n hr

end LowerBand

variable {M M' : I → Cut T → Prop} {E E' : I → I → Cut T → Prop}

lemma Rooted.prepend {I T : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Finite I]
    {ps qs : List (Cut T)} {vs ws : List I}
    {M : I → Cut T → Prop} {E : I → I → Cut T → Prop}
    (h : Rooted M E ps vs) (g : List.Forall₂ M ws qs)
    (n : (ws ++ vs).Nodup) : Rooted M E (qs ++ ps) (ws ++ vs) := by
  obtain ⟨r,h⟩ := h
  exact ⟨r,n,List.rel_append (List.Forall₂.imp (fun _ _ => .mark) g) h.rel⟩


variable {Z : Type} [AddCommGroup Z] [PartialOrder Z] [IsOrderedAddMonoid Z] [IsDirectedOrder Z]
variable {r : RayData J Z T}
variable [HasColimitsOfShape (Cut Z) C] [HasExactColimitsOfShape (Cut Z) C]

namespace EventualInertia

variable (h : EventualInertia e (RΓ X)) (hx : r.IsSheaf X) (f : FreePoles e (RΓ X))
variable (a : Allows e (RΓ X) M E) (s : Rooted M E ps vs)
include h hx f

theorem gates_regular (g : Gates e vs ps) (n : vs.Nodup) : Regular X ps :=
  hx.regular (g.clean n h f)

include a s

theorem forest_gate_regular (g : Gates e ws qs) (n : (ws ++ vs).Nodup) :
    Regular X (qs ++ ps) := by
  let M' (i : I) (p : Cut T) := Move.Free e (RΓ X) [p] i
  have a' : Allows e (RΓ X) M' E := a.change_marks (by intros; assumption)
  have s' : Rooted M' E ps vs := s.mono (fun _ _ => a.free) le_rfl
  have g' : List.Forall₂ M' ws qs := List.Forall₂.imp (fun _ _ u => u.free f) g
  exact hx.regular (h.forest_clean a' (s'.prepend g' n).forest)

theorem exists_detect (d : T) :
    ∃ b : I → W, ∀ {qs ws}, List.Forall₂ (Toll e Set.univ b) ws qs →
      (ws ++ vs).Nodup → Mono ((Γmap (π (QSlot X ps) qs)).app d) := by
  obtain ⟨b,l⟩ := h.lowerBand a s d
  exact ⟨b, fun g n => l.detect_π_all f g n (h.forest_gate_regular hx f a s
    (List.Forall₂.imp (fun _ _ => Toll.gate) g) n)⟩

theorem exists_detect_one (d : T) :
    ∃ b : I → W, ∀ i, i ∉ vs → ∀ p : Cut P, b i ≤ mass p.val →
      Mono ((Γmap (π (QSlot X ps) [poleCut e i p])).app d) := by
  obtain ⟨b,l⟩ := h.exists_detect hx f a s d
  exact ⟨b,fun i hi p hp => l (.cons ⟨Set.mem_univ i,p,rfl,hp⟩ .nil) (.cons hi s.nodup)⟩

end EventualInertia


namespace IsFrame

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
variable [SeamFlip S] [Apart S] [Nulls S] [Mass S W]
variable [IsOrderedAddMonoid P] [Apart P]
variable [SeamSite S] [PoleSite P]
variable {lo hi : I → W} {D : Twist I P S}
variable {G : Rules (Twist I P S)}
variable {r : RayData J Z (Twist I P S)} {X : Sh J (Twist I P S) C}
variable {ps qs : List (Cut (Twist I P S))}
variable (h : IsFrame lo hi G (RΓ X)) (hx : r.IsSheaf X)
include h hx

theorem gates_regular (g : Gates Twist.rectangleHom vs ps) (n : vs.Nodup) :
    Regular X ps :=
  h.toInertia.eventual.gates_regular hx h.freePoles g n

theorem gates_concentrated (g : Gates Twist.rectangleHom vs ps) (n : vs.Nodup)
    {a} (ha : D.seam.Fits Set.univ a) (hb : ∀ i, i ∉ vs → a i + hi i ≤ D.width i) :
    Concentrated (QSlot X ps) D :=
  (h.gates_regular hx g n).concentrated_iff.mpr (h.gate_le ha g n hb)

theorem gates_full (g : Gates Twist.rectangleHom vs ps) (n : vs.Nodup)
    (hf : ∀ i, i ∈ vs) (D) :
    Concentrated (QSlot X ps) D := by
  obtain ⟨_,ha⟩ := D.seam.exists_fits
  exact h.gates_concentrated hx g n ha (fun i hn => (hn (hf i)).elim)

theorem gates_detect (g : Gates Twist.rectangleHom vs ps) {a} (ha : D.seam.Fits Set.univ a)
    (g' : List.Forall₂ (Toll Twist.rectangleHom Set.univ (a + lo + D.width)) ws qs)
    (n : (ws ++ vs).Nodup) :
    Mono (gridRes X D ps (qs++ps) (by simp)) :=
  (g.lowerBand h.freePoles (h.toInertia.lowerBand ha) (by simp)).detect_all h.freePoles g' n
    (h.gates_regular hx (List.rel_append (List.Forall₂.imp (fun _ _ => Toll.gate) g') g) n)

theorem detect (g : Gates Twist.rectangleHom vs ps) (n : vs.Nodup)
    {a} (ha : D.seam.Fits Set.univ a)
    (hi' : i ∉ vs) (p : Cut P) (hm : a i + lo i + D.width i ≤ mass p.val) :
    Mono ((Γmap (π (QSlot X ps) [unaryCut i p])).app D) :=
  (g.lowerBand h.freePoles (h.toInertia.lowerBand ha) (by simp)).detect_π
    ⟨Set.mem_univ i,p,rfl,hm⟩ (.cons hi' n) (h.gates_regular hx (.cons ⟨p,rfl⟩ g) (.cons hi' n))

end IsFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
