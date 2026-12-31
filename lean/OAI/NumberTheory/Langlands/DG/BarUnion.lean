module

public import OAI.NumberTheory.Langlands.DG.First
import OAI.NumberTheory.Langlands.DG.Quasi
import Mathlib.Order.Filter.AtTopBot.Basic
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Increasing unions are preserved by the bar construction.
-/

open CategoryTheory

namespace Strict

variable {C D : DGCat.{0}} (F : Strict C D) {X Y Z : C.Obj}

theorem eta_bar (a : C.bar.edge X Y) :
    D.eta.on (F.bar.map a) = F.map (C.eta.on a) :=
  (F.enh.eta_barMap a).trans (F.enh_on a)

-- Avoid projection unfolding during rewrites.
set_option backward.isDefEq.lazyProjDelta false in
theorem bar_cons (f : C.hom Y Z) (a : C.bar.edge X Y) :
    F.bar.map (C.cons f a) = D.cons (F.map f) (F.bar.map a) := by
  have r := D.recover_delta (F.bar.map (C.cons f a))
  rw [D.bar.redProj_ker _ ((F.bar.map_eps _).trans (C.eps_cons ..)),
    F.bar.map_delta,C.delta_cons,map_add,map_add,PreShape.HomData.duoMap_join,
    F.bar.map_point,D.recover_join,D.eta.on_point,map_zero,LinearMap.zero_apply,zero_add] at r
  have e := C.bar.eval_delta_left (D.recover ∘ₗ F.bar.duoMap ∘ₗ C.consDuo f) (by
    intro W x y hx
    rw [LinearMap.comp_apply,LinearMap.comp_apply,C.consDuo_join,
      PreShape.HomData.duoMap_join,D.recover_join,F.eta_bar,C.eta_cons _ _ hx,map_zero,map_zero]
    rfl) a
  change D.recover (F.bar.duoMap (C.consDuo f (C.bar.delta a))) =
    D.recover (F.bar.duoMap (C.consDuo f (C.bar.join (C.bar.point Y) a))) at e
  rw [C.consDuo_join,PreShape.HomData.duoMap_join,D.recover_join,F.eta_bar,C.cons_point,
    C.eta_single] at e
  exact r.symm.trans e

theorem bar_single (f : C.hom X Y) :
    F.bar.map (C.single f) = D.single (F.map f) := by
  rw [← C.cons_point,bar_cons,F.bar.map_point,D.cons_point]

end Strict

namespace DGCat

variable {B : ℕ → DGCat.{0}} {C : DGCat.{0}}

structure Rising (F : ∀ n, Strict (B n) C) : Prop where
  inj_obj (n) : Function.Injective (F n).obj
  inj_map (n x y) : Function.Injective ((F n).map (X := x) (Y := y))
  hit {X Y} (a : C.hom X Y) : ∃ n x y, ∃ (b : (B n).hom x y),
    (F n).obj x = X ∧ (F n).obj y = Y ∧ (F n).map b ≍ a
  step (n) : ∃ G : Strict (B n) (B (n+1)), F n = (F (n+1)).comp G

namespace Rising

variable {F : ∀ n, Strict (B n) C} (r : Rising F)
open Filter
include r

private theorem hom_eventually {X Y} (a : C.hom X Y) :
    ∀ᶠ n in atTop, ∃ x y, ∃ (b : (B n).hom x y),
      (F n).obj x = X ∧ (F n).obj y = Y ∧ (F n).map b ≍ a := by
  obtain ⟨n,w⟩ := r.hit a
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m,hm using Nat.le_induction with
  | base => exact w
  | succ m _ ih =>
    obtain ⟨G,e⟩ := r.step m
    rw [e] at ih
    obtain ⟨x,y,b,h⟩ := ih
    exact ⟨G.obj x,G.obj y,G.map b,h⟩

private theorem edge_eventually {X Y} (a : C.bar.edge X Y) :
    ∀ᶠ n in atTop, ∃ x y, ∃ (b : (B n).bar.edge x y),
      (F n).obj x = X ∧ (F n).obj y = Y ∧ (F n).bar.map b ≍ a := by
  induction a using C.bar_ind with
  | point X q =>
    filter_upwards [r.hom_eventually (C.id X)] with n h
    obtain ⟨x,_,_,rfl,_⟩ := h
    refine ⟨x,x,q • (B n).bar.point x,rfl,rfl,heq_of_eq ?_⟩
    rw [map_smul,(F n).bar.map_point]
    rfl
  | add _ _ _ _ h k =>
    filter_upwards [h,k] with n h k
    obtain ⟨x,y,a,rfl,rfl,e⟩ := h
    obtain ⟨_,_,b,f,g,t⟩ := k
    cases r.inj_obj n f
    cases r.inj_obj n g
    cases e
    cases t
    exact ⟨_,_,a+b,rfl,rfl,heq_of_eq (map_add ..)⟩
  | cons _ _ _ _ f _ _ h =>
    filter_upwards [h,r.hom_eventually f] with n h k
    obtain ⟨x,y,a,rfl,rfl,e⟩ := h
    obtain ⟨_,_,b,g,rfl,t⟩ := k
    cases r.inj_obj n g
    cases e
    cases t
    exact ⟨_,_,_,rfl,rfl,heq_of_eq ((F n).bar_cons b a)⟩

theorem edge {X Y} (a : C.bar.edge X Y) :
    ∃ n x y, ∃ (b : (B n).bar.edge x y),
      (F n).obj x = X ∧ (F n).obj y = Y ∧ (F n).bar.map b ≍ a :=
  (r.edge_eventually a).exists

private theorem cyc {n x y} {b : (B n).hom x y}
    (h : (F n).map b ∈ (C.hom _ _).cycles 0) :
    b ∈ ((B n).hom x y).cycles 0 :=
  ⟨(F n).map.deg_of (r.inj_map ..) h.1,(r.inj_map n x y) (by rw [← (F n).map.d,h.2,map_zero])⟩

private theorem one {n x y} (b : (B n).Z x y) (c : (B n).Z y x)
    (t : (B n).hom x x) (ht : Deg (-1) ((F n).map t))
    (e : (C.hom _ _).d ((F n).map t) =
      C.comp ((F n).map c.1) ((F n).map b.1) - C.id _) :
    (B n).π b ≫ (B n).π c = 𝟙 _ := by
  rw [← π_zcomp, ← π_zid,π_eq_iff]
  refine ⟨t,(F n).map.deg_of (r.inj_map ..) ht,(r.inj_map n x x) ?_⟩
  change (F n).map _ = (F n).map ((B n).comp c.1 b.1 - (B n).id _)
  rw [map_sub,(F n).map_id,(F n).map_comp,← (F n).map.d,e]

private theorem unit {X Y} (p : C.Z X Y) (u : IsIso (C.π p)) :
    ∃ n x y, ∃ b : (B n).Z x y, (F n).obj x = X ∧ (F n).obj y = Y ∧
      (F n).map b.1 ≍ p.1 ∧ IsIso ((B n).π b) := by
  obtain ⟨q,v⟩ := C.π_surjective (inv (C.π p))

  obtain ⟨t,dt,e⟩ := (C.π_eq_iff (f := C.zcomp q p) (g := C.zid X)).mp (by simp [v])
  obtain ⟨s,ds,d⟩ := (C.π_eq_iff (f := C.zcomp p q) (g := C.zid Y)).mp (by simp [v])
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  obtain ⟨n,⟨x,y,b,rfl,rfl,k⟩,⟨_,_,c,g,h,k'⟩,⟨_,_,t',i,j,l⟩,_,_,s',i',j',l'⟩ :=
    ((r.hom_eventually p).and ((r.hom_eventually q).and
      ((r.hom_eventually t).and (r.hom_eventually s)))).exists
  cases r.inj_obj n g
  cases r.inj_obj n h
  cases r.inj_obj n i
  cases r.inj_obj n j
  cases r.inj_obj n i'
  cases r.inj_obj n j'
  cases k
  cases k'
  cases l
  cases l'
  refine ⟨n,_,_,⟨b,r.cyc hp⟩,rfl,rfl,heq_of_eq rfl,?_⟩
  exact ⟨(B n).π ⟨c,r.cyc hq⟩,r.one _ _ _ dt e,r.one _ _ _ ds d⟩

theorem marked {X Y} (a : C.bar.edge X Y) (m : C.bar.marked a) :
    ∃ n x y, ∃ (b : (B n).bar.edge x y),
      (F n).obj x = X ∧ (F n).obj y = Y ∧ (F n).bar.map b ≍ a ∧ (B n).bar.marked b := by
  obtain ⟨p,e,u⟩ := C.eta.mark a m
  change p.1 = C.eta.on a at e
  obtain ⟨n,x,y,b,rfl,rfl,k,h⟩ := r.unit p u
  refine ⟨n,x,y,_,rfl,rfl,heq_of_eq ?_, (B n).marked_single b h⟩
  rw [(F n).bar_single,eq_of_heq k,e,C.single_eta a (C.bar.arrow m).prim]

end Rising
end DGCat
end OAI.NumberTheory.Langlands.DG
