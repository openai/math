module

public import OAI.NumberTheory.Langlands.DG.SweepUnion
public import OAI.NumberTheory.Langlands.DG.BarUnion
public import OAI.NumberTheory.Langlands.DG.BarMono
public import OAI.NumberTheory.Langlands.DG.KillSpec.KillCpx
import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Milnor tower criteria for linear and marked-complex diagrams

An increasing union on linear categories turns into an increasing
union after passing to complexes (with cells indexed by finite ordinals).
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory Filter

set_option backward.isDefEq.lazyProjDelta false

variable {A B : Type}
  [Category.{0} A] [Preadditive A] [Linear ℚ A]
  [Category.{0} B] [Preadditive B] [Linear ℚ B]

/-- An arrow somewhere in the image. -/
def Takes (F : B ⥤ A) {X Y : A} (f : X ⟶ Y) : Prop :=
  ∃ U V : B, ∃ g : U ⟶ V, F.obj U = X ∧ F.obj V = Y ∧ F.map g ≍ f

namespace cpx

variable (F : B ⥤ A) [F.Additive]
    (obj : Function.Injective F.obj)
    (faith : ∀ X Y, Function.Injective (F.map (X := X) (Y := Y)))

include faith in
lemma map_inj_hom (X Y) : Function.Injective ((map F).map (X := X) (Y := Y)) := by
  intro a b e
  funext i j
  exact faith _ _ (congrFun (congrFun e i) j)

include obj faith

lemma map_inj_obj : Function.Injective (map F).obj := by
  rintro ⟨⟨I,X,s⟩,d,h⟩ ⟨⟨J,Y,t⟩,e,k⟩ p
  dsimp [map, tw.Object.d, tw.Object.cell] at p
  obtain ⟨p,w⟩ := tw.Object.mk.inj p
  obtain ⟨rfl,b,r⟩ := tw.Frame.mk.inj p

  cases r
  have : X = Y := funext fun i => obj (congrFun (eq_of_heq b) i)
  subst Y
  have : d = e := funext fun i => funext fun j =>
    faith _ _ (congrFun (congrFun (eq_of_heq w) i) j)
  cases this
  rfl

omit faith [F.Additive] [Preadditive A] [Linear ℚ A] [Preadditive B] [Linear ℚ B] in
private lemma arrow {U V} {f : F.obj U ⟶ F.obj V} (h : Takes F f) :
    ∃ g, F.map g = f := by
  obtain ⟨_,_,g,a,b,e⟩ := h
  cases obj a; cases obj b
  exact ⟨g,eq_of_heq e⟩

lemma obj_hit (x : (cpx A).Obj) (h : ∀ i j, Takes F (x.d i j)) :
    ∃ y, (map F).obj y = x := by
  have dz := x.d_zero
  have sq := x.d_sq
  obtain ⟨⟨I,X,s⟩,d,t⟩ := x
  change ∀ i j, Takes F (show (show A from X i) ⟶ X j from d i j) at h
  have hitX (i) : ∃ y, F.obj y = X i := by
    obtain ⟨_,_,_,r,_⟩ := h i i; exact ⟨_,r⟩
  choose Y r using hitX
  have : (fun i => F.obj (Y i)) = X := funext r
  subst X
  choose g e using fun i j => arrow F obj (h i j)
  have : (fun i j => F.map (g i j)) = d := funext fun i => funext (e i)
  subst d
  refine ⟨mk I Y s g ?_ ?_,rfl⟩
  · intro i j ne
    exact faith _ _ ((dz i j ne).trans (F.map_zero ..).symm)
  · intro i j
    apply faith
    rw [F.map_sum,F.map_zero]
    simp only [F.map_comp]
    exact sq i j

end cpx

variable {R : ℕ → Type} [∀ i, Category.{0} (R i)] [∀ i, Preadditive (R i)]
  [∀ i, Linear ℚ (R i)] (L : ∀ i, R i ⥤ A) (S : ∀ i, R i ⥤ R (i+1))

structure Increasing : Prop where
  comp (i) : S i ⋙ L (i+1) = L i
  obj (i) : Function.Injective (L i).obj
  faith (i X Y) : Function.Injective ((L i).map (X := X) (Y := Y))
  takes {X Y : A} (f : X ⟶ Y) : ∀ᶠ i in atTop, Takes (L i) f

namespace Increasing

variable [∀ i, (L i).Additive] {L S} (v : Increasing L S)
include v

lemma cpx_hit (x : (cpx A).Obj) :
    ∀ᶠ i in atTop, ∃ y, (cpx.map (L i)).obj y = x :=
  (eventually_all.mpr fun r => eventually_all.mpr fun s => v.takes (x.d r s)).mono
    fun i h => cpx.obj_hit (L i) (v.obj i) (v.faith i) _ h

lemma cpx_arrow {x y} (a : cmat (C := A) x y) :
    ∃ i r s, ∃ b : (cpx (R i)).hom r s, (cpx.map (L i)).obj r = x ∧
      (cpx.map (L i)).obj s = y ∧ (cpx.map (L i)).map b ≍ a := by
  obtain ⟨i,⟨r,rfl⟩,⟨s,rfl⟩,h⟩ := ((v.cpx_hit x).and ((v.cpx_hit y).and
    (eventually_all.mpr fun j => eventually_all.mpr fun k => v.takes (a j k)))).exists
  choose b e using fun j k => cpx.arrow (L i) (v.obj i)
    (U := r.cell j) (V := s.cell k) (h j k)
  exact ⟨i,r,s,b,rfl,rfl,heq_of_eq (funext fun j => funext (e j))⟩

end Increasing

variable {L S}

lemma lin.map_congr (F G : B ⥤ A) [F.Additive] [G.Additive] (e : F = G) :
    lin.map F = lin.map G := by cases e; rfl

lemma cpx.map_congr (F G : B ⥤ A) [F.Additive] [G.Additive] (e : F = G) :
    cpx.map F = cpx.map G := by cases e; rfl

namespace Increasing

variable [∀ i, (L i).Additive] [∀ i, (S i).Additive]
    (v : Increasing L S)
include v

lemma cpx_comp (i) :
    cpx.map (L i) = (cpx.map (L (i+1))).comp (cpx.map (S i)) :=
  (cpx.map_congr _ _ (v.comp i).symm).trans (cpx.map_comp ..)

lemma lin_comp (i) :
    lin.map (L i) = (lin.map (L (i+1))).comp (lin.map (S i)) :=
  lin.map_congr _ _ (v.comp i).symm

lemma cpx_rising : DGCat.Rising (fun i => cpx.map (L i)) where
  inj_obj i := cpx.map_inj_obj _ (v.obj i) (v.faith i)
  inj_map i := cpx.map_inj_hom _ (v.faith i)
  hit a := v.cpx_arrow a
  step i := ⟨_,v.cpx_comp i⟩

lemma lin_rising : DGCat.Rising (fun i => lin.map (L i)) where
  inj_obj := v.obj
  inj_map := v.faith
  hit a := (v.takes a).exists
  step i := ⟨_,v.lin_comp i⟩

/-- Linear sweep. -/
abbrev sweep : SweepUnion (lin A).bar where
  part i := (lin (R i)).bar
  leg i := (lin.map (L i)).bar
  step i := (lin.map (S i)).bar
  comp i := by rw [← Strict.comp_bar,← v.lin_comp]
  mono i := Strict.bar_mono _ (v.lin_rising.inj_obj i) (v.lin_rising.inj_map i)
  hit := v.lin_rising.edge
  marks := v.lin_rising.marked

variable {P : KillSpec (cpx A)} {Q : ∀ i, KillSpec (cpx (R i))}
    (l : ∀ i, (Q i).Admits P (L i))
    (s : ∀ i, (Q i).Admits (Q (i+1)) (S i))
    (hit : ∀ x, P.rel x → ∀ᶠ i in atTop, ∃ y, (Q i).rel y ∧ (cpx.map (L i)).obj y = x)
include l s hit

/-- Marked-complex sweep. Relations must come from stages. -/
abbrev sweepMarked : SweepUnion P.shape where
  part i := (Q i).shape
  leg i := (l i).map
  step i := (s i).map
  comp i := ((s i).map_trans (l _)).symm.trans (KillSpec.Admits.congr_map _ (l i) (v.comp i))
  mono i := Strict.bar_mono (cpx.map (L i)) (v.cpx_rising.inj_obj i) (v.cpx_rising.inj_map i)
  hit a := v.cpx_rising.edge a
  marks {x y} a m := by
    rcases m with m | ⟨mx,my,rfl⟩
    · obtain ⟨i,x',y',b,rfl,rfl,e,t⟩ := v.cpx_rising.marked a m
      cases e
      exact ⟨i,x',y',b,rfl,rfl,.rfl,.inl t⟩
    · obtain ⟨i,⟨x',mx',rfl⟩,y',my',rfl⟩ := ((hit x mx).and (hit y my)).exists
      exact ⟨i,x',y',0,rfl,rfl,heq_of_eq (map_zero _),.inr ⟨mx',my',rfl⟩⟩

end Increasing

end OAI.NumberTheory.Langlands.DG
