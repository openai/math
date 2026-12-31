module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Change
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Spread
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Flexible horizontal systems of stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

namespace Horizontal

open Langlands

open Var

variable {F : Type} [Field F] {R : Stage F}

scoped instance directed (R : Stage F) : IsDirectedOrder (Set.Ici R) :=
  ⟨fun i j =>
    let ⟨w,u,v⟩ := exists_ge_ge i.val j.val
    ⟨⟨w,i.property.trans u⟩,u,v⟩⟩

variable {P : Over (spec R)}
  {Y : (i : Set.Ici R) → Over (spec i.val)}
  (b : ∀ i : Set.Ici R, Change (@Stage.up F _ R i.val i.property) P (Y i))
  {i j k : Set.Ici R}

def back (h : i ≤ j) : Change (@Stage.up F _ i.val j.val h) (Y i) (Y j) :=
  ((b i).factor (ψ := @Stage.up F _ i.val j.val h) (b j) rfl).choose

lemma back_top (h : i ≤ j) :
    (back b h).top ≫ (b i).top = (b j).top :=
  ((b i).factor (ψ := @Stage.up F _ i.val j.val h) (b j) rfl).choose_spec

def tower : InvSystem ℤ (Set.Ici R) where
  obj i := (Y i).left
  map h := (back b h).top
  map_refl i := (b i).sq.hom_ext (back_top ..) (back b le_rfl).sq.w
  map_trans {i j k} h g :=
    (b i).sq.hom_ext (by rw [Category.assoc,back_top,back_top,back_top]) (by
      rw [(back b (h.trans g)).sq.w,Category.assoc,(back b h).sq.w,← Category.assoc,(back b g).sq.w]
      rfl)


variable [AffineLimitLaw]
  {X : Over (spec F)} (a : Change R.inc P X)
  (q : ∀ i : Set.Ici R, Change i.val.inc (Y i) X)

lemma limit (hp : Proper P.hom)
    (eq : ∀ i, (q i).top ≫ (b i).top = a.top) :
    (tower b).IsAffineLimit (fun i => (q i).top) := by
  let t := Stage.limit.law.tail R
  let o : Set.Ici R := ⟨R,le_refl R⟩
  have comm {i j} (h : i ≤ j) : (q j).top ≫ (back b h).top = (q i).top := by
    refine (b i).sq.hom_ext (by rw [Category.assoc,back_top,eq,eq]) ?_
    rw [Category.assoc,(back b h).sq.w,← Category.assoc,(q j).sq.w,(q i).sq.w]
    rfl
  refine ⟨⟨comm,?_,?_⟩,?_,?_⟩
  · intro A x hx
    obtain ⟨z,hz⟩ := t.lift (fun i => (Y i).hom.app (x i)) (fun {i j} h =>
      ((back b h).sq.w_app _).symm.trans (congrArg _ (hx h)))

    obtain ⟨y,hy,ey⟩ := (q o).sq.exists_app (x o) z (hz o).symm
    refine ⟨y,fun i => ?_⟩
    have h : o ≤ i := i.property
    apply (back b h).sq.app_ext
    · exact (congrArg (·.app y) (comm h)).trans (hy.trans (hx h).symm)
    · exact ((q i).sq.w_app _).trans ((congrArg _ ey).trans (hz i))
  · intro A x y e
    exact (q o).sq.app_ext (e o) (t.uniq _ _ fun i =>
      ((q i).sq.w_app _).symm.trans ((congrArg _ (e i)).trans ((q i).sq.w_app _)))
  · intro i
    have : IsNoetherianRing (CommAlgCat.of ℤ i.val) :=
      inferInstanceAs (IsNoetherianRing i.val)
    have := (hp.base (b i).sq).finiteType.noetherian
    exact inferInstanceAs (QcqsScheme (Y i).left)
  · intro i j h
    exact (t.transition h).base (back b h).sq.flip

end Horizontal
end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
