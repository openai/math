module

public import OAI.NumberTheory.BSD.C07.Local.Residue.Pred
public import OAI.NumberTheory.BSD.Cat.Henkin.Defs
public import OAI.NumberTheory.BSD.Cat.Gen.Core
import OAI.NumberTheory.BSD.Cat.Henkin.Realize
import OAI.NumberTheory.BSD.Cat.Henkin.Strict
import OAI.NumberTheory.BSD.Cat.GeneratedFull

/-!
# Predicate doctrine in residue

By abstraction, obtain a pre-residue category computing densities,
and an additive right exact functor to it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place.Germ

open ShaFiniteness Stage Obj Function Filter BarePlace
open scoped Topology

variable {A : AC} [A.Tensor] {v : A.BarePlace}


variable [EvalGap] [v.IsMonoidal] {ω : v.Eval}

open Test

@[implicit_reducible] def doctrine (ω : v.Eval) : Doctrine A.C.toAddSeed where
  Cut := Test ω
  le_inf := Test.le_inf
  pull := pull
  push := push
  gc := gc
  pull_id {X} _ V := congr_le (fun n => by
    change (pull (Obj.id X) V).cut n = _
    rw [cut_pull, AddFun.map_id]
    ext; rfl)
  pull_comp g f _ W := congr_le (fun n => by
    change (pull (Hom.comp g f) W).cut n = _
    rw [cut_pull, cut_pull, cut_pull, AddFun.map_comp]
    ext; rfl)
  pull_zero {X Y} _ V := mk_le fun n => by
    change _ ≤ (pull (0 : Obj.Hom X Y) V).cut n
    rw [cut_pull, AddFun.map_zero]
    exact fun _ _ => (V.cut n).zero_mem
  pull_sub {X Y} f g V := mk_le fun n => by
    let f' : Obj.Hom X Y := f
    let g' : Obj.Hom X Y := g
    change _ ≤ (pull (f' - g') V).cut n
    rw [cut_inf, cut_pull, cut_pull, cut_pull, sub_eq_add_neg,
      AddFun.map_add, AddFun.map_neg, ← sub_eq_add_neg]
    rintro x ⟨hx,hy⟩
    exact (V.cut n).sub_mem hx hy
  wt := wt
  wt_mono := fun h => Test.wt_mono h
  wt_bot _ := wt_bot
  wt_push f U := wt_push U f

theorem doctrine_strict : (doctrine ω).Strict :=
  fun _ _ _ => Test.strict

theorem doctrine_small : (doctrine ω).Small := by
  intro X
  let f (u : Antisymmetrization (Test ω X) (· ≤ ·)) :=
    (ofAntisymmetrization _ u).cut
  apply small_of_injective.{1} (f := f)
  intro u z h
  rw [← toAntisymmetrization_ofAntisymmetrization (a := u),
    ← toAntisymmetrization_ofAntisymmetrization (a := z)]
  apply Quotient.sound
  exact same (congrFun h)

private theorem realized_strict {D : Stage} (M : (doctrine ω).Realization D) : D.Strict := by
  apply M.gen.strict
  intro X
  constructor
  intro U V h
  obtain ⟨U,rfl⟩ := M.surj X U
  obtain ⟨V,rfl⟩ := M.surj X V
  have hle := M.cut_le.mp h.le
  rw [M.len_cut, M.len_cut]
  exact lt_of_le_of_ne ((doctrine ω).wt_mono hle)
    fun e => h.not_ge (M.cut_le.mpr (doctrine_strict hle e))

theorem exists_model (ω : v.Eval) :
    ∃ D : Stage, D.Bounded ∧ D.Strict ∧ Nonempty ((doctrine ω).Realization D) := by
  obtain ⟨D,hb,_,⟨M⟩⟩ := (doctrine ω).realize
    ((doctrine ω).regular_of_strict doctrine_strict)
    A.C.toAddSeed_essSmall doctrine_small
  exact ⟨D,hb,realized_strict M,⟨M⟩⟩

variable {D : Stage} (M : (doctrine ω).Realization D)

theorem model_dens (X : A.C.Obj) :
    (M.toModel.toStage.obj X).vol = dens ω X :=
  M.vol_obj.trans wt_top

private theorem cut_eq {X : A.C.Obj} (U V : Test ω X)
    (h : ∀ n, U.cut n = V.cut n) :
    M.cut U = M.cut V :=
  M.cut_eq.mpr (same h)

private theorem cut_range {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    M.cut (push f ⊤) = (M.toModel.toStage.map f).range := by
  exact (M.cut_push f ⊤).trans (by rw [M.cut_top, Hom.map_top]; rfl)

private theorem cut_ker {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    M.cut (pull f ⊥) = (M.toModel.toStage.map f).ker := by
  exact (M.cut_pull f ⊥).trans (by rw [M.cut_bot]; rfl)

theorem model_rexact : M.toModel.toStage.RExact := by
  constructor
  intro X Y Z f g h
  constructor
  · rw [Hom.Exact, ← cut_range M f, ← cut_ker M g]
    apply cut_eq
    intro n
    rw [cut_push, cut_top, Hom.map_top, cut_pull, cut_bot]
    exact ((R v n).map_rexact h).exact
  · rw [← Hom.range_eq_top, ← cut_range M g]
    refine (cut_eq M _ ⊤ ?_).trans M.cut_top
    intro n
    rw [cut_push, cut_top, Hom.map_top, cut_top]
    exact Hom.range_eq_top.mpr (((R v n).map_rexact h).2)

end OAI.NumberTheory.BSD.AC.Place.Germ
