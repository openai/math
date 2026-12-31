module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Shifts
import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring

/-! Two-shift watch. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Salaire Stereo Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable {x : Years K S} {U : UFrame I} {c : Seal.Mode} {F : Face} {m : S.Records}
variable {p : x.Buttons} {s : ℕ → ℕ}

open Hold Cache
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Twin} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}

omit [Serre.Available] in
theorem across (g : t.fx.Graft t.fy t.face) {u v}
    (a : σ.left.Wide u) (b : σ.right.Wide v) : σ.Wide (u + v) :=
  ⟨g.white_add a.1 b.1,
    lt_of_lt_of_le a.2 <| Rat.cast_le.mpr (le_add_of_nonneg_right (b.1.nonneg _)),
    lt_of_lt_of_le b.2 <| Rat.cast_le.mpr (le_add_of_nonneg_left (a.1.nonneg _))⟩

theorem left_two [Bonanza]
    (a : Tide.Ready U p s t m) (b : σ.Sound) (l : Tide.Live (m.station U t.face) r σ.Wide)
    (left : BarePlan.Bounty m t.face σ.Wide r t.fx)
    (e : Estate x U m t.fy t.fx t.face)
    {P w i c} (hw : σ.right.Wide w) (f : Wave x U m t.fy P w i c) :
    Shifts (.pair e true f) r σ.Wide where
  staff := e.right
  live := l
  radial := strait_radial _
  shore := by
    have good : σ.left.Sound := ⟨b.left,b.good.left,b.nonneg⟩
    obtain ⟨k,h⟩ := bay_deep good
    exact ⟨k,fun q s v => ⟨(h q s v).1,across e.graft.symm (h q s v).2 hw⟩⟩
  reads := (Bonanza.pair a b l).left.reads left (stamped e.right).1 hw f (e.graft.symm.sync _ _) true

theorem right_two [Bonanza]
    (a : Tide.Ready U p s t m) (b : σ.Sound) (l : Tide.Live (m.station U t.face) r σ.Wide)
    (right : BarePlan.Bounty m t.face σ.Wide r t.fy)
    (e : Estate x U m t.fx t.fy t.face)
    {P w i c} (hw : σ.left.Wide w) (f : Wave x U m t.fx P w i c) :
    Shifts (.pair e false f) r σ.Wide where
  staff := e.right
  live := l
  radial := strait_radial _
  shore := by
    have good : σ.right.Sound := ⟨b.right,b.good.right,b.nonneg⟩
    obtain ⟨k,h⟩ := bay_deep good
    exact ⟨k,fun q s v => ⟨(h q s v).1,across e.graft hw (h q s v).2⟩⟩
  reads := (Bonanza.pair a b l).right.reads right (stamped e.right).1 hw f (e.graft.symm.sync _ _) false


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
