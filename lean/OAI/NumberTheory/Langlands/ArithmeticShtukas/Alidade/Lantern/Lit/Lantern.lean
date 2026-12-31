module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Candle

/-!
# Cap stability
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}

namespace Alidade
open AbsPlan _root_.CategoryTheory

variable {p p' : AbsPlan g K} {x y : Palette g.clock mainU}
    {n : ℕ} {i j : R.Pad mainU} {X : Col → g.clock.Color}

variable [Serre.Available.{0}] {D : Depot L} {Ξ : Galaxy g K}
    {hd : d.p ∉ g.S₀}


namespace Lantern.Lit

variable {lamp : Lantern D R Ξ}
variable (h : lamp.Lit) {m : Multiplier} {l : Fold g.d.Leg}
include h

lemma pays (a : Aim d l l X p R n x i) (z) :
    lamp.cap.stamp p.vista d hd l m x i z =
      (lamp.candle d hd m n).wage p.vista l X x i z := by
  change (lamp.candle _ _ _ _).wage _ _ _ _ _ _ = _
  rw [slot_eq a.toSalaried]
  exact (h ..).off (aim a.toSalaried a.here.mem (canon a.toSalaried)) a z

theorem firm (iso : ∀ {p n x w i k}, R.Salaried p n x i → R.Salaried p n w k → x ≤ w →
      IsIso (R.absInc D p x w i k)) : lamp.cap.Firm where
  charge mem e _ _ _ := by
    have a := aim e mem (canon e)
    rw [h.pays a]
    exact (h ..).charge a _
  inc mem e e' le _ _ _ := by
    have b := aim e' mem (canon e')
    have a := aim e mem ((canon e').below le)
    rw [h.pays b, h.pays a]
    exact (h ..).rise a b le _
  rotate turn x y _ _ _ := by
    have a := aim_wall x (canon x)
    have b := aim_wall y (canon y)
    exact (h.pays a _).trans (((h ..).turn a b turn _).trans (h.pays b _).symm)
  wall {v d l r n x y w i j k} edge left right wl wr top xw yw hd m z := by
    have := iso wl top xw
    have s := canon top
    have a := aim_wall left (s.below xw)
    have b := aim_wall right (s.below yw)
    let F := R.absInc D (v.wall d l r) x w i k
    let G := R.absInc D (v.wall d l r) y w j k
    have B := h d hd m n
    have charge := B.charge a z
    refine ⟨_, charge.pull (inv F), (charge.pull_inv F).trans (h.pays a _).symm,
      Eq.trans (funext fun N => ?_) (h.pays b _).symm⟩
    exact B.through a b (aim_wall wl (s.below xw)) (aim_wall wr (s.below yw))
      (aim_wall top s) edge xw yw ((inv F).h.obj (G.h.obj N)) N ⟨F.hCounit.app _⟩ z

end Lantern.Lit
end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
