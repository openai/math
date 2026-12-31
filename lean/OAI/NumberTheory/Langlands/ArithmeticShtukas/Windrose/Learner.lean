module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Doors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Gates
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Wages

/-!
# A cleared learner

One Spiral estate at a town hall, with payroll and funding
evidence. The learner does not yet fix the eventual
wage width multiplier.

A theorem about two learners, one on each side of
a form pair, produces matched learners on filming day.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Aero Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]

variable [Serre.Available.{0}] [HaveLocale]
open scoped Flume Shuttles
variable [Flume] [Shuttles] [Brew] [Blend] [Reamp.{0}]
variable [∀ R : Wall.Roster, Wall.WTProgram R]

variable {c : Census}

variable (W : Hanger g) (u : Townhall W.toAgora c)

structure Learner (B : Basic F g.n g.b) where
  e : Spiral g W.P W.T B
  o : (e.estate W u).Payroll
  funded : (e.estate W u).Funded
  accounts : (e.estate W u).Accounts o

namespace Learner
variable {W u} {B : Basic F g.n g.b} (L : Learner W u B)

abbrev estate := L.e.estate W u
abbrev galaxy := L.estate.galaxy
abbrev wage (c : Multiplier) := Aero.wage L.estate L.o c

include L in
lemma sunny : W.street.Sunny := L.funded.sunny

lemma comfort : L.estate.Comfort := L.funded.comfort

lemma near : L.estate.NearAccounts L.o := L.accounts.toNearAccounts

lemma horizontal : L.o.Horizontal := L.funded.motion.horizontal L.sunny L.accounts

end Learner

/-- Apply a two-learner exchange, selecting the other learner
at the matching contragredient roots. -/
theorem matched
    (total : ∀ B : Basic F g.n g.b, ∀ d : B.Garland, ∃ e : Spiral g W.P W.T B, e.toGarland = d)
    (paid : ∀ (B : Basic F g.n g.b) (e : Spiral g W.P W.T B), (e.estate W u).Funded)
    (B : Basic F g.n g.b) (e : Spiral g W.P W.T B) (m : Multiplier)
    (R : Wage W.street.D W.street.R → Wage W.street.D W.street.R → Prop)
    (sail : ∀ (Y : Learner W u B.mate) (X : Learner W u B), R (Y.wage m) (X.wage m)) :
    ∃ y : Estate W.street, ∃ ox oy,
      y.Comfort ∧ (e.estate W u).NearAccounts ox ∧ y.NearAccounts oy ∧
      Opposite y.galaxy (e.estate W u).galaxy ∧ R (wage y oy m) (wage (e.estate W u) ox m) := by
  obtain ⟨k,ke⟩ := total B.mate e.toGarland.mate
  obtain ⟨ox,hx⟩ := (paid B e).paid
  obtain ⟨oy,hy⟩ := (paid _ k).paid
  let X : Learner W u B := ⟨e, ox, paid _ e, hx⟩
  let Y : Learner W u B.mate := ⟨k, oy, paid _ k, hy⟩
  refine ⟨_,_,_,Y.comfort,X.near,Y.near,?_,sail Y X⟩
  intro q
  apply Extreme.Opposite.symm
  intro σ
  refine ⟨Equiv.refl _, fun i => ?_⟩
  change ‖(k.toGarland.roots q.d σ i : ℂ)‖ = ‖(e.toGarland.roots q.d σ i : ℂ)‖⁻¹
  rw [ke]
  exact (congrArg (‖·‖) (Units.val_inv_eq_inv_val (e.toGarland.roots q.d σ i))).trans (norm_inv _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
