module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Rim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Seesaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Cameo
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Seesaw.Penalty

/-!
# Coupling wages to epic blockage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin

open scoped Ac
open LatticeModifications Place Coat Display Supply PIT Alps Seesaw

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop}
variable {I : Type} {x : Rise l y I} {i : I}
variable (q : t.Twin s (x.host i)) (j : x.Season)

private theorem tick (X) :
    (j.lamp t i).film.depth X =
      (t.clock (x.dBand i) x.cabin (j.level i) (x.W i)).app X := by
  cases j with
  | paid => rfl
  | bare =>
      let := (t.yearLens (x.dBand i) x.cabin).qLinear
      exact ((t.yearLens (x.dBand i) x.cabin).A.scalar_kill (Cloud.normalize (x.W₀ i)) X).symm

local notation "w" => j.level i

structure Sheet (v : PIT.Grade) where
  hot : Sb ((q.D.eye w).eval (q.gearD.v v))
  cold : Sb ((q.D.eye w).eval (q.gearD.v v))

variable {q j}
variable {u v z : PIT.Grade}

def Sheet.prices (r : q.Sheet j v) : Prices (j.lamp t i).film :=
  ⟨_,r.hot,r.cold⟩

@[instance_reducible]
def Sheet.pane (r : q.Sheet j v) : Pane r.prices (q.solar w (x.W i)) where
  native := _
  q := q.CD.cameo (q.D.eye w).eval v
  room := _
  wash := (q.film w).wash (q.CD.B.v v)
  same := t.epProbe_scale q.valid (x.dBand i) x.cabin q.z
  depth := by
    erw [tick]
    exact (Probe.book (fun _ : Unit => t.epProbe q.valid (x.dBand i) x.cabin q.z)
      w (x.W i)).follows () (q.CD.B.v v)

private theorem roof (r : q.Sheet j v) : r.pane.roof = q.coping w true v :=
  congrArg ((q.film w).wash (q.CD.B.v v)) (q.CD.cameo_pull (q.D.eye w).eval v ⊤)

private theorem floor (r : q.Sheet j v) : r.pane.floor = q.coping w false v :=
  congrArg ((q.film w).wash (q.CD.B.v v)) (q.CD.cameo_pull (q.D.eye w).eval v ⊥)

variable (q j) in
abbrev pulls (f : q.Oar u) (e : v + u = z) :=
  (q.film w).sp (q.D.B.F.map (tLUnit _).inv ≫ₐ f.act e ≫ₐ q.D.B.F.map (tLUnit _).hom)

private theorem obstacle (f : q.Oar u) (ok : (q.ink w).ok f.arr)
    (e : v + u = z) (r : q.Sheet j v) (t : q.Sheet j z) :
    obstruction r.pane t.pane (q.pulls j f e) =
      q.blockage w (x.W i) v (q.reach w f) := by
  subst z
  rw [obstruction, blockage, length_defect]
  erw [roof, roof, floor, pulls, sp_tap q w v f ok]
  rfl

def Sheet.quota (r : q.Sheet j v) := gap r.pane.hot r.pane.cold

/-- A blockage estimate suffices to pay both sheets with the tap. -/
theorem CanRow.row {α ε : ℝ} {d : Coin q.D.B (q.gearD.v u)}
    (a : q.CanRow w (x.W i) α ε v d) (ha : 0 < α)
    (e : v + u = z) (r : q.Sheet j v) (t : q.Sheet j z) (n : ℕ) :
    ∃ f : q.Oar u,
      q.CD.Rep (Car.mk (d ≫ₐ q.D.B.F.map (tLUnit _).inv)) f ∧
      (q.ink w).ok f.arr ∧
      max r.quota t.quota ≤
        (penalty r.prices t.prices n + n * (ε / α)) +
          flow r.pane t.pane (q.pulls j f e) := by
  obtain ⟨f,rep,ok,cover⟩ := a
  refine ⟨f,rep,ok,(balances _ _ _ _).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' ha).mpr ?_) (Nat.cast_nonneg n))) le_rfl)⟩
  rw [obstacle f ok]
  exact cover

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
