module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

/-!
# Pointwise scale flags

For the system values at the actual scales, `Tuned` certifies separation
and funding; `Grain` certifies power-of-two grids at every exponent we'll
need. Both apply to a single snapshot. Keep them distinct: one uses
separation, the other doesn't; several clients need separation but
not exact dyadics.

This lets raw-scale placement be exact (no detuning to a nearby
mesh), at the cost that the power arithmetic throughout this
chapter uses explicit exponents with rational coefficients. See the
two tactics `weave` for exponent comparisons and `grain` for dyadics.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Root

class Tuned (x : Root) : Prop where
  sep : Separated x.p
  funds : @Tropical.Funded x.calendar x.p x.tick

class TunedTable [Scale] [Params] : Prop where
  tuned : Ev i, (Root.system i).Tuned

end Root

theorem tune : WStep () (: Root.TunedTable) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [eventually_funded] with i h
  exact ⟨hp, h⟩

end

public meta section

open Lean Meta Elab Tactic Analysis.AsymptoticField Trop

private def extra (e : Expr) : MetaM (Array Expr) := do
  let_expr scalePower s a i := e | Pay.extra e
  return #[mkApp3 (mkConst ``scalePower_pos) s a i]

private def solveWeave (goal : Expr) (facts : Array Expr) : MetaM Expr := do
  for id in (← getLCtx).getFVarIds.reverse do
    let_expr Root.Tuned x := ← instantiateMVars (← id.getType) | continue
    if x.hasMVar then continue
    let values := #[
      mkApp (mkConst ``Root.calendar) x, mkApp (mkConst ``Root.p) x,
      mkApp2 (mkConst ``Root.Tuned.sep) x (.fvar id),
      mkApp2 (mkConst ``Root.Tuned.funds) x (.fvar id)]
    return ← values.foldr (fun v rest => do
      withLetDecl `inst (← inferType v) v fun y => do
        mkLambdaFVars #[y] (← rest) (usedLetOnly := true)) (BankTac.prove goal facts)
  proveWith goal facts extra `pay

elab &"weave" args:(tropArgs)? : tactic =>
  closeMainGoalUsing `weave fun goal _ => do
    solveWeave goal (← elabFacts args)

end

/-!
## Powers are exact dyadics

`Dyad` means precisely a power of two (possibly negative exponent).
The `Grain` flag ensures power-of-two property whenever queried in
our power language. Thus meshes can be set exactly with no rounding.
Use the `grain` tactic for this.
-/

@[expose] public noncomputable section

def Dyad (u : ℝ) : Prop := ∃ z : ℤ, u = (2 : ℝ) ^ z

namespace Dyad

theorem bits {u : ℝ} (h : Dyad u) (hu : 1 ≤ u) : ∃ n : ℕ, u = (2 : ℝ) ^ n := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z.toNat, by
    have : 0 ≤ z := not_lt.mp (fun e => hu.not_gt (zpow_lt_one_of_neg₀ (by norm_num) e))
    rw [← zpow_natCast, Int.toNat_of_nonneg this]⟩

theorem one : Dyad 1 := ⟨0, (zpow_zero _).symm⟩

theorem two : Dyad 2 := ⟨1, (zpow_one _).symm⟩

theorem inv {u : ℝ} (h : Dyad u) : Dyad u⁻¹ := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, (zpow_neg _ _).symm⟩

theorem mul {u v : ℝ} (h : Dyad u) (k : Dyad v) : Dyad (u * v) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨a + b, (zpow_add₀ two_ne_zero _ _).symm⟩

theorem div {u v : ℝ} (h : Dyad u) (k : Dyad v) : Dyad (u / v) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

theorem zpow {u : ℝ} (h : Dyad u) (z : ℤ) : Dyad (u ^ z) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a * z, (zpow_mul _ _ _).symm⟩

theorem pow {u : ℝ} (h : Dyad u) (n : ℕ) : Dyad (u ^ n) := by
  rw [← zpow_natCast]
  exact h.zpow _

end Dyad

open Separate
namespace Root

class Grain (x : Root) : Prop where
  enough (a : Mon) (h : a.weight ≤ limit) : Dyad (x.power (a.eval x.p))

class GrainTable [Scale] [Params] : Prop where
  grain : Ev i, (Root.system i).Grain

end Root

private theorem rational (p : Params) (a : Mon) : ∃ r : ℚ, (r : ℝ) = a.eval p := by
  have words (w : Word) : ∃ r : ℚ, (r : ℝ) = w.eval p := by
    induction w with
    | nil => exact ⟨1, Rat.cast_one⟩
    | cons d t ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨(p.K d.1 : ℚ) ^ d.2 * b, ?_⟩
      rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, hb]; rfl
  obtain ⟨r, hr⟩ := words a.word
  refine ⟨r * ((a.coeff.pos - (a.coeff.neg : ℚ)) / a.coeff.den), ?_⟩
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast,
    Rat.cast_natCast, hr]
  rfl

theorem grains : WStep (DyadicScale) (: Root.GrainTable) := by
  filter_upwards with p
  intros
  constructor
  suffices Ev i, ∀ a : Mon, a.weight ≤ limit → Dyad (scalePower (a.eval p) i) from
    this.mono fun _ h => ⟨h⟩
  exact (Mon.finite limit).eventually_all.mpr fun a _ => by
    obtain ⟨q, hq⟩ := rational p a
    rw [← hq]
    exact DyadicScale.holds_two_zpow _

end

/-! ## Certificates

Normalize the exponent and use `Grain` termwise.
-/

open Separate
namespace GrainTac

@[expose] public noncomputable section

def small (f : Poly) := f.all fun a => a.weight.ble limit

private theorem valid (x : Root) [x.Grain] (f : Poly) (h : small f) :
    Dyad (x.power (f.eval x.p)) := by
  induction f with
  | nil =>
    rw [Poly.eval, Root.power, @scalePower_zero x.calendar]
    exact Dyad.one
  | cons a t ih =>
    obtain ⟨ha, ht⟩ : a.weight ≤ limit ∧ small t := by
      simpa only [small, List.all_cons, Bool.and_eq_true, Nat.ble_eq] using h
    rw [Poly.eval, Root.power, @scalePower_add_apply x.calendar]
    exact Dyad.mul (Root.Grain.enough a ha) (ih ht)

def ok (a : Code) := a.ok && small a.poly

theorem power (x : Root) [x.Grain] (a : Code) (h : ok a) :
    Dyad (x.power (a.val x.p)) := by
  obtain ⟨hok, hs⟩ := Bool.and_eq_true_iff.mp h
  rw [← a.sound hok]
  exact valid _ _ hs

theorem rpow (x : Root) [x.Grain] (a b : Code) (h : ok (a.mul b)) :
    Dyad (x.power (a.val x.p) ^ b.val x.p) :=
  (congrArg Dyad (Real.rpow_mul (@Scale.pos x.calendar x.tick).le _ _)).mp
    (power x (a.mul b) h)

theorem number (k : ℕ) : Dyad ↑(2 ^ k : ℕ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact Dyad.two.pow _

end

public meta section
open Lean Meta

private def app (n : Name) (xs : Array Expr) := mkAppN (mkConst n) xs

private def exponent (a : Expr) : MetaM Expr := do
  Build.closeCode (← (Build.reify (.sep Build.ops) a).run' {})

private def expand (a : Expr) : MetaM Expr :=
  whnfHeadPred a fun f => return ! [
    ``OfNat.ofNat, ``scalePower, ``Inv.inv, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow].any (f.isAppOf ·)

private partial def solve (r h a : Expr) : MetaM Expr := withIncRecDepth do
  let yes ← mkEqRefl (mkConst ``Bool.true)
  match_expr ← expand a with
  | OfNat.ofNat _ n _ =>
    if let some k := n.rawNatLit? then
      if k == 1 then return mkConst ``Dyad.one
      if k.log2 < 1024 && k == 2 ^ k.log2 then return app ``number #[mkRawNatLit k.log2]
    throwError "expected small power of two"
  | Inv.inv _ _ x => return app ``Dyad.inv #[x, ← solve r h x]
  | HMul.hMul _ _ _ _ x y => return app ``Dyad.mul #[x, y, ← solve r h x, ← solve r h y]
  | HDiv.hDiv _ _ _ _ x y => return app ``Dyad.div #[x, y, ← solve r h x, ← solve r h y]
  | HPow.hPow _ β _ _ x t =>
    if ← isDefEq β (mkConst ``Nat) then
      return app ``Dyad.pow #[x, ← solve r h x, t]
    let_expr scalePower _ s _ := ← expand x | throwError "expected power base"
    return app ``rpow #[r, h, ← exponent s, ← exponent t, yes]
  | scalePower _ t _ => return app ``power #[r, h, ← exponent t, yes]
  | _ => throwError "expected monomial, got{indentExpr a}"

open Elab Tactic

/-- Prove `Dyad` (a power of two). Needs `[x.Grain]` locally.

* `scalePower`, or real powers thereof, with exponents as for `separate`
  (moderate inputs including powers and polynomial expansions);
* small positive integer dyadic literals;
* multiplication, division, inversion, natural powers. -/
elab &"grain" : tactic =>
  closeMainGoalUsing `grain fun goal _ => do
    let target ← instantiateMVars goal
    let_expr Dyad a := target | throwError "expected Dyad"
    for id in (← getLCtx).getFVarIds.reverse do
      let_expr Root.Grain x := ← instantiateMVars (← id.getType) | continue
      if x.hasMVar then continue
      let pf ← solve x (.fvar id) a
      Meta.check pf
      unless ← isDefEq target (← inferType pf) do
        throwError "wrong type (wrong Root?)"
      return pf
    throwError "need local [x.Grain]"

end
end GrainTac

end StableCascade.MemoryGeometry

open StableCascade.MemoryGeometry

example (x : Root) [x.Grain] : Dyad (4 / (x.mesh .ord) * x.w ^ (0.82 : ℝ) * 128) := by
  grain

end OAI.MathematicalPhysics.NavierStokes
