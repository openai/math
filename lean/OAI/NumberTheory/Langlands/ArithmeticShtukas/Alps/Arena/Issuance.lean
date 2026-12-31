module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Solenoid
public import OAI.NumberTheory.Langlands.Keep
import OAI.NumberTheory.Langlands.Windward
import OAI.NumberTheory.Langlands.Mesh
import OAI.NumberTheory.Langlands.WideEstimate

/-!
# Issuance with two loss tests

As in `Manor/Promises`, but with a weaker issuance hypothesis: the projection
need only be honored if it passes both the original loss test and a second
test directly at the wider level, with that level's scaling factor.

Our goal is to clear in a bare arena while securing unit credentials
in a wider paid arena — motivated e.g. by the compatibility pressure
in Paper 5 1587–1634 (not the same construction or
generality). This file handles one arena at a time.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

set_option autoImplicit false

-- Avoid deep unfolding (as in PM).
attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}]

private theorem reduction_self (C : Cloud) {v : {x : ℝ // 0 < x}} (X : C.N)
    (q : Sb (C.W.aperture v X)) : pmReduce C le_rfl X q = q := by
  rw [pmReduce, C.W.down_refl, Mor.aid_push, OrderIso.symm_apply_apply]

variable [Serre.Available.{0}] [Brew] [Blend] [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable {a : Arena x t s U f D ι} {G : I → ℝ}

/-- Wide counterpart of `loss`. The self-reduction is included to line up
literally with `loss` when at season `.paid G`. -/
@[expose] public def Trigger.wideLoss (b : a.Trigger G) (e : Bool) (spin : x.Orbit) (i : I) :=
  let level := Cloud.normalize (G i)
  let film := a.pmView e spin i level
  gap (a.pmScreen e spin i level (deg (b.Y i)))
    (pmReduce (a.pmLook e spin).lens.A le_rfl _
      ((film.sp (b.pr i)).push (film.wash _ (b.cut i))))

/-- Second loss test; same marker scale but priced with `(.paid G).factor`. -/
@[expose] public def Trigger.WideSpec (b : a.Trigger G) : Prop :=
  ∀ e spin, Tendsto
    (fun i => (Rise.Season.paid G : x.Season).factor i *
      b.wideLoss e spin i / a.old.st.unit b.m i)
    U.f (𝓝 0)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private theorem price_formula (j : x.Season) (i : I) :
    j.factor i = (j.level i).val / (Cloud.normalize (x.W₀ i)).val := by
  cases j with
  | bare => exact (div_self (Cloud.normalize _).property.ne').symm
  | paid => rfl

omit [AddCommGroup D] in
private theorem reprice {marker : I → Marker} {u v : I → ℝ}
    (j : x.Season) (small : a.Dusted marker u)
    (hn : ∀ i, 0 ≤ v i)
    (h : ∀ᶠ i in U.f, (j.level i).val * v i ≤ (a.j.level i).val * u i) :
    Tendsto (fun i => j.factor i * v i / a.old.st.unit marker i) U.f (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (.of_forall fun i =>
      div_nonneg (mul_nonneg (j.pos i).le (hn i)) (a.old.st.unit_pos _ _).le)
    (h.mono fun i hi => div_le_div_of_nonneg_right ?_ (a.old.st.unit_pos _ _).le)
  rw [price_formula, price_formula, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hi (Cloud.normalize _).property.le

namespace Regatta

variable (z : a.Regatta) (w : a.Wider G) (e : Bool) (spin : x.Orbit) (i : I)

-- As in Launch, compare loss to head miss via the brace.
private theorem wide_loss_le (hi : z.Aligned i) :
    (Cloud.normalize (G i)).val * (z.trigger w).wideLoss e spin i ≤
    (a.j.level i).val * (z.miss e spin i + z.deficit w e spin i) := by
  refine le_trans ?_ (z.wide_miss_le w e spin i)
  refine mul_le_mul_of_nonneg_left ?_ (Cloud.normalize _).property.le
  erw [Trigger.wideLoss, reduction_self]
  exact (a.pmView e spin i (Cloud.normalize (G i))).pmMiss_cost
    (X := z.room i) (Y := (z.head i).wire) (Z := a.pmStem i (z.grade i))
    (z.short.pr i) (z.brace i hi) (z.pr_ink G i) (z.brace_ink G i hi)
    (z.rose_eq i hi) (z.stow w i) (z.brace_cap G i hi)

private theorem wide_spec (p : z.Alert) (misses : z.Misses) (widens : z.Widens w) :
    (z.trigger w).WideSpec := fun e spin =>
  reprice (.paid G) (Dusted.add (misses e spin) (widens e spin)) (fun _ => gap_nonneg ..)
    ((z.aligned p).mono fun i => z.wide_loss_le w e spin i)

end Regatta

/-- Compare `Manor/Promises` (`Manor.promises`). We ask for issuance
only when the query passes **both** tests. -/
public theorem Manor.promises_two_levels [VelocityKit.{0}] [OpenWater] [HarborCore]
    (h : a.Manor) (w : a.Wider G) (passes : a.Passes G)
    {P : a.Blossom}
    (issue : ∀ b : a.Trigger G, b.Lit w → b.WideSpec →
      ∃ u : b.Column, b.Clear u ∧ P b.m b.Y (b.payload u)) :
    a.Sprinkles G P := by
  intro b r d c challenge n
  let z : a.Regatta := ⟨b, d, c, r, n⟩
  have p : z.Alert := challenge
  -- PM's two negligible losses (as in `Promises`, `elevate`).
  have miss : z.Misses := by
    refine z.misses h.key p (z.prevails h p) ?_
    filter_upwards [p.fresh] with i hi
    exact ⟨KSkiff.hitch _ _ _ _ _ _ hi (h.key.aboard.full i).toGood⟩
  have widen := z.widens w (a.pmLeft w) h.key passes p
  -- One pair of accounts pays for each test.
  have lit := z.lit w h.key p miss widen
  obtain ⟨u, clear, ok⟩ := issue (z.trigger w) lit (z.wide_spec w p miss widen)
  -- Finish as in `launch`.
  obtain ⟨l, k⟩ := z.paid w u clear p
  exact ⟨_, (z.trigger w).screened u clear lit.fits, ok, _,
    fun j => ⟨z.legs w u clear j, l j⟩, k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
