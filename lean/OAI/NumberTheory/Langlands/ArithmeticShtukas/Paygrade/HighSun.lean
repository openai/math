module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Meridian
public import OAI.NumberTheory.Langlands.Evening
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Visit.OK.Bank
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.ArcRYScale

/-!
## Visit eligibility

Families of visits. Given a donor visit whose config is allowed, and
absolute colors compatible at this visit that span, we get eligibility
for a palette at any twilight sunset.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Wall

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

open Supply FieldSetup Scope.Quake Sunset.Tables

namespace Paygrade
variable {f r : Fold g.d.Leg} {X Y : Col → g.clock.Color} {c d : Face}

lemma spans_fold (p : Nat.Primes) (f : Fold g.d.Leg)
    (sur : Function.Surjective (g.clock.polar fun a : c => X a)) :
    Function.Surjective (g.clock.polar fun a : c => g.clock.fold p f (X a)) := by
  intro y
  let y' : g.clock.Jump → ℝ :=
    fun j => y j * (p : ℝ) ^ g.clock.extend f.turn j.1
  have nz : (p : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  obtain ⟨x, hx⟩ := sur y'
  refine ⟨x, ?_⟩
  ext j
  rw [g.clock.polar_fold f (fun a : c => X a) p.prop.pos, hx]
  exact mul_div_cancel_right₀ _ (zpow_ne_zero _ nz)

lemma compass_basis (l : g.setup.Scope p) (f r : Fold g.d.Leg)
    (sur : Function.Surjective (g.clock.polar fun a : c => X a)) :
    ∃ M, (compass l f r X c).Basis M := by
  obtain ⟨M, h⟩ := ArcRY.uniform_axes g.setup.clock (spans_fold p f sur)
    (f := pure ()) tendsto_const_nhds
  obtain ⟨_, hx⟩ := h.exists
  exact ⟨M, (g.ripple l f r).axes_basis (s := (site l f r X).sched) _ hx⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

lemma eligible (l : g.setup.Scope p) (floor : ℕ) {v : Visit g K}
    (ok : v.OK) (hp : p = v.d.p)
    (fit : ∀ a ∈ c, v.Fits (X a)) {j : ℕ} (hs : c.slots = {j})
    (sur : Function.Surjective (g.clock.polar fun a : c => X a)) :
    Eligible (l.twilight floor) v.l v.r X c := by
  have ha : (site l v.l v.r X).Fits c := ok.fits l hp fit
  have ne : c.Nonempty := by
    have h : j ∈ c.slots := hs.symm ▸ Finset.mem_singleton_self _
    obtain ⟨a, ha, _⟩ := Finset.mem_image.mp h
    exact ⟨a, ha⟩
  have br := Table.brackets (q := g.ripple l v.l v.r) hs ha.legal rfl
  refine ⟨ha, ne, ok.twilight _ _, ok.divided _, br, ?_, ?_⟩
  · subst p; exact fit
  · intro eq
    obtain ⟨_, hb⟩ := compass_basis l v.l v.r sur
    exact dial_valid _ _ (by rw [eq]; rfl) ne br hb

end Paygrade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
