module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mild
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Port
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Visit.OK.Bank
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Long
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Fixes.Match
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
Persistent port climates for mild counties, with matching to the
Year visit.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace County

variable {c : County g K I} {x : Ramp g.clock I} {a : AbsPlan g K}

lemma Stable.abs (h : (absolute a).Stable U) : a.OK := h

lemma Stable.longPlan {b : LongPlan g K I} (h : (long b).Stable U) : b.Taut U := h

lemma Stable.port_nonempty (h : c.Stable U) : Nonempty c.Port := by
  cases c with
  | absolute => exact ⟨.absolute _ AbsPlan.visit_mem⟩
  | long =>
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h.longPlan.ne
    exact ⟨.long v hv⟩

lemma Stable.good (h : c.Stable U) (w : c.Port) : w.d.p ∉ g.S₀ := by
  cases w with
  | absolute _ hv => exact (h.abs.visit hv).good
  | long v hv => exact (h.longPlan.visits v hv).good

variable (l : g.setup.Scope p)

lemma Stable.bank_port (h : c.Stable U) (w : c.Port) (hp : p = w.d.p)
    (he : l.theta = g.frob w.d.F) (x : Ramp g.clock I) :
    ∀ᶠ i in U.f, g.BankMatches l (w.stop i) (x.colors i) (w.terrains l x i) := by
  cases w with
  | absolute => exact .of_forall fun _ => rfl
  | long v hv =>
    change p = v.d.p at hp
    subst p
    exact (h.longPlan.visits v hv).restores.mono fun _ hi => hi.bankMatches l he _

lemma Mild.abs_fits (h : (absolute a).Mild U x) :
    ∀ᶠ i in U.f, ∀ b ∈ x.shape, a.Fits (x.colors i b) := by
  refine (eventually_all_finset _).mpr fun b hb => ?_
  obtain ⟨_,hy,e⟩ := h.all b hb
  exact e.mono fun i hi => (show a.Fits (x.col b i) from hi.symm ▸ hy)

lemma Mild.fitting (h : c.Mild U x) (w : c.Port) (hp : p = w.d.p) :
    Terrain.Fitting U x.shape (w.terrains l x) := by
  cases w with
  | @absolute a v hv =>
    have k : ∀ b ∈ x.shape, a.Color U (fun i => x.colors i b) := h.all
    unfold AbsPlan.Color at k
    choose! y hy e using k
    exact (h.stable.abs.visit hv).fitting l hp (fun b hb => (hy b hb).visit hv) e
  | long v hv =>
    change p = v.d.p at hp
    subst p
    exact Config.plainLag_fitting l
      ((h.stable.longPlan.visits v hv).pos.mono fun _ hi j => (hi j).le)
      (fun b hb => h.all b hb v hv)

lemma Mild.regular_year (h : c.Mild U x) :
    ∀ᶠ i in U.f, ∀ b ∈ x.shape, g.d.Regular g.clock (x.colors i b) := by
  obtain ⟨w⟩ := h.stable.port_nonempty
  cases w with
  | absolute => exact h.abs_fits.mono fun _ hi b hb => (hi b hb).vista.range.regular
  | long v hv =>
    refine (eventually_all_finset _).mpr fun b hb => ?_
    have k := h.stable.longPlan.visits v hv
    -- As in LongVisit.OK.regular
    filter_upwards [(h.all b hb v hv).range, k.pos, k.mono] with i hr hn hm
    have hi := hr.regular.shift_highLag (fun a => (hn a).le) hm v.d.p
    rw [← Lists.lag_highFold, LongVisit.fold, ClockData.shift_fold] at hi
    exact hi

lemma Stable.port_ok (h : c.Stable U) (w : c.Port) :
    ∀ᶠ i in U.f, (w.stop i).OK := by
  cases w with
  | absolute v hv => exact .of_forall fun _ => h.abs.visit hv
  | long v hv =>
    have k := h.longPlan.visits v hv
    filter_upwards [k.pos, k.mono] with i hn hm
    have hi : g.d.Alcove (v.fold i) := Lists.alcove_highFold (fun a => (hn a).le) hm
    exact ⟨k.good,hi,hi,.inl rfl⟩

lemma Mild.port_fits (h : c.Mild U x) (w : c.Port) :
    ∀ᶠ i in U.f, ∀ b ∈ x.shape, (w.stop i).Fits (x.colors i b) := by
  cases w with
  | absolute _ hv => exact h.abs_fits.mono fun _ hi b hb => (hi b hb).visit hv
  | long v hv =>
    refine (eventually_all_finset _).mpr fun b hb => ?_
    filter_upwards [(h.all b hb v hv).range] with i hr
    exact Or.inl ⟨hr.regular.strict, hr.spread⟩

end County
end OAI.NumberTheory.Langlands.ArithmeticShtukas
