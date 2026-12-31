module

public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Remarkable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.SpiralConcrete
public import OAI.NumberTheory.Langlands.Reamp

/-!
# Joint calendar

Common filter over era parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

class Zenith extends DayKit where
  [brew : Brew]
  [blend : Blend]
  [threaded : Threaded]
  [reamp : Reamp.{0}]
  [stab : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers]

attribute [instance] Zenith.brew Zenith.blend Zenith.threaded Zenith.reamp Zenith.stab

variable [Zenith]

structure HalfDay where
  F : Type
  [field : Field F]
  [number : NumberField F]
  g : Config F
  [big : g.ValidBig]
  W : Hanger g
  [ex : W.toOlympus.Remarkable]
  r : Wall.Reservoir
  d : Daylight g.setup

namespace HalfDay

attribute [instance] field number big ex

omit [Zenith] in
lemma hd {F : Type} [Field F] [NumberField F] (g : Config F) : 0 < g.setup.clock.totalDim := by
  have hn := g.hn
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨.inl (.inr (g.pos 0)), Finset.mem_univ _, show 0 < g.n - 1 from by omega⟩

abbrev day (t : HalfDay) : Day :=
  ⟨t.F, t.g.setup, t.W.toPalace, hd t.g, t.r, t.d⟩

abbrev c (t : HalfDay) := t.day.c

def season : Filter HalfDay where
  sets := {s | ∀ᶠ r in Wall.Reservoir.wellspring.full,
    ∀ (F : Type) [Field F] [NumberField F] (g : Config F) [g.ValidBig]
      (W : Hanger g) [W.toOlympus.Remarkable],
      ∀ᶠ d in atBot, (⟨F,g,W,r,d⟩ : HalfDay) ∈ s}
  univ_sets := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ _ _ _ _ _ _ _ => Eventually.of_forall fun _ => trivial
  sets_of_superset h k := by
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact h.mono fun _ v _ _ _ g _ W _ => (v _ g W).mono fun _ x => k x
  inter_sets h k := by
    simp only [Set.mem_ofPred_eq] at h k ⊢
    exact (h.and k).mono fun _ v _ _ _ g _ W _ => (v.1 _ g W).and (v.2 _ g W)

theorem eventually_iff {P : HalfDay → Prop} :
    (∀ᶠ t in season, P t) ↔ ∀ᶠ r in Wall.Reservoir.wellspring.full,
    ∀ (F : Type) [Field F] [NumberField F] (g : Config F) [g.ValidBig]
      (W : Hanger g) [W.toOlympus.Remarkable],
      ∀ᶠ d in atBot, P ⟨F,g,W,r,d⟩ := Iff.rfl

theorem tendsto_day : Tendsto day season Day.daytime := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [eventually_iff]
  filter_upwards [Day.eventually_iff (P := (· ∈ s)) |>.mp hs] with r hr F _ _ g _ W _
  exact hr _ _ W.toPalace (hd g)

end HalfDay
end OAI.NumberTheory.Langlands.ArithmeticShtukas
