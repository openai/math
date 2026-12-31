module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Drum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Badge
import OAI.NumberTheory.Langlands.Wires.PeriodOps
import OAI.NumberTheory.Langlands.Wires.PeriodSplit

/-!
## Clearing the reverse toll
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications PIT Supply Filter Reservoir
open scoped Ac

private lemma trail_core (A : Cloud) {X Y : A.N} {r : A.S.Region} (hr : A.S.Bank r)
    {f : A.W.Mat X Y} {p : A.W.Mat Y Y} (hf : A.R.stored.Supports r f)
    (hp : A.R.stored.Supports r p) {t : ℝ} (h : A.W.Period p t) :
    ∃ n : A.W.Mat X X, ∃ g : A.W.Mat X Y,
      A.R.stored.Supports r n ∧ A.R.stored.Supports r g ∧
      A.W.Period n t ∧ f ≫ₐ p = n ≫ₐ g := by
  have : ∃ n : A.W.Mat X X, A.R.stored.Supports r n ∧ A.W.Period n t := by
    obtain ⟨a,ha⟩ := hr
    obtain ⟨u,hu⟩ := A.W.exists_period X t
    exact ⟨_, (A.R.stored.supports_move a u).mono ha, hu.move A.R _⟩
  obtain ⟨n,hn,pe⟩ := this
  obtain ⟨g,e⟩ := pe.factor_left (h.delay.before f)
  refine ⟨n,g,hn,?_,pe,e.symm⟩
  intro a b hab
  have v := hf.seq hp
  rw [← e] at v
  have eq := v hab
  rw [Stored.move_seq, Stored.move_seq, hn hab] at eq
  exact (pe.move A.R b).reaches.cancel eq

private lemma step (A : Cloud) [QLinear A.C] {X Y : A.bench.N} {r}
    (hr : A.bench.S.Bank r) {f : A.bench.Arr X Y} {p : A.bench.Arr Y Y}
    (hf : A.bench.s.Supports r f) (hp : A.bench.s.Supports r p)
    {t : ℝ} (h : period A p t) :
    ∃ n : A.bench.Arr X X, ∃ g : A.bench.Arr X Y,
      A.bench.s.Supports r n ∧ A.bench.s.Supports r g ∧
      period A n t ∧ f ≫ₐ p = n ≫ₐ g :=
  trail_core A.center hr hf hp h

open Bench Thread

variable {I : Type} {R : River I} {U : UFrame I}
    {x y : R.thread U} {t : ℝ}

lemma stamp_iff_period {p : Arr y y} :
    Stamp R U p t ↔ ∀ᶠ i in U.f, period (R.A i) (p i) t :=
  Iff.rfl

lemma trail {r : Lot R} (hr : ∀ᶠ i in U.f, (R.bench i).S.Bank (r i))
    {f : Arr x y} {p : Arr y y} (hf : Supported r f) (hp : Supported r p)
    (h : Stamp R U p t) :
    ∃ n : Arr x x, ∃ g : Arr x y,
      Supported r n ∧ Supported r g ∧ Stamp R U n t ∧
      ∀ᶠ i in U.f, f i ≫ₐ p i = n i ≫ₐ g i := by
  have m := (((hr.and hf).and hp).and (stamp_iff_period.mp h)).mono fun i h =>
    step (R.A i) h.1.1.1 h.1.1.2 h.1.2 h.2
  obtain ⟨n,m⟩ := U.eventually_exists.mp m
  obtain ⟨g,m⟩ := U.eventually_exists.mp m
  exact ⟨n,g,m.mono (fun _ => And.left), m.mono (fun _ a => a.2.1),
    stamp_iff_period.mpr (m.mono (fun _ a => a.2.2.1)), m.mono (fun _ a => a.2.2.2)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
