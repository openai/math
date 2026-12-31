module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Partners
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Late
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn

/-!
# Absolute and high hover
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter _root_.Topology LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {U : UFrame I} {x : Ramp g.clock I}

open Dawnfold
variable {p : Nat.Primes}

def Visit.hover (v : Visit g K) (x : Ramp g.clock I) (l : g.setup.Scope p)
    (J : g.d.Leg → Bool) : Hover l I where
  rig := g.rig l J v.l v.r Unit
  base i := g.bankVisit l v (x.colors i)
  mist := g.mist p J v.l

def LongVisit.hover (v : LongVisit g K I) (x : Ramp g.clock I)
    (l : g.setup.Scope p) : Hover l I where
  rig := g.drive l Unit v.k
  base i := g.plainLag l (v.k i) (g.clock.fold v.d.p (v.fold i) ∘ x.colors i)
  mist := g.lids p


namespace LongVisit

variable (v : LongVisit g K I) (x) (l : g.setup.Scope p)

def beat (i : I) (n : ℤ) (a : g.d.High) : ℤ :=
  v.k i a + n

lemma lift_hover (i n) :
    (v.hover x l).lift i n =
      g.plainLag l (v.beat i n) (g.clock.fold v.d.p (v.fold i) ∘ x.colors i) := by
  by_cases h : n = 0
  · subst n
    have : v.beat i 0 = v.k i := by ext; simp [beat]
    rw [this]; rfl
  have e : Config.Artificial.turn (v.hover x l).active ((v.hover x l).k i) n =
      (g.d.highFold (v.beat i n)).turn := by
    funext a
    cases a with
    | inl a => change (0:ℤ) + 0 = 0; rfl
    | inr a => rfl
  rw [Hover.lift,ite_eq_right h,Config.Artificial.tones,e]
  rfl

variable {v x}

lemma Swing.beat_nonneg (h : v.Swing U x) :
    ∀ᶠ j in (later U).f, 0 ≤ v.beat j.1 j.2 := by
  change ∀ᶠ i in U.f, ∀ᶠ n in Night.f, 0 ≤ v.beat i n
  filter_upwards [h.nonneg] with i hi
  filter_upwards [night_late (eventually_ge_atTop 0)] with n hn
  exact fun a => add_nonneg (hi a) hn

lemma Swing.lifted_fitting (h : v.Swing U x) (hp : p = v.d.p) :
    Terrain.Fitting (later U) x.shape (v.hover x l).lifted := by
  subst p
  unfold Hover.lifted
  simp_rw [lift_hover]
  apply Config.plainLag_fitting l h.beat_nonneg
  intro c hc
  obtain ⟨z,hz,t⟩ := h.all c hc
  exact ⟨_,hz,t.comp (earlier U).tendsto'⟩

end LongVisit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
