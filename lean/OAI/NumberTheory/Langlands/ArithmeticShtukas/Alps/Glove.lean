module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Blizzard
public import OAI.NumberTheory.Langlands.Breaker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AuroraKit.Aurora

/-! Both sleeve widths get absolute matching, including on thin words. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Timbral Flares Lander Rise Ember Dust
variable {H : Fleet B.rates p}
variable {R : t.DayRights s l y H}


namespace Arena

abbrev aperture (a : Arena x t s U f D ι) (i) := (a.j.level i).val

structure Chilly (a : Arena x t s U f D ι) (R : t.DayRights s l y H) : Prop
    extends a.Ground where
  cover : Covers x a.deck a.aperture
  freeze {e n} : a.seen e n →
    Gentle U (x.mist (drizzle R) f a.r e n) a.aperture

omit [VelocityKit] in
lemma factor_aperture (i : I) (z μ : ℝ) :
    a.j.factor i * z / μ = z * a.aperture i / (x.W i * μ) := by
  have w : a.j.factor i = a.aperture i / x.W i := by
    unfold aperture
    cases a.j with
    | bare => exact (div_self (x.base.width_pos i).ne').symm
    | paid => rfl
  rw [w,mul_comm _ z,← mul_div_assoc,div_div]

end Arena

variable [CableKit] [SundayKit] [SprintKit] [ChartKit] [Vacuum.SlimKit]

lemma suffices_winter {d : Deck U} {e n} (w : x.Wide U)
    (q : x.Status t f d r) (k : x.PageOK m e d n) :
    Ember.Saturated R U f r n :=
  saturated R w q k (tug m) (fun _ _ => 1)

variable [JacketKit] [AddCommGroup D] [Module ℚ D]

lemma Story.chilly (q : Story (drizzle R) R a) : a.Chilly R := by
  have g := q.ground
  have w := Ember.span g.span
  cases q with
  | bare =>
    refine ⟨g,⟨w,fun _ => le_rfl,.inl rfl⟩,fun se => ?_⟩
    exact Ember.Saturated.base (suffices_winter g.span g.status (g.ok se))
  | paid M p k h =>
    have eq : (p.paid k h).aperture = k.H := by
      funext i
      exact congrArg Subtype.val (Cloud.normalize_pos ((k.x.base.width_pos i).trans_le (h.high.tall i)))
    refine ⟨g,?_,fun se => ?_⟩
    · rw [eq]
      exact ⟨w,h.high.tall,.inr h.high.frozen⟩
    · rw [eq]
      exact se.gentle

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
