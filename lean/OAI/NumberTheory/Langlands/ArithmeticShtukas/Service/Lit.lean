module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Fixed light; lamp filter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {P : Nat.Primes}

namespace Service

variable {A B : Face} {X : Col → g.clock.Color} {p : Spark g}

lemma spark_lights (P : Nat.Primes) (hp : p.Short) (le : p.face ⊆ B) :
    Lights (g := g) P p.face B p.colors where
  sub := le
  slots := by simp [Spark.face]
  range a _ := (hp.short a).range.mono (Lists.half_le_log P.prop.one_lt)
  spans := by
    have h : StarPower.Has p.colors p.star p.slot p.center := ⟨p.star.nameColor_name _⟩
    intro y
    obtain ⟨x, e⟩ := h.spans (F := p.face) (G := p.face) (by rfl) (by rfl) y
    rw [LinearMap.comp_apply] at e
    exact ⟨_, e⟩

lemma near_lights {col : I → Col → g.clock.Color}
    (h : ∀ b ∈ B, Tendsto (fun i => col i b) U.f (𝓝 (X b))) :
    Tendsto col U.f (nearLights (g := g) B X) :=
  tendsto_comap_iff.mpr (tendsto_pi_nhds.mpr (fun b => h b b.property))

structure Lamp (P : Nat.Primes) (U : UFrame I) (A B : Face)
    (k : I → g.d.High → ℤ) (col : I → Col → g.clock.Color) : Prop where
  lights : ∃ X, Lights (g := g) P A B X ∧
    Tendsto col U.f (nearLights (g := g) B X)
  nonneg : ∀ᶠ i in U.f, 0 ≤ k i

variable {k : I → g.d.High → ℤ} {col : I → Col → g.clock.Color}

lemma spark_lamp (P : Nat.Primes) (hp : p.Short) (le : p.face ⊆ B)
    (k0 : ∀ᶠ i in U.f, 0 ≤ k i) :
    Lamp (g := g) P U p.face B k (fun _ => p.colors) :=
  ⟨⟨_, spark_lights P hp le, near_lights fun _ _ => tendsto_const_nhds⟩, k0⟩

lemma Lamp.pull (h : Lamp (g := g) P U A B k col)
    {f : J → I} (hf : Tendsto f V.f U.f) :
    Lamp (g := g) P V A B (k ∘ f) (col ∘ f) := by
  obtain ⟨⟨_, l, t⟩, k0⟩ := h
  exact ⟨⟨_, l, t.comp hf⟩, hf.eventually k0⟩

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {D : Depot L}
variable {Q : Service g.setup L P} {a : Q.film.Tariff D}

lemma LagLodge.coupon (h : Q.LagLodge a) (b : Lamp (g := g) P U A B k col) :
    ∃ M, ∀ᶠ i in U.f, ∀ w ≥ 1,
      a.Coupon (g.clock.totalDim / 2) M A B (g.plainLag Q.scope (k i) (col i)) w := by
  obtain ⟨⟨_, l, t⟩, k0⟩ := b
  obtain ⟨M, m⟩ := h l
  refine ⟨M, ?_⟩
  filter_upwards [t.eventually m, k0] with i coupon ok w hw using coupon _ w ok hw

lemma LagLodge.uniform (h : Q.LagLodge a) (b : Lamp (g := g) P U A B k col)
    {w : I → ℝ} (hw : ∀ᶠ i in U.f, 1 ≤ w i) :
    a.Uniform U A B (fun i => g.plainLag Q.scope (k i) (col i)) w := by
  obtain ⟨M, m⟩ := h.coupon b
  refine ⟨M, ?_⟩
  filter_upwards [m, hw] with i t wi using (t _ wi).voucher

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
