module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Portrait condition

For transmission through the edges of a packet preceding the
transition waves (i.e., faster waves). Cf. mixed tests in
F.C and the method with movement edges in ADS bchirp.

This describes just what we need of a color's rulings, relative
to the occupancy of the transition waves, besides general width and
quality assumptions. `eye x c` will be the acceptable normalized
velocities at a common pitch. Include probes of the speed scale in a
specified space of fields; `band` is the bandwidth for these probes.
Only test where the movement markers meet the occupancy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section

open DSL ZoomCalc

variable [Zoom] {I J : Type}

/-- No interaction, or the common-pitch test and speed probes. -/
def Portrait (cost : ℝ) (area : Set K4) (eye : K4 → K → Set K4)
    (band : ℝ) (e : I → Ruling) (P : (I → K4 → KC) → Prop) : Prop :=
  (∀ n i a, (e i).chart.pos a ∈ area → flare n ((e i).chart.light a) = 0) ∨
    (∃ (c : K) (d : ℝ) (L : K) (u : I → Coord K → K),
      |c| ≤ 4 ∧ |d| ≤ cost ∧ ExactPrice d L ∧
      (∀ n i a, flare n ((e i).chart.light a) ≠ 0 → (e i).chart.pos a ∈ area →
        ExactPrice 0 (u i a) ∧
        (L * u i a)⁻¹ • (e i).speed a ∈ eye ((e i).chart.pos a) c) ∧
      ∀ ζ : K → KC, UniformZ band ζ → ∀ n, ∃ p, P p ∧
        ∀ i a, flare n ((e i).chart.light a) ≠ 0 → (e i).chart.pos a ∈ area →
          p i ((e i).chart.pos a) = ζ (u i a))

/-- On a palette. -/
abbrev Portrait.On {β ρ : Type}
    (cost : ℝ) (area : Set K4) (eye : K4 → K → Set K4)
    (e : Palette β ρ) (P : Ground β ρ → Prop) : Prop :=
  Portrait cost area eye e.band (Function.uncurry e.rule)
    (fun f => P (fun b z => f (b, z.1) z.2))

variable {cost cost' band band' : ℝ} {area area' : Set K4}
  {eye eye' : K4 → K → Set K4} {e : I → Ruling}
  {P P' : (I → K4 → KC) → Prop} {Q : (J → K4 → KC) → Prop}

/-- Pass to other indices, a tighter occupancy, etc. -/
theorem Portrait.pull (h : Portrait cost area eye band e P) (r : J → I)
    (hp : ∀ p, P p → Q (p ∘ r))
    (hc : cost ≤ cost') (ha : area' ⊆ area)
    (he : ∀ x ∈ area', ∀ c, |c| ≤ 4 → eye x c ⊆ eye' x c)
    (hb : band' ≤ band) :
    Portrait cost' area' eye' band' (e ∘ r) Q := by
  rcases h with dark | ⟨c, d, L, u, head, size, length, speed, probe⟩
  · exact .inl fun n i a hx => dark n _ a (ha hx)
  refine .inr ⟨c, d, L, u ∘ r, head, size.trans hc, length, ?_, ?_⟩
  · intro n i a lit hx
    obtain ⟨pr, test⟩ := speed n (r i) a lit (ha hx)
    exact ⟨pr, he _ hx _ head test⟩
  · intro ζ hz n
    have smooth : UniformZ band ζ :=
      ⟨hz.lifts, fun x _ g ht => hz.hol x g (fun _ ha => disc_anti hb (ht ha))⟩
    obtain ⟨p, mem, eq⟩ := probe ζ smooth n
    exact ⟨_, hp p mem, fun i a lit hx => eq _ a lit (ha hx)⟩

theorem Portrait.mono (h : Portrait cost area eye band e P)
    (hp : ∀ p, P p → P' p)
    (hc : cost ≤ cost') (ha : area' ⊆ area)
    (he : ∀ x ∈ area', ∀ c, |c| ≤ 4 → eye x c ⊆ eye' x c)
    (hb : band' ≤ band) :
    Portrait cost' area' eye' band' e P' :=
  h.pull id hp hc ha he hb

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
