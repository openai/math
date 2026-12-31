module

public import Mathlib
public import OAI.MathematicalPhysics.NewtonianGravity.One.NewtonianEscapeThreshold
public import OAI.MathematicalPhysics.NewtonianGravity.Four

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

open OAI.MathematicalPhysics.NewtonianGravity (V Config Phase Mass)

namespace OAI.MathematicalPhysics.NewtonianMotion

/-- A prefix-free partial function with a recursively enumerable graph.
The code of a program is the list of its bits as natural numbers. -/
structure PrefixMachine where
  outputs : List Bool → ℕ → Prop
  enumerable : REPred fun n => ∃ (p : List Bool) (i : ℕ),
    Encodable.encode (p.map Bool.toNat, i) = n ∧ outputs p i
  prefix_free : ∀ ⦃p q i j⦄, outputs p i → outputs q j → p <+: q → p = q ∧ i = j

def PrefixMachine.halts (U : PrefixMachine) (p : List Bool) := ∃ i, U.outputs p i

/-- A fixed prefix simulates each machine, including non-halting inputs. -/
def PrefixMachine.Universal (U : PrefixMachine) : Prop :=
  ∀ V : PrefixMachine, ∃ c : List Bool,
    (∀ p i, U.outputs (c ++ p) i ↔ V.outputs p i) ∧
    (∀ p, p <+: c → U.halts p → p = c)

open Classical

private theorem enumerable_iff (out : List Bool → ℕ → Prop) :
    NewtonianGravity.Four.Comp 0 out ↔ REPred (fun n => ∃ (p : List Bool) (i : ℕ),
      Encodable.encode (p.map Bool.toNat, i) = n ∧ out p i) := by
  rw [← NewtonianGravity.Four.Comp.re_iff]
  have hc := NewtonianGravity.Four.Comp.rule_code (o := 0)
  constructor
  · intro h
    effective
  · intro h
    have he : out = fun p i => ∃ (q : List Bool) (k : ℕ),
        Encodable.encode (q.map Bool.toNat, k) = Encodable.encode (p.map Bool.toNat, i) ∧
        out q k := by
      funext p i
      refine propext ⟨fun hp => ⟨p, i, rfl, hp⟩, ?_⟩
      rintro ⟨q, k, eq, hq⟩
      obtain ⟨e, rfl⟩ := Prod.mk.inj (Encodable.encode_injective eq)
      have inj : Function.Injective Bool.toNat := by
        intro x y; cases x <;> cases y <;> simp
      have heq : q = p := List.map_injective_iff.mpr inj e
      exact heq ▸ hq
    rw [he]
    exact NewtonianGravity.Four.Comp.curry (h.comp (hc.comp (show NewtonianGravity.Four.Comp 0
      (fun x : List Bool × ℕ => (x.1.map Bool.toNat, x.2)) from by effective)))

private theorem validReading {n d : ℕ} (m : Mass (Fin n))
    (z : Phase (Fin n) d) (P : Phase (Fin n) d → Prop) :
    (∃ f, IsNewtonianMotion m z (Icc 0 1) f ∧ P (f 1)) ↔
      z ∈ (m.vf d).source 1 ∧ P ((m.vf d).flow 1 z) := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  constructor
  · rintro ⟨f, ⟨hf, h⟩, hp⟩
    have hs : (m.vf d).SolvesOn f (uIcc 0 1) :=
      ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2.hasDerivWithinAt⟩
    obtain ⟨ht, he⟩ := hs.flow_end hf
    exact ⟨ht, he.symm ▸ hp⟩
  · rintro ⟨ht, hp⟩
    exact ⟨_, motion_of_times m ((m.vf d).uIcc_subset_times ht), hp⟩

/-- For each choice of position or velocity coordinate, there is a universal
prefix machine whose halting probability equals the probability of survival
to time one under independent standard Gaussian launches. For every output w,
its weight is the joint probability of survival and decoding w from that
coordinate at time one. -/
theorem gaussianHaltingProbability {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (velocity : Bool) (i : Fin n) (j : Fin d) :
    let g := Measure.pi fun _ : Fin n => ProbabilityTheory.stdGaussian (V d)
    let μ := g.prod g
    let survives := fun z f => IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ))
      (d := d) z (Icc 0 1) f
    let decode := fun x : ℝ => padicValNat 2 (Nat.log 2 (Nat.log 2 ⌊|x|⌋₊))
    ∃ U : PrefixMachine, U.Universal ∧
      μ.real {z | ∃ f, survives z f} =
        ∑' p, (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) ∧
      ∀ w, μ.real {z | ∃ f, survives z f ∧
        decode ((if velocity then (f 1).2 else (f 1).1) i j) = w} =
          ∑' p, if U.outputs p w then (2⁻¹ : ℝ) ^ p.length else 0 := by
  intro g μ survives decode
  obtain ⟨U, hu, hm, hp⟩ :=
    (NewtonianGravity.Four.Results.gaussian_universal hn hd (velocity, i, j)).2
  refine ⟨⟨U.outputs, (enumerable_iff _).mp U.enumerable, U.prefix_free⟩, ?_, ?_, ?_⟩
  · intro V
    exact hu ⟨V.outputs, (enumerable_iff _).mpr V.enumerable, V.prefix_free⟩
  · refine Eq.trans ?_ hp.symm
    have he : {z | ∃ f, survives z f} = ((NewtonianGravity.Four.Results.equalMass n).vf d).source 1 := by
      ext z
      simpa only [and_true] using!
        validReading (NewtonianGravity.Four.Results.equalMass n) z (fun _ => True)
    rw [he]
    rfl
  · intro w
    refine Eq.trans ?_ (congrFun hm w).symm
    apply congrArg μ.real
    ext z
    exact validReading (NewtonianGravity.Four.Results.equalMass n) z fun x =>
      decode ((if velocity then x.2 else x.1) i j) = w

end OAI.MathematicalPhysics.NewtonianMotion
