module

public import OAI.Geometry.PlaneColoring.Sixfold.Atlas.TileQuery
public import OAI.Geometry.PlaneColoring.Sixfold.WheelCompleteness

/-!
# From tile certificates to exclusions in every world
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Atlas
open FiniteModel Fan Words

/-- An observation of tile r. θ in units of π/3. -/
structure Observation (T : Atlas) (W : World) (r : Row)
    (θ : J → ℝ) (w : J → Bool → Word) : Prop where
  range : r < T.n
  steps : 1 ≤ T.count r ∧ T.count r ≤ 5
  increasing : ∀ j k, j < k → k < T.count r → θ j < θ k
  span : ∀ j, j < T.count r → θ j < θ 0 + 1
  sample : ∀ j, j < T.count r → ∀ t, w j t ∈ W.plot.cl (θ j) t
  eligible : ∀ p, Wheel.letter p → T.test r p (palette p ∈ W.letters)
  res : ∀ p : Mask, p.card = 2 → T.test r (~~~p) (palette p ∈ W.r)
  ord : ∀ j, j < T.count r → (T.ord r).getLsbD j.toNat → W.ord (θ j)
  reg : ∀ j, j < T.count r → (T.reg r).getLsbD j.toNat → ∃ v, W.plot (θ j) v
  pick : ∀ j, j < T.count r → ∀ t k, k < 6 →
    field (T.pick r j t) k ≠ 0 → w j t k.toNat = palette (field (T.pick r j t) k)
  all : ∀ j, j < T.count r → ∀ t k, k < 6 → ∀ c : C, c < 6 →
    (T.ban r j t k).getLsbD (single c).toNat →
    ∀ v ∈ W.plot.cl (θ j) t, color c ∈ v k.toNat
  ban : ∀ j, j < T.count r → ∀ t k, k < 6 → ∀ a : Mask, Wheel.letter a →
    (T.ban r j t k).getLsbD a.toNat →
    ∀ v ∈ W.plot.cl (θ j) t, v k.toNat ≠ palette a

def Sound (T : Atlas) : Prop :=
  ∀ (W : World) r θ w, ¬ T.Observation W r θ w

variable {T : Atlas} {r : Row}

private theorem rails_of {n : Nat} {p : J → Bool → J → BitVec n → Prop}
    (hp : ∀ j, j < T.count r → ∀ t k, k < 6 → ∀ a, p j t k a) :
    T.rails r n p := fun _ _ _ ha => hp _ ha.1 _ _ ha.2 _

private theorem read_lot : ∀ n : J,
    let l := 0#26 ++ 6#3 ++ n
    h l = n ∧ cap l = 6 ∧ no3 l = false := by decide

theorem Certificate.sound (cert : T.Certificate) (wheels : ∀ W : World, W.Emits) :
    T.Sound := by
  intro W r θ w obs
  have count_eq : h (T.lot r) = T.count r := (read_lot _).1
  obtain ⟨x,rules,R⟩ : ∃ x : Wheel.Atoms (Wheel.stage (T.lot r) 0),
      Wheel.Rules x ∧ Wheel.Realizes W θ w x := by
    apply wheels W
    · rw [count_eq]
      exact ⟨obs.steps.1, obs.steps.2, (read_lot _).2⟩
    · rw [count_eq]; exact obs.increasing
    · rw [count_eq]; exact obs.span
    · rw [count_eq]; exact obs.sample
  have phase {j} (hj : j < T.count r) : j < h (T.lot r) := count_eq.symm ▸ hj
  apply cert x rules r obs.range trivial rfl rfl ()
  refine ⟨?_, ?_, ?_, rails_of ?_, rails_of ?_, rails_of ?_⟩
  · intro j _ hj
    rw [R.ord (phase hj), R.reg (phase hj)]
    exact ⟨obs.ord j hj, obs.reg j hj⟩
  · intro a ha
    rw [R.eligible]
    exact obs.eligible a ha
  · intro a ha
    rw [R.res]
    exact obs.res a ha
  · intro j hj t k hk _ m hn
    exact (R.pick (phase hj) k t _).2 (obs.pick j hj t k hk hn)
  · intro j hj t k hk c hc
    exact (R.unanimous (phase hj) k t c).2 (obs.all j hj t k hk c hc.1 hc.2)
  · intro j hj t k hk a ha bit hm
    obtain ⟨v,hv,hk'⟩ := (R.may (phase hj) k t _).1 hm
    exact obs.ban j hj t k hk a ha bit v hv hk'

end Atlas
