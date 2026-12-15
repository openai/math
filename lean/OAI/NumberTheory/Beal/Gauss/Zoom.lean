module

public import OAI.NumberTheory.Beal.Gauss.System
import OAI.NumberTheory.Beal.Mean.Refine
import Mathlib.Order.Filter.Curry

/-!
## Existence of a simultaneous zoom

An abstract refinement lemma applied to all laws (thermal and cold-simulating)
simultaneously, over an iterated-limit filter.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter Topology

public theorem exists_zoom {K A : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} (S : System i) : Nonempty (Zoom S) := by
  let F : Filter (ℕ × ℕ) := atTop.curry atTop
  have : F.NeBot := Mean.curry_neBot _ _
  let b (x : ℕ × ℕ) := x.1 + 1
  let t (m : ℕ) : ℝ := 1 / (m+1 : ℝ)
  have tp (m) : 0 < t m := by unfold t; positivity
  have tt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tt' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tt, Eventually.of_forall tp⟩
  have tb : Tendsto b F atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_fst.mono_left curry_le_prod)
  have prod : Tendsto (fun x => b x * t x.2) F (𝓝 0) := by
    intro s hs
    apply mem_curry_iff.mpr
    refine Eventually.of_forall fun n => ?_
    have h := tt.const_mul (↑(n+1) : ℝ)
    rw [mul_zero] at h
    exact h hs
  let r (o : Option ℝ) (x : ℕ × ℕ) := o.elim (t x.2) (fun κ => κ / b x)
  obtain ⟨R⟩ := Mean.exists_refinement F
    (fun (p : FinPlace K × Option ℝ) x => S.mean p.1 (r p.2 x))
  let z (v) := Classical.choice (R.mean (v, none)).nonempty
  refine ⟨{
    I := R.I
    U := R.U
    b := b ∘ R.index
    b_pos := fun _ => Nat.succ_pos _
    tendsto_b := tb.comp R.tendsto
    t := fun j => t (R.index j).2
    t_pos := fun _ => tp _
    tendsto_t := prod.comp R.tendsto
    cold := fun v => R.pr (z v)
    calm_cold := ?_
    Z := fun v κ => R.Z (v,some κ)
    pr := fun {v κ} => R.pr (p := (v,some κ))
    mean := fun v κ => R.mean (v,some κ)
    calm := ?_
    fatou := fun {v κ} f hb hn {g} hg h =>
      R.fatou (p := (v,some κ)) f hb hn g hg h
  }⟩
  · intro v f hb hn h
    refine R.calm (z v) (fun x => f (b x) (t x.2))
      (fun x => hb _ (Nat.succ_pos _) _ (tp _))
      (fun x => hn _ (Nat.succ_pos _) _ (tp _)) ?_
    intro s hs
    apply mem_curry_iff.mpr
    exact Eventually.of_forall fun n => ((h _ (Nat.succ_pos n)).comp tt') hs
  · intro v κ y f hb hn h
    exact R.calm (p := (v,some κ)) y (fun x => f (b x))
      (fun x => hb _ (Nat.succ_pos _))
      (fun x => hn _ (Nat.succ_pos _)) (h.comp tb)

end OAI.NumberTheory.Beal.Gauss
