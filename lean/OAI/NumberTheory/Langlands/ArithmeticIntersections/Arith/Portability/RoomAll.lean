module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Away
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import Mathlib.Analysis.Real.Cardinality

/-! A strengthening: can prescribe **all** old places simultaneously,
not just assuming eventual coprimality. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open Filter Topology TopologicalSpace

variable {R S : Arith} {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S}
  [GoodModelAPI]

/-- A fresh place of a particular form is disjoint from all old ones. -/
theorem fresh_all {v : ℕ → R.Place} (c : Pairwise fun i j => (v i).Coprime (v j))
    {m : I → ℕ} (hm : Tendsto m U.f atTop)
    {w w' : S.Place} {v' : R.Place}
    (h : PlaceBridge p (v ∘ m) w) (h' : PlaceBridge p (fun _ => v') w') :
    w.Coprime w' := by
  apply Place.Coprime.symm
  intro a' b' a b
  change IsZeroA (w.reduce a b (w'.window a' b'))
  apply S.deg_eq_zero.mp
  let X := v'.window a' b'
  have sum : Summable (fun i => R.deg ((v i).reduce a b X)) :=
    summable_of_sum_le (fun i => R.deg_nonneg _)
      (fun _ => Place.sum_deg_reduce_le c _ (fun _ => a) (fun _ => b) X)
  exact tendsto_nhds_unique
    ((h'.windowFrame p.model a' b').tensor (h.windowFrame p.model a b)).deg
    (sum.tendsto_atTop_zero.comp hm)

-- Compare Escapes.room.
theorem Escapes.room_all [PlaceBridgeAPI] [U.CI] {V : Set R.Place} (h : Escapes V)
    (p : Passage U (fun _ => R) S) : Room (copies p Set.univ) := by
  obtain ⟨v,c,r,-⟩ := h
  obtain ⟨g,hg⟩ := UFrame.CI.exists_tendsto U
  choose x hx tx using fun a => mem_closure_iff_seq_limit.mp (denseRange_denseSeq ℝ a)
  choose k hk using hx
  let m (a : ℝ) (i : I) := Nat.pair (g i) (k a (g i))
  have mm (a) : Tendsto (m a) U.f atTop :=
    tendsto_atTop_mono (fun _ => Nat.left_le_pair ..) hg
  have lim (a) : Tendsto (fun i => (v (m a i)).weight) U.f (𝓝 1) := by
    simp [r]
  choose w hw using fun a => PlaceBridgeAPI.paired p _ zero_lt_one (lim a)
  refine ⟨ℝ,inferInstance,w,?_,fun a => tendsto_nhds_unique (hw a).some.weight (lim a),?_⟩
  · intro a b hab
    apply PlaceBridgeAPI.coprime (hw a).some (hw b).some
    apply (hg.eventually (((tx a).sub (tx b)).eventually_ne (sub_ne_zero.mpr hab))).mono
    intro i h
    apply c
    intro e
    exact h (by rw [← hk, ← hk, (Nat.pair_eq_pair.mp e).2, sub_self])
  · rintro a y ⟨z,-,f⟩
    exact fresh_all c (mm a) (hw a).some f.some

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
