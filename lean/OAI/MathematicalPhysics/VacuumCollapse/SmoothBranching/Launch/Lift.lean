module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI

/-!
# Open success from sequence success

After splicing into a fixed reference datum, we have smooth centers with a fixed tail.
Take Wide neighborhoods around them, of possibly tiny positive radius in the topology
of a high enough (but **fixed**) order `j`. Any choice of one datum per neighborhood
then has

1. convergence in a fixed lower Wide norm and on compact sets;
2. small pointwise error against the center (for a high but fixed number of derivatives),
   with tolerance an arbitrary positive sequence.

This lets most estimates in the proof work with a single sequence and no
extra parameter; e.g. one doesn't need a common bound on high derivatives for a ball
of data to prove smooth passage.

Correspondence: Am1.2, If (Wide case). See also Launch.Splice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch

set_option autoImplicit false

open Filter
open scoped ENNReal Matrix.Norms.Elementwise Topology

variable [WideAPI] [Target] [LaunchBase]

public lemma Centers.wide {c : ℕ → Data} (hc : Centers c)
    (hs : ∃ m R, LaunchBase.ref.StaticEnd m R) (j : ℕ) :
    ∀ᶠ n in atTop, Wide j (c n) := by
  obtain ⟨m, R, hs⟩ := hs
  filter_upwards [hc.tail] with n hn
  apply Wide.of_static (m := m) (R := max 1 R) hn.1
  intro x hx
  obtain ⟨hx, hx'⟩ := max_le_iff.mp hx
  exact (hn.2 x hx).trans (hs x hx')

public lemma Centers.convergence {c : ℕ → Data} (hc : Centers c) {d : ℕ → Data}
    {j : ℕ} (hj : order Target.r + 4 ≤ j) (hw : ∀ᶠ n in atTop, Wide j (d n))
    (h : Tendsto (fun n => wideSq j (d n - c n)) atTop (𝓝 0)) :
    @LaunchConvergence (Target.run d) _ := by
  let : Run := Target.run d
  let k := order Target.r
  have hkj : k ≤ j := Nat.le_trans (Nat.le_add_right _ _) hj
  refine ⟨hw.mono (fun _ hn => hn.mono hkj), ?_, ?_⟩
  · have h' : Tendsto (fun n => wideSq k (c n - LaunchBase.ref)) atTop (𝓝 0) :=
      WideAPI.equal_tail hc.tends (hc.tail.mono fun _ hn => hn.2)
    have h'' : Tendsto
        (fun n => 2 * (wideSq j (d n - c n) + wideSq k (c n - LaunchBase.ref)))
        atTop (𝓝 0) := by
      simpa only [add_zero, two_mul] using (h.add h').add (h.add h')
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h''
      (.of_forall (fun _ => zero_le))
    have cd : ContDiff ℝ k LaunchBase.ref :=
      contDiff_iff_contDiffAt.mpr (fun x => (hc.tends x).contDiffAt)
    filter_upwards [hw, hc.tail] with n hn hn'
    change wideSq k (d n - LaunchBase.ref) ≤ _
    rw [← sub_add_sub_cancel (d n) (c n) LaunchBase.ref]
    have cd' := hn'.1.contDiff k
    apply (WideAPI.add_le ((hn.contDiff k).sub cd') (cd'.sub cd)).trans
    exact mul_le_mul' le_rfl (add_le_add_left (WideAPI.mono hkj _) _)
  · apply WideAPI.tends hc.tends
    · filter_upwards [hw, hc.tail] with n hn hn'
      exact (hn.contDiff _).sub (hn'.1.contDiff _)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => zero_le) (fun _ => WideAPI.mono hj _)

omit [WideAPI] [Target] [LaunchBase] in
public lemma all_eventually_mem {ι : Type*} [Nonempty ι] (u : ℕ → Set ι) (P : ℕ → ι → Prop)
    (hu : ∀ᶠ n in atTop, (u n).Nonempty)
    (h : ∀ x : ℕ → ι, (∀ᶠ n in atTop, x n ∈ u n) → ∀ᶠ n in atTop, P n (x n)) :
    ∀ᶠ n in atTop, ∀ x ∈ u n, P n x := by
  let test n x := x ∈ u n ∧ (P n x → ∀ y ∈ u n, P n y)
  let x n := Classical.epsilon (test n)
  have hx : ∀ᶠ n in atTop, test n (x n) := by
    filter_upwards [hu] with n hu
    apply Classical.epsilon_spec
    by_contra! hz
    obtain ⟨y, hy⟩ := hu
    exact hz y ⟨hy, fun _ z hz' => by
      by_contra hn
      exact hz z ⟨hz', fun hp => (hn hp).elim⟩⟩
  filter_upwards [hx, h x (hx.mono fun _ h => h.1)] with n hx hp
  exact hx.2 hp

/-- Reduce open success to successful runs starting very close to the centers. -/
public theorem Centers.eventually_wide_ok {P : Data → Prop}
    {c : ℕ → Data} (hc : Centers c)
    (hs : ∃ m R, LaunchBase.ref.StaticEnd m R)
    {ε : ℕ → ℝ} (he : ∀ᶠ n in atTop, 0 < ε n)
    (q : ℕ)
    (ok : ∀ d : ℕ → Data, @LaunchConvergence (Target.run d) _ →
      (∀ᶠ n in atTop, ∀ i ≤ q, ∀ x, ‖iteratedFDeriv ℝ i (d n - c n) x‖ < ε n) →
      ∀ᶠ n in atTop, P (d n)) :
    ∃ j, ∀ᶠ n in atTop, ∃ u : Set Data, WideOpen j u ∧ c n ∈ u ∧ ∀ e ∈ u, P e := by
  let j := max (order Target.r + 4) (q + 4)
  obtain ⟨hj, hq⟩ := max_le_iff.mp (le_refl j)
  obtain ⟨t, _, ht, h0⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 from zero_lt_one)
  let v (n : ℕ) := {e : Data | Wide j e ∧ wideSq j (e - c n) < t n ∧
    ∀ i ≤ q, ∀ x, ‖iteratedFDeriv ℝ i (e - c n) x‖ < ε n}
  have hv : ∀ᶠ n in atTop, ∃ u, WideOpen j u ∧ c n ∈ u ∧ u ⊆ v n := by
    filter_upwards [hc.wide hs j, he] with n hw he
    obtain ⟨δ, hδ, close⟩ := WideAPI.close q he
    obtain ⟨u, hu, hmem, small⟩ := hw.exists_open (lt_min hδ (ht n).1)
    refine ⟨u, hu, hmem, ?_⟩
    intro e hme
    have we := hu.wide _ hme
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (small e hme)
    have cd := (we.contDiff (q + 4)).sub (hw.contDiff _)
    exact ⟨we, h₂, close _ cd ((WideAPI.mono hq _).trans_lt h₁)⟩
  have good : ∀ᶠ n in atTop, ∀ e ∈ v n, P e := by
    refine all_eventually_mem v _ ?_ ?_
    · filter_upwards [hv] with n hv
      obtain ⟨_, _, hmem, sub⟩ := hv
      exact ⟨_, sub hmem⟩
    intro d hd
    refine ok d ?_ (hd.mono fun _ h => h.2.2)
    refine hc.convergence hj (hd.mono (fun _ h => h.1)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun _ => zero_le) (hd.mono fun _ h => h.2.1.le)
  use j
  filter_upwards [hv, good] with n hv good
  obtain ⟨u, hu, hmem, sub⟩ := hv
  exact ⟨u, hu, hmem, fun e he => good e (sub he)⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch
