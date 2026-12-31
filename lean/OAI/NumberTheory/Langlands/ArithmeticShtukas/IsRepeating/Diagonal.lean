module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionDefs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The repetition diagonal argument

Simplified variant of P5 §5. The comparison on compact-valued arrays
implies the needed equicontinuity at good stages of the repetition.
We iterate, choosing representatives farther and farther down the
repetition tree, and take a limit.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.IsRepeating

open Filter Set Topology

variable {X H I : Type*} [Group H] [TopologicalSpace H]
  {m : X → H → ℂ} {u : Ultrafilter I} {acc : X → I → X}
  (rep : IsRepeating m u acc)

def Osc (C U : Set H) (ε : ℝ) (f : H → ℂ) : Prop :=
  ∀ g ∈ C, ∀ h ∈ C, g⁻¹ * h ∈ U → dist (f g) (f h) ≤ ε

include rep

variable (m u acc) in
/-- A choice whose children have common oscillation control. -/
def Good (C : Set H) (ε : ℝ) (y : X) : Prop :=
  ∃ U ∈ 𝓝 (1 : H), ∀ᶠ i in u, Osc C U ε (m (acc y i))

variable {C : Set H} {ε : ℝ}

lemma eventually_good [FirstCountableTopology H] (x : X)
    (hc : IsCompact C) (hne : C.Nonempty) (hp : 0 < ε) :
    ∀ᶠ i in u, Good m u acc C ε (acc x i) := by
  obtain ⟨V, hV⟩ := (𝓝 (1 : H)).exists_antitone_basis
  have ex (n : ℕ) (f : H → ℂ) :
      ∃ g h, g ∈ C ∧ h ∈ C ∧ g⁻¹ * h ∈ V n ∧
        (dist (f g) (f h) < ε → Osc C (V n) ε f) := by
    by_cases hh : Osc C (V n) ε f
    · obtain ⟨c, hc⟩ := hne
      exact ⟨c, c, hc, hc, by rw [inv_mul_cancel]; exact mem_of_mem_nhds (hV.mem n), fun _ => hh⟩
    · unfold Osc at hh
      push Not at hh
      obtain ⟨g, hg, h, hh, hm, hd⟩ := hh
      exact ⟨g, h, hg, hh, hm, fun h => (lt_asymm h hd).elim⟩
  choose g h hg hh inv spec using
    fun i n k => ex n (m (acc (acc x i) k))
  have close (U) (hu : U ∈ 𝓝 (1 : H)) :
      ∀ᶠ n in atTop, ∀ i k, (g i n k)⁻¹ * h i n k ∈ U := by
    obtain ⟨n, hn⟩ := hV.mem_iff.mp hu
    filter_upwards [eventually_ge_atTop n] with j hj i k
    exact hn (hV.antitone hj (inv i j k))
  filter_upwards [rep.jitter x hc g h hg hh close hp] with i hi
  obtain ⟨n, hn⟩ := hi.exists
  exact ⟨V n, hV.mem n, hn.mono (spec i n)⟩

lemma parent_osc {U} {x : X} (h : ∀ᶠ i in u, Osc C U ε (m (acc x i))) :
    Osc C U ε (m x) := fun g hg z hz hgz =>
  le_of_tendsto ((rep.repeat_const x g).dist (rep.repeat_const x z))
    (h.mono fun _ hi => hi g hg z hz hgz)

lemma nearby {x : X} (g : H) (hp : 0 < ε) :
    ∀ᶠ i in u, dist (m x g) (m (acc x i) g) ≤ ε :=
  (Metric.tendsto_nhds.mp (rep.repeat_const x g) ε hp).mono
    fun _ hi => (dist_comm ..).le.trans hi.le

variable [IsTopologicalGroup H]

lemma Good.local_osc {x} (hx : Good m u acc C ε x) {g} (hc : C ∈ 𝓝 g) :
    ∀ᶠ h in 𝓝 g, dist (m x g) (m x h) ≤ ε := by
  obtain ⟨U, hu, hx⟩ := hx
  have h : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    rw [← inv_mul_cancel g]; exact (continuous_const.mul continuous_id').tendsto g
  filter_upwards [hc, h hu] with z hz hz'
  exact rep.parent_osc hx g (mem_of_mem_nhds hc) z hz hz'

lemma Good.uniform {x} (hx : Good m u acc C ε x) (hc : IsCompact C) (hp : 0 < ε) :
    ∀ᶠ i in u, ∀ g ∈ C, dist (m x g) (m (acc x i) g) ≤ 3 * ε := by
  obtain ⟨U, hu, hx⟩ := hx
  obtain ⟨s, hs, hcover⟩ := hc.elim_nhds_subcover (fun g => {z | g⁻¹ * z ∈ U}) (fun g _ => by
    exact ((continuous_const.mul continuous_id').tendsto g) (show U ∈ 𝓝 (g⁻¹ * g) by simpa))
  filter_upwards [hx, (eventually_all_finset s).mpr (fun g _ => rep.nearby (x := x) g hp)]
    with i hi near z hz
  obtain ⟨g, hg, hgz⟩ := mem_iUnion₂.mp (hcover hz)
  calc
    _ ≤ _ := dist_triangle4 _ (m x g) (m (acc x i) g) _
    _ ≤ ε + ε + ε :=
      add_le_add (add_le_add
        ((dist_comm ..).le.trans (rep.parent_osc hx g (hs g hg) z hz hgz))
        (near g hg)) (hi g (hs g hg) z hz hgz)
    _ = _ := by ring

variable [FirstCountableTopology H]

lemma chain (x : X) {T : Set H} (ht : T.Finite)
    {K : ℕ → Set H} (hc : ∀ n, IsCompact (K n)) (he : ∀ n, (K n).Nonempty)
    {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) :
    ∃ y : ℕ → X, (∀ g ∈ T, dist (m x g) (m (y 0) g) ≤ r 0) ∧
      (∀ n, Good m u acc (K n) (r n) (y n)) ∧
      ∀ n, ∀ g ∈ K n, dist (m (y n) g) (m (y (n+1)) g) ≤ 3 * r n := by
  let A n := {z // Good m u acc (K n) (r n) z}
  have build n z : ∀ᶠ i in u, Good m u acc (K n) (r n) (acc z i) :=
    rep.eventually_good z (hc n) (he n) (hp n)
  have step (n) (z : A n) : ∃ w : A (n+1),
      ∀ g ∈ K n, dist (m z.val g) (m w.val g) ≤ 3 * r n := by
    obtain ⟨i, hi, h⟩ :=
      ((build (n+1) z.val).and (z.property.uniform rep (hc n) (hp n))).exists
    exact ⟨⟨_, hi⟩, h⟩
  choose s hs using step
  obtain ⟨i, hi, h⟩ :=
    ((build 0 x).and ((eventually_all_finite ht).mpr
      (fun g _ => rep.nearby (x := x) g (hp 0)))).exists
  let z := Nat.rec (motive := A) ⟨_, hi⟩ s
  exact ⟨fun n => (z n).val, h, fun n => (z n).2, fun n => hs n (z n)⟩

variable [WeaklyLocallyCompactSpace H] [SigmaCompactSpace H]

lemma diagonal (x : X) {T : Set H} (ht : T.Finite) (hε : 0 < ε) :
    ∃ f ∈ closure (range m), Continuous f ∧ ∀ g ∈ T, dist (m x g) (f g) < ε := by
  let C := CompactExhaustion.choice H
  let K (n) := C n ∪ insert 1 T
  have hc n : IsCompact (K n) := (C.isCompact n).union (ht.insert 1).isCompact
  have mono : Monotone K := fun _ _ h => union_subset_union_left _ (C.subset h)
  let r (n : ℕ) := ε / 8 * (1/2)^n
  have pos n : 0 < r n := by unfold r; positivity
  have late (g : H) {δ : ℝ} (hδ : 0 < δ) : ∃ n, K n ∈ 𝓝 g ∧ 13 * r n < δ := by
    obtain ⟨k, hk⟩ := C.exists_mem_nhds g
    have h : Tendsto (fun n => 13 * r n) atTop (𝓝 0) := by
      simpa only [mul_zero, r] using (((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num : (1 : ℝ)/2 < 1)).const_mul (ε/8)).const_mul 13)
    obtain ⟨n, hkn, hn⟩ := ((eventually_ge_atTop k).and (h.eventually (gt_mem_nhds hδ))).exists
    exact ⟨n, mem_of_superset hk ((C.subset hkn).trans subset_union_left), hn⟩
  obtain ⟨y, h0, hgood, hstep⟩ := rep.chain x ht hc (fun _ => ⟨1, .inr (.inl rfl)⟩) pos
  have telescope n g (hg : g ∈ K n) k (hk : n ≤ k) :
      dist (m (y n) g) (m (y k) g) ≤ 6 * r n := by
    suffices h : dist (m (y n) g) (m (y k) g) ≤ 6 * r n - 6 * r k by
      exact h.trans (sub_le_self _ (mul_nonneg (by norm_num) (pos k).le))
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      refine (dist_triangle _ _ _).trans ((add_le_add ih (hstep k g (mono hk hg))).trans ?_)
      exact le_of_eq (by dsimp only [r]; rw [pow_succ]; ring)
  have cauchy g : CauchySeq (fun n => m (y n) g) := by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨n, hn, h⟩ := late g hδ
    have hr : 6 * r n < δ := by linarith only [pos n, h]
    exact ⟨n, fun k hk => by
      rw [dist_comm]
      exact (telescope n g (mem_of_mem_nhds hn) k hk).trans_lt hr⟩
  choose f hf using fun g => cauchySeq_tendsto_of_complete (cauchy g)
  have approx n g (hg : g ∈ K n) : dist (m (y n) g) (f g) ≤ 6 * r n :=
    le_of_tendsto (tendsto_const_nhds.dist (hf g)) (eventually_atTop.mpr ⟨n, telescope n g hg⟩)
  refine ⟨f, ?_, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · exact mem_closure_of_tendsto (tendsto_pi_nhds.mpr hf)
      (Eventually.of_forall (fun n => mem_range_self _))
  · intro g
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨n, hn, h⟩ := late g hδ
    filter_upwards [hn, (hgood n).local_osc rep hn] with z hz ho
    rw [dist_comm]
    have h1 := (dist_comm ..).le.trans (approx n g (mem_of_mem_nhds hn))
    refine (dist_triangle4 ..).trans_lt <|
      (add_le_add (add_le_add h1 ho) (approx n z hz)).trans_lt <|
      lt_of_eq_of_lt ?_ h
    ring
  · intro g hg
    refine (dist_triangle ..).trans_lt <|
      (add_le_add (h0 g hg) (approx 0 g (.inr (.inr hg)))).trans_lt ?_
    dsimp only [r]
    rw [pow_zero]
    linarith

/-- Exact finite interpolation, in any subspace containing the
continuous functions in the pointwise closure. -/
public lemma interpolate (x : X) {T : Set H} (ht : T.Finite)
    (S : Submodule ℂ (H → ℂ))
    (h : ∀ f ∈ closure (range m), Continuous f → f ∈ S) :
    ∃ f ∈ S, T.EqOn f (m x) := by
  let := ht.fintype
  let R : (H → ℂ) →ₗ[ℂ] (T → ℂ) := {
    toFun := T.domRestrict
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have : R (m x) ∈ S.map R := by
    apply (S.map R).closed_of_finiteDimensional.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, hf, hc, hd⟩ := rep.diagonal x ht hε
    exact ⟨R f, ⟨f, h _ hf hc, rfl⟩, (dist_pi_lt_iff hε).mpr (fun g => hd g g.property)⟩
  obtain ⟨f, hf, e⟩ := this
  exact ⟨f, hf, fun g hg => congrFun e ⟨g, hg⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.IsRepeating
