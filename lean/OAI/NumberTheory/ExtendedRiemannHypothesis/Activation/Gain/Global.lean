module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Thermal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Variation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Perturb

/-!
# Deriving activation from thermal comparisons

We design a family of knobs giving small independent profile changes across
the sensors. For each knob we request gains near its center. This defines a
direction on knob space per finite place; a step in the negative direction
can be covered by the tags for that place. Together these directions have
gain at least `h + r` in every knob.

By `Thermal` and product formula we can control penalized cold cost by the
weighted sum of these step costs. The differentiation argument (`penalty_bound`)
then charges the gains against archimedean expenses.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open scoped Topology

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak goal : ℝ} {d u : T.I → ℝ}

/-- A design of knobs and directions, with a common finite set of places. -/
private structure Design (S T : Sensors (𝓞 K) L) (V : View Plane L)
    (d : T.I → ℝ) (peak goal : ℝ) where
  Knob : Type
  [fin : Finite Knob]
  region : Set (Knob → ℝ)
  region_mem : region ∈ 𝓝 0
  tent : (Knob → ℝ) → T.I → Tent
  cut {θ} (h : θ ∈ region) (j) : (tent θ j).ValidCut (d j)
  bound {θ} (h : θ ∈ region) (j s) : (tent θ j).W s ≤ peak
  anchor {θ} (h : θ ∈ region) (j s) (hs : 0 < (T.tent j).W s) :
    (T.tent j).W s ≤ (tent θ j).W s
  mono {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (hle : θ ≤ φ) (j s) :
    (tent θ j).W s ≤ (tent φ j).W s
  shift {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (j s) :
    ((tent θ j).lower r).W s = (tent φ j).W s
  D : Finset (FinPlace K)
  nonempty : D.Nonempty
  dir : FinPlace K → Knob → ℝ
  gain (i) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i
  cover {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    (v : FinPlace K) (c : ℝ) (hstep : φ = θ - c • dir v) (j) :
    Covered S V v c (T.z j) (tent θ j) (tent φ j)

attribute [local instance] Design.fin

/-- Build a design with a finite place set by taking the union over knobs. -/
private lemma design [Nonempty T.I] (hp : 0 < peak) (hg : 0 < goal)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) goal) :
    Nonempty (Design S T V d peak goal) := by
  classical
  -- Choose the uniform radii and margins, then bend.
  choose ρ hρ hex using gain
  choose δ hδ gains using hex
  let P := fun j => (perturb hp (hρ j) (half_pos (hδ j)) (window j)).some
  let Knob := Σ j, (P j).I
  -- Query the gains at every knob center.
  choose E n total cert using fun i : Knob =>
    gains i.1 ((P i.1).center i.2) ((P i.1).center_mem i.2)
  let D := Finset.univ.biUnion E
  let dir (v : FinPlace K) (i : Knob) : ℝ :=
    if v ∈ E i then (n i v : ℝ) * dLog v.resPrime else 0
  have totals (i : Knob) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i := by
    rw [← Finset.sum_subset (s₁ := E i) (s₂ := D)]
    · apply (total i).trans_eq
      exact Finset.sum_congr rfl fun v hv => by simp [dir, hv]
    · intro v hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
    · intro v _ hv; simp [dir, hv]
  have hD : D.Nonempty := by
    let i : Knob := ⟨Classical.ofNonempty, Classical.ofNonempty⟩
    contrapose! hg
    simpa [hg] using totals i
  -- Assemble the perturbed sensors.
  let slice (θ : Knob → ℝ) (j : T.I) := fun k => θ ⟨j, k⟩
  refine ⟨{
    Knob := Knob
    region := {θ | ∀ j, slice θ j ∈ (P j).region}
    region_mem := eventually_all.mpr fun j => by
      have hc : ContinuousAt (fun θ => slice θ j) 0 :=
        (continuous_pi (fun k => continuous_apply (⟨j, k⟩ : Knob))).continuousAt
      exact hc.eventually (P j).region_mem
    tent θ j := (P j).tent (slice θ j)
    cut h j := (P j).cut (h j)
    bound h j := (P j).bound (h j)
    anchor h j := (P j).anchor (h j)
    mono h h' hle j := (P j).mono (h j) (h' j) (fun _ => hle _)
    shift h h' _ hr hshift j := (P j).shift (h j) (h' j) hr (fun _ => hshift _)
    D := D
    nonempty := hD
    dir := dir
    gain := totals
    cover := ?_
  }⟩
  -- A single place step is covered by the requested tags.
  intro θ φ h h' v c hstep j
  refine ⟨{k : (P j).I // v ∈ E ⟨j, k⟩}, inferInstance,
    fun a => n ⟨j, a.1⟩ v,
    fun a g => ∀ q : Plane, q 0 ∈ Icc (d j) (u j) →
      |Real.log (q 0) - Real.log ((P j).center a.1)| ≤ ρ j →
      (T.tent j).W (q 0) + δ j ≤ g q,
    _, half_pos (hδ j), fun a => cert _ v a.2, ?_⟩
  intro q hq
  obtain ⟨k, loss, hopen⟩ := (P j).loss (h j) (h' j) (q 0)
  have hj : slice θ j k - slice φ j k = c * dir v ⟨j, k⟩ := by
    simp [hstep, slice]
  rw [hj] at loss
  have hv : v ∈ E ⟨j, k⟩ := by
    by_contra hn
    simp only [dir, ite_eq_right hn, mul_zero, sub_nonpos] at loss
    exact hq.not_ge (loss.trans (le_max_right ..))
  simp only [dir, ite_eq_left hv] at loss
  refine ⟨⟨k, hv⟩, (sub_le_iff_le_add'.mp loss).trans (add_le_add_left (le_max_right ..) _), ?_⟩
  obtain ⟨hs, close, hb⟩ := hopen ((le_max_left ..).trans_lt hq)
  intro g hreq
  apply le_trans _ (hreq q hs close)
  linarith only [hb]

/-- Deduce the activation bound from the sensor laws and thermal comparison. -/
public theorem law_of_thermal [Sensors.Law] (heat : Thermal) : Law := by
  constructor
  intro K A L _ _ _ _ _ _ H i hPF V S T U h r peak d u old hU hh hr hp hw window gain
  let R := r / 2
  have hR : 0 ≤ R := (half_pos hr).le
  rcases isEmpty_or_nonempty T.I with hempty | hT
  · have hle := S.bar_append_le (T := T) V (H.global i) (fun j => isEmptyElim j)
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos hR (sub_nonpos.mpr hle)).trans (mul_nonneg hp.le hU)
  -- Perturbed costs: monotonicity, convexity under uniform lowering.
  obtain ⟨f⟩ := design hp (add_pos_of_nonneg_of_pos hh hr) window gain
  let bent (θ : f.Knob → ℝ) := { T with tent := f.tent θ }
  let P := H.global i
  let B θ := (S ++ bent θ).bar V P
  let C θ t := (S ++ (bent θ).lower (fun _ => t)).bar V P
  have lower : Lowering f.region B C := by
    constructor
    · intro θ hθ φ hφ hle
      exact S.bar_append_mono V P (fun j => .inr
        ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.mono hθ hφ hle j s)⟩)
    · exact fun _ _ => Sensors.Law.convex ..
    · intro θ φ t hθ hφ ht hs
      apply le_antisymm
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.shift hθ hφ ht hs j s).le⟩)
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, ((bent θ).lower (fun _ => t)).has j,
            fun s => le_max_of_le_left (f.shift hθ hφ ht hs j s).ge⟩)
  have hz : ∀ θ ∈ f.region, C θ peak ≤ S.bar V P := by
    intro θ hθ
    apply S.bar_append_le
    intro j s
    change ((f.tent θ j).lower peak).W s ≤ 0
    rw [Tent.W_lower, max_eq_left hp.le]
    exact sub_nonpos.mpr (f.bound hθ j s)
  have hb : ∀ θ ∈ f.region, (S ++ T).bar V P ≤ B θ := by
    intro θ hθ
    apply S.bar_append_mono
    intro j
    refine .inr ⟨_, (bent θ).has j, fun s => ?_⟩
    rcases le_or_gt ((T.tent j).W s) 0 with hs | hs
    · exact le_max_of_le_right hs
    · exact le_max_of_le_left (f.anchor hθ j s hs)
  -- Gain estimate in place-sum notation.
  have : Nonempty f.D := f.nonempty.to_subtype
  let w (v : f.D) := v.val.place.weight
  have mass : 0 < ∑ v, w v :=
    Finset.sum_pos (fun v _ => v.val.place.weight_pos) Finset.univ_nonempty
  have gains : ∀ k, h + R + R ≤ ∑ v, w v * f.dir v k := by
    intro k
    rw [add_assoc, add_halves]
    exact (f.gain k).trans_eq (f.D.sum_attach (fun v => v.place.weight * f.dir v k)).symm
  -- Apply the differentiation lemma; finish with the product formula.
  rw [mul_assoc (4 : ℝ), Finset.mul_sum]
  simp_rw [mul_one_div]
  refine penalty_bound lower f.region_mem hp hz hb (add_nonneg hh hR) hR
    rfl mass (a := fun (v : f.D) => f.dir v) gains ?_
  intro θ hθ
  have hθ' := mem_of_mem_nhds hθ
  have near : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v : f.D, θ - c • f.dir v ∈ f.region := by
    rw [eventually_all]
    intro v
    have ct : ContinuousAt (fun c : ℝ => θ - c • f.dir v) 0 := by fun_prop
    exact ct.eventually (by simpa)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with c step (hc : 0 < c)
  refine Sensors.Law.pf (T := bent θ) (D := f.D) (d := d) (B := fun v => B (θ - c • f.dir v))
    hPF old hh hR hw (f.cut hθ') rfl mass hc ?_
  exact fun ε hε => eventually_all.mpr fun v =>
    heat H i V S (bent θ) (f.tent (θ - c • f.dir v)) v hc (f.cover hθ' (step v) v c rfl) ε hε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
