module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Synth.Words
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches
import OAI.MathematicalPhysics.NewtonianGravity.Two.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Chains
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Synth
section

open Stage Symp Set Filter
open scoped ContDiff Topology

/-! ### Mirrored copies -/

/-- Probe in one coordinate; we use the probe that remains bounded
for the stretched box in the chosen direction. -/
private def probe : Bool → P4 →L[ℝ] ℝ
  | false => delta.comp (ContinuousLinearMap.snd ..)
  | true => delta.comp (ContinuousLinearMap.fst ..)

private theorem probe_mirror (r : Bool) (z : P4) :
    probe r (mirror z) = -probe r z := by
  cases r
  · exact delta_swap z.2
  · exact delta_swap z.1

variable {ι : Type}

private structure Placed (r : Bool) (K : ι → Set P4) (f : ι → P4 → P4) : Prop where
  patches : Patches (canon Q) K f
  pos (i) : ∀ x ∈ K i, 0 < probe r (f i x)

section
variable {K : ι → Set P4} {f g : ι → P4 → P4} {r : Bool}

private def copyK (K : ι → Set P4) : ι ⊕ ι → Set P4 :=
  Sum.elim K fun i => mirror '' K i

private def copy (f : ι → P4 → P4) : ι ⊕ ι → P4 → P4 :=
  Sum.elim f fun i => mirror ∘ f i ∘ mirror

private theorem sym :
    PatchesSym mirror Sum.swap (copyK K) (copy f) where
  mapsTo
    | .inl _ => fun x hx => ⟨x, hx, rfl⟩
    | .inr i => by
      rintro _ ⟨x, hx, rfl⟩
      rw [mirror_invol x]
      exact hx
  equivariant
    | .inl i => .of_forall fun x => congrArg (mirror ∘ f i) (mirror_invol x)
    | .inr i => .of_forall fun x => (mirror_invol (f i (mirror x))).symm

private theorem copies (h : Placed r K f) :
    Patches (canon Q) (copyK K) (copy f) := by
  have h' : Patches (canon Q) (fun i => mirror '' K i) (fun i => mirror ∘ f i ∘ mirror) :=
    h.patches.transport (isSymp_canon _) swapPhase_isChart swapPhase_isChart
      fun i => (h.patches.patch i).convex.linear_image mirror.toLinearMap
  have hd (i j) : Disjoint (f i '' K i) ((mirror ∘ f j ∘ mirror) '' (mirror '' K j)) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, e⟩
    rw [Function.comp_apply, Function.comp_apply, mirror_invol y] at e
    have hx' := h.pos i x hx
    rw [← e, probe_mirror] at hx'
    exact (h.pos j y hy).not_ge (neg_pos.mp hx').le
  constructor
  · rintro (i | i)
    · exact h.patches.patch i
    · exact h'.patch i
  · rintro (i | i) (j | j) hij
    · exact h.patches.disjoint (fun e => hij (congrArg _ e))
    · exact hd i j
    · exact (hd j i).symm
    · exact h'.disjoint (fun e => hij (congrArg _ e))

private theorem approx_forward (ha : EquivApprox) [Finite ι]
    (hf : Placed r K f) (hg : Placed r K g) :
    ∃ w : ℕ → List Letter, ∀ i, CConvOn ∞ atTop (K i) (fun n : ℕ => eval (w n) ∘ f i) (g i) := by
  obtain ⟨U, hU, hc⟩ := ha.approx (isSymp_canon _) mirror_preserves mirror_invol
    Sum.swap_swap words_comp words_id generates (copies hf) (copies hg) sym sym
  choose w hw using hU
  obtain rfl : (fun n => ⇑(eval (w n))) = U := funext hw
  exact ⟨w, fun i => hc (.inl i)⟩

/-- Approximate in either time direction after including mirrored copies. -/
private theorem approx (ha : EquivApprox) [Finite ι]
    (hf : Placed r K f) (hg : Placed r K g) :
    ∃ w : ℕ → List Letter, ∀ i, CConvOn ∞ atTop (K i) (fun n => act r (w n) ∘ f i) (g i) := by
  cases r
  · exact approx_forward ha hf hg
  · obtain ⟨w, hw⟩ := approx_forward ha hg hf
    exact ⟨w, fun i => cConvOn_patch_inverse (isSymp_canon _)
      (hg.patches.patch i) (hf.patches.patch i) (hw i) (fun n => (eval (w n)).left_inv)⟩

/-- The target may vary, provided we test approximation on a fixed enlargement. -/
private theorem varying (ha : EquivApprox) [Finite ι] (hf : Placed r K f)
    {g : ℕ → ι → P4 → P4} (hg : ∀ n, Placed r K (g n)) :
    ∃ w : ℕ → List Letter, ∀ i x, K i ∈ 𝓝 x →
      CConv ∞ atTop x (fun n => act r (w n) ∘ f i - g n i) 0 := by
  obtain ⟨d, _, hd, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let err (n : ℕ) (w : List Letter) (i : ι) := act r w ∘ f i - g n i
  have key (n : ℕ) : ∃ w, ∀ i x, x ∈ K i →
      ContDiffAt ℝ ∞ (err n w i) x ∧ CBound n (err n w i - 0) x (d n) := by
    obtain ⟨u, hu⟩ := approx ha hf (hg n)
    have hc (i) : CConvOn ∞ atTop (K i) (fun l => err n (u l) i) 0 := by
      rw [← sub_self (g n i)]
      exact fun x hx => (hu i x hx).sub (((hg n).patches.patch i).cConvOn x hx)
    have he : ∀ᶠ l in atTop, ∀ i x, x ∈ K i →
        ContDiffAt ℝ ∞ (err n (u l) i) x ∧ CBound n (err n (u l) i - 0) x (d n) := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨_, _, hKU, _, hcd, hb⟩ := (hc i).uniform (hf.patches.patch i).compact
      exact (hcd.and (hb n (WithTop.coe_le_coe.mpr le_top) _ (hd n))).mono
        fun _ h x hx => ⟨h.1 x (hKU hx), h.2 x (hKU hx)⟩
    obtain ⟨l, hl⟩ := he.exists
    exact ⟨u l, hl⟩
  choose w hw using key
  refine ⟨w, fun i x hx => ⟨_, hx, fun _ _ => contDiffAt_const,
    .of_forall (fun n y hy => (hw n i y hy).1), fun k _ ε hε => ?_⟩⟩
  filter_upwards [eventually_ge_atTop k, ht.eventually (ge_mem_nhds hε)] with n hn hde y hy
  have h := (hw n i y hy).2
  exact ⟨h.contDiffAt.of_le (by exact_mod_cast hn),
    fun j hj => (h.bound j (hj.trans hn)).trans hde⟩

end

/-! ### Layout and stretches -/

/-- Where we want the boxes sent, in the respective directions. -/
private def stretch (b : Q) (S : ℝ) (r : Bool) (z : P4) : P4 :=
  let u := S • z.2
  let v := -(S⁻¹ • z.1) + b
  if r then (v, -u) else (u, v)

private theorem face_stretch (b : Q) (S : ℝ) (r : Bool) (z : P4) :
    face r (stretch b S r z) = (S • z.2, side r (-(S⁻¹ • z.1) + b)) := by
  cases r
  · rfl
  · exact Prod.ext (neg_neg _) rfl

private theorem stretch_patch (b : Q) {S : ℝ} (hS : S ≠ 0) (r : Bool)
    {K : Set P4} (hk : IsCompact K) (hc : Convex ℝ K) :
    PatchEmb (canon Q) K (stretch b S r) := by
  let t := (J.trans (dilateEquiv hS)).trans (Equiv.addRight (0, b))
  have ht : Canonical t :=
    (J_chart.trans_one (dilateEquiv_chart hS)).trans_one (IsChart.addRight ..)
  have he (z) : t z = stretch b S false z := by
    change (S • z.2 + 0, S⁻¹ • -z.1 + b) = _
    rw [add_zero, smul_neg]
    rfl
  cases r
  · rw [← funext he]
    exact ht.patch hk hc
  · have : ⇑(t.trans J) = stretch b S true := funext fun z => congrArg J (he z)
    rw [← this]
    exact (ht.trans_one J_chart).patch hk hc

private def far (t : ℝ) : Q := !₂[t, 0]

private theorem delta_far (t : ℝ) : delta (far t) = t := sub_zero _

private theorem stretch_far {K : Set P4} (hk : IsCompact K) (M : ℝ) :
    ∃ b, ∀ S ≥ 1, ∀ r z, z ∈ K → M < probe r (stretch b S r z) := by
  obtain ⟨C, hC⟩ := (hk.image (probe true).continuous).bddAbove
  let d := max 0 C
  obtain ⟨t, ht⟩ := exists_gt (M + d)
  refine ⟨far t, fun S hS r z hz => ?_⟩
  have e : probe r (stretch (far t) S r z) = delta (-(S⁻¹ • z.1) + far t) := by
    cases r <;> rfl
  rw [e, map_add, delta_far, map_neg, map_smul, smul_eq_mul, ← sub_eq_neg_add]
  have hz' : S⁻¹ * delta z.1 ≤ d :=
    calc
      _ ≤ S⁻¹ * d := mul_le_mul_of_nonneg_left
        ((hC ⟨z, hz, rfl⟩).trans (le_max_right ..)) (inv_nonneg.mpr (zero_le_one.trans hS))
      _ ≤ d := mul_le_of_le_one_left (le_max_left ..) (inv_le_one_of_one_le₀ hS)
  exact lt_sub_iff_add_lt.mpr ((add_le_add (le_refl M) hz').trans_lt ht)

private theorem with_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Bil E} {K : Option ι → Set E} {f : Option ι → E → E}
    (h : Patches Ω (fun i => K (some i)) (fun i => f (some i)))
    (hb : PatchEmb Ω (K none) (f none))
    (hd : ∀ i, Disjoint (f none '' K none) (f (some i) '' K (some i))) :
    Patches Ω K f where
  patch
    | none => hb
    | some i => h.patch i
  disjoint := by
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact hd _
    · exact (hd _).symm
    · exact h.disjoint (fun e => hij (congrArg some e))

section
variable {K : Option ι → Set P4} {f : Option ι → P4 → P4} {M : ℝ}

private def replace (f : Option ι → P4 → P4) (b : Q) (S : ℝ) (r : Bool) :
    Option ι → P4 → P4
  | none => stretch b S r
  | some i => f (some i)

private theorem placed_replace {r : Bool} (h : Placed r K f) (hM : 0 ≤ M)
    (hbound : ∀ i x, x ∈ K i → probe r (f i x) ≤ M)
    {b : Q} {S : ℝ} (hS : 1 ≤ S)
    (hfar : ∀ z ∈ K none, M < probe r (stretch b S r z)) :
    Placed r K (replace f b S r) where
  patches := by
    have hb := h.patches.patch none
    refine with_box ⟨fun i => h.patches.patch (some i), ?_⟩
      (stretch_patch _ (zero_lt_one.trans_le hS).ne' r hb.compact hb.convex) ?_
    · intro i j hij
      exact h.patches.disjoint (fun e => hij (Option.some.inj e))
    · refine fun i => disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have hle : probe r (replace f b S r none x) ≤ M := by
        rw [← e]; exact hbound _ _ hy
      exact (hfar x hx).not_ge hle
  pos
    | none, x, hx => hM.trans_lt (hfar x hx)
    | some i, x, hx => h.pos (some i) x hx

end

/-- Two layouts (inputs, outputs), each including its own box, are placed
where both probes are positive. This lets us solve the simultaneous
return/stretch task, currently still in word coordinates. -/
private theorem layout (ha : EquivApprox) [Finite ι] {K : Option ι → Set P4}
    {f : Bool → Option ι → P4 → P4}
    (hf : ∀ s r, Placed r K (f s)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s r i x, x ∈ K i → probe r (f s i x) ≤ M)
    {S : ℕ → ℝ} (hS : ∀ n, 1 ≤ S n) :
    ∃ (b : Q) (w : ℕ → Bool → List Letter),
      (∀ p : ℕ → List Letter, CConvOn ∞ atTop univ (fun n => eval (p n)) id →
        ∀ i x, K (some i) ∈ 𝓝 x →
          CConv ∞ atTop x (fun n => trip (w n) (p n) ∘ f false (some i)) (f true (some i))) ∧
      (∀ r x, K none ∈ 𝓝 x →
        CConv ∞ atTop x
          (fun n => act r (w n r) ∘ f r none - stretch b (S n) r) 0) := by
  obtain ⟨b, hfar⟩ := stretch_far ((hf false false).patches.patch none).compact M
  choose w hw using fun r => varying ha (hf r r) (fun n =>
    placed_replace (hf false r) hM (hb false r) (hS n) (hfar _ (hS n) r))
  refine ⟨b, fun n r => w r n, fun p hp i x hx => ?_, fun r => hw r none⟩
  have hx' := mem_of_mem_nhds hx
  have hf' r := (hf r r).patches.patch (some i)
  have reg (r) : CConv ∞ atTop x (fun n => act r (w r n) ∘ f r (some i)) (f false (some i)) := by
    have h := hw r (some i) x hx
    simp only [replace] at h
    exact (h.add ((hf' false).cConvOn x hx')).congr
      (.of_forall fun _ => (sub_add_cancel _ _).symm)
      (.of_forall fun _ => (zero_add _).symm)
  -- Both regular outputs thus converge smoothly to the same parametrization,
  -- even after applying the pad in one case. While no bounds on word
  -- coefficients or inverses are assumed through this limit, we can use
  -- nonsingularity and the IFT to switch between those approaching inputs
  -- for the final leg.
  exact cConv_change (W := fun n => (act true (w true n)).symm)
    (reg true) ((reg false).post (hp _ (mem_univ _))) (by decide)
    ((hf' false).regularAt (isSymp_canon _) hx').2
    (((hf' true).cConvOn x hx').congr
      (.of_forall fun z => (act true (w true z.1)).left_inv _) .rfl)

/-! ### Translation and gate tests -/

private def tr (C : PC 2 ≃ P4) (g : PC 2 → PC 2) : P4 → P4 :=
  C ∘ g ∘ (pcIso 2).symm

private theorem tr_apply (C : PC 2 ≃ P4) (g : PC 2 → PC 2) (x : PC 2) :
    tr C g (pcIso 2 x) = C (g x) :=
  congrArg (C ∘ g) ((pcIso 2).symm_apply_apply x)

private theorem translate [Finite ι] {K : ι → Set (PC 2)} {f : Bool → ι → PC 2 → PC 2}
    (hf : ∀ s, Patches (std 2) K (f s)) :
    ∃ (C : PC 2 ≃ P4) (M : ℝ), IsChart (std 2) (canon Q) C 1 ∧ 0 ≤ M ∧
      (∀ s r, Placed r (fun i => pcIso 2 '' K i) (fun i => tr C (f s i))) ∧
      ∀ s r i x, x ∈ pcIso 2 '' K i → probe r (tr C (f s i) x) ≤ M := by
  let g s r i x := |probe r (pcIso 2 (f s i x))|
  have h : IsCompact (⋃ s, ⋃ r, ⋃ i, g s r i '' K i) := by
    refine isCompact_iUnion fun s => isCompact_iUnion fun r => isCompact_iUnion fun i => ?_
    have hp := (hf s).patch i
    have hc := hp.continuousOn
    exact hp.compact.image_of_continuousOn
      ((((probe r).continuous.comp (pcIso 2).continuous).comp_continuousOn hc).abs)
  obtain ⟨B, hB⟩ := h.bddAbove
  obtain ⟨t, ht⟩ := exists_gt (max 0 B)
  obtain ⟨ht₀, hBt⟩ := max_lt_iff.mp ht
  let C := (pcIso 2).toEquiv.trans (Equiv.addRight (far t, far t))
  have hc : IsChart (std 2) (canon Q) C 1 :=
    (isChart_pcIso 2).trans_one (IsChart.addRight ..)
  have range (s r i x) (hx : x ∈ pcIso 2 '' K i) :
      probe r (tr C (f s i) x) ∈ Ioc 0 (t + t) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hb : g s r i y ≤ B := hB
      (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨i, y, hy, rfl⟩⟩⟩)
    obtain ⟨hl, hr⟩ := abs_lt.mp (hb.trans_lt hBt)
    have he : probe r (far t, far t) = t := by cases r <;> exact delta_far _
    rw [tr_apply]
    change probe r (_ + (far t, far t)) ∈ _
    rw [map_add, he]
    exact ⟨neg_lt_iff_pos_add.mp hl, add_le_add hr.le le_rfl⟩
  refine ⟨C, t + t, hc, add_nonneg ht₀.le ht₀.le, fun s r => ⟨?_, fun i x hx =>
    (range s r i x hx).1⟩, fun s r i x hx => (range s r i x hx).2⟩
  exact (hf s).transport (isSymp_std _) (isChart_pcIso _) hc
    fun i => ((hf s).patch i).convex.linear_image (pcIso 2).toLinearEquiv.toLinearMap

variable (G : GateTest 2)

private def dom : Option G.ι → Set (PC 2)
  | none => G.D ×ˢ G.A
  | some i => G.K i

private def patches (r : Bool) : Option G.ι → PC 2 → PC 2
  | none => G.box r
  | some i => if r then G.h i else G.g i

private theorem aug (r : Bool) : Patches (std 2) (dom G) (patches G r) := by
  cases r
  · exact with_box G.inputs G.exit_patch G.exit_disjoint
  · exact with_box G.outputs G.entry_patch G.entry_disjoint

private theorem enlarged :
    ∃ K, (∀ i, ∀ x ∈ dom G i, K i ∈ 𝓝 x) ∧
      ∀ r, Patches (std 2) K (patches G r) := by
  have h := eventually_all.mpr fun r => (aug G r).eventually_cthickening (isSymp_std _)
  obtain ⟨d, hd, hK⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_, fun _ _ hx => nhds_le_nhdsSet hx (Metric.cthickening_mem_nhdsSet _ hd), hK⟩

/-- Two gate words, fit for simultaneous installation.

* The return approximation converges smoothly on patches, robust to
  any padding tending smoothly to the identity.
* At the boxes we approximate even the (possibly growing)
  stretched targets with error tending smoothly to zero.
-/
private theorem gates (ha : EquivApprox) {S : ℕ → ℝ} (hS : ∀ n, 1 ≤ S n) :
    ∃ (C : PC 2 ≃ P4) (b : Q) (w : ℕ → Bool → List Letter),
      IsChart (std 2) (canon Q) C 1 ∧
      (∀ p : ℕ → List Letter, CConvOn ∞ atTop univ (fun n => eval (p n)) id →
        ∀ i, CConvOn ∞ atTop (G.K i)
          (fun n => C.symm ∘ trip (w n) (p n) ∘ C ∘ G.g i) (G.h i)) ∧
      (∀ r, CConvOn ∞ atTop (G.D ×ˢ G.A)
        (fun n => act r (w n r) ∘ C ∘ G.box r - stretch b (S n) r ∘ pcIso 2) 0) := by
  obtain ⟨K, hK, hf⟩ := enlarged G
  obtain ⟨C, M, hc, hM, hplaced, hb⟩ := translate hf
  obtain ⟨b, w, hr, ha⟩ := layout ha hplaced hM hb hS
  have hd (i x) (hx : x ∈ dom G i) : pcIso 2 '' K i ∈ 𝓝 (pcIso 2 x) :=
    (pcIso 2).isOpenMap.image_mem_nhds (hK i x hx)
  have hlin (x) : CConv ∞ (atTop (α := ℕ)) x (fun _ => pcIso 2) (pcIso 2) :=
    cConv_fixed (.of_forall fun _ => (pcIso 2).contDiff.contDiffAt)
  refine ⟨C, b, w, hc, fun p hp i x hx => ?_, fun r x hx => ?_⟩
  · have h := (hlin x).post (hr p hp i _ (hd (some i) x hx))
    simpa only [Function.comp_apply, tr_apply, Equiv.symm_apply_apply] using!
      h.comp_left (.of_forall fun _ => (hc.symm_one (isSymp_std _)).contDiff.contDiffAt)
  · simpa only [Pi.sub_apply, Function.comp_apply, tr_apply] using!
      (hlin x).post (ha r _ (hd none x hx))

end

/-! ## Synthesis -/

open Stage Symp Filter Set Metric
open scoped ContDiff Topology

/-! ### Padding convergence -/

private theorem compact_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsCompact s) {k : ℕ} {f : E → F}
    (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) :
    ∃ M, ∀ x ∈ s, CBound k f x M := by
  have h : ∀ᶠ z in atTop ×ˢ 𝓝ˢ s, CBound k f z.2 z.1 := by
    refine hs.mem_prod_nhdsSet_of_forall fun x hx => ?_
    obtain ⟨N, hN⟩ := exists_gt (jNorm k f x)
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop N),
      tendsto_snd.eventually ((cBound_jNorm (hf x hx)).eventually hN)]
    exact fun _ hz hy => hy.mono hz
  obtain ⟨M, hM⟩ := h.curry.exists
  exact ⟨M, hM.self_of_nhdsSet⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ × E → E} (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (0, x) = x)

include hf he

private theorem block_bound (x : E) (k : ℕ) :
    ∃ C, ∀ t, |t| ≤ 1 → ∀ y ∈ closedBall x 1,
      CBound k (fun z => f (t, z) - z) y (C * |t|) := by
  let K := Set.Icc (-1 : ℝ) 1 ×ˢ closedBall x 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall ..)
  have hv : Convex ℝ K := (convex_Icc ..).prod (convex_closedBall ..)
  obtain ⟨M, hM⟩ := compact_bound hK (k := k + 1)
    (fun _ _ => (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  refine ⟨lipCoeff k 1 * M, fun t ht y hy => ?_⟩
  have hseg : segment ℝ (t, y) (0, y) ⊆ K :=
    hv.segment_subset ⟨abs_le.mp ht, hy⟩ ⟨⟨by norm_num, zero_le_one⟩, hy⟩
  have hc (s : ℝ) : CBound k (fun z => (s, z) - (s, y)) y 1 := by
    simp only [Prod.mk_sub_mk, sub_self]
    exact (CBound.zero.prodMk CBound.sub_id).mono (max_le zero_le_one le_rfl)
  have hd : CBound k (fun z => (t, z) - (0, z)) y |t| := by
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact ((CBound.const t).prodMk CBound.zero).mono (max_le le_rfl (abs_nonneg t))
  simpa only [he] using CBound.comp_sub (a := fun z => (t, z)) (b := fun z => (0, z))
    (fun _ hz => hM _ (hseg hz)) (hc _) (hc _) hd

/-- Arbitrarily many blocks of one smooth family through identity;
if total parameter magnitude tends to zero, so does the displacement,
smoothly on compacta. -/
private theorem chain_conv (t : ℕ → ℕ → ℝ) (N : ℕ → ℕ)
    (ht : ∀ n i, |t n i| ≤ 1)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range (N n), |t n i|) atTop (𝓝 0)) :
    CConvOn ∞ atTop univ
      (fun n => chain (fun i x => f (t n i, x)) (N n)) id := by
  have hc (n l : ℕ) : ContDiff ℝ ∞ (chain (fun i x => f (t n i, x)) l) := by
    induction l with
    | zero => exact contDiff_id
    | succ _ ih => exact hf.comp (contDiff_const.prodMk ih)
  intro x _
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨closedBall x (1 / 2), closedBall_mem_nhds _ hp, fun _ _ => contDiffAt_id,
    .of_forall fun n _ _ => (hc n _).contDiffAt, fun k _ ε hε => ?_⟩
  obtain ⟨C, hC⟩ := block_bound hf he x k
  let s n := ∑ i ∈ Finset.range (N n), C * |t n i|
  have h₁ : Tendsto s atTop (𝓝 0) := by
    simpa only [Finset.mul_sum, mul_zero] using hs.const_mul C
  have h₂ : Tendsto (fun n => chainCoeff k * s n) atTop (𝓝 0) := by
    simpa only [mul_zero] using h₁.const_mul (chainCoeff k)
  filter_upwards [h₁.eventually (ge_mem_nhds hp),
    h₂.eventually (ge_mem_nhds zero_lt_one), h₂.eventually (ge_mem_nhds hε)] with n h₁ h₂ h₃ y hy
  exact (CBound.chain_sub_id zero_le_one (f := fun i x => f (t n i, x))
    (fun i _ => hC _ (ht n i)) h₁ h₂ y hy).mono h₃

end

private def block (t : ℝ) (x : P4) : P4 :=
  let f := step t 0
  f (f (f (f x)))

private theorem eval_pad (m : ℝ) (N : ℕ) :
    ⇑(eval (pad m N)) = chain (fun i => block (padLetter m N i).k) N := by
  suffices h : ∀ l,
      ⇑(eval ((List.range l).flatMap (fun i => List.replicate 4 (padLetter m N i)))) =
      chain (fun i => block (padLetter m N i).k) l by
    exact h N
  intro l
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, eval_append,
      Equiv.coe_trans, ih]
    rfl

private theorem geom_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2⁻¹) (N : ℕ) :
    ∑ i ∈ Finset.range N, |r ^ (min i (N - 1 - i) + 1)| ≤ r * (2 + 2) := by
  have h (l : ℕ) : ∑ i ∈ Finset.range l, r ^ i ≤ 2 := by
    induction l with
    | zero => rw [Finset.sum_range_zero]; exact zero_le_two
    | succ l ih =>
      rw [Finset.sum_range_succ', pow_zero]
      simp_rw [pow_succ' r, ← Finset.mul_sum]
      have := (mul_le_mul_of_nonneg_left ih hr).trans
        (mul_le_mul_of_nonneg_right hr' zero_le_two)
      rw [inv_mul_cancel₀ two_ne_zero] at this
      exact (add_le_add this le_rfl).trans one_add_one_eq_two.le
  simp_rw [abs_pow, abs_of_nonneg hr, pow_succ', ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hr
  calc
    _ ≤ ∑ i ∈ Finset.range N, (r ^ i + r ^ (N - 1 - i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases le_total i (N - 1 - i) with hi | hi
      · rw [min_eq_left hi]; exact le_add_of_nonneg_right (pow_nonneg hr _)
      · rw [min_eq_right hi]; exact le_add_of_nonneg_left (pow_nonneg hr _)
    _ ≤ 2 + 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_range_reflect (r ^ ·)]
      exact add_le_add (h N) (h N)

/-- Pads of arbitrary lengths converge smoothly to identity, on the bounded
sets where this will be needed (not a claim at growing box stretches). -/
private theorem pad_conv {m : ℕ → ℝ} (hm : ∀ n, 2 < m n) (ht : Tendsto m atTop atTop)
    (N : ℕ → ℕ) :
    CConvOn ∞ atTop univ (fun n => eval (pad (m n) (N n))) id := by
  have hf : ContDiff ℝ ∞ (fun z : ℝ × P4 => block z.1 z.2) :=
    step_contDiff contDiff_fst 0 (step_contDiff contDiff_fst 0
      (step_contDiff contDiff_fst 0 (step_contDiff contDiff_fst 0 contDiff_snd)))
  have he (x) : block 0 x = x := by
    simp only [block, step_zero, J_cube]
    exact J.apply_symm_apply _
  have hr n := zero_lt_two.trans (hm n)
  simp_rw [eval_pad]
  refine chain_conv hf he (fun n i => (padLetter (m n) (N n) i).k) N ?_ ?_
  · intro n i
    simp only [padLetter, max_eq_left (hm n).le, ← inv_pow, abs_pow,
      abs_of_pos (inv_pos.mpr (hr n))]
    exact pow_le_one₀ (inv_nonneg.mpr (hr n).le)
      (inv_le_one_of_one_le₀ (one_lt_two.trans (hm n)).le)
  · have hh : Tendsto (fun n => (m n)⁻¹ * (2 + 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using! ht.inv_tendsto_atTop.mul_const (2 + 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun n => ?_)
    simp only [padLetter, max_eq_left (hm n).le, ← inv_pow]
    exact geom_bound (inv_nonneg.mpr (hr n).le) (inv_anti₀ zero_lt_two (hm n).le) _

/-! ### Reading high squares -/

private def iso : Rn 2 ≃L[ℝ] Q := (EuclideanSpace.equiv _ _).symm

/-- Aiming at normalized position z.2 on the high square: in the box
we use the inverse stretch on that desired position (accounting for
its offset, unit W, and the scale 1/m of the seed letter). -/
private def aim (m S W : ℝ) (z : Rn 2 × Q) : Rn 2 :=
  iso.symm ((m * W / S) • (z.2 + diag (-1)))

private def readout (r : Bool) (m W : ℝ) (F : PC 2 → P4) : PC 2 → P4 :=
  square (-1) W ∘ dilate m⁻¹ ∘ face r ∘ F

private theorem face_sub (r : Bool) (z w : P4) :
    face r (z - w) = face r z - face r w := by
  cases r
  · rfl
  · simp only [face, ↓reduceIte, Prod.fst_sub, Prod.snd_sub, neg_sub,
      Prod.mk_sub_mk, neg_sub_neg]

private theorem readout_aim {m S W : ℝ} (hm : m ≠ 0) (hS : S ≠ 0) (hW : W ≠ 0)
    (r : Bool) (F : PC 2 → P4) (b : Q) (z : Rn 2 × Q) :
    let x := (z.1, aim m S W z)
    let e := face r (F x - stretch b S r (pcIso 2 x))
    readout r m W F x - (z.2, 0) =
      ((W⁻¹ * m⁻¹) • e.1, (m / W ^ 2) • (e.2 + side r (-(S⁻¹ • iso z.1) + b))) := by
  intro x
  rw [face_sub, face_stretch]
  have h : pcIso 2 x = (iso z.1, (m * W / S) • (z.2 + diag (-1))) :=
    Prod.ext rfl (iso.apply_symm_apply _)
  simp only [h, readout, Function.comp_apply, dilate, square, Prod.mk_sub_mk,
    Prod.fst_sub, Prod.snd_sub, sub_add_cancel, inv_inv, sub_zero]
  have he : W⁻¹ * m⁻¹ * (S * (m * W / S)) = 1 := by
    rw [mul_div_cancel₀ _ hS, mul_assoc, inv_mul_cancel_left₀ hm, inv_mul_cancel₀ hW]
  rw [smul_sub, smul_smul, smul_smul S, smul_smul, smul_smul, he, one_smul, sub_sub, add_comm _ z.2,
    div_eq_mul_inv, mul_comm m]

private theorem face_smooth (r : Bool) : ContDiff ℝ ∞ (face r) := by
  cases r
  · exact contDiff_id
  · exact contDiff_snd.neg.prodMk contDiff_fst.neg

private theorem side_smooth (r : Bool) : ContDiff ℝ ∞ (side r : Q → Q) := by
  cases r
  · exact contDiff_id
  · exact contDiff_id.neg

private theorem aim_hits {G : GateTest 2} {ε : ℝ} (hε : 0 < ε)
    {m S W : ℕ → ℝ} {r : Bool} {F : ℕ → PC 2 → P4} {b : Q}
    (hpos : ∀ n, 0 < m n ∧ 0 < S n ∧ 0 < W n)
    (hS : Tendsto (fun n => (S n)⁻¹) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => m n * W n / S n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => (W n)⁻¹ * (m n)⁻¹) atTop (𝓝 0))
    (h₃ : Tendsto (fun n => m n / W n ^ 2) atTop (𝓝 0))
    (hf : CConvOn ∞ atTop (G.D ×ˢ G.A)
      (fun n => F n - stretch b (S n) r ∘ pcIso 2) 0) :
    ∀ᶠ n in atTop, Hits G.D ε hitTol (readout r (m n) (W n) (F n)) := by
  let a n := aim (m n) (S n) (W n)
  have hi (x : Rn 2 × Q) := cConv_id (k := ∞) (l := atTop (α := ℕ)) (x := x)
  have ha : CConvOn ∞ atTop (G.D ×ˢ target) a 0 := by
    intro x _
    have hd := (hi x).snd.add (cConv_const (tendsto_const_nhds (x := diag (-1))))
    refine (((cConv_const h₁).smul hd).clm iso.symm.toContinuousLinearMap).congr
      (.of_forall fun _ => rfl) ?_
    exact .of_forall fun _ => by simp only [Pi.zero_apply, zero_smul, map_zero]
  have hr : CConvOn ∞ atTop (G.D ×ˢ target)
      (fun n z => readout r (m n) (W n) (F n) (z.1, a n z) - (z.2, 0)) 0 := by
    intro x hx
    have hmem : (x.1, 0) ∈ G.D ×ˢ G.A := ⟨hx.1, mem_of_mem_nhds G.A_nhds⟩
    have he := (((hi x).fst.prodMk (ha x hx)).post (hf _ hmem)).comp_left
      (.of_forall fun _ => (face_smooth r).contDiffAt)
    have hp := (cConv_const hS).smul ((hi x).fst.clm iso.toContinuousLinearMap)
    have hb := (hp.neg.add (cConv_const (tendsto_const_nhds (x := b)))).comp_left
      (.of_forall fun _ => (side_smooth r).contDiffAt)
    refine (((cConv_const h₂).smul he.fst).prodMk
      ((cConv_const h₃).smul (he.snd.add hb))).congr (.of_forall fun ⟨n, z⟩ =>
        readout_aim (hpos n).1.ne' (hpos n).2.1.ne' (hpos n).2.2.ne' r _ b z)
      (.of_forall fun _ => Prod.ext (zero_smul ..).symm (zero_smul ..).symm)
  have hk : IsCompact (G.D ×ˢ target) := G.D_compact.prod (isCompact_closedBall ..)
  have hle : ((1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  filter_upwards [eventually_small (ha.of_le hle) hk hε,
    eventually_small (hr.of_le hle) hk hitTol_pos] with n ha hr
  exact ⟨a n, ha, hr⟩

private theorem every {A : ℕ → Set ℝ} (hA : ∀ n, (A n).Nonempty) {P : ℕ → ℝ → Prop}
    (h : ∀ W : ℕ → ℝ, (∀ n, W n ∈ A n) → ∀ᶠ n in atTop, P n (W n)) :
    ∀ᶠ n in atTop, ∀ x ∈ A n, P n x := by
  have sel (n) : ∃ x ∈ A n, P n x → ∀ y ∈ A n, P n y := by
    by_cases hp : ∀ y ∈ A n, P n y
    · obtain ⟨x, hx⟩ := hA n
      exact ⟨x, hx, fun _ => hp⟩
    · push Not at hp
      obtain ⟨x, hx, hpx⟩ := hp
      exact ⟨x, hx, fun h => (hpx h).elim⟩
  choose W hw hp using sel
  exact (h W hw).mono hp

/-- Given smooth approximation of stretching, for stretch factor m²U we
get access simultaneously for all m ≤ W ≤ U. -/
private theorem seed_hits {G : GateTest 2} {ε : ℝ} (hε : 0 < ε)
    {m U : ℕ → ℝ} (hm : ∀ n, 1 < m n) (hU : ∀ n, m n ≤ U n)
    (ht : Tendsto m atTop atTop) {r : Bool} {F : ℕ → PC 2 → P4} {b : Q}
    (hf : CConvOn ∞ atTop (G.D ×ˢ G.A)
      (fun n => F n - stretch b (m n * (m n * U n)) r ∘ pcIso 2) 0) :
    ∀ᶠ n in atTop, ∀ W ∈ Icc (m n) (U n),
      Hits G.D ε hitTol (readout r (m n) W (F n)) := by
  refine every (fun n => nonempty_Icc.mpr (hU n)) ?_
  intro W hW
  have mp n := zero_lt_one.trans (hm n)
  have wp n := (mp n).trans_le (hW n).1
  have sp n := mul_pos (mp n) (mul_pos (mp n) ((mp n).trans_le (hU n)))
  have wm : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun n => (hW n).1) ht
  have um := tendsto_atTop_mono hU ht
  have mi : Tendsto (fun n => (m n)⁻¹) atTop (𝓝 0) := ht.inv_tendsto_atTop
  have wi : Tendsto (fun n => (W n)⁻¹) atTop (𝓝 0) := wm.inv_tendsto_atTop
  refine aim_hits hε (fun n => ⟨mp n, sp n, wp n⟩) ?_ ?_ ?_ ?_ hf
  · exact (ht.atTop_mul_atTop₀ (ht.atTop_mul_atTop₀ um)).inv_tendsto_atTop
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds mi
      (fun n => (div_pos (mul_pos (mp n) (wp n)) (sp n)).le) fun n => ?_
    rw [div_le_iff₀ (sp n), inv_mul_cancel_left₀ (mp n).ne']
    exact mul_le_mul_of_nonneg_left (hW n).2 (mp n).le
  · simpa only [zero_mul] using wi.mul mi
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds wi
      (fun n => div_nonneg (mp n).le (sq_nonneg _)) fun n => ?_
    rw [div_le_iff₀ (pow_pos (wp n) 2), sq, inv_mul_cancel_left₀ (wp n).ne']
    exact (hW n).1

/-! ### Assembly -/

/-- Synthesis in the free stage with padded access to large squares. -/
public theorem synth (ha : Symp.EquivApprox) : Stage.SynthSpec := by
  intro G k ε hε _ M₀ _
  obtain ⟨m, hm, ht⟩ : ∃ m : ℕ → ℝ, (∀ n, 2 < m n) ∧ Tendsto m atTop atTop :=
    ⟨fun n => max 3 (n : ℝ), fun _ => lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left ..),
      tendsto_atTop_mono (fun _ => le_max_right ..) tendsto_natCast_atTop_atTop⟩
  have m1 n := one_lt_two.trans (hm n)
  let M n := m n ^ 4
  let H n := M n ^ 101
  let U n := H n * M n ^ 2
  have hM n : m n ≤ M n := le_self_pow₀ (m1 n).le (by decide)
  have h1 n := (m1 n).trans_le (hM n)
  have hU n : m n ≤ U n := by
    unfold U H; rw [← pow_add]
    exact (hM n).trans (le_self_pow₀ (h1 n).le (by decide))
  have hS n : 1 ≤ m n * (m n * U n) :=
    one_le_mul_of_one_le_of_one_le (m1 n).le
      (one_le_mul_of_one_le_of_one_le (m1 n).le ((m1 n).le.trans (hU n)))
  obtain ⟨C, b, w, hc, hr, hg⟩ := gates G ha hS
  choose N hN using (fun n => install (w n) (hm n))
  let p n := pad (m n) (N n)
  have ret : ∀ᶠ n in atTop, G.Matches k ε (C.symm ∘ trip (w n) (p n) ∘ C) :=
    G.eventually_matches hε fun i =>
      (hr p (pad_conv hm ht N) i).of_le (WithTop.coe_le_coe.mpr le_top)
  have access : ∀ᶠ n in atTop, ∀ r W, W ∈ Icc (m n) (U n) →
      Hits G.D ε hitTol (readout r (m n) W (act r (w n r) ∘ C ∘ G.box r)) :=
    eventually_all.mpr fun r => seed_hits hε m1 hU ht (hg r)

  obtain ⟨n, hbig, hret, hacc⟩ := ((ht.eventually (eventually_gt_atTop M₀)).and
    (ret.and access)).exists
  obtain ⟨l, D, c, hl, hd, hb, hc', hrt, hreach⟩ := hN n
  refine ⟨l, D, C.trans c, M n, H n, hl, hd, hb, ?_, hbig.trans_le (hM n),
    pow_lt_pow_right₀ (h1 n) (by decide), ?_⟩
  · refine ⟨⟨1, zero_lt_one, hc.trans_one hc'⟩, 1, Nat.one_pos, ?_⟩
    rw [Function.iterate_one]
    have e : (C.trans c).symm ∘ D.full ∘ (C.trans c) = C.symm ∘ trip (w n) (p n) ∘ C := by
      funext x
      rw [Function.comp_apply, Function.comp_apply, Equiv.trans_apply, hrt,
        Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      rfl
    exact e.symm ▸ hret
  · intro r
    obtain ⟨j, hlight, hread⟩ := hreach r
    refine ⟨j, hlight, fun W hW => ?_⟩
    have lo : M n ≤ H n / M n ^ 2 := by
      rw [le_div_iff₀ (pow_pos (zero_lt_one.trans (h1 n)) 2), ← pow_succ']
      exact pow_le_pow_right₀ (h1 n).le (by decide)
    have hv := hacc r W ⟨(hM n).trans (lo.trans hW.1), hW.2⟩
    unfold Reach
    have e : square (-1) W ∘ D.arrive r (sign r j) ∘ D.walk r 0 j ∘ (C.trans c) ∘ G.box r =
        readout r (m n) W (act r (w n r) ∘ C ∘ G.box r) :=
      funext fun x => congrArg (square (-1) W) (hread (C (G.box r x)))
    exact e.symm ▸ hv

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Synth
