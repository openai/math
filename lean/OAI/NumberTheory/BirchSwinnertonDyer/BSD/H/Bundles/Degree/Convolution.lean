module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Law

/-!
# Convolution bounds and continuity

Joint convergence, assuming call, degree and mass convergence on both inputs.
For uniform convergence of calls, subtract a reference slope-zero atom
of matching mass. On either side of zero these adjusted calls are monotone,
and convergence also holds at both infinities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree

open BSD.SharedCat MeasureTheory Filter Set Topology

variable {X Y : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  (D : Degree X) (E : Degree Y)

section Split
variable [CompleteSpace X] [CompleteSpace Y]

theorem conv_le_split (a b : ℝ) :
    D.conv E (a+b) ≤ D.call a * size (⊤ : Y) + size (⊤ : X) * E.call b := by
  rw [mul_comm _ (size _), ← E.law_univ, ← smul_eq_mul, ← integral_const,
    ← E.integral_call, ← integral_const_mul,
    ← integral_add (integrable_const _) ((E.integrable_call _).const_mul _)]
  refine integral_mono (D.conv_integrable E _) ((integrable_const _).add
    ((E.integrable_call _).const_mul _)) fun t ↦ ?_
  dsimp only
  rcases le_total t b with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
    exact D.call_anti (by linarith)
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [D.call_sub_le (show a+b-t ≤ a by linarith)]


theorem put_conv_le_split (a b : ℝ) :
    D.conv E (a+b) - (D.val ⊤ * size (⊤ : Y) + size (⊤ : X) * E.val ⊤ -
      (a+b) * (size (⊤ : X) * size (⊤ : Y))) ≤
      D.put a * size (⊤ : Y) + size (⊤ : X) * E.put b := by
  unfold put
  linarith only [D.conv_le_split E a b]

end Split

variable {ι : Type*} {l : Filter ι}

private theorem halfLine {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (anti : ∀ᶠ i in l, Antitone (f i) ∧ (∀ t, 0 ≤ f i t))
    (lim : ∀ t, Tendsto (fun i ↦ f i t) l (𝓝 (g t)))
    (cont : Continuous g) (high : Tendsto g atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t, 0 ≤ t → |f i t - g t| ≤ ε := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp high (ε/3) (by positivity))
  have late (t : ℝ) : ∀ᶠ i in l, -(ε/3) < f i t - g t ∧ f i t - g t < ε/3 := by
    simpa only [Real.dist_eq, abs_lt] using Metric.tendsto_nhds.mp (lim t) (ε/3) (by positivity)
  have compact : ∀ᶠ i in l, ∀ t ∈ Icc 0 b, |f i t - g t| ≤ ε := by
    refine isCompact_Icc.induction_on (p := fun J ↦ ∀ᶠ i in l, ∀ t ∈ J, |f i t - g t| ≤ ε)
      (by simp) (fun _ _ h k ↦ k.mono fun _ hi _ ht ↦ hi _ (h ht))
      (fun _ _ h k ↦ (h.and k).mono fun _ hi t ht ↦ Or.elim ht (hi.1 t) (hi.2 t)) ?_
    intro t _
    obtain ⟨c,d,⟨hc,hd⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (Metric.tendsto_nhds.mp (cont.tendsto t) (ε/3) (by positivity))
    obtain ⟨u,hcu,hut⟩ := exists_between hc
    obtain ⟨v,htv,hvd⟩ := exists_between hd
    have uv := (hut.trans htv).le
    have small (s) (hs : s ∈ Icc u v) : -(ε/3) < g s - g t ∧ g s - g t < ε/3 :=
      abs_lt.mp (h ⟨hcu.trans_le hs.1, hs.2.trans_lt hvd⟩)
    refine ⟨Icc u v, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hut htv), ?_⟩
    filter_upwards [late u,late v,anti] with i hu hv hi s hs
    exact abs_le.mpr ⟨by linarith only [hi.1 hs.2,(small _ hs).2,hv.1,(small v ⟨uv,le_rfl⟩).1],
      by linarith only [hi.1 hs.1,(small _ hs).1,hu.2,(small u ⟨le_rfl,uv⟩).2]⟩
  simp only [Real.dist_eq,sub_zero,abs_lt] at hb
  filter_upwards [compact,late b,anti] with i h k hi t ht
  rcases le_total t b with htb | hbt
  · exact h t ⟨ht,htb⟩
  · exact abs_le.mpr ⟨by linarith only [hi.2 t,(hb t hbt).2,hε],
      by linarith only [k.2,hi.1 hbt,(hb t hbt).1,(hb b le_rfl).2]⟩

variable {X' Y' : ι → Type*}
  [∀ i, Lattice (X' i)] [∀ i, BoundedOrder (X' i)] [∀ i, MetricSpace (X' i)]
  [∀ i, LengthLattice (X' i)]
  [∀ i, Lattice (Y' i)] [∀ i, BoundedOrder (Y' i)] [∀ i, MetricSpace (Y' i)]
  [∀ i, LengthLattice (Y' i)]

structure CallLimit (l : Filter ι) (α : ι → ℝ) (Ds : ∀ i, Degree (X' i)) (D : Degree X) : Prop where
  nonneg : ∀ᶠ i in l, 0 ≤ α i
  mass : Tendsto (fun i ↦ α i * size (⊤ : X' i)) l (𝓝 (size (⊤ : X)))
  deg : Tendsto (fun i ↦ α i * (Ds i).val ⊤) l (𝓝 (D.val ⊤))

  call (s : ℝ) : Tendsto (fun i ↦ α i * (Ds i).call s) l (𝓝 (D.call s))

namespace CallLimit

variable {D E}
  {α β : ι → ℝ} {Ds : ∀ i, Degree (X' i)} {Es : ∀ i, Degree (Y' i)}
  (h : CallLimit l α Ds D)

include h

theorem puts (s : ℝ) : Tendsto (fun i ↦ α i * (Ds i).put s) l (𝓝 (D.put s)) :=
  ((h.call s).sub (h.deg.sub (h.mass.const_mul s))).congr (fun _ ↦ by unfold put; ring)

variable [CompleteSpace X]

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t, |α i * (Ds i).call t - D.call t -
      (α i * size (⊤ : X' i) - size (⊤ : X)) * max (-t) 0| ≤ ε := by
  have c := halfLine (f := fun i t ↦ α i * (Ds i).call t)
    (h.nonneg.mono fun i hi ↦
      ⟨fun _ _ le ↦ mul_le_mul_of_nonneg_left ((Ds i).call_anti le) hi,
        fun _ ↦ mul_nonneg hi (call_nonneg _ _)⟩)
    h.call D.call_lipschitz.continuous D.lim_call hε
  have cont : Continuous D.put :=
    D.call_lipschitz.continuous.sub (continuous_const.sub (continuous_id.mul continuous_const))
  have p := halfLine (f := fun i t ↦ α i * (Ds i).put (-t)) (g := fun t ↦ D.put (-t))
    (h.nonneg.mono fun i hi ↦
      ⟨fun _ _ le ↦ mul_le_mul_of_nonneg_left ((Ds i).put_mono (neg_le_neg le)) hi,
        fun _ ↦ mul_nonneg hi (put_nonneg _ _)⟩)
    (fun t ↦ h.puts _) (cont.comp continuous_neg) (D.lim_put.comp tendsto_neg_atTop_atBot)
    (half_pos hε)
  filter_upwards [c,p,Metric.tendsto_nhds.mp h.deg _ (half_pos hε)] with i hc hp hd t
  rcases le_total 0 t with ht|ht
  · simpa [max_eq_right (neg_nonpos.mpr ht)] using hc t ht
  rw [max_eq_left (neg_nonneg.mpr ht)]
  specialize hp (-t) (neg_nonneg.mpr ht)
  rw [neg_neg,put,put,abs_le] at hp
  rw [Real.dist_eq,abs_lt] at hd
  rw [abs_le]
  constructor <;> linarith only [hp,hd]

variable [∀ i, CompleteSpace (X' i)] [∀ i, CompleteSpace (Y' i)]

private theorem diff (k : CallLimit l β Es E) (s : ℝ) :
    Tendsto (fun i ↦ β i * (α i * (Ds i).conv (Es i) s - D.conv (Es i) s)) l (𝓝 0) := by
  let δ i := α i * size (⊤ : X' i) - size (⊤ : X)
  let I i := α i * (Ds i).conv (Es i) s - D.conv (Es i) s - δ i * (Es i).call s
  have aux : Tendsto (fun i ↦ β i * I i) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := exists_gt (size (⊤ : Y))
    have hη := div_pos hε ((size_nonneg _).trans_lt hM)
    filter_upwards [h.uniform hη,k.mass.eventually (gt_mem_nhds hM),k.nonneg] with i hu hm hb
    have bound : ‖I i‖ ≤ ε/M * size (⊤ : Y' i) := by
      unfold I
      rw [conv, conv, ← integral_call, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub' (((Ds i).conv_integrable _ _).const_mul _) (D.conv_integrable _ _),
        ← integral_sub' ((((Ds i).conv_integrable _ _).const_mul _).sub (D.conv_integrable _ _))
          (((Es i).integrable_call _).const_mul _), ← (Es i).law_univ]
      apply norm_integral_le_of_norm_le_const
      exact Eventually.of_forall fun t ↦ by simpa [δ] using hu (s-t)
    rw [dist_zero_right,norm_mul,Real.norm_of_nonneg hb]
    apply (mul_le_mul_of_nonneg_left bound hb).trans_lt
    rw [mul_left_comm]
    exact (mul_lt_mul_of_pos_left hm hη).trans_eq
      (div_mul_cancel₀ _ ((size_nonneg _).trans_lt hM).ne')
  have a : Tendsto δ l (𝓝 0) := by simpa using h.mass.sub_const (size (⊤ : X))
  have b := aux.add (a.mul (k.call s))
  rw [zero_mul, add_zero] at b
  exact b.congr fun i ↦ by dsimp [I]; ring

omit h [CompleteSpace X] in
theorem const (l : Filter ι) (D : Degree X) : CallLimit l (fun _ ↦ 1) (fun _ ↦ D) D where
  nonneg := .of_forall (fun _ ↦ zero_le_one)
  mass := by simpa using tendsto_const_nhds (x := size (⊤ : X)) (f := l)
  deg := by simpa using tendsto_const_nhds (x := D.val ⊤) (f := l)
  call s := by simpa using tendsto_const_nhds (x := D.call s) (f := l)

theorem conv [CompleteSpace Y] (k : CallLimit l β Es E) (s : ℝ) :
    Tendsto (fun i ↦ α i * β i * (Ds i).conv (Es i) s) l (𝓝 (D.conv E s)) := by
  have r := ((h.diff k s).add (k.diff (const l D) s)).add_const (D.conv E s)
  rw [zero_add,zero_add] at r
  refine r.congr fun i ↦ ?_
  rw [D.conv_comm E,D.conv_comm (Es i)]
  ring

end CallLimit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree
