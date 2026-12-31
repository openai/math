module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Uniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Growth estimates for classical wavefront methods

This internal module develops:

* Modulation with real cosines and an arbitrary phase shift; amounts
  to testing complex exponentials.
* Polynomial growth of oscillatory test moments (through arbitrary
  parameter derivatives).
* Interpolation: rapid decay for values then gives rapid decay
  for parameter derivatives.
* Nonstationary estimates when testing a uniformly smooth family.
* A use of uniform boundedness turning decay estimates for each smooth
  test amplitude into finite-order bounds on compacta.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology Internal
open scoped Real
open Real (cos)

-- Uniformly use finite-dimensional spaces.

set_option linter.unusedSectionVars false

variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]
variable {A I : Type} {s K : Set P}

/-! ### Polynomial growth and rapid decrease -/

namespace Internal

/-- Smooth family of polynomial growth through all derivatives.
The size scale on the index set is denoted by `r`. -/
structure PolyJet (s : Set P) (r : I → ℝ) (f : I → P → V) : Prop where
  ge (i : I) : 1 ≤ r i
  smooth (i : I) : COn ⊤ (f i) s
  bd {K : Set P} : IsCompact K → K ⊆ s → ∀ w,
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i, ∀ p ∈ K, ‖pds w (f i) p‖ ≤ C * r i ^ m

namespace PolyJet
variable {r : I → ℝ} {f : I → P → V}

theorem deriv (h : PolyJet s r f) (j : κ) : PolyJet s r (fun i => pd j (f i)) where
  ge := h.ge
  smooth i := (h.smooth i).pd j le_top
  bd c d w := by
    simpa only [pds_append, pds_cons, pds_nil] using h.bd c d (w ++ [j])

theorem smul {g : I → P → ℝ} (b : PolyJet s r g) (h : PolyJet s r f) (hs : IsOpen s) :
    PolyJet s r (fun i p => g i p • f i p) where
  ge := h.ge
  smooth i p hp := (b.smooth i p hp).smul (h.smooth i p hp)
  bd c d w := by
    induction w using List.reverseRecOn generalizing g f with
    | nil =>
      obtain ⟨m, C, hC, hc⟩ := h.bd c d []
      obtain ⟨n, B, hB, hb⟩ := b.bd c d []
      refine ⟨n+m, B*C, mul_nonneg hB hC, fun i p hp => ?_⟩
      rw [pds_nil, norm_smul, pow_add, mul_mul_mul_comm B C]
      exact mul_le_mul (hb i p hp) (hc i p hp) (norm_nonneg _) ((norm_nonneg _).trans (hb i p hp))
    | append_singleton w j ih =>
      obtain ⟨m, C, hC, hc⟩ := ih b (h.deriv j)
      obtain ⟨n, B, hB, hb⟩ := ih (b.deriv j) h
      refine ⟨max m n, B+C, add_nonneg hB hC, fun i p hp => ?_⟩
      have e : pd j (fun p => g i p • f i p) =ᶠ[𝓝 p]
          fun q => pd j (g i) q • f i q + g i q • pd j (f i) q :=
        (hs.eventually_mem (d hp)).mono fun q hq =>
          pd_smul _ ((b.smooth i q hq).diff le_top) ((h.smooth i q hq).diff le_top)
      have hb' := b.smooth i p (d hp)
      have hf' := h.smooth i p (d hp)
      rw [pds_append, pds_cons, pds_nil, pds_congr w e, pds_add, add_mul]
      · refine (norm_add_le ..).trans (add_le_add ((hb i p hp).trans ?_) ((hc i p hp).trans ?_))
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h.ge i) (le_max_right ..)) hB
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h.ge i) (le_max_left ..)) hC
      · exact (hb'.pd _ le_top).smul (hf'.lower le_top)
      · exact (hb'.lower le_top).smul (hf'.pd _ le_top)

variable {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
  [Axes Q τ] [Fintype τ]

theorem slice {g : I → P × Q → V} (h : PolyJet (s ×ˢ Set.univ) r g)
    {y : I → Q} {S} (hc : IsCompact S) (hy : ∀ i, y i ∈ S) :
    PolyJet s r (fun i p => g i (p, y i)) where
  ge := h.ge
  smooth i p hp := (h.smooth i (p, y i) ⟨hp, trivial⟩).left
  bd c d w := by
    obtain ⟨m, C, hC, b⟩ := h.bd (c.prod hc) (fun _ hz => ⟨d hz.1, trivial⟩) (w.map Sum.inl)
    refine ⟨m, C, hC, fun i p hp => ?_⟩
    rw [pds_left w ((h.smooth i (p, y i) ⟨d hp, trivial⟩).lower le_top)]
    exact b i _ ⟨hp, hy i⟩

/-! ### Interpolation -/

-- Taylor estimate of order two along the axis.

private theorem slope_bound {g : P → V} (h : COn ⊤ g s) (p : P) (j : κ)
    {a M} (ha : 0 < a)
    (d : ∀ t ∈ Set.Icc 0 a, p + t • axis P j ∈ s)
    (b : ∀ t ∈ Set.Icc 0 a, ‖pd j (pd j g) (p + t • axis P j)‖ ≤ M) :
    a * ‖pd j g p‖ ≤ ‖g (p + a • axis P j)‖ + ‖g p‖ + a * M * a := by
  let x (t : ℝ) := p + t • axis P j
  let G t := g (x t) + (a-t) • pd j g (x t)
  let G' t := (a-t) • pd j (pd j g) (x t)
  have der t (ht : t ∈ Set.Icc 0 a) : HasDerivAt G (G' t) t := by
    have e : HasDerivAt x (axis P j) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (axis P j)).const_add p
    have c := h _ (d t ht)
    have f₁ : HasDerivAt (g ∘ x) (pd j g (x t)) t :=
      (c.diff le_top).hasFDerivAt.comp_hasDerivAt _ e
    have f₂ : HasDerivAt (pd j g ∘ x) (pd j (pd j g) (x t)) t :=
      (c.pd j le_top).diff1.hasFDerivAt.comp_hasDerivAt _ e
    simpa [G'] using! f₁.add (((hasDerivAt_id' t).const_sub a).smul f₂)
  have bound t (ht : t ∈ Set.Ico 0 a) : ‖G' t‖ ≤ a * M := by
    unfold G'
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
    exact mul_le_mul (sub_le_self _ ht.1) (b t ⟨ht.1, ht.2.le⟩) (norm_nonneg _) ha.le
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (der t ht).hasDerivWithinAt) bound a ⟨ha.le, le_rfl⟩
  rw [sub_zero] at key
  calc
    _ = ‖(g (x a) - g p) - (G a - G 0)‖ := by
        simp [G, x, norm_smul, abs_of_pos ha]
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) key)

/-- For a smooth family of polynomial growth, rapid decay through all derivatives
follows from rapid decay through order zero (all estimates on compacta). -/
theorem interpolate (h : PolyJet s r f) (hs : IsOpen s)
    (v : ∀ ⦃K⦄, IsCompact K → K ⊆ s → ∀ n : ℕ, ∃ C, ∀ i, ∀ p ∈ K, r i ^ n * ‖f i p‖ ≤ C)
    (c : IsCompact K) (d : K ⊆ s) (w : List κ) (n : ℕ) :
    ∃ C, ∀ i, ∀ p ∈ K, r i ^ n * ‖pds w (f i) p‖ ≤ C := by
  induction w using List.reverseRecOn generalizing f with
  | nil => exact v c d _
  | append_singleton w j ih =>
    simp only [pds_append, pds_cons, pds_nil]
    apply ih (h.deriv j)
    intro S c d n
    -- Room for Taylor expansion in the parameter.
    obtain ⟨T, ct, dS, dt⟩ := exists_compact_between c hs d
    have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ S, p + t • axis P j ∈ T := by
      refine c.eventually_forall_of_forall_eventually (fun p hp => ?_)
      refine (continuousAt_snd.add (continuousAt_fst.smul continuousAt_const)) ?_
      simpa using mem_interior_iff_mem_nhds.mp (dS hp)
    obtain ⟨δ, hδ, hd⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (mem_nhdsWithin_of_mem_nhds ev)
    obtain ⟨m, C, _, b⟩ := h.bd ct dt [j, j]
    obtain ⟨B, hb⟩ := v ct dt (n + (n+m))
    refine ⟨(B+B+δ*C*δ) / δ, fun i p hp => ?_⟩
    have hr := zero_lt_one.trans_le (h.ge i)
    let a := δ / r i ^ (n+m)
    have ha : 0 < a := div_pos hδ (pow_pos hr _)
    have haδ : a ≤ δ := div_le_self hδ.le (one_le_pow₀ (h.ge i))
    have mem t (ht : t ∈ Set.Icc 0 a) : p + t • axis P j ∈ T :=
      hd ⟨ht.1, ht.2.trans haδ⟩ p hp
    have mp : p ∈ T := interior_subset (dS hp)
    have z := slope_bound (h.smooth i) p j ha (fun t ht => dt (mem t ht))
      (fun t ht => b i _ (mem t ht))
    apply (le_div_iff₀' hδ).mpr
    have scale : r i ^ (n+m) * a = δ := mul_div_cancel₀ δ (pow_pos hr _).ne'
    rw [← scale, mul_left_comm, mul_assoc _ a, ← mul_assoc (r i ^ n), ← pow_add]
    refine (mul_le_mul_of_nonneg_left z (pow_nonneg hr.le _)).trans ?_
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add (hb i _ (mem a ⟨ha.le, le_rfl⟩)) (hb i _ mp)) ?_
    exact le_of_eq (by ring)

end PolyJet

/-! ### Modulation -/

/-- Cosine modulation with frequency k and phase shift t. -/
def modulate {P : Type} (ψ : P → ℝ) (φ : P → V) (k t : ℝ) (x : P) : V :=
  cos (k * ψ x + t) • φ x

variable {ψ : P → ℝ} {φ : P → V} {p : P}

theorem modulate_smooth (h : CAt ⊤ ψ p) (g : CAt ⊤ φ p) (k t : ℝ) :
    CAt ⊤ (modulate ψ φ k t) p :=
  ((contDiffAt_const.mul h).add contDiffAt_const).cos.smul g

theorem pd_modulate (h : CAt ⊤ ψ p) (g : CAt ⊤ φ p) (k t : ℝ) (j : κ) :
    pd j (modulate ψ φ k t) p =
      k • modulate ψ (fun y => pd j ψ y • φ y) k (t+π/2) p +
        modulate ψ (pd j φ) k t p := by
  have d := (((h.diff le_top).hasFDerivAt.const_mul k).add_const t).cos
  unfold modulate
  rw [pd_smul _ d.differentiableAt (g.diff le_top), pd, d.fderiv]
  simp only [← add_assoc, Real.cos_add_pi_div_two, smul_smul]
  rw [smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]
  rfl

private theorem modulate_bd (hs : IsOpen s) (hc : IsCompact K) (d : K ⊆ s)
    (h : COn ⊤ ψ s) (g : COn ⊤ φ s) (w : List κ) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ K, ∀ (k t r : ℝ), 1 ≤ r → |k| ≤ r →
      ‖pds w (modulate ψ φ k t) p‖ ≤ C * r ^ w.length := by
  induction w using List.reverseRecOn generalizing φ with
  | nil =>
    obtain ⟨C, b⟩ := hc.exists_bound_of_continuousOn
      (show ContinuousOn φ K from fun _ hp => (g _ (d hp)).continuousAt.continuousWithinAt)
    refine ⟨max C 0, le_max_right .., fun p hp k t r _ _ => ?_⟩
    rw [pds_nil, modulate, norm_smul, List.length_nil, pow_zero, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      ((b p hp).trans (le_max_left ..))
  | append_singleton w j ih =>
    let b y := pd j ψ y • φ y
    have gb : COn ⊤ b s := fun _ hp => ((h _ hp).pd _ le_top).smul (g _ hp)
    have gd : COn ⊤ (pd j φ) s := g.pd _ le_top
    obtain ⟨B, hB, e⟩ := ih gb
    obtain ⟨C, hC, f⟩ := ih gd
    refine ⟨B+C, add_nonneg hB hC, fun p hp k t r hr hk => ?_⟩
    let L : V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ k
    have eq : pd j (modulate ψ φ k t) =ᶠ[𝓝 p]
        fun q => L (modulate ψ b k (t+π/2) q) + modulate ψ (pd j φ) k t q :=
      (hs.eventually_mem (d hp)).mono fun _ hq => pd_modulate (h _ hq) (g _ hq) k t j
    have sb := (modulate_smooth (h _ (d hp)) (gb _ (d hp)) k (t+π/2)).lower
      (l := w.length) le_top
    rw [pds_append, pds_cons, pds_nil, pds_congr _ eq, pds_add _ (sb.clm L)
      ((modulate_smooth (h _ (d hp)) (gd _ (d hp)) k t).lower le_top),
      pds_clm L _ sb, List.length_append, List.length_singleton, add_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ ((f _ hp k t r hr hk).trans ?_))
    · change ‖k • (_ : V)‖ ≤ _
      rw [norm_smul, pow_succ', mul_left_comm B]
      exact mul_le_mul hk (e _ hp k _ r hr hk) (norm_nonneg _) (zero_le_one.trans hr)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.le_succ _)) hC

end Internal

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
variable {D S : Set E}

theorem Test.modulate {ψ : E → ℝ} {φ : E → V} (g : Test D φ)
    (h : COn ⊤ ψ D) (k t : ℝ) : Test D (modulate ψ φ k t) :=
  g.smul fun _ hx => ((contDiffAt_const.mul (h _ hx)).add contDiffAt_const).cos

variable {ψ : P × E → ℝ} {φ : P × E → V}

theorem TestFamily.of_vanish (g : TestFamily s D φ) (hs : IsOpen s)
    {f : P × E → W} (hf : COn ⊤ f (s ×ˢ D))
    (z : ∀ p ∈ s, ∀ x, φ (p, x) = 0 → f (p, x) = 0) : TestFamily s D f := by
  obtain ⟨S, c, d, m⟩ := g.supp
  have e (p) (hp : p ∈ s) x (hx : f (p, x) ≠ 0) := m p hp x (mt (z p hp x) hx)
  refine ⟨fun ⟨p, x⟩ hp => ?_, S, c, d, e⟩
  by_cases hx : x ∈ S
  · exact hf _ ⟨hp.1, d hx⟩
  refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
  filter_upwards [(hs.prod c.isClosed.isOpen_compl).mem_nhds ⟨hp.1, hx⟩] with y hy
  exact not_not.mp (mt (e _ hy.1 _) hy.2)

theorem TestFamily.modulate (g : TestFamily s D φ)
    (h : COn ⊤ ψ (s ×ˢ D)) (hs : IsOpen s) (k t : ℝ) :
    TestFamily s D (modulate ψ φ k t) := by
  refine g.of_vanish hs (fun z hz =>
    modulate_smooth (h z hz) (g.smooth _ ⟨hz.1, trivial⟩) _ _) ?_
  intro p hp x hx
  rw [Internal.modulate, hx, smul_zero]

variable {L : A → P → (E → V) → W}

/-- Polynomial growth of the oscillating moments and their parameter derivatives.
The exponent can be taken common across amplitudes on the given support compactum. -/
theorem ParamAction.modulate_growth (h : ParamAction s D L) (hs : IsOpen s) (hd : IsOpen D)
    (c : IsCompact K) (d : K ⊆ s) (b : IsCompact S) (e : S ⊆ D)
    (hc : COn ⊤ ψ (s ×ˢ D)) (w : List κ) :
    ∃ m : ℕ, ∀ ⦃φ⦄, TestFamily s S φ → ∃ C, 0 ≤ C ∧
      ∀ a, ∀ p ∈ K, ∀ (k t r : ℝ), 1 ≤ r → |k| ≤ r →
      ‖StableAttractors.pds w (act L (modulate ψ φ k t) a) p‖ ≤ C * r ^ m := by
  obtain ⟨n, C, hC, hb⟩ := act_bound h hs c d b e w
  refine ⟨n + w.length, fun φ g => ?_⟩
  have aux : ∃ B, 0 < B ∧ ∀ l : List (κ ⊕ ι), l.length ≤ n + w.length →
      ∀ z ∈ K ×ˢ S, ∀ (k t r : ℝ), 1 ≤ r → |k| ≤ r →
      ‖StableAttractors.pds l (modulate ψ φ k t) z‖ ≤ B * r ^ l.length := by
    apply simultaneous (List.finite_length_le _ _)
    · intro l B B' le b z hz k t r hr hk
      exact (b z hz k t r hr hk).trans
        (mul_le_mul_of_nonneg_right le (pow_nonneg (zero_le_one.trans hr) _))
    intro l _
    obtain ⟨B, _, z⟩ := modulate_bd (hs.prod hd) (c.prod b) (Set.prod_mono d e) hc
      (fun _ hz => g.smooth _ ⟨hz.1, trivial⟩) l
    exact ⟨B, z⟩
  obtain ⟨B, hB, bf⟩ := aux
  refine ⟨C*B, mul_nonneg hC.le hB.le, fun a p hp k t r hr hk => ?_⟩
  have f := g.modulate (fun _ hz => hc _ ⟨hz.1, e hz.2⟩) hs k t
  rw [mul_assoc]
  apply hb f a p hp
  intro v hv
  apply ((f.cut hs v).test (d hp)).cb (mul_nonneg hB.le (pow_nonneg (zero_le_one.trans hr) _))
  intro l hl y hy
  have m z := f.smooth (p, z) ⟨d hp, trivial⟩
  unfold cut
  simp_rw [fun z => pds_left v ((m z).lower le_top)]
  rw [pds_right l (((m y).pds (l := ⊤) _ le_top).lower le_top), ← pds_append]
  have len : ((l.map Sum.inr) ++ (v.map Sum.inl)).length ≤ n + w.length := by
    simpa using Nat.add_le_add hl hv
  exact (bf _ len _ ⟨hp, hy⟩ k t r hr hk).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr len) hB.le)

theorem ParamAction.modulate_poly (h : ParamAction s D L) (hs : IsOpen s) (hd : IsOpen D)
    (hc : COn ⊤ ψ (s ×ˢ D)) (g : TestFamily s D φ)
    (a : I → A) (k t : I → ℝ) {r} (hr : ∀ i, 1 ≤ r i) (hk : ∀ i, |k i| ≤ r i) :
    PolyJet s r (fun i => act L (modulate ψ φ (k i) (t i)) (a i)) where
  ge := hr
  smooth i := (h.test_family hs (g.modulate hc hs _ _)).smooth _
  bd c d w := by
    obtain ⟨_, b, e, f⟩ := g.localize
    obtain ⟨m, z⟩ := h.modulate_growth hs hd c d b e hc w
    obtain ⟨C, hC, B⟩ := z f
    exact ⟨m, C, hC, fun i p hp => B _ p hp _ _ _ (hr i) (hk i)⟩

/-! ### Nonstationary estimates -/

theorem Test.vanish {f : E → V} (h : Test D f) {x} (hx : x ∉ D) : f x = 0 :=
  not_not.mp (mt h.mem hx)

theorem TestFamily.snd_pd (h : TestFamily s D φ) (i : ι) :
    TestFamily s D (fun z => StableAttractors.pd i (fun y => φ (z.1, y)) z.2) := by
  obtain ⟨S, c, d, g⟩ := h.localize
  exact ⟨fun _ hz => (h.smooth _ hz).pd_snd i le_top, S, c, d,
    fun _ hp _ => ((g.test hp).pd i).mem⟩

theorem UniformOn.snd_pd {u : A → P × E → V} (h : UniformOn (s ×ˢ D) u)
    (hs : IsOpen s) (hd : IsOpen D) (i : ι) :
    UniformOn (s ×ˢ D) (fun a z => StableAttractors.pd i (fun y => u a (z.1, y)) z.2) :=
  (h.pd (Sum.inr i)).congr (hs.prod hd)
    (fun a _ hz => pd_inr i ((h.smooth a _ hz).diff le_top))

section
variable [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]

namespace Internal

private theorem ibp {ψ α β : E → ℝ} (hc : COn ⊤ ψ D) (h : Test D α) (g : Test D β)
    {f : E → V} (hf : COn ⊤ f D) (i : ι)
    (e : ∀ x ∈ D, pd i ψ x • β x = α x)
    {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    k * ‖probe f (modulate ψ α k t)‖ ≤
      ‖probe (pd i f) (modulate ψ β k (t-π/2))‖ +
      ‖probe f (modulate ψ (pd i β) k (t-π/2))‖ := by
  have t₁ := h.modulate hc k t
  have t₂ := g.modulate hc k (t-π/2)
  have t₃ := (g.pd i).modulate hc k (t-π/2)
  have z : pd i (modulate ψ β k (t-π/2)) = k • modulate ψ α k t +
      modulate ψ (pd i β) k (t-π/2) := by
    funext x
    by_cases hx : x ∈ D
    · rw [pd_modulate (hc x hx) g.smooth.contDiffAt, sub_add_cancel]
      simp only [Pi.add_apply, Pi.smul_apply, modulate, e x hx]
    · rw [(t₂.pd i).vanish hx, ((t₁.const_smul k).add t₃).vanish hx]
  rw [probe_pd hf t₂, norm_neg, z, (probe_linear hf).add (t₁.const_smul k) t₃,
    (probe_linear hf).smul t₁]
  refine (le_of_eq ?_).trans (norm_sub_le ..)
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hk]

/-- Rapid decay of oscillating moments for a uniformly smooth input when the phase
has nonvanishing `i`-derivative in space. -/
theorem nonstationary (hs : IsOpen s) (hd : IsOpen D) (c : IsCompact K) (d : K ⊆ s)
    (hc : COn ⊤ ψ (s ×ˢ D))
    (i : ι) (hn : ∀ p ∈ s, ∀ y ∈ D, pd i (fun x => ψ (p, x)) y ≠ 0)
    {u : A → P × E → V} (h : UniformOn (s ×ˢ D) u)
    {α} (f : TestFamily s D α) (m : ℕ) :
    ∃ C, ∀ a, ∀ p ∈ K, ∀ k : ℝ, 1 ≤ k → ∀ t, k^m *
      ‖probe (fun y => u a (p, y)) (fun y => modulate ψ α k t (p, y))‖ ≤ C := by
  induction m generalizing u α with
  | zero =>
    have := IsAxesVolume.haar E
    obtain ⟨S, b, e, g⟩ := f.localize
    obtain ⟨C, b₁⟩ := h.bd (c.prod b) (Set.prod_mono d e) []
    obtain ⟨B, b₂⟩ := (uniform_fixed (A := Unit) f.smooth).bd (c.prod b)
      (Set.prod_mono d (Set.subset_univ _)) []
    refine ⟨(B*C) * volume.real S, fun a p hp k _ t => ?_⟩
    rw [pow_zero, one_mul, probe, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
    · apply norm_setIntegral_le_of_norm_le_const b.measure_lt_top
      intro y hy
      have ha : ‖α (p, y)‖ ≤ B := b₂ () _ ⟨hp, hy⟩
      rw [norm_smul, modulate, norm_smul]
      refine mul_le_mul (le_trans ?_ ha) (b₁ a _ ⟨hp, hy⟩) (norm_nonneg _) ((norm_nonneg _).trans ha)
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    · intro y hy
      rw [modulate, show α (p, y) = 0 from (g.test (d hp)).vanish hy, smul_zero, zero_smul]
  | succ m ih =>
    let β (z : P × E) := (pd i (fun y => ψ (z.1, y)) z.2)⁻¹ * α z
    have g : TestFamily s D β := by
      refine f.of_vanish hs (fun z hz =>
        (((hc z hz).pd_snd i le_top).inv (hn _ hz.1 _ hz.2)).mul
          (f.smooth z ⟨hz.1, trivial⟩)) ?_
      intro p hp x e; dsimp [β]; rw [e, mul_zero]
    obtain ⟨C, b⟩ := ih (h.snd_pd hs hd i) g
    obtain ⟨B, b'⟩ := ih h (g.snd_pd i)
    refine ⟨C+B, fun a p hp k hk t => ?_⟩
    have pos := zero_le_one.trans hk
    have z := ibp (slice_smooth hc (d hp)) (f.test (d hp)) (g.test (d hp))
      (slice_smooth (h.smooth a) (d hp)) i
      (fun x hx => mul_inv_cancel_left₀ (hn p (d hp) x hx) _) pos t
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left z (pow_nonneg pos m)).trans ?_
    rw [mul_add]
    exact add_le_add (b a p hp k hk _) (b' a p hp k hk _)

end Internal
end

/-! ### Uniform boundedness -/

namespace Internal

private theorem weighted_bound {M : I → (E → V) → W} {r : I → ℝ}
    (h : ∀ i, Action S (M i)) (hr : ∀ i, 0 ≤ r i) (hc : IsCompact S)
    (b : ∀ ⦃φ⦄, Test S φ → ∃ C, ∀ i, r i * ‖M i φ‖ ≤ C) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ ⦃φ⦄, Test S φ → ∀ ⦃B⦄, CBd m φ B →
      ∀ i, r i * ‖M i φ‖ ≤ C * B := by
  have g (i : I) : Action S (fun φ => r i • M i φ) :=
    (h i).post (ContinuousLinearMap.lsmul ℝ ℝ _)
  simpa only [Equibounded, norm_smul, Real.norm_of_nonneg (hr _)] using
    uniform_bound g hc (Set.Subset.rfl)
      (by simpa only [norm_smul, Real.norm_of_nonneg (hr _)] using b)

end Internal

variable [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι

namespace Internal

/-- Indexed test response at reading `r`. -/
abbrev response (r : Reading) (u : 𝒲 (E → V)) (n : ℕ) (φ : E → ℝ) :=
  seq (Coeff r u φ) n

end Internal

theorem Valid.response_action {u : 𝒲 (E → V)} (h : Valid D u) (r) (n) :
    Action D (response r u n) := by
  cases r with
  | rep =>
    let : Tick := ⟨n⟩
    exact action_probe h.smooth
  | weak => exact h.action

theorem PWOn.response_action {u : A → 𝒲 (P × E → V)} (h : PWOn u s D)
    (hs : IsOpen s) (hd : IsOpen D) (r) :
    ParamAction s D (fun i : A × ℕ => fun p => response r (fun y => u i.1 (p, y)) i.2) := by
  cases r with
  | rep => exact h.probe_action hs hd
  | weak =>
    have g := h.pair_action hs hd
    exact ⟨fun i _ hp => g.action i.1 hp, fun t => (g.uniform t).reindex Prod.fst⟩

namespace Internal

theorem response_smul (r) (u : 𝒲 (E → V)) (n) (a φ : E → ℝ) :
    response r (fun y => a y • u y) n φ = response r u n (fun y => φ y * a y) := by
  have e [Tick] : probe (fun y => a y • u y) φ = probe u (fun y => φ y * a y) :=
    integral_congr_ae (.of_forall fun y => by dsimp; rw [smul_smul])
  cases r with
  | rep => exact @e ⟨n⟩
  | weak => exact congrArg wlim (funext fun _ => e)

end Internal

/-! ### Plane phases -/

variable {u : A → 𝒲 (P × E → V)} {R : Reading}
variable {p : P} {x ξ : E} {Γ : Set E}

theorem Test.wave {φ} (f : Test D φ) (ξ t) : Test D (waveTest φ ξ t) :=
  f.mul fun _ _ => (((Axes.contDiff_dot _).comp
    (contDiff_const.prodMk contDiff_id)).contDiffAt.add contDiffAt_const).cos

namespace Internal

/-- Zeroth parameter order of `Rapid`. -/
def RapidZero (R : Reading) (u : A → 𝒲 (P × E → V)) (s : Set P) (D Γ : Set E) :=
  ∀ (m : ℕ) (φ), Test D φ → ∃ C, ∀ p ∈ s, ∀ η ∈ Γ,
    ∀ k : ℝ, 1 ≤ k → ∀ (t : ℝ) (a : A) (n : ℕ),
      k ^ m * ‖response R (fun y => u a (p, y)) n (waveTest φ (k • η) t)‖ ≤ C

theorem RapidZero.mono (h : RapidZero R u s D Γ) {Γ'}
    (hs : K ⊆ s) (hd : S ⊆ D) (hg : Γ' ⊆ Γ) : RapidZero R u K S Γ' := fun m φ t =>
  let ⟨C, b⟩ := h m φ (t.mono hd)
  ⟨C, fun p hp η he => b p (hs hp) η (hg he)⟩

structure Mode (A : Type) {Q : Type} (Γ : Set Q) (H : Set ℝ) where
  η : Q
  mem : η ∈ Γ
  k : ℝ
  hk : k ∈ H
  t : ℝ
  a : A
  n : ℕ

theorem response_wave_mul (R : Reading) (u : 𝒲 (E → V)) (b φ : E → ℝ) (ξ t n) :
    response R (fun y => b y • u y) n (waveTest φ ξ t) =
      response R u n (waveTest (fun y => φ y * b y) ξ t) := by
  rw [response_smul]; congr 1; funext; unfold waveTest; ring

/-- Upgrade fixed-amplitude bounds to finite-order estimates on compacta.
Apply uniform boundedness to the response as a function of amplitude alone,
treating all the other parameters of the estimate as indices. -/
theorem quantify {Q : Type} {Γ : Set Q} {H : Set ℝ}
    (h : PWOn u s S) (c : IsCompact S)
    (w : Q → ℝ → ℝ → E → ℝ) (scale : ℝ → ℝ)
    (hw : ∀ η ∈ Γ, ∀ k ∈ H, ∀ t, COn ⊤ (w η k t) S)
    (nn : ∀ k ∈ H, 0 ≤ scale k)
    (b : ∀ ⦃φ⦄, Test S φ → ∃ C, ∀ p ∈ s, ∀ η ∈ Γ, ∀ k ∈ H, ∀ t a n,
      scale k * ‖response R (fun y => u a (p, y)) n (fun y => φ y * w η k t y)‖ ≤ C) :
    ∃ (l : ℕ) (C : ℝ), 0 < C ∧ ∀ ⦃φ⦄, Test S φ → ∀ ⦃B⦄, CBd l φ B →
      ∀ p ∈ s, ∀ η ∈ Γ, ∀ k ∈ H, ∀ t a n,
        scale k * ‖response R (fun y => u a (p, y)) n (fun y => φ y * w η k t y)‖ ≤ C * B := by
  let M (i : s × Mode A Γ H) (φ : E → ℝ) :=
    response R (fun y => u i.2.a (i.1, y)) i.2.n (fun y => φ y * w i.2.η i.2.k i.2.t y)
  have hM : ∀ i, Action S (M i) := by
    rintro ⟨⟨p, hp⟩, η, hη, k, hk, t, a, n⟩
    simp only [M, ← response_smul]
    exact ((h.slice a hp).smul (hw η hη k hk t)).response_action _ _
  obtain ⟨l, C, hC, e⟩ := weighted_bound (r := fun i => scale i.2.k)
    hM (fun i => nn _ i.2.hk) c (fun _ test =>
      let ⟨C, f⟩ := b test
      ⟨C, fun i => f _ i.1.2 _ i.2.mem _ i.2.hk _ _ _⟩)
  exact ⟨l, C, hC, fun _ test _ cb p hp η hη k hk t a n =>
    e test cb (⟨p, hp⟩, ⟨η, hη, k, hk, t, a, n⟩)⟩

theorem RapidZero.quant (b : RapidZero R u s D Γ) (h : PWOn u s D)
    (c : IsCompact S) (d : S ⊆ D) (m : ℕ) :
    ∃ (l : ℕ) (C : ℝ), 0 < C ∧ ∀ ⦃φ⦄, Test S φ → ∀ ⦃B⦄, CBd l φ B →
      ∀ p ∈ s, ∀ η ∈ Γ, ∀ k : ℝ, 1 ≤ k → ∀ t a n,
        k ^ m * ‖response R (fun y => u a (p, y)) n (waveTest φ (k • η) t)‖ ≤ C * B := by
  exact quantify (H := Set.Ici 1) (h.mono Set.Subset.rfl d) c
    (fun η k t y => cos (Axes.dot (k • η) y + t)) (fun k => k^m)
    (fun _ _ _ _ _ _ _ => (((Axes.contDiff_dot _).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.add contDiffAt_const).cos)
    (fun _ hk => pow_nonneg (zero_le_one.trans hk) _) (fun _ t => b m _ (t.mono d))

end Internal

theorem Rapid.zero_order (h : Rapid R u s D Γ) : RapidZero R u s D Γ :=
  h []

theorem Rapid.mono (h : Rapid R u s D Γ) {Γ'}
    (hs : K ⊆ s) (hd : S ⊆ D) (hg : Γ' ⊆ Γ) : Rapid R u K S Γ' := fun w m φ t =>
  let ⟨C, b⟩ := h w m φ (t.mono hd)
  ⟨C, fun p hp η he => b p (hs hp) η (hg he)⟩

namespace Internal

theorem response_pds (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    (R : Reading) {φ} (t : Test D φ) (a n) (hp : p ∈ s) (w : List κ) :
    pds w (fun q => response R (fun y => u a (q, y)) n φ) p = response R (cut (u a) w p) n φ := by
  cases R with
  | rep =>
    let : Tick := ⟨n⟩
    exact (probe_derivatives (h.family.smooth a) hp t).2 w
  | weak => exact h.pds_pair hs hd a hp t w

end Internal

omit ι in
theorem Test.fixed_family {φ : E → V} (h : Test D φ) :
    TestFamily s D (fun z => φ z.2) :=
  ⟨fun _ _ => (h.smooth.comp contDiff_snd).contDiffAt,
    _, h.compact, h.supp, fun _ _ _ hx => subset_closure hx⟩

namespace Internal

theorem plane_poly (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    (R : Reading) {φ} (f : Test D φ) (a : I → A) (n : I → ℕ)
    {η : I → E} (k t : I → ℝ) (c : IsCompact Γ) (m : ∀ i, η i ∈ Γ)
    {r} (hr : ∀ i, 1 ≤ r i) (hk : ∀ i, |k i| ≤ r i) :
    PolyJet s r (fun i p => response R (fun y => u (a i) (p, y)) (n i)
      (waveTest φ (k i • η i) (t i))) := by
  let L (i : A × ℕ) (z : P × E) := response R (fun y => u i.1 (z.1, y)) i.2
  have H : ParamAction (s ×ˢ Set.univ) D L := by
    have g := h.response_action hs hd R
    exact ⟨fun i _ hz => g.action i hz.1, fun x => (g.uniform x).comp hs
      (fun _ _ => contDiffAt_fst) (fun _ hz => hz.1)⟩
  have smooth : COn ⊤ (fun z : (P × E) × E => Axes.dot z.1.2 z.2)
      ((s ×ˢ Set.univ) ×ˢ D) :=
    fun _ _ => ((Axes.contDiff_dot _).comp
      (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt
  have b := H.modulate_poly (hs.prod isOpen_univ) hd smooth
    f.fixed_family (fun i => (a i, n i)) k t hr hk
  unfold waveTest
  simpa only [act, L, modulate, Axes.smul_dot, smul_eq_mul, mul_comm _ (φ _)]
    using b.slice c m

theorem RapidZero.full (v : RapidZero R u s D Γ) (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    (b : IsCompact Γ) (c : IsCompact K) (d : K ⊆ s) :
    Rapid R u K D Γ := by
  intro w m φ f
  have H := plane_poly h hs hd R f (I := Mode A Γ (Set.Ici 1)) Mode.a Mode.n Mode.k Mode.t
    b Mode.mem Mode.hk (fun i => (abs_of_pos (zero_lt_one.trans_le i.hk)).le)
  have hh := H.interpolate hs (fun _ _ e n => by
    obtain ⟨C, B⟩ := v n φ f
    exact ⟨C, fun i p hp => B p (e hp) _ i.mem _ i.hk _ _ _⟩)
    c d w m
  obtain ⟨C, B⟩ := hh
  refine ⟨C, fun p hp η mη k hk t a n => ?_⟩
  have z := B ⟨η, mη, k, hk, t, a, n⟩ p hp
  rwa [response_pds h hs hd R (f.wave _ _) _ _ (d hp)] at z

end Internal

/-! ### Taking common neighborhoods -/

open Metric

namespace Internal

omit ι
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {x : X} {y : Y}

theorem small_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin

theorem small {S} (h : S ∈ 𝓝 x) :
    ∀ᶠ ε in 𝓝[>] 0, closedBall x ε ⊆ S := by
  obtain ⟨δ, hδ, d⟩ := nhds_basis_closedBall.mem_iff.mp h
  exact (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hδ)).mono
    fun _ he => (closedBall_subset_closedBall he).trans d

theorem small_prod {U} (h : U ∈ 𝓝 (x, y)) :
    ∀ᶠ ε in 𝓝[>] 0, closedBall x ε ×ˢ closedBall y ε ⊆ U := by
  simpa only [closedBall_prod_same] using small h

theorem small₂ {Q : X × Y → Prop} (h : ∀ᶠ z in 𝓝 (x, y), Q z) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ x' ∈ closedBall x ε, ∀ y' ∈ closedBall y ε, Q (x', y') :=
  (small_prod h).mono fun _ d _ hx _ hy => d ⟨hx, hy⟩

end Internal

theorem PWAt.small_box (h : PWAt u p x) :
    ∀ᶠ ε in 𝓝[>] 0, PWOn u (closedBall p ε) (closedBall x ε) :=
  small₂ h.near

namespace Internal

theorem rapid_small (h : ¬Front R u p x ξ) (ne : ξ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] 0, Rapid R u (closedBall p ε) (closedBall x ε) (closedBall ξ ε) := by
  rw [Front, not_and_or] at h
  obtain ⟨s, hs, D, hd, Γ, hg, b⟩ := not_not.mp (h.resolve_left (not_not.mpr ne))
  filter_upwards [small hs, small hd, small hg] with _ d e f using b.mono d e f

theorem RapidZero.regular (b : RapidZero R u s D Γ) (h : PWAt u p x)
    (hs : s ∈ 𝓝 p) (hd : D ∈ 𝓝 x) (hg : Γ ∈ 𝓝 ξ) :
    ¬Front R u p x ξ := by
  obtain ⟨ε, pos, H, d, e, f⟩ := (small_pos.and (h.small_box.and
    ((small hs).and ((small hd).and (small hg))))).exists
  intro g
  refine g.2 ⟨_, closedBall_mem_nhds p (half_pos pos), _,
    ball_mem_nhds x pos, _, closedBall_mem_nhds ξ pos, ?_⟩
  exact (b.mono (ball_subset_closedBall.trans d) (ball_subset_closedBall.trans e) f).full
    (H.mono ball_subset_closedBall ball_subset_closedBall) isOpen_ball isOpen_ball
    (isCompact_closedBall ..) (isCompact_closedBall ..)
    (closedBall_subset_ball (half_lt_self pos))

theorem by_small (g : Front R u p x ξ) (h : PWAt u p x)
    (b : ∀ᶠ ε in 𝓝[>] 0,
      RapidZero R u (closedBall p ε) (closedBall x ε) (closedBall ξ ε)) : False :=
  let ⟨_, pos, f⟩ := (small_pos.and b).exists
  f.regular h (closedBall_mem_nhds _ pos) (closedBall_mem_nhds _ pos) (closedBall_mem_nhds _ pos) g

end Internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
