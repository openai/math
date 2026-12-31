module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PropEngine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.StatKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Backstage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.OTor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Operator costs for horizontal covariance

For operators on arrays of spatial modes. We use both operator norm (`.op`)
and Hilbert-Schmidt norm scaled by the noise weight a (`.hs`), with a
finite gate S of cost order a⁻² in rank.

We prove elementary cost rules, Duhamel estimates, and estimates on
the normalized physical kernel, including a slice estimate for its
diagonal via Hilbert-Schmidt cost. See V.D3.

* `Bulk`: operator cost. `.ease` downgrade op→hs.
* `glimpse`: normalized physical kernel. `Bulk.kernel` (op) pointwise,
  `.kernel_diag` (hs) slice.
* `Stays`: stable evolution for generators occupying the gate. `Drift`:
  bound for defect of covariance evolution, without a bound for the covariance
  itself. Duhamel, reference change, comparison with exact `predict`.
* `Loud`: field in slice representation, operator from noise. `gramOp`:
  horizontal covariance without scaling. `Drift.of_state`:
  approximate evolution implies covariance defect bound.
* `crateOp`, `gop` (gated quantization) and exact formulas.
  `Bulk.left_hs`: normalized Hilbert-Schmidt bound for left
  quantization via slice bounds on the symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Set

variable {I J K : Type}

/-- Gate occupied by modes S, all components. -/
abbrev hatch (S : Finset (Λ 3)) (I : Type) : Set (Λ 3 × I) :=
  (S : Set _) ×ˢ univ

abbrev Crate (S : Finset (Λ 3)) : FOp 3 I J → Prop :=
  Box (hatch S I) (hatch S J)

theorem finite_hatch (S : Finset (Λ 3)) (I : Type) [Finite I] : (hatch S I).Finite :=
  S.finite_toSet.prod (finite_univ)

/-- Cost flavor. -/
inductive Load
| op | hs

variable [Freq]
local notation "N" => Freq.N
local notation "a₀" => noiseWeight N

/-- A gate of sufficiently small rank. -/
def LightGate (b : Budget) (S : Hy (Finset (Λ 3))) : Prop :=
  Real.sqrt S.card ≲[b] a₀⁻¹

/-- Select the corresponding bound. -/
def Load.wants (e : Load) (o h : Prop) : Prop :=
  match e with
  | .op => o
  | .hs => h

/-- A gated bound. -/
structure Bulk (b : Budget) (S : Hy (Finset (Λ 3))) (e : Load)
    (T : Hy (FOp 3 I J)) (A : Hy ℝ) : Prop where
  crate : Ev (Crate S T)
  cost : e.wants (OBd b 1 1 T A) (OBall b 1 (vecOp T) (A * a₀⁻¹))

variable {b b' : Budget} {S : Hy (Finset (Λ 3))} {e : Load} {A B : Hy ℝ}
variable {T T' : Hy (FOp 3 I J)} {U : Hy (FOp 3 J K)}

namespace Bulk

theorem ob (h : Bulk b S .op T A) : OBd b 1 1 T A := h.cost

theorem hb (h : Bulk b S .hs T A) : OBall b 1 (vecOp T) (A * a₀⁻¹) := h.cost

theorem trans (h : Bulk b S e T A) (g : A ≲[b] B) : Bulk b S e T B := by
  refine ⟨h.crate, ?_⟩
  cases e
  · exact h.ob.trans g
  · exact h.hb.trans (g.mul (.refl _))

theorem mono (h : Bulk b S e T A) (g : b ≤ b') : Bulk b' S e T A := by
  refine ⟨h.crate, ?_⟩
  cases e
  · exact h.ob.mono g
  · exact h.hb.mono g

theorem congr (h : Bulk b S e T A) (g : Ev (T = T')) : Bulk b S e T' A := by
  refine ⟨?_, ?_⟩
  · filter_upwards [g, h.crate] with _ g h
    rwa [← g]
  cases e
  · exact h.ob.congr g
  · exact h.hb.congr (g.mono (congrArg _))

theorem zero : Bulk b S e (0 : Hy (FOp 3 I J)) A := by
  refine ⟨.of_forall box_zero, ?_⟩
  cases e
  · exact RBd.zero
  · simp only [map_zero]
    exact RBall.zero

theorem add (h : Bulk b S e T A) (g : Bulk b S e T' A) : Bulk b S e (T + T') A := by
  refine ⟨(h.crate.and g.crate).mono (fun h => h.1.add h.2), ?_⟩
  cases e
  · exact h.ob.add g.ob
  · simp only [map_add]
    exact h.hb.add g.hb

theorem neg (h : Bulk b S e T A) : Bulk b S e (-T) A := by
  refine ⟨h.crate.mono Box.neg, ?_⟩
  cases e
  · exact h.ob.neg
  · simp only [map_neg]
    exact h.hb.neg

theorem sub (h : Bulk b S e T A) (g : Bulk b S e T' A) : Bulk b S e (T - T') A := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sub_symm (h : Bulk b S e (T - T') A) : Bulk b S e (T' - T) A := by
  simpa only [neg_sub] using h.neg

theorem sub_trans (h : Bulk b S e (T - T') A) {V : Hy (FOp 3 I J)}
    (g : Bulk b S e (T' - V) A) : Bulk b S e (T - V) A := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem smul (h : Bulk b S e T A) {c : Hy ℂ} (g : ‖c‖ ≲[b] B) :
    Bulk b S e (c • T) (B * A) := by
  refine ⟨h.crate.mono (fun h => h.smul _), ?_⟩
  cases e
  · exact h.ob.smul g
  · simp only [map_smul, mul_assoc]
    exact h.hb.smul g

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → FOp 3 I J)}
    (h : ∀ i ∈ s, Bulk b S e (f i) A) : Bulk b S e (∑ i ∈ s, f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem star (h : Bulk b S e T A) : Bulk b S e (adj T) A := by
  refine ⟨h.crate.mono Box.adjoint, ?_⟩
  cases e
  · simpa only [Load.wants, inv_one] using h.ob.adj
  · exact h.hb.vec_adj_one

theorem boxed [Finite I] [Finite J] (h : Bulk b S e T A) : Ev (Boxed T) :=
  h.crate.mono fun h => h.boxed (finite_hatch ..) (finite_hatch ..)

theorem maps [Finite I] [Finite J] (h : Bulk b S e T A) : Ev (Maps 1 1 T) :=
  h.boxed.mono fun h => h.maps_all _ _

theorem comp [Finite J] [Finite K] (h : Bulk b S e U B) (g : Bulk b S .op T A) :
    Bulk b S e (U ∘ₗ T) (B * A) := by
  refine ⟨(h.crate.and g.crate).mono (fun h => h.1.comp h.2), ?_⟩
  cases e
  · exact h.ob.comp g.ob
  · simpa only [Load.wants, mul_right_comm] using h.hb.vec_comp_one g.ob h.maps

theorem comp_right (h : Bulk b S .op U B) (g : Bulk b S e T A) :
    Bulk b S e (U ∘ₗ T) (B * A) := by
  refine ⟨(h.crate.and g.crate).mono (fun h => h.1.comp h.2), ?_⟩
  cases e
  · exact h.ob.comp g.ob
  · simp only [mul_assoc]
    exact h.ob.vec_comp_one g.hb

end Bulk

theorem LightGate.mono (h : LightGate b S) (hb : b ≤ b') : LightGate b' S :=
  Budget.Bound.mono h hb

theorem LightGate.rank (h : LightGate b S) (I : Type) :
    Real.sqrt (hatch S I).ncard ≲[b] a₀⁻¹ := by
  simp only [hatch, ncard_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    ncard_coe_finset]
  simpa only [mul_one] using Budget.Bound.mul h
    (b.of_bound (.const (Real.sqrt (univ : Set I).ncard)))

theorem Bulk.ease [Finite I] (h : Bulk b S .op T A) (hg : LightGate b S) :
    Bulk b S e T A := by
  cases e
  · exact h
  · exact ⟨h.crate,
      (h.ob.vec_in_one (h.crate.mono Box.inp) (.of_forall (finite_hatch ..))).trans
        ((Budget.Bound.refl _).mul (hg.rank I))⟩

omit [Freq] in
private theorem via_cols {s : Set I} (hs : s.Finite) {L : Op I J} (hi : InSupp s L)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, Ball 1 (L (unit i)) r) :
    Ball 1 (vecOp L) (r * Real.sqrt s.ncard) := by
  rw [← Wt.one_prod_one]
  refine Ball.of_cols (r := s.indicator fun _ => r) (fun i => ?_) ?_
  · show Ball _ (L (unit i)) _
    by_cases hm : i ∈ s
    · rw [indicator_of_mem hm]
      exact h i hm
    rw [indicator_of_notMem hm, hi.read (y := 0), map_zero]
    · exact Ball.zero
    · intro j hj
      exact unit_of_ne (ne_of_mem_of_not_mem hj hm)
  have hg := ball_vec_projOp hs 1
  rw [projOp, ball_vec_diagOp, mul_inv_cancel] at hg
  have hg' := hg.smul (r : ℂ)
  have e : (r : ℂ) • s.indicator (fun _ => (1 : ℂ)) =
      fun i => Complex.ofReal (s.indicator (fun _ => r) i) := by
    funext i
    by_cases hm : i ∈ s <;> simp [hm]
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, e] at hg'

theorem Bulk.of_cols [Finite I] (hg : LightGate b S) (hc : Ev (Crate S T))
    (h : ∀ i : Hy (Λ 3 × I), Ev (i ∈ hatch S I) → OBall b 1 (T (unit i)) A) :
    Bulk b S .hs T A := by
  cases isEmpty_or_nonempty I
  · refine ⟨hc, _, ?_, (Budget.Bound.zero (b := b)).mul (hg.rank I)⟩
    filter_upwards [hc] with _ hc using
      via_cols (finite_hatch ..) hc.inp le_rfl (fun i => isEmptyElim i.2)
  obtain ⟨r, hr, hr', hh⟩ := (wg_evValid _).uniform_const (fun i => i ∈ hatch S I)
    (fun i => T (unit i)) A h
  refine ⟨hc, _, ?_, hr.mul (hg.rank I)⟩
  filter_upwards [hc, hr', hh] with _ hc hr' hh using via_cols (finite_hatch ..) hc.inp hr' hh

omit [Freq] in
private theorem of_sq (h : A ^ 2 ≲[b] B ^ 2) : A ≲[b] B := by
  obtain ⟨c, hc, _, g⟩ := h
  refine b.of_at (b.max_ok (b.const 1) hc) ?_
  filter_upwards [g] with _ g
  refine le_of_sq_le_sq ?_ (mul_nonneg (zero_le_one.trans (le_max_left ..)) (abs_nonneg _))
  rw [mul_pow, sq_abs, sq_abs]
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)] at g
  exact g.trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (by decide))) (sq_nonneg _))

theorem LightGate.of_freq (h : ∀ k : Hy (Λ 3), Ev (k ∈ S) → ‖freq k‖ ≲[b] N) :
    LightGate b S := by
  obtain ⟨c, hc, hc0, g⟩ := b.uniform (fun k => k ∈ S) (fun k => ‖freq k‖) (fun _ => N) h
  apply of_sq
  have hcub : (c * |N| + 1)^3 ≲[b] N ^ 3 :=
    ((GRel.scale (b.bound_one.mpr hc) N).add
      (b.of_bound (.of_le (.of_forall zero_le_one) (Freq.huge.one_lt.mono le_of_lt)))).pow _
  refine Budget.Bound.trans ?_ (hcub.trans ?_)
  · refine b.of_bound (.of_le (.of_forall (sq_nonneg _)) ?_)
    filter_upwards [hc0, g] with _ hc0 g
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    refine le_trans ?_ (card_freqBall_le (mul_nonneg hc0.le (abs_nonneg _)))
    exact_mod_cast Finset.card_le_card (show S ⊆ freqBall 3 (c * |N|) from
      fun k hk => mem_freqBall.mpr ((le_abs_self _).trans (g k hk)))
  · refine b.of_bound (.of_ev_eq ?_)
    filter_upwards [Freq.huge.pos] with _ h
    rw [noiseWeight, ← Real.rpow_neg h.le, ← Real.rpow_mul_natCast h.le]
    norm_num

/-! ## Normalized physical kernel -/

/-- Normalized kernel as a linear map in the operator. -/
def glimpse (n : ℝ) (x y : V 3) : FOp 3 I J →ₗ[ℂ] Matrix J I ℂ :=
  (noiseWeight n)^2 • physKernelL x y

theorem noise_pos : Ev (0 < a₀) :=
  Freq.huge.pos.mono fun h => Real.rpow_pos_of_pos h _

theorem LightGate.refund (h : LightGate b S) (hr : A ≲[b] B * a₀⁻¹) :
    a₀^2 * (Real.sqrt S.card * A) ≲[b] B := by
  refine ((Budget.Bound.refl _).mul (Budget.Bound.mul h hr)).trans ?_
  refine b.of_bound (.of_ev_eq ?_)
  filter_upwards [noise_pos] with _ hn
  field_simp

theorem LightGate.size (h : LightGate b S) :
    a₀^2 * S.card ≲[b] 1 := by
  have ht : Real.sqrt S.card ≲[b] 1 * a₀⁻¹ := by simpa only [one_mul, LightGate] using h
  simpa using h.refund ht

section

variable [Fintype I] [Fintype J]

theorem Bulk.kernel (h : Bulk b S .op T A) (hg : LightGate b S)
    (x y : Hy (V 3)) : ‖glimpse N x y T‖ ≲[b] A := by
  obtain ⟨r, ht, hr⟩ := h.ob
  refine Budget.Bound.trans (y := a₀^2 * S.card * r) ?_ ?_
  · refine b.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_)
    filter_upwards [ht, h.crate] with _ ht hc
    rw [glimpse, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff
      (mul_nonneg (Nat.cast_nonneg _) (Bd.nonneg ht))).mpr (fun j i => ?_)) (sq_nonneg _)
    simpa only [physKernelL_apply, Real.mul_self_sqrt (Nat.cast_nonneg _)] using
      hc.physKernel_bound ht x y j i
  · simpa only [one_mul] using hg.size.mul hr

theorem Bulk.kernel_diag (h : Bulk b S .hs T A) (hg : LightGate b S) :
    OTor b (fun x => glimpse N x x T) A := by
  obtain ⟨r, ht, hr⟩ := h.hb
  have hd : OTor b (fun x => physKernel T x x) (Real.sqrt S.card * r) := by
    refine OTor.matrix_iff.mpr fun j i => OTor.of_analyze ?_ ?_ ?_
    · exact .of_forall ((physKernel_tper_diag T).map fun g => g j i)
    · filter_upwards [h.crate] with _ hc
      have g := (hc.contDiff_physKernel (m := 0) j i).continuous.comp
        (continuous_id.prodMk continuous_id)
      exact g
    · refine ⟨_, ?_, .refl _⟩
      filter_upwards [h.crate, ht] with _ hc ht
      simpa only [add_zero] using! hc.analyze_diag_bound ht 0 j i
  exact (hd.rsmul (.refl (a₀^2))).trans (hg.refund hr)

end

/-! ## Duhamel -/

variable {P : Hy (Set ℝ)} {t s : Hy ℝ}
variable {G : Hy (ℝ → FOp 3 J J)} {H : Hy (ℝ → FOp 3 I I)}

/-- A stable propagator using the same gate S. -/
structure Stays (b : Budget) (S : Hy (Finset (Λ 3))) (P : Hy (Set ℝ))
    (G : Hy (ℝ → FOp 3 J J)) : Prop where
  gen : Ev (FGenOn P (hatch S J) G)
  engine : PropEngine b P G
  duration ⦃t s : Hy ℝ⦄ : Ev (t ∈ P) → Ev (s ∈ P) → |t - s| ≲[b] 1

namespace Stays

omit [Freq] in
theorem restrict (g : Stays b S P G) {Q : Hy (Set ℝ)}
    (hi : Ev (IsPreconnected Q)) (he : Ev (Q ⊆ P)) :
    Stays b S Q G where
  gen := by
    filter_upwards [g.gen, hi, he] with _ h hi he using h.mono hi he
  engine := g.engine.restrict hi he
  duration _ _ ht hs :=
    g.duration (by filter_upwards [he, ht] with _ he ht using he ht)
      (by filter_upwards [he, hs] with _ he hs using he hs)

omit [Freq] in
theorem mono (g : Stays b S P G) (hb : b ≤ b') : Stays b' S P G :=
  ⟨g.gen, g.engine.mono hb, fun _ _ ht hs => (g.duration ht hs).mono hb⟩

variable [Finite I] [Finite J]

theorem send (g : Stays b S P G) (h : Stays b S P H)
    (ht : Ev (t ∈ P)) (hs : Ev (s ∈ P))
    (hc : Bulk b S e T A) :
    Bulk b S e (transmit G H t s T) A := by
  refine ⟨?_, ?_⟩
  · filter_upwards [g.gen, h.gen, hs, ht, hc.crate] with _ g h hs ht hc
      using g.transmit_box h hs ht hc
  cases e
  · exact g.engine.transmit_bound h.engine ht hs hc.ob
  · have hright := (h.engine.bound ht hs).adj
    simp only [inv_one] at hright
    have he := (g.engine.bound ht hs).vec_comp_one (hc.hb.vec_comp_one hright hc.maps)
    simp only [mul_one, one_mul] at he
    exact he

variable {C C' : Hy (ℝ → FOp 3 I J)}

omit [Finite I] [Finite J] in
theorem mean (g : Stays b S P G) (hs : Ev (s ∈ P)) (ht : Ev (t ∈ P))
    (hd : Ev (OpDerivOn P C C')) (hc : Ev (Crate S (C t - C s)))
    (h : ∀ r : Hy ℝ, Ev (r ∈ P) → Bulk b S e (C' r) A) :
    Bulk b S e (C t - C s) A := by
  have hmul (v : Hy ℝ) : v * |t - s| ≲[b] v := by
    simpa only [mul_one] using (Budget.Bound.refl v).mul (g.duration ht hs)
  refine ⟨hc, ?_⟩
  cases e
  · exact (RBd.mean hd g.engine.interval hs ht (fun _ hr => (h _ hr).ob)).trans (hmul _)
  · simp only [map_sub]
    exact (RBall.mean (hd.mono OpDerivOn.vec) g.engine.interval hs ht
      (fun _ hr => (h _ hr).hb)).trans (hmul _)

theorem duhamel (g : Stays b S P G) (h : Stays b S P H)
    (hs : Ev (s ∈ P)) (ht : Ev (t ∈ P))
    (hd : Ev (OpDerivOn P C C')) (hc : Ev (Crate S (C t)))
    (h₀ : Bulk b S e (C s) A)
    (hf : ∀ r : Hy ℝ, Ev (r ∈ P) → Bulk b S e (C' r - twistBoth (G r) (H r) (C r)) A) :
    Bulk b S e (C t) A := by
  have h1 := g.send h ht hs h₀
  have hder : Ev (OpDerivOn P (fun r => transmit G H t r (C r))
      (fun r => transmit G H t r (C' r - twistBoth (G r) (H r) (C r)))) := by
    filter_upwards [g.gen, h.gen, ht, hd] with _ g h ht hd using g.transmit_deriv h ht hd
  have hcrate : Ev (Crate S (transmit G H t t (C t) - transmit G H t s (C s))) := by
    simp only [transmit_self]
    filter_upwards [hc, h1.crate] with _ hc h1 using hc.sub h1
  have h2 := g.mean hs ht hder hcrate (fun _ hr => g.send h ht hr (hf _ hr))
  simpa only [sub_add_cancel, transmit_self] using h2.add h1

end Stays

/-! ## Defect along both rows -/

abbrev action (g : FOp 3 J J) := twistBoth g g

theorem Bulk.act [Finite J] {g v : Hy (FOp 3 J J)}
    (h : Bulk b S e v A) (hg : Bulk b S .op g B) :
    Bulk b S e (action g v) (B*A) :=
  (hg.comp_right h).add (by simpa only [mul_comm] using h.comp hg.star)

theorem Bulk.act_left [Finite J] {g v : Hy (FOp 3 J J)}
    (h : Bulk b S .op v A) (hg : Bulk b S e g B) :
    Bulk b S e (action g v) (B*A) :=
  (hg.comp h).add (by simpa only [mul_comm] using h.comp_right hg.star)

omit [Freq] in
theorem action_sub_left (g h v : FOp 3 J J) :
    action (g - h) v = action g v - action h v := by
  unfold action twistBoth
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_comp, adj_sub,
    LinearMap.comp_sub, sub_add_sub_comm]

/-- A defect bound for covariance evolution, on P. No initial bound implied. -/
structure Drift (b : Budget) (S : Hy (Finset (Λ 3))) (P : Hy (Set ℝ)) (e : Load)
    (G C C' : Hy (ℝ → FOp 3 J J)) (A : Hy ℝ) : Prop where
  deriv : Ev (OpDerivOn P C C')
  crate ⦃t : Hy ℝ⦄ : Ev (t ∈ P) → Ev (Crate S (C t))
  defect ⦃t : Hy ℝ⦄ : Ev (t ∈ P) → Bulk b S e (C' t - action (G t) (C t)) A

namespace Drift

variable {C C' D D' F : Hy (ℝ → FOp 3 J J)}

theorem trans (h : Drift b S P e G C C' A) (g : A ≲[b] B) :
    Drift b S P e G C C' B :=
  ⟨h.deriv, h.crate, fun _ ht => (h.defect ht).trans g⟩

theorem ease [Finite J] (h : Drift b S P .op G C C' A) (hg : LightGate b S) :
    Drift b S P e G C C' A :=
  ⟨h.deriv, h.crate, fun _ ht => (h.defect ht).ease hg⟩

theorem run [Finite J] (h : Drift b S P e G C C' A) (g : Stays b S P G)
    (hs : Ev (s ∈ P)) (ht : Ev (t ∈ P)) (h₀ : Bulk b S e (C s) A) :
    Bulk b S e (C t) A :=
  g.duhamel g hs ht h.deriv (h.crate ht) h₀ fun _ hr => h.defect hr

theorem sub (h : Drift b S P e G C C' A) (g : Drift b S P e G D D' A) :
    Drift b S P e G (C - D) (C' - D') A where
  deriv := (h.deriv.and g.deriv).mono fun h => h.1.sub h.2
  crate _ ht := ((h.crate ht).and (g.crate ht)).mono fun h => h.1.sub h.2
  defect _ ht := by
    simp only [Pi.sub_apply, map_sub]
    exact ((h.defect ht).sub (g.defect ht)).congr (.of_forall (sub_sub_sub_comm ..))

/-- Change the reference generator, by paying its infinitesimal action. -/
theorem change_ref (h : Drift b S P e F C C' A)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ P) → Bulk b S e (action (G t - F t) (C t)) A) :
    Drift b S P e G C C' A where
  deriv := h.deriv
  crate := h.crate
  defect _ ht := by
    simpa only [action_sub_left, sub_sub_sub_cancel_right] using (h.defect ht).sub (hf _ ht)

end Drift

/-- Exact prediction from covariance at s. -/
def predict (G : ℝ → FOp 3 J J) (s : ℝ) (v : FOp 3 J J) (t : ℝ) : FOp 3 J J :=
  transmit G G t s v

theorem Stays.exact_drift (g : Stays b S P G) (hs : Ev (s ∈ P))
    {v : Hy (FOp 3 J J)} (hv : Ev (Crate S v)) :
    Drift b S P e G (predict G s v) (fun t => action (G t) (predict G s v t)) A where
  deriv := (g.gen.and hs).mono fun h => h.1.transmitted_deriv h.1 h.2 _
  crate _ ht := by
    filter_upwards [g.gen, hs, ht, hv] with _ g hs ht hv using g.transmit_box g hs ht hv
  defect _ _ := by
    simp only [sub_self]
    exact .zero

theorem Drift.accuracy [Finite J] {C C' : Hy (ℝ → FOp 3 J J)}
    (h : Drift b S P e G C C' A) (g : Stays b S P G) (hs : Ev (s ∈ P)) (ht : Ev (t ∈ P)) :
    Bulk b S e (C t - predict G s (C s) t) A := by
  refine (h.sub (g.exact_drift hs (h.crate hs))).run g hs ht ?_
  simp only [Pi.sub_apply, predict, transmit_self, sub_self]
  exact .zero

/-! ## Cost of a field as operator from noise -/

/-- Operator norm for a field on a slice, represented as an operator
from noise label arrays. Includes localization to the gate. -/
structure Loud (b : Budget) (S : Hy (Finset (Λ 3))) {Ω : Hy Type}
    (Z : Family (Op Ω (Λ 3 × J))) (A : Hy ℝ) : Prop where
  out : Ev (OutSupp (hatch S J) Z)
  ob : OBd b 1 1 Z A

section

variable {Ω : Type}

/-- Horizontal covariance. We leave the factor a² for the kernel. -/
def gramOp (Z : Op Ω (Λ 3 × J)) : FOp 3 J J :=
  Z ∘ₗ adj Z

def gramPrime (Z Z' : Op Ω (Λ 3 × J)) : FOp 3 J J :=
  Z' ∘ₗ adj Z + Z ∘ₗ adj Z'

omit [Freq] in
theorem adj_after_box {L : Op I J} (h : Boxed L) (Z : Op Ω I) :
    adj (L ∘ₗ Z) = adj Z ∘ₗ adj L :=
  let ⟨_, _, hs, _, h⟩ := h
  adj_comp_of_inSupp h.inp hs Z

omit [Freq] in
theorem gram_comp (Z : Op Ω (Λ 3 × I)) {L : FOp 3 I J} (h : Boxed L) :
    gramOp (L ∘ₗ Z) = L ∘ₗ gramOp Z ∘ₗ adj L := by
  rw [gramOp, adj_after_box h]
  rfl

omit [Freq] in
theorem action_gram (Z : Op Ω (Λ 3 × J)) {L : FOp 3 J J} (h : Boxed L) :
    action L (gramOp Z) = gramPrime Z (L ∘ₗ Z) := by
  rw [gramPrime, adj_after_box h]
  rfl

omit [Freq] in
theorem gram_defect (Z Z' : Op Ω (Λ 3 × J)) {L : FOp 3 J J} (h : Boxed L) :
    gramPrime Z Z' - action L (gramOp Z) = gramPrime Z (Z' - L ∘ₗ Z) := by
  rw [action_gram _ h, gramPrime, gramPrime, gramPrime,
    LinearMap.sub_comp, adj_sub, LinearMap.comp_sub, sub_add_sub_comm]

omit [Freq] in
theorem gram_deriv [Finite Ω] {Z Z' : ℝ → Op Ω (Λ 3 × J)}
    {p : Set ℝ} (h : OpDerivOn p Z Z') {u : Set (Λ 3 × J)} (hu : u.Finite)
    (ha : ∀ r ∈ p, OutSupp u (Z r)) (hb : ∀ r ∈ p, OutSupp u (Z' r)) :
    OpDerivOn p (fun t => gramOp (Z t)) (fun t => gramPrime (Z t) (Z' t)) :=
  h.comp (h.adjoint hu ha hb) finite_univ (fun _ _ => outSupp_univ _)
    (fun _ _ => outSupp_univ _)

end

variable {Ω : Hy Type}

namespace Loud

variable {Z Z' : Family (Op Ω (Λ 3 × J))} {W : Family (Op Ω (Λ 3 × I))}

omit [Freq] in
theorem add (h : Loud b S Z A) (g : Loud b S Z' A) : Loud b S (Z + Z') A :=
  ⟨(h.out.and g.out).mono (fun h => h.1.add h.2), h.ob.add g.ob⟩

omit [Freq] in
theorem sub (h : Loud b S Z A) (g : Loud b S Z' A) : Loud b S (Z - Z') A :=
  ⟨(h.out.and g.out).mono (fun h => h.1.sub h.2), h.ob.sub g.ob⟩

omit [Freq] in
theorem trans (h : Loud b S Z A) (g : A ≲[b] B) : Loud b S Z B :=
  ⟨h.out, h.ob.trans g⟩

theorem after (h : Loud b S W A) (g : Bulk b S .op T B) : Loud b S (T ∘ₗ W) (B*A) :=
  ⟨g.crate.mono (fun g => g.out.comp _), g.ob.comp h.ob⟩

theorem cross (h : Loud b S Z A) (g : Loud b S W B) :
    Bulk b S .op (Z ∘ₗ adj W) (A * B) := by
  have ha := g.ob.adj
  simp only [inv_one] at ha
  exact ⟨(h.out.and g.out).mono (fun hw => ⟨hw.2.adjoint.comp _, hw.1.comp _⟩),
    h.ob.comp ha⟩

theorem gram (h : Loud b S Z 1) : Bulk b S .op (gramOp Z) 1 := by
  simpa only [one_mul, gramOp] using h.cross h

theorem gram_p (h : Loud b S Z 1) (g : Loud b S Z' A) :
    Bulk b S .op (gramPrime Z Z') A :=
  (show Bulk b S .op (Z' ∘ₗ adj Z) A by simpa only [mul_one] using g.cross h).add
    (by simpa only [one_mul] using h.cross g)

end Loud

theorem Drift.of_state [Finite J] [∀ [UIdx], Finite Ω]
    {Z Z' : Family (ℝ → Op Ω (Λ 3 × J))}
    (hg : ∀ t : Hy ℝ, Ev (t ∈ P) → Ev (Crate S (G t)))
    (hd : Ev (OpDerivOn P Z Z'))
    (hz : ∀ t : Hy ℝ, Ev (t ∈ P) → Loud b S (Z t) 1)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ P) → Loud b S (Z' t - G t ∘ₗ Z t) A) :
    Drift b S P .op G (fun t => gramOp (Z t)) (fun t => gramPrime (Z t) (Z' t)) A where
  deriv := by
    have ha : Ev (∀ t ∈ P, OutSupp (hatch S J) (Z t)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht => (hz t ht).out
    have hb : Ev (∀ t ∈ P, OutSupp (hatch S J) (Z' t)) := by
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      filter_upwards [(hf t ht).out, hg t ht] with _ h g
      simpa only [sub_add_cancel] using h.add (g.out.comp (Z t))
    filter_upwards [hd, ha, hb] with _ h ha hb using gram_deriv h (finite_hatch ..) ha hb
  crate _ ht := (hz _ ht).gram.crate
  defect t ht :=
    ((hz t ht).gram_p (hf t ht)).congr ((hg t ht).mono fun g =>
      (gram_defect _ _ (g.boxed (finite_hatch ..) (finite_hatch ..))).symm)

/-! ## Clipping and gated quantization -/

/-- Clip to the gate on both sides. -/
def crateOp (s : Finset (Λ 3)) : FOp 3 I J →ₗ[ℂ] FOp 3 I J :=
  sandwich (projOp (hatch s J)) (projOp (hatch s I))

/-- Quantization with cutoff k and gate s. -/
def gop [Fintype I] (k : ℝ) (s : Finset (Λ 3)) (θ : ℝ) :
    MSym 3 I J →ₗ[ℂ] FOp 3 I J :=
  crateOp s ∘ₗ op k θ

section
omit [Freq]

variable (s : Finset (Λ 3))

theorem crateOp_eq (v : FOp 3 I J) :
    crateOp s v = projOp (hatch s J) ∘ₗ v ∘ₗ projOp (hatch s I) := rfl

theorem crateOp_crate (v : FOp 3 I J) : Crate s (crateOp s v) :=
  ⟨(inSupp_projOp.comp _).comp _, outSupp_projOp.comp _⟩

theorem crateOp_self {v : FOp 3 I J} (h : Crate s v) : crateOp s v = v := by
  rw [crateOp_eq, show v ∘ₗ _ = v from h.inp]
  exact h.out

theorem crateOp_adj (v : FOp 3 I J) : adj (crateOp s v) = crateOp s (adj v) := by
  rw [crateOp_eq, adj_projOp_comp, adj_comp_projOp]
  rfl

private theorem hunit {i : Λ 3 × I} (hi : i ∈ hatch s I) :
    projOp (hatch s I) (unit i) = unit i :=
  projOp_eq _ fun _ hj => unit_of_ne (Ne.symm (ne_of_mem_of_not_mem hi hj))

theorem crateOp_ext [Finite I] {u v : FOp 3 I J} (e : mat u = mat v) :
    crateOp s u = crateOp s v := by
  refine (crateOp_crate s u).inp.ext (crateOp_crate s v).inp (finite_hatch ..) (fun j i hi => ?_)
  have he : u (unit i) = v (unit i) := funext fun j => congrFun (congrFun e j) i
  simp only [mat, crateOp_eq, LinearMap.comp_apply, hunit s hi, he]

private theorem crateOp_continuous {p : Set ℝ} {v : ℝ → FOp 3 I J}
    (h : ∀ j i, ContinuousOn (fun t => mat (v t) j i) p) (j i) :
    ContinuousOn (fun t => mat (crateOp s (v t)) j i) p := by
  simp only [crateOp_eq, mat, LinearMap.comp_apply]
  by_cases hj : j ∈ hatch s J
  · simp only [projOp_mem _ hj]
    by_cases hi : i ∈ hatch s I
    · simp only [hunit s hi]
      exact h j i
    · have hz : projOp (hatch s I) (unit i) = 0 := by
        classical
        funext a
        rw [projOp_apply]
        split
        · next ha => exact unit_of_ne (ne_of_mem_of_not_mem ha hi)
        · rfl
      simp only [hz, map_zero]
      exact continuousOn_const
  · simp only [projOp_notMem _ hj]
    exact continuousOn_const

variable [Fintype I] (k θ : ℝ) (u : MSym 3 I J)

private theorem hard_hatch :
    (hard k : FOp 3 J J) = projOp (hatch (freqBall 3 k) J) := by
  rw [hard]
  congr 1
  ext
  simp [portBox, hatch, mem_freqBall]

theorem op_eq_crateOp : op k θ u = crateOp (freqBall 3 k) (qt θ u) := by
  rw [op, hard_hatch, hard_hatch]
  rfl

theorem gop_eq : gop k s θ u = crateOp s (op k θ u) := rfl

theorem gop_crate : Crate s (gop k s θ u) := crateOp_crate _ _

open scoped Matrix

theorem gop_adj [Fintype J] :
    adj (gop k s θ u) = gop k s (1 - θ) (fun z => (u z)ᴴ) := by
  simp only [gop_eq, op_eq_crateOp, crateOp_adj]
  rw [crateOp_ext _ (mat_adjoint_qt ..)]

theorem gop_gen {p : Set ℝ} (hp : IsPreconnected p) {v : ℝ → MSym 3 I I}
    (hv : ContinuousOn (Function.uncurry v) (p ×ˢ univ)) :
    FGenOn p (hatch s I) (fun t => gop k s θ (v t)) where
  interval := hp
  finite := finite_hatch ..
  box := fun _ => gop_crate ..
  cont := by
    simp only [gop_eq, op_eq_crateOp]
    exact crateOp_continuous _ (crateOp_continuous _ (qt_param_cont hv _))

private theorem qt_left_unit (i : Λ 3 × I) :
    qt 0 u (unit i) =
      vanalyze (fun x => osc i.1 x • ((u (x, freq i.1)).col i.2)) := by
  funext ⟨l,j⟩
  change mat (qt 0 u) (l,j) (i.1,i.2) =
    analyze (fun x => osc i.1 x * u (x, freq i.1) j i.2) l
  rw [mat_qt, qtCenter_zero, analyze_osc_mul]
  rfl

end

omit [Freq] in
private theorem crateOp_unit (s : Finset (Λ 3)) (v : FOp 3 I J) {r : ℝ} {i : Λ 3 × I}
    (h : Ball 1 (v (unit i)) r) : Ball 1 (crateOp s v (unit i)) r := by
  by_cases hi : i ∈ hatch s I
  · simp only [crateOp_eq, LinearMap.comp_apply, hunit s hi]
    exact h.proj _
  rw [(crateOp_crate s v).inp.read (y := 0), map_zero]
  · exact Ball.zero.mono h.nonneg
  · exact fun _ hj => unit_of_ne (ne_of_mem_of_not_mem hj hi)

attribute [irreducible] crateOp gop

theorem Bulk.left_hs [Fintype I] [Fintype J] (hg : LightGate b S) (k : Hy ℝ)
    {u : Hy (MSym 3 I J)}
    (h : ∀ q : Hy (Λ 3), Ev (q ∈ S) → OTor b (fun x => u (x, freq q)) A) :
    Bulk b S .hs (gop k S 0 u) A := by
  refine of_cols hg (.of_forall (gop_crate ..)) (fun i hi => ?_)
  have hm := h i.1 (hi.mono fun hi => hi.1)
  have hd : OTor b (fun x => osc i.1 x • (u (x, freq i.1)).col i.2) A := by
    refine hm.dom ?_ ?_ (fun x => b.of_bound (.of_le (.of_forall (norm_nonneg _))
      (.of_forall ?_)))
    · exact hm.per.mono fun hp => (tper_osc _).map₂ hp (fun z m => z • m.col i.2)
    · filter_upwards [hm.continuous] with _ hc
      have hcol : Continuous (fun m : Matrix J I ℂ => m.col i.2) :=
        continuous_pi fun j => by change Continuous (fun m : Matrix J I ℂ => m j i.2); fun_prop
      exact (continuous_osc _).smul (hcol.comp hc)
    · intro _
      rw [norm_smul, norm_osc, one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        (Matrix.norm_le_iff (norm_nonneg _)).mp (le_refl _) j i.2
  obtain ⟨_, ha, hr⟩ := hd.vanalyze_cost
  refine ⟨_, ?_, hr⟩
  filter_upwards [ha] with _ ha
  rw [gop_eq, op_eq_crateOp]
  exact crateOp_unit _ _ (crateOp_unit _ _ (by rw [qt_left_unit]; exact ha))

omit [Freq] in
theorem crateOp_bd {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    (h : RBd R 1 1 T A) : RBd R 1 1 (crateOp S T) A := by
  simp only [crateOp_eq]
  simpa only [one_mul, mul_one] using (oBd_projOp _ (hatch S J)).comp_right
    (h.comp (oBd_projOp _ (hatch S I)))

theorem bulk_crateOp (h : OBd b 1 1 T A) : Bulk b S .op (crateOp S T) A :=
  ⟨.of_forall (crateOp_crate ..), crateOp_bd h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
