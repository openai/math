module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
public import OAI.ArithmeticGeometry.Langlands.Sen.AlmostTrace
public import OAI.ArithmeticGeometry.Langlands.Sen.Tate.TateCocycle

/-!
# Almost trace on the cyclotomic kernel

By density in the tilt of elements algebraic over epsilon, this action
on the tilt has dense smooth vectors. This gives almost trace by taking
p-power roots of a trace-one element. Lift to Cp by sharp. The resulting
acyclicity finishes Tate.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

open Filter Topology IsUltrametricDist

/-- Algebraic density input. -/
class TiltDense : Prop where
  dense (p : ℕ) [Fact p.Prime] :
    Dense {x : Tilt p (Cp p) | IsAlgebraic
      (Subfield.closure ({(Tilt.eps p).val} : Set (Tilt p (Cp p)))) x}

variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Gp p)}

open Tate
local notation "F" => Tilt p (Cp p)

lemma eps_fixed (g : Gp p) (hg : cycloQ ℚ_[p] p g = 1) :
    g • (Tilt.eps p).val = (Tilt.eps p).val := by
  refine Tilt.ext fun n ↦ ?_
  rw [Tilt.val_smul, Tilt.val_eps, Cp.smul_algebraMap]
  have : g • zeta p n = zeta p n :=
    (zeta_fix_iff p g n).mpr (by rw [hg, sub_self, norm_zero]; positivity)
  rw [this]

lemma dense_smooth [TiltDense] :
    Dense {x : F | IsOpen (MulAction.stabilizer (ker H) x : Set (ker H))} := by
  let L := Subfield.closure ({(Tilt.eps p).val} : Set F)
  have hfix : L ≤ FixedPoints.subfield (ker H) F := by
    apply Subfield.closure_le.mpr
    rintro _ rfl g
    exact eps_fixed g.val.val ((mem_ker _).mp g.property)
  let act (g : ker H) : F →ₐ[L] F := {
    MulSemiringAction.toRingHom _ _ g with
    commutes' := fun x ↦ hfix x.property g
  }
  apply (TiltDense.dense p).mono
  rintro x ⟨q, hq, hx⟩
  have hh (g : ker H) : g • x ∈ q.rootSet F := by
    change act g x ∈ _
    rw [Polynomial.mem_rootSet_of_ne hq, Polynomial.aeval_algHom_apply, hx, map_zero]
  have he : (MulAction.stabilizer (ker H) x : Set (ker H)) =
      (fun g ↦ g • x) ⁻¹' (q.rootSet F \ {x})ᶜ := by
    ext g
    change g • x = x ↔ ¬ (g • x ∈ q.rootSet F ∧ g • x ≠ x)
    simp [hh]
  change IsOpen (MulAction.stabilizer (ker H) x : Set (ker H))
  rw [he]
  exact (((q.rootSet_finite F).subset Set.sdiff_subset).isClosed.isOpen_compl).preimage
    (continuous_id.smul continuous_const)

lemma sharp_surjective : Function.Surjective (Tilt.sharp : F →*₀ Cp p) := by
  choose r hr using fun x : Cp p ↦ IsAlgClosed.exists_pow_nat_eq x hp.out.pos
  intro x
  exact ⟨⟨fun n ↦ Nat.rec x (fun _ ↦ r) n, fun _ ↦ hr _⟩, rfl⟩

lemma small_detected [TiltDense] [CompactSpace (ker H)]
    {s : Set (ker H)} (hs : s ∈ 𝓝 1) :
    ∃ U : Subgroup (ker H), IsOpen (U : Set (ker H)) ∧
      (U : Set (ker H)) ⊆ s ∧ Detected F U := by
  apply exists_detected _ hs
  intro g hg
  apply Subtype.ext
  apply Subtype.ext
  ext x
  apply (algebraMap (QpBar p) (Cp p)).injective
  change algebraMap _ _ (g.val.val • x) = algebraMap _ _ x
  obtain ⟨y, hy⟩ := sharp_surjective (algebraMap _ (Cp p) x)
  have hfix : g.val.val • y = y :=
    (isClosed_eq (continuous_const.smul continuous_id)
      continuous_id).closure_subset_iff.mpr (fun z hz ↦ hg z hz) (dense_smooth (H := H) y)
  rw [← Cp.smul_algebraMap, ← hy, ← Tilt.sharp_smul, hfix]

lemma AlmostTrace.tilt [TiltDense] [CompactSpace (ker H)]
    {B : ℝ} (hB : 1 < B) : AlmostTrace (ker H) F B := by
  intro s hs
  obtain ⟨U, ho, hs, hU⟩ := small_detected hs
  have := U.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (ker H ⧸ U)
  obtain ⟨x, hx, htr⟩ := hU.trace_one
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x‖ hB
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt m hp.out.one_lt
  let f := iterateFrobeniusEquiv F p n
  obtain ⟨y, rfl⟩ := f.surjective x
  have hc (g : ker H) : f (g • y) = g • f y := by
    rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, smul_pow']
  refine ⟨U, inferInstance, hs, y, ?_, fun g hg ↦ f.injective ((hc g).trans (hx _ hg)), ?_⟩
  · rw [iterateFrobeniusEquiv_def, norm_pow] at hm
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (NeZero.ne (p^n))).mp
    exact hm.le.trans (pow_le_pow_right₀ hB.le hn.le)
  · apply f.injective
    simpa only [map_sum, hc, map_one] using htr

lemma carry_sum {E A : Type*}
    [SeminormedAddCommGroup E] [IsUltrametricDist E]
    [SeminormedAddCommGroup A] [IsUltrametricDist A]
    (f : E → A) (hf0 : f 0 = 0)
    {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : ∀ x y, ‖x‖ ≤ b → ‖y‖ ≤ b → ‖f (x+y) - (f x + f y)‖ ≤ r)
    {ι : Type*} (s : Finset ι) (x : ι → E) (hx : ∀ i ∈ s, ‖x i‖ ≤ b) :
    ‖f (∑ i ∈ s, x i) - ∑ i ∈ s, f (x i)‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hf0]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hx
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
        ← sub_add_sub_cancel _ (f (x i) + f (∑ j ∈ s, x j)), add_sub_add_left_eq_sub]
    exact (norm_add_le_max ..).trans (max_le (h _ _ hx.1
      (norm_sum_le_of_forall_le_of_nonneg hb hx.2)) (ih hx.2))

/-- Transfer almost trace by sharp or Teichmüller. -/
lemma AlmostTrace.liftTilt [TiltDense] [CompactSpace (ker H)]
    {A : Type*} [NormedCommRing A] [MulSemiringAction (ker H) A]
    [CompleteSpace A] [IsUltrametricDist A] (f : F → A)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hsmul : ∀ (g : ker H) x, f (g • x) = g • f x)
    {b r B : ℝ} (hb : 1 < b) (hr0 : 0 ≤ r) (hr : r < 1)
    (hnorm : ∀ x, ‖x‖ ≤ b → ‖f x‖ ≤ B)
    (hcarry : ∀ x y, ‖x‖ ≤ b → ‖y‖ ≤ b → ‖f (x+y) - (f x + f y)‖ ≤ r) :
    AlmostTrace (ker H) A B := by
  intro s hs
  obtain ⟨U, inst, hU, x, hn, hx, he⟩ := AlmostTrace.tilt hb s hs
  refine ⟨U, inst, hU, normalize_trace U (hnorm x hn)
    (fun g hg ↦ by rw [← hsmul, hx _ hg]) ?_⟩
  have hi (i : ker H ⧸ U) : ‖i.out • x‖ ≤ b :=
    (norm_act i.out.val.val x).trans_le hn
  have h := carry_sum f hf0 (by linarith) hr0 hcarry Finset.univ _
    (fun i _ ↦ hi i)
  simp only [he, hf1, hsmul] at h
  rw [norm_sub_rev]
  exact h.trans_lt hr

lemma cp_trace [TiltDense] [CompactSpace (ker H)] :
    ∃ B : ℝ, 0 < B ∧ AlmostTrace (ker H) (Cp p) B := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨B, hB, hB'⟩ := exists_between hp'
  have hlt : (p : ℝ)⁻¹ * B < 1 := by
    rwa [inv_mul_lt_iff₀ (by linarith), mul_one]
  have hB0 : 0 < B := by linarith
  refine ⟨B, hB0, AlmostTrace.liftTilt Tilt.sharp (map_zero _) (map_one _)
    (fun g ↦ Tilt.sharp_smul g.val.val) hB (by positivity) hlt
    (fun x hx ↦ by rwa [Tilt.norm_sharp]) ?_⟩
  intro x y hx hy
  exact (Tilt.norm_sharp_add_sub_le x y).trans
    (mul_le_mul_of_nonneg_left (max_le hx hy) (by positivity))

lemma ker_closed : IsClosed (ker H : Set H) := by
  have : (ker H : Set H) = {g : H | cycloQ ℚ_[p] p g = 1} := Set.ext mem_ker
  rw [this]
  exact isClosed_eq ((cycloQ ℚ_[p] p).continuous.comp continuous_subtype_val) continuous_const

lemma ker_compact (hc : IsClosed (H : Set (Gp p))) : CompactSpace (ker H) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  exact isCompact_iff_compactSpace.mp ker_closed.isCompact

theorem acyclic [TiltDense] : Acyclic := by
  intro q hq K ho f hc hf
  have := ker_compact (K.isClosed_of_isOpen ho)
  have : IsIsometricSMul (ker K) (Cp q) :=
    ⟨fun g ↦ isometry_smul (Cp q) g.val.val⟩
  obtain ⟨B, hb, h⟩ := cp_trace (H := K)
  let act (g : ker K) := (MulSemiringAction.toRingHom _ (Cp q) g).toAddMonoidHom
  obtain ⟨R, hR⟩ := (isCompact_range hc.norm).bddAbove
  obtain ⟨z, -, hz⟩ := h.solve hb act mul_smul smul_mul' norm_act
    (fun _ ↦ continuous_id.smul continuous_const) hc hf (fun g ↦ hR ⟨g, rfl⟩)
  exact ⟨z, hz⟩

end OAI.ArithmeticGeometry.Langlands.Sen
