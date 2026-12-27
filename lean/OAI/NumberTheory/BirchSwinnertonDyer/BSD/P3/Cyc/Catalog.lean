module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Motion

/-!
# Cyclotomic identification and the chart dictionary

* The cyclotomic kernel identifies with Gal(F^sep / F).
* Chart parameters are exactly the uniformizers of finite separable
  extensions of F (existential; no uniqueness of extension).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common Common.Hodge WeilGroup Filter Topology

variable {p : Nat.Primes}

lemma epsilon_iff {g : Gp p} : g • epsilon p = epsilon p ↔ cyc ℚ_[p] p g = 1 := by
  rw [epsilon, smul_epsPow, epsPow_inj.eq_iff]
  simp

lemma galois (f : sep (F p) →+* sep (F p)) (hf : ∀ x : sep (F p), x.val ∈ F p → f x = x) :
    ∃! g : Gp p, ∀ x : sep (F p), g • x.val = (f x).val := by
  obtain ⟨σ,n,h,hf⟩ := extend_sep (isClosed_F p) (F_nontriv le_rfl) (dense p) f hf
  obtain ⟨g,hg⟩ := untilt σ n (h _ (epsilon_mem p))
  have m (x : sep (F p)) : g • x.val = (f x).val := (hg _).symm.trans (hf x)
  refine ⟨g, m, fun k mk => ext_Gp fun x => Subtype.ext ?_⟩
  change k • x.val = g • x.val
  exact (dense p).denseRange_val.induction_on x.val (isClosed_eq
    (continuous_const_smul k) (continuous_const_smul g)) fun y =>
      (mk y).trans (m y).symm

lemma smooth {x : Tilt p} (hx : x ∈ sep (F p)) :
    ∀ᶠ g : Gp p in 𝓝 1, g • epsilon p = epsilon p → g • x = x := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · filter_upwards [eventually_stab (t := ⟨x,h⟩) hx] with g hg he
    exact congrArg Subtype.val (hg (epsilon_iff.mp he))
  · have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    filter_upwards [eventually_stab (t := ⟨x⁻¹,hi⟩) ((sep _).inv_mem hx)] with g hg he
    have e : g • x⁻¹ = x⁻¹ := congrArg Subtype.val (hg (epsilon_iff.mp he))
    simpa [smul_inv''] using e

variable (L : IntermediateField (F p) (Tilt p))

/-- Pointwise stabilizer in inertia (in Weil group coordinates). -/
def fixField : Set (WeilGroup p) :=
  {g | g.deg = 0 ∧ ∀ x ∈ L, gal g • x = x}

lemma fixField_sub : fixField L ⊆ J p := by
  rintro g ⟨h,e⟩
  exact ⟨h, Subtype.ext (e _ (L.algebraMap_mem ⟨_, param_mem p⟩))⟩

structure Uniformizer (t : TiltInt p) : Prop where
  mem : t.val ∈ L
  ne : t ≠ 0
  pos : 0 < v t
  minimal : ∀ x : TiltInt p, x.val ∈ L → 0 < v x → v t ≤ v x

variable {L} {t : TiltInt p}

private abbrev CB (t : TiltInt p) := completeBase (algebraMap (k0 p) (TiltInt p)) t

namespace Uniformizer
variable (h : Uniformizer L t)
include h

private lemma le_complete : L.toSubfield ≤ CB t := by
  let B := L.toSubfield.toSubring.comap (localSubring _).subtype
  have can (z : TiltInt p) (hz : t*z ∈ B) : z ∈ B := by
    change z.val ∈ L
    rw [← inv_mul_cancel_left₀ (show t.val ≠ 0 from fun e => h.ne (Subtype.ext e)) z.val]
    exact L.mul_mem (L.inv_mem h.mem) hz
  have int (x : TiltInt p) (hx : x.val ∈ L) : x.val ∈ CB t := by
    change _ ∈ (CB t : Set (Tilt p))
    rw [← (isClosed_completeBase _ _).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε ((valp_pos p).mp h.pos)
    obtain ⟨P,hP⟩ := Chart.expand_aux (B := B) h.ne h.minimal can (x := x) hx n
    refine ⟨(Polynomial.aeval t P).val, eval_mem_completeBase _ _ _, ?_⟩
    rw [dist_eq_norm]
    rw [← norm_pow] at hn
    exact (v_le_iff.mp (v_le_iff_dvd.mpr hP)).trans_lt hn
  intro x hx
  rcases le_or_gt ‖x‖ 1 with h|h
  · exact int ⟨x,h⟩ hx
  · have e : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    rw [← inv_inv x]
    exact (CB t).inv_mem (int ⟨_,e⟩ (L.inv_mem hx))

open scoped LocalNorm in
private lemma mem_complete {x : TiltInt p} (hx : x ∈ layer (fixField L)) :
    x.val ∈ CB t := by
  have sub := h.le_complete
  have hf : F p ≤ CB t := fun _ hy => sub (L.algebraMap_mem ⟨_, hy⟩)
  let i := algebraMap (k0 p) (TiltInt p)
  refine mem_of_fixed (isClosed_completeBase i t) (F_nontriv hf) ((dense p).mono (sep_mono hf))
    (sep_mono hf hx.1) ?_
  intro σ n e
  obtain ⟨g,hg⟩ := untilt σ n (e _ (hf (epsilon_mem p)))
  have hi (a : k0 p) := e _ (mem_completeBase i t a)
  have hm (a : k0 p) : g • a = a :=
    i.injective (by rw [← TiltInt.smul_algebraMap]; exact Subtype.ext ((hg (i a).val).symm.trans (hi a)))
  have hin : g ∈ localInertia ℚ_[p] := by
    rw [← ker_residueGal, MonoidHom.mem_ker]
    exact DFunLike.ext _ _ hm
  let w := ofInertia (p := p) ⟨g,hin⟩
  have hw : w ∈ fixField L := ⟨rfl, fun y hy => (hg y).symm.trans (e _ (sub hy))⟩
  exact (hg _).trans (congrArg Subtype.val (hx.2 w hw))

theorem discrete_layer {w : ℝ} (ht : v t = ↑w)
    {x : TiltInt p} (hx : x ∈ layer (fixField L)) (hx0 : x ≠ 0) :
    ∃ n : ℕ, v x = ↑(n*w) :=
  value_completeBase _ ht (WithTop.coe_pos.mp (ht ▸ h.pos)) hx0 (h.mem_complete hx)

end Uniformizer

private lemma le_v_of_nat {x y : TiltInt p} {w : ℝ} (hx : v x = ↑w) (hw : 0 < w)
    (hy : y ≠ 0 → ∃ n : ℕ, v y = ↑(n*w)) (pos : 0 < v y) : v x ≤ v y := by
  by_cases he : y = 0
  · simp [he]
  obtain ⟨n,hn⟩ := hy he
  have hn0 : n ≠ 0 := by rintro rfl; simp [hn] at pos
  rw [hx, hn, WithTop.coe_le_coe]
  exact le_mul_of_one_le_left hw.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)

lemma Uniformizer.minimal_layer (h : Uniformizer L t) :
    ∀ x ∈ layer (fixField L), 0 < v x → v t ≤ v x := by
  obtain ⟨w,hw⟩ := v_real h.ne
  exact fun _ hx => le_v_of_nat hw (WithTop.coe_pos.mp (hw ▸ h.pos)) (h.discrete_layer hw hx)

lemma mem_layer {x : TiltInt p} (hL : L ≤ separableClosure (F p) (Tilt p))
    (hx : x.val ∈ L) : x ∈ layer (fixField L) :=
  ⟨hL hx, fun _ hg => Subtype.ext (hg.2 _ hx)⟩

lemma Uniformizer.exists_chart (h : Uniformizer L t)
    (hL : L ≤ separableClosure (F p) (Tilt p)) :
    ∃ A : Chart p, A.t = t ∧ A.S = fixField L := by
  obtain ⟨w,hw⟩ := v_real h.ne
  exact ⟨⟨_, fixField_sub L, t, mem_layer hL h.mem, w, hw,
    WithTop.coe_pos.mp (hw ▸ h.pos), h.minimal_layer⟩, rfl, rfl⟩

lemma Uniformizer.fixField_eq (h : Uniformizer L t)
    (hL : L ≤ separableClosure (F p) (Tilt p)) :
    fixField L = fix t := by
  refine Set.Subset.antisymm (fun _ hg => ⟨hg.1, Subtype.ext (hg.2 _ h.mem)⟩) ?_
  obtain ⟨A,rfl,hs⟩ := h.exists_chart hL
  intro g hg
  have int (x : TiltInt p) (hx : x.val ∈ L) : gal g • x.val = x.val := by
    have : x ∈ layer A.S := hs.symm ▸ mem_layer hL hx
    exact congrArg Subtype.val (A.H_le_fix this hg).2
  refine ⟨hg.1, fun x hx => ?_⟩
  rcases le_or_gt ‖x‖ 1 with h|h
  · exact int ⟨x,h⟩ hx
  · have e : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    apply inv_injective
    rw [← smul_inv'']
    exact int ⟨_,e⟩ (L.inv_mem hx)

lemma uniformizer_param (p) : Uniformizer ⊥ (param p) := by
  refine ⟨(⊥ : IntermediateField (F p) (Tilt p)).algebraMap_mem ⟨_, param_mem p⟩, param_ne_zero p,
    (v_param p).symm ▸ WithTop.coe_pos.mpr (depth_pos p), ?_⟩
  rintro x ⟨y,e⟩
  let i := algebraMap (k0 p) (TiltInt p)
  exact le_v_of_nat (v_param p) (depth_pos p) fun hx =>
    value_completeBase i (v_param p) (depth_pos p) hx (e ▸ F_le_completeBase i y.property)

lemma fixField_bot (p) :
    fixField (⊥ : IntermediateField (F p) (Tilt p)) = J p :=
  (uniformizer_param p).fixField_eq bot_le

lemma Chart.exists_field (A : Chart p) :
    ∃ L : IntermediateField (F p) (Tilt p), L ≤ separableClosure (F p) (Tilt p) ∧
      FiniteDimensional (F p) L ∧ Uniformizer L A.t ∧ fixField L = A.H := by
  let L := IntermediateField.adjoin (F p) {A.t.val}
  have hL : L ≤ separableClosure (F p) (Tilt p) :=
    IntermediateField.adjoin_simple_le_iff.mpr A.sep
  have fix : A.S ⊆ fixField L := by
    intro g hg
    refine ⟨(A.sub hg).1, fun x hx => ?_⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl
      exact congrArg Subtype.val (A.mem.2 g hg)
    | algebraMap x =>
      exact (fix_epsilon_iff _).mp (epsilon_iff.mpr (mem_J.mp (A.sub hg)).2) _ x.property
    | add => rw [smul_add]; congr 1
    | inv => rw [smul_inv'']; congr 1
    | mul => rw [smul_mul']; congr 1
  have hu : Uniformizer L A.t :=
    ⟨IntermediateField.mem_adjoin_simple_self (F p) A.t.val, A.ne, A.v_pos, fun _ hx =>
      A.minimal _ (layer_mono fix (mem_layer hL hx))⟩
  exact ⟨L, hL, IntermediateField.adjoin.finiteDimensional (mem_sep.mp A.sep).isIntegral,
    hu, hu.fixField_eq hL⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
