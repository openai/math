module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Character budgets and descent

1. Tentatively impose no high pieces and the head character in the
   field. Prove weighted estimates by character decomposition on
   the peeled representation, restoring the main term via Chebotarev.
   This also works if we change all outputs by an embedding.
2. Enlarge the field. Exclude high pieces using the computed means at
   a putative maximal high weight. Then descend the head character
   by field automorphisms and uniqueness of those means.
3. Conclude at the original cost using the first step with the original
   field.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl

open Sums BSD Function Filter
open scoped Abelian BigOperators

variable {K : Type} [Field K] [NumberField K] [Places K]
    {D : Type} [Group D] [Fintype D]
    {b : D → ℂ} {c : FPlace K → ℂ}

private lemma good (K : Type) [Field K] [NumberField K] [Places K] :
    GoodQ (FPlace.q : FPlace K → ℕ) :=
  standard_goodQ K

public theorem cheb (π : GalAbs K →* D) (hπ : Surjective π)
    (ho : IsOpen (π.ker : Set (GalAbs K)))
    (hb : ClassFn b) (hc : ∀ᶠ v in cofinite, c v = b (π v.arithFrob)) :
    Rate (aggregate FPlace.q c) 0 0 (𝔼 g, b g) 0 :=
  (cheb_aux (good K) (good ℚ) π hπ ho hb).congr_aggregate hc

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {E : IntermediateField ℚ ℂ} {α : ℝ} {B : ℕ}
    {π : GalAbs K →* D} {hπ : Surjective π}
    {V : Rho (GalAbs K)}
    (σ : ℂ →+* ℂ)

/-- Weighted estimate for the residual summand. -/
lemma Residual.rate (h : Residual ℓ E α V π hπ)
    (hb : ClassFn b) (hB : Budget E b B) :
    Rate (aggregate FPlace.q (fun v => σ (V.char v.arithFrob * b (π v.arithFrob))))
      α 0 0 (cost K V.dim B α) := by
  apply hb.induction
  · exact .zero_aggregate le_rfl h.nonneg (cost_nonneg h.nonneg)
      (Eventually.of_forall fun _ => by simp)
  · intro a c ha hc
    rw [show (0 : ℂ) = 0 + 0 by simp]
    exact (good K).rate_add ha hc (Eventually.of_forall fun _ => by simp [mul_add])
  · intro z a ha
    rw [← mul_zero (σ z)]
    refine ha.smul_aggregate _ (Eventually.of_forall fun _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
  · intro θ hi he
    obtain ⟨hs, hq, ht, hz⟩ := h.twist θ
    have hr := rate_trim σ (good K) (good ℚ) hq hs ht
    rw [hz, Rho.dim_tprod, Rho.dim_pull] at hr
    refine (hr.mono le_rfl ?_).congr_aggregate
      (Eventually.of_forall fun _ => by rw [Rho.char_tprod, Rho.char_pull, mul_comm])
    refine le_trans ?_ (cost_mono le_rfl (hB θ hi he) h.nonneg)
    unfold cost
    push_cast
    exact le_of_eq (by ring)

variable (h : Trial ℓ E α V π hπ)

local notation "T" => head ℓ α V π hπ

include h

lemma Trial.center (hb : ClassFn b) (hB : Budget E b B) :
    Rate (aggregate FPlace.q (fun v =>
      σ ((V.char v.arithFrob - (v.q : ℂ)^m α * (T).char (π v.arithFrob)) * b (π v.arithFrob))))
      α 0 0 (cost K (V.dim - (T).dim) B α) := by
  obtain ⟨W, hw, hd, hc⟩ := h.peel
  rw [← hd]
  exact (hw.rate σ hb hB).congr_aggregate (hc.mono fun v hv => by rw [hv])

lemma Trial.rate (hb : ClassFn b) (hB : Budget E b B)
    (hc : ∀ᶠ v in cofinite, c v = σ (V.char v.arithFrob * b (π v.arithFrob))) :
    Rate (aggregate FPlace.q c) α (m α)
      (𝔼 x, σ ((T).char x * b x)) (cost K (V.dim - (T).dim) B α) := by
  have hm := m_le h.nonneg
  have hr := (h.center σ hb hB).zero_mean (by positivity) hm
  have hm' := (cheb_aux (good K) (good ℚ) π hπ h.op
    (b := fun x => σ ((T).char x * b x))
    (fun _ _ => by dsimp only; rw [Rho.char_conj, hb _])).pow_aggregate (m α)
      (b := fun v => _) (Eventually.of_forall fun _ => rfl)
  rw [zero_add] at hm'
  rw [← zero_add (𝔼 _, _)]
  refine (good K).rate_add hr (hm'.mono hm (cost_nonneg h.nonneg)) ?_
  filter_upwards [hc] with v hv
  rw [hv]
  simp only [map_sub, map_mul, map_pow, map_natCast]
  ring

omit h

open scoped Classical in
/-- Class test extracting a single character value. -/
def delta (x g : D) : ℂ :=
  ∑ y : D, if y * x * y⁻¹ = g then 1 else 0

lemma class_delta (x : D) : ClassFn (delta x) := by
  intro a g
  symm
  unfold delta
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun y => ?_
  have e : a * y * x * (a * y)⁻¹ = a * (y * x * y⁻¹) * a⁻¹ := by simp [mul_assoc]
  rw [Equiv.coe_mulLeft, e, mul_left_inj, mul_right_inj]

lemma eval_delta (x : D) (hb : ClassFn b) :
    (𝔼 g, b g * delta x g) = b x := by
  classical
  simp only [delta, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_comm]
  simp_rw [Fintype.sum_ite_eq, hb _ _]
  simp [mul_div_cancel_left₀]

lemma map_delta (x g : D) : σ (delta x g) = delta x g := by
  simp [delta]

lemma support_delta {x g : D} (hne : delta x g ≠ 0) : IsConj x g := by
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact isConj_iff.mpr ⟨y, of_not_not fun e => hy (_root_.ite_eq_right e)⟩

lemma Trial.point (h : Trial ℓ E α V π hπ) (x : D)
    (hfix : ∀ᶠ v : FPlace K in cofinite, σ (V.char v.arithFrob) = V.char v.arithFrob) :
    ∃ Z, Rate (aggregate FPlace.q (fun v =>
      V.char v.arithFrob * delta x (π v.arithFrob))) α (m α) (σ ((T).char x)) Z := by
  have hm : (𝔼 g, σ ((T).char g * delta x g)) = σ ((T).char x) := by
    simp only [map_mul, map_delta]
    exact eval_delta x (b := fun g => σ ((T).char g))
      (fun _ _ => congrArg σ (Rho.char_conj ..))
  rw [← hm]
  refine ⟨_, h.rate σ (class_delta x) (budget_card _) ?_⟩
  filter_upwards [hfix] with v hv
  rw [map_mul, hv, map_delta]

lemma growth (h : Quality (standard K) ℓ E α V) (b : D → ℂ) :
    Growth (aggregate FPlace.q (fun v => V.char v.arithFrob * b (π v.arithFrob))) α := by
  obtain ⟨C, hC, hc⟩ := h.small
  obtain ⟨B, hB⟩ := (Set.finite_range (fun g => ‖b g‖)).bddAbove
  refine (good K).growth (C := C * B) (hc.mono fun v hv => ?_)
  rw [norm_mul, mul_right_comm C]
  exact mul_le_mul (hv.2.2 (.id ℂ)) (hB ⟨_, rfl⟩) (norm_nonneg _) (by positivity)

lemma noHigh (ho : IsOpen (π.ker : Set (GalAbs K)))
    (h : Quality (standard K) ℓ E α V) (hs : V.Semisimple) :
    NoHigh ℓ α V π hπ := by
  apply noHigh_of_max hs
  intro n hn hmax
  have ht := start_trial (h.weaken hn.le) hs ho hmax
  obtain ⟨_, hr⟩ := ht.point (.id ℂ) 1 (Eventually.of_forall fun _ => rfl)
  have he := hr.eq_zero (growth h _) (by rwa [m_nat]) (active_nat n).lt
  rw [RingHom.id_apply, Rho.char_one, head, _root_.ite_eq_left (active_nat n), m_nat] at he
  exact_mod_cast he

lemma descended (ho : IsOpen (π.ker : Set (GalAbs K)))
    (h : Quality (standard K) ℓ E α V) (hs : V.Semisimple) :
    Trial ℓ E α V π hπ := by
  have hn : NoHigh ℓ α V π hπ := noHigh ho h hs
  refine ⟨h, hs, ho, hn, fun x => ?_⟩
  by_cases ha : Active α
  · refine (Common.mem_subfield E _).mpr fun σ hσ => ?_
    have ht := start_trial h hs ho hn
    obtain ⟨_, hr⟩ := ht.point (.id ℂ) x (Eventually.of_forall fun _ => rfl)
    obtain ⟨_, _, hc⟩ := h.small
    obtain ⟨_, hr'⟩ := ht.point σ.toRingHom x (hc.mono fun _ hv => hσ _ hv.1)
    exact hr'.eq hr ha.lt
  · rw [head, _root_.ite_eq_right ha]; simp

variable (π hπ)
    (ho : IsOpen (π.ker : Set (GalAbs K)))

include ho

public theorem bounds (h : Quality (standard K) ℓ E α V) (hs : V.Semisimple) :
    Bounds (standard K) ℓ E α V π hπ := by
  have ht : Trial ℓ E α V π hπ := descended ho h hs
  refine ⟨ht.noHigh, split_head ℓ α V π hπ hs,
    fun x => ⟨ht.char_mem x, (T).isIntegral_char _⟩, fun b hb _ hB => ⟨?_, ?_⟩⟩
  · intro c hc
    exact (ht.center (.id ℂ) hb hB).congr_aggregate hc
  · intro c hc
    have hr := ht.rate (.id ℂ) hb hB hc
    exact ⟨hr, fun ha _ => hr.mean ha.lt⟩

include hπ

lemma frequent (x : D) :
    ∃ᶠ v : FPlace K in cofinite, IsConj x (π v.arithFrob) := by
  intro h
  have hr := cheb_aux (good K) (good ℚ) π hπ ho (class_delta x)
  have he : (𝔼 g, delta x g) = 1 := by simpa using eval_delta x ClassFn.one
  rw [he] at hr
  refine one_ne_zero (hr.eq (.zero_aggregate le_rfl le_rfl le_rfl ?_) (by norm_num))
  exact h.mono fun v hv => not_ne_iff.mp (mt support_delta hv)

omit hπ ho

public theorem dense {S : Set (FPlace K)} (hS : S ∈ cofinite) :
    Dense {g : GalAbs K | ∃ v ∈ S, ∃ σ, g = σ * v.arithFrob * σ⁻¹} := by
  intro g
  refine mem_closure_iff.mpr fun U hU hg => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const.mul continuous_id : Continuous (fun x => g * x)))
    (by simpa)
  let q := QuotientGroup.mk' N.toSubgroup
  have hs : Surjective q := QuotientGroup.mk'_surjective _
  have ho : IsOpen (q.ker : Set (GalAbs K)) := by
    rw [show q.ker = N.toSubgroup from QuotientGroup.ker_mk' _]
    exact N.isOpen'
  let : Fintype (GalAbs K ⧸ N.toSubgroup) := Fintype.ofFinite _
  obtain ⟨v, hv, hv'⟩ := ((frequent q hs ho (q g)).and_eventually
    (show ∀ᶠ v in cofinite, v ∈ S from hS)).exists
  obtain ⟨a, ha⟩ := isConj_iff.mp hv.symm
  obtain ⟨x, rfl⟩ := hs a
  let y := x * v.arithFrob * x⁻¹
  refine ⟨y, ?_, v, hv', x, rfl⟩
  have he : q g = q y := by rw [← ha]; simp [y]
  have : g * (g⁻¹ * y) ∈ U := hN (QuotientGroup.eq.mp he)
  simpa

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl
