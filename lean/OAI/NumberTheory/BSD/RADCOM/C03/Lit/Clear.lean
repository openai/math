module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Approx
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa

/-! # Clearing denominators with optimal budget

For nonnegative budget a paying for based finite sets, find a scalar
realizing deg(a)[∞] - a that clears all the denominators.

In particular, for a pure infinite budget, this clears denominators
with a budget-zero scalar.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Budget

open Filter Real
open scoped Pointwise

variable {a b : Bill} {T : Set KB} {F : NF}

/-- The minimal budget covering `T` and dominating `a`. -/
private lemma envelope (h : T.Finite) (hm : T ⊆ F)
    (ha : a.Over F) (ha0 : 0 ≤ a) :
    ∃ b : Bill, b.Over F ∧ a ≤ b ∧ (∀ x ∈ T, Covers b x) ∧
      ∀ ⦃r⦄ (v : Abs r), b v = a v ∨ ∃ x ∈ T, x ≠ 0 ∧ b v = Bill.principal x v := by
  induction T, h using Set.Finite.induction_on with
  | empty => exact ⟨a,ha,le_rfl,by simp,fun _ _ => Or.inl rfl⟩
  | @insert x T _ _ ih =>
    rw [Set.insert_subset_iff] at hm
    obtain ⟨b,hb,le,c,k⟩ := ih hm.2
    refine ⟨_, hb.sup (Bill.over_principal hm.1), le.trans le_sup_left, ?_, ?_⟩
    · rw [Set.forall_mem_insert]
      exact ⟨covers_principal.mono le_sup_right, fun y hy => (c y hy).mono le_sup_left⟩

    · intro r v
      simp only [Bill.sup_apply]
      rcases lt_or_ge (b v) (Bill.principal x v) with l|l
      · refine Or.inr ⟨x, Set.mem_insert .., ?_, sup_eq_right.mpr l.le⟩
        rintro rfl
        rw [Bill.principal_zero] at l
        exact l.not_ge ((ha0.trans le) v)
      · rw [sup_eq_left.mpr l]
        rcases k v with e|⟨y,hy,hz,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨y, Or.inr hy, hz, e⟩

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Bill.smul_mono (ha : 0 ≤ a) {u v : ℝ} (le : u ≤ v) : u • a ≤ v • a :=
  fun _ w => mul_le_mul_of_nonneg_right le (ha w)

lemma Covers.integral_arch {x : KB} {u : ℝ} (hx : Covers (u • Bill.atRP none) x) :
    IsIntegral ℤ x := by
  rw [Abs.integral_iff]
  intro p v
  simpa [Bill.atRP_apply] using hx v

private structure Result (F : NF) (C : ℝ) (a : Bill) (T : Set KB) (z : KB) : Prop where
  mem : z ∈ F
  nz : z ≠ 0
  integral : IsIntegral ℤ z
  clears : ∀ x ∈ T, IsIntegral ℤ (z*x)
  cost (b : Bill) : a ≤ b → (∀ x ∈ T, Covers b x) →
    Covers ((b.deg + C) • Bill.atRP none - a) z

private lemma result (F : NF) (S : Finset Nat.Primes) :
    ∃ C : ℝ, ∀ a : Bill, a.Over F → 0 ≤ a →
      (∀ p ∉ S, ∀ v : Abs (some p), a v = 0) →
      ∀ T : Set KB, T.Finite → T ⊆ F → ∃ z, Result F C a T z := by
  obtain ⟨C,-,h⟩ := approximation F S
  refine ⟨C, fun a ha ha0 he T hf hm => ?_⟩
  obtain ⟨b,hb,le,c,k⟩ := envelope hf hm ha ha0
  have hr : ∀ p ∉ S, ∀ v : Abs (some p),
      ∃ x ∈ F, v.abs x = exp (-(b.deg • Bill.atRP none - b) v) := by
    intro p hp v
    have e : -(b.deg • Bill.atRP none - b) v = b v := by simp [Bill.atRP_apply]
    rw [e]
    rcases k v with eq|⟨x,hx,hz,eq⟩
    · exact ⟨1,one_mem _,by simp [eq, he p hp]⟩
    exact ⟨x,hm hx,by rw [eq,Bill.principal_apply,exp_log (v.abs.pos hz)]⟩
  obtain ⟨z,m,nz,hz⟩ := h _ (((Bill.over_atRP none).smul b.deg).sub hb) (by simp)
    hr _ target_zero
  have cost : Covers ((b.deg+C) • Bill.atRP none - b) z := by
    rw [add_smul, add_sub_right_comm]
    exact fun _ v => by simpa only [sub_zero] using hz v

  refine ⟨z,m,nz,(cost.mono (sub_le_self _ (ha0.trans le))).integral_arch, ?_, ?_⟩
  · intro x hx
    have h' := cost.mul (c x hx)
    rw [sub_add_cancel] at h'
    exact h'.integral_arch
  · intro d da dc
    have bd : b ≤ d := by
      intro r v
      rcases k v with eq|⟨x,hx,hne,eq⟩
      · exact eq.trans_le (da v)
      · exact eq.trans_le ((covers_iff hne).mp (dc x hx) v)
    exact cost.mono (sub_le_sub (Bill.smul_mono (Bill.atRP_nonneg _)
      (add_le_add_left (Bill.deg_mono bd) C)) le)

variable {g : Ground} {s : ℕ → Set KB}

/-- Clearing denominators with optimal budget. -/
lemma exists_clear (ha : a.Over g) (ha0 : 0 ≤ a)
    (hs : Based g s) (hf : ∀ᶠ D in divFilter, (s D).Finite) (hp : Pays a s) :
    ∃ z, Realizes g (a.deg • Bill.atRP none - a) z ∧
      Whole (scalar z) ∧ Whole (scalar z * s) := by
  obtain ⟨F,hFg,hF,hsF⟩ := (g.viaNF_le.and (ha.eventually.and hs.eventually)).exists
  obtain ⟨S,hS⟩ := a.finite_exc
  obtain ⟨C,h⟩ := result F S
  have : Nonempty {x : KB // x ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  let z' D := Classical.epsilon (fun x : {x : KB // x ≠ 0} =>
    Result F C (dsq D • a) (s D) x)
  let z D := (z' D).val
  have hz : ∀ᶠ D in divFilter, Result F C (dsq D • a) (s D) (z D) := by
    filter_upwards [hf, hsF.eventually_mem] with D hf hm
    obtain ⟨x,hx⟩ := h _ (hF.smul _) (smul_nonneg (dsq_nonneg D) ha0)
      (fun p hp v => by simp [hS p hp]) _ hf hm
    exact Classical.epsilon_spec (p := fun x : {x : KB // x ≠ 0} =>
      Result F C (dsq D • a) (s D) x) ⟨⟨x,hx.nz⟩,hx⟩

  refine ⟨z,
    ⟨((Bill.over_atRP none).smul _).sub ha, by simp,
      ⟨F,hFg,hz.mono fun _ h => scalar_subset.mpr h.mem⟩,
      fun D => (z' D).property, ?_⟩, whole_iff.mpr ?_, whole_iff.mpr ?_⟩
  · apply pays_iff_raw.mpr
    intro ε he
    filter_upwards [hz,pays_iff_raw.mp hp _ (half_pos he),
      (tendsto_dsq_mul (half_pos he)).eventually (eventually_ge_atTop C)]
      with D hz hp hc
    obtain ⟨e,he0,p,k⟩ := hp
    refine ⟨_, smul_nonneg (mul_nonneg (dsq_nonneg D) he.le) (Bill.atRP_nonneg none),
      by simp, ?_⟩
    simp only [mem_scalar, forall_eq]
    apply (hz.cost _ (le_add_of_nonneg_right he0) k).mono
    rw [smul_sub, sub_add_eq_add_sub, smul_smul, ← add_smul]
    refine sub_le_sub (Bill.smul_mono (Bill.atRP_nonneg _) ?_) le_rfl
    rw [Bill.deg_add, Bill.deg_smul]
    linarith only [p,hc]
  · exact hz.mono fun _ h x hx => (mem_scalar.mp hx).symm ▸ h.integral
  · filter_upwards [hz] with D hz
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [mem_scalar.mp hx]
    exact hz.clears y hy

lemma clear_arch {u : ℝ} (hs : Based g s) (hf : ∀ᶠ D in divFilter, (s D).Finite)
    (hp : Pays (u • Bill.atRP none) s) :
    ∃ z, Realizes g 0 z ∧ Whole (scalar z) ∧ Whole (scalar z * s) := by
  simpa using exists_clear ((Bill.over_atRP none).smul (max u 0))
    (smul_nonneg (le_max_right ..) (Bill.atRP_nonneg _)) hs hf
    (hp.mono (Bill.smul_mono (Bill.atRP_nonneg _) (le_max_left ..)))

lemma clear_paid (hs : Based g s) (hf : ∀ᶠ D in divFilter, (s D).Finite) (hp : Paid s) :
    ∃ a z, Realizes g a z ∧ Whole (scalar z) ∧ Whole (scalar z * s) := by
  obtain ⟨_,ha,ha0,h⟩ := hp.exists_over g
  exact ⟨_,exists_clear ha ha0 hs hf h⟩

end OAI.NumberTheory.BSD.RADCOM.Budget
