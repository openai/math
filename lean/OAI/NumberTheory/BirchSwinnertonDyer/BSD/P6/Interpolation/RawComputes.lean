module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Numbers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Lambda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Static

/-!
# Record of an arithmetic sample

In particular the inventory of Selmer indices has a well-defined
image in local shifts modulo sum-zero families. Equality there
implies equality place-by-place (without assuming finite support).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open P4 Filter Real

def logs (m : Inventory) (p : Nat.Primes) : ℝ := (m p : ℝ) * log (p : ℝ)

/-- Record of finite valuations, with no finiteness hypothesis. -/
def record : Inventory →+ Lambda.Class where
  toFun m := Lambda.cl (Lambda.both (logs m) 0)
  map_zero' := by
    rw [show Lambda.both (logs 0) 0 = 0 from
      funext fun v => by cases v <;> simp [Lambda.both,logs], map_zero]
  map_add' a b := by
    rw [← map_add]
    congr 1
    funext v
    cases v <;> simp [Lambda.both,logs,add_mul]

variable {m : Inventory} {x : ℝ}

private lemma record_iff :
    record m = Lambda.inc x ↔ HasSum (logs m) x := by
  change Lambda.cl (Lambda.both (logs m) 0) = _ ↔ _
  rw [Lambda.cl_inc_iff, Lambda.hasSum_both_iff, sub_zero]

lemma record_val (r : ℚ) (hr : 0 < r) :
    record (fun p => padicValRat p r) = Lambda.inc (log (r : ℝ)) :=
  record_iff.mpr (Common.hasSum_rat_log r hr)

lemma finite_of_record (h : record m = Lambda.inc x) :
    m.HasFiniteSupport := by
  change ∀ᶠ p in cofinite, m p = 0
  have hlog : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [(record_iff.mp h).summable.tendsto_cofinite_zero.norm.eventually
    (gt_mem_nhds (by simpa using hlog))] with p hp
  contrapose! hp
  have hpl : log 2 ≤ log (p : ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
  rw [logs, Real.norm_eq_abs, abs_mul, abs_of_pos (hlog.trans_le hpl)]
  exact hpl.trans (le_mul_of_one_le_left (hlog.le.trans hpl)
    (by exact_mod_cast Int.one_le_abs hp))

lemma record_eq_inc_iff {r : ℝ} (hr : 0 < r) :
    record m = Lambda.inc (log r) ↔
      ∃ q : ℚ, (q : ℝ) = r ∧ ∀ p : Nat.Primes, padicValRat p q = m p := by
  constructor
  · intro h
    have hm := finite_of_record h
    have hp := factor_pos hm
    have he := record_val _ hp
    simp only [factor_val hm] at he
    exact ⟨_, log_injOn_pos (show 0 < (factor m : ℝ) by positivity) hr
      (Lambda.inc_injective (he.symm.trans h)), factor_val hm⟩
  · rintro ⟨q,rfl,h⟩
    rw [← funext h, record_val q (by exact_mod_cast hr)]

lemma record_injective : Function.Injective record := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m h
  obtain ⟨q,hq,hp⟩ := (record_eq_inc_iff zero_lt_one).mp (by simpa)
  have : q = 1 := by exact_mod_cast hq
  funext p
  rw [← hp, this]
  simp

/-- Sample ratio c, punctured L-value ℒ, absolute period D,
finite indices m, with residual charge given by the local shifts. -/
structure RawComputes (charge : Lambda.Class) (c ℒ D : ℝ) (m : Inventory) : Prop where
  c_pos : 0 < c
  D_pos : 0 < D
  L_pos : 0 < ℒ
  record_add : record m + charge + Lambda.inc (log c) = Lambda.inc (log ℒ - log D)

namespace RawComputes

variable {charge : Lambda.Class} {c ℒ D : ℝ}

lemma computes (h : RawComputes charge c ℒ D m)
    {d : ℝ} (eq : charge = Lambda.inc d) :
    Computes (c * exp d) ℒ D m := by
  have hc := h.c_pos
  have hD := h.D_pos
  have hL := h.L_pos
  have hp : 0 < ℒ / (c * exp d * D) := by positivity
  have he := h.record_add
  obtain ⟨r,hr,hv⟩ := (record_eq_inc_iff hp).mp (show record m = _ from by
    rw [log_div hL.ne' (by positivity), log_mul (by positivity) hD.ne',
      log_mul hc.ne' (exp_ne_zero _), log_exp, ← sub_sub, sub_right_comm,
      map_sub, ← he, map_add, eq]
    abel)
  exact ⟨by positivity,hD,r,by exact_mod_cast hr.symm ▸ hp,hv,
    by rw [hr,mul_div_cancel₀ _ (by positivity)]⟩

lemma divide_pair {m' : Inventory} {c' ℒ' D' : ℝ}
    (h : RawComputes charge c ℒ D m)
    (h' : RawComputes charge c' ℒ' D' m') :
    Computes (c/c') (ℒ/ℒ') (D/D') (m-m') := by
  have h'' : RawComputes (charge-charge) (c/c') (ℒ/ℒ') (D/D') (m-m') := by
    refine ⟨div_pos h.c_pos h'.c_pos,div_pos h.D_pos h'.D_pos,div_pos h.L_pos h'.L_pos,?_⟩
    rw [log_div h.c_pos.ne' h'.c_pos.ne', log_div h.D_pos.ne' h'.D_pos.ne',
      log_div h.L_pos.ne' h'.L_pos.ne', sub_sub_sub_comm, map_sub, map_sub, map_sub,
      ← h.record_add, ← h'.record_add]
    abel
  simpa using h''.computes (d := 0) (by simp)

/-- Descend from scaled symbols. -/
lemma rescale {m' : Inventory} {D' : ℝ} (h : RawComputes charge c ℒ D m)
    (r : ℚ) (hr : 0 < r) (hD : D = D' * r)
    (hm : ∀ p : Nat.Primes, m p = m' p - padicValRat p r) :
    RawComputes charge c ℒ D' m' := by
  have hp : 0 < D' := pos_of_mul_pos_left (hD ▸ h.D_pos) (by positivity)
  refine ⟨h.c_pos,hp,h.L_pos,?_⟩
  rw [show m' = m + fun p : Nat.Primes => padicValRat p r from
      funext fun p => by simp [hm], map_add, record_val r hr,
      add_right_comm _ _ charge, add_right_comm _ _ (Lambda.inc (log c)), h.record_add,
      hD, log_mul hp.ne' (by positivity), ← sub_sub, map_sub]
  abel

/-- Changing punctures. -/
lemma divide_iff {m' : Inventory} {ℒ' : ℝ}
    (r : ℚ) (hr : 0 < r) (he : ℒ = r * ℒ')
    (hm : ∀ p : Nat.Primes, m p = m' p + padicValRat p r) :
    RawComputes charge c ℒ D m ↔ RawComputes charge c ℒ' D m' := by
  have hpos : 0 < ℒ ↔ 0 < ℒ' := by rw [he,mul_pos_iff_of_pos_left (by positivity)]
  have e (hp : 0 < ℒ') :
      record m + charge + Lambda.inc (log c) = Lambda.inc (log ℒ - log D) ↔
      record m' + charge + Lambda.inc (log c) = Lambda.inc (log ℒ' - log D) := by
    rw [he,log_mul (by positivity) hp.ne',show m = m' + fun p : Nat.Primes => padicValRat p r
        from funext hm,map_add,record_val r hr,add_sub_assoc,map_add,add_comm (record m')]
    simp only [add_assoc,add_right_inj]
  constructor
  · intro h
    have hp := hpos.mp h.L_pos
    exact ⟨h.c_pos,h.D_pos,hp,(e hp).mp h.record_add⟩
  · intro h
    exact ⟨h.c_pos,h.D_pos,hpos.mpr h.L_pos,(e h.L_pos).mpr h.record_add⟩

/-- Deriving the record formula from shifts. -/
lemma of_shifts (hc : 0 < c) (hL : 0 < ℒ) (hD : 0 < D)
    {ρ : Nat.Primes → ℝ} {t : ℝ}
    (hf : ∀ p : Nat.Primes, ρ p = -(m p : ℝ) * log p.val)
    (harch : 2 * (log ℒ - log c) = 2 * (t + log D))
    (h : Lambda.cl (Lambda.both ρ t) = charge) :
    RawComputes charge c ℒ D m := by
  refine ⟨hc,hD,hL,?_⟩
  rw [← h, show log ℒ - log D = t + log c by linarith, map_add, add_left_inj]
  change Lambda.cl (Lambda.both (logs m) 0) + _ = Lambda.cl (Lambda.both 0 t)
  rw [← map_add]
  congr 1
  funext v
  cases v <;> simp [Lambda.both, logs, hf]

lemma unique {c' : ℝ} (h : RawComputes charge c ℒ D m)
    (h' : RawComputes charge c' ℒ D m) : c = c' :=
  log_injOn_pos h.c_pos h'.c_pos
    (Lambda.inc_injective (add_left_cancel (h.record_add.trans h'.record_add.symm)))

end RawComputes

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
