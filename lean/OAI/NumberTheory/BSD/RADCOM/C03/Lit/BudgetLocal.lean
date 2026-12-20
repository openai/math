module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.BudgetOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Principal
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa

/-! # Local and global budgets

For based families:

* global budget (`Pays`) implies local (`Low`);
* given `Paid` (i.e. some global budget), the converse holds as well;
* given exact integrality away from a fixed finite set (`Clean`),
  again the converse holds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter Real

variable {F : NF} {g : Ground} {r : RP} {v : Abs r}
variable {a b : Bill} {x : KB} {S : Finset RP}

namespace Bill

lemma finite_support (a : Bill) :
    ∃ S : Finset RP, ∀ r ∉ S, ∀ v : Abs r, a v = 0 :=
  ⟨(eventually_cofinite.mp a.cofinite).toFinset, by simp⟩

lemma bounded (a : Bill) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r⦄ (v : Abs r), a v ≤ C := by
  obtain ⟨F,h⟩ := (a ⊔ 0).exists_over
  exact ⟨_, mul_nonneg (Nat.cast_nonneg _) (deg_nonneg le_sup_right), fun _ v =>
    le_trans le_sup_left (h.le_mul_deg le_sup_right v)⟩

def onRP (S : Finset RP) : Bill := ∑ r ∈ S, atRP r

lemma onRP_apply (S : Finset RP) (v : Abs r) : onRP S v = if r ∈ S then 1 else 0 := by
  simp [onRP, atRP_apply]

lemma onRP_nonneg (S : Finset RP) : 0 ≤ onRP S :=
  Finset.sum_nonneg fun _ _ => atRP_nonneg _

@[simp] lemma deg_onRP (S : Finset RP) : (onRP S).deg = S.card := by simp [onRP]
@[simp] lemma over_onRP (S : Finset RP) : (onRP S).Over g :=
  over_sum fun _ _ => over_atRP _

lemma exists_le_onRP (a : Bill) : ∃ S C, 0 ≤ (C : ℝ) ∧ a ≤ C • onRP S := by
  obtain ⟨S,hS⟩ := a.finite_support
  obtain ⟨C,hC,h⟩ := a.bounded
  refine ⟨S,C,hC,fun r v => ?_⟩
  rw [smul_apply, onRP_apply]
  split
  · simpa using h v
  · rw [hS r ‹_›, smul_zero]

end Bill

namespace Budget

variable {s : ℕ → Set KB} {u : ℝ}

lemma covers_iff (hx : x ≠ 0) : Covers a x ↔ Bill.principal x ≤ a := by
  simp only [Covers, Bill.le_iff, Bill.principal_apply]
  exact forall₂_congr fun _ v => (log_le_iff_le_exp (v.abs.pos hx)).symm

@[simp] lemma covers_principal : Covers (Bill.principal x) x := by
  rcases eq_or_ne x 0 with rfl|hx
  · exact covers_zero
  exact (covers_iff hx).mpr le_rfl

lemma Covers.deg_nonneg (h : Covers a x) (hx : x ≠ 0) : 0 ≤ a.deg := by
  simpa using Bill.deg_mono ((covers_iff hx).mp h)

lemma eventually_dsq_pos : ∀ᶠ D in divFilter, 0 < dsq D :=
  divFilter.eventually_pos.mono fun _ => dsq_pos

lemma pays_iff_raw : Pays a s ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter,
      ∃ e : Bill, 0 ≤ e ∧ e.deg ≤ dsq D * ε ∧ ∀ x ∈ s D, Covers (dsq D • a + e) x := by
  constructor
  · intro h ε he
    filter_upwards [h ε he] with D h
    obtain ⟨e,he0,p,k⟩ := h
    refine ⟨_, smul_nonneg (dsq_nonneg D) he0, ?_, by rwa [← smul_add]⟩
    rw [Bill.deg_smul]
    exact mul_le_mul_of_nonneg_left p (dsq_nonneg D)
  · intro h ε he
    filter_upwards [h ε he, eventually_dsq_pos] with D h hd
    obtain ⟨e,he0,p,k⟩ := h
    refine ⟨_, smul_nonneg (inv_pos.mpr hd).le he0, ?_, ?_⟩
    · rw [Bill.deg_smul, inv_mul_le_iff₀ hd]
      exact p
    · rwa [smul_add, smul_inv_smul₀ hd.ne']

lemma pays_of_fixed (e : Bill)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ s D, Covers (dsq D • a + e) x) :
    Pays a s := by
  apply pays_iff_raw.mpr
  intro ε he
  filter_upwards [h,(tendsto_dsq_mul he).eventually
    (eventually_ge_atTop (e ⊔ 0).deg)] with D h le
  exact ⟨_, le_sup_right, le, fun x hx => (h x hx).mono (by gcongr; exact le_sup_left)⟩

lemma pays_const (x : KB) : Pays 0 (fun _ => {x}) :=
  pays_of_fixed (Bill.principal x) (by simp)

lemma based_const (x : KB) : Based ⊤ (fun _ => {x}) := by
  obtain ⟨F,h⟩ := NF.exists_mem x
  exact ⟨F,le_top,by simp [h]⟩

lemma Pays.zero_of_neg (h : Pays a s) (neg : a.deg < 0) :
    ∀ᶠ D in divFilter, ∀ x ∈ s D, x = 0 := by
  obtain ⟨ε,hε,le⟩ := exists_between (neg_pos.mpr neg)
  filter_upwards [h ε hε, eventually_dsq_pos] with D h hd x hx
  obtain ⟨e,-,p,k⟩ := h
  by_contra hn
  have q := (k x hx).deg_nonneg hn
  rw [Bill.deg_smul, Bill.deg_add, mul_nonneg_iff_of_pos_left hd] at q
  linarith only [q,p,le]

lemma Pays.sc_inv {x : ℕ → KB} (h : Pays a (scalar x)) (deg : a.deg ≤ 0) :
    Pays (-a) (scalar x⁻¹) := by
  apply pays_iff_raw.mpr
  intro ε he
  filter_upwards [pays_iff_raw.mp h ε he] with D h
  obtain ⟨e,he0,p,k⟩ := h
  simp only [mem_scalar, forall_eq, Pi.inv_apply] at k ⊢
  by_cases hz : x D = 0
  · exact ⟨e,he0,p,by simp [hz]⟩
  refine ⟨_, sub_nonneg.mpr ((covers_iff hz).mp k), ?_, covers_principal.mono ?_⟩

  · simpa using add_le_add (mul_nonpos_of_nonneg_of_nonpos (dsq_nonneg D) deg) p
  · rw [Bill.principal_inv, smul_neg, sub_eq_add_neg, add_assoc (dsq D • a), neg_add_cancel_left]
    simpa

lemma Pays.inf (h : Pays a s) (k : Pays b s) : Pays (a ⊓ b) s := by
  intro ε he
  filter_upwards [h.pair k he] with D h
  obtain ⟨e,he0,p,f,g⟩ := h
  refine ⟨e,he0,p,fun x hx r v => ?_⟩
  rw [Bill.smul_apply, Bill.add_apply, Bill.inf_apply]
  rcases le_total (a v) (b v) with l|l
  · rw [inf_eq_left.mpr l]
    exact f x hx v
  · rw [inf_eq_right.mpr l]
    exact g x hx v

lemma Paid.exists_over (h : Paid s) (g : Ground) :
    ∃ d : Bill, d.Over g ∧ 0 ≤ d ∧ Pays d s := by
  obtain ⟨a,h⟩ := h
  obtain ⟨S,C,hC,k⟩ := a.exists_le_onRP
  exact ⟨_, (Bill.over_onRP S).smul C, smul_nonneg hC (Bill.onRP_nonneg S), h.mono k⟩

lemma low_of_fixed (c : ℝ)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ s D, v.abs x ≤ exp (dsq D * u + c)) :
    Low v u s := by
  intro ε he
  filter_upwards [h,(tendsto_dsq_mul he).eventually (eventually_ge_atTop c)] with D h le x hx
  exact (h x hx).trans (exp_le_exp.mpr (by rw [mul_add]; gcongr))

lemma low_const (x : KB) : Low v 0 (fun _ => {x}) :=
  low_of_fixed (Bill.principal x v) (by simpa using (covers_principal (x := x) v))

lemma low_of_thick (h : ∀ ε : ℝ, 0 < ε → Low v (u+ε) s) : Low v u s := by
  intro ε he
  simpa only [add_assoc, add_halves] using h _ (half_pos he) _ (half_pos he)

lemma Low.same (h : Low v u s) (hs : Based g s) {w : Abs r} (eq : g.Same v w) :
    Low w u s := by
  obtain ⟨F,hF,k⟩ := hs
  intro ε he
  filter_upwards [k,h ε he] with D k h x hx
  rw [← AV.restr_eq_iff.mp (eq.mono hF) x (k hx)]
  exact h x hx

lemma Based.common (hs : Based g s) (a : Bill) :
    ∃ F : NF, Based F s ∧ a.Over F :=
  ((hs.mono le_top).eventually.and a.over_top.eventually).exists

lemma Pays.uniform (h : Pays a s) (hs : Based g s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D in divFilter, ∀ x ∈ s D, ∀ ⦃r⦄ (v : Abs r),
      v.abs x ≤ exp (dsq D * (a v + ε)) := by
  obtain ⟨F,hF,ha⟩ := hs.common a
  have n : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  filter_upwards [pays_iff_raw.mp h _ (div_pos he n), hF.eventually_mem]
    with D h mem x hx r v

  obtain ⟨e,he0,p,k⟩ := h
  rw [← mul_div_assoc, le_div_iff₀' n] at p
  rcases eq_or_ne x 0 with rfl|hz
  · simp [exp_nonneg]
  let b := (Bill.principal x - dsq D • a) ⊔ 0
  have hb : b.Over F :=
    ((Bill.over_principal (mem hx)).sub (ha.smul _)).sup Bill.over_zero
  have le : b ≤ e :=
    sup_le (sub_le_iff_le_add'.mpr ((covers_iff hz).mp (k x hx))) he0
  rw [← log_le_iff_le_exp (v.abs.pos hz), mul_add, ← sub_le_iff_le_add']
  have : log (v.abs x) - dsq D * a v ≤ b v := le_sup_left
  exact this.trans (((hb.le_mul_deg le_sup_right v).trans
    (mul_le_mul_of_nonneg_left (Bill.deg_mono le) n.le)).trans p)

lemma Pays.low (h : Pays a s) (hs : Based g s) (v : Abs r) : Low v (a v) s :=
  fun _ he => (h.uniform hs he).mono fun _ k x hx => k x hx v

lemma low_uniform (h : ∀ v : Abs r, Low v (a v) s) (hs : Based g s)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D in divFilter, ∀ v : Abs r, ∀ x ∈ s D, v.abs x ≤ exp (dsq D * (a v + ε)) := by
  obtain ⟨F,hF,ha⟩ := hs.common a
  filter_upwards [eventually_all.mpr (fun t : Sector F r => h t.lift ε he), hF.eventually_mem]
    with D h mem v x hx
  simpa only [ha.lift, AV.restr_eq_iff.mp (AV.restr_lift (v.restr F)) x (mem hx)]
    using h (v.restr F) x hx

/-- Integrality outside fixed finite support. -/
def Clean (s : ℕ → Set KB) : Prop :=
  ∃ S : Finset RP, ∀ᶠ D in divFilter, ∀ r ∉ S, ∀ v : Abs r, ∀ x ∈ s D, v.abs x ≤ 1

lemma Whole.low (h : Whole s) {p : Nat.Primes} (v : Abs (some p)) : Low v 0 s :=
  low_of_fixed 0 ((whole_iff.mp h).mono fun _ k x hx =>
    by simpa using v.integral_le_one (k x hx))

lemma Whole.clean (h : Whole s) : Clean s := by
  refine ⟨{none}, ?_⟩
  filter_upwards [whole_iff.mp h] with D h
  rintro (_|p) hp v x hx
  · simp at hp
  exact v.integral_le_one (h x hx)

/-- Tail bounds (no integrality necessary). -/
def Tailed (s : ℕ → Set KB) : Prop :=
  ∃ S : Finset RP, ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter,
    ∃ e : Bill, 0 ≤ e ∧ e.deg ≤ ε ∧ ∀ r ∉ S, ∀ v : Abs r,
      ∀ x ∈ s D, v.abs x ≤ exp (dsq D * e v)

lemma Clean.tailed (h : Clean s) : Tailed s := by
  obtain ⟨S,h⟩ := h
  refine ⟨S, fun ε he => ?_⟩
  filter_upwards [h] with D h
  exact ⟨0, le_rfl, by simpa using he.le, by simpa⟩

lemma Paid.tailed (h : Paid s) : Tailed s := by
  obtain ⟨b,h⟩ := h
  obtain ⟨S,hS⟩ := b.finite_support
  refine ⟨S, fun ε he => ?_⟩
  filter_upwards [h ε he] with D h
  obtain ⟨e,he0,p,k⟩ := h
  exact ⟨e, he0, p, fun r hr v x hx =>
    by simpa [hS r hr] using k x hx v⟩

private lemma exists_small (S : Finset RP) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ * S.card ≤ ε :=
  ⟨_, div_pos he (by positivity : 0 < S.card + (1 : ℝ)), by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    exact le_add_of_nonneg_right zero_le_one⟩

lemma Tailed.pays (ht : Tailed s) (hs : Based g s) (h : ∀ ⦃r⦄ (v : Abs r), Low v (a v) s) :
    Pays a s := by
  obtain ⟨T,k⟩ := ht
  obtain ⟨S,hS⟩ := a.finite_support
  intro ε he
  obtain ⟨δ,hδ,p⟩ := exists_small (T ∪ S) (half_pos he)
  filter_upwards [k _ (half_pos he),
    (eventually_all_finset (T ∪ S)).mpr (fun r _ => low_uniform (@h r) hs hδ)]
    with D k h
  obtain ⟨e,he0,q,k⟩ := k
  refine ⟨_, add_nonneg he0 (smul_nonneg hδ.le (Bill.onRP_nonneg (T ∪ S))), ?_, ?_⟩

  · simpa using (add_le_add q p).trans_eq (add_halves ε)
  intro x hx r v
  simp only [Bill.smul_apply, Bill.add_apply, Bill.onRP_apply, smul_eq_mul]
  split
  next hr =>
    apply (h r hr v x hx).trans
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by simpa using he0 v) (dsq_nonneg D))
  next hr =>
    rw [Finset.mem_union, not_or] at hr
    simpa [hS r hr.2] using k r hr.1 v x hx

lemma Paid.pays (k : Paid s) (hs : Based g s) (h : ∀ ⦃r⦄ (v : Abs r), Low v (a v) s) :
    Pays a s := k.tailed.pays hs h

lemma Clean.pays (k : Clean s) (hs : Based g s) (h : ∀ ⦃r⦄ (v : Abs r), Low v (a v) s) :
    Pays a s := k.tailed.pays hs h

lemma Pays.improve (h : Pays a s) (hs : Based g s)
    (k : ∀ ⦃r⦄ (v : Abs r), b v < a v → Low v (b v) s) :
    Pays b s := by
  refine h.paid.pays hs fun r v => ?_
  rcases lt_or_ge (b v) (a v) with l|l
  · exact k v l
  · exact (h.low hs v).mono l

lemma Whole.pays_arch (k : Whole s) (hs : Based g s)
    (h : ∀ v : Abs none, Low v u s) :
    Pays (u • Bill.atRP none) s := by
  apply k.clean.pays hs
  rintro (_|p) v
  · simpa using h v
  · simpa [Bill.atRP_apply] using k.low v

lemma Whole.exists_pays_arch (k : Whole s) (hs : Based g s) (hp : Paid s) :
    ∃ u : ℝ, Pays (u • Bill.atRP none) s := by
  obtain ⟨a,h⟩ := hp
  obtain ⟨u,-,le⟩ := a.bounded
  exact ⟨u,k.pays_arch hs fun v => (h.low hs v).mono (le v)⟩

end Budget
end OAI.NumberTheory.BSD.RADCOM
