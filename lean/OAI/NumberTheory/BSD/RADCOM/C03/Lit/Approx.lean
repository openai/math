module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.BudgetLocal
import OAI.NumberTheory.ShaFiniteness.Adelic.Round
import OAI.NumberTheory.RankCircuits.Place.Complete
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa

/-! # Approximation theorem for budgets

Uses the existing adelic approximation theorem in RankCircuits,
and real budget rounding in ShaFiniteness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Budget

open Filter Real RCPlace
open OAI.NumberTheory.RankCircuits

variable {F : NF} {a : Bill} {f : ∀ r, Abs r → KB}

structure Target (F : NF) (f : ∀ r, Abs r → KB) : Prop where
  mem {r} (v) : f r v ∈ F
  eq {r} {v w : Abs r} : v.restr F = w.restr F → f r v = f r w
  tail : ∀ᶠ r in cofinite, ∀ v, f r v = 0

lemma target_zero : Target F (fun _ _ => 0) :=
  ⟨fun _ => zero_mem F, fun _ => rfl, by simp⟩

/-- Nonzero solution to approximation problem. -/
def Solution (F : NF) (a : Bill) (f : ∀ r, Abs r → KB) (x : KB) : Prop :=
  x ∈ F ∧ x ≠ 0 ∧ ∀ ⦃r⦄ (v : Abs r), v.abs (x - f r v) ≤ exp (a v)

private lemma approx_aux (D : Divisor F) (ha : a.Over F)
    (hd : adelicCost F ≤ D.deg) (hle : ∀ v, D v ≤ a (extend v))
    (hf : Target F f) :
    ∃ x, Solution F a f x := by
  let b (v : Place F) : F := ⟨f _ (extend v), hf.mem _⟩
  have ht : ∀ᶠ v in cofinite, b v = 0 :=
    ((cofinite_av (fun {r} (s : Sector F r) => f _ s.lift = 0)).mpr
      (hf.tail.mono fun _ h _ => h _)).mono fun _ h => Subtype.ext h
  obtain ⟨x,hx,k⟩ := AdFrame.approx D hd b ht fun {v w} h =>
    Subtype.ext (extend_congr (fun v => f _ v) h)
  refine ⟨x, x.property, ?_, ?_⟩
  · exact fun eq => hx (Subtype.ext eq)
  have hall : ∀ ⦃r⦄ (s : Sector F r),
      s.lift.abs (x - f r s.lift) ≤ exp (a s.lift) := by
    rw [← forall_av]
    intro v
    change (extend v).abs (↑(x - b v) : KB) ≤ _
    rw [abs_extend]
    exact (k v).trans (exp_le_exp.mpr (hle v))
  intro r v
  have e := AV.restr_lift (v.restr F)
  specialize hall (v.restr F)
  rwa [hf.eq e, ha.lift, AV.restr_eq_iff.mp e _ (sub_mem x.property (hf.mem v))] at hall

private lemma approx_bound (S : Finset Nat.Primes) (ha : a.Over F)
    (hd : adelicCost F + (∑ p ∈ S, log p.val) ≤ a.deg)
    (hr : ∀ p ∉ S, ∀ v : Abs (some p), ∃ x ∈ F, v.abs x = exp (-a v))
    (hf : Target F f) :
    ∃ x, Solution F a f x := by
  have hr' : ∀ p ∉ S, ∀ e : FinEmb F p, ∃ x : F, ‖e x‖ = exp ((-a) (extend (.fin ⟨p,e⟩))) := by
    intro p hp e
    let v : Place F := .fin ⟨p,e⟩
    obtain ⟨x,hx,k⟩ := hr p hp (extend v)
    exact ⟨⟨x,hx⟩,(abs_extend v ⟨x,hx⟩).symm.trans k⟩
  obtain ⟨D,hle,hdeg⟩ := OAI.NumberTheory.ShaFiniteness.exists_budget_divisor _ ((-a).cofinite_extend F)
    (fun _ _ => extend_congr (fun v => (-a) v)) S hr'
  refine approx_aux (-D) ha ?_ ?_ hf
  · rw [← ha.neg.deg_eq_psum, Bill.deg_neg] at hdeg
    rw [Divisor.deg_neg]
    linarith only [hd,hdeg]
  · exact fun v => neg_le.mp (hle v)

/-- Approximation theorem, with bounded loss at infinity depending
on field and support of fractional parts only. -/
lemma approximation (F : NF) (S : Finset Nat.Primes) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Bill, a.Over F → 0 ≤ a.deg →
      (∀ p ∉ S, ∀ v : Abs (some p), ∃ x ∈ F, v.abs x = exp (-a v)) →
      ∀ f, Target F f → ∃ x, Solution F (a + C • Bill.atRP none) f x := by
  let C := max 0 (adelicCost F + ∑ p ∈ S, log p.val)
  refine ⟨C, le_max_left .., fun a ha hd hr _ hf => approx_bound S
    (ha.add ((Bill.over_atRP none).smul C)) ?_ ?_ hf⟩
  · simp only [Bill.deg_add, Bill.deg_smul, Bill.deg_atRP, mul_one]
    exact le_trans (le_max_right ..) (le_add_of_nonneg_left hd)
  · simpa [Bill.atRP_apply]

/-- Approximation with budget scaled by D² plus constant loss at infinity. -/
lemma approximation_dsq (ha : a.Over F) (hd : 0 ≤ a.deg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D f, Target F f →
      ∃ x, Solution F (dsq D • a + C • Bill.atRP none) f x := by
  obtain ⟨S,hS⟩ := a.finite_exc
  obtain ⟨C,hC,h⟩ := approximation F S
  refine ⟨C,hC,fun D => h _ (ha.smul _) ?_ ?_⟩
  · simpa using mul_nonneg (dsq_nonneg D) hd
  · exact fun p hp v => ⟨1, one_mem _, by simp [hS p hp]⟩

variable {g : Ground} {ι : ℕ → Sort*} {x : ∀ D, ι D → KB} {b : Bill}

/-- Approximate `x` on a mask, zero elsewhere. -/
lemma approximate_mask (ha : a.Over F) (hd : 0 ≤ a.deg)
    (hx : Based F (values x)) (P : ∀ r, Abs r → Prop)
    (hp : ∀ ⦃r⦄ (v w : Abs r), v.restr F = w.restr F → (P r v ↔ P r w))
    (ht : ∀ᶠ r in cofinite, ∀ v, ¬ P r v) :
    ∃ y : ∀ D, ι D → KB, Based F (values y) ∧ Clean (values y) ∧
      (∀ ⦃r⦄ (v : Abs r), P r v →
        Low v (a v) (values (fun D i => x D i - y D i))) ∧
      (∀ ⦃r⦄ (v : Abs r), ¬ P r v → Low v (a v) (values y)) := by
  classical
  obtain ⟨C,-,h⟩ := approximation_dsq ha hd
  let c := C • Bill.atRP none
  let t D i r v := if P r v then x D i else 0
  have tgt {D i} (hm : x D i ∈ F) : Target F (t D i) :=
    { mem := fun v => by dsimp [t]; split <;> simp [hm]
      eq := fun e => by simp [t,hp _ _ e]
      tail := ht.mono fun _ k v => ite_eq_right (k v) }
  let y D i := Classical.epsilon (Solution F (dsq D • a + c) (t D i))

  have sol : ∀ᶠ D in divFilter,
      ∀ i, Solution F (dsq D • a + c) (t D i) (y D i) :=
    hx.eventually_mem.mono fun D hm i =>
      Classical.epsilon_spec (h D _ (tgt (hm (value_mem x i))))
  refine ⟨y, based_nf.mpr (sol.mono fun _ k => values_subset.mpr fun i => (k i).1),
    ?_, ?_, ?_⟩
  · have cof := eventually_cofinite.mp (ht.and (a.cofinite.and c.cofinite))
    refine ⟨cof.toFinset, ?_⟩
    filter_upwards [sol] with D k r hr v
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hr
    rintro _ ⟨i,rfl⟩
    simpa [t,hr.1,hr.2.1,hr.2.2] using (k i).2.2 v
  · intro r v hv
    apply low_of_fixed (c v)
    filter_upwards [sol] with D k
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← neg_sub, AbsoluteValue.map_neg]
    simpa [t,hv] using (k i).2.2 v
  · intro r v hv
    apply low_of_fixed (c v)
    filter_upwards [sol] with D k
    rintro _ ⟨i,rfl⟩
    simpa [t,hv] using (k i).2.2 v

lemma val_split (ha : a.Over g) (hb : b.Over g) (hd : 0 ≤ (a ⊓ b).deg)
    (hx : Based g (values x)) (hp : Pays (a ⊔ b) (values x)) :
    ∃ y : ∀ D, ι D → KB, Based g (values y) ∧ Pays a (values y) ∧
      Pays b (values (fun D i => x D i - y D i)) := by
  obtain ⟨F,hFg,haF,hbF,hxF⟩ :=
    (g.viaNF_le.and (ha.eventually.and (hb.eventually.and hx.eventually))).exists
  obtain ⟨y,hyF,clean,yes,no⟩ := approximate_mask (haF.inf hbF) hd hxF
    (fun _ v => b v < a v) (fun _ _ _ e => by rw [haF.restr e, hbF.restr e])
    ((a.cofinite.and b.cofinite).mono fun _ p v => by simp [p.1,p.2])
  have hy := hyF.mono hFg
  have py : Pays a (values y) := by
    refine clean.pays hy fun _ v => ?_
    rcases lt_or_ge (b v) (a v) with h|h
    · have px : Low v (a v) (values x) := (hp.low hx v).mono (sup_le le_rfl h.le)
      simpa using val_sub px ((yes v h).mono inf_le_left)
    · exact (no v h.not_gt).mono inf_le_left
  refine ⟨y,hy,py,?_⟩
  apply (val_sub hp (py.mono le_sup_left)).improve (val_sub hx hy)
  intro r v h
  rw [Bill.sup_apply, lt_sup_iff, or_iff_left (lt_irrefl _)] at h
  exact (yes v h).mono inf_le_right

/-- Two-sided scalar realization. -/
structure Realizes (g : Ground) (a : Bill) (z : ℕ → KB) : Prop where
  over : a.Over g
  deg : a.deg = 0
  based : Based g (scalar z)
  nz (D) : z D ≠ 0
  pays : Pays a (scalar z)

variable {z w : ℕ → KB} {r : RP}

lemma realizes_one : Realizes g 0 1 :=
  ⟨Bill.over_zero, Bill.deg_zero, sc_one, fun _ => one_ne_zero, sc_one⟩

lemma Realizes.inv (h : Realizes g a z) : Realizes g (-a) z⁻¹ :=
  ⟨h.over.neg, by simp [h.deg], h.based.sc_inv, fun D => inv_ne_zero (h.nz D),
    h.pays.sc_inv h.deg.le⟩

lemma Realizes.mul (h : Realizes g a z) (k : Realizes g b w) :
    Realizes g (a+b) (z*w) :=
  ⟨h.over.add k.over, by simp [h.deg,k.deg], sc_mul h.based k.based,
    fun D => mul_ne_zero (h.nz D) (k.nz D), sc_mul h.pays k.pays⟩

lemma Realizes.low (h : Realizes g a z) (v : Abs r) :
    Low v (a v) (scalar z) := h.pays.low h.based v

lemma Realizes.inv_mul (h : Realizes g a z) : z⁻¹ * z = 1 :=
  funext fun D => inv_mul_cancel₀ (h.nz D)

lemma Realizes.mul_inv (h : Realizes g a z) : z * z⁻¹ = 1 :=
  (mul_comm ..).trans h.inv_mul

lemma exists_realizes_finite (ha : a.Over g) (hd : a.deg = 0) :
    ∃ z, Realizes g a z ∧
      ∀ D p (v : Abs (some p)), v.abs (z D) ≤ exp (dsq D * a v) := by
  obtain ⟨F,hFg,hF⟩ := (g.viaNF_le.and ha.eventually).exists
  obtain ⟨C,-,h⟩ := approximation_dsq hF hd.ge
  choose z hz using fun D => h D _ target_zero
  refine ⟨z, ⟨ha,hd,⟨F,hFg,Eventually.of_forall fun D => scalar_subset.mpr (hz D).1⟩,
    fun D => (hz D).2.1, ?_⟩, ?_⟩
  · apply pays_of_fixed (C • Bill.atRP none)
    filter_upwards with D
    simp only [mem_scalar, forall_eq]
    exact fun _ v => by simpa only [sub_zero] using (hz D).2.2 v
  · exact fun D p v => by simpa [Bill.atRP_apply] using (hz D).2.2 v

lemma exists_realizes (ha : a.Over g) (hd : a.deg = 0) :
    ∃ z, Realizes g a z := by
  obtain ⟨z,h,-⟩ := exists_realizes_finite ha hd
  exact ⟨z,h⟩

lemma exists_realizes_whole (ha : a.Over g) (hd : a.deg = 0)
    (hn : ∀ ⦃p⦄ (v : Abs (some p)), a v ≤ 0) :
    ∃ z, Realizes g a z ∧ Whole (scalar z) := by
  obtain ⟨z,h,k⟩ := exists_realizes_finite ha hd
  refine ⟨z,h,whole_iff.mpr ?_⟩
  filter_upwards with D
  simp only [mem_scalar, forall_eq, Abs.integral_iff]
  exact fun _ v => (k D _ v).trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (dsq_nonneg D) (hn v)))

end OAI.NumberTheory.BSD.RADCOM.Budget
