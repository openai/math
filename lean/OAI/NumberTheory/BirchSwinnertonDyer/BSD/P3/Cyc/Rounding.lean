module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Sampling

/-!
# Rounding and splitting samples

* `Grid.fill`: round up cell weights on a clopen partition. The
error on any cellwise constant bounded test is bounded by atom weight
times number of cells times the bound.
* `Chart.partition`: eventually samples can be partitioned into a
given number of sufficiently good subsamples for the scaled profile.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Filter Topology MeasureTheory

variable {p : Nat.Primes} {h : EdgeProfile p} {f : WeilGroup p → ℝ}

@[expose] public section

structure Grid (h : EdgeProfile p) where
  κ : Type
  key : WeilGroup p → κ
  loc : IsLocallyConstant key

namespace Grid
variable (G : Grid h)

/-- Cells occurring in support. -/
def idx := ↥(G.key '' h.support)

instance : Fintype G.idx := (image_finite h.compact G.loc).fintype

def Reads (f : WeilGroup p → ℝ) : Prop :=
  ∀ x ∈ h.support, ∀ y ∈ h.support, G.key x = G.key y → f x = f y

def tests (h : EdgeProfile p) (T : Finset (WeilGroup p → ℝ))
    (H : ∀ f ∈ T, IsLocallyConstant f) : Grid h where
  κ := (T → ℝ)
  key x f := f.val x
  loc := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => ?_)
    simp only [funext_iff, eventually_all]
    exact fun i => (H _ i.property).eventually_eq x

lemma reads_tests {T : Finset (WeilGroup p → ℝ)} {H} (hf : f ∈ T) :
    (tests h T H).Reads f := fun _ _ _ _ he => congrFun he (⟨_,hf⟩ : T)

end Grid
end

namespace Grid
variable (G : Grid h)

private def cell (i : G.idx) := {x | x ∈ h.support ∧ G.key x = i.val}
private lemma cell_meas (i : G.idx) : MeasurableSet (G.cell i) :=
  h.compact.measurableSet.inter (G.loc.isClopen_fiber _).isOpen.measurableSet

private def rep (i : G.idx) := i.property.choose
private lemma rep_mem (i : G.idx) : G.rep i ∈ G.cell i := i.property.choose_spec

private lemma eq (hf : G.Reads f) {i : G.idx} {x} (hx : x ∈ G.cell i) :
    f x = f (G.rep i) :=
  hf x hx.1 _ (G.rep_mem i).1 (hx.2.trans (G.rep_mem i).2.symm)

private lemma sum_cell {M : Type*} [AddCommMonoid M] {x} (hx : x ∈ h.support)
    (F : G.idx → M) (z : M) (hz : ∀ i, x ∈ G.cell i → F i = z)
    (h0 : ∀ i, x ∉ G.cell i → F i = 0) : ∑ i, F i = z := by
  let i : G.idx := ⟨_, x, hx, rfl⟩
  rw [Finset.sum_eq_single i, hz i ⟨hx,rfl⟩]
  · exact fun j _ ne => h0 _ fun m => ne (Subtype.ext m.2.symm)
  simp

private def μ (i : G.idx) := ∫ x, (G.cell i).indicator (rho h) x

private lemma μ_nonneg (i : G.idx) : 0 ≤ G.μ i :=
  integral_nonneg (Set.indicator_nonneg (fun _ _ => rho_nonneg _ _))

private lemma moment_eq (hf : G.Reads f) :
    moment h f = ∑ i, G.μ i * f (G.rep i) := by
  simp_rw [μ, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => ((integrable_rho h).indicator (G.cell_meas i)).mul_const _)]
  unfold moment
  congr; ext x
  by_cases hx : x ∈ h.support
  · exact (G.sum_cell hx _ _ (fun i m => by rw [Set.indicator_of_mem m, G.eq hf m])
      (fun i m => by rw [Set.indicator_of_notMem m, zero_mul])).symm
  simp [Set.indicator,rho,h.notMem_support.mp hx]

private lemma error_bound (e : G.idx → ℝ) {b M : ℝ} (he : ∀ i, |e i| ≤ b) (hb : 0 ≤ b)
    (hM : ∀ x ∈ h.support, |f x| ≤ M) :
    |∑ i, e i * f (G.rep i)| ≤ Fintype.card G.idx * (b * M) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  exact mul_le_mul (he i) (hM _ (G.rep_mem i).1) (abs_nonneg _) hb

variable (A : Chart p) (n : ℤ)

private def count (i : G.idx) := ⌈G.μ i / A.beta n⌉₊

public def fill : Sample p :=
  ⟨n, ∑ i, Multiset.replicate (G.count A n i) (G.rep i)⟩

@[simp] public lemma fill_n : (G.fill A n).n = n := by rfl

public lemma fill_on : (G.fill A n).On h := by
  intro x hx
  obtain ⟨i,-,hx⟩ := Multiset.mem_sum.mp hx
  obtain ⟨-,rfl⟩ := Multiset.mem_replicate.mp hx
  exact (G.rep_mem i).1

private def err (i : G.idx) := A.beta n * G.count A n i - G.μ i

private lemma err_nonneg (i : G.idx) : 0 ≤ G.err A n i := by
  rw [err, sub_nonneg, ← div_le_iff₀' (A.beta_pos n)]
  exact Nat.le_ceil _

private lemma err_le (i : G.idx) : |G.err A n i| ≤ A.beta n := by
  have hb := A.beta_pos n
  rw [abs_of_nonneg (G.err_nonneg _ _ _), err, sub_le_iff_le_add, ← le_div_iff₀' hb,
    add_div, div_self hb.ne', add_comm 1]
  exact (Nat.ceil_lt_add_one (div_nonneg (G.μ_nonneg i) hb.le)).le

private lemma fill_sub (hf : G.Reads f) :
    A.emp (G.fill A n) f - moment h f = ∑ i, G.err A n i * f (G.rep i) := by
  rw [G.moment_eq hf]
  simp [fill,Chart.emp,ms_sum,ms_rep,Finset.mul_sum,err,sub_mul,mul_assoc]

public lemma fill_ge (hf : G.Reads f) (h0 : ∀ x ∈ h.support, 0 ≤ f x) :
    moment h f ≤ A.emp (G.fill A n) f := by
  rw [← sub_nonneg, G.fill_sub _ _ hf]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (G.err_nonneg _ _ _) (h0 _ (G.rep_mem i).1)

public lemma fill_error (hf : G.Reads f) {M : ℝ} (hM : ∀ x ∈ h.support, |f x| ≤ M) :
    |A.emp (G.fill A n) f - moment h f| ≤ Fintype.card G.idx * A.beta n * M := by
  rw [G.fill_sub _ _ hf, mul_assoc]
  exact G.error_bound _ (G.err_le A n) (A.beta_pos _).le hM

public lemma fill_close {α : Type*} {l : Filter α} {g : α → Grid h} {m : α → ℤ}
    {T} (hT : ∀ f ∈ T, A.GoodTest f) (hr : ∀ i, ∀ f ∈ T, (g i).Reads f)
    (hm : Tendsto (fun i => Fintype.card (g i).idx * A.beta (m i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, A.Close h ((g i).fill A (m i)) T ε := by
  refine (eventually_all_finset T).mpr fun f hf => ?_
  obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn (hT f hf).1.continuous.continuousOn
  have ht := hm.mul_const M
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  exact ((g i).fill_error A (m i) (hr i f hf) hM).trans_lt hi

end Grid

public lemma Chart.eventually_exists {A : Chart p} {P : Sample p → Prop} (hP : ∀ᶠ s in A.sampling h, P s) :
    ∀ᶠ n in atTop, ∃ s, s.n = n ∧ P s := by
  obtain ⟨T,hT,ε,hε,m,H⟩ := (A.eventually_sampling h).mp hP
  let G := Grid.tests h T (fun f hf => (hT f hf).1)
  have ht := A.tendsto_beta.const_mul (Fintype.card G.idx : ℝ)
  rw [mul_zero] at ht
  filter_upwards [Grid.fill_close (g := fun _ => G) (m := fun x => x) A hT
    (fun _ _ hf => Grid.reads_tests hf) ht hε, eventually_ge_atTop m] with n hc hn
  exact ⟨_, G.fill_n A n, H _ (by simpa) (G.fill_on _ _) hc⟩

public instance (A : Chart p) : (A.sampling h).NeBot := by
  refine ⟨fun e => ?_⟩
  obtain ⟨_,_,_,hf⟩ := (Chart.eventually_exists (show ∀ᶠ _ in A.sampling h, False by simp [e])).exists
  exact hf

/-!
## Splitting into blocks

Greedy Hilbert discrepancy. For an indexed limit, can balance all
fixed tests after reindexing that induces the same filter; requires
the sum of squares of each test to tend to zero.
-/

namespace Greedy
variable {m : ℕ} {α τ : Type*}
variable (u : α → ℝ) (s : Multiset α) (b : Fin m → Multiset α)

private def err (j) := ms (b j) u - (m : ℝ)⁻¹ * ms s u

private def cost := ∑ j, err u s b j ^ 2

variable {s b}

private lemma sum_err (hm : 0 < m) (hb : ∑ j, b j = s) :
    ∑ j, err u s b j = 0 := by
  simp [err,Finset.sum_sub_distrib,← ms_sum,hb, mul_inv_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]

private def more (b : Fin m → Multiset α) (x : α) (i j : Fin m) :=
  (if j = i then ({x} : Multiset α) else 0) + b j

private lemma more_sum (hb : ∑ j, b j = s) (x i) :
    ∑ j, more b x i j = x ::ₘ s := by
  simp [more,Finset.sum_add_distrib,hb]

private lemma minimum (hm : 0 < m) (hb : ∑ j, b j = s) (d : ℝ) :
    cost u s b ≤ ∑ j, (err u s b j + d)^2 := by
  simp only [add_sq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_err u hm hb, mul_zero,zero_mul,add_zero]
  exact le_add_of_nonneg_right (by positivity)

private lemma step (hm : 0 < m) (hb : ∑ j, b j = s) (x i) :
    cost u (x ::ₘ s) (more b x i) ≤
      cost u s b + (u x ^ 2 + (2 * u x) * err u s b i) := by
  refine (minimum u hm (more_sum hb x i) ((m:ℝ)⁻¹ * u x)).trans_eq ?_
  have e (j : Fin m) :
      (err u (x ::ₘ s) (more b x i) j + (m:ℝ)⁻¹ * u x)^2 =
        err u s b j^2 + if j = i then u x ^ 2 + (2 * u x) * err u s b i else 0 := by
    by_cases h : j = i <;> simp [h,err,more] <;> ring
  simp [e,Finset.sum_add_distrib,cost]

private lemma balance (hm : 0 < m) (s : Multiset α) (v : τ → α → ℝ) (T : Finset τ) :
    ∃ b : Fin m → Multiset α, ∑ j, b j = s ∧
      ∑ t ∈ T, cost (v t) s b ≤ ∑ t ∈ T, ms s (fun x => v t x ^ 2) := by
  have : NeZero m := ⟨hm.ne'⟩
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [cost, err]⟩
  | @cons x s ih =>
    obtain ⟨b,hb,hc⟩ := ih
    obtain ⟨i,hi⟩ : ∃ i, ∑ t ∈ T, (2 * v t x) * err (v t) s b i ≤ 0 := by
      by_contra! h
      have he := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
      rw [Finset.sum_comm] at he
      simp [← Finset.mul_sum,sum_err _ hm hb] at he
    refine ⟨more b x i, more_sum hb x i, (Finset.sum_le_sum
      (fun t _ => step (v t) hm hb x i)).trans ?_⟩
    simp only [ms_cons, Finset.sum_add_distrib]
    linarith

variable {ι : Type*}

public abbrev jury (τ : Type*) (l : Filter ι) := (atTop : Filter (Finset τ)).curry l

variable {l : Filter ι}

public lemma ascend : Tendsto Prod.snd (jury τ l) l := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
  exact eventually_curry_iff.mpr (.of_forall fun _ => hs)

public lemma descend {P : ι → Prop} (h : ∀ᶠ z in jury τ l, P z.2) : ∀ᶠ i in l, P i :=
  (eventually_curry_iff.mp h).exists.choose_spec

public lemma split (hm : 0 < m) (L : ι → Multiset α) (v : τ → ι → α → ℝ) (r : τ → ℝ)
    (hv : ∀ t, Tendsto (fun i => ms (L i) (v t i)) l (𝓝 (r t)))
    (hs : ∀ t, Tendsto (fun i => ms (L i) (fun x => (v t i x)^2)) l (𝓝 0)) :
    ∃ b : Fin m → (Finset τ × ι) → Multiset α, (∀ z, ∑ j, b j z = L z.2) ∧
      ∀ j t, Tendsto (fun z => ms (b j z) (v t z.2)) (jury τ l) (𝓝 ((m:ℝ)⁻¹ * r t)) := by
  choose b hb hc using fun z : Finset τ × ι => balance hm (L z.2) (fun t => v t z.2) z.1
  refine ⟨fun j z => b z j, hb, fun j t => ?_⟩
  let δ (z : Finset τ × ι) := err (v t z.2) (L z.2) (b z) j
  suffices hd : Tendsto δ (jury τ l) (𝓝 0) by
    simpa [δ,err] using hd.add (((hv t).const_mul (m:ℝ)⁻¹).comp ascend)
  refine Metric.tendsto_nhds.mpr (fun ε hε => eventually_curry_iff.mpr ?_)
  filter_upwards [eventually_ge_atTop ({t} : Finset τ)] with T ht
  have tend := tendsto_finsetSum T (fun t _ => hs t)
  rw [Finset.sum_const_zero] at tend
  filter_upwards [tend.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with i hi
  rw [Real.dist_eq, sub_zero, ← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]
  apply lt_of_le_of_lt _ ((hc (T,i)).trans_lt hi)
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (ht (Finset.mem_singleton_self t)))
  exact Finset.single_le_sum (fun k _ => sq_nonneg (err (v t i) (L i) (b (T,i)) k))
    (Finset.mem_univ j)

end Greedy

namespace Chart
variable {A : Chart p} {m : ℕ}

private lemma variance (hf : A.GoodTest f) :
    Tendsto (fun s => ms s.labels (fun x => (f x * A.beta s.n)^2)) (A.sampling h) (𝓝 0) := by
  have hf' : A.GoodTest (fun x => f x ^ 2) :=
    ⟨hf.1.comp (· ^ 2), fun _ hg x => congrArg (· ^ 2) (hf.2 _ hg x)⟩
  have ht := (A.tendsto_beta.comp (A.mesh h)).mul (A.test h hf')
  simp only [mul_pow,ms_mul_const]
  simpa [sq,emp,mul_assoc,mul_comm (ms _ _)] using ht

public lemma partition (hm : 0 < m) {P : Sample p → Prop}
    (hP : ∀ᶠ t in A.sampling (h.scale (m:ℝ)⁻¹), P t) :
    ∀ᶠ s in A.sampling h, ∃ t : Fin m → Multiset (WeilGroup p),
      ∑ j, t j = s.labels ∧ ∀ j, P ⟨s.n,t j⟩ := by
  let τ := {f // A.GoodTest f}
  obtain ⟨b,hb,hc⟩ := Greedy.split (l := A.sampling h) hm Sample.labels
    (fun t : τ => fun s x => t.val x * A.beta s.n)
    (fun t => moment h t.val)
    (fun t => by simpa [ms_mul_const,mul_comm _ (ms _ _),emp] using A.test h t.property)
    (fun t => variance t.property)
  have ht (j) : Tendsto (fun z => ⟨z.2.n,b j z⟩)
      (Greedy.jury τ (A.sampling h)) (A.sampling (h.scale (m:ℝ)⁻¹)) := by
    refine A.sample _ ?_ ?_ (fun f hf => ?_)
    · exact ((A.mesh h).comp (Greedy.ascend (τ := τ)) : Tendsto (Sample.n ∘ Prod.snd) _ _)
    · filter_upwards [Greedy.ascend.eventually (A.eventually_on h)] with z hz x hx
      rw [h.support_scale (by positivity)]
      apply hz
      rw [← hb z]
      exact Multiset.mem_sum.mpr ⟨j,Finset.mem_univ _,hx⟩
    · rw [moment_scale _ _ (by positivity)]
      simpa [ms_mul_const,mul_comm _ (ms _ _),emp] using hc j ⟨f,hf⟩
  apply Greedy.descend (τ := τ)
  filter_upwards [eventually_all.mpr fun j => (ht j).eventually hP] with z hz
  exact ⟨_,hb z,hz⟩

end Chart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
