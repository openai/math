module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.InterlaceMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Rounding


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open WeilGroup Common.Hodge
open Filter Topology MeasureTheory

variable {p : Nat.Primes}
variable {h k : EdgeProfile p}
variable {ι : Type*} {l : Filter ι} {P Q : ι → Flotilla p}

namespace Teems

private lemma probe (hp : Teems l P h) {ε : ℝ} {f : WeilGroup p → ℝ}
    (hf : IsLocallyConstant f) (h0 : ∀ g, 0 ≤ f g) (hε : moment h f < ε) :
    ∀ᶠ i in l, ∀ a ∈ P i, a.In {g | f g = 1} → a.wt < ε := by
  filter_upwards [(hp.test hf).eventually (gt_mem_nhds hε)] with i hi a ha he
  refine lt_of_le_of_lt ?_ hi
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ha
  rw [hs,Flotilla.score,ms_cons,a.one he]
  exact le_add_of_nonneg_right (ms_nonneg (fun b _ => b.nonneg h0))

private lemma cell_probe (hp : Teems l P h) {ε : ℝ} (he : 0 < ε) (d : ℤ) :
    ∀ᶠ i in l, ∀ a ∈ P i, a.g.deg = d → a.wt < ε := by
  let M := h.height d / scale p d
  obtain ⟨n,hn⟩ : ∃ n, M < Fintype.card (UnitsN p n) * ε := by
    have ht := ((tendsto_pow_atTop_atTop_of_one_lt (p_gt p)).atTop_mul_const
      (sub_pos.mpr (p_gt p))).atTop_mul_const he
    simpa only [UnitsN,card_units] using (ht.eventually (eventually_gt_atTop M)).exists
  let c := χn (p := p) (n+1)
  suffices hh : ∀ᶠ i in l, ∀ u, ∀ a ∈ P i, a.g.deg = d → c a.g = u → a.wt < ε from
    hh.mono (fun _ hi a ha e => hi _ a ha e rfl)
  refine eventually_all.mpr (fun u => ?_)
  let s := cell c d u
  have cl : IsClopen s :=
    (loc_deg.isClopen_fiber d).inter ((loc_χn _).isClopen_fiber u)
  have cp : IsCompact s := compact_cell c (loc_χn _) d u
  let f := s.indicator (fun _ => (1 : ℝ))
  have le : moment h f ≤ volume.real s * M := by
    simp only [moment,f,← Set.indicator_mul_right,mul_one]
    rw [integral_indicator cp.measurableSet,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_rho h).integrableOn
      (continuous_const.continuousOn.integrableOn_compact cp) cp.measurableSet
      (fun g hg => by simpa [M,rho,← hg.1] using
        div_le_div_of_nonneg_right (h.le_height g) (scale_pos g.deg).le)
  have vol : Fintype.card (UnitsN p n) * volume.real s = 1 :=
    vol_cell c (loc_χn _) (fun u => by
      obtain ⟨x,hx⟩ := deg_surjective (p := p) d
      exact ⟨x * pickUnit ((c x)⁻¹ * u), by simp [deg_pickUnit,hx],
        by simp [c,χn_pickUnit]⟩) u
  have lt : moment h f < ε := le.trans_lt (by
    apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < Fintype.card (UnitsN p n))).mp
    rwa [← mul_assoc,vol,one_mul])
  filter_upwards [hp.probe (EdgeProfile.loc_indicator (.const _) cl)
    (Set.indicator_nonneg (fun _ _ => zero_le_one)) lt] with i hi a ha hd hu
  refine hi a ha (fun x hx => Set.indicator_of_mem ?_ _)
  refine ⟨by simp [hd,hx.1],?_⟩
  have he : c x = 1 := by
    simp [c,χn,(mem_J.mp (a.chart.H_le_J hx)).2]
  rw [map_mul, hu, he, mul_one]

/-- Weak convergence forces atomic masses to vanish. -/
public lemma tiny (hp : Teems l P h) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ a ∈ P i, a.wt < ε := by
  let f : WeilGroup p → ℝ := fun g => if g.deg ∈ h.degrees then 0 else 1
  have hf : IsLocallyConstant f := loc_deg.comp (fun d => if d ∈ h.degrees then 0 else 1)
  have h0 (g) : 0 ≤ f g := by unfold f; split <;> simp
  have e : moment h f = 0 := by
    rw [moment, show (fun g => rho h g * f g) = fun _ => 0 from funext fun g => by
      by_cases hg : g ∈ h.support
      · simp [f,h.mem_degrees.mpr ⟨g,hg,rfl⟩]
      simp [rho,h.notMem_support.mp hg], integral_zero]
  filter_upwards [hp.probe hf h0 (e.trans_lt he),
    (eventually_all_finset h.degrees).mpr (fun d _ => hp.cell_probe he d)] with i off deg a ha
  by_cases hh : a.g.deg ∈ h.degrees
  · exact deg _ hh a ha rfl
  exact off a ha (fun _ hx => by simp [f,hx.1,hh])

private lemma ms_mono {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : ms s f ≤ ms s g :=
  Multiset.sum_map_le_sum_map f g h

private lemma square (hp : Teems l P h) {f} (hf : IsLocallyConstant f) :
    Tendsto (fun i => ms (P i) (fun a => (a.score f)^2)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let F := fun g => f g ^ 2
  obtain ⟨M,hm,hM⟩ : ∃ M : ℝ, 0 < M ∧ moment h F < M :=
    ⟨|moment h F|+1, by positivity, by linarith [le_abs_self (moment h F)]⟩
  have e := div_pos hε hm
  filter_upwards [hp.tiny e, (hp.test (hf.comp (· ^ 2))).eventually (gt_mem_nhds hM)]
    with i hw bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ms_nonneg fun _ _ => sq_nonneg _)]
  calc
    _ ≤ (P i).score F * (ε/M) := by
      rw [Flotilla.score, ← ms_mul_const]
      refine ms_mono _ _ _ (fun a ha => le_trans ?_ (mul_le_mul_of_nonneg_left
        (hw a ha).le (a.nonneg (fun _ => sq_nonneg _))))
      rw [Atom.score, mul_pow, Atom.score, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (a.chart.avg_sq hf a.g) (sq_nonneg _)
    _ < M * (ε/M) := mul_lt_mul_of_pos_right bound e
    _ = ε := mul_div_cancel₀ _ hm.ne'

private abbrev Trial (p : Nat.Primes) := {f : WeilGroup p → ℝ // IsLocallyConstant f}

private lemma sub {m : ℕ} {P : Flotilla p} {b : Fin m → Flotilla p} (hb : ∑ j, b j = P)
    (j) : b j ⊆ P :=
  fun _ ha => hb ▸ Multiset.mem_sum.mpr ⟨j, Finset.mem_univ j, ha⟩

private lemma split (hp : Teems l P h) {m : ℕ} (hm : 0 < m) :
    ∃ b : Fin m → (Finset (Trial p) × ι) → Flotilla p, (∀ z, ∑ j, b j z = P z.2) ∧
      ∀ j, Teems (Greedy.jury (Trial p) l) (b j) (h.scale (m:ℝ)⁻¹) := by
  obtain ⟨b,hb,hc⟩ := Greedy.split hm P
    (fun t : Trial p => fun _ a => a.score t.val) (fun t => moment h t.val)
    (fun t => hp.test t.property) (fun t => hp.square t.property)
  refine ⟨b,hb,fun j => ⟨?_,?_⟩⟩
  · obtain ⟨A,hA⟩ := hp.bounded
    exact ⟨A,(Greedy.ascend.eventually hA).mono fun z hz _ ha => hz _ (sub (hb z) j ha)⟩
  · intro f hf
    rw [moment_scale _ _ (by positivity)]
    exact hc j ⟨f,hf⟩

universe v
variable {R : Type v} [CommRing R]

private lemma lift_blocks {ι κ : Type*} (x : ι → R) (y : κ → R)
    (w : R) (a : ℕ) (ha : w^a = 0)
    (h : ∀ i j, Ideal.Quotient.mk (Ideal.span {w}) (x i) ∣ Ideal.Quotient.mk (Ideal.span {w}) (y j))
    (s : Finset ι) (t : Finset κ) (r : ℕ) (hc : s.card + a ≤ t.card + r) :
    (∏ i ∈ s, x i) ∣ (∏ j ∈ t, y j) * w^r := by
  classical
  induction t using Finset.induction_on generalizing s r with
  | empty =>
      simp at hc
      rw [pow_eq_zero_of_le (by omega) ha, mul_zero]; exact dvd_zero _
  | @insert j t hj ih =>
      obtain h0 | ⟨i,hi⟩ := s.eq_empty_or_nonempty
      · simp [h0]
      obtain ⟨b,hb⟩ := h i j
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul,Ideal.Quotient.eq,Ideal.mem_span_singleton] at hb
      obtain ⟨c,hc'⟩ := hb
      rw [Finset.prod_insert hj, sub_eq_iff_eq_add.mp hc',add_mul,add_mul]
      rw [Finset.card_insert_of_notMem hj] at hc
      apply dvd_add
      · rw [mul_comm w c, mul_right_comm c, mul_assoc, ← pow_succ', mul_assoc]
        exact dvd_mul_of_dvd_right (ih s _ (by omega)) _
      · rw [← Finset.mul_prod_erase _ _ hi, mul_assoc, mul_assoc]
        apply mul_dvd_mul_left
        refine dvd_mul_of_dvd_right (ih _ _ ?_) _
        have := Finset.card_erase_add_one hi
        omega

public theorem interlace (ht : Teems l P h) (hu : Teems l Q k)
    (he : Strict h k) (onQ : ∀ᶠ i in l, (P i).In k.support) (a b : ℕ) :
    ∀ᶠ i in l, ∀ (R : Type v) [CommRing R] (D : Axes p R),
      (p:R)^a = 0 → D.x (AInf.z p) ^ b = 0 → (P i).product D ∣ (Q i).product D := by
  obtain ⟨m,hm,e⟩ := he.blocks a
  obtain ⟨s,hs,is⟩ := ht.split hm
  obtain ⟨t,ht,it⟩ := hu.split (by omega : 0 < m+a)
  have ho (j) : ∀ᶠ z in Greedy.jury (Trial p) l, (s j z).In (k.scale ((m+a:ℕ):ℝ)⁻¹).support := by
    rw [k.support_scale (by positivity)]
    exact (Greedy.ascend.eventually onQ).mono fun z hz _ ha => hz _ (sub (hs z) j ha)
  apply Greedy.descend (τ := Trial p)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    interlace_modp.{v} (is i) (it j) e (ho i) b] with z hz R _ D hp hx
  rw [← hs z, ← ht z, Flotilla.product, Flotilla.product, mp_sum, mp_sum,
    ← mul_one (∏ _ : Fin (m+a), _), ← pow_zero (p:R)]
  refine lift_blocks (fun i => (s i z).product D) (fun j => (t j z).product D) _ _
    hp (fun i j => ?_) _ _ _ (by simp)
  rw [Flotilla.map_product,Flotilla.map_product]
  refine hz i j _ _ ?_ ?_
  · rw [← map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  · simp [Axes.map, ← map_pow,hx]


end Teems

namespace Chart
universe v
variable {A B : Chart p}

/-- Product interlacing through rectangular truncation, uniformly
for all sufficiently late samples on each side. -/
public theorem interlace (hh : A.Stable h) (hk : B.Stable k)
    (he : Strict h k) (a b : ℕ) :
    ∀ᶠ z in A.sampling h ×ˢ B.sampling k,
      ∀ (R : Type v) [CommRing R] (D : Axes p R), (p:R)^a = 0 → D.x (AInf.z p) ^ b = 0 →
        ∀ i j, A.product D i z.1 ∣ B.product D j z.2 := by
  have onQ (i) : ∀ᶠ z in A.sampling h ×ˢ B.sampling k, (A.fleet i z.1).In k.support := by
    filter_upwards [tendsto_fst.eventually (A.eventually_on h)] with z hz
    exact Flotilla.in_mono _ (fleet_in hh hz i) (EdgeProfile.support_mono he.le)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    Teems.interlace.{v} ((teems hh i).comp tendsto_fst)
      ((teems hk j).comp tendsto_snd) he (onQ i) a b] with z hz R _ D hp hx i j
  simpa [product_fleet] using hz i j R D hp hx

end Chart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
