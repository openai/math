module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Pack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Pulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit

/-!
# Uniform costs of boxes

By discrete layer cake for the pulse heights. We use it twice: for the orbit sum
(using a bound of slope 1 on interval counts after multiplying by the step),
and for displacement cost (the bill).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Wild.Pulse

open Real Filter Finset
open scoped Classical ENNReal Topology

variable {F : Level} (r : Pulse) (B : Set F.G)
variable {b A : ℝ} (hb : 0 < b) (hA : 1 < A) (t : ℝ)

/-! ## Orbits -/

section
open Guard
variable (w : FPlace F)

/-- Step times interval count. -/
lemma interval {x : F.Time} (s : Finset (orbit w x)) {l u : ℝ} (h : l ≤ u) :
    let d := period w / index w
    (∑ y ∈ s, if y.val.t ∈ Set.Icc l u then d else 0) ≤ u - l + period w := by
  let s' := s.filter (fun y => y.val.t ∈ Set.Icc l u)
  let k := ⌊(u-l) / period w⌋₊
  have hlow : k * period w ≤ u - l :=
    (le_div_iff₀ (period_pos w)).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr h) (period_pos w).le))
  have hhigh : u - l < (k+1 : ℕ) * period w :=
    (div_lt_iff₀ (period_pos w)).mp (by push_cast; exact Nat.lt_floor_add_one _)
  have hsub : Subtype.val '' (↑s' : Set (orbit w x)) ⊆ orbit w x := by
    rintro _ ⟨y,-,rfl⟩; exact y.property
  have hc := (orbit_ncard hsub (m := k+1) (by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    exact lt_of_le_of_lt (sub_le_sub (mem_filter.mp hz).2.2 (mem_filter.mp hy).2.1) hhigh)).2
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset] at hc
  intro d
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hi := Nat.cast_pos (α := ℝ) |>.mpr (index_pos w)
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (div_pos (period_pos w) hi).le) ?_
  push_cast
  unfold d
  rw [mul_assoc,mul_div_cancel₀ _ hi.ne',add_mul]
  linarith

lemma pay_orbit (y : F.Time) :
    (r.pack B hb.le hA t).p.down F y ≤ ∑ k ∈ range (r.count A),
      if y.t ∈ Set.Icc (t+r.time k) (t+r.time (r.count A)) then r.jump b A k else 0 := by
  let P := r.pack B hb.le hA t
  have nn (k) (hk : k < r.count A) : 0 ≤ if y.t ∈ Set.Icc (t+r.time k)
      (t+r.time (r.count A)) then r.jump b A k else 0 := by
    split
    · exact r.jump_nonneg hb hA hk.le
    · exact le_rfl
  by_cases hy : P.p.down F y = 0
  · exact hy.trans_le (sum_nonneg fun k hk => nn k (mem_range.mp hk))
  obtain ⟨i,hi⟩ := P.support hy
  refine ((P.p_down hi).trans_le ((P.slot i).bound y)).trans ?_
  refine r.layer_bound (r.k_lt B i) _ nn (fun k hk => ?_)
  have ht : y.t ∈ Set.Icc (t+r.time k) (t+r.time (r.count A)) := by
    refine ⟨(add_le_add le_rfl (r.time_mono hk)).trans hi.1.1,hi.1.2.trans ?_⟩
    change t + r.time (r.k B i) + r.span ≤ _
    linarith [r.span_lt,r.time_gap (r.k_lt B i)]
  rw [_root_.ite_eq_left ht]

lemma orbitTax {q} (hq : r.beat b A + peak b A * period w ≤ q) :
    (r.pack B hb.le hA t).OrbitTax w q := by
  intro x
  let d := period w / index w
  have hd : 0 ≤ d := (div_pos (period_pos w) (Nat.cast_pos.mpr (index_pos w))).le
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le (fun s => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg]
  swap
  · exact fun _ _ => mul_nonneg hd ((r.pack B hb.le hA t).nonneg _)
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ hq
  refine le_trans (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
    (r.pay_orbit B hb hA t y.val) hd)) ?_
  let f (k) (y : orbit w x) :=
    if y.val.t ∈ Set.Icc (t+r.time k) (t+r.time (r.count A)) then d else 0
  rw [← one_mul (r.beat b A)]
  refine le_trans ?_ (r.jump_bound hb hA 1 _ (period_pos w).le (m := fun k => ∑ y ∈ s, f k y)
    (fun k hk => ?_))
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum (fun k _ => sum_le_sum fun y _ => ?_)
    unfold f
    split <;> simp [d,mul_comm]
  · refine (interval w s (add_le_add le_rfl (r.time_mono hk.le))).trans ?_
    rw [one_mul,add_sub_add_left_eq_sub]
    exact le_rfl

lemma eventually_orbitTax {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A in atTop, ∀ hA : 1 < A, ∀ t, (r.pack B hb.le hA t).OrbitTax w (b + ε) := by
  have h := (r.tendsto_beat hb).add ((tendsto_peak b).mul_const (period w))
  filter_upwards [h.eventually (gt_mem_nhds (a := b+ε) (by simpa))] with A hA
  exact fun _ _ => r.orbitTax B hb _ _ w hA.le

end

/-! ## Displacements

A band covering *all* later displacements from index i into indices ≥ z;
plus a band covering all earlier displacements; plus a fixed hue box for
small displacements into indices at the same time. The first band has width
at most tail(z) + 1.
-/

open MeasureTheory
open scoped Pointwise

def τ := r.δ - r.span
lemma τ_pos : 0 < r.τ := sub_pos.mpr r.span_lt

def low (i z) := max (r.time z - r.time i - r.span) r.τ

def lane (A : ℝ) (i z : ℕ) : Set F.Time :=
  (dyes (B⁻¹ * B) (r.low i z) (r.tail A i) ∪
    dyes (B⁻¹ * B) (- A - 1) (- r.τ)) ∪ hue F

lemma lane_compact (A i z) : IsCompact (r.lane B A i z) :=
  ((dyes_compact ..).union (dyes_compact ..)).union (dyes_compact ..)

lemma lane_avoid (A i z) : 1 ∉ r.lane B A i z := by
  rintro ((hl|hr)|hu)
  · exact (not_le.mpr (r.τ_pos.trans_le (le_max_right _ _))) hl.1.1
  · exact (not_le.mpr (neg_lt_zero.mpr r.τ_pos)) hr.1.2
  · exact hu.2 rfl

lemma lane_integrable (μ : Measure F.Time)
    (hμ : ∀ K, IsCompact K → 1 ∉ K → μ K ≠ ∞)
    (A i z) (c : ℝ) :
    Integrable ((r.lane B A i z).indicator (fun _ => c)) μ :=
  (integrable_indicator_iff (r.lane_compact ..).measurableSet).mpr
    (integrableOn_const (hμ _ (r.lane_compact ..) (r.lane_avoid B A i z)))

lemma span_small : r.span < 1 := by linarith [r.span_lt,r.lt]

lemma cover {i j : Fin (r.size B A)} {x : F.Time} (hne : i ≠ j)
    (hx : x ∈ (r.pack B hb.le hA t).offset i j) {z}
    (hz : r.k B i < r.k B j → z ≤ r.k B j) :
    x ∈ r.lane B A (r.k B i) z := by
  rcases hx with ⟨⟨hl,hr⟩,hg⟩
  simp only [Strip.mul_a,Strip.inv_a,Strip.mul_b,Strip.inv_b,a,end_time] at hl hr
  change x.g = (r.color B i)⁻¹ * (r.color B j) at hg
  have hB : x.g ∈ B⁻¹ * B :=
    ⟨_,Set.inv_mem_inv.mpr (r.color_mem B i),_,r.color_mem B j,hg.symm⟩
  rcases lt_trichotomy (r.k B i) (r.k B j) with e|e|e
  · left; left
    refine ⟨⟨max_le ?_ ?_,?_⟩,hB⟩
    · linarith [r.time_mono (hz e)]
    · unfold τ; linarith [r.time_gap e]
    · unfold tail; linarith [r.span_lt,r.time_gap (r.k_lt B j)]
  · right
    refine ⟨?_,fun he => hne (r.eq B (inv_mul_eq_one.mp (hg.symm.trans he)) e)⟩
    rw [e] at hl hr; constructor <;> linarith [r.span_small]
  · left; right
    refine ⟨⟨?_,?_⟩,hB⟩
    · linarith [r.span_small,r.time_nonneg (r.k B j),(r.time_mono (r.k_lt B i).le).trans (r.time_le hA)]
    · unfold τ; linarith [r.time_gap e]

lemma pay (i : Fin (r.size B A)) (x) :
    let k := r.k B i
    let s := fun z (c : ℝ) => (r.lane B A k z).indicator (fun _ => c)
    (r.pack B hb.le hA t).bill i x ≤ exp r.span *
      (s k (r.height b A k) x + ∑ z ∈ range (r.count A), s z (r.jump b A z) x) := by
  intro k s
  have hi : k < r.count A := r.k_lt B i
  have nn z (hz : z < r.count A) : 0 ≤ s z (r.jump b A z) x :=
    Set.indicator_nonneg (fun _ _ => r.jump_nonneg hb hA hz.le) x
  rcases (r.pack B hb.le hA t).bill_cases i x with h|⟨j,hne,hx,h⟩
  · rw [h]
    refine mul_nonneg (exp_pos _).le (add_nonneg ?_ (sum_nonneg fun z hz => nn z (mem_range.mp hz)))
    exact Set.indicator_nonneg (fun _ _ => (r.height_pos hb hA hi.le).le) x
  rw [h,Slot.coeff,len,mul_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (exp_pos _).le
  · unfold s
    have hm := r.cover B hb hA t hne hx (z := k) fun e => e.le
    rw [Set.indicator_of_mem hm]; exact le_rfl
  · refine r.layer_bound (r.k_lt B j) _ nn (fun z hz => ?_)
    unfold s
    rw [Set.indicator_of_mem (r.cover B hb hA t hne hx fun _ => hz)]

lemma integral_pay (i : Fin (r.size B A)) (μ : Measure F.Time)
    (hμ : ∀ K, IsCompact K → 1 ∉ K → μ K ≠ ∞) :
    let k := r.k B i
    let v z := μ.real (r.lane B A k z)
    ∫ x, (r.pack B hb.le hA t).bill i x ∂μ ≤ exp r.span *
      (r.height b A k * v k + ∑ z ∈ range (r.count A), r.jump b A z * v z) := by
  intro k v
  let s := fun z (c : ℝ) => (r.lane B A k z).indicator (fun _ => c)
  have hi z c : Integrable (s z c) μ := r.lane_integrable B μ hμ A k z c
  have hj : ∀ z ∈ range (r.count A), Integrable (s z (r.jump b A z)) μ := fun z _ => hi z _
  have val z c : ∫ x, s z c x ∂μ = c * v z :=
    (integral_indicator_const c (r.lane_compact ..).measurableSet).trans (mul_comm _ _)
  refine le_trans (integral_mono ((r.pack B hb.le hA t).bill_integrable i μ hμ)
    (g := fun x => exp r.span *
      (s k (r.height b A k) x + ∑ z ∈ range (r.count A), s z (r.jump b A z) x))
    (((hi _ _).add (integrable_finsetSum _ hj)).const_mul _) (r.pay B hb hA t i)) ?_
  rw [integral_const_mul, integral_add (hi _ _) (integrable_finsetSum _ hj), integral_finsetSum _ hj]
  simp [val]

variable {ν : ℝ → ℝ → ℝ} {ρ : ℝ}

lemma budget (hν : Rate ν ρ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (μ : Measure F.Time) {c : ℝ}, 0 ≤ c →
        (∀ l u, l ≤ u → 0 ∉ Set.Icc l u → μ.real (dyes (B⁻¹ * B) l u) ≤ ν l u * c) →
        ∀ {A}, 1 < A → ∀ i < r.count A, ∀ z < r.count A,
          μ.real (r.lane B A i z) ≤ (ρ * c) * r.tail A z + (D*c + μ.real (hue F)) := by
  obtain ⟨C,hp,hn⟩ := hν.bound _ r.τ_pos
  refine ⟨max (ρ + C + C) 0,le_max_right ..,?_⟩
  intro μ c hc hμ A hA i hi z hz
  have hl : r.τ ≤ r.low i z := le_max_right _ _
  have hs : r.low i z ≤ r.tail A i := by
    unfold tail low τ
    exact max_le (by linarith [r.span_pos,r.time_mono hz.le])
      (by linarith [r.span_pos,r.time_gap hi])
  have hwidth : r.tail A i - r.low i z ≤ r.tail A z + 1 := by
    have : r.time z - r.time i - r.span ≤ r.low i z := le_max_left _ _
    unfold tail; linarith [r.span_small]
  have hr : - A - 1 ≤ - r.τ := by
    unfold τ; linarith [r.span_pos,r.lt]
  rw [← add_assoc]
  unfold lane
  refine le_trans (measureReal_union_le ..) (add_le_add ?_ le_rfl)
  have v := (hp _ _ hl hs).trans (add_le_add
    (mul_le_mul_of_nonneg_left hwidth hν.nonneg) le_rfl)
  refine le_trans (measureReal_union_le ..) ?_
  refine le_trans (add_le_add
    (hμ _ _ hs (fun h => (r.τ_pos.trans_le hl).not_ge h.1))
    (hμ _ _ hr (fun h => (neg_lt_zero.mpr r.τ_pos).not_ge h.2))) ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right v hc)
    (mul_le_mul_of_nonneg_right (hn _ _ hr le_rfl) hc)) ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) hc))
  apply le_of_eq; ring

lemma bill_bound (i : Fin (r.size B A)) (μ : Measure F.Time)
    (hμ : ∀ K, IsCompact K → 1 ∉ K → μ K ≠ ∞) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hv : ∀ z < r.count A, μ.real (r.lane B A (r.k B i) z) ≤ L * r.tail A z + C) :
    ∫ x, (r.pack B hb.le hA t).bill i x ∂μ ≤ exp r.span *
      ((L * peak b A + peak b A * C) + (L * r.beat b A + peak b A * C)) := by
  have hk := r.k_lt B i
  refine (r.integral_pay B hb hA t i μ hμ).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ (r.jump_bound hb hA _ _ hC hv)) (exp_pos _).le)
  refine le_trans (mul_le_mul_of_nonneg_left (hv _ hk) (r.height_pos hb hA hk.le).le) ?_
  rw [mul_add,mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (r.height_mul_tail hb hA hk.le) hL)
    (mul_le_mul_of_nonneg_right (r.height_peak hb hA hk.le) hC)

/-- A target rate strictly above the span-corrected one is attainable
uniformly for large box horizons. -/
lemma eventually_tax (hν : Rate ν ρ) {α β : ℝ} (hα : 0 < α)
    (hβ : exp r.span * (ρ * b) < β) :
    ∀ᶠ A in atTop, ∀ hA : 1 < A, ∀ t, (r.pack B hb.le hA t).Tax ν B α β := by
  obtain ⟨D,hD,hbgt⟩ := r.budget B hν
  let e := exp r.span
  have a : Tendsto (fun A => e * 2 * peak b A) atTop (𝓝 0) := by
    simpa using (tendsto_peak b).const_mul (e * 2)
  have q : Tendsto (fun A => e * (ρ * r.beat b A + peak b A * (ρ + 2*D)))
      atTop (𝓝 (e * (ρ*b))) := by
    simpa using (((r.tendsto_beat hb).const_mul ρ).add
      ((tendsto_peak b).mul_const (ρ + 2*D))).const_mul e
  filter_upwards [a.eventually (gt_mem_nhds hα), q.eventually (gt_mem_nhds hβ)] with A ha hq
  intro hA t i μ c hμ hc hbud
  refine (r.bill_bound B hb hA t i μ hμ (mul_nonneg hν.nonneg hc)
    (add_nonneg (mul_nonneg hD hc) measureReal_nonneg)
    (hbgt μ hc hbud hA _ (r.k_lt B i))).trans ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right ha.le measureReal_nonneg)
    (mul_le_mul_of_nonneg_right hq.le hc))
  unfold e; apply le_of_eq; ring

/-! ## Choosing parameters -/

variable {ε : ℝ}

lemma small (ρ : ℝ) (hε : 0 < ε) (S : Set ℝ) (hS : S.Finite) :
    ∃ r : Pulse, r.span ≤ ε ∧ ∀ b ∈ S,
      exp r.span * (ρ*b) < ρ*b + ε ∧
      b * B.ncard / F.degree - ε < b * ((1-r.θ) * B.ncard / F.degree) := by
  have h : ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ S,
      exp ((1-x)*x) * (ρ*b) < ρ*b + ε ∧
      b * B.ncard / F.degree - ε < b * ((1-x) * B.ncard / F.degree) := by
    apply hS.eventually_all.mpr
    intro b _
    rw [eventually_and]
    constructor
    · have hc : ContinuousAt (fun x => exp ((1-x)*x) * (ρ*b)) 0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by simpa))
    · have hc : ContinuousAt (fun x => b * ((1-x) * B.ncard / F.degree)) 0 := by fun_prop
      exact hc.eventually (lt_mem_nhds (by simpa [mul_div_assoc]))
  obtain ⟨x,hx,h',hs⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((h.and (gt_mem_nhds (lt_min hε (show (0 : ℝ) < 1/2 by norm_num)))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hs
  let r : Pulse := ⟨x,hx,h2,x,hx,by linarith⟩
  exact ⟨r,r.span_lt.le.trans h1.le,h'⟩

lemma eventually_harmonic (hν : Rate ν ρ) (hε : 0 < ε) (hlen : r.span ≤ ε)
    (h₁ : exp r.span * (ρ*b) < ρ*b + ε)
    (h₂ : b * B.ncard / F.degree - ε < b * ((1-r.θ) * B.ncard / F.degree)) :
    ∀ᶠ A in atTop, ∀ hA : 1 < A, (r.pack B hb.le hA t).Harmonic ν ρ B b t ε := by
  have d : 0 < (F.degree : ℝ) := by exact_mod_cast F.degree_pos
  have hs : b * (1-r.θ) < b := mul_lt_of_lt_one_right hb (by linarith [r.posθ])
  filter_upwards [r.eventually_tax B hb hν hε h₁, (tendsto_peak b).eventually (gt_mem_nhds hε),
    ((r.tendsto_beat hb).mul_const _).eventually (lt_mem_nhds h₂),
    ((r.tendsto_beat hb).mul_const _).eventually (gt_mem_nhds hs)] with A htx ht hl hu
  intro hA
  exact {
    color := r.color_mem B
    after i := by rw [a]; exact le_add_of_nonneg_right (r.time_nonneg _)
    len i := by rwa [len]
    height i := (r.height_peak hb hA (r.k_lt B i).le).trans ht.le
    pos i := by
      rw [slot_mu]
      exact mul_pos (r.height_pos hb hA (r.k_lt B i).le) (div_pos r.span_pos d)
    lower := by rw [pack_mu]; exact hl.le
    upper := by
      rw [pack_mu,← mul_div_assoc,← mul_assoc]
      gcongr
    tax := htx hA t }

end BSD.P2.Wild.Pulse

namespace BSD.P2.Wild

open Filter
public theorem Rate.exists_pulse {F : Level} {ν : ℝ → ℝ → ℝ} {ρ : ℝ}
    (hν : Rate ν ρ) (B : Set F.G) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (S : Set ℝ) (hS : S.Finite) (W : Set (FPlace F)) (hW : W.Finite) :
    ∃ p : Profile, ∀ b ∈ S, 0 < b → ∃ P : Pack F,
      P.Harmonic ν ρ B b t ε ∧ P.p = b • p ∧ ∀ w ∈ W, P.OrbitTax w (b + ε) := by
  obtain ⟨r,hlen,h⟩ := Pulse.small B ρ hε S hS
  have he : ∀ᶠ A in atTop, ∀ b ∈ S, ∀ hb : 0 < b, ∀ hA : 1 < A,
      (r.pack B hb.le hA t).Harmonic ν ρ B b t ε ∧
      ∀ w ∈ W, (r.pack B hb.le hA t).OrbitTax w (b + ε) := by
    refine hS.eventually_all.mpr fun b hs => eventually_all.mpr fun hb => ?_
    filter_upwards [r.eventually_harmonic B hb t hν hε hlen (h b hs).1 (h b hs).2,
      hW.eventually_all.mpr (fun w _ => r.eventually_orbitTax B hb w hε)] with A ha hw
    exact fun hA => ⟨ha hA, fun w hmw => hw w hmw hA t⟩
  obtain ⟨A,hA,e⟩ := ((eventually_gt_atTop 1).and he).exists
  refine ⟨(r.pack B zero_le_one hA t).p, fun b hs hb => ?_⟩
  exact ⟨_,(e b hs hb hA).1, r.pack_p B hb.le hA t,(e b hs hb hA).2⟩

end BSD.P2.Wild

end OAI.NumberTheory.BirchSwinnertonDyer
