module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxWeighted
import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps

/-!
# Testing the price inequality: local-to-global

This implements the Darboux-sum part of FC9 sw-prices:D8, in a form
adapted to the penalty method used here in place of rank exhaustion by
Fatou with subsequences.

* `P f a`: the triangle for profile `f` carries price at least `a`.
  Here "price" includes rank penalties and shift to nonnegative range.
* Always include `P f 0`. Monotone; superadditive on profile joins
  with a tax for overlap. The first-order tax is linear in the profile,
  so e.g. the tax loss is little-oh for scaling down a fixed finite
  collection of disjoint Jordan strips.
* `Cap P U budget`: upper bound on first-order price at `U`.
* The budget bounds the integral against `U` of `density P`, i.e.
  the local liminf on small strips.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open ArithmeticIntersections.Packet TimeGroup Set Filter _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace Receipt

/-- Cap on first-order prices (tested against converging lower bounds). -/
def Cap (P : Profile G → ℝ → Prop) (U : Profile G) (budget : ℝ) : Prop :=
  ∀ (a : ℝ≥0 → ℝ) (b : ℝ), (∀ᶠ t in 𝓝[>] 0, P (t • U) (a t)) →
    Tendsto (fun t => a t / t) (𝓝[>] 0) (𝓝 b) → b ≤ budget

/-- Price tests with overlap tax. -/
structure Law (P : Profile G → ℝ → Prop) : Prop where
  zero (f) : P f 0
  down {f a b} : P f b → a ≤ b → P f a
  mono {f g a} : f ≤ g → P f a → P g a
  overlap : ∃ (tax : Profile G → ℝ) (d : Profile G →+ ℝ),
    (∀ {f g : Profile G}, f.Jordan → g.Jordan → ∀ {a b},
      P f a → P g b → P (f ⊔ g) (a + b - (tax f + tax g - tax (f ⊔ g)))) ∧
    ∀ f : Profile G, f.Jordan →
      Tendsto (fun t : ℝ≥0 => tax (t • f) / t) (𝓝[>] 0) (𝓝 (d f))

/-- Local lower rate per mass. -/
def density (P : Profile G → ℝ → Prop) (x : TimeGroup G) : ℝ≥0∞ :=
  ⨆ b : ℝ, ⨆ (_ : ∀ᶠ s in thin x, P s.profile (s.mass * b)), ENNReal.ofReal b

variable {P : Profile G → ℝ → Prop} {U : Profile G} {budget : ℝ}

theorem le_density {x} {b : ℝ} (hb : ∀ᶠ s in thin x, P s.profile (s.mass * b)) :
    ENNReal.ofReal b ≤ density P x :=
  le_iSup₂_of_le b hb le_rfl

theorem lsc_density (P : Profile G → ℝ → Prop) : LowerSemicontinuous (density P) := by
  intro x
  apply lowerSemicontinuousAt_iff.mpr
  intro a ha
  simp only [density, lt_iSup_iff] at ha
  obtain ⟨b, hb, hab⟩ := ha
  obtain ⟨V, hV, h⟩ := Cell.eventually_near.mp (eventually_thin.mp hb)
  filter_upwards [eventually_eventually_nhds.mpr hV] with y hy
  exact hab.trans_le <| le_density <| eventually_thin.mpr <| Cell.eventually_near.mpr ⟨V, hy, h⟩

theorem Law.near_density (h : Law P) {x} {b : ℝ} (hb : ENNReal.ofReal b < density P x) :
    ∀ᶠ s in thin x, P s.profile (s.mass * b) := by
  simp only [density, lt_iSup_iff] at hb
  obtain ⟨b', h', hbb'⟩ := hb
  have := lt_of_not_ge (fun h => hbb'.not_ge (ENNReal.ofReal_le_ofReal h))
  filter_upwards [h'] with s hs
  exact h.down hs (mul_le_mul_of_nonneg_left this.le s.mass_pos.le)

theorem Cap.nonneg (h : Cap P U budget) (hP : Law P) : 0 ≤ budget :=
  h (fun _ => 0) 0 (.of_forall fun _ => hP.zero _) (by simp)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem smul_supProfile (t : ℝ≥0) (f g : Profile G) :
    t • (f ⊔ g) = t • f ⊔ t • g := by
  ext z
  exact (monotone_id.const_mul t.coe_nonneg).map_sup (f z) (g z)

private theorem Law.pack (h : Law P) (hU : Cap P U budget)
    (B : StripPack G) (hB : B.profile ≤ U) (x : B.ι → ℝ)
    (hx : ∀ i, ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, P (t • (B.strip i).profile) (t * x i)) :
    ∑ i, x i ≤ budget := by
  obtain ⟨tax, d, hsup, htax⟩ := h.overlap
  let f i := (B.strip i).profile
  have hj i : (f i).Jordan := (B.strip i).jordan_profile
  -- Book net bids instead of gross bids, so superadditivity is exact.
  let Net (F : Profile G) (z : ℝ) : Prop :=
    F.Jordan ∧ ∃ a : ℝ≥0 → ℝ, (∀ᶠ t in 𝓝[>] 0, P (t • F) (a t + tax (t • F))) ∧
      Tendsto (fun t => a t / t) (𝓝[>] 0) (𝓝 z)
  have join {F H} {r s} (hr : Net F r) (hs : Net H s) : Net (F ⊔ H) (r + s) := by
    obtain ⟨hF, a, ha, ha'⟩ := hr
    obtain ⟨hH, b, hb, hb'⟩ := hs
    refine ⟨hF.sup hH, fun t => a t + b t, ?_, ?_⟩
    · filter_upwards [ha, hb] with t ha hb
      rw [smul_supProfile]
      exact h.down (hsup (hF.smul t) (hH.smul t) ha hb) (by linarith only)
    · simpa only [add_div] using ha'.add hb'
  have single {F : Profile G} (hF : F.Jordan) {r : ℝ}
      (hr : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, P (t • F) (t * r)) : Net F (r - d F) := by
    refine ⟨hF, fun t => t * r - tax (t • F), ?_, ?_⟩
    · simpa using hr
    · refine (tendsto_const_nhds.sub (htax F hF)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : (t:ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
      rw [sub_div, mul_div_cancel_left₀ r this]
  have finite (s : Finset B.ι) : Net (s.sup f) (∑ i ∈ s, (x i - d (f i))) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, Finset.sum_empty]; change Net 0 0
      simpa using single Profile.Jordan.zero (r := 0) (by
        simp only [mul_zero]; exact .of_forall fun t => h.zero _)
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      exact join (single (hj i) (hx i)) ih
  have : Net B.profile ((∑ i, x i) - d B.profile) := by
    conv_lhs => rw [B.profile_eq_sup]
    simpa only [StripPack.profile, map_sum, Finset.sum_sub_distrib] using finite Finset.univ
  obtain ⟨hjB, a, ha, ha'⟩ := this
  apply hU (fun t => a t + tax (t • B.profile))
  · exact ha.mono fun t h' =>
      h.mono (fun z => mul_le_mul_of_nonneg_left (hB z) t.coe_nonneg) h'
  · simpa only [add_div, sub_add_cancel] using ha'.add (htax B.profile hjB)

private theorem receipt_smul (s : Strip G) (b : ℝ)
    (h : ∀ᶠ r in s.cell.tiny, P r.profile (r.mass * b)) :
    ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, P (t • s.profile) (t * (s.cell.area * s.age * b)) := by
  obtain ⟨δ, hδ, h⟩ := Cell.eventually_tiny.mp h
  have ht : Tendsto (fun t : ℝ≥0 => t * s.age) (𝓝[>] 0) (𝓝 0) := by
    simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds |>.mul_const s.age
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hδ)] with t ht ht'
  let r : Strip G := ⟨s.cell, t * s.age, mul_pos (NNReal.coe_pos.mpr ht) s.pos⟩
  have e : t • s.profile = r.profile := by
    ext z
    by_cases hz : z ∈ s.cell.set <;> simp [Strip.profile_apply, r, hz]
  have e' : t * (s.cell.area * s.age * b) = r.mass * b := by
    rw [Strip.mass_eq]
    dsimp [r]
    ring
  rw [e, e']
  exact h _ _ ht'

variable [T2Space G] [SecondCountableTopology G]

/-- Integrate local prices against any (a.e. lsc) test profile with cap. -/
theorem Law.integrate (h : Law P) (hc : Cap P U budget)
    (hU : ∀ᵐ x ∂kappa G, LowerSemicontinuousAt U x) :
    ∫⁻ x, density P x * ENNReal.ofReal (U x) ∂kappa G ≤ ENNReal.ofReal budget := by
  by_contra! hbad
  obtain ⟨B, b, hB, hb⟩ := StripPack.exists_lower_weighted hU (lsc_density P).measurable
    (fun c _ b => ∀ᶠ s in c.tiny, P s.profile (s.mass * b))
    (.of_forall fun x _ _ _ _ _ hb =>
      Cell.eventually_near.mp (eventually_thin.mp (h.near_density hb))) hbad
  refine hb.not_ge (ENNReal.ofReal_le_ofReal ?_)
  have : B.profile ≤ U :=
    B.profile_le fun i x hx => ((hB i).2.2 x (subset_closure hx)).le
  apply h.pack hc B this
  intro i
  exact receipt_smul _ _ (hB i).2.1

theorem Law.integrate_exhaust (h : Law P) {v : TimeGroup G → ℝ}
    (U : ℕ → Profile G) (hu : ∀ x, ∀ᶠ j in atTop, U j x = v x)
    (hU : ∀ j, ∀ᵐ x ∂kappa G, LowerSemicontinuousAt (U j) x)
    (hc : ∀ j, Cap P (U j) budget) :
    ∫⁻ x, density P x * ENNReal.ofReal (v x) ∂kappa G ≤ ENNReal.ofReal budget := by
  let f (j : ℕ) x := density P x * ENNReal.ofReal (U j x)
  have hf (j) : Measurable (f j) :=
    (lsc_density _).measurable.mul (U j).measurable.ennreal_ofReal
  have point (x) : density P x * ENNReal.ofReal (v x) ≤ liminf (fun j => f j x) atTop := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hu x] with j hj
    exact le_of_eq (by simp [f, hj])
  apply (lintegral_mono point).trans
  apply (lintegral_liminf_le hf).trans
  refine (liminf_le_liminf (.of_forall fun j => h.integrate (hc j) (hU j))).trans ?_
  rw [liminf_const]

/-- Penalty method. At location x the bid target is price plus penalty
`n` times the merged rank. Likewise increase the budget by the penalty
times the integral of these ranks. Our uniform coarse lower bound (assumption
`hcost`) says local test prices can cover at least the rank penalty; for
all sufficiently large penalties they cover any strictly lower-than-target
bid as well (`hcover`). The threshold need not be uniform in x. -/
theorem penalty {Q : ℝ≥0 → Profile G → ℝ → Prop}
    (laws : ∀ n, Law (Q n))
    (U : TimeGroup G → ℝ) (hu : Measurable U) (hu0 : ∀ x, 0 ≤ U x)
    (tr : ℕ → Profile G) (ht : ∀ x, ∀ᶠ j in atTop, tr j x = U x)
    (hU : ∀ j, ∀ᵐ x ∂kappa G, LowerSemicontinuousAt (tr j) x)
    (r : TimeGroup G → ℝ) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hi : Integrable (fun x => r x * U x) (kappa G))
    (hc : ∀ n j, Cap (Q n) (tr j) ((n : ℝ) * (∫ x, r x * U x ∂kappa G) + budget))
    (hcost : ∀ (n : ℝ≥0) x, ∀ b < (n : ℝ) * r x,
      ∀ᶠ s in thin x, Q n s.profile (s.mass * b))
    {target : TimeGroup G → ℝ}
    (hcover : ∀ᵐ x ∂kappa G, ∀ a < target x, ∀ᶠ n in (atTop : Filter ℝ≥0),
      ∀ᶠ s in thin x, Q n s.profile (s.mass * ((n : ℝ) * r x + a))) :
    0 ≤ budget ∧
    ∫⁻ x, ENNReal.ofReal (target x * U x) ∂kappa G ≤ ENNReal.ofReal budget := by
  have h0 : 0 ≤ budget := by simpa using (hc 0 0).nonneg (laws 0)
  refine ⟨h0, ?_⟩
  have hd (n : ℝ≥0) (x) : ENNReal.ofReal (n * r x) ≤ density (Q n) x := by
    refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    have h := (ENNReal.lt_ofReal_iff_toReal_lt (hy.trans_le le_top).ne).mp hy
    simpa only [ENNReal.ofReal_toReal (hy.trans_le le_top).ne] using le_density (hcost n x _ h)
  let f (n : ℝ≥0) x :=
    (density (Q n) x - ENNReal.ofReal (n * r x)) * ENNReal.ofReal (U x)
  have hf (n) : Measurable (f n) :=
    ((lsc_density _).measurable.sub ((hr.const_mul _).ennreal_ofReal)).mul hu.ennreal_ofReal
  have bound (n : ℝ≥0) : ∫⁻ x, f n x ∂kappa G ≤ ENNReal.ofReal budget := by
    have hu (x) : 0 ≤ n * (r x * U x) :=
      mul_nonneg n.coe_nonneg (mul_nonneg (hr0 _) (hu0 _))
    have hu' : 0 ≤ n * (∫ x, r x * U x ∂kappa G) := by
      rw [← integral_const_mul]
      exact integral_nonneg hu
    apply (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (n * ∫ x, r x * U x ∂kappa G))
      ENNReal.ofReal_ne_top).mp
    rw [← ENNReal.ofReal_add hu' h0]
    apply le_trans _ ((laws n).integrate_exhaust tr ht hU (hc n))
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (.of_forall hu), ← lintegral_add_right _ (hf n)]
    apply lintegral_mono
    intro x
    dsimp only [f]
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg n.coe_nonneg (hr0 _)),
      ← add_mul, add_tsub_cancel_of_le (hd n x)]
  have point : ∀ᵐ x ∂kappa G, ENNReal.ofReal (target x * U x) ≤ liminf (fun n => f n x) atTop := by
    filter_upwards [hcover] with x hx
    rcases (hu0 x).eq_or_lt with h | h
    · simp [← h]
    refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    have hy' := (ENNReal.lt_ofReal_iff_toReal_lt (hy.trans_le le_top).ne).mp hy
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hx (y.toReal / U x) ((div_lt_iff₀ h).mpr hy')] with n hn
    have hn' := le_density hn
    rw [ENNReal.ofReal_add (mul_nonneg n.coe_nonneg (hr0 _)) (div_nonneg ENNReal.toReal_nonneg h.le)] at hn'
    have d : ENNReal.ofReal (y.toReal / U x) ≤ density (Q n) x - ENNReal.ofReal (n * r x) := by
      apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      rw [add_tsub_cancel_of_le (hd n x)]
      exact hn'
    simpa only [← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg h.le),
        div_mul_cancel₀ _ h.ne', ENNReal.ofReal_toReal (hy.trans_le le_top).ne] using
      mul_le_mul_left d (ENNReal.ofReal (U x))
  apply (lintegral_mono_ae point).trans
  apply (lintegral_liminf_le hf).trans
  refine (liminf_le_liminf (.of_forall bound)).trans ?_
  rw [liminf_const]

end Receipt
end OAI.NumberTheory.Langlands.BlochKato.Convolution
