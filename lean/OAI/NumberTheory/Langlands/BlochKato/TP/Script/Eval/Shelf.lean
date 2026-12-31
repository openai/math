module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowFlash

/-!
# Shelves for sampling near identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve ED TimeGroup _root_.MeasureTheory Filter
open scoped NNReal _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [GalCompact K] [BorelSpace K] [SecondCountableTopology K]
  {q : LieQuotient K} {w : ℝ}

/-- Wide enough to pick `w/n` mass from it, but not much more. -/
structure Shelf (K : Type) [TopologicalSpace K] [MeasurableSpace K] where
  f : Profile K
  n : ℕ

def Shelf.t (a : Shelf K) (w : ℝ) := w / a.n

/-- A filter capturing `∀` small narrow flashes, scaled sufficiently thin. -/
structure Thins (q : LieQuotient K) (w : ℝ) (L : Filter (Shelf K)) : Prop where
  n : Tendsto Shelf.n L atTop
  mass : ∀ᶠ a in L, a.f.mass = a.t w * (1 + a.t w)
  gentle : ∀ᶠ a in L, GentleAt q a.f
  narrow : ∀ᶠ a in L, Narrow a.f
  from_flash {U} (h : U ∈ 𝓝 (1 : TimeGroup q.G)) (p : Profile K → Prop) :
    (∀ g, GentleAt q g → 0 < g.mass → Function.support (drop q g) ⊆ U →
      ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, p (c • g)) →
    ∀ᶠ a in L, p a.f

lemma season [HaveEdgeGeometry] (q : LieQuotient K) (hw : 0 < w) :
    ∃ L, L.NeBot ∧ Thins q w L := by
  let I := ↥(𝓝 (1 : TimeGroup q.G)).sets
  choose g hg hn hp hs using fun i : I => tinyG i.property
  let t := fun n : ℕ => w/n
  let c := fun i n => (t n * (1+t n) / (g i).mass).toNNReal
  let a (i n) : Shelf K := ⟨c i n • g i,n⟩
  let L := atBot.bind fun i => atTop.map (a i)
  have ev {p : Shelf K → Prop} (h : ∀ i, ∀ᶠ n in atTop, p (a i n)) :
      ∀ᶠ s in L, p s := eventually_bind.mpr (.of_forall fun i => eventually_map.mpr (h i))
  refine ⟨L,?_,?_,?_,?_,?_,?_⟩
  · have : Nonempty I := ⟨⟨_,univ_mem⟩⟩
    have : IsCodirectedOrder I :=
      ⟨fun i j => ⟨⟨_,inter_mem i.2 j.2⟩, Set.inter_subset_left,Set.inter_subset_right⟩⟩
    refine ⟨fun h => ?_⟩
    obtain ⟨i,hi⟩ := (eventually_bind.mp (show ∀ᶠ _ in L, False by rw [h]; simp)).exists
    exact (eventually_map.mp hi).exists.choose_spec
  · exact tendsto_atTop.mpr (fun b => ev fun _ => eventually_ge_atTop b)
  · refine ev fun i => .of_forall fun n => ?_
    have := hp i
    change (c i n • g i).mass = t n * _
    rw [Profile.mass_smul, Real.coe_toNNReal _ (by unfold t; positivity),
      div_mul_cancel₀ _ this.ne']
    rfl
  · exact ev fun i => .of_forall fun n => (hg i).smul _
  · exact ev fun i => .of_forall fun n => (hn i).smul _
  · intro U hU p step
    refine eventually_bind.mpr <| (eventually_le_atBot (⟨U,hU⟩:I)).mono fun i hi => ?_
    have tc : Tendsto (c i) atTop (𝓝[>] 0) := by
      have tt : Tendsto t atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat w
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have h : Continuous Real.toNNReal := by fun_prop
        simpa [Function.comp_def] using
          (h.tendsto _).comp ((tt.mul (tt.const_add 1)).div_const (g i).mass)
      · filter_upwards [eventually_gt_atTop 0] with n hn'
        have := hp i
        change 0 < (t n * _ / _).toNNReal
        unfold t
        positivity
    exact eventually_map.mpr (tc.eventually (step _ (hg i) (hp i) ((hs i).trans hi)))

namespace Thins

variable {L : Filter (Shelf K)} (h : Thins q w L)
include h

omit [SecondCountableTopology K] in
lemma t : Tendsto (fun a => a.t w) L (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat w).comp h.n

omit [SecondCountableTopology K] in
lemma tiny (hw : 0 < w) :
    ∀ᶠ a in L, 0 < a.t w ∧ a.t w < a.f.mass := by
  filter_upwards [h.mass,h.n.eventually (eventually_gt_atTop 0)] with a e n
  have ht : 0 < a.t w := div_pos hw (by exact_mod_cast n)
  rw [e]
  exact ⟨ht, lt_mul_of_one_lt_right ht (lt_add_of_pos_right _ ht)⟩

omit [SecondCountableTopology K] in
lemma ratio (hw : 0 < w) : Tendsto (fun a => a.f.mass / a.t w) L (𝓝 1) := by
  rw [← add_zero (1 : ℝ)]
  refine (h.t.const_add 1).congr' ?_
  filter_upwards [h.mass,h.tiny hw] with a e ha
  rw [e,mul_div_cancel_left₀ _ ha.1.ne']

variable (R : Rates K)

omit [SecondCountableTopology K] in
lemma rated {r : ℝ} (hr : 0 < r) : ∀ᶠ a in L, R.RatedAt q a.f r := by
  refine h.from_flash univ_mem (R.RatedAt q · r) fun g hg _ _ => ?_
  obtain ⟨u,hu⟩ := hg.exists_ratedAt R
  have t : Tendsto (fun c : ℝ≥0 => c * u) (𝓝 0) (𝓝 0) := by
    simpa using (NNReal.continuous_coe.tendsto 0).mul_const u
  exact eventually_nhdsWithin_of_eventually_nhds ((t.eventually (gt_mem_nhds hr)).mono
    fun c hc => (hu.smul c).increase hc.le)

lemma energy [Stabilizers K] [HasContact K] [R.Valid] :
    Tendsto (fun a => R.energy a.f / a.f.mass) L (𝓝 0) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun U hU =>
    h.from_flash univ_mem (fun f => R.energy f / f.mass ∈ U) fun g hg _ _ => ?_
  have t : Tendsto (fun c : ℝ≥0 => c * (R.energy g / g.mass)) (𝓝 0) (𝓝 0) := by
    simpa using (NNReal.continuous_coe.tendsto 0).mul_const (R.energy g / g.mass)
  have p : ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, 0 < (c : ℝ) := self_mem_nhdsWithin
  filter_upwards [(t.mono_left nhdsWithin_le_nhds).eventually hU,p] with c hc e
  rwa [R.energy_smul hg.gentle,Profile.mass_smul,sq,mul_assoc,mul_div_mul_left _ _ e.ne',
    mul_div_assoc]

lemma support {U : Set (TimeGroup q.G)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ a in L, ∀ x, 0 < a.f x → TimeGroup.map q.proj x ∈ U := by
  refine h.from_flash hU (fun f => ∀ x, 0 < f x → TimeGroup.map q.proj x ∈ U) fun g hg _ hs => ?_
  refine .of_forall fun c x hx => hs ?_
  rw [Function.mem_support,hg.onLevel.drop_apply]
  exact right_ne_zero_of_mul hx.ne'

lemma average (hw : 0 < w) {φ : TimeGroup K → ℝ} {ψ : TimeGroup q.G → ℝ}
    (co : Continuous φ) (co' : Continuous ψ)
    (eq : ∀ x, ψ (TimeGroup.map q.proj x) = φ x) :
    Tendsto (fun a => (∫ x, a.f x * φ x ∂kappa K) / a.f.mass) L (𝓝 (ψ 1)) := by
  suffices s : ∀ u v, u < ψ 1 → ψ 1 < v →
      ∀ᶠ a in L, (∫ x, a.f x * φ x ∂kappa K) / a.f.mass ∈ Set.Icc u v from
    tendsto_order_unbounded (exists_gt _) (exists_lt _) fun l r hl hr =>
      let ⟨u,h₁,h₂⟩ := exists_between hl
      let ⟨v,h₃,h₄⟩ := exists_between hr
      (s u v h₂ h₃).mono fun _ hx => ⟨h₁.trans_le hx.1, hx.2.trans_lt h₄⟩
  intro u v hu hv
  filter_upwards [h.support ((co'.tendsto _ (Icc_mem_nhds hu hv))), h.gentle, h.tiny hw]
    with a ha hg ht
  have i : Integrable (fun x => a.f x * φ x) (kappa K) :=
    (hg.continuous.mul co).integrable_of_hasCompactSupport (a.f.hasCompactSupport.mul_right)
  have hp := ht.1.trans ht.2
  have b (x) : a.f x * φ x ∈ Set.Icc (a.f x * u) (a.f x * v) := by
    rcases (a.f.nonneg_apply x).eq_or_lt with ex|ex
    · simp [← ex]
    rw [← eq]
    exact ⟨mul_le_mul_of_nonneg_left (ha x ex).1 ex.le,
      mul_le_mul_of_nonneg_left (ha x ex).2 ex.le⟩
  rw [Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp, mul_comm u, mul_comm v,
    Profile.mass, ← integral_mul_const, ← integral_mul_const]
  exact ⟨integral_mono (a.f.integrable.mul_const _) i (fun x => (b x).1),
    integral_mono i (a.f.integrable.mul_const _) (fun x => (b x).2)⟩

lemma moment (hw : 0 < w) :
    Tendsto (fun a => a.f.moment / a.f.mass) L (𝓝 1) := by
  rw [← scale_one (G:=q.G)]
  refine (h.average hw continuous_scale continuous_scale (fun _ => rfl)).congr'
    (.of_forall fun a => ?_)
  simp only [Profile.moment, scale]
  simp_rw [mul_comm (a.f _)]

lemma area [Stabilizers K] [HasContact K] [R.Valid]
    (hw : 0 < w) (x y : ℝ) :
    Tendsto (fun a => R.area a.f x y / a.f.mass) L (𝓝 (x + y)) := by
  have mass0 : Tendsto (fun a => a.f.mass) L (𝓝 0) := by
    simpa using (h.t.mul (h.t.const_add 1)).congr' (h.mass.mono fun _ e => e.symm)
  have m := h.moment hw
  have cost := ((m.const_mul x).add_const y).add ((h.energy R).sub (mass0.mul m))
  simp only [mul_one, sub_zero, add_zero] at cost
  refine cost.congr' ?_
  filter_upwards [h.tiny hw] with a ht
  have := (ht.1.trans ht.2).ne'
  unfold Rates.area
  field_simp

variable {d : Type} [Fintype d] {χ : Chime K d}

lemma charge (hw : 0 < w) (hc : χ.Sound) (hd : (χ.push q).Sound)
    (he : χ.Lesser q) (r : d → ℂ) :
    Tendsto (fun a => χ.charge a.f r (-r) / a.f.mass) L (𝓝 0) := by
  have e : (χ.push q).pair r (-r) 1 = 0 := by
    simp [Chime.pair, Chime.wt, Chime.cross]
    ring
  rw [← e]
  exact h.average hw (hc.continuous_pair _ _) (hd.continuous_pair _ _) (he.push_pair _ _)

omit [SecondCountableTopology K] in
lemma budget (hw : 0 < w) {fee : Shelf K → ℝ} {price bound : ℝ}
    (ht : Tendsto (fun a => fee a / a.f.mass) L (𝓝 price))
    (le : price < bound) :
    ∀ᶠ a in L, fee a ≤ bound * a.t w := by
  have t := ht.mul (h.ratio hw)
  rw [mul_one] at t
  filter_upwards [h.tiny hw,t.eventually (gt_mem_nhds le)] with a ha hb
  apply (div_le_iff₀ ha.1).mp
  simpa only [← mul_div_assoc,div_mul_cancel₀ _ (ha.1.trans ha.2).ne'] using hb.le

lemma affordable [Stabilizers K] [HasContact K] [R.Valid]
    (hw : 0 < w) (hc : χ.Sound) (hd : (χ.push q).Sound)
    (he : χ.Lesser q) (r : d → ℂ) {α ε} (hα : α < ε) (y : ℝ) :
    ∀ᶠ a in L, R.area a.f α y + 2 * χ.charge a.f r (-r) ≤ (y + ε) * a.t w := by
  apply h.budget hw (price:=α+y+(2:ℝ)*0) _ (by linarith)
  simp only [add_div, mul_div_assoc]
  exact (h.area R hw α y).add ((h.charge hw hc hd he r).const_mul 2)

end Thins

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
