module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bornology.BoundedOperation

/-!
# Affine return maps

Suppose a closed unbounded subset of the real line admits eventual translations
by every amount in some nonempty open interval. Then it contains a half-line.
The same holds when the set of admissible slopes has nonempty interior.

Baire category gives a subinterval with a uniform threshold for the eventual
containments. For dilations we use the logarithm to reduce to additive steps.
-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology Bornology

namespace OAI.Analysis.AffineReturn

/-- The real numbers satisfying `P` have nonempty interior. -/
def HasInterior (P : ℝ → Prop) : Prop := ∃ a, ∀ᶠ x in 𝓝 a, P x

variable {P Q : ℝ → Prop} {S T U : Set ℝ} {a b c d : ℝ}

lemma HasInterior.mono (h : HasInterior P) (hq : ∀ x, P x → Q x) : HasInterior Q := by
  obtain ⟨x, h⟩ := h
  exact ⟨x, h.mono hq⟩

lemma HasInterior.exists (h : HasInterior P) : ∃ x, P x := by
  obtain ⟨x, h⟩ := h
  exact h.exists

lemma HasInterior.scale (h : HasInterior P) (ha : a ≠ 0) (hq : ∀ x, P x → Q (a * x)) :
    HasInterior Q := by
  obtain ⟨x, h⟩ := h
  have ht : Tendsto (fun y => y / a) (𝓝 (a * x)) (𝓝 x) := by
    simpa [ha] using (tendsto_id (x := 𝓝 (a * x))).div_const a
  refine ⟨a * x, (ht.eventually h).mono fun y hy => ?_⟩
  simpa [show a * (y / a) = y by field_simp] using hq _ hy

lemma HasInterior.interval (h : HasInterior P) : ∃ l r, l < r ∧ ∀ x ∈ Ioo l r, P x := by
  obtain ⟨x, h⟩ := h
  obtain ⟨⟨l, r⟩, ⟨hl, hr⟩, hs⟩ := (nhds_basis_Ioo x).eventually_iff.mp h
  exact ⟨l, r, hl.trans hr, fun _ hx => hs hx⟩

lemma HasInterior.rational (h : HasInterior P) : ∃ b : ℚ, P b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Rat.denseRange_cast.inter_nhds_nonempty hx
  exact ⟨q, hq⟩

lemma HasInterior.baire {ι : Type*} [Countable ι] {V : ι → Set ℝ}
    (h : HasInterior fun x => ∃ i, x ∈ V i) (hc : ∀ i, IsClosed (V i)) :
    ∃ i, HasInterior fun x => x ∈ V i := by
  by_contra hn
  have hd (i) : Dense (V i)ᶜ :=
    fun x => mem_closure_iff_frequently.mpr (not_eventually.mp (fun he => hn ⟨i, x, he⟩))
  obtain ⟨x, h⟩ := h
  have hV := dense_iInter_of_isOpen (fun i => (hc i).isOpen_compl) hd
  obtain ⟨y, hy, i, hi⟩ := hV.inter_nhds_nonempty h
  exact mem_iInter.mp hy i hi

theorem tendsto_cobounded (ha : a ≠ 0) (b : ℝ) :
    Tendsto (fun x => a * x + b) (cobounded ℝ) (cobounded ℝ) := by
  apply (tendsto_add_const_cobounded b).comp
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_mul]
  exact tendsto_norm_cobounded_atTop.const_mul_atTop (norm_pos_iff.mpr ha)

/-- For all sufficiently large `|x|`, if `x ∈ S` then `a * x + b ∈ T`. -/
def EventuallyMapsTo (S T : Set ℝ) (a b : ℝ) : Prop :=
  ∀ᶠ x in cobounded ℝ, x ∈ S → a * x + b ∈ T

/-- `a` is nonzero and the intercepts giving eventual containment have nonempty interior. -/
def AdmitsSlope (S T : Set ℝ) (a : ℝ) : Prop :=
  a ≠ 0 ∧ HasInterior (EventuallyMapsTo S T a)

lemma AdmitsSlope.trans (h : AdmitsSlope S T a) (k : AdmitsSlope T U c) :
    AdmitsSlope S U (a * c) := by
  obtain ⟨b, hb⟩ := h.2.exists
  obtain ⟨d, hd⟩ := k.2
  have ht : Tendsto (fun y => y - c * b) (𝓝 (c * b + d)) (𝓝 d) := by
    simpa using (tendsto_id (x := 𝓝 (c * b + d))).sub (tendsto_const_nhds (x := c * b))
  refine ⟨mul_ne_zero h.1 k.1, c * b + d, (ht.eventually hd).mono fun y hy => ?_⟩
  filter_upwards [hb, (tendsto_cobounded h.1 b).eventually hy] with x hx hx' hs
  rw [show a * c * x + y = c * (a * x + b) + (y - c * b) by ring]
  exact hx' (hx hs)

private lemma fill_pos (hb : 0 < b) (hab : a < b)
    (hf : ∃ᶠ x in atTop, P x) (r : ℝ)
    (hp : ∀ x ≥ r, P x → ∀ d ∈ Ioo a b, 0 < d → P (x + d)) :
    ∀ᶠ x in atTop, P x := by
  obtain ⟨x, hx, hpx⟩ := frequently_atTop.mp hf r
  obtain ⟨m, hm, hm'⟩ := exists_between (max_lt hab hb)
  obtain ⟨ham, hm⟩ := max_lt_iff.mp hm
  obtain ⟨k, hk⟩ := exists_nat_gt (m / (b - m))
  have hkp : 0 < (k : ℝ) := (div_pos hm (sub_pos.mpr hm')).trans hk
  filter_upwards [eventually_ge_atTop (x + k * m)] with y hy
  let n := ⌊(y - x) / m⌋₊
  have hkv : k ≤ (y - x) / m := (le_div_iff₀ hm).mpr (by linarith)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_floor hkv
  have hn : 0 < (n : ℝ) := hkp.trans_le hkn
  have hmle : m ≤ (y - x) / n := by
    rw [le_div_iff₀ hn, mul_comm, ← le_div_iff₀ hm]
    exact Nat.floor_le (hkp.le.trans hkv)
  have hmub : (y - x) / n < b := by
    rw [div_lt_iff₀ hn]
    have hlt : y - x < (n + 1:ℝ) * m := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
    linarith [(div_lt_iff₀ (sub_pos.mpr hm')).mp (hk.trans_le hkn)]
  let d := (y - x) / n
  have hd : 0 < d := hm.trans_le hmle
  have hi (i : ℕ) : P (x + i * d) := by
    induction i with
    | zero => simpa using hpx
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact hp _ (hx.trans (le_add_of_nonneg_right (by positivity))) ih _
        ⟨ham.trans_le hmle, hmub⟩ hd
  have e : x + n * d = y := by unfold d; field_simp; ring
  exact e ▸ hi n

private lemma fill_add (hab : a < b) (hf : ∃ᶠ x in atTop, P x)
    (hp : ∀ᶠ x in atTop, P x → ∀ d ∈ Ioo a b, P (x + d)) :
    ∀ᶠ x in atTop, P x := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 hp
  rcases lt_or_ge 0 b with hb|hb
  · exact fill_pos hb hab hf r (fun x hx hpx d hd _ => hr x hx hpx d hd)
  by_contra hn
  refine hf (fill_pos (by linarith : 0 < -a) (neg_lt_neg hab)
    (not_eventually.mp hn) r ?_)
  intro x hx hpx d hd hd' h
  have := hr (x + d) (by linarith) h (-d) ⟨by linarith [hd.2], by linarith [hd.1]⟩
  exact hpx (by simpa using this)

private lemma fill_mul (hab : a < b) (ha : 0 < a) (hf : ∃ᶠ x in atTop, P x)
    (hp : ∀ᶠ x in atTop, P x → ∀ d ∈ Ioo a b, P (x * d)) :
    ∀ᶠ x in atTop, P x := by
  suffices h : ∀ᶠ y in atTop, P (Real.exp y) by
    filter_upwards [Real.tendsto_log_atTop.eventually h, eventually_gt_atTop 0] with x hx hx'
    rwa [Real.exp_log hx'] at hx
  have hf' : ∃ᶠ y in atTop, P (Real.exp y) :=
    Real.tendsto_log_atTop.frequently ((hf.and_eventually (eventually_gt_atTop 0)).mono
      fun x hx => by rw [Real.exp_log hx.2]; exact hx.1)
  apply fill_add (Real.log_lt_log ha hab) hf'
  filter_upwards [Real.tendsto_exp_atTop.eventually hp] with x hx hpx d hd
  rw [Real.exp_add]
  exact hx hpx _ ⟨(Real.log_lt_iff_lt_exp ha).mp hd.1,
    (Real.lt_log_iff_exp_lt (ha.trans hab)).mp hd.2⟩

private lemma closed_good {f : ℝ → ℝ → ℝ} (cf : ∀ x, Continuous (f x))
    (hs : IsClosed S) (n : ℕ) :
    IsClosed {a | ∀ x : ℝ, n ≤ x → x ∈ S → f x a ∈ S} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => hs.preimage (cf x)

private lemma EventuallyMapsTo.exists_threshold (h : EventuallyMapsTo S S a b) :
    ∃ n : ℕ, ∀ x : ℝ, n ≤ x → x ∈ S → a * x + b ∈ S := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h.filter_mono IsOrderBornology.atTop_le_cobounded)
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact ⟨n, fun _ hx => hr _ (hn.le.trans hx)⟩

theorem eventually_mem_atTop (hs : IsClosed S) (hf : ∃ᶠ x in atTop, x ∈ S)
    (h : AdmitsSlope S S 1 ∨ HasInterior (AdmitsSlope S S)) : ∀ᶠ x in atTop, x ∈ S := by
  rcases h with h | h
  · let V := fun n : ℕ => {b | ∀ x : ℝ, n ≤ x → x ∈ S → 1 * x + b ∈ S}
    obtain ⟨n, hn⟩ := HasInterior.baire (V := V)
      (h.2.mono fun _ => EventuallyMapsTo.exists_threshold)
      (fun n => closed_good (f := fun x b => 1 * x + b) (fun _ => by fun_prop) hs n)
    obtain ⟨l, r, hlr, hi⟩ := hn.interval
    apply fill_add hlr hf
    filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx hxs b hb
    simpa using hi b hb x hx hxs
  have ho : HasInterior fun a => 0 ≤ a ∧ AdmitsSlope S S a := by
    obtain ⟨c, hc⟩ := h
    have pc := hc.self_of_nhds
    have hpos : 0 < c * c := mul_self_pos.mpr pc.1
    have hp := ((continuous_const.mul continuous_id).continuousAt (x := c)).eventually
      (lt_mem_nhds hpos)
    refine HasInterior.scale (P := fun a => AdmitsSlope S S a ∧ 0 < c * a) ⟨c, hc.and hp⟩ pc.1
      fun _ ha => ⟨ha.2.le, pc.trans ha.1⟩
  let V := fun i : ℚ × ℕ => Ici (0:ℝ) ∩ {a | ∀ x : ℝ, i.2 ≤ x → x ∈ S → a * x + i.1 ∈ S}
  have hv (i) : IsClosed (V i) := isClosed_Ici.inter
    (closed_good (f := fun x a => a * x + i.1) (fun _ => by fun_prop) hs i.2)
  have he : HasInterior fun a => ∃ i, a ∈ V i := by
    apply ho.mono
    rintro a ⟨ha, hp⟩
    obtain ⟨b, hb⟩ := hp.2.rational
    obtain ⟨n, hn⟩ := EventuallyMapsTo.exists_threshold hb
    exact ⟨(b, n), ha, hn⟩
  obtain ⟨⟨b, n⟩, hi⟩ := he.baire hv
  obtain ⟨l, r, hlr, h⟩ := hi.interval
  obtain ⟨u, hu, hu'⟩ := exists_between hlr
  obtain ⟨s, hs, hs'⟩ := exists_between hu'
  obtain ⟨t, ht, ht'⟩ := exists_between hs'
  apply fill_mul ht ((h u ⟨hu, hu'⟩).1.trans_lt hs) hf
  have hd : ∀ᶠ x : ℝ in atTop, (b:ℝ) / x ∈ Ioo (t - r) (s - l) :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [eventually_ge_atTop (n : ℝ), eventually_gt_atTop 0, hd]
    with x hx hx' hb hxs d hd
  rw [show x * d = (d - b / x) * x + b by field_simp; ring]
  exact (h (d - b / x) ⟨by linarith [hd.1, hb.2], by linarith [hd.2, hb.1]⟩).2 x hx hxs

theorem contains_halfLine (hs : IsClosed S) (hf : ∃ᶠ x in cobounded ℝ, x ∈ S)
    (h : AdmitsSlope S S 1 ∨ HasInterior (AdmitsSlope S S)) :
    (∀ᶠ x in atTop, x ∈ S) ∨ ∀ᶠ x in atTop, -x ∈ S := by
  rw [IsOrderBornology.cobounded_eq, frequently_sup] at hf
  rcases hf with hf | hf
  · let S' := {x | -x ∈ S}
    have hn {a} (hp : AdmitsSlope S S a) : AdmitsSlope S' S' a := by
      refine ⟨hp.1, hp.2.scale (by norm_num : (-1:ℝ) ≠ 0) ?_⟩
      intro b hb
      filter_upwards [tendsto_neg_cobounded.eventually hb] with x hx hx'
      change -(a * x + -1 * b) ∈ S
      rw [show -(a * x + -1 * b) = a * -x + b by ring]
      exact hx hx'
    refine Or.inr (eventually_mem_atTop (S := S') (hs.preimage continuous_neg)
      (tendsto_neg_atBot_atTop.frequently ?_) (h.imp hn fun ho => ho.mono fun _ => hn))
    simpa [S'] using hf
  · exact .inl (eventually_mem_atTop hs hf h)

end OAI.Analysis.AffineReturn
