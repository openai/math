module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Stretched
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Lattice


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open Filter Topology

variable {P : Probe.{u}} [P.Saturated]

variable {U : P.C} {ι : Type*} {l : Filter ι}

section

variable {𝕜 : Type} [RCLike 𝕜] {X Y : Ban 𝕜 P}
  {F : ι → (X ⟶ Y)} {f : X ⟶ Y} {B : Y.obj.Part}

/-- Closed conditions on the output are preserved in an operator-cost
limit. We need no pointwise local-convergence assumption here. -/
theorem mem_of_tendsto [l.NeBot] (lim : Tendsto F l (𝓝 f))
    (closed : Y.gauge.Closed B) (x : X.obj U)
    (mem : ∀ᶠ i in l, B ((F i).hom x)) : B (f.hom x) := by
  refine Part.of_loc B ((X.gauge.loc x).mono ?_)
  rintro V g ⟨r, hr, hx⟩
  refine closed ((Y.gauge.cl_apply ..).mpr fun s hs ↦ Part.mem_iff_cost.mpr fun {W} g' ↦ ?_)
  apply nonpos_iff_eq_zero.mp
  refine ge_of_tendsto (tendsto_iff_ocost.mp lim (Real.log (s/r))) ?_
  filter_upwards [mem] with i hi
  have bound := Ban.cost_le_ocost_scaled (F i - f) (Real.log (s/r)) hr
    ((X.ball r).res g' hx)
  rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hr.ne'] at bound
  refine le_trans (cost_mono ?_) bound
  intro Z h hh
  have hi' := B.res h (B.res g' (B.res g hi))
  simpa using Part.mem_add hi' (Y.gauge.neg_mem hh)

end

namespace Lat

theorem closed_L (X : Lat P) : X.arch.gauge.Closed X.L := by
  -- via IsForm.image_closed
  exact X.closed_lat

variable {X Y : Lat P}

theorem integral_of_arch_limit [l.NeBot] {F : ι → (X ⟶ Y)} {f : X ⟶ Y}
    (lim : Tendsto (fun i ↦ (F i).arch) l (𝓝 f.arch))
    (h : ∀ᶠ i in l, (F i).Integral) : f.Integral := by
  refine f.integral_iff_le.mpr fun _ x hx ↦ mem_of_tendsto lim Y.closed_L x ?_
  exact h.mono fun i hi ↦ hi.maps hx

/-- Intersection argument: the cost of imposing integrality of a
countable sum on a lattice input is bounded by the sum of costs.
Requires only cost-topology convergence in the archimedean part. -/
theorem D_limit_le [Countable ι] {F : ι → (X.arch ⟶ Y.arch)} {f : X.arch ⟶ Y.arch}
    {k : Filter (Finset ι)} [k.NeBot]
    (lim : Tendsto (fun s ↦ ∑ i ∈ s, F i) k (𝓝 f)) :
    D X Y f ≤ ∑' i, D X Y (F i) := by
  refine (h_anti_right _ ?_).trans (h_iInf_le _ (fun i ↦ Y.L.preimage (F i).hom))
  intro U x hx
  simp at hx
  apply mem_of_tendsto lim Y.closed_L x
  refine Eventually.of_forall fun s ↦ ?_
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Ban.add_hom, RAb.add_apply]
    exact L_add (hx i) ih

theorem D_seq_tail_le {F : ℕ → (X.arch ⟶ Y.arch)} {f : X.arch ⟶ Y.arch}
    (lim : Tendsto F atTop (𝓝 f)) (N : ℕ) :
    D X Y (f - F N) ≤ ∑' j, D X Y (F (N+j+1) - F (N+j)) := by
  refine D_limit_le (k := map Finset.range atTop) ?_
  rw [tendsto_map'_iff]
  have e (n : ℕ) : ∑ j ∈ Finset.range n, (F (N+j+1) - F (N+j)) = F (N+n) - F N := by
    simp only [Nat.add_assoc]
    exact Finset.sum_range_sub (fun j ↦ F (N+j)) n
  simp only [Function.comp_def, e]
  have h : Tendsto (N + ·) atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left ..) tendsto_id
  exact (lim.comp h).sub_const _

omit [P.Saturated] in
theorem D_nsmul (n : ℕ) (f : X.arch ⟶ Y.arch) : D X Y (n • f) ≤ D X Y f := by
  refine h_anti_right _ ?_
  intro U x hx
  simpa using L_nsmul n (show Y.L (f.hom x) from hx)

omit [P.Saturated] in
theorem D_nsmul_triangle (n : ℕ) (f g : X.arch ⟶ Y.arch) :
    D X Y (n • f) ≤ D X Y (n • g) + D X Y (f - g) := by
  conv_lhs => rw [show f = g + (f - g) by abel, smul_add]
  exact (D_add ..).trans (add_le_add le_rfl (D_nsmul ..))

/-- Convenient criterion for rationality in a limit: a positive
multiple with arbitrarily small denominator exists. This gives an
a priori bound on `D`, and zero cost for imposing rationality. -/
theorem rational_of_small_mul (f : X.arch ⟶ Y.arch)
    (h : ∀ᶠ t in atTop, ∃ m : ℕ, 0 < m ∧ D X Y (m • f) ≤ err t) :
    Rational X Y f where
  ne_top := by
    obtain ⟨t, m, hm, hD⟩ := h.exists
    exact ((D_div_left X Y f m hm).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hD.trans_lt (err_lt_top _), ENNReal.ofReal_lt_top⟩)).ne
  maps := by
    rw [← h_eq_zero, ← nonpos_iff_eq_zero]
    refine ge_of_tendsto tendsto_err (h.mono ?_)
    rintro t ⟨m, hm, hD⟩
    refine (h_anti_right _ ?_).trans hD
    intro U x hx
    apply QL_of_nsmul hm
    apply Y.L_le_QL
    simpa using hx

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type*} {u : I → ℝ} {v : J → ℝ}
  {X Y : I → Lat P} {X' Y' : J → Lat P}

theorem exists_denomTame {f : ∀ i, (X i).arch ⟶ (Y i).arch}
    (h : ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (Q t) ∧
        ∀ i, |u i| ≤ t → D (X i) (Y i) (m • f i) ≤ err t) :
    ∃ g : ∀ i, X i ⟶ Y i, DenomTame u g ∧ ∀ i, (g i).arch = f i := by
  have r i : Rational (X i) (Y i) (f i) := by
    obtain ⟨Q, hQ⟩ := h
    apply rational_of_small_mul
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop |u i|] with t ht hi
    obtain ⟨m, hm, _, hD⟩ := hQ t ht
    exact ⟨m, hm, hD i hi⟩
  refine ⟨fun i ↦ ⟨f i, r i⟩, ?_, fun _ ↦ rfl⟩
  exact h

/-- Transfer denominator tameness by a polynomial change of cutoff. -/
theorem DenomTame.transfer {F : ∀ j, X' j ⟶ Y' j}
    (hf : DenomTame v F) {f : ∀ i, (X i).arch ⟶ (Y i).arch}
    (Q : Growth)
    (h : ∀ t : ℝ, 1 ≤ t → ∀ m : ℕ, 0 < m →
      (∀ j, |v j| ≤ Q t → (m • F j).denom ≤ err t) →
        ∀ i, |u i| ≤ t → D (X i) (Y i) (m • f i) ≤ err t + err t) :
    ∃ g : ∀ i, X i ⟶ Y i, DenomTame u g ∧ ∀ i, (g i).arch = f i := by
  apply exists_denomTame
  obtain ⟨R, hR⟩ := hf
  let S := (Growth.id + Q).comp (Growth.id + 1)
  refine ⟨R.comp S, fun t ht ↦ ?_⟩
  have ht' : 1 ≤ t + 1 := by linarith
  have htQ : 0 ≤ Q (t+1) := Q.nonneg _
  have eq : S t = t + 1 + Q (t+1) := by simp [S, ht.trans' zero_le_one, ht'.trans' zero_le_one]
  obtain ⟨m, hm, hm', hF⟩ := hR (S t) (by linarith)
  have hh := h (t+1) ht' m hm (fun j hj ↦
    (hF j (by linarith)).trans (err_anti (by linarith)))
  exact ⟨m, hm, hm', fun i hi ↦ (hh i (by linarith)).trans (add_err_le t)⟩

theorem DenomTame.transfer' {F : ∀ j, X' j ⟶ Y' j}
    (hf : DenomTame v F) {f : ∀ i, X i ⟶ Y i}
    (Q : Growth)
    (h : ∀ t : ℝ, 1 ≤ t → ∀ m : ℕ, 0 < m →
      (∀ j, |v j| ≤ Q t → (m • F j).denom ≤ err t) →
        ∀ i, |u i| ≤ t → (m • f i).denom ≤ err t + err t) :
    DenomTame u f := by
  obtain ⟨g, hg, e⟩ := hf.transfer (f := fun i ↦ (f i).arch) Q h
  exact hg.congr (fun i ↦ hom_ext (e i))

theorem DenomTame.approx {F : ∀ i, ℕ → (X i ⟶ Y i)}
    (hf : DenomTame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2))
    {f : ∀ i, (X i).arch ⟶ (Y i).arch}
    (Q : Growth)
    (h : ∀ t : ℝ, 1 ≤ t → ∀ i, |u i| ≤ t → ∃ n : ℕ, (n : ℝ) ≤ Q t ∧
      D (X i) (Y i) (f i - (F i n).arch) ≤ err t) :
    ∃ g : ∀ i, X i ⟶ Y i, DenomTame u g ∧ ∀ i, (g i).arch = f i := by
  refine hf.transfer (Growth.id + Q) (fun t ht m _ hm i hi ↦ ?_)
  obtain ⟨n, hn, e⟩ := h t ht i hi
  have hh : abs (|u i| + (n : ℝ)) ≤ (Growth.id + Q) t := by
    rw [abs_of_nonneg (by positivity), Growth.add_apply, Growth.id_apply]
    exact add_le_add (le_max_of_le_right hi) hn
  exact (D_nsmul_triangle m _ _).trans (add_le_add (hm (i,n) hh) e)

end Lat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

private theorem stretched_aux {I : Type*} {u v r : I → ℝ} {f : I → ℝ≥0∞}
    (hr : Stretched u v (fun i ↦ ENNReal.ofReal (r i))) (Q : Growth)
    (h : ∀ t : ℝ, 1 ≤ t → ∀ i, |u i| + |v i| ≤ t →
      f i ≤ Lat.err t + ENNReal.ofReal (r i * Q t)) :
    Stretched u v f := by
  let a (i : I) := |u i| + |v i| + 1
  have ha : Poly (fun i ↦ |u i| + |v i|) a :=
    (Poly.refl _).add (Poly.const _ 1)
  refine ((Stretched.exp u v).add (hr.mul_poly (ha.growth Q))).of_le (fun i ↦ ?_)
  rw [← ENNReal.ofReal_mul' (Q.nonneg _)]
  have h1 : 1 ≤ a i := le_add_of_nonneg_left (by positivity)
  have h2 : |u i| + |v i| ≤ a i := le_add_of_nonneg_right zero_le_one
  have h3 : v i ≤ a i :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans h2)
  exact (h _ h1 i h2).trans (add_le_add (Lat.err_anti h3) le_rfl)

section

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
  {X Y : ∀ i, C i} {f : ∀ i, X i ⟶ Y i} {u v w : I → ℝ}

theorem Weight.stretched_cost (hf : Weight (fun i ↦ |u i| + |v i|) w f)
    {r : I → ℝ} (shrink : ∀ i, CostShrink (f i) (r i))
    (low : Stretched u v (fun i ↦ ENNReal.ofReal (r i))) :
    Stretched u v (fun i ↦ ocost (f i) (w i)) := by
  obtain ⟨Q, hQ⟩ := weight_iff.mp hf
  refine stretched_aux low (Q.comp (Growth.id + Growth.id) + 1) (fun t ht i hi ↦ ?_)
  rw [Growth.add_apply, Growth.comp_apply, Growth.add_apply, Growth.id_apply,
    max_eq_right (zero_le_one.trans ht), Growth.one_apply]
  have h := (shrink i).shrink (w i + Q (t+t)) (Q (t+t))
  rw [add_sub_cancel_right, abs_of_nonneg (Q.nonneg _)] at h
  exact h.trans (add_le_add ((ocost_mono _ (by
    rw [abs_of_nonneg (by positivity : 0 ≤ |u i| + |v i|)]
    gcongr)).trans (hQ i t ht)) le_rfl)

theorem Weight.unpad_of_stretched (hf : Weight (fun i ↦ |u i| + |v i|) w f)
    (small : Stretched u (fun i ↦ |v i|) (fun i ↦ ocost (f i) (w i))) :
    Weight u w f := by
  obtain ⟨Q, hQ⟩ := weight_iff.mp hf
  obtain ⟨R, hR⟩ := small
  refine weight_iff.mpr ⟨Q.comp (Growth.id + R), fun i t ht ↦ ?_⟩
  rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply,
      max_eq_right (show 0 ≤ |u i| + t by positivity)]
  rcases le_total (|v i|) (R (|u i| + t)) with hi|hi
  · refine (ocost_mono _ ?_).trans (hQ i _ ht)
    rw [abs_of_nonneg (by positivity : 0 ≤ |u i| + |v i|)]
    exact add_le_add le_rfl (Q.mono (by linarith))
  · have tt : t ≤ |u i| + t := le_add_of_nonneg_left (abs_nonneg _)
    exact (ocost_mono _ (le_add_of_nonneg_right (Q.nonneg _))).trans
      ((hR i _ (ht.trans tt) (by linarith) hi).trans (Lat.err_anti tt))

theorem Weight.unpad_stretched_rank (hf : Weight (fun i ↦ |u i| + |v i|) w f)
    {r : I → ℝ} (shrink : ∀ i, CostShrink (f i) (r i))
    (low : Stretched u (fun i ↦ |v i|) (fun i ↦ ENNReal.ofReal (r i))) :
    Weight u w f := by
  refine hf.unpad_of_stretched (Weight.stretched_cost ?_ shrink low)
  simpa

end

namespace Lat

variable {I : Type*} {X Y : I → Lat P} {u v : I → ℝ} {f : ∀ i, X i ⟶ Y i}

theorem DenomTame.stretched (hf : DenomTame (fun i ↦ |u i| + |v i|) f)
    (low : Stretched u v (fun i ↦ ENNReal.ofReal (f i).rank)) :
    Stretched u v (fun i ↦ (f i).denom) := by
  obtain ⟨Q, hQ⟩ := hf.bound
  refine stretched_aux low Q (fun t ht i hi ↦ hQ t ht i ?_)
  rwa [abs_of_nonneg (by positivity)]

theorem Tame.stretched_ocost (hf : Tame (fun i ↦ |u i| + |v i|) f)
    (low : Stretched u v (fun i ↦ ENNReal.ofReal (f i).rank))
    {a : I → ℝ} (ha : Poly (fun i ↦ |u i| + |v i|) a) :
    Stretched u v (fun i ↦ ocost (f i).arch (a i)) :=
  Weight.stretched_cost (hf.weight.of_le_add ha.neg (by simp))
    (fun i ↦ (f i).costRank.toCostShrink) low

theorem DenomTame.unpad_of_stretched (hf : DenomTame (fun i ↦ |u i| + |v i|) f)
    (small : Stretched u (fun i ↦ |v i|) (fun i ↦ (f i).denom)) :
    DenomTame u f := by
  obtain ⟨R, hR⟩ := small
  refine hf.transfer' (Growth.id + R) (fun t ht m _ hm i hi ↦ ?_)
  apply le_trans _ le_self_add
  rcases le_total (|v i|) (R t) with h|h
  · apply hm
    rw [abs_of_nonneg (by positivity), Growth.add_apply, Growth.id_apply]
    exact add_le_add (le_max_of_le_right hi) h
  · exact (denom_nsmul ..).trans (hR i t ht hi h)

theorem DenomTame.unpad_stretched_rank (hf : DenomTame (fun i ↦ |u i| + |v i|) f)
    (low : Stretched u (fun i ↦ |v i|) (fun i ↦ ENNReal.ofReal (f i).rank)) :
    DenomTame u f :=
  hf.unpad_of_stretched (DenomTame.stretched (by simpa) low)

theorem Tame.unpad_stretched_rank (hf : Tame (fun i ↦ |u i| + |v i|) f)
    (low : Stretched u (fun i ↦ |v i|) (fun i ↦ ENNReal.ofReal (f i).rank)) :
    Tame u f :=
  ⟨hf.weight.unpad_stretched_rank (fun i ↦ (f i).costRank.toCostShrink) low,
   hf.denom.unpad_stretched_rank low⟩

variable {F : ∀ i, ℕ → (X i ⟶ Y i)}

omit [P.Saturated] in
theorem DenomTame.seq_diff
    (hf : DenomTame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2)) :
    DenomTame (fun p : I × ℕ ↦ |u p.1| + p.2)
      (fun p ↦ F p.1 (p.2 + 1) - F p.1 p.2) := by
  refine DenomTame.sub ((hf.reindex (fun p : I × ℕ ↦ (p.1, p.2+1))).mono ?_) hf
  simpa [← add_assoc] using
    (Poly.refl (fun p : I × ℕ ↦ |u p.1| + p.2)).add (Poly.const _ 1)

theorem DenomTame.stretched_tail
    (hf : DenomTame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2))
    (low : StretchedSeq u
      (fun p ↦ ENNReal.ofReal (F p.1 (p.2 + 1) - F p.1 p.2).rank))
    {f : ∀ i, (X i).arch ⟶ (Y i).arch}
    (lim : ∀ i, Tendsto (fun n ↦ (F i n).arch) atTop (𝓝 (f i))) :
    StretchedSeq u (fun p ↦ D (X p.1) (Y p.1) (f p.1 - (F p.1 p.2).arch)) := by
  have h : StretchedSeq u (fun p ↦ (F p.1 (p.2 + 1) - F p.1 p.2).denom) :=
    DenomTame.stretched (by simpa only [Nat.abs_cast] using hf.seq_diff) low
  exact h.tail.of_le (fun p ↦ D_seq_tail_le (lim p.1) _)

/-- Denominator tameness of limits with rapidly decaying increments.
No control hypothesis on the lattices. Assumes convergence in the
archimedean cost topology. Also establishes rationality of the limit. -/
theorem DenomTame.exists_limit
    (hf : DenomTame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2))
    (low : StretchedSeq u
      (fun p ↦ ENNReal.ofReal (F p.1 (p.2 + 1) - F p.1 p.2).rank))
    {f : ∀ i, (X i).arch ⟶ (Y i).arch}
    (lim : ∀ i, Tendsto (fun n ↦ (F i n).arch) atTop (𝓝 (f i))) :
    ∃ g : ∀ i, X i ⟶ Y i, DenomTame u g ∧ ∀ i, (g i).arch = f i := by
  obtain ⟨Q, hQ⟩ := hf.stretched_tail low lim
  refine hf.approx (Q+1) fun t ht i hi ↦
    ⟨⌈Q t⌉₊, ?_, hQ (i, ⌈Q t⌉₊) t ht hi (Nat.le_ceil _)⟩
  rw [Growth.add_apply, Growth.one_apply]
  exact (Nat.ceil_lt_add_one (Q.nonneg _)).le

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
