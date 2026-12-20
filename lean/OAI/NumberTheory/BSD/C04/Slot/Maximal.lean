module

public import OAI.NumberTheory.BSD.C04.Slot.Parts

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04

open Filter Topology
open scoped Classical

structure MaxTest {ι κ : Type*} [Fintype ι] (Loc : Type*)
    (target : ι → Box) (w : ℝ) (defic : Box → κ → ℝ) where
  rate : Loc → ℝ
  wt : Loc → ℝ
  Match : Loc → κ → ι → Prop
  compat {v c i j} : Match v c i → Match v c j → i ≠ j → (target i).Apart (target j)
  d : ℝ
  window (c : κ) (i : ι) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∃ t : Finset Loc,
      (∀ v ∈ t, Match v c i ∧ rate v ∈ Set.Icc (X+a) (X+b)) ∧
      (b-a)*d - ε ≤ ∑ v ∈ t, wt v
  pos : 0 < w
  mass : w < (∑ i, (target i).m) * d
  ρ : ℝ
  nn : 0 ≤ ρ
  h₀ : ℝ
  h₀_pos : 0 < h₀
  C₁ : ℝ
  C₂ : ℝ
  C₃ : ℝ
  K : ℝ
  bound (B : Box) (c : κ) (hb : B.h < h₀) : defic B c ≤ ρ * B.m
  estimate (B : Box) (c : κ) (hb : B.h < h₀) (s : Finset Loc) (j : Loc → ι)
      (hs : ∀ v ∈ s,
        Match v c (j v) ∧
        B.band.shift (-rate v) ≤ (target (j v)).band ∧
        B.h * rate v < w ∧
        B.h < (target (j v)).h) :
    (∑ v ∈ s, wt v * ((target (j v)).h - B.h) * B.band.lower) * defic B c +
      (w - C₁ * B.h) * B.band.lower * (ρ * B.m - defic B c) ≤
    ρ * B.M * (w + C₂ * B.h * Real.log (2 / B.band.ell) + C₃ * B.h) + K

namespace MaxTest

variable {ι κ Loc : Type*} [Fintype ι] {target : ι → Box} {w : ℝ} {defic : Box → κ → ℝ}
  (M : MaxTest Loc target w defic)

/-- Lower bound on weighted match contributions (before frequency factor). -/
private def gain (η h : ℝ) : ℝ :=
  ∑ i, (((target i).band.ell - η)*M.d - η) * ((target i).h - h)

private theorem gain_pos : w < M.gain 0 0 := by
  simpa only [gain, sub_zero, mul_comm (_ * M.d), ← mul_assoc, ← Finset.sum_mul, Box.m]
    using M.mass

private theorem tendsto_gain {Ω : Type*} {l : Filter Ω} {η h : Ω → ℝ} {y z : ℝ}
    (hη : Tendsto η l (𝓝 y)) (hh : Tendsto h l (𝓝 z)) :
    Tendsto (fun i => M.gain (η i) (h i)) l (𝓝 (M.gain y z)) :=
  tendsto_finsetSum _ fun _ _ =>
    (((tendsto_const_nhds.sub hη).mul tendsto_const_nhds).sub hη).mul (tendsto_const_nhds.sub hh)

private def low (h : ℝ) : ℝ := w - M.C₁ * h
private def high (η h : ℝ) : ℝ := w + M.C₂ * h * Real.log (2 / η) + M.C₃ * h

private def Strict (ε η h : ℝ) : Prop :=
  0 < M.high η h ∧ M.low h < M.gain η h ∧
  M.ρ * Real.exp η * M.high η h + η <
    (M.gain η h - M.low h) * ε + M.low h * M.ρ

private theorem strict {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 0.54 ∧ ∀ᶠ h in 𝓝 (0:ℝ), M.Strict ε η h := by
  have hη : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hg := M.tendsto_gain hη (tendsto_const_nhds (x := 0))
  have h : ∀ᶠ η in 𝓝[>] (0:ℝ),
      M.ρ * Real.exp η * w + η < (M.gain η 0 - w) * ε + w * M.ρ := by
    refine (((tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hη)).mul
        tendsto_const_nhds).add hη).eventually_lt
      (((hg.sub tendsto_const_nhds).mul tendsto_const_nhds).add tendsto_const_nhds) ?_
    rw [Real.exp_zero, mul_one]
    linarith [mul_pos (sub_pos.mpr M.gain_pos) he]
  obtain ⟨η, hineq, hgain, hη⟩ :=
    (h.and ((tendsto_const_nhds.eventually_lt hg M.gain_pos).and
      (Ioc_mem_nhdsGT (show (0:ℝ) < 0.54 by norm_num)))).exists
  refine ⟨η, hη.1, hη.2, ?_⟩
  have hlo : Tendsto M.low (𝓝 0) (𝓝 w) := by
    have hc : Continuous M.low := by unfold low; fun_prop
    simpa [low] using hc.tendsto 0
  have hhi : Tendsto (M.high η) (𝓝 0) (𝓝 w) := by
    have hc : Continuous (M.high η) := by unfold high; fun_prop
    simpa [high] using hc.tendsto 0
  have hg' : Tendsto (M.gain η) (𝓝 0) (𝓝 (M.gain η 0)) :=
    M.tendsto_gain tendsto_const_nhds tendsto_id
  exact (tendsto_const_nhds.eventually_lt hhi M.pos).and ((hlo.eventually_lt hg' hgain).and
    (((tendsto_const_nhds.mul hhi).add tendsto_const_nhds).eventually_lt
      (((hg'.sub hlo).mul tendsto_const_nhds).add (hlo.mul tendsto_const_nhds)) hineq))

private theorem arith {ρ F T g r l u e m m' K η ε : ℝ}
    (nn : 0 ≤ ρ) (hF : 0 < F) (hm : 0 < m) (he : 0 < ε)
    (hu : 0 < u) (hl : l < g)
    (ht : g * F ≤ T) (hm' : m' ≤ m * (e * F))
    (hk : K ≤ η * (m * F))
    (hs : ρ * e * u + η < (g-l) * ε + l*ρ)
    (h : T * r + l * F * (ρ * m - r) ≤ ρ * m' * u + K) :
    r ≤ ε * m := by
  apply le_of_not_gt
  intro hr
  have hpos := mul_pos hm hF
  have hp := mul_pos (sub_pos.mpr hl) hF
  apply (mul_lt_mul_of_pos_right hs hpos).not_ge
  calc
    ((g-l)*ε + l*ρ) * (m*F) = ((g-l)*F) * (ε*m) + l*F*(ρ*m) := by ring
    _ ≤ ((g-l)*F) * r + l*F*(ρ*m) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hr.le hp.le) _
    _ = g*F*r + l*F*(ρ*m-r) := by ring
    _ ≤ T*r + l*F*(ρ*m-r) :=
      add_le_add_left (mul_le_mul_of_nonneg_right ht ((mul_pos he hm).trans hr).le) _
    _ ≤ ρ * m' * u + K := h
    _ ≤ ρ * (m * (e*F)) * u + η * (m*F) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' nn) hu.le) hk
    _ = (ρ * e * u + η) * (m*F) := by ring

private def MatchOK (B : Box) (c : κ) (v : Loc) (i : ι) : Prop :=
  M.Match v c i ∧ B.band.shift (-M.rate v) ≤ (target i).band ∧
    B.h * M.rate v < w ∧ B.h < (target i).h

private theorem unique {B : Box} {c : κ} {v : Loc} {i j : ι}
    (hi : M.MatchOK B c v i) (hj : M.MatchOK B c v j) : i = j :=
  by_contra fun hn => Band.not_apart_self
    (Band.Apart.mono (M.compat hi.1 hj.1 hn) hi.2.1 hj.2.1)

private theorem piece {ε : ℝ} (he : 0 < ε) (B : Box) (c : κ)
    (hb : B.h < M.h₀) (hs : M.Strict ε B.band.ell B.h)
    (hk : M.K ≤ B.band.ell * (B.m * B.band.lower))
    (hw : ∀ i, B.h < (target i).h ∧ ∃ t : Finset Loc,
      (∀ v ∈ t, M.MatchOK B c v i) ∧
      ((target i).band.ell - B.band.ell)*M.d - B.band.ell ≤ ∑ v ∈ t, M.wt v) :
    defic B c ≤ ε * B.m := by
  have : Nonempty ι := by
    by_contra! hemp
    simpa [M.pos.not_gt] using M.mass
  choose t hmatch hsum using fun i => (hw i).2
  let s := Finset.univ.biUnion t
  let j (v : Loc) : ι := Classical.epsilon (M.MatchOK B c v)
  have hj (v) (hv : v ∈ s) : M.MatchOK B c v (j v) := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
    exact Classical.epsilon_spec ⟨_, hmatch i v hi⟩
  have hm' : B.M ≤ B.m * (Real.exp B.band.ell * B.band.lower) := by
    rw [B.band.exp_ell, div_mul_cancel₀ _ B.band.lower_pos.ne']
    exact B.m_mul_upper
  refine arith M.nn B.band.lower_pos B.m_pos he hs.1 hs.2.1 ?_ hm' hk hs.2.2
    (M.estimate B c hb s j hj)
  rw [gain, Finset.sum_mul, Finset.sum_biUnion]
  · refine Finset.sum_le_sum fun i hi => ?_
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hsum i) (sub_nonneg.mpr (hw i).1.le)) B.band.lower_pos.le
    rw [Finset.sum_mul, Finset.sum_mul] at hle
    refine hle.trans (le_of_eq (Finset.sum_congr rfl fun v hv => ?_))
    rw [M.unique (hj v (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩)) (hmatch i v hv)]
  · exact fun i _ k _ hn => Finset.disjoint_left.mpr fun v hi hkv =>
      hn (M.unique (hmatch i v hi) (hmatch k v hkv))

private theorem K_bound {α η : ℝ} (ha : 0 < α) (he : 0 < η) :
    ∀ᶠ L in atTop, M.K ≤ η * (w / L * η * Real.exp (α * L)) := by
  have hp : Tendsto (fun L => α * L) atTop atTop := tendsto_id.const_mul_atTop ha
  have h : Tendsto (fun L => Real.exp (α*L)/(α*L)) atTop atTop := by
    simpa [Function.comp_def] using (Real.tendsto_exp_div_pow_atTop 1).comp hp
  have hz := mul_pos he (mul_pos (mul_pos M.pos he) ha)
  filter_upwards [(h.const_mul_atTop hz).eventually (eventually_ge_atTop M.K)]
    with L hL
  refine hL.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div]
  field_simp

private theorem eventually_matches {α η : ℝ} (ha : 0 < α) (he : 0 < η) (c : κ) (i : ι) :
    ∀ᶠ L in atTop, ∀ B : Box, B.h = w / L → B.band.ell = η →
      α*L ≤ B.band.lo → B.band.lo ≤ (1-α)*L →
      B.h < (target i).h ∧ ∃ t : Finset Loc,
        (∀ v ∈ t, M.MatchOK B c v i) ∧
        ((target i).band.ell - η)*M.d - η ≤ ∑ v ∈ t, M.wt v := by
  obtain ⟨X, hX⟩ := eventually_atTop.1
    (M.window c i (η - (target i).band.hi) (-(target i).band.lo) he)
  have hp : Tendsto (fun L => α * L) atTop atTop := tendsto_id.const_mul_atTop ha
  have hh : Tendsto (fun L => w / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hp.eventually (eventually_ge_atTop X),
    hp.eventually (eventually_gt_atTop (-(target i).band.lo)),
    hh.eventually (gt_mem_nhds (target i).pos),
    eventually_gt_atTop (0:ℝ)] with L hLX hLlo hLh hpos B hb hell hmin hmax
  have hbh : B.h < (target i).h := hb.trans_lt hLh
  obtain ⟨t, ht, hsum⟩ := hX _ (hLX.trans hmin)
  rw [show -(target i).band.lo - (η - (target i).band.hi) =
    (target i).band.ell - η by unfold Band.ell; ring] at hsum
  refine ⟨hbh, t, fun v hv => ?_, hsum⟩
  obtain ⟨hv, hlo, hhi⟩ := ht v hv
  have hlt : M.rate v < L := by linarith only [hhi, hmax, hLlo]
  refine ⟨hv, ?_, (mul_lt_mul_of_pos_left hlt B.pos).trans_eq ?_, hbh⟩
  · rw [Band.le_def, Band.shift_lo, Band.shift_hi]
    unfold Band.ell at hell
    exact ⟨by linarith only [hhi], by linarith only [hell, hlo]⟩
  · rw [hb, div_mul_cancel₀ _ hpos.ne']

include M

private theorem high_region [Finite κ] {ε α : ℝ} (he : 0 < ε) (ha : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 0.54 ∧
      ∀ᶠ L in atTop, ∀ (B : Box) (c : κ), B.h = w / L → B.band.ell = η →
        α*L ≤ B.band.lo → B.band.lo ≤ (1-α)*L →
        defic B c ≤ ε * B.m := by
  obtain ⟨η, hp, hle, hs⟩ := M.strict he
  refine ⟨η, hp, hle, ?_⟩
  have hh : Tendsto (fun L => w / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hh.eventually hs, hh.eventually (gt_mem_nhds M.h₀_pos),
    M.K_bound ha hp,
    eventually_all.mpr (fun c => eventually_all.mpr (M.eventually_matches ha hp c))]
    with L hs' hL hk hw B c hb hell hmin hmax
  refine M.piece he B c (hb.trans_lt hL) (by rwa [hell, hb]) ?_ ?_
  · rw [← hb, ← hell] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmin) B.m_pos.le) B.band.ell_pos.le)
  · intro i
    rw [hell]
    exact hw c i B hb hell hmin hmax

private theorem partition [Finite κ] {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    ∀ᶠ L in atTop, ∃ (_ : 0 < L) (hh : 0 < w/L) (x : ℝ) (s : Finset Band),
      Band.Parts s x (x+L) ∧ ∀ c,
        ∑ I ∈ s, defic ⟨I, w/L, hh⟩ c ≤ α * w + M.ρ * (3 * α * w) := by
  obtain ⟨η, hp, hle, hg⟩ := M.high_region ha ha
  have hh : Tendsto (fun L => w / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hg, eventually_gt_atTop (0:ℝ),
    hh.eventually (gt_mem_nhds M.h₀_pos),
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop η)] with L hgL hL hb hLη
  change η ≤ α*L at hLη
  have hh' := div_pos M.pos hL
  let n : ℕ := ⌊(L - 2*α*L)/η⌋₊
  have hnn : 0 ≤ L - 2*α*L := by
    have := mul_nonneg (show 0 ≤ 1 - 2*α by linarith) hL.le
    linarith
  have hn : (n : ℝ)*η ≤ L - 2*α*L :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hnn hp.le))
  have hn' : L - 2*α*L < ((n : ℝ)+1)*η :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  let x := α*L
  let b := x + n*η
  let s := (Finset.range n).image (Band.cell x hp hle)
  have hs : Band.Parts s x b := Band.parts_cell ..
  have hx : b ≤ x+L := by unfold b; linarith [mul_pos ha hL]
  have hx' : x+L-b ≤ 3*α*L := by unfold b; linarith
  have hmax : b ≤ (1-α)*L := by unfold b x; linarith
  obtain ⟨t, ht⟩ := Band.exists_parts hx
  refine ⟨hL, hh', x, _, hs.union ht, fun c => ?_⟩
  rw [Finset.sum_union (hs.disjoint ht)]
  apply add_le_add
  · have h : (∑ I ∈ s, α * (Box.mk I (w/L) hh').m) ≤ α * w := by
      rw [← Finset.mul_sum, hs.sum_m]
      apply mul_le_mul_of_nonneg_left _ ha.le
      exact (mul_le_mul_of_nonneg_left (show b-x ≤ L by linarith) hh'.le).trans_eq
        (div_mul_cancel₀ _ hL.ne')
    refine (Finset.sum_le_sum ?_).trans h
    intro I hi
    refine hgL _ c rfl ?_ (hs.bounds hi).1 ((I.lt.le.trans (hs.bounds hi).2).trans hmax)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
    exact Band.cell_ell x hp hle k
  · refine (Finset.sum_le_sum fun I _ => M.bound (Box.mk I (w/L) hh') c hb).trans ?_
    rw [← Finset.mul_sum, ht.sum_m]
    apply mul_le_mul_of_nonneg_left _ M.nn
    refine (mul_le_mul_of_nonneg_left hx' hh'.le).trans_eq ?_
    field_simp

/-- For any large period `L`, obtain a period partition on which the total
deficit for the tests (all colors) is arbitrarily small. -/
theorem small [Fintype κ] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∃ (hh : 0 < w/L) (x : ℝ) (s : Finset Band),
      Band.Parts s x (x+L) ∧ ∑ I ∈ s, ∑ c, defic ⟨I, w/L, hh⟩ c < ε := by
  let f (α : ℝ) := Fintype.card κ * (α * w + M.ρ * (3 * α * w))
  have hc : Continuous f := by unfold f; fun_prop
  have hf : ∀ᶠ α in 𝓝[>] 0, f α < ε :=
    (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto _)).eventually
      (gt_mem_nhds (by simpa [f] using he))
  obtain ⟨α, hα, ha⟩ := (hf.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))).exists
  filter_upwards [M.partition ha.1 ha.2] with L hL
  obtain ⟨-, hh, x, s, hs, h⟩ := hL
  refine ⟨hh, x, s, hs, ?_⟩
  rw [Finset.sum_comm]
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun c _ => h c)) ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hα

end MaxTest

end OAI.NumberTheory.BSD.C04
