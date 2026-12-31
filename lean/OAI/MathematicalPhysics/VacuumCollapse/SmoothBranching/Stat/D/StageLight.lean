module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division.AngularLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DProduction

/-!
# Lighting on the cylinder: charging angular changes in the stress

The rough stability problem for the mean requires a penalty estimate.
The particularly delicate part will involve the change in horizontal
covariance. This change, as well as its evolution defect, has a good
Hilbert–Schmidt cost. But this doesn't directly give the penalty
estimate, which involves favorable weights at all high frequencies.
We will need the gain from angular division of this part of the stress.

Here we set up the launch geometry, phase agreement and transfer rules.
For anything having suitable covariance estimates in this geometry (the
diagonal version of angular division), we can submit the corresponding
principal stress for a low penalty.

We also give some tools to submit other fields by the penalty's gradient
or direct methods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.StageLight

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Division Cyl EAlg Filter Set
open scoped Matrix Topology

/-! ## Screens -/

def pool (c : Chart) (y : V 4) : ℝ := (lamp c y)^2

def scenery (c : Chart) (d : Core) (j : ℤ) : Terrain where
  m₀ := pool c
  m₁ := c.cut (2/10) (3/10)
  m₂ := c.cut (4/10) (5/10)
  form := (c.film j (6/10) (7/10)).form d

variable {E : Type}

-- push from inside, where the form-cut is one

abbrev hand [AddCommGroup E] [Module ℝ E] (c : Chart) :=
  c.pushes (E := E) (2/10) (3/10)

theorem near : Chart.Width (2/10) (3/10) := ⟨by norm_num, by norm_num, by norm_num⟩
private theorem mid : Chart.Width (4/10) (5/10) := ⟨by norm_num, by norm_num, by norm_num⟩
theorem far : Chart.Width (6/10) (7/10) := ⟨by norm_num, by norm_num, by norm_num⟩

section

variable {c : Chart} (hc : c.Works)
include hc

private theorem area : tsupport (pool c) ⊆ c.zone (1/10) :=
  closure_minimal (fun _ h => aperture hc (fun he => h (by rw [pool, he]; simp)))
    (c.closed_zone _)

private theorem area₁ : tsupport (pool c) ⊆ c.zone 1 :=
  (area hc).trans (hc.zone_mono (by norm_num))

private theorem nest : Nest (pool c) (c.cut (2/10) (3/10)) := by
  intro y hy
  filter_upwards [hc.zone_mem (by norm_num : (1:ℝ)/10 < 2/10) (area hc hy)] with z hz
  exact hc.cut_one near hz

private theorem center {y : V 4} (hy : c.cut (2/10) (3/10) y ≠ 0) :
    Cyl.wrap y = y :=
  wrap_eq ((hc.norm_le (hc.zone_mono near.le_one (hc.cut_mem near hy))).trans_lt
    (by norm_num))

private theorem clean [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : ℤ → V 4 → E) :
    hand c (fun j y => wrapFun (pool c) y • Y j y) = album c Y := by
  funext x
  rw [album_apply, hand, Chart.pushes_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Chart.push_apply, smul_smul, mul_comm, ← pool, ← (nest hc).mul]
  congr 1
  by_cases h : c.cut (2/10) (3/10) (c.coords j x) = 0
  · rw [h, mul_zero, mul_zero]
  · rw [wrapFun, center hc h]

end

variable [Freq] {c : Hy Chart}

theorem screen [Later] (hc : Chart.Valid c) : Screen c.D⁻¹ (pool c) := by
  unfold pool
  simp only [sq]
  exact (screen_lamp hc).mul (screen_lamp hc).natural

theorem terrain [Later] {d : Hy Core} (hc : Chart.Valid c) (hd : Background d) (j : Hy ℤ) :
    Terrain.Good (scenery c d j) where
  form := hc.form_good j far hd
  s₀ := screen hc
  s₁ := hc.screen near
  s₂ := hc.screen mid
  n₀ := hc.works.mono fun h => nest h
  n₁ := hc.works.mono fun h => h.nest_cut near mid (by norm_num)
  n₂ := hc.works.mono fun h => h.nest_cut mid far (by norm_num)

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Later] [PacketAPI] [BridgeAPI]
    {Y : Hy (ℤ → V 4 → E)} {α : Prop} {p A : Hy ℝ}

theorem album_stamp (hc : Chart.Valid c)
    (h : ∀ j : Hy ℤ, Stamp α p (Y j) A) : CStamp α p (album c Y) A := by
  refine (CStamp.pushes hc near (f := fun j y => wrapFun (pool c) y • Y j y)
    (fun j => (h j).times₁ (screen hc).stamp)).congr ?_
  exact hc.works.mono fun h => clean h Y

theorem album_slip (hc : Chart.Valid c)
    (h : ∀ j : Hy ℤ, Slip α p (Y j) A) : CSlip α p (album c Y) A := by
  refine (CSlip.pushes hc near (f := fun j y => wrapFun (pool c) y • Y j y)
    (fun j => (h j).times₁ (screen hc).stamp)).congr ?_
  exact hc.works.mono fun h => clean h Y

end

/-! ## Slot symbols and phase agreement -/

def blade (c : Chart) (N : ℝ) (d : Core) (j : ℤ) : Division.Slot where
  J := Wave.beam c N d j d.g
  g t z := -Complex.I * Wave.phase c N d.g j t z

section

omit [Freq]

private theorem phase [Wave.PolarBase] {c : Chart} {N : ℝ} {d : Core} {j : ℤ}
    (hc : c.Works) (hn : N ≠ 0)
    (h : ∀ y ∈ tsupport (scenery c d j).form.cut, ((scenery c d j).form.val y).Valid) :
    (blade c N d j).Phase (scenery c d j) true N := by
  have hv {y} (hy : y ∈ c.zone (1/2)) :
      (((c.film j (6/10) (7/10)).form d).val y).Valid := by
    apply h y
    apply subset_tsupport
    exact (hc.cut_one far (hc.zone_mono (by norm_num) hy)).trans_ne one_ne_zero
  constructor
  · intro y hy ξ hs
    have hg := Wave.phase_germ d.g j (y 0) (Wave.beam_ann _ _ d j d.g hs)
    have ht : Tendsto (fun z : V 4 × V 3 => (z.1 0, sp z.1, z.2)) (𝓝 (y, ξ))
        (𝓝 (y 0, sp y, ξ)) := (show Continuous _ from by unfold sp; fun_prop).tendsto _
    filter_upwards [hg.comp_tendsto ht,
      continuous_fst.continuousAt (hc.zone_mem (by norm_num : (1:ℝ)/10 < 1/2)
        (area hc hy))] with z he hz
    change Wave.phase c N d.g j (z.1 0) _ = c.ham d.g j _ _ at he
    change -Complex.I * (Wave.phase .. : ℝ) =
      Complex.I * ↑((((c.film j (6/10) (7/10)).form d).val z.1).phase c.D⁻¹ ..)
    rw [hc.form_phase (hv hz), he, hc.ham_eq _ _ hz, neg_mul, neg_mul, Complex.ofReal_neg, mul_neg]
  · intro y hy ξ hx i
    have hy' := hv (hc.zone_mono (by norm_num) (area hc hy))
    have adm : (d.row (c.phys j y)).Admissible := hy'.adm
    have hg : Wave.GoodPair (d.g (c.phys j y)) (d.block (c.phys j y)) :=
      ⟨by rw [← d.row_g0]; exact adm.sliced, by rw [← d.row_b0]; exact adm.pos⟩
    obtain ⟨e, he⟩ := Wave.beam_polar (p := N) (d := d) (j := j) (g := d.g)
      (t := y 0) (z := (sp y, ξ)) hc (by simpa [tx_sp] using area₁ hc hy)
      (by simpa [tx_sp] using hg)
      (smul_ne_zero (inv_ne_zero hc.bPos.ne') (smul_ne_zero (inv_ne_zero hn) hx)) i
    simp only [tx_sp] at he
    change Polar (d.row (c.phys j y)).g0
      ((((c.film j (6/10) (7/10)).form d).val y).key _ _) _
    rw [hc.form_key hy', d.row_g0]
    exact ⟨e,he.2,he.1⟩

end

local notation "N" => Freq.N

omit [Freq] in
theorem clock_step {f : V 4 → E} (h : TPer f) (t : ℝ) (x : V 3) :
    f (tx (t+1) x) = f (tx t x) := by
  have e : tx t x + grid (Pi.single 0 1) = tx (t + 1) x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [grid]
  rw [← e, h]

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (Wave.Sym E)} {A B : Hy ℝ}

theorem bend (ha : Wave.Narrow c N 1 A a) : Wave.Narrow c N (knee N) A a where
  per := ha.per
  supp := ha.supp
  band t := (ha.band t).rescale Freq.high.scale.tame.nz Tame.one.nz
    ⟨.rfl,.rfl⟩ knee_high.scale.lower

private theorem tint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : Wave.Narrow c N 1 A a) (L : E →L[ℝ] F) (h : A ≲ₛ B) :
    Wave.Narrow c N 1 B (fun t z => L (a t z)) where
  per := ha.per.mono fun hp ξ x k => congrArg L (hp ξ x k)
  supp := ha.supp.mono fun hp t z hz => hp t z fun he => hz (by rw [he, map_zero])
  band t := ((ha.band t).map L).mono h

private theorem per (ha : Wave.Narrow c N 1 A a) : Ev (Function.Periodic a 1) := by
  filter_upwards [ha.per] with _ hp t
  funext z
  rcases z with ⟨x, ξ⟩
  simpa only [tx_zero, sp_tx] using clock_step (hp ξ) t x

end

section

variable [Wave.Data] [Wave.API] [Later] {v : Family Venue}
    (h : Venue.Valid v) (j : Hy ℤ)
include h

local notation "b" => blade v.c N v.d j

theorem narrow_J : Wave.Narrow v.c N 1 1 (Division.Slot.J b) :=
  tint ((h.law j).base sharp_le le_rfl).2.prin.toNarrow pulseInk .rfl

theorem narrow_g : Wave.Narrow v.c N 1 N (Division.Slot.g b) :=
  tint ((h.law j).base sharp_le le_rfl).1.ham.toNarrow
    (-Complex.I • Complex.ofRealCLM) (by dgrow [(h.ready j).valid.dSub])

theorem slot_good [Wave.PolarBase] : Division.Slot.Good b (scenery v.c v.d j) where
  periodic_J := per (narrow_J h j)
  periodic_g := per (narrow_g h j)
  band_J := (narrow_J h j).band
  band_g := (narrow_g h j).band
  phase := by
    have hc := (h.ready j).valid
    filter_upwards [hc.works, Freq.high.pos, (terrain hc (h.ready j).bg j).form.valid]
      with _ hc hn hv using phase hc hn.ne' hv

end

/-! ## Identifying the principal stress -/

section
omit [Freq]

private def duet : C2 →L[ℝ] Lens →L[ℝ] Ten ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp pairJets)

private abbrev localTop (c : Chart) (d : Core) (j : ℤ) :=
  c.pull j (2/10) (3/10) (forefront d.g)

private theorem stress_eq {c : Chart} (hc : c.Works) (d : Core) (K : ℝ)
    (s : Division.Slot) (T : Division.Slot.Cov) (j : ℤ) :
    s.stress K (scenery c d j) T =
      fun y => wrapFun (pool c) y • duet (localTop c d j y) (s.diag K T y) := by
  funext y
  let z := Cyl.wrap y
  change pairJets (pool c z • quadTop ((d.row (c.phys j z)).g0)) _ =
    pool c z • pairJets (localTop c d j y) _
  rw [map_smul, LinearMap.smul_apply]
  by_cases h : pool c z = 0
  · rw [h, zero_smul, zero_smul]
  have hz := subset_tsupport _ h
  have he : c.phys j z ≠ 0 := hc.phys_ne (area₁ hc hz) j
  rw [localTop, Chart.pull_apply, hc.cut_one near (hc.zone_mono (by norm_num) (area hc hz)),
    one_smul, forefront, (puncture_ev _ he).self_of_nhds, d.row_g0]

attribute [irreducible] duet

private theorem duet_real (q : C2) (x : Lens) :
    twiceRe (duet q x) = exposeRaw q x := by
  rw [expose_eq, duet]; rfl

private theorem stress_return {c : Chart} (hc : c.Works) (d : Core) (K : ℝ)
    (s : ℤ → Division.Slot) (T : ℤ → Division.Slot.Cov) :
    twiceReal (hand c (fun j => (s j).stress K (scenery c d j) (T j))) =
      fun x => exposeRaw (forefront d.g x) (album c (fun j => (s j).diag K (T j)) x) := by
  simp only [stress_eq hc]
  rw [clean hc (fun j y => duet (localTop c d j y) ((s j).diag K (T j) y))]
  funext x
  rw [twiceReal_apply, album_apply, album_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, duet_real, ← pool]
  by_cases h : pool c (c.coords j x) = 0
  · rw [h, zero_smul, zero_smul]
  have hz := area hc (subset_tsupport _ h)
  rw [localTop, hc.pull_zone near _ _ (hc.zone_mono (by norm_num) hz), hc.phys_coords]

private theorem re_lhs (d : Core) (f : ComplexField) :
    twiceReal (lhs d f) = lhs d (twiceReal f) := by
  simpa only [map_zero, insertOp_zero] using (insertOp_twiceReal d 0 f).symm

end

variable {d : Hy Core} {A p : Hy ℝ}

private theorem rate {A : Hy ℝ} (h : Tame A) : Tame (bern N * A) := by
  unfold bern
  dgrow [Freq.high.tame, Freq.high.pos, h]

private theorem stress_slip [PacketAPI] [BridgeAPI] [Later]
    (hc : Chart.Valid c) (hd : Background d) (j : Hy ℤ)
    {s : Hy Division.Slot} {T : Hy Division.Slot.Cov}
    (h : Division.Slot.Correlation s T A) :
    Slip False N (s.stress capFreq (scenery c d j) T) (bern N * A) := by
  have hdg : Slip False N (s.diag capFreq T) (bern N * A) :=
    ⟨Freq.high.scale, rate h.tame, h.low.bundle, h.slice⟩
  have ht := ((hd.front.stamp .one .one).chart_pull hc near j).map duet
  refine ((hdg.clm₁ ht).times₁ (screen hc).stamp).congr ?_
  exact hc.works.mono fun h => (stress_eq h d capFreq s T j).symm

/-! ## Charging for division on the chart and pushing back -/

variable [Later]

private abbrev pass [AddCommGroup E] [Module ℝ E] (c : Chart) (j : ℤ) :=
  c.push (E := E) j (2/10) (3/10)

private theorem window [AddCommGroup E] [Module ℝ E] (hc : Chart.Valid c) (k : Hy ℤ) :
    Ev (∀ y, spotIn y ≠ 0 → ∀ Y : ℤ → V 4 → E, hand c Y =ᶠ[𝓝 (dy k y)]
      ∑ j ∈ c.window k, pass c j (Y j)) := by
  filter_upwards [hc.works, hc.window_spot] with _ h hw y hy Y
  have g : Continuous (fun x : V 4 => spotIn (dy (-k) x)) :=
    mask_spotIn.smooth.continuous.comp (by unfold dy; fun_prop)
  have hx : spotIn (dy (-k) (dy k y)) ≠ 0 := by rwa [dy_neg_dy]
  filter_upwards [g.continuousAt.eventually_ne hx] with x hx
  rw [Finset.sum_apply]
  exact h.pushes_eq near Y (hw x k (support_spotIn hx))

variable {X Y : Hy (ℤ → ComplexField)}

private theorem split (hc : Chart.Valid c)
    (h : ∀ j : Hy ℤ, CSlip True p (pass c j (X j) - lhs d (pass c j (Y j))) A) :
    CSlip True p (hand c X - lhs d (hand c Y)) A := by
  refine .of_spot (hc.works.mono fun g => ?_) fun k => ?_
  · rw [Pi.sub_apply, hand, g.pushes_zero, lhs_origin, sub_zero]
  have ht := CSlip.hsum (f := fun j => pass c j (X j) - lhs d (pass c j (Y j)))
    (h 0).scale (h 0).tame (hc.window_sub k) fun j _ => h j
  refine (ht.spot k).congr ((window (E := Ten ℂ) hc k).mono fun e => look_congr k fun y hy => ?_)
  rw [Finset.sum_sub_distrib, Pi.sub_apply, Pi.sub_apply, (e y hy X).self_of_nhds,
    lhs_germ (e y hy Y)]
  have he : lhs d (∑ j ∈ c.window k, pass c j (Y j)) =
      ∑ j ∈ c.window k, lhs d (pass c j (Y j)) :=
    map_sum (lhsL ℝ d) (fun j => pass c j (Y j)) _
  rw [he]

variable {B : Hy ℝ}

section

variable [PacketAPI] [BridgeAPI] [SliceFeeAPI]

private theorem high_price (hc : Chart.Valid c) (hd : Background d)
    (hB : N ≲ₛ B) (π : Penalty d B)
    (hp : High p) (hpN : p ≲ₛ N)
    (h : ∀ j : Hy ℤ, DiagPrices (scenery c d j) p (min N p) A (X j) (Y j)) :
    π.Cost (twiceReal (hand c X)) A := by
  have hA := (h 0).raw.tame
  have hs : CSlip True p (hand c X - lhs d (hand c Y)) (A / min N p) := by
    refine split hc fun j => ?_
    let F : Hy Form := (scenery c d j).form
    have herr := (h j).error.chart_push hc near j
    have hcom : CSlip True p (lhs d (pass c j (Y j)) - pass c j (F.lhs (Y j))) (p * (A / (p * min N p))) := by
      simp only [pass, ← Chart.film_push]
      exact (h j).cost.lhs_push (hc.film_good j far) (.of_forall (c.film_level ..))
        (hc.form_good j far hd) (hc.screen near)
        (hc.works.mono fun g => g.nest_cut near far (by norm_num))
    refine (herr.sub (hcom.trans ?_ herr.tame)).congr (.of_forall ?_)
    · dgrow [hp.pos]
    · intro _
      change pass c j (X j - F.lhs (Y j)) - _ = _
      rw [map_sub]
      abel
  have hx := (CSlip.pushes hc near (f := X) fun j => (h j).raw).map twiceRe.toContinuousLinearMap
  have hy := (CSlip.pushes hc near (f := Y) fun j => (h j).cost).map twiceRe.toContinuousLinearMap
  have hz : CSlip True p (twiceReal (hand c X) - lhs d (twiceReal (hand c Y))) (A / min N p) :=
    (hs.map twiceRe.toContinuousLinearMap).congr (.of_forall (by
      intro _
      rw [← re_lhs, ← map_sub]; rfl))
  have hm : p ≲ₛ min N p := by dgrow [hpN, hp.pos, Freq.high.pos]
  refine π.packet (b := twiceReal (hand c Y)) hp (hpN.trans hB) hA
    (hx.bundle.packet trivial hp) (hx.slice.trans ?_) hy.low (hy.slice.trans ?_)
    hz.low (hz.slice.trans ?_)
  all_goals dgrow [hp.pos, hp.scale.lower, hm]

end

variable [PacketAPI] [BridgeAPI]

private theorem low_price (hc : Chart.Valid c) (hB : N ≲ₛ B)
    (π : Penalty d B) (hp : p ≲ₛ 1)
    (h : ∀ j : Hy ℤ, Slip True p (X j) A) :
    π.Cost (twiceReal (hand c X)) A := by
  have hx := (CSlip.pushes hc near h).map twiceRe.toContinuousLinearMap
  exact π.direct hx.scale (by dgrow [hp, hB, freq_hints]) hx.tame hx.low
    (hx.slice.trans (by dgrow [hp, hx.scale.pos]))

private theorem ignore (hc : Chart.Valid c) (hB : N ≲ₛ B)
    (π : Penalty d B) (hA : Tame A) (h : ∀ j : Hy ℤ, TReg (X j) ∧ X j ≋ 0) :
    π.Cost (twiceReal (hand c X)) A :=
  low_price hc hB π .rfl fun j =>
    ((Stamp.zero .one hA).fuzz (h j).1 (h j).2.symm).slip

private theorem charge [LPAPI] (hc : Chart.Valid c) (hB : N ≲ₛ B)
    (π : Penalty d B) (h : ∀ j : Hy ℤ, Slip False N (X j) A)
    (high : ∀ q : Hy ℝ, High q → q ≲ₛ N →
      π.Cost (twiceReal (hand c (fun j => tLP q (X j)))) A) :
    π.Cost (twiceReal (hand c X)) A := by
  let Z : Hy (ℕ → ℤ → ComplexField) := fun i j => tLP (2^i) (X j)
  let W : Hy (ℤ → ComplexField) := (fun j => ∑ i ∈ blocks N, Z i j)
  have hi : π.Cost (twiceReal (hand c (X - W))) A := by
    refine ignore hc hB π (h 0).tame fun j => ⟨?_, Fuzz.sub_zero_iff.mpr
      ((h j).low.sum_tLP (by dgrow [freq_hints])).symm⟩
    exact ((h j).bundle.sub ((h j).bundle.sum_tLP (.of_forall id))).low.reg
  have hz (i : Hy ℕ) (hi : Ev (i ∈ blocks N)) :
      π.Cost (twiceReal (hand c (Z i))) A := by
    let q : Hy ℝ := 2^i
    have hq : Scale q := block_scale hi
    by_cases hN : q ≲ₛ N
    · by_cases hp : q ≲ₛ 1
      · exact low_price hc hB π hp fun j => (h j).tLP hq
      · exact high q ⟨hq.pos, by dgrow [hp], hq.upper⟩ hN
    refine ignore hc hB π (h 0).tame fun j => ⟨((h j).tLP hq).low.reg, ?_⟩
    exact (h j).bundle.tLP_fuzz Freq.high.scale hq fun g => hN g.1
  refine π.congr (π.add hi (π.sum (f := fun i => twiceReal (hand c (Z i))) blocks_card hz))
    (.of_forall ?_)
  intro _
  rw [← map_sum, ← map_sum, map_sub, map_sub,
    show ∑ i ∈ blocks N, Z i = W from funext fun j => Finset.sum_apply j .., sub_add_cancel]

/-- The diagonal angular charge for any correlation array. -/
theorem angular [SliceFeeAPI] [LPAPI] [LocalAPI]
    (hc : Chart.Valid c) (hd : Background d) (hB : N ≲ₛ B)
    (π : Penalty d B) {s : Hy (ℤ → Division.Slot)} {T : Hy (ℤ → Division.Slot.Cov)}
    (hs : ∀ j : Hy ℤ, Division.Slot.Good (s j) (scenery c d j))
    (h : ∀ j : Hy ℤ, Division.Slot.Correlation (s j) (T j) A) :
    π.Cost (fun x => exposeRaw (forefront d.g x)
      (album c (fun j => (s j).diag capFreq (T j)) x)) (bern N * A) := by
  refine π.congr (charge (X := fun j => (s j).stress capFreq (scenery c d j) (T j)) hc hB π
    (fun j => stress_slip hc hd j (h j)) ?_)
    (hc.works.mono fun g => stress_return g d capFreq s T)
  intro q hq hqN
  obtain ⟨op, ho⟩ := LocalAPI.diagonal
  exact high_price (Y := fun j => op (scenery c d j) (s j) q (T j)) hc hd hB π hq hqN
    fun j => ho (terrain hc hd j) (hs j) hq (h j)

end

/-! ## Charges by the gradient rule

A convenient class for applying the gradient rule is low frequency with
sup estimates and slice estimates on one additional derivative. We need
to transfer this class through the charts.
-/

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Division Cyl EAlg Filter Set
open scoped Matrix Topology

open scoped Ultra.Grow

variable [Freq] {E F G : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {f g : Hy (V 4 → E)} {u : Hy (V 4 → F)} {A B : Hy ℝ}

local notation "N" => Freq.N

omit [Freq] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem chain (L : E →L[ℝ] F →L[ℝ] G)
    {f : V 4 → E} {u : V 4 → F} {x : V 4}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (i : Fin 4) :
    pd i (fun y => L (f y) (u y)) x =
      L (pd i f x) (u x) + L (f x) (pd i u x) := by
  rw [pd_clm_apply (f := fun y => L (f y)) (L.differentiableAt.comp x hf) hu, pd_clm_comp L hf]

theorem same : BandMix False N False N False N :=
  .low Freq.high.scale .rfl .rfl

structure Faint (f : Hy (V 4 → E)) (A : Hy ℝ) : Prop where
  stamp : Stamp False Freq.N f A
  grad (i : Fin 4) : Slip False Freq.N (pd i f) A

namespace Faint

omit [FiniteDimensional ℝ E] in
theorem congr (h : Faint f A) (he : Ev (f = g)) : Faint g A :=
  ⟨h.stamp.congr he, fun i => (h.grad i).congr (he.mono fun e => congrArg (pd i) e)⟩

omit [FiniteDimensional ℝ E] in
theorem trans (h : Faint f A) (he : A ≲ₛ B) (hB : Tame B) : Faint f B :=
  ⟨h.stamp.trans he hB, fun i => (h.grad i).trans he hB⟩

variable [PacketAPI]

theorem slow (h : Stamp False 1 f A) : Faint f A := by
  refine ⟨h.broaden Freq.high.scale Freq.high.scale.lower, fun i => ?_⟩
  simpa only [one_mul] using ((h.pd i).broaden Freq.high.scale Freq.high.scale.lower).slip

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (h : Faint f A) (k : Faint u B) : Faint (fun x => L (f x) (u x)) (A*B) := by
  refine ⟨h.stamp.bilinear L k.stamp same, fun i => ?_⟩
  have hl : Slip False N (fun x => L (pd i f x) (u x)) (A*B) :=
    ((h.grad i).bilinear L.flip k.stamp same).adjust (by ugrow [])
  refine (hl.add ((k.grad i).bilinear L h.stamp same)).congr ?_
  filter_upwards [h.stamp.low.reg.cd 1, k.stamp.low.reg.cd 1] with _ hf hu
  exact funext fun x => (chain L (hf.differentiable (by simp) x)
    (hu.differentiable (by simp) x) i).symm

end Faint

structure CFaint (f : Hy (V 4 → E)) (A : Hy ℝ) : Prop where
  stamp : CStamp False Freq.N f A
  grad (i : Fin 4) : CSlip False Freq.N (rpd i f) A

namespace CFaint

omit [FiniteDimensional ℝ E] in
theorem congr (h : CFaint f A) (he : Ev (f = g)) : CFaint g A :=
  ⟨h.stamp.congr he, fun i => (h.grad i).congr (he.mono fun e => congrArg (rpd i) e)⟩

omit [FiniteDimensional ℝ E] in
theorem trans (h : CFaint f A) (he : A ≲ₛ B) (hB : Tame B) : CFaint f B :=
  ⟨h.stamp.trans he hB, fun i => (h.grad i).trans he hB⟩

variable [PacketAPI] [Later] [BridgeAPI]

theorem slow (h : CStamp False 1 f A) : CFaint f A := by
  refine ⟨h.broaden Freq.high.scale Freq.high.scale.lower, fun i => ?_⟩
  simpa only [one_mul] using ((h.rpd i).broaden Freq.high.scale Freq.high.scale.lower).slip

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G)
    (h : CFaint f A) (k : CFaint u B) : CFaint (fun x => L (f x) (u x)) (A*B) := by
  refine ⟨h.stamp.bilinear L k.stamp same, fun i => ?_⟩
  have hl : CSlip False N (fun x => L (rpd i f x) (u x)) (A*B) :=
    ((h.grad i).bilinear L.flip k.stamp same).adjust (by ugrow [])
  refine (hl.add ((k.grad i).bilinear L h.stamp same)).congr ?_
  filter_upwards [h.stamp.low.reg.cd (.of_forall one_ne_zero) 1,
    k.stamp.low.reg.cd (.of_forall one_ne_zero) 1] with _ hf hu
  funext x
  rw [Pi.add_apply]
  by_cases hx : x = 0
  · simp [hx]
  rw [rpd, rpd, rpd, chain L (hf.differentiableAt hx (by simp))
    (hu.differentiableAt hx (by simp)), map_smul, map_smul, smul_add]
  rfl

end CFaint

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Faint.add (h : Faint f A) (k : Faint g A) : Faint (f + g) A := by
  refine ⟨h.stamp.add k.stamp, fun i => ((h.grad i).add (k.grad i)).congr ?_⟩
  filter_upwards [h.stamp.low.reg.cd 1, k.stamp.low.reg.cd 1] with _ hf hg
  funext x
  exact (pd_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)).symm

theorem Faint.map (L : E →L[ℝ] F) (h : Faint f A) : Faint (fun x => L (f x)) A := by
  refine ⟨h.stamp.map L, fun i => ((h.grad i).map L).congr ?_⟩
  filter_upwards [h.stamp.low.reg.cd 1] with _ hf
  exact funext fun x => (pd_clm_comp L (hf.differentiable (by simp) x)).symm

theorem Faint.scale (h : Faint f A) (hB : Tame B) : Faint (B • f) (B*A) :=
  ⟨h.stamp.rsmul .rfl hB, fun i => ((h.grad i).rsmul .rfl hB).congr
    (.of_forall (funext fun _ => (pd_const_smul B).symm))⟩

theorem Faint.samples [Later] {c : Hy Chart} {v : Hy (Λ 3 → V 4 → E)}
    (hc : Chart.Valid c) (h : ∀ k : Hy (Λ 3), Faint (v k) A) :
    Faint (noiseWeight N ^ 2 • ∑ k ∈ fence c, v k) A := by
  let w : Hy ℝ := noiseWeight N ^ 2
  have wt : Tame w := Venue.tame_noise.pow _
  have hs := fence_card hc
  have hs' := hs.mono subpow_le_poly
  have hn : ↑(fence c).card ≲[poly] 1 := by
    change w * _ ≲[poly] _ at hs'; ugrow [hs', wt.2]
  have he : (∑ _k ∈ fence c, |w*A|) ≲ₛ A := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    change w * _ ≲ₛ _ at hs
    ugrow [hs]
  simp only [Finset.smul_sum]
  have ha (k : Hy (Λ 3)) := (h k).scale wt
  refine ⟨Stamp.hsum_weighted Freq.high.scale (h 0).stamp.tame hn he
    (fun k _ => (ha k).stamp), fun i => ?_⟩
  refine (Slip.hsum_weighted (f := fun k => pd i (w • v k)) Freq.high.scale
    (h 0).stamp.tame hn he (fun k _ => (ha k).grad i)).congr ?_
  have hu : Ev (∀ k, ContDiff ℝ 1 (w • v k)) :=
    ev_forall.mpr fun k => (ha k).stamp.low.reg.cd 1
  filter_upwards [hu] with _ h
  funext x
  rw [Finset.sum_apply]
  exact (pd_sum (fun k _ => (h k).differentiable (by simp) x)).symm

end

private theorem cap_coord {d : Hy Film} (hd : Film.Good d) :
    CNice sharp 1 1 (d.push id) := by
  refine .of_niceAt (hd.push_zero _) fun x hx => ?_
  by_cases h : Ev (d.coords x ∈ tsupport d.cut)
  · have hu := (hd.pushed_cut.niceAt hx).smul (hd.coords_plain h)
    simp only [one_mul] at hu
    exact hu.congr (.of_forall (.of_forall fun x => d.push_apply id x))
  refine NiceAt.zero.congr ?_
  filter_upwards [hd.cd_coords 0, ev_not.mpr h] with _ hc h
  filter_upwards [(hc.continuous.tendsto x).eventually
    (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
  change d.cut (d.coords y) = 0 at hy
  rw [d.push_apply, hy, zero_smul]

omit [Freq] [FiniteDimensional ℝ E] in
private theorem cap_gradient {d : Film} {η : V 4 → ℝ} {f : V 4 → E}
    (hc : Differentiable ℝ d.coords) (hd : Differentiable ℝ d.cut) (he : Nest d.cut η)
    (hf : Differentiable ℝ f) (i : Fin 4) :
    rpd i (d.push f) =
      (fun x => rpd i (d.cut ∘ d.coords) x • (d.withCut η).push f x) +
      ∑ j, (fun x => rpd i ((d.withCut η).push id) x j • d.push (pd j f) x) := by
  funext x
  rw [Pi.add_apply, Finset.sum_apply]
  have hv : rpd i (d.push f) x =
      rpd i (d.cut ∘ d.coords) x • f (d.coords x) +
      ∑ j, rpd i d.coords x j • d.push (pd j f) x := by
    rw [show d.push f = fun y => (d.cut ∘ d.coords) y • f (d.coords y)
      from funext (d.push_apply f)]
    rw [rpd, pd_fun_smul (f := fun y => f (d.coords y)) ((hd.comp hc) x) ((hf.comp hc) x),
      pd_fun_comp (hf _) (hc x), fderiv_apply_eq_sum_pd, smul_add, Finset.smul_sum,
      Finset.smul_sum]
    congr 1
    · rw [rpd, smul_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rpd, d.push_apply, Pi.smul_apply, smul_assoc, Function.comp_apply,
      smul_comm (d.cut (d.coords x))]
  rw [hv]
  by_cases hx : d.coords x ∈ tsupport d.cut
  · rw [(Film.push_germ hc.continuous he f hx).self_of_nhds,
      rpd_congr i (Film.push_germ hc.continuous he id hx)]
    rfl
  have hz := notMem_tsupport_iff_eventuallyEq.mp hx
  have hz' : d.cut ∘ d.coords =ᶠ[𝓝 x] 0 := hz.comp_tendsto (hc.continuous.tendsto x)
  have hz'' : d.cut (d.coords x) = 0 := hz.self_of_nhds
  simp only [rpd_congr i hz', rpd_zero, Film.push_apply, hz'', Pi.zero_apply,
    zero_smul, smul_zero]

variable [PacketAPI] [BridgeAPI] [Later]

private theorem carry {d : Hy Film} {η : Hy (V 4 → ℝ)}
    (hd : Film.Good d) (hm : Film.Good (d.withCut η)) (hl : Ev d.Level)
    (he : Ev (Nest d.cut η)) (h : Faint f A) :
    CFaint (d.push f) A := by
  refine ⟨hd.push_stamp h.stamp, fun i => ?_⟩
  have cor : CStamp False 1 (rpd i ((d.withCut η).push id)) 1 := by
    simpa only [mul_one] using ((((cap_coord hm).mono_budget sharp_le).stamp .one .one).rpd i)
  have cut : CStamp False 1 (rpd i (d.cut ∘ d.coords)) 1 := by
    simpa only [mul_one] using (((hd.pushed_cut.mono_budget sharp_le).stamp .one .one).rpd i)
  have sec := CSlip.sum (α := False) (s := Finset.univ) (f := fun j x =>
    rpd i ((d.withCut η).push id) x j • d.push (pd j f) x) Freq.high.scale h.stamp.tame
    (fun j _ => (hd.push_slip hl (h.grad j)).times₁ (cor.apply j))
  refine (((hm.push_stamp h.stamp).slip.times₁ cut).add sec).congr ?_
  filter_upwards [hd.cd_coords 1, hd.screen.cd 1, he, h.stamp.low.reg.cd 1]
    with _ hc hd he hf
  exact (cap_gradient (hc.differentiable (by simp)) (hd.differentiable (by simp))
    he (hf.differentiable (by simp)) i).symm

variable {c : Hy Chart} {Y : Hy (ℤ → V 4 → E)}

private theorem hand_faint (hc : Chart.Valid c) (h : ∀ j : Hy ℤ, Faint (Y j) A) :
    CFaint (hand c Y) A := by
  have hm (j : Hy ℤ) : CFaint (pass c j (Y j)) A := by
    simp only [pass, ← Chart.film_push]
    exact carry (η := c.cut (6/10) (7/10)) (hc.film_good j near) (hc.film_good j far)
      (.of_forall (c.film_level ..)) (hc.works.mono fun g => g.nest_cut near far (by norm_num))
      (h j)
  have hcd : Ev (∀ j, IsCd 1 (pass c j (Y j))) := ev_forall.mpr fun j =>
    (hm j).stamp.low.reg.cd (.of_forall one_ne_zero) 1
  refine ⟨CStamp.pushes hc near (fun j => (h j).stamp), fun i =>
    CSlip.of_spot (.of_forall (rpd_at_zero ..)) fun k => ?_⟩
  have hs := CSlip.hsum (f := fun j => rpd i (pass c j (Y j))) Freq.high.scale
    (h 0).stamp.tame (hc.window_sub k) fun j _ => (hm j).grad i
  refine (hs.spot k).congr ?_
  filter_upwards [window (E := E) hc k, hcd] with _ e hd
  refine look_congr k fun y hy => ?_
  rw [rpd_congr i (e y hy Y), Finset.sum_apply]
  by_cases hx : dy k y = 0
  · simp only [hx, rpd_at_zero, Finset.sum_const_zero]
  simp only [rpd, pd_sum (fun j _ => (hd j).differentiableAt hx one_ne_zero), Finset.smul_sum]

theorem album_faint (hc : Chart.Valid c) (h : ∀ j : Hy ℤ, Faint (Y j) A) :
    CFaint (album c Y) A := by
  refine (hand_faint hc (Y := fun j y => wrapFun (pool c) y • Y j y) ?_).congr
    (hc.works.mono fun g => clean g Y)
  intro j
  simpa only [one_mul, ContinuousLinearMap.lsmul_apply] using
    (Faint.slow (screen hc).stamp).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (h j)

/-! ## Charging the mean -/

local notation "ε" => N⁻¹

variable [SliceFeeAPI] {w : Hy Tensor} {d : Hy Core}

private theorem part_jump (h : CFaint w A) {j : DiffSlot} (hj : j ≠ .val) :
    CSlip False N (fun x => ((jPhys w x).scale ε).part j) (A*ε) := by
  have hp := Freq.high
  have hs : CSlip False N (physSlot w j) (N ^ j.order * A * ε) := by
    cases j with
    | val => exact False.elim (hj rfl)
    | grad i =>
        exact (h.grad i).adjust (by change _ ≐ₛ N^1*A*ε; ugrow [hp.pos])
    | hess k l =>
        have hu := h.grad l
        have hv := hu.rpd k
        have hd := (cnice_dir.stamp .one .one).apply k
        have hs := hv.sub ((hu.times₁ hd).trans (by dgrow [freq_hints]) hv.tame)
        exact hs.adjust (by change _ ≐ₛ N^2*A*ε; ugrow [hp.pos])
  refine ((hs.rsmul (.refl (ε^j.order)) (hp.tame.inv.pow _)).adjust ?_).congr ?_
  · simp only [inv_pow]
    ugrow [hp.tame.pow j.order |>.nz]
  filter_upwards [h.stamp.low.reg.cd (.of_forall one_ne_zero) 2] with _ g
  funext x
  rw [Pi.smul_apply, physSlot_eq g]; rfl

theorem CFaint.jet (h : CFaint w A) : CFaint (fun x => (jPhys w x).scale ε) A := by
  let z : Hy (V 4 → Jets ℝ) := fun x => (jPhys w x).scale ε
  have hz := h.stamp.scaled_jPhys Freq.high.scale .rfl
  refine ⟨hz, fun i => CSlip.pi hz.scale hz.tame fun ⟨j,k⟩ => ?_⟩
  have hu : CSlip False N (rpd i (fun x => (z x).part j)) A := by
    by_cases hj : j = .val
    · subst j
      refine (h.grad i).congr ?_
      refine (h.stamp.low.reg.cd (.of_forall one_ne_zero) 2).mono fun g =>
        congrArg (rpd i) (funext fun x => ?_)
      change _ = ε^0 • (jPhys w x).part .val
      rw [pow_zero, one_smul]
      exact physSlot_eq g x .val
    · exact ((part_jump h hj).rpd i).adjust (by dgrow [Freq.high.pos])
  let L : Jets ℝ →L[ℝ] Ten ℝ :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (j,k)
  refine (hu.apply k).congr ?_
  exact (hz.low.reg.cd (.of_forall one_ne_zero) 1).mono fun g =>
    funext fun x => congrFun (congrFun (rpd_clm_comp i L g) x) k

theorem CFaint.dial_drift (h : CFaint w A) (hd : Background d) :
    CFaint (dial d w - dial d 0) A := by
  have hg := (CFaint.slow (hd.dial_third.stamp .one .one)).bilinear insertDial h.jet
  simp only [one_mul] at hg
  exact hg.congr (.of_forall (funext fun x => (D.dial_drift d w x).symm))

def printPair (b : V 4 → C2) (g : V 4 → Lens) : Tensor :=
  fun x => exposeRaw (b x) (g x)

omit [SliceFeeAPI] in
theorem CFaint.pair_charge {b : Hy (V 4 → C2)} {g : Hy (V 4 → Lens)}
    {R : Hy ℝ} (hb : CFaint b A) (hg : CFaint g R) (π : Penalty d B) :
    π.Cost (printPair b g) (A*R) := by
  have h := hb.bilinear exposeRaw hg
  exact π.gradient h.stamp.tame h.stamp.low h.stamp.slip.slice fun i => (h.grad i).slice

omit [SliceFeeAPI] [PacketAPI] [BridgeAPI] [Later] in
theorem charge_error {x : Hy Tensor} (π : Penalty d B)
    (hB : N ≲ₛ B) (hA : Tame A) (h : CSlip False N x (A*ε)) : π.Cost x A :=
  π.direct h.scale hB hA h.low (h.slice.trans (by dgrow [freq_hints]))

/-- If the covariance reading has an expansion with two leading terms
in the jump (gradient and angular), its stress resolves at the target
cost. -/
theorem charge_pair (hd : Background d) (hw : CFaint w A) (hA : A ≲ₛ ε)
    (π : Penalty d B) (hB : N ≲ₛ B)
    {g g₀ s j z : Hy (V 4 → Lens)}
    (hs : CFaint s 1) (hj : CFaint j A)
    (hz : CSlip False N z A) (hc : π.Cost (printPair (forefront d.g) z) A)
    (hb : CSlip False N (g₀ - s) ε)
    (he : CSlip False N (g - g₀ - z - j) (A*ε)) :
    π.Cost (printPair (dial d w) g - printPair (dial d 0) g₀) A := by
  have ha := hw.stamp.tame
  have hu := hw.dial_drift hd
  have ho := CFaint.slow (hd.dial_calm.stamp .one .one)
  have ht := CFaint.slow (hd.front_near.stamp .one hb.tame)
  have hf : CSlip False N (g - s) ε := by
    have hh := he.trans (by dgrow [hA,freq_hints]) hb.tame
    exact (((hh.add (hj.stamp.slip.trans hA hb.tame)).add (hz.trans hA hb.tame)).add hb).congr
      (.of_forall (by intro _; abel))
  have p := hu.pair_charge hs π
  have q := ho.pair_charge hj π
  simp only [mul_one] at p
  simp only [one_mul] at q
  have x := charge_error π hB ha (hf.bilinear exposeRaw hu.stamp same)
  have y := charge_error π hB ha
    ((he.bilinear exposeRaw ho.stamp same).adjust (by ugrow []))
  have r := charge_error π hB ha
    ((hz.bilinear exposeRaw ht.stamp same).adjust (by ugrow []))
  refine π.congr (π.add (π.add hc r) (π.add (π.add p x) (π.add q y))) (.of_forall ?_)
  intro _
  funext t
  simp only [Pi.add_apply, Pi.sub_apply, printPair, map_sub, sub_apply]
  abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.StageLight
