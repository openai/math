module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Timer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Damping transfer

Here we apply the block criterion, with Lite or C² comparisons in
chambers, to prove stability as required.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

set_option autoImplicit false

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Bichar Cyl Ultra _root_.Set _root_.Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Chamber

variable {full : Bool} {ν : ℝ}
variable {K : Set (V 3)} {U : Set (V 4)}
variable {g : Met} {gi : Hy Met}
variable {s t : ℝ} {e : Phase} {si ti : Hy ℝ} {ei : Hy Phase}

/-! ## Tracking compact blocks -/

private theorem near_ray
    (hl : Lite uf (@gi) g U)
    (hs : Near (𝓝 s) si) (he : Near (𝓝 e) ei) (ht : Near (𝓝 t) ti)
    (h : Through g U s e t) :
    Near (𝓝 (ray g s e t)) (ray gi si ei ti) :=
  (hl.flow (s, e, t) h).tendsto_apply
    (hs.tendsto.prodMk_nhds (he.tendsto.prodMk_nhds ht.tendsto))

theorem block_limit
    (hK : IsCompact K) (hl : Lite uf (@gi) g U) (hU : tube K ⊆ U)
    (hs : Near (𝓝 s) si) (he : Near (𝓝 e) ei) (ht : Near (𝓝 t) ti)
    (hi : Ev (Block gi K si ei ti)) : Block g K s e t := by
  have heK : e.1 ∈ K := hK.isClosed.mem_of_tendsto he.tendsto.fst_nhds (hi.mono fun h => h.start)
  have hem : tx s e.1 ∈ U := hU (by simpa [tube])
  have hv : rad e.2 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq
      (continuous_rad.continuousAt.tendsto.comp he.tendsto.snd_nhds)
      tendsto_const_nhds (hi.mono fun h => h.unit)
  have hd : (s, e) ∈ domain g := ⟨hl.regular _ hem, rad_pos_iff.mp (hv ▸ zero_lt_one)⟩

  have hh (u : ℝ) (hu : u ∈ uIcc s t) (h : Through g U s e u) : (ray g s e u).1 ∈ K := by
    let ui : Hy ℝ := min (max (min si ti) u) (max si ti)
    have hm : Ev (ui ∈ uIcc si ti) :=
      Ev.of_forall ⟨le_min (le_max_left ..) inf_le_sup, min_le_right ..⟩
    have ht' : Near (𝓝 u) ui := by
      have hl := ((hs.tendsto.min ht.tendsto).max (tendsto_const_nhds (x := u))).min
        (hs.tendsto.max ht.tendsto)
      rw [max_eq_right hu.1, min_eq_left hu.2] at hl
      exact hl
    apply hK.isClosed.mem_of_tendsto (near_ray hl hs he ht' h).tendsto.fst_nhds
    filter_upwards [hi, hm] with i h hm
    simpa [tube] using h.through.mem _ hm

  have hS : (txCLE 3) '' (uIcc s t ×ˢ K) ⊆ U := by
    rintro _ ⟨⟨u, x⟩, ⟨-, hx⟩, rfl⟩
    exact hU (show tx u x ∈ tube K by simpa [tube])
  have h := trap_compact ((isCompact_uIcc.prod hK).image (txCLE 3).continuous)
    (fun _ hz => hl.regular _ (hS hz)) hl.op hS
    isPreconnected_uIcc left_mem_uIcc right_mem_uIcc hd hem
    (fun u hu h => ⟨(u, _), ⟨hu, hh u hu h⟩, rfl⟩)
  refine ⟨⟨h.lives, fun u hu => ?_⟩, hv⟩
  simpa [tube] using hh u hu (h.sub hu)

private theorem strong_flow
    (hl : BaseLimit uf (@gi) g U) (ht : TendsCOn 2 uf (@gi) g U)
    (h : Through g U s e t) :
    TendsCAt 1 uf (fun _ => inputs (ray gi)) (inputs (ray g)) (s, e, t) ∧
      ∀ᶠ y in uf ×ˢ 𝓝 (s, e, t), y.2 ∈ (rays (@gi y.1)).flowSet :=
  h.lives.tends le_rfl (by decide) (fun _ hu => ht _ (h.mem _ hu))
    (fun _ hu => hl.eventually_regular _ (h.mem _ hu))

private theorem lite
    (hl : BaseLimit uf (@gi) g U) (ht : TendsCOn 2 uf (@gi) g U) :
    Lite uf (@gi) g U :=
  ⟨hl, fun _ h => (strong_flow hl ht h).2,
    fun _ h => (strong_flow hl ht h).1.of_le (by decide)⟩

private theorem near_gain
    (hl : BaseLimit uf (@gi) g U) (hc : TendsCOn 2 uf (@gi) g U)
    (h : Through g U s e t)
    (hs : Near (𝓝 s) si) (he : Near (𝓝 e) ei) (ht : Near (𝓝 t) ti) :
    Near (𝓝 (gain g s e t)) (gain gi si ei ti) := by
  have hp : TendsCAt 1 uf (fun _ => inputs (pRay gi)) (inputs (pRay g)) (s, e, t) :=
    (strong_flow hl hc h).1.andThen (cd_normed h.lives.finish.2).tendsCAt
  exact ((tends_phaseD (k := 0) hp).tendsto_apply
    (hs.tendsto.prodMk_nhds (he.tendsto.prodMk_nhds ht.tendsto))).norm

theorem tracks
    (hK : IsCompact K)
    (hl : Lite uf (@gi) g U)
    (hc : full = true → TendsCOn 2 uf (@gi) g U)
    (hU : tube K ⊆ U) :
    Tracks full K gi g := by
  intro si ei ti s e t hs he ht hi
  have hb := block_limit hK hl hU hs he ht hi
  have h := hb.through.mono hU
  have hr := near_ray hl hs he ht h
  refine ⟨hb, near_charge ?_ (fun hf => near_gain hl.toBaseLimit (hc hf) h hs he ht) ?_⟩
  · have hm : Near (𝓝 (mult g s e t)) (mult gi si ei ti) :=
      (continuous_rad.continuousAt.tendsto.comp he.tendsto.snd_nhds).div
        (continuous_rad.continuousAt.tendsto.comp hr.tendsto.snd_nhds)
        (rad_pos_iff.mpr h.lives.finish.2).ne'
    exact hm.tendsto.log h.lives.mult_pos.ne'
  · intro hf
    exact near_gain hl.toBaseLimit (hc hf) h.p_rev ht
      ((cd_normed (n := 0) h.lives.finish.2).continuousAt.tendsto.comp hr.tendsto) hs

theorem tracks_of_lite
    (hK : IsCompact K)
    (hl : Lite uf (@gi) g U) (hU : tube K ⊆ U) :
    Tracks false K gi g :=
  tracks hK hl (by simp) hU

theorem rate_of_test {p : ℝ}
    (hK : IsCompact K) (hr : ∀ z ∈ tube K, Regular g z)
    (hp : 0 < p) (he : Bichar.shift p g = g)
    (hν : 0 < ν) (ht : Test full ν g K) :
    Rate full ν g K := by
  let U := {z | Regular g z}
  have hc : TendsCOn 2 uf (fun _ => g) g U := fun _ hz => hz.cd.tendsCAt
  have hl : BaseLimit uf (fun _ => g) g U :=
    ⟨isOpen_iff_mem_nhds.mpr (fun _ hz => hz.eventually), fun _ hz => hz,
      fun _ hz => tendsto_snd.eventually hz.eventually, hc.of_le (by decide)⟩
  exact ev_const.mp (rate_transfer_periodic hK hν hp (ev_const.mpr he)
    (tracks hK (lite hl hc) (fun _ => hc) hr) ht)

private theorem ev_lite {P : ℝ}
    (hh : Freq ν g K) (hK : IsCompact K)
    (hP : 0 < P) (hp : Ev (Bichar.shift P gi = gi))
    (hl : Lite uf (@gi) g U) (hu : tube K ⊆ U) :
    Ev (Freq ν gi K) := by
  simp only [freq_iff_rate] at hh ⊢
  exact rate_transfer_periodic hK hh.pos hP hp (tracks_of_lite hK hl hu) hh.test

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Freq.of_trapped {K' : Set (V 3)} {p : ℝ} (h : Freq ν g K)
    (hK' : IsCompact K') (hr : ∀ z : V 4, sp z ∈ K' → Regular g z)
    (hp : 0 < p) (he : Bichar.shift p g = g)
    (ht : ∀ s e, (∀ t, Through g {z | sp z ∈ K'} s e t) → e.1 ∈ K) :
    Freq ν g K' := by
  rw [freq_iff_rate] at h ⊢
  refine rate_of_test hK' hr hp he h.pos (fun s e hb => h.test s e (fun t =>
    ⟨⟨(hb t).lives, fun u _ => ?_⟩, (hb t).unit⟩))
  simp only [tube, mem_ofPred, sp_tx]
  exact ht u (pRay g s e u) (fun v => ((hb u).change (hb v)).through)

end Chamber

/-! ## Cylinder applications -/
open Chamber

open Timer
variable {full b : Bool} {ν : ℝ} {k p : ℕ} {g : Hy Fabric} {h : Fabric}
variable {P : Fabric → Prop}

theorem shift_echo (he : Echo p h) (c : Ch) :
    Bichar.shift (Cyl.shift p) (back c h) = back c h :=
  funext (he.back c)

private theorem ma_lite [ChangeAPI] (hh : Ma ν h)
    (hp : 0 < p) (he : Ev (Echo p g))
    (hl : Lite uf (fun _ => met g) (met h) X) :
    Ev (Ma ν g) := by
  have hb : Ev (Base g) := by
    refine stable_base_met (n := 0) hp fun k => ⟨h, hh.base, fun x hx =>
      (hl.metric x hx).congr ?_ .rfl⟩
    filter_upwards [tendsto_fst.eventually he] with y hy
    rw [met, met, hy.int_mul]
  have hc (b : Bool) : Ev (Freq ν (back (chamber b) g) (core b)) :=
    ev_lite (core_ma hh b) (compact_core b) (shift_pos (Int.natCast_pos.mpr hp))
      (he.mono fun h => shift_echo h _) (lite_back hl _) (fun _ hx => core_face hh.base hx)
  filter_upwards [hb, hc false, hc true] with i hb hi hd
  exact ⟨hb, hi, hd⟩

theorem back_rc (b : Bool) (h : Fabric) (j : ℤ) :
    back (chamber b) (recenter j h) =
      Bichar.shift (sign b * Cyl.shift j) (back (chamber b) h) := by
  funext z
  rw [Bichar.shift, back_shift, ← sign, ← mul_assoc, sign_sign, one_mul, exp_shift]
  rfl

private theorem freq_rc (b : Bool) (hf : Freq ν (back (chamber b) h) (core b)) (j : ℤ) :
    Freq ν (back (chamber b) (recenter j h)) (core b) := by
  rw [back_rc, freq_iff_rate]
  exact (freq_iff_rate.mp hf).shift _

private theorem calm_rc (b : Bool) (hf : Calm ν (back (chamber b) h) (core b)) (j : ℤ) :
    Calm ν (back (chamber b) (recenter j h)) (core b) := by
  rw [back_rc, calm_iff_rate]
  exact (calm_iff_rate.mp hf).shift _

private theorem tracks_back [ChangeAPI] (b : Bool) (hh : Base h)
    (ht : TendsCOn 2 uf (@g) h X) :
    Tracks full (core b) (back (chamber b) g) (back (chamber b) h) :=
  tracks (compact_core b)
    (lite_back (lite (baseLimit_met hh.good ht) (tendsCOn_met ht)) _)
    (fun _ x _ => tendsCOn_back (by decide) ht _ x (mem_univ _))
    (fun _ hx => core_face hh hx)

private theorem ev_calm [ChangeAPI] (b : Bool) (hh : Calm ν (back (chamber b) h) (core b))
    (hb : Base h) (hp : 0 < p) (he : Ev (Echo p g))
    (ht : TendsCOn 2 uf (@g) h X) :
    Ev (Calm ν (back (chamber b) g) (core b)) := by
  simp only [calm_iff_rate] at hh ⊢
  exact rate_transfer_periodic (compact_core b) hh.pos (shift_pos (Int.natCast_pos.mpr hp))
    (he.mono fun h => shift_echo h _) (tracks_back b hb ht) hh.test

private theorem ev_rate_ends [ChangeAPI] (b : Bool)
    (h : ∀ j : Hy ℤ, ∃ h : Fabric, Base h ∧ TendsCOn 2 uf (fun _ => recenter j g) h X ∧
      (Near atTop |j| → Rate full ν (back (chamber b) h) (core b))) :
    Ev (Rate full ν (back (chamber b) g) (core b)) := by
  have hν : 0 < ν := by
    obtain ⟨n, hn, _⟩ := overspill (fun _ => True) (fun _ => ev_const.mpr trivial)
    obtain ⟨_, _, _, hp⟩ := h n
    refine (hp ?_).pos
    simp only [Nat.abs_cast]
    exact tendsto_natCast_atTop_atTop.comp hn
  have hp := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  apply rate_transfer_ends_lattice (compact_core b) hν hp
  intro j
  let j' : Hy ℤ := if b then j else -j
  obtain ⟨u, hb, ht, hr⟩ := h j'
  have hj : Near atTop |j| → Near atTop |j'| := by cases b <;> simp [j']
  refine ⟨back (chamber b) u, (tracks_back b hb ht).congr ?_, fun e => (hr (hj e)).test⟩
  apply Ev.of_forall
  intro i
  rw [back_rc]
  cases b <;> simp [j', Cyl.shift]

private theorem ev_rate [ChangeAPI] (b : Bool) (h : Modeled P g)
    (hP : ∀ h, P h → Base h ∧ Rate full ν (back (chamber b) h) (core b)) :
    Ev (Rate full ν (back (chamber b) g) (core b)) := by
  refine ev_rate_ends b fun j => ?_
  obtain ⟨u, hu, ht⟩ := h j
  exact ⟨u, (hP u hu).1, ht, fun _ => (hP u hu).2⟩

/-! ## Building modeled families -/

theorem mod_period (j : Hy ℤ) (hp : 0 < p) :
    ∃ (k : Hy ℤ) (r : ℤ), Ev (j = r + k * p) := by
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  have hm : Ev (j % p ∈ Icc 0 (p : ℤ)) :=
    Ev.of_forall ⟨Int.emod_nonneg _ hp'.ne', (Int.emod_lt_of_pos _ hp').le⟩
  obtain ⟨r, -, hr⟩ := isCompact_Icc.ultrafilter_le_nhds' (ultra.map (fun _ : UIdx => j%p)) hm
  have hr' : Ev (j%p = r) := hr (show {r} ∈ 𝓝 r by simp)
  exact ⟨j / p, r, hr'.mono fun h => by rw [← h, mul_comm, Int.emod_add_mul_ediv]⟩

private theorem of_step
    (hP : StableRecenter P) {q : ℕ} (hq : 0 < q)
    (h : ∀ j : Hy ℤ, ∃ h : Fabric, P h ∧
      TendsCOn 2 uf (fun _ => recenter (j * q) g) h X) :
    Modeled P g := by
  intro j
  obtain ⟨k, r, hk⟩ := mod_period j hq
  obtain ⟨u, hu, ht⟩ := h k
  refine ⟨recenter r u, hP hu r, fun x hx => ?_⟩
  have hx' : dy r x ∈ X := by simpa [Ne] using hx
  have hc : TendsCAt 2 uf (fun _ => recenter r (recenter (k * q) g)) (recenter r u) x :=
    (contDiff_dy r).contDiffAt.tendsCAt.andThen (ht _ hx')
  refine hc.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually hk] with y hy
  rw [hy, recenter_add]

private theorem of_echo (hP : StableRecenter P) (hh : P h)
    (hp : 0 < p) (_he : Echo p h) (he' : Ev (Echo p g))
    (ht : TendsCOn 2 uf (@g) h X) :
    Modeled P g := by
  refine of_step hP hp fun j => ⟨h, hh, fun x hx => (ht x hx).congr ?_ .rfl⟩
  filter_upwards [tendsto_fst.eventually he'] with y hy
  exact (hy.int_mul _ _).symm

private theorem of_cdGauge (hP : StableRecenter P) (hh : P h)
    (hp : 0 < p) (he : Echo p h) (hc : IsCd 2 h)
    (ht : (cdGauge 2).Tendsto (@g) uf h) :
    Modeled P g := by
  refine of_step hP hp fun j => ⟨h, hh, of_cdGauge_tendsto (k := 2) hc (fun ε hε => ?_)⟩
  filter_upwards [ht ε hε] with i hi
  have eh : recenter (j * p) h = h := funext (he.int_mul _)
  have hr := CdBall.recenter hi (j * p)
  rw [map_sub, eh] at hr
  exact hr

theorem dy_center {x : Hy (V 4)} (hx : Ev (x ∈ X)) :
    ∃ j : Hy ℤ, ∃ y ∈ X, Near (𝓝 y) (dy j x) := by
  have hj : Ev (∃ j, dy j x ∈ band 0 (0 + Cyl.shift 1)) := by
    filter_upwards [hx] with i hi
    obtain ⟨k, hk⟩ := exists_dy_mem_band hi 0 zero_lt_one
    exact ⟨_, hk⟩
  obtain ⟨j, hj⟩ := ev_exists.mp hj
  obtain ⟨y, hy, ht⟩ := (isCompact_band ..).ultrafilter_le_nhds'
    (ultra.map (fun _ : UIdx => dy j x)) hj
  exact ⟨j, y, hy.1, ht⟩

private theorem ev_base (h : Modeled Base g) :
    Ev (Base g ∧ ∀ x ∈ X, ContDiffAt ℝ 2 g x) := by
  apply ev_and.mpr
  constructor
  · exact stable_base (n := 2) zero_lt_one fun k => h _
  · refine ev_forall.mpr (fun x => ev_imp.mpr (fun hx => ?_))
    obtain ⟨j, y, hy, ht⟩ := dy_center hx
    obtain ⟨_, _, hu⟩ := h (-j)
    filter_upwards [(tendsto_id.prodMk ht.tendsto).eventually
      ((hu _ hy).eventually_contDiffAt le_rfl (by decide))] with i hi
    have he : recenter (-j) g ∘ dy j = g := by funext z; simp [recenter_apply]
    exact he ▸ hi.comp x (contDiff_dy j).contDiffAt

section
variable [ChangeAPI]

private theorem ev_ma (h : Modeled (Ma ν) g) : Ev (Ma ν g) := by
  have hb := ev_base (h.mono (fun _ h => h.base))
  have hr (b : Bool) := ev_rate b h (fun _ hu => ⟨hu.base, freq_iff_rate.mp (core_ma hu _)⟩)
  filter_upwards [hb, hr false, hr true] with i hb hi hd
  exact ⟨hb.1, freq_iff_rate.mpr hi, freq_iff_rate.mpr hd⟩

private theorem ev_gentle (h : Modeled (Gentle k) g) : Ev (Gentle k g) := by
  have hb := ev_base (h.mono (fun _ h => h.base))
  have hr (b : Bool) := ev_rate b h (fun _ hu => ⟨hu.base, calm_iff_rate.mp (core_gentle hu _)⟩)
  filter_upwards [hb, hr false, hr true] with i hb hi hd
  exact ⟨hb.1, calm_iff_rate.mpr hi, calm_iff_rate.mpr hd⟩

private theorem rate_ends (b : Bool)
    (hb : Base h) (hc : ∀ x ∈ X, ContDiffAt ℝ 2 h x)
    (ht : ∀ j : Hy ℤ, (∀ n : ℤ, Ev (n ≤ |j|)) →
      ∃ u : Fabric, P u ∧ TendsCOn 2 uf (fun _ => recenter j h) u X)
    (hP : ∀ h, P h → Base h ∧ Rate full ν (back (chamber b) h) (core b)) :
    Rate full ν (back (chamber b) h) (core b) := by
  refine ev_const.mp (ev_rate_ends b fun j => ?_)
  by_cases hj : Near atTop |j|
  · obtain ⟨u, hu, ht⟩ := ht j (near_atTop.mp hj)
    exact ⟨u, (hP u hu).1, ht, fun _ => (hP u hu).2⟩
  have hj' := hj
  rw [near_atTop] at hj'
  obtain ⟨k, hk⟩ := not_forall.mp hj'
  have hk' : Ev (j ∈ Icc (-k) k) :=
    (ev_not.mpr hk).mono fun h => abs_le.mp (le_of_not_ge h)
  obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (ultra.map (@j)) hk'
  have e : Ev (j = l) := hl (show {l} ∈ 𝓝 l by simp)
  refine ⟨_, hb.recenter l, fun x hx => ?_, fun p => (hj p).elim⟩
  have c : ContDiffAt ℝ 2 (recenter l h) x :=
    (hc (dy l x) (by simpa [Ne] using hx)).comp _ (contDiff_dy l).contDiffAt
  refine c.tendsCAt.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually e] with z hz
  rw [hz]

/-! ## Annular coordinates and conclusion -/

open World

/-- Damping on an annular region in the E chamber, by spatial coordinate change.
Both frequency and projective derivative versions. -/
theorem rate_e
    (hd : Rate full ν (gd h) coreD) (hb : Base h)
    (hc : ∀ x ∈ X, ContDiffAt ℝ 2 h x) (r : ℝ) :
    Rate full ν (ge h) {x | rad x ∈ Icc 0.115 r} := by
  let K : Set (V 3) := {x | rad x ∈ Icc 0.115 r}
  have hp {x} (hx : x ∈ K) : 0 < rad x := lt_of_lt_of_le (by norm_num) hx.1
  have hm : MapsTo toDisk K coreD := by
    intro x hx
    change rad (toDisk x) ≤ diskRadius 0.115
    rw [rad_toDisk]
    exact diskRadius_strictAntiOn.antitoneOn (by norm_num) (hp hx) hx.1
  have hl := hb.good.live (fun x hx => (hc x hx).contDiffWithinAt)
  refine hd.spatial toDisk ofDisk ?_ ?_ ofDisk_toDisk hm ?_ ?_
  · exact fun _ hx => (contDiffAt_toDisk (rad_pos_iff.mp (hp hx))).of_le (by decide)
  · intro x hx
    have hd : 0 < rad (toDisk x) := by rw [rad_toDisk]; exact diskRadius_pos (hp hx)
    exact (contDiffAt_ofDisk (rad_pos_iff.mp hd)).of_le (by decide)
  · exact (isCompact_rad_le r).of_isClosed_subset
      (isClosed_Icc.preimage continuous_rad) (fun _ hx => hx.2)
  · intro f z hz
    refine ⟨(hl.atlas_at _ (hb.face_e (le_trans (by norm_num) hz.1))).source, ?_, ?_⟩
    · have hd : sp (f z) ∈ core true := by simpa [f, core] using hm hz
      exact (hl.atlas_at _ (core_face hb hd)).source
    · have hc : ContinuousAt (fun x => rad (sp x)) z :=
        (continuous_rad.comp (spCLM 3).continuous).continuousAt
      have he : 1 / 32 < rad (sp z) := lt_of_lt_of_le (by norm_num) hz.1
      filter_upwards [hc.eventually (lt_mem_nhds he)] with x hx
      exact ge_eq_d h hx

end

theorem makeTransferAPI [ChangeAPI] : TransferAPI where
  ev_lite := ev_lite
  ma_lite hh hp _ := ma_lite hh hp
  ev_i hh hb hp _ := ev_calm false hh hb hp
  ev_d hh hb hp _ := ev_calm true hh hb hp
  freq_congr hh he := by
    obtain ⟨b, hb, C, h⟩ := hh
    exact ⟨b, hb, C, freqBound_congr (fun _ hx => (he _ hx).symm) h⟩
  congr hh he := by
    obtain ⟨b, hb, C, h⟩ := hh
    exact ⟨b, hb, C, calmBound_congr (fun _ hx => (he _ hx).symm) h⟩
  spatial hh φ ψ hφ hψ hl hm hK he :=
    calm_iff_rate.mpr ((calm_iff_rate.mp hh).spatial φ ψ
      (fun _ _ => hφ.contDiffAt) (fun _ _ => hψ.contDiffAt.of_le (by decide)) hl hm hK he)
  freq_e hd hb hc r := freq_iff_rate.mpr (rate_e (freq_iff_rate.mp hd) hb hc r)
  stableBase := fun _ h => h.recenter
  stableMa := fun h j => ⟨h.base.recenter j, freq_rc false h.i j, freq_rc true h.d j⟩
  stableGentle := fun h j => ⟨h.base.recenter j, calm_rc false h.i j, calm_rc true h.d j⟩
  of_step := of_step
  of_echo := of_echo
  of_cdGauge := of_cdGauge
  ev_base := ev_base
  ev_ma := ev_ma
  ev_gentle := ev_gentle
  ma_ends hb hc ht := by
    have r (b : Bool) := rate_ends b hb hc ht (fun _ h =>
      ⟨h.base, freq_iff_rate.mp (core_ma h _)⟩)
    exact ⟨hb, freq_iff_rate.mpr (r false), freq_iff_rate.mpr (r true)⟩
  gentle_ends hb hc ht := by
    have r (b : Bool) := rate_ends b hb hc ht (fun _ h =>
      ⟨h.base, calm_iff_rate.mp (core_gentle h _)⟩)
    exact ⟨hb, calm_iff_rate.mpr (r false), calm_iff_rate.mpr (r true)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Damping.makeTransferAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping
