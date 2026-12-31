module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.TurboMetronome
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPalette
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Charts and long staves

Domains, estimates along face clocks, and through-leg closure without short pieces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet

set_option autoImplicit false

-- We deliberately use common ambient assumptions across groups of
-- helper lemmas for these proofs of the parcel API.

set_option linter.unusedSectionVars false

public section
noncomputable section

section
open ZoomCalc Wave Echo Wave.Lab
open Echo.Rays (Dir)
open scoped FastAdd

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [IntegrationTheory]
variable [Channel.Theory]
variable {S : Stage} {T : BandSpec} {x y : K}

/-! ## Domains -/

lemma sect (ht : T.OK) : track T.r ⊆ sector := track_sector ht.r_pos.le

lemma afloat (hs : S.OK) (ht : T.OK) (hx : x ∈ voyage S.w T.r) : Afloat x :=
  voyage_afloat hs.good.w0 ht.r_pos.le hx

lemma sa_cancel (T : BandSpec) (d x) : T.short d (T.toAngle d x) = x := by
  cases d <;> simp [BandSpec.short, BandSpec.toAngle, rho_angle, depth, mul_div_cancel₀ _ T.N_ne]

lemma as_cancel (T : BandSpec) (d) (hx : x ∈ sector) : T.toAngle d (T.short d x) = x := by
  cases d <;> simp [BandSpec.short, BandSpec.toAngle, depth, T.N_ne, angle_rho hx]

lemma reach_c (T : BandSpec) {w} (hw : 0 ≤ w) :
    x ∈ T.reach w .center ↔ HaloLE (w + s 800) (bodyAngle 3) (T.toAngle .center x) := by
  have e : T.floor = T.N * (massUnit * 3) := by unfold BandSpec.floor; ring
  rw [T.reach_center, BandSpec.toAngle, haloLE_angle (by price [hw]) sector_gate, rho_bodyAngle,
    e, ← mul_div_cancel₀ x T.N_ne] -- both x; fix rhs
  rw [HaloLE.mul_left_iff T.N_pos T.N_exact, mul_div_cancel_left₀ _ T.N_ne]
  ring_nf

lemma reach_w (T : BandSpec) {w} :
    x ∈ T.reach w .wall ↔ HaloLE T.r (T.toAngle .wall x) wallAngle := by
  simp only [T.reach_wall, BandSpec.toAngle, HaloLE, sub_zero, sub_sub_cancel]
  exact or_congr (by rw [sub_le_self_iff, le_div_iff₀ T.N_pos, zero_mul])
    (by zprice [T.N_exact])

lemma reach (hs : S.OK) (ht : T.OK) (d) (hx : x ∈ voyage S.w T.r) :
    T.short d x ∈ T.reach S.w d := by
  have a := (afloat hs ht hx).sector
  cases d
  · rw [reach_c T hs.good.w0, as_cancel _ _ a]; exact (mem_voyage.mp hx).1
  · rw [reach_w T, as_cancel _ _ a]; exact (mem_voyage.mp hx).2

/-- Manageable in short coordinates, looser than the allowed buffers. -/
@[expose] def Fits (x : K) : Prop := Price (-(s 447 : ℝ)) x

lemma small (ht : T.OK) (h : Fits x) : High (s 459) (x / T.N) := by
  unfold Fits at h
  zprice [h, T.N_exact, ht.high]

lemma from_reach (hs : S.OK) (ht : T.OK) {d} (hx : x ∈ T.reach S.w d) (h : Fits x) :
    T.toAngle d x ∈ Pulse.voyage S.w T.r := by
  rw [mem_voyage]
  cases d
  · refine ⟨(reach_c T hs.good.w0).mp hx, .le ?_⟩
    rw [BandSpec.toAngle, angle_le sector_wall, rho_wall]
    zprice +sign [small ht h]
  · refine ⟨.le ?_, (reach_w T).mp hx⟩
    rw [BandSpec.toAngle, le_sub_iff_add_le]
    zprice +sign [small ht h, exact_gate, exactPrice_wallAngle, wallAngle_pos]

lemma of_long (ht : T.OK) {w} (hx : x ∈ track T.r) (hl : Low 0 (T.short .center x)) :
    x ∈ voyage w T.r := by
  have hx' := sect ht hx
  rw [BandSpec.short] at hl
  have hl' : Low T.r x := by zprice [hl, T.N_exact, val_rho hx']
  rw [track_eq] at hx
  refine mem_voyage.mpr ⟨.le ?_,hx.2⟩
  rcases hx.1 with pos|h
  · zprice +sign [pos,hl',ht.eps_cost,exact_gate]
  · rw [sub_zero] at h
    zprice [hl',h]

lemma polar_move (hs : S.OK) (ht : T.OK) {p p' : KV 4} {a : ℝ}
    (hp : p ∈ sea S.w T.r) (ha : T.r ≤ a) (hl : Low (a-S.w) (rhoAt p))
    (hm : p' ∈ kBall a p) :
    p' ∈ sea S.w T.r ∧ angleAt p' ∈ kBall a (angleAt p) ∧
      angleAt p' ∈ relBall S.w (angleAt p) ∧ dirAt p' ∈ kBall S.w (dirAt p) := by
  rw [← angleAt_mem_voyage hs.good.w0 ht.r_pos.le] at hp ⊢
  have rr := val_rho (afloat hs ht hp).sector; rw [rho_angleAt] at rr
  rw [kBall_eq_disc] at hm
  have m : High a (angleAt p' - angleAt p) := by zprice [hm,val_angleAt_sub p' p]
  have k : angleAt p' ∈ relBall S.w (angleAt p) :=
    mem_relBall.mpr (by zprice [m,rr,hl])
  exact ⟨voyage_stay_rel hs.good.w0 hp k (m.mono ha),m,k,
    by change High _ ((dirAt p').val - (dirAt p).val); zprice [hm,val_dirAt_sub p' p,hl]⟩

/-! ## Face clocks -/

lemma mean {D : Set K} (hc : D.OrdConnected) {f f' : K → K} (hf : LiftsOn f D)
    (hd : ∀ x ∈ D, HasDifZ f x 1 (f' x)) (hx : x ∈ D) (hy : y ∈ D) :
    ∃ z ∈ D, z ∈ Set.uIcc y x ∧ f x - f y = f' z * (x-y) := by
  have mv {a b} (ha : a ∈ D) (hb : b ∈ D) (h : a < b) :=
    mean_valueZ h (hf.mono (hc.out ha hb)) fun x hx =>
      hd x (hc.out ha hb (Set.Ioo_subset_Icc_self hx))
  rcases lt_trichotomy y x with h|h|h
  · rw [Set.uIcc_of_le h.le]
    obtain ⟨z, hz, e⟩ := mv hy hx h
    have hz' := Set.Ioo_subset_Icc_self hz
    exact ⟨z,hc.out hy hx hz',hz',e⟩
  · subst y
    exact ⟨x,hx,Set.left_mem_uIcc,by simp⟩
  · rw [Set.uIcc_of_ge h.le]
    obtain ⟨z, hz, e⟩ := mv hx hy h
    have hz' := Set.Ioo_subset_Icc_self hz
    exact ⟨z,hc.out hx hy hz',hz',by linear_combination -e⟩

lemma wide (hs : S.OK) (ht : T.OK) : Channel.Wide S.P T.r :=
  hs.good.wide.mono (by price [ht.high])

lemma wid (hs : S.OK) : Channel.Wide S.P (c 160) :=
  hs.good.wide.mono (by price [])

lemma sub (ht : T.OK) : track T.r ⊆ track (c 160) :=
  kThick_anti (by price [ht.high])

lemma radial (hs : S.OK) (σ θ n) (hx : x ∈ track (c 160)) (hy : y ∈ track (c 160)) :
    ∃ e, Price (s 570) e ∧ S.G.face σ θ x n - S.G.face σ θ y n = (σ.val + e) * (x-y) := by
  have lf : LiftsOn (fun x => S.G.face σ θ x n) (track (c 160)) :=
    (hs.cool σ).lifts.comp ((.const θ : LiftsOn ..).pair (.pair .id (.const n))) (fun _ h => h)
  have hh z (hz : z ∈ track (c 160)) : HolAt (fun x => S.G.face σ θ x n) z :=
    ⟨_, ((hs.cool σ).hol (wid hs).broad z hz θ n).comp
      (Hol.pair (.const θ) (.pair .id (.const n))) (fun _ h => ⟨mem_kBall,h,mem_kBall⟩)⟩
  obtain ⟨z,hz,-,e⟩ := mean track_ord lf (fun z h => (hh z h).hasDifZ _) hx hy
  exact ⟨_,hs.radial σ θ z n hz,by simpa using e⟩

lemma face_wall (hs : S.OK) (ht : T.OK) (σ θ x) (hx : x ∈ track T.r)
    (h : Fits (T.short .wall x)) (n) :
    Price (s 459) (T.N * (S.G.face σ θ x n - S.G.face σ θ wallAngle n) +
      σ.val * T.short .wall x) := by
  obtain ⟨e,he,eq⟩ := radial hs σ θ n (sub ht hx) track_wall
  rw [eq]
  suffices Price (s 459) (-e * T.short .wall x) by
    convert this using 1
    rw [BandSpec.short, depth]
    ring
  unfold Fits at h
  zprice [h,he]

lemma val_dir (σ : Dir) : ExactPrice 0 σ.val := by
  cases σ
  · change ExactPrice 0 (1 : K); zprice []
  · change ExactPrice 0 (-1 : K); zprice []

lemma face_center (hs : S.OK) (ht : T.OK) (σ θ x) (hx : x ∈ track T.r)
    (h : Fits (T.short .center x)) (n) :
    Price (s 459) (T.N * (S.G.face σ θ x n - S.G.vertex) - σ.val * T.short .center x) := by
  obtain ⟨e,he,eq⟩ := radial hs σ θ n (sub ht hx) track_zero
  obtain ⟨z,hz,hz',eq'⟩ := mean track_ord lifts_rho (fun _ hz => hasDifZ_rho hz _)
    (sect ht hx) track_zero
  rw [rho_zero, sub_zero, sub_zero] at eq'
  rw [← hs.start σ θ n, eq, BandSpec.short, eq']
  suffices Price (s 459) ((e - σ.val * (rho z / 2)^2) * (T.N * x)) by
    convert this using 1
    ring
  rw [Fits, BandSpec.short] at h
  have hv : valZ x ≤ valZ z := by
    rcases Set.mem_uIcc.mp hz' with ⟨a,b⟩|⟨a,b⟩ <;> zprice +sign [a,b]
  zprice [h,he,T.N_exact,ht.high,val_dir σ,val_rho (sect ht hx),val_rho hz,hv]

theorem charts : ParcelAPI.Charts where
  gate_sub_sea := by rw [show 3/2 * massUnit = massUnit * 3/2 by ring]; exact fun h => shell_sub_sea h
  short_reach hs ht d _ := reach hs ht d
  toAngle_mem hs ht _ _ := from_reach hs ht
  toAngle_short hs ht d _ hx := as_cancel _ d (afloat hs ht hx).sector
  short_toAngle := sa_cancel
  voyage_of_short _ ht _ hx h := of_long ht hx (by zprice +sign [h])
  through_sea hs ht _ ha _ hp hl _ hm := (polar_move hs ht hp ha hl hm).1
  wide_sea hs ht p hp := by
    rw [← angleAt_mem_voyage hs.good.w0 ht.r_pos.le] at hp
    rw [← rho_angleAt]
    zprice [(afloat hs ht hp).low,val_rho (afloat hs ht hp).sector]
  face_center := face_center
  face_wall := face_wall

/-! ## Assembling staves -/

variable [KmanTheory] [GenericTheory]
variable [TorusAPI.SpaceTheory] [TimeTheory] [TimeTestTheory] {σ : Dir}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f g : Rail A}

lemma icc_compact (h : x ≤ y) : CompactZ (Set.Icc x y) := by
  rw [← Set.uIcc_of_le h, ← boxZ_set_k]
  exact MeasureZ.Finite.compact_set

lemma price_compact (p : ℝ) : ∃ s, CompactZ s ∧ ∀ x : K, Price p x → x ∈ s :=
  ⟨_,icc_compact (neg_le_self (mon_pos (p-1)).le), fun x h =>
    ⟨by zprice +sign [h],by zprice +sign [h]⟩⟩

lemma sphere_compact : CompactZ (Set.univ : Set KS2) :=
  compactZ_ksph 2

lemma mk_stave {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (hs : S.OK) (ht : T.OK) (hl : LiftsOn f.eval (Set.univ ×ˢ Channel.belt (track T.r)))
    (hc : ∀ q, Channel.Cool S.P σ T.r (f q))
    (hb : ∀ θ, ∀ x ∈ track T.r, ∀ n, T.string (fun q => f q θ x n)) : Stave S T σ f := by
  refine ⟨LiftsOn.coord_iff.mp hl, ?_,hc,hb⟩
  obtain ⟨_,hu,hu'⟩ := price_compact (-T.β)
  obtain ⟨p,hp⟩ := ((hu.prod (Phase.cube_compact.prod
    ((icc_compact wallAngle_pos.le).prod sphere_compact))).image
      (hl.mono fun _ h => ⟨trivial,subset_kThick h.2.2.1⟩)).exists_price
  refine ⟨p,fun q => (hc q).cost (wide hs ht) ?_⟩
  intro θ x hx n
  have hx' : x ∈ track T.r := subset_kThick hx
  by_cases h : f q θ x n = 0
  · rw [h]; exact .zero
  obtain ⟨k,hk,e⟩ := Phase.reduce θ
  exact hp _ ⟨(q,_,x,n), ⟨hu' q ((hb _ _ hx' _).support q h),e,hx,trivial⟩,
    (hc q).per x hx' n θ k hk⟩

lemma stave_congr (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK)
    (e : ∀ q θ, ∀ x ∈ track T.r, ∀ n, f q θ x n = g q θ x n) : Stave S T σ g := by
  apply withRaw A
  intro R _ _ _ _
  exact mk_stave hs ht
    (hf.lifts.congr (fun _ hz => e _ _ _ hz.2 _))
    (fun q => (hf.cool q).congr (wide hs ht).ready (e q))
    (fun θ x hx n => (funext fun q => e q θ x hx n) ▸ hf.string θ x hx n)

/-! ## Radial widths -/

open Channel

lemma lifts_short (T : BandSpec) (d) : LiftsOn (T.short d) sector := by
  cases d
  · exact LiftsOn.mul (.const _) lifts_rho
  · exact LiftsOn.mul (.const _) (.sub (.const _) .id)

lemma hol_short (T : BandSpec) (d) : Hol (T.short d) sector := by
  cases d
  · exact Hol.mul (.const _) hol_rho
  · exact Hol.mul (.const _) (.sub (.const _) .id)

lemma short_motion (T : BandSpec) (d) (hx : x ∈ sector) (hy : y ∈ sector) :
    valZ (T.short d y - T.short d x) = valZ (y-x) + valZ T.N := by
  cases d
  · rw [BandSpec.short, BandSpec.short, ← mul_sub]; zprice [val_rho_sub hy hx]
  · rw [BandSpec.short, BandSpec.short, ← mul_sub, depth, depth, sub_sub_sub_cancel_left]
    zprice []

lemma step_arc {f : K → K} (ha : Arc f)
    (h : ∀ t ∈ delta, min 0 (valZ (f 0)) < valZ (f t - f 0)) :
    Arc (fun t => K.smoothTransition (f t)) := by
  by_cases hp : Price 0 (f 0)
  · exact ha.smoothTransition (fun t ht => by zprice [hp,h t ht])
  rcases le_total 0 (f 0) with hn|hn
  · exact (Arc.const 1).congr (fun t ht =>
      (K.smoothTransition.one_of_one_le (by zprice +sign [hp,h t ht,hn])).symm)
  · exact (Arc.const 0).congr (fun t ht =>
      (K.smoothTransition.zero_of_nonpos (by zprice +sign [hp,h t ht,hn])).symm)

lemma rise_arc {f : K → K} {X} (hX : Low 0 X) (ha : Arc f)
    (h : ∀ t ∈ delta, min 0 (valZ (f 0)) < valZ (f t - f 0)) :
    Arc (fun t => rise X (f t)) := by
  unfold rise
  simp only [div_eq_mul_inv]
  exact step_arc ((ha.mul (.const X⁻¹)).sub (.const _)) (fun t ht => by
    rw [sub_sub_sub_cancel_right, ← sub_mul]
    zprice [hX,h t ht])

lemma lifts_rise (X) : Lifts (rise X) := by
  unfold rise
  simp only [div_eq_mul_inv]
  exact ((LiftsOn.id.mul (.const X⁻¹)).sub (.const _)).smoothTransition

lemma band_price (hs : S.OK) (ht : T.OK) (σ) (hx : x ∈ track T.r) :
    let v := valZ (band S.P σ (halo S.P T.r) x)
    let r := valZ (mon T.r)
    min r (valZ x) ≤ v ∧ min r (valZ (depth x)) ≤ v := by
  dsimp only [depth, wallAngle]
  have w := wide hs ht
  by_cases hm : x ∈ middle S.P
  · rw [band_middle _ _ hm]
    constructor
    · zprice [w.stride_left σ hm, hs.good.pos, mt w.center_of_price hm.2.1]
    · zprice [w.stride_right σ hm, mt w.edge_of_price hm.2.2]
  rw [band_end _ _ hm]
  rcases w.ready.ends x hx hm with h|h
  · rw [h.halo_rad]
    constructor <;> zprice [w.center_high h, hs.good.pos]
  · rw [w.edge_halo_rad _ h]
    constructor <;> zprice [w.edge_high h]

lemma short_small_move (hs : S.OK) (ht : T.OK) (d) (hx : x ∈ track T.r)
    (hy : y ∈ window x (band S.P σ (halo S.P T.r) x)) :
    min 0 (valZ (T.short d x)) < valZ (T.short d y - T.short d x) := by
  rw [short_motion _ _ (sect ht hx)
    (sect ht ((wide hs ht).ready.window_band σ hx hy))]
  obtain ⟨t,h,rfl⟩ := hy
  rw [add_sub_cancel_left]
  cases d
  · rw [BandSpec.short]
    zprice [T.N_exact, (band_price hs ht σ hx).1,val_rho (sect ht hx),mem_delta.mp h]
  · rw [BandSpec.short]
    zprice [T.N_exact, (band_price hs ht σ hx).2,mem_delta.mp h]

lemma rise_cool (hs : S.OK) (ht : T.OK) (σ d) {X} (hX : Low 0 X) :
    Cool S.P σ T.r (fun _ x _ => rise X (T.short d x)) := by
  refine Color.of_radius (wide hs ht).ready
    (((lifts_short T d).mono (sect ht)).post (lifts_rise X)) (fun x hx =>
    rise_arc hX (hol_short T d ((Arc.const x).add ((Arc.const _).mul Arc.id))
      (fun t h => sect ht ((wide hs ht).ready.window_band σ hx ⟨t,h,rfl⟩))) ?_)
  simp only [mul_zero, add_zero]
  exact fun t h => short_small_move (σ := σ) hs ht d hx ⟨t,h,rfl⟩

/-- Extra width using depth. -/
@[expose] def deep (x : K) : K := mon (c 190) * (K.sin x * K.cos x)

lemma depth_stay (ht : T.OK) (x) (hx : x ∈ track T.r) :
    window x (deep x) ⊆ track T.r := by
  have sec := sect ht hx
  rintro _ ⟨t,h,rfl⟩
  rw [track_eq] at hx ⊢
  have hl : valZ x ≤ valZ (deep x) := by
    unfold deep; zprice [sector_val_sin sec,sector_val_cos sec,sector_price (sector_depth sec)]
  have hr : valZ (wallAngle-x) ≤ valZ (deep x) := by
    change valZ (depth x) ≤ _
    unfold deep; zprice [sector_val_cos sec,sector_val_sin sec,sector_price sec]
  rw [mem_delta] at h
  constructor
  · rcases hx.1 with a|a
    · exact .le (by zprice +sign [hl,h,a])
    · exact Or.inr (by zprice [hl,h,a])
  · rcases hx.2 with a|a
    · exact .le (by beta_reduce; rw [add_comm, ← le_sub_iff_add_le]; zprice +sign [hr,h,sub_nonneg.mpr a])
    · exact Or.inr (by rw [← sub_sub]; zprice [hr,h,a])

lemma deep_end (hs : S.OK) (ht : T.OK) (hx : x ∈ track T.r) (hm : x ∉ middle S.P) :
    window x (deep x) ⊆ window x ((halo S.P T.r).rad x) := by
  have sec := sect ht hx
  have w := wide hs ht
  rintro _ ⟨t,h,rfl⟩
  rw [mem_window (w.broad.low_radius hx hm).ne_zero, add_sub_cancel_left, deep]
  rcases w.ready.ends x hx hm with hc|he
  · rw [hc.halo_rad]
    zprice +sign [mem_delta.mp h,sector_val_sin sec,sector_val_cos sec,
      hs.good.tier.2,sector_price (sector_depth sec)]
  · rw [w.edge_halo_rad _ he]
    change High 0 (_ / (_ + |depth x|))
    zprice +sign [mem_delta.mp h,sector_val_sin sec,sector_val_cos sec,sector_price sec]

lemma joint (hf : Stave S T σ f) {U} (sub : U ⊆ belt (track T.r))
    (h : ∀ q, Hol (f q).flat U) (q) : Hol f.eval (kBall (T.h-T.r) q ×ˢ U) :=
  hol_prod (fun q _ => h q) (fun z hz => (hf.string z.1 _ (sub hz) z.2.2).band.hol q)

lemma on_string {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (hf : Stave S T σ f)
    (θ) (hx : x ∈ track T.r) (n) : Lifts (fun q => f q θ x n) :=
  hf.lifts.comp (.pair .id (.const (θ,x,n))) (fun _ _ => ⟨trivial,hx⟩)

lemma string_q {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (ht : T.OK)
    {f : K → A} (hf : T.string f) (hl : Lifts f) :
    T.string (fun q => q • f q) :=
  .of_off (hf.band.slow_smul (p := -21) hl (fun _ => .id) .id
    (by price [ht.l_sub,ht.span]) (fun _ => by price [ht.l_sub]))
    (fun _ h => by rw [hf.off h, smul_zero])

theorem staves : ParcelAPI.Staves where
  congr := stave_congr
  zero {A} _ _ _ _ _ _ _ σ hs ht :=
    withRaw A fun _ => mk_stave hs ht (.const 0)
      (fun _ => Color.const σ (wide hs ht).ready 0)
      (fun _ _ _ _ => .zero)
  add {A} _ _ _ _ _ _ _ _ _ _ hf hg hs ht :=
    withRaw A fun _ => mk_stave hs ht (hf.lifts.add hg.lifts)
      (fun q => (hf.cool q).add (hg.cool q) (wide hs ht).ready)
      (fun θ x hx n => (hf.string θ x hx n).add (hg.string θ x hx n))
  linear {A} _ _ _ _ _ B _ _ _ _ _ _ _ _ _ hf hs ht L :=
    withRaw A fun _ => withRaw B fun _ => mk_stave hs ht (hf.lifts.linear L)
      (fun q => (hf.cool q).linear (wide hs ht).ready L)
      (fun θ x hx n => (hf.string θ x hx n).linear L)
  smul {A} _ _ _ _ _ _ _ _ _ a hf ha hs ht :=
    withRaw A fun _ => mk_stave hs ht
      ((ha.lifts.comp (.snd .id) (fun _ h => h.2)).smul hf.lifts)
      (fun q => ha.smul (hf.cool q) (wide hs ht).ready)
      (fun θ x hx n => (hf.string θ x hx n).const_smul (a θ x n))
  qsmul {A} _ _ _ _ _ _ _ _ _ hf hs ht :=
    withRaw A fun _ => mk_stave hs ht (LiftsOn.id.fst.smul hf.lifts)
      (fun q => (Color.const _ (wide hs ht).ready q).smul (hf.cool q) (wide hs ht).ready)
      (fun θ x hx n => string_q ht (hf.string θ x hx n) (on_string hf θ hx n))
  angular hs ht hl hb _ ha :=
    mk_stave hs ht
      (hl.comp (.pair (.fst .id) (.snd (.snd (.snd .id)))) (fun _ _ => trivial))
      (fun q => Color.of_angle _ (wide hs ht).ready (hl.comp (.pair (.const q) .id) (fun _ _ => trivial)) (ha q))
      (fun _ _ _ => hb)
  hol hf hs ht q θ x hx n :=
    joint hf (fun _ hz => track_stay hx hz.2.1)
      (fun q => (hf.cool q).hol (wide hs ht).broad x hx θ n) q
  hol_depth {_} _ _ _ _ _ S _ _ _ hf hs ht q θ x hx n := by
    refine joint hf (fun _ hz => depth_stay ht x hx hz.2.1) (fun r => ?_) q
    by_cases hm : x ∈ middle S.P
    · refine ((hf.cool r).hol_middle (wide hs ht).ready x hm θ n).mono
        (Set.prod_mono .rfl (Set.prod_mono
          ((window_sub_disc ?_).trans (disc_sub_window (hs.good.wide.stride_low _ x))) .rfl))
      have sec := sect ht hx
      zprice [sector_val_sin sec,sector_val_cos sec,sector_price sec,sector_price (sector_depth sec)]
    · exact ((hf.cool r).hol_end (wide hs ht).ready x hx hm n).mono
        (Set.prod_mono (Set.subset_univ _) (Set.prod_mono (deep_end hs ht hx hm)
          (kBall_anti (by price [hs.good.pos]))))
  depth_stay := depth_stay
  cool_rise hs ht σ d _ h _ := rise_cool hs ht σ d (by zprice +sign [h])
  cool_rho hs ht σ :=
    Color.of_radius (wide hs ht).ready (lifts_rho.mono (sect ht))
      (fun x hx => hol_rho ((Arc.const x).add ((Arc.const _).mul Arc.id))
        (fun t h => sect ht ((wide hs ht).ready.window_band σ hx ⟨t,h,rfl⟩)))

/-! ## Differentiation -/

lemma string_coeff {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {F : K → K → A}
    (h : ∀ t ∈ delta, T.string (F t)) (l : ∀ t ∈ delta, Lifts (F t))
    (a : ∀ q, Arc (fun t => F t q)) :
    T.string (fun q => coeffZ (fun t => F t q) 1) := by
  apply BandSpec.string.of_off
  · simp only [coeffZ_one]
    exact TimeBand.param_arc (fun t ht => (h t ht).band) l a zero_mem_delta _
  · intro q hq
    exact (coeffZ_congr (g := fun _ => 0) (f := fun t => F t q)
      (Filter.mem_of_superset (disc_mem_nhdsZ 0) (fun x hx =>
        (h x (mem_delta.mpr (by simpa using mem_disc.mp hx))).off hq)) 1).trans
      (by rw [coeffZ_one]; exact difZ_const ..)

lemma dq_arc (ht : T.OK) {F : K → A} (h : T.string F) (q) :
    Arc (fun t => F (q + t • 1)) :=
  h.band.hol q (.line _ _) (fun _ h => kBall_anti ht.h_sub (by
    rw [kBall_eq_disc,mem_disc,add_sub_cancel_left,smul_eq_mul,mul_one]; exact h))

lemma string_dq {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (ht : T.OK) {F : K → A} (h : T.string F) (l : Lifts F) :
    T.string (fun q => difZ F q 1) := by
  have k := string_coeff (F := fun t q => F (q+t • 1))
    (fun t e => h.shift (by zprice [mem_delta.mp e,ht.β_pos]))
    (fun t _ => l.comp (.add .id (.const _)) (fun _ _ => trivial)) (dq_arc ht h)
  simpa only [coeffZ_one,difZ_line] using k

lemma lifts_dq {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (ht : T.OK)
    {X R' : Type} [Reps X R'] {U : Set X} {F : K × X → A}
    (hl : LiftsOn F (Set.univ ×ˢ U))
    (hs : ∀ x ∈ U, T.string (fun q => F (q,x))) {p}
    (hb : ∀ q, ∀ x ∈ U, Price p (F (q,x))) :
    LiftsOn (fun z => difZ (fun q => F (q,z.2)) z.1 1) (Set.univ ×ˢ U) :=
  (lifts_coeffs (s := Set.univ ×ˢ U) (fun _ h => dq_arc ht (hs _ h.2) _)
    (fun _ h _ _ => hb _ _ h.2) (fun _ _ =>
      hl.comp (.pair (.add (.fst .id) (.const _)) (.snd .id)) (fun _ h => ⟨trivial,h.2⟩)) 1).congr
      (fun z _ => by beta_reduce; rw [coeffZ_one]; exact difZ_line (f:=fun q => F (q,z.2)))

lemma stave_dq (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK) : Stave S T σ f.dq := by
  apply withRaw A
  intro R _ _ _ _
  obtain ⟨_,hp⟩ := hf.bound
  refine mk_stave hs ht (lifts_dq ht hf.lifts (fun z h => hf.string z.1 _ h z.2.2)
    (fun q z h => hp q z.1 _ h z.2.2)) (fun q => ?_)
    (fun θ x hx n => string_dq ht (hf.string θ x hx n) (on_string hf θ hx n))
  exact (Color.difZ (wide hs ht).ready (fun t _ => hf.cool (q+t • 1))
      (fun θ x hx n => dq_arc ht (hf.string θ x hx n) q)
      (fun _ _ => hp _) _ zero_mem_delta 1).congr (wide hs ht).ready
        (fun θ x _ n => difZ_line (f := fun q => f q θ x n))

lemma spatial (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK)
    (hc : ∀ q, Cool S.P σ T.r (g q)) (c : K)
    (move : K → Phase × K × KS2 → Phase × K × KS2)
    (l : ∀ t ∈ delta, Lifts (move t))
    (a : ∀ z, Arc (fun t => move t z))
    (m : ∀ t ∈ delta, ∀ z, move t z ∈
      disc 0 z.1 ×ˢ disc T.r z.2.1 ×ˢ kBall (2*S.P.p) z.2.2)
    (e : ∀ q, ∀ z ∈ belt (track T.r),
      Arc (fun t => (f q).flat (move t z)) →
      (g q).flat z = c • coeffZ (fun t => (f q).flat (move t z)) 1) :
    Stave S T σ g := by
  apply withRaw A
  intro R _ _ _ _
  have d t (h : t ∈ delta) :
      Set.MapsTo (move t) (belt (track T.r)) (belt (track T.r)) :=
    fun z hz => track_stay hz (m _ h z).2.1
  have b q z (hz : z ∈ belt (track T.r)) : Arc (fun t => (f q).flat (move t z)) :=
    (hf.cool q).hol (wide hs ht).broad _ hz _ _ (a z) (fun _ h => m _ h z)
  obtain ⟨p,hp⟩ := hf.bound
  have price q z (hz : z ∈ belt (track T.r)) : Price p ((f q).flat z) := hp q _ _ hz _
  apply mk_stave hs ht _ hc
  · intro θ x hx n
    let z := (θ,x,n)
    have hz : z ∈ belt (track T.r) := hx
    change T.string (fun q => (g q).flat z)
    simp only [e _ z hz (b _ z hz)]
    exact (string_coeff (F := fun t q => (f q).flat (move t z))
      (fun _ h => hf.string _ _ (d _ h hz) _)
      (fun _ h => on_string hf _ (d _ h hz) _) (fun q => b q z hz)).const_smul c
  · exact ((LiftsOn.const c).smul (lifts_coeffs
      (s := Set.univ ×ˢ belt (track T.r))
      (fun z h => b z.1 _ h.2)
      (fun z h t ht => price _ _ (d _ ht h.2))
      (fun t ht => hf.lifts.comp (.pair (.fst .id) (.post (.snd .id) (l _ ht)))
        (fun _ h => ⟨trivial,d _ ht h.2⟩)) 1)).congr
        (fun z h => (e _ _ h.2 (b z.1 _ h.2)).symm)

lemma stave_dx (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK) : Stave S T σ f.dx :=
  spatial hf hs ht
    (fun q => (hf.cool q).radialDeriv (wide hs ht).broad ((hf.cool q).bounded (wide hs ht)))
    (mon T.r)⁻¹ (fun t z => (z.1,z.2.1 + t • mon T.r • 1,z.2.2))
    (fun _ _ => .pair (.fst .id)
      (.pair (.add (.fst (.snd .id)) (.const _)) (.snd (.snd .id))))
    (fun z => .pair (.const z.1) (.pair (.line ..) (.const z.2.2)))
    (fun t h z => ⟨mem_kBall,mem_disc.mpr (by simp only [add_sub_cancel_left]; zprice [mem_delta.mp h]),mem_kBall⟩)
    (fun q z _ => difZ_coeff_one (f := fun x => f q z.1 x z.2.2) (mon_pos _).ne')

lemma stave_phase (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK) (v) :
    Stave S T σ (f.dθ v) := by
  obtain ⟨r,hr⟩ := exists_price v
  exact spatial hf hs ht
    (fun q => (hf.cool q).phaseDeriv (wide hs ht).ready ((hf.cool q).bounded (wide hs ht)) v)
    (mon (-r))⁻¹ (fun t z => (z.1 + t • mon (-r) • v,z.2))
    (fun _ _ => .pair (.add (.fst .id) (.const _)) (.snd .id))
    (fun z => .pair (Phase.arc_iff.mpr fun i => .line (z.1 i) ((mon (-r) • v : Phase) i))
      (.const z.2))
    (fun _ h _ => ⟨mem_disc.mpr (by simp only [add_sub_cancel_left]; zprice [mem_delta.mp h,hr]),mem_kBall,mem_kBall⟩)
    (fun q z _ => difZ_coeff_one (f := fun θ => f q θ z.2.1 z.2.2) (mon_pos _).ne')

lemma stave_rot (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK) (i) :
    Stave S T σ (f.rot i) := by
  have h : 0 ≤ 2*S.P.p := by price [hs.good.pos]
  exact spatial hf hs ht
    (fun q => (hf.cool q).kRderiv (wide hs ht).ready ((hf.cool q).bounded (wide hs ht)) i)
    (mon (2*S.P.p))⁻¹ (fun t z => (z.1,z.2.1,Spin.turn i (2*S.P.p) t z.2.2))
    (fun t ht => .pair (.fst .id) (.pair (.fst (.snd .id))
      ((Spin.lifts i h t ht).comp (.snd (.snd .id)) (fun _ _ => trivial))))
    (fun z => .pair (.const _) (.pair (.const _) (Spin.arc i h z.2.2)))
    (fun t ht z => ⟨mem_kBall,mem_kBall,Spin.near i h t ht z.2.2⟩)
    (fun q z _ => difZ_coeff_one (f := fun y => f q z.1 z.2.1 (KSph.toSph y)) (mon_pos _).ne')

/-! ## Integration -/

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma lifts_act {s : Spool} (h : s.OK) {X Y : Type} [Reps X Y] {U : Set X} {F : K × X → A}
    (l : LiftsOn F (Set.univ ×ˢ U)) :
    LiftsOn (fun z => s.act (fun t => F (t,z.2)) z.1) (Set.univ ×ˢ U) :=
  h.liftsOn (F := fun z : K × X => fun t => F (t,z.2)) (u:=Prod.fst) (U:=Set.univ ×ˢ U)
    (l.comp (.pair (.snd .id) (.snd (.fst .id))) (fun _ h => ⟨h.2,h.1.2⟩)) (.fst .id)

lemma color_act {s : Spool} (h : s.OK) {P : Plan} {D : Reach} (hr : Ready P D)
    (l : LiftsOn f.eval (Set.univ ×ˢ belt D.dom)) (c : ∀ q, Color P σ D (f q)) (q) :
    Color P σ D (fun θ x n => s.act (fun t => f t θ x n) q) := by
  refine (Color.integralZ (μ := Spool.sheet) hr ?_ (fun z _ =>
    (Color.const _ hr (s.amp z)).smul (c (q - s.step z)) hr)).congr hr (fun θ x hx n => ?_)
  · exact (h.amp.comp (.fst .id) (fun _ h => h.1)).smul (l.comp
      (.pair (.sub (.const q) (h.step.comp (.fst .id) (fun _ h => h.1))) (.snd .id))
      (fun _ h => ⟨trivial,h.2⟩))
  · exact (h.integral (l.comp (.pair .id (.const (θ,x,n))) (fun _ h => ⟨h,hx⟩)) q).symm

lemma string_lop (ht : T.OK) {F : K → A} (h : T.string F) (l : Lifts F) :
    T.string (lop (-21) F) :=
  .of_off (h.band.via_lop l _) (fun _ hn =>
    lop_eq_zero (fun _ he => h.off (by zprice +sign [he,ht.buffer.1,hn])))

lemma stave_pre (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK) : Stave S T σ f.pre := by
  apply withRaw A
  intro R _ _ _ _
  refine mk_stave hs ht ?_ ?_ (fun θ x hx n =>
    string_lop ht (hf.string θ x hx n) (on_string hf θ hx n))
  · have l := lifts_act (lopSpool_ok (-21)) hf.lifts
    rw [lopSpool_act] at l
    exact l
  · intro q
    have c := color_act (lopSpool_ok (-21)) (wide hs ht).ready hf.lifts hf.cool q
    rw [lopSpool_act] at c
    exact c

lemma string_integral {X Y : Type} [Reps X Y] {μ : MeasureZ X} [μ.Finite] {F : X → K → A}
    (lf : LiftsOn (Function.uncurry F) (μ.set ×ˢ Set.univ)) (hf : ∀ x ∈ μ.set, T.string (F x)) :
    T.string (fun q => ∫ᶻ x, F x q ∂μ) :=
  .of_off (.integral lf (fun x hx => (hf x hx).band)) (fun _ h =>
    (integralZ_congr' (g := fun _ => 0) (fun x hx => (hf x hx).off h)).trans (integralZ_zero μ))

end

lemma stave_prim (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK) (d : Dock) :
    Stave S T σ (fun q => Channel.prim d.home (f q)) := by
  apply withRaw A
  intro R _ _ _ _
  have ha : d.home ∈ track T.r := by cases d; exact track_zero; exact track_wall
  have hm : d.home ∉ middle S.P := by
    cases d
    · exact (center_zero S.P).not_middle
    · exact (edge_wall S.P).not_middle
  refine mk_stave hs ht ?_ (fun q => (hf.cool q).prim (wide hs ht).bridge _ ha hm) ?_
  · exact liftsOn_boxZ (s := Set.univ ×ˢ belt (track T.r)) (f := fun z y => f z.1 z.2.1 y z.2.2.2)
      (.const d.home) LiftsOn.id.snd.snd.fst
      (hf.lifts.comp
        (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd.fst
          (.pair LiftsOn.id.snd LiftsOn.id.fst.snd.snd.snd)))
        (fun _ hz => ⟨hz.1.1,box_set_sub track_ord ha hz.1.2 hz.2⟩))
  · intro θ x hx n
    have d := box_set_sub track_ord ha hx
    exact string_integral (hf.lifts.comp
      (.pair (.snd .id) (.pair (.const θ) (.pair (.fst .id) (.const n))))
      (fun _ hz => ⟨trivial,d hz.1⟩)) (fun _ hy => hf.string θ _ (d hy) n)

section Euler
open scoped KArith
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {p : ℝ} {g : K → A}

/-- A simple pole costs nothing against a lifted integral, including
if we integrate right from the pole (use boundedness and displace it). -/
lemma unit_euler (l : LiftsOn g unitZ.set) (h : ∀ y ∈ unitZ.set, Price p (y • g y)) :
    Price p (integralZ unitZ g) := by
  obtain ⟨b,hb⟩ := (unitZ.compact_set.image l).exists_price
  let e := mon (p-b)
  have he : 0 < e := mon_pos _
  have m : Set.MapsTo (fun y => y + -e) (Set.uIcc e (1+e)) unitZ.set := by
    rw [unitZ_set_k, Set.uIcc_of_le (by karith)]
    exact fun y ⟨a,b⟩ => ⟨by beta_reduce; karith [a],by beta_reduce; karith [b]⟩
  have eq := boxZ_translate (a:=e) (b:=1+e) (t:=-e) (f:=g)
    (by rw [add_neg_cancel,add_neg_cancel_right]; exact l)
  rw [add_neg_cancel,add_neg_cancel_right] at eq
  change Price p (integralZ (boxZ 0 1) g)
  rw [← eq]
  apply price_euler he (add_pos zero_lt_one he) (l.comp (.add .id (.const _)) m)
  intro y hy
  rw [show y • g (y+-e) = (y+-e) • g (y+-e) + e • g (y+-e) by rw [← add_smul, neg_add_cancel_right]]
  exact (h _ (m hy)).add ((Price.mon _).smul (hb _ ⟨_,m hy,rfl⟩) |>.mono (by price []))

lemma euler_from {D : Set K} (o : D.OrdConnected) (l : LiftsOn g D)
    {a} (ha : a ∈ D) (h : ∀ z ∈ D, Price p ((z - a) • g z)) (hx : x ∈ D) :
    Price p (integralZ (boxZ a x) g) := by
  have d := box_set_sub o ha hx
  rw [boxZ_eq_unitZ (l.mono d),Cart.content_k,← integralZ_smul]
  have b : Lifts (Cart.boxMap a x) := by
    rw [funext (boxMap_formula a x)]
    exact .add (.const _) (.mul (.const _) .id)
  apply unit_euler ((LiftsOn.const _).smul (l.comp (b.mono (Set.subset_univ _))
    (fun _ hz => d (Cart.mapsTo_boxMap _ _ hz))))
  intro y hy
  rw [smul_smul,mul_comm,show (x-a)*y = Cart.boxMap a x y - a by
    rw [boxMap_formula,add_sub_cancel_left]]
  exact h _ (d (Cart.mapsTo_boxMap _ _ hy))

lemma euler_any {D : Set K} (o : D.OrdConnected) (l : LiftsOn g D)
    {a} (ha : a ∈ D) (h : ∀ z ∈ D, Price p ((z - a) • g z)) (hx : x ∈ D) (hy : y ∈ D) :
    Price p (integralZ (boxZ x y) g) := by
  rw [eq_sub_of_add_eq' (prim_split o l ha hx hy).symm]
  exact (euler_from o l ha h hy).sub (euler_from o l ha h hx)

lemma price_track (ht : T.OK) (l : LiftsOn g (track T.r))
    (h : ∀ x ∈ track T.r, Price p ((K.sin x * K.cos x) • g x))
    (hx : x ∈ track T.r) (hy : y ∈ track T.r) :
    Price p (integralZ (boxZ x y) g) := by
  let a := wallAngle / 2
  have hl : 0 < a := half_pos wallAngle_pos
  have hr : a ≤ wallAngle := (half_lt_self wallAngle_pos).le
  have ha : a ∈ track T.r := subset_kThick ⟨hl.le,hr⟩
  have ea : ExactPrice 0 a := by unfold a; zprice [exactPrice_wallAngle]
  suffices P : ∀ x ∈ track T.r, Price p (integralZ (boxZ a x) g) by
    rw [eq_sub_of_add_eq' (prim_split track_ord l ha hx hy).symm]
    exact (P _ hy).sub (P _ hx)
  intro x hx
  rcases le_total x a with e|e
  · refine euler_any (track_ord.inter Set.ordConnected_Iic)
      (l.mono Set.inter_subset_left) ⟨track_zero,hl.le⟩ ?_ ⟨ha,le_rfl⟩ ⟨hx,e⟩
    rintro z ⟨hz,he⟩
    have sec := sect ht hz
    have d : a ≤ depth z := by unfold depth; change z ≤ a at he; unfold a at *; karith [he]
    zprice +sign [sector_val_sin sec,sector_val_cos sec,d,ea,hl,h z hz]
  · refine euler_any (track_ord.inter Set.ordConnected_Ici)
      (l.mono Set.inter_subset_left) ⟨track_wall,hr⟩ ?_ ⟨ha,le_rfl⟩ ⟨hx,e⟩
    rintro z ⟨hz,he⟩
    have sec := sect ht hz
    have hc := sector_val_cos sec; unfold depth at hc
    change a ≤ z at he
    zprice +sign [sector_val_sin sec,hc,he,ea,hl,h z hz]

end Euler

theorem staveCalculus : ParcelAPI.StaveCalculus where
  dq := stave_dq
  dx := stave_dx
  phase := stave_phase
  rot := stave_rot
  pre := stave_pre
  prim := stave_prim
  price_prim {A} _ _ _ _ _ _ _ _ f hf _ ht _ q θ n hp _ ha _ hx :=
    withRaw A fun _ => price_track ht (g:=fun y => f q θ y n)
      (hf.lifts.comp (.pair (.const q) (.pair (.const θ) (.pair .id (.const n))))
        (fun _ hy => ⟨trivial,hy⟩)) hp ha hx

/-! ## Away from both ends -/

variable [ParcelAPI.StaveCalculus]

/-- Through-support condition in a long leg. -/
@[expose] def Away (T : BandSpec) (x : K) : Prop := ∀ d, 1 ≤ T.short d x

lemma off (hf : Long S T σ f) (hx : x ∈ track T.r) (h : ¬ Away T x) (q θ n) :
    f q θ x n = 0 :=
  not_ne_iff.mp fun hh => h (hf.support q θ x hx n hh)

lemma mk_long (hf : Stave S T σ f)
    (h : ∀ q θ, ∀ x ∈ track T.r, ∀ n, ¬ Away T x → f q θ x n = 0) :
    Long S T σ f :=
  ⟨hf,fun q θ x hx n => not_imp_comm.mp (h q θ x hx n)⟩

lemma long_dx (hf : Long S T σ f) (hs : S.OK) (ht : T.OK) : Long S T σ f.dx := by
  apply mk_long (hf.toStave.dx hs ht)
  intro q θ x hx n h
  obtain ⟨d,hd⟩ := not_forall.mp h
  have pos := sub_pos.mpr (not_le.mp hd)
  obtain ⟨p,hp⟩ := exists_exact pos.ne'
  refine (difZ_congr (g := fun _ => 0)
    (Filter.mem_of_superset (disc_mem_nhdsZ (max T.r (p + T.r))) ?_) 1).trans (difZ_const ..)
  intro y hy
  have m := mem_disc.mp hy
  have y' := track_stay hx (m.mono (le_max_left ..))
  have hm := short_motion T d (sect ht hx) (sect ht y')
  exact off hf y' (fun ha => by zprice +sign [hp,pos,m,hm,T.N_exact,sub_le_sub_right (ha d) (T.short d x)]) q θ n

def Mult (S : Stage) (T : BandSpec) (σ : Dir) (g : K → K) : Prop :=
  ∃ a, Cool S.P σ T.r a ∧ ∀ θ, ∀ x ∈ track T.r, Away T x → ∀ n, a θ x n = g x

variable [ParcelAPI.Staves]

lemma by_mult (hf : Long S T σ f) (hs : S.OK) (ht : T.OK) {g} (hg : Mult S T σ g) :
    Long S T σ (fun q θ x n => g x • f q θ x n) := by
  obtain ⟨_,hc,e⟩ := hg
  refine (hf.smul hc hs ht).congr hs ht (fun q θ x hx n => ?_)
  by_cases h : Away T x
  · rw [e θ x hx h]
  · simp only [off hf hx h q θ n, smul_zero]

lemma home (T : BandSpec) (d) : T.short d d.home = 0 := by
  cases d <;> simp [BandSpec.short,Dock.home,rho_zero,depth]

lemma Away.ne (h : Away T x) (d : Dock) : x ≠ d.home :=
  fun e => not_le.mpr zero_lt_one (by simpa only [e,home] using h d)

lemma lamp (hs : S.OK) (ht : T.OK) (σ) (d : Dock) :
    ∃ g, Cool S.P σ T.r g ∧ (∀ θ n, g θ d.home n = (0 : K)) ∧
      ∀ θ x, Away T x → ∀ n, g θ x n = 1 :=
  ⟨_,rise_cool hs ht σ d (X:=1/2) (by zprice []),
    fun _ _ => rise_zero (by norm_num) (by rw [home]; norm_num),
    fun _ _ h _ => rise_one (by norm_num) (by norm_num; exact h d)⟩

lemma left_mults (hs : S.OK) (ht : T.OK) (σ) :
    Mult S T σ (fun x => x⁻¹) ∧ Mult S T σ (fun x => (K.sin x)⁻¹) ∧
    Mult S T σ (fun x => (rho x)⁻¹) := by
  have h := (wide hs ht).broad
  obtain ⟨_,hc,hz,he⟩ := lamp hs ht σ .center
  refine ⟨⟨_,hc.peel h (.inl (center_zero _)) (fun _ => hz),fun θ x _ ha n => ?_⟩, ?_⟩
  · rw [peel,ite_eq_right (show x ≠ 0 from ha.ne .center),he θ x ha,smul_eq_mul,mul_one,sub_zero]
  have k : Mult S T σ (fun x => (K.sin x)⁻¹) :=
    ⟨_,hc.peelSin h (fun _ => hz),fun θ x _ ha n => by
      rw [peelSin,ite_eq_right (show x ≠ 0 from ha.ne .center),he θ x ha,smul_eq_mul,mul_one]⟩
  refine ⟨k,?_⟩
  obtain ⟨_,hc,he⟩ := k
  have r := h.toReady
  refine ⟨_,(((Color.const σ r 1).add (Color.cos σ r) r).mul
    (Color.const σ r ((2 : K)⁻¹)) r).mul hc r,fun θ x hx ha n => ?_⟩
  rw [he θ x hx ha]
  beta_reduce
  rw [sin_eq (sect ht hx),div_eq_mul_inv,mul_inv_rev,
    mul_inv_cancel_left₀ (mul_ne_zero (one_add_cos_pos (sect ht hx)).ne' (by norm_num))]

lemma right_mults (hs : S.OK) (ht : T.OK) (σ) :
    Mult S T σ (fun x => (depth x)⁻¹) ∧ Mult S T σ (fun x => (K.cos x)⁻¹) := by
  have h := (wide hs ht).broad
  obtain ⟨_,hc,hz,he⟩ := lamp hs ht σ .wall
  constructor
  · exact ⟨_,(hc.peel h (.inr (edge_wall _)) (fun _ => hz)).neg h.toReady,fun θ x _ ha n => by
      rw [peel,ite_eq_right (show x ≠ K.pi/2 from ha.ne .wall),he θ x ha,smul_eq_mul,mul_one,← inv_neg,neg_sub]; rfl⟩
  · exact ⟨_,hc.peelCos h (fun _ => hz),fun θ x _ ha n => by
      rw [peelCos,ite_eq_right (show x ≠ K.pi/2 from ha.ne .wall),he θ x ha,smul_eq_mul,mul_one]⟩

variable {U : BandSpec}

lemma short_mono (freq : T.r ≤ U.r) (h : Away T x) : Away U x := by
  have hl : T.N ≤ U.N := mon_strictAnti.antitone (neg_le_neg freq)
  have k {a} (ha : 1 ≤ T.N * a) : 1 ≤ U.N * a :=
    ha.trans (mul_le_mul_of_nonneg_right hl
      (pos_of_mul_pos_right (zero_lt_one.trans_le ha) T.N_pos.le).le)
  intro d
  cases d
  · exact k (h .center)
  · exact k (h .wall)

theorem longCalculus : ParcelAPI.LongCalculus where
  dx := long_dx
  dq hf hs ht :=
    mk_long (hf.toStave.dq hs ht) (fun q θ x hx n h => by
      simp only [Rail.dq,off hf hx h]; exact difZ_const ..)
  phase hf hs ht v :=
    mk_long (hf.toStave.phase hs ht v) (fun q θ x hx n h => by
      simp only [Rail.dθ,off hf hx h]; exact difZ_const ..)
  rot hf hs ht i :=
    mk_long (hf.toStave.rot hs ht i) (fun q θ x hx n h => by
      simp only [Rail.rot,kRderiv,off hf hx h]; exact difZ_const ..)
  pre hf hs ht :=
    mk_long (hf.toStave.pre hs ht) (fun _ _ _ hx _ h =>
      lop_eq_zero (fun _ _ => off hf hx h _ _ _))
  x_inv hf hs ht := by_mult hf hs ht (left_mults hs ht _).1
  sin_inv hf hs ht := by_mult hf hs ht (left_mults hs ht _).2.1
  rho_inv hf hs ht := by_mult hf hs ht (left_mults hs ht _).2.2
  depth_inv hf hs ht := by_mult hf hs ht (right_mults hs ht _).1
  cos_inv hf hs ht := by_mult hf hs ht (right_mults hs ht _).2
  loosen {A} _ _ _ _ _ _ T _ U _ hf hs _ hu e := by
    apply withRaw A
    intro R _ _ _ _
    have sub : track U.r ⊆ track T.r := kThick_anti e.freq
    exact ⟨mk_stave hs hu
      (hf.toStave.lifts.comp
        (.pair (.mul (.const (mon (U.r - T.r))) (.fst .id)) (.snd .id))
        (fun _ h => ⟨trivial,sub h.2⟩))
      (fun _ => (hf.cool _).weaken e.freq)
      (fun θ x hx n => (hf.string θ x (sub hx) n).loosen e),
      fun _ _ _ hx _ h => short_mono e.freq (hf.support _ _ _ (sub hx) _ h)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.Packet.charts
  SmoothBranching.ADS.Screen.Pulse.Packet.staves
  SmoothBranching.ADS.Screen.Pulse.Packet.staveCalculus
  SmoothBranching.ADS.Screen.Pulse.Packet.longCalculus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet
