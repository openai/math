module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGearKeeper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Roots
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCountable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Zephyr transfer; Breeze; enclosure laws

Radial faces persist because temporality is open; frequency margins are
a block property (see Damping.Transfer).

Also construction of the chamber frequency geometry at a calibrated
header; and the limiting classification at an enclosure. The latter
is just the DAG classification plus north-south on the red sheet,
evaluated at seams. Cf. Ha1, Hb5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section
open SmoothBranching.Extensions
open scoped RealArith
variable {P : ℝ}

lemma grad_cont {z : V 4} (hz : 0 < rad (sp z)) :
    ContinuousAt (grad radius) z := by
  have h : ContDiffAt ℝ 1 radius z :=
    (contDiffAt_rad (rad_pos_iff.mp hz)).comp z (contDiffAt_id.sp)
  exact (h.grad (k := 0) (by simp)).continuousAt

lemma grad_period : Function.Periodic (grad radius) (tx P 0) := by
  have he : (fun z => radius (tx P 0 + z)) = radius := by
    funext z; simp [radius, sp_add]
  intro z
  rw [add_comm]
  unfold grad pd
  rw [← fderiv_comp_add_left, he]

variable {K : Set (V 3)} {g : Met} {ι : Type} {l : Filter ι}

lemma eventually_all (hp : 0 < P) (hk : IsCompact K)
    {Q : ι → V 4 → Prop} (per : ∀ᶠ i in l, Function.Periodic (Q i) (tx P 0))
    (hx : ∀ z, sp z ∈ K → ∀ᶠ y in l ×ˢ 𝓝 z, Q y.1 y.2) :
    ∀ᶠ i in l, ∀ z, sp z ∈ K → Q i z := by
  let C := (fun y => tx y.1 y.2) '' (Icc 0 (0 + P) ×ˢ K)
  have hc : IsCompact C := (isCompact_Icc.prod hk).image (continuous_fst.tx continuous_snd)
  have h : ∀ᶠ i in l, ∀ z ∈ C, Q i z := by
    apply hc.eventually_all
    rintro _ ⟨⟨t,x⟩,⟨-,hx'⟩,rfl⟩
    exact hx (tx t x) (by rwa [sp_tx])
  filter_upwards [per,h] with i per h z hz
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp (z 0) 0
  rw [← per.zsmul m z]
  let u := z + m • (tx P 0 : V 4)
  refine h u ⟨(u 0,sp u), ⟨⟨hm.1, hm.2.le⟩, ?_⟩, by simp⟩
  simp [u, sp_add, ← Int.cast_smul_eq_zsmul ℝ, sp_smul, hz]

abbrev Time : V 4 := tx 1 0

lemma margin (hp : 0 < P) (hk : IsCompact K) (hpos : ∀ x ∈ K, 0 < rad x)
    (hper : Function.Periodic g (tx P 0))
    (hr : ∀ z, sp z ∈ K → Regular g z)
    (ht : ∀ z, sp z ∈ K → Geometry.RadialAt g z) :
    ∃ d > (0 : ℝ), ∀ z, sp z ∈ K →
      (Cone.ofSlice (g z)).temporal (grad radius z - d • Time) := by
  have h : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ z, sp z ∈ K →
      (Cone.ofSlice (g z)).temporal (grad radius z - d • Time) := by
    apply eventually_all hp hk (.of_forall ?_)
    · intro z hz
      have r := hr z hz
      have hc := r.cd.continuousAt.tendsto.cone_ofSlice r.sliced
        (r.sliced_near.mono fun _ h => h.isSymm)
      have ht' : (Cone.ofSlice (g z)).temporal (grad radius z - (0 : ℝ) • Time) := by
        rw [zero_smul, sub_zero]; exact ht z hz
      exact ((hc.comp tendsto_snd).prodMk_nhds
        (((grad_cont (hpos _ hz)).tendsto.comp tendsto_snd).sub
          (tendsto_fst.smul tendsto_const_nhds))).eventually ht'.eventually
    · intro d z
      dsimp only
      rw [grad_period, hper z]
  exact (((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin)).and (h.filter_mono (nhdsWithin_le_nhds
    (s := Ioi 0)))).exists

lemma prove_inner {a : ℝ} (ha : 0 < a) (hP : 0 < P)
    (hp : Function.Periodic g (tx P 0)) (hK : IsCompact K)
    (hr : ∀ z, sp z ∈ K → Regular g z)
    (h : ∀ z, sp z ∈ K → a ≤ rad (sp z) → Geometry.RadialAt g z)
    {s : ℝ} {e : Phase} (he : ∀ t ≥ s, Through g (sp ⁻¹' K) s e t) :
    rad e.1 < a := by
  have hc := hK.inter_right (isClosed_le (f := fun _ => a) continuous_const continuous_rad)
  obtain ⟨d, hd, hdt⟩ := margin hP hc (fun _ hx => ha.trans_le hx.2) hp
    (fun z hz => hr z hz.1) (fun z hz => h z hz.1 hz.2)
  by_contra! he'
  obtain ⟨M, hM⟩ := (hK.image continuous_rad).bddAbove
  obtain ⟨t, hts, ht⟩ := (eventually_gt_atTop s |>.and
    (eventually_gt_atTop (s + (M-a)/d))).exists
  let x u := (ray g s e u).1
  let z u := tx u (x u)
  have mem u (hu : s ≤ u) : x u ∈ K := by simpa using (he u hu).mem u right_mem_uIcc
  let f u := rad (x u) - (a + d * (u-s))
  have hft : 0 < f t := by
    apply crossing hts
    · exact fun u hu => (continuous_rad.continuousAt.comp
        (he u hu.1).lives.deriv.continuousAt.fst).sub (by fun_prop)
    · intro u hu heq
      have hu' : a ≤ rad (x u) := (sub_eq_zero.mp heq).symm ▸
        le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr hu.1))
      let v := tang (g (z u)) (ray g s e u).2
      have hv : v 0 = 1 := rfl
      have l := (he u hu.1).lives
      have dz : HasDerivAt z v u := (hasDerivAt_id' u).tx l.deriv.fst
      have dx := radial_deriv (ha.trans_le hu') dz
      have ht' := hdt (z u)
        (by rw [show sp (z u) = x u from sp_tx ..]; exact ⟨mem u hu.1, hu'⟩)
        v (tang_causal l.finish.1.sliced l.finish.2)
        (fun ez => one_ne_zero (hv.symm.trans (congrFun ez 0)))
      have tv : Time ⬝ᵥ v = 1 := by simp [Time, tx, dotProduct, Fin.sum_univ_succ, hv]
      rw [sub_dotProduct, smul_dotProduct, tv, smul_eq_mul] at ht'
      exact ⟨_, ht', dx.sub ((((hasDerivAt_id' u).sub_const s).const_mul d).const_add a)⟩
    · simpa [f,x]
  have hu : rad (x t) ≤ M := hM ⟨_, mem t hts.le, rfl⟩
  have hd' := (div_lt_iff₀' hd).mp (lt_sub_iff_add_lt'.mpr ht)
  unfold f at hft
  rarith [hu, hft, hd']

variable {gi : ι → Met} {U : Set (V 4)} {a : ℝ}

lemma temporal_limit (hb : BaseLimit l gi g U)
    (hp : 0 < P) (per : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0))
    (ha : 0 < a) (sub : ∀ z, rad (sp z) = a → z ∈ U)
    {N : V 4 → V 4} (hc : Continuous N)
    (h : ∀ z, rad (sp z) = a → (Cone.ofSlice (g z)).temporal (N (grad radius z))) :
    ∀ᶠ i in l, ∀ z, rad (sp z) = a → (Cone.ofSlice (gi i z)).temporal (N (grad radius z)) := by
  apply eventually_all hp (isCompact_rad_eq _)
  · filter_upwards [per] with i hi z
    dsimp only
    rw [hi z, grad_period]
  · intro z hz
    have zu := sub z hz
    have ht := (hb.metric _ zu).tendsto.cone_ofSlice (hb.regular z zu).sliced
      ((hb.eventually_regular z zu).mono fun _ h => h.sliced.isSymm)
    exact (ht.prodMk_nhds
      ((hc.continuousAt.comp (grad_cont ((show rad _ = a from hz).symm ▸ ha))).tendsto.comp
        tendsto_snd)).eventually (h z hz).eventually

lemma face_limit (hb : BaseLimit l gi g U)
    (hp : 0 < P) (per : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0))
    (ha : 0 < a) (sub : ∀ z, rad (sp z) = a → z ∈ U)
    (h : Face g a) : ∀ᶠ i in l, Face (gi i) a :=
  h.elim (fun x => (temporal_limit hb hp per ha sub continuous_id x).mono (fun _ => .inl))
    (fun x => (temporal_limit hb hp per ha sub continuous_neg x).mono (fun _ => .inr))

lemma basin_limit (hb : BaseLimit l gi g U)
    (hp : 0 < P) (per : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0))
    (sub : sp ⁻¹' K ⊆ U) (h : Basin g K) :
    ∀ᶠ i in l, Basin (gi i) K := by
  obtain ⟨c,d,hc,hcd,hd,rfl,h₁,h₂⟩ := h
  have l₁ : ∀ᶠ i in l, c ≠ 0 → Face (gi i) c := by
    by_cases h : c ≠ 0
    · exact (face_limit hb hp per (hc.lt_of_ne h.symm)
        (fun _ he => sub ⟨he.ge, he.le.trans hcd.le⟩) (h₁ h)).mono fun _ x _ => x
    · exact .of_forall fun _ x => (h x).elim
  have l₂ := face_limit hb hp per (hc.trans_lt hcd)
    (fun _ he => sub ⟨hcd.le.trans he.ge, he.le⟩) h₂
  exact (l₁.and l₂).mono fun _ x => ⟨c,d,hc,hcd,hd,rfl,x⟩

lemma regular_limit (hb : BaseLimit l gi g U)
    (hp : 0 < P) (per : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0))
    (sub : sp ⁻¹' K ⊆ U) (hk : IsCompact K) :
    ∀ᶠ i in l, ∀ z, sp z ∈ K → Regular (gi i) z := by
  refine eventually_all hp hk ?_ fun z hz => hb.eventually_regular z (sub hz)
  filter_upwards [per] with i hi z
  rw [← regular_shift, show shift P (gi i) = gi i from funext hi]

open Damping Ultra

variable {ν ν' : ℝ}

public lemma mild_of_freq (h : Freq ν g K) : Mild K g ν := by
  obtain ⟨b, hb, C, hc⟩ := h
  exact mild_iff.mpr ⟨C, fun _ _ _ ht => hc.mono hb.2.le le_rfl ht⟩

public lemma Mild.freq (h : Mild K g ν) (hn : 0 < ν') (hlt : ν < ν') :
    Freq ν' g K := by
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hn hlt)
  obtain ⟨C,hc⟩ := mild_iff.mp (h.mono Subset.rfl (le_of_max_le_right hb.le))
  exact ⟨b, ⟨(le_max_left ..).trans_lt hb, hb'⟩, C, fun _ _ _ => hc _ _ _⟩

lemma coarsen_lite (h : Lite l gi g U) :
    Coarsens l (fun L => Lite L gi g U) :=
  let a := coarsens_jointly_eventually
    (isLindelof_iff_lindelofSpace.mpr inferInstance) h.eventually_regular
  let b := coarsens_jointly_eventually
    (isLindelof_iff_lindelofSpace.mpr inferInstance) h.lives
  (a.and (h.metric.coarsen.and (b.and h.flow.coarsen))).mono fun _ k =>
    ⟨⟨h.op, h.regular, k.1, k.2.1⟩, k.2.2.1, k.2.2.2⟩

lemma persist_lite [TransferAPI]
    (h : Zephyr P ν g K) (sub : sp ⁻¹' K ⊆ U)
    (hl : Lite l gi g U)
    (hp : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0))
    (hn : 0 < ν') (hlt : ν < ν') :
    ∀ᶠ i in l, Zephyr P ν' (gi i) K := by
  have hP := one_pos.trans_le h.one
  have hK := h.basin.compact
  have hm : ∀ᶠ i in l, Freq ν' (gi i) K := by
    obtain ⟨L, _, hle, hl, hp⟩ := ((coarsen_lite hl).and hp.coarsen).exists
    refine .filter_mono hle (eventually_iff_near.mpr fun i hi => ?_)
    exact (h.mild.freq hn hlt).ev_lite hK hP
      ((hi.tendsto.eventually hp).mono fun _ h => funext h) (hl.reindex hi.tendsto) sub
  filter_upwards [hp, basin_limit hl.toBaseLimit hP hp sub h.basin,
      regular_limit hl.toBaseLimit hP hp sub hK, hm]
    with i hp hb hr hm
  exact ⟨h.one, hb, hp, hr, mild_of_freq hm⟩

lemma face_reverse (hr : ∀ z, rad (sp z) = a → Regular g z)
    (h : Face g a) : Face (reverseMet g) a := by
  rcases h with h|h
  · right
    intro z hz
    have hx : rad (sp (reverseTime z)) = a := by simpa [reverseTime]
    simpa using temporal_rad_reverse (σ := 1) (hr _ hx) (by simpa using h _ hx)
  · left
    intro z hz
    have hx : rad (sp (reverseTime z)) = a := by simpa [reverseTime]
    simpa using temporal_rad_reverse (σ := -1) (hr _ hx) (by simpa using h _ hx)

lemma rev [ChangeAPI] (h : Zephyr P ν g K) : Zephyr P ν (reverseMet g) K := by
  have hr : ∀ z, sp z ∈ K → Regular g (reverseTime z) :=
    fun z hz => h.reg _ (by simpa [reverseTime])
  refine ⟨h.one, ?_, period_reverse h.period,
    fun z hz => regular_reverse (hr z hz), ?_⟩
  · obtain ⟨a,b,ha,hab,hb,rfl,h₁,h₂⟩ := h.shape
    exact ⟨a,b,ha,hab,hb,rfl,
      fun hn => face_reverse (fun _ e => h.reg _ ⟨e.ge,e.le.trans hab.le⟩) (h₁ hn),
      face_reverse (fun _ e => h.reg _ ⟨hab.le.trans e.ge,e.le⟩) h₂⟩
  · obtain ⟨C,hc⟩ := h.mild
    refine ⟨C, fun s t e he => ?_⟩
    obtain ⟨he',heq⟩ := through_reverse (fun z hz =>
      ⟨regular_reverse (hr z hz), hr z hz, .rfl⟩) he
    have k := hc _ _ _ he'
    rw [heq, show -t - -s = -(t - s) from by ring, abs_neg] at k
    simpa [reversePhase] using k

public theorem zephyrAPI [ChangeAPI] [TransferAPI] : ZephyrAPI where
  conformal h _ hp hr he := by
    refine ⟨h.one, h.basin.conformal he, hp, hr, ?_⟩
    obtain ⟨C,hc⟩ := h.mild
    refine ⟨C, fun s t e hx => ?_⟩
    obtain ⟨hx',heq,-⟩ :=
      hx.conformal_closure (le_of_eq h.basin.closure_sp.symm) h.reg (fun z hz => by
        obtain ⟨r,hr,he⟩ := he z hz
        exact ⟨_, inv_pos.mpr hr, by rw [he, inv_smul_smul₀ hr.ne']⟩)
    rw [← heq]
    exact hc _ _ _ hx'
  reverse := rev
  persists_lite h _ _ _ _ sub hl hp := persist_lite h sub hl hp
  persists h _ _ _ _ sub hb ht hp := persist_lite h sub (lite_of_tends hb ht) hp
  radial h ha hP _ _ _ _ sub hb hp := temporal_limit hb hP hp ha sub continuous_id h
  inner := prove_inner

/-! ## Chambers at a header -/

open Cal

lemma radial_of_rising {z : V 4}
    (h : Cyl.Rising (Cone.ofSlice (g z)) z radius) : Geometry.RadialAt g z := by
  intro v hv hn
  rw [grad_dot]
  exact h v hv hn

variable [SiteCore] {φ : Farm} {c : ℝ} {s : Shell}

public lemma i_radial (h : Header φ c s) : Geometry.Radial s.i 0.133 :=
  fun _ he => radial_of_rising (h.base.rad_i (by rw [he]; constructor <;> norm_num))

variable [HeaderWorld] [HeaderFace] [ChangeAPI]

lemma breeze_i (h : Header φ c s) : Zephyr s.P (1.01 / φ.θ.S) s.i disk where
  one := h.pole.long
  shape := basin_disk.mpr (.inl (i_radial h))
  period := h.echo.back .i
  reg _ hz := (h.live.atlas_at _ (h.base.face_i (le_trans hz (by norm_num)))).source
  mild := mild_of_freq (h.ma.i.subset fun x hx =>
    (show rad x ≤ 0.133 from hx).trans (by norm_num))

lemma breeze_e (h : Header φ c s) {a b : ℝ}
    (ha : a ∈ Icc 0.115 0.14) (hb : b ∈ Icc 0.182 0.203) :
    Zephyr s.P (0.001 / φ.θ.S) s.e (shell a b) := by
  have ha' : 0.112 ≤ a := le_trans (by norm_num) ha.1
  have hr z (hz : sp z ∈ shell a b) : Regular s.e z :=
    (h.live.atlas_at _ (h.base.face_e (ha'.trans hz.1))).source
  have hp : Function.Periodic s.e (tx s.P 0) := h.echo.back .e
  refine ⟨h.pole.long, ?_, hp, hr, ?_⟩
  · refine ⟨a,b,le_trans (by norm_num) ha',
      ha.2.trans_lt (lt_of_lt_of_le (by norm_num) hb.1), hb.2.trans_lt (by norm_num),
      rfl, fun _ => Or.inl ?_, Or.inl ?_⟩
    · exact fun _ he => radial_of_rising (h.base.rad_e (by rw [he]; exact ⟨ha',ha.2⟩))
    · exact fun _ he => radial_of_rising (h.base.rad_e_rear (by rwa [he]))
  · refine mild_of_freq (h.freq_e.of_trapped compact_shell hr h.P_pos (funext hp)
      (fun t e he => ?_))
    have hlo : e.1 ∈ shell a b := by simpa using (he t).mem _ left_mem_uIcc
    have hhi : rad e.1 < 0.182 :=
      prove_inner (by norm_num) h.P_pos hp compact_shell hr
        (fun _ hz hx => radial_of_rising (h.base.rad_e_rear ⟨hx,hz.2.trans hb.2⟩))
        (s := t) (fun u _ => he u)
    exact ⟨ha.1.trans hlo.1, hhi.le.trans (le_trans (by norm_num) h.r_lo)⟩

public theorem breezeAPI : BreezeAPI where
  breeze_i := breeze_i
  breeze_e := breeze_e

end

/-! ## Enclosure: exact forward classification -/

namespace Enclosure.OK

open Geometry

variable {e : Enclosure} {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}
  (h : e.OK θ P κ src g r)
include h

lemma sheet_loop {q : ℝ → V 3} {k : ℝ} (ho : e.sheet.Orbit g q)
    (hp : Function.Periodic q P) (hm : e.sheet.m g 0 (q 0) P = Real.exp (k * P)) :
    Loop P g (e.sheet.phase 0 (q 0)) k := by
  have v := h.pole.valid
  constructor
  · intro t
    refine ⟨v.lives .., fun u _ => ?_⟩
    rw [mem_preimage, sp_tx]
    apply interior_disk
    change rad (pRay _ _ _ _).1 < _
    rw [v.invariant, v.rad_phase]
    exact (h.band _ _).2.trans (by norm_num)
  · rw [v.invariant, ho.step]
    simpa using (show e.sheet.phase (0+P) (q (0+P)) = _ by
      rw [hp, h.pole.periodic.phase_period])
  · rw [mul_comm]; exact hm

lemma seam [Pin.RootsAPI] {z : Phase} (hz : z ∈ r.bridges g) :
    Pin.Root g P (interior disk) z ∧ Loop P g z 0 ∧
      z.1 ≠ src.1 ∧ z.1 ≠ e.sink.1 := by
  obtain ⟨n,hn,rfl⟩ := hz
  have hn' : n ∈ e.circuit.nodes := by rw [h.nodes]; exact hn
  have d := h.dag.bridge n hn'
  let z := r.bridge g n
  have gap t : e.sheet.gap (tx t (ray g 0 z t).1) < 0 :=
    h.dag.inside n hn' t
  have root : Pin.Root g P (interior disk) z := by
    refine Pin.Root.of_shot h.pole.periodic.pos h.pole.periodic.metric
      ⟨d.lives, fun u _ => ?_⟩ ?_
    · rw [Pin.cage, mem_preimage, sp_tx]
      have k := gap u
      rw [Sheet.gap, RadGraph.gap_tx, sub_neg] at k
      exact interior_disk (k.trans ((h.band _ _).2.trans (by norm_num)))
    · rw [pRay, d.fixed, normed_eq d.unit]
  have ne x : z.1 ≠ (e.sheet.phase 0 x).1 := by
    intro he
    have k := gap 0
    rw [ray_self, he] at k
    exact k.ne (h.pole.valid.gap_pt _ _)
  rw [h.src_eq]
  exact ⟨root, ⟨root.stays, root.fixed, by simp [mult,d.fixed,d.unit]⟩, ne _, ne _⟩

lemma trapped [Pin.RootsAPI] (z : Phase)
    (hz : ∀ t ≥ 0, Through g (sp ⁻¹' disk) 0 z t) :
    ∃ y, (y = src ∨ y = e.sink ∨ y ∈ r.bridges g) ∧
      Tendsto (fun n : ℕ => pRay g 0 z (n * P)) atTop (𝓝 y) := by
  have he := h.dag.future 0 (normed z)
    (rad_normed (hz 0 le_rfl).lives.start.2) (by
      intro t ht
      rw [through_normed]
      rw [disk_eq] at hz
      exact hz t ht)
  have per := h.pole.periodic
  have top := tendsto_natCast_atTop_atTop.atTop_mul_const per.pos
  rcases he with hs | ⟨i,hi,hy⟩
  · -- North/south dynamics on the sheet.
    let x := angle (normed z).1
    have period : Function.Periodic e.sheet.phase P :=
      fun t => funext (per.phase_period t)
    have ray (n : ℕ) : pRay g 0 z (n * P) =
        e.sheet.phase 0 (e.sheet.step g 0 x (n * P)) := by
      rw [← pRay_normed, (h.pole.valid.defect_eq_zero _ _).mp hs,
        h.pole.valid.invariant, show e.sheet.phase (n * P) = e.sheet.phase 0 by
          simpa using period.nat_mul n 0]
    by_cases hx : x = e.north 0
    · refine ⟨src, .inl rfl, tendsto_const_nhds.congr (fun n => ?_)⟩
      rw [ray, hx, h.pole.ns.sourcePole.orbit.step, h.src_eq]
      simp [show e.north (n * P) = e.north 0 by simpa using h.periodic_north.nat_mul n 0]
    · have hem := h.pole.ns.forward (rad_angle _) hx
      have hu : Tendsto (fun n : ℕ => e.sheet.step g 0 x (n * P)) atTop (𝓝 (e.south 0)) := by
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        obtain ⟨T,hT⟩ := hem _ (half_pos hε)
        filter_upwards [top.eventually (eventually_ge_atTop T)] with n hn
        exact (show e.south (n*P) = e.south 0 by simpa using h.periodic_south.nat_mul n 0) ▸
          lt_of_le_of_lt (hT (n*P) (by simpa)) (half_lt_self hε)
      have hc := h.reg.phase 0 (h.pole.ns.sinkPole.orbit.rad 0)
      exact ⟨e.sink, .inr (.inl rfl),
        (hc.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hu)).congr
          (fun n => (ray n).symm)⟩
  · -- The other possibility is approach to a bridge.
    have hz' : r.bridge g i ∈ r.bridges g := by
      rw [h.nodes] at hi
      exact ⟨i,hi,rfl⟩
    refine ⟨_, .inr (.inr hz'), tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    refine (hy.tends.comp top).congr fun n => ?_
    rw [Function.comp_apply,
      ((h.seam hz').1.repeated per.metric n).fixed, pRay_normed]

lemma prove_laws [Pin.RootsAPI] : e.Laws P κ src g r where
  source_loop := h.src_eq ▸
    h.sheet_loop h.pole.ns.sourcePole.orbit h.periodic_north h.pole.m_src
  sink_loop := h.sheet_loop h.pole.ns.sinkPole.orbit h.periodic_south h.pole.m_sink
  bridge_loop _ hz := (h.seam hz).2.1
  k_gt := (le_add_of_nonneg_right (by positivity)).trans_lt h.pole.numbers.k_lo
  disjoint _ hz := (h.seam hz).2.2
  trapped := h.trapped

end Enclosure.OK

public theorem enclosureAPI [Pin.RootsAPI] : EnclosureAPI where
  laws h := h.prove_laws

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gear.zephyrAPI SmoothBranching.Gear.breezeAPI SmoothBranching.Gear.enclosureAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
