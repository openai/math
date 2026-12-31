module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerDelivery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerMenu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Polish.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryFGTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import Mathlib.Tactic.ScopedNS

/-!
# Central insertion and persistence

In ADl we test the chamber offer in its station units, converting to
AF units (as in the calibration), and send its outgoing data out again.
For this exchange (`Delivery`) we just need ordinary qualitative convergence
to the calibration. We obtain the `Nominal` package, including the guide
for reading through the deadline.

We rerun insertion, staying near that nominal core; we use
qualitative stability here too, with arbitrarily small neighborhoods.
This includes openness at the port, and polishing the outgoing solution
near a compactum despite variation of the deadline.

This module ends with one term of the diagonal (`StarStageAPI`),
at the chosen scale-clock model and prescription menu.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open ADS.Star Sweep ADS.Tangent Delivery Ultra

/-! ### Central rescaling, and the exchange -/

namespace Star

/-- Convert port data to the core's length units. -/
def input (f : Shoe) (ℓ : ℝ) : Inp := ⟨-3 * ℓ ^ 2, f.data.scale ℓ⁻¹⟩

/-- Matched physical input and singular core. -/
structure Joined (r : ℕ) (c : Core) (f : Shoe) (ℓ : ℝ) : Prop where
  clean : Clean r c
  valid : f.Valid
  pos : 0 < ℓ
  matched : c.toInp = input f ℓ

end Star

namespace Shoe.Valid

variable [PaneAPI] {f : Shoe} (h : f.Valid)
include h

lemma boot : ∃ D, sheet ⊆ D ∧ f.W.Pane ∞ D := by
  obtain ⟨D, hD, _, hg⟩ := h.good.pane_near h.sub h.relOpen h.temporal h.time
  exact ⟨D, hD, hg⟩

lemma data {z : V 3} (hz : z ∈ interior disk) :
    ContDiffAt ℝ ∞ f.data z ∧ f.data.VacAtΛ (-3) z := by
  obtain ⟨D, hD, hg⟩ := h.boot
  have hz' := hD (mem_image_of_mem (tx 0) (interior_subset hz))
  exact ⟨hg.floor_cd (by simp) hz hz', hg.floor_vac hz hz'⟩

lemma input_valid {ℓ : ℝ} (hℓ : 0 < ℓ) : (input f ℓ).Valid := by
  have aux {z : V 3} (hz : rad z ≤ 0.14) : ∀ᶠ y in 𝓝 z, y ∈ interior disk :=
    isOpen_interior.mem_nhds (mem_interior_disk.mpr (hz.trans_lt (by norm_num)))
  refine ⟨fun hz => (aux hz).mono fun _ hy => Data.contDiffAt_scale (h.data hy).1 _,
    fun hz => (aux hz).mono fun _ hy => ?_⟩
  have he := (h.data hy).2.scale (inv_ne_zero hℓ.ne')
  rw [inv_pow, inv_inv, mul_comm] at he
  exact he

end Shoe.Valid

namespace Star

lemma radClock_bound {z : V 3} (hz : 0.126 < rad z) :
    1 / 4 < World.radClock z := by
  rw [← not_le, World.radClock_le_iff (by norm_num), not_le]
  refine lt_of_le_of_lt ?_ hz
  unfold World.radiusAt World.rim
  exact (mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval
    (by norm_num) (by norm_num)) (by norm_num)).trans (by norm_num)

lemma Core.sec_of_dir (c : Core) (z : V 3) : c.sec (dir z) = c.sec z := by
  by_cases hz : z = 0
  · rw [hz, dir, smul_zero]
  exact c.sec_smul (inv_pos.mpr (rad_pos_iff.mpr hz)) _

namespace Joined

variable {r q : ℕ} {c : Core} {f : Shoe} {ℓ : ℝ} (h : Joined r c f ℓ)
include h

lemma lam : c.lam = -3 * ℓ ^ 2 := congrArg Inp.lam h.matched

lemma data : c.d.scale ℓ = f.data := by
  rw [show c.d = f.data.scale ℓ⁻¹ from congrArg Inp.d h.matched,
    Data.scale_inv_scale _ h.pos.ne']

/-- Fold data in physical scale agree with boot data outside the core. -/
lemma outer {z : V 3} (hz : 0.126 < rad z) :
    c.fold.scale ℓ z = f.data z :=
  (Data.scale_congr (h.clean.leg (radClock_bound hz)) ℓ).trans (congrFun h.data _)

lemma eventually_outer {z : V 3} (hz : 0.126 < rad z) :
    c.fold.scale ℓ =ᶠ[𝓝 z] f.data :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ hy => h.outer hy

variable [PaneAPI] [SecondAPI]

lemma band {z : V 3} (hz : c.sec z - c.b ≤ rad z) (hd : z ∈ interior disk) :
    ContDiffAt ℝ r (c.fold.scale ℓ) z ∧ (c.fold.scale ℓ).VacAtΛ (-3) z := by
  rcases lt_or_ge 0.126 (rad z) with he | he
  · have hh := h.eventually_outer he
    have ⟨hc, hv⟩ := h.valid.data hd
    exact ⟨(hc.of_le (WithTop.coe_le_coe.mpr le_top)).congr_of_eventuallyEq hh, hv.congr hh⟩
  · have ha : z ∈ c.ann := ⟨hz, he.trans (by norm_num)⟩
    have hv := (h.clean.vacuum ha).self_of_nhds.scale h.pos.ne'
    rw [h.lam, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h.pos.ne'), mul_one] at hv
    exact ⟨Data.contDiffAt_scale (h.clean.regular ha) _, hv⟩

lemma coupon (hq : q ≤ r) {x M : ℝ} (hx : 0 < x) (he : ℓ = x * M⁻¹) :
    Coupon q c.b x f c.sec (c.fold.scale M⁻¹) := by
  have eq : (c.fold.scale ℓ).scale x⁻¹ = c.fold.scale M⁻¹ := by
    rw [Data.scale_scale, he, inv_mul_cancel_left₀ hx.ne']
  rw [← eq]
  refine ⟨c.sec_of_dir, h.clean.section_lb,
    fun z => (h.clean.sec_lt_rim z).trans_le (by norm_num [World.rim]),
    fun z hz => (h.clean.sec_cd hz).of_le (Nat.cast_le.mpr (by omega)), ?_,
    fun z hz => Data.scale_congr (h.outer hz.1) _⟩
  intro z hz
  have ⟨hc, hv⟩ := h.band hz.1 (mem_interior_disk.mpr hz.2)
  have hv' := hv.scale (inv_ne_zero hx.ne')
  rw [inv_pow, inv_inv, mul_comm] at hv'
  exact ⟨(Data.contDiffAt_scale hc _).of_le (Nat.cast_le.mpr hq), hv'⟩

end Joined

namespace Row.Valid
variable [CoreKit] {q : ℕ} {row : Row} (h : row.Valid q)
include h

lemma seed_disk {z : V 3} (hz : rad z ≤ 0.14) :
    row.leg.seed.d.scale row.mass =ᶠ[𝓝 z] row.sample.d := by
  have hz' : rad z < 0.2 := hz.trans_lt (by norm_num)
  refine (continuous_rad.continuousAt.eventually (gt_mem_nhds hz')).mono fun y hy =>
    (Data.scale_congr (h.sample_match.launch (le_of_lt hy)) _).trans ?_
  rw [Data.scale_inv_scale _ h.sample_match.pos.ne']

lemma input_tends {x : Hy ℝ} {f : Hy Shoe}
    (hx : Near (𝓝 0) x)
    (ht : ∀ z : V 3, rad z ≤ 0.14 →
      TendsCAt ∞ uf (fun i => (@f i).data.scale (@x i)⁻¹) row.leg.seed.d z) :
    Inp.Tends uf (fun i => input (@f i) (@x i * row.mass⁻¹)) row.sample.toInp where
  lam := by
    rw [h.zero]
    have hx' : Tendsto (@x) uf (𝓝 0) := hx
    simpa only [input, zero_mul, sq, mul_zero] using
      ((hx'.mul_const row.mass⁻¹).pow 2).const_mul (-3)
  data z hz := by
    have hd := Data.tendsCAt_scale (ht z hz) (tendsto_const_nhds (x := row.mass))
    refine hd.congr (Eventually.of_forall fun ⟨i, y⟩ => ?_) (h.seed_disk hz)
    dsimp only [input]
    rw [Data.scale_scale, mul_inv_rev, inv_inv]

lemma sec {z : V 3} (hz : z ≠ 0) :
    row.leg.sec (sph.toSph z) = row.sample.sec z :=
  (h.sample_match.sec _).trans <|
    (congrArg row.sample.sec (sph.incl_toSph hz)).trans (row.sample.sec_of_dir _)

variable [CoreClean] [PaneAPI] [SecondAPI]

lemma trade {x : Hy ℝ} {f : Hy Shoe} {c : Hy Core}
    (hx : Ev (0 < x))
    (hc : Ev (Joined (q + 50000) c f (x * row.mass⁻¹)))
    (ht : Core.Tends (q + 50000) uf (@c) row.sample) :
    Trade q row.leg row.sample.b x f c.sec (c.fold.scale row.mass⁻¹) := by
  have clean := CoreClean.clean (h.good h.sample)
  have hq := Nat.cast_le (α := ℕ∞ω) |>.mpr (Nat.le_add_right q 50000)
  have lower (θ : sph 2) : 0.08 < row.leg.sec θ - row.sample.b := by
    rw [h.sample_match.sec]
    exact clean.section_lb _
  refine ⟨clean.b_pos, lower, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [h.sec (rad_pos_iff.mp (lt_trans (by norm_num) (h.leg.inner hz)))]
    exact h.sample_match.margin hz
  · filter_upwards [hx, hc, ht.margin] with i hxi hci hbi
    rw [← hbi]
    exact hci.coupon (by omega) hxi rfl
  · intro z hz
    exact ((ht.sec hz).of_le hq).congr (Eventually.of_forall fun _ => rfl)
      ((eventually_ne_nhds hz).mono fun _ h' => (h.sec h').symm)
  · intro z hz
    have hz' : z ≠ 0 :=
      rad_pos_iff.mp (lt_trans (by norm_num) ((lower _).trans_le hz.1))
    rw [h.sec hz'] at hz
    have ha : z ∈ row.sample.ann := hz
    have hd := Data.tendsCAt_scale ((ht.fold ha).of_le hq)
      (tendsto_const_nhds (x := row.mass⁻¹))
    refine hd.congr (Eventually.of_forall fun _ => rfl) ?_
    have hh : rad z < 0.2 := hz.2.trans_lt (by norm_num)
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hh)).mono
      fun y hy => (h.sample_match.fold (le_of_lt hy)).symm

end Row.Valid

/-- Nominal package as input to ordinary stability. -/
structure Nominal (K j q k : ℕ) (r : Scale) (O : Offset)
    (row : Row) (past : Box) (ts : List row.leg.seed.experiment.Test)
    (ℓ : ℝ) (f : Shoe) (o : Offset) (c : Core) (A : Roof) : Prop where
  pos : 0 < r.m
  reply : row.reply c
  join : Joined (q + 50000) c f ℓ
  podium : Podium r O k row.leg.seed.experiment (row.leg.seat past).bound ts f o
  roof : A.Valid j f c.sec (c.fold.scale ℓ)
  score : Score K (k + 1) (row.leg.seat past) r.m f o A

namespace Row.Valid

variable [CoreKit] [CoreClean] [PaneAPI] {q : ℕ} {row : Row} (h : row.Valid q)
include h

lemma perturb_port {c₀ : Core} (hc₀ : row.reply c₀)
    {ℓ : Hy ℝ} {f : Hy Shoe} (hℓ : Ev (0 < ℓ)) (hf : Ev (f.Valid))
    (ht : Inp.Tends uf (fun i => input (@f i) (@ℓ i)) c₀.toInp) :
    ∃ c : Hy Core, Ev (row.reply c) ∧ Ev (Joined (q + 50000) c f ℓ) ∧
      Core.Tends (q + 50000) uf (@c) c₀ := by
  have hu : Ev ((input f ℓ).Valid) := by
    filter_upwards [hf, hℓ] with _ hf hℓ using hf.input_valid hℓ
  obtain ⟨c, hc, hct⟩ := h.toValid.perturb hc₀
    ⟨@UIdx.index, tendsto_atTop.mpr ev_index⟩ hu ht
  refine ⟨@c, hc.mono fun _ => And.left, ?_, hct⟩
  filter_upwards [hf, hℓ, hc] with _ hf hℓ hc
  exact ⟨CoreClean.clean (h.good hc.1), hf, hℓ, hc.2⟩

variable [SecondAPI] [DeliverySlack] [Request] [ScaleClock] [SweepTime] [DeliveryAPI]
open ScaleClock SweepTime

theorem insert {K j : ℕ} (hK : 100 ≤ K) (hj : K + 1000 ≤ j)
    (hd : DeliverySlack.degree K j ≤ q) (hq : j + 1000 ≤ q)
    {past : Box} (hp : row.leg.seed.Quiet past)
    (ts : List row.leg.seed.experiment.Test) :
    Ev (∃ ℓ f o c A, Nominal K j q Request.k R O row past ts ℓ f o c A) := by
  obtain ⟨f, o, hf⟩ := DeliveryAPI.deliver hK hj hd hq h.leg hp ts
  have ht := h.input_tends DeliveryAPI.small hf.tends
  have hℓ : Ev (0 < R.m * row.mass⁻¹) :=
    DeliveryAPI.pos.mono fun hm => mul_pos hm (inv_pos.mpr h.sample_match.pos)
  obtain ⟨c, hr, hc, hct⟩ := h.perturb_port h.sample hℓ (hf.lower.mono fun p => p.valid) ht
  have hA := hf.upper (h.trade DeliveryAPI.pos hc hct)
  filter_upwards [DeliveryAPI.pos, hf.lower, hr, hc, hA] with _ hp hl hr hc hA
  obtain ⟨A, hA, hS⟩ := hA
  rw [Data.scale_scale] at hA
  exact ⟨_, _, _, _, _, hp, hr, hc, hl, hA, hS⟩

end Row.Valid
end Star

/-! ### Preparing for stability at the port and for polishing -/

namespace Wall.Pane

variable [SurfaceAPI] {W : Wall (flat 4)} {U : Set (V 4)} {k n : ℕ∞ω} {x : V 3}

lemma tends_floorData [PaneAPI] (h : W.Pane k U) {ι : Type*} {l : Filter ι}
    {W' : ι → Wall (flat 4)} (h' : ∀ᶠ i in l, (W' i).Pane k U)
    (hx : x ∈ interior disk) (hm : tx 0 x ∈ U)
    (ht : TendsCAt (n + 1) l (fun i => (W' i).h.mat) W.h.mat (tx 0 x))
    (ho : TendsCAt (n + 1) l (fun i => (W' i).Ω) W.Ω (tx 0 x)) :
    TendsCAt n l (fun i => (W' i).floorData) W.floorData x := by
  have hi : tx 0 x ∈ interior U := by
    rw [h.tube.interior_eq]
    exact ⟨hm, mem_interior_tube.mpr (by rwa [sp_tx])⟩
  have hnh := isOpen_interior.eventually_mem hi
  have ee := (tendsto_fst.eventually h').and (tendsto_snd.eventually hnh)
  have tg : TendsCAt (n + 1) l (fun i => (W' i).g.mat) W.g.mat (tx 0 x) :=
    (((ho.pow 2).inv (pow_ne_zero _ (h.pos hi).ne')).smul ht).congr
      (ee.mono fun _ p => congrArg Cone.g (g_cone (p.1.pos p.2)).symm)
      (hnh.mono fun _ p => congrArg Cone.g (g_cone (h.pos p)).symm)
  have good := h.phys.good _ hi
  exact tg.induced (contDiffAt_const.tx contDiffAt_id).tendsCAt
    ((Lor.goodOn_flat.mp h.phys.toGoodOn).2.continuousAt hnh)
    ((good.tendsto_iff (h.time _ hm)).mpr ⟨tg.tendsto,
      ee.mono fun _ p => p.1.phys.good _ p.2,
      ee.mono fun _ p => p.1.time _ (interior_subset p.2)⟩)
    good (h.floor_vac hx hm).pos

end Wall.Pane

lemma sheet_drained {g : Lor (flat 4)} : Drained .unit g sheet :=
  drained_of_zero isCompact_sheet (fun _ hp => mem_disk.mp (sheet_subset_tube hp))
    (by rintro _ ⟨_, _, rfl⟩; simp)

lemma floor_congr {W W' : Wall (flat 4)} (he : W.data (tx 0) = W'.data (tx 0)) :
    EqOn W.floorData W'.floorData (interior disk) := by
  intro x hx
  have h₁ := congrArg (fun d : IData => d.h x) he
  have h₂ := congrArg (fun d : IData => d.k x) he
  simp only [Wall.data, indicator_of_mem hx] at h₁ h₂
  exact Prod.ext h₁ h₂

/-- All-jet control at the port gives smooth stability of physical input
data. For convenience, to avoid tracing the jets along the slice, apply
germ perturbation at the sheet first; ordinary convergence then suffices. -/
lemma tends_boot [SurfaceAPI] [PaneAPI] [Gloss]
    {W : Wall (flat 4)} {S : Hy (Wall (flat 4))}
    (hc : ∀ n, BootChange n W S) {x : V 3} (hx : x ∈ interior disk) :
    TendsCAt ∞ uf (fun i => (@S i).floorData) W.floorData x := by
  refine .infty fun n => ?_
  obtain ⟨U, hs, h⟩ := (hc 0).base
  obtain ⟨D, _, V, hd, hu, _, _, hv, ht⟩ := Gloss.perturb (k := n + 1) h hs
    sheet_drained Subset.rfl (hc _) rfl rfl
  have hd' : RelOpen D tube := by
    obtain ⟨_, hv'⟩ := hv.exists
    exact hv'.1.tube
  have hm := mem_image_of_mem (tx 0) (interior_subset hx)
  have ho : ContDiffAt ℝ (↑n + 1 : ℕ∞ω) W.Ω (tx 0 x) :=
    ((cdAt_iff_contDiffAt (flat 4) line).mp (h.cdNear.cdAt (hs hm))).of_le (by
      rw [← Nat.cast_add_one]
      exact WithTop.coe_le_coe.mpr le_top)
  have to' : TendsCAt (↑n + 1 : ℕ∞ω) uf (fun i => (@V i).Ω) W.Ω (tx 0 x) :=
    ho.tendsCAt.congr ((tendsto_fst.eventually hv).mono fun _ h' =>
      congrFun h'.2.2.2.1.symm _) .rfl
  simp only [Nat.cast_add, Nat.cast_one] at ht
  refine ((h.restrict hu hd').tends_floorData (hv.mono fun h' => h'.1)
    hx (hd hm) (ht _ hm) to').congr ?_ .rfl
  exact ((tendsto_fst.eventually hv).and
    (tendsto_snd.eventually (isOpen_interior.eventually_mem hx))).mono fun _ he =>
      floor_congr he.1.2.1 he.2

namespace Star
namespace Joined

variable [PaneAPI] [SecondAPI]
variable {r : ℕ} {c : Core} {f : Shoe} {ℓ : ℝ}

lemma glossData (h : Joined r c f ℓ) {A : Roof} {n j : ℕ} (hn : n ≤ r)
    (hA : A.Valid j f c.sec (c.fold.scale ℓ))
    {g : Hy Shoe} {c' : Hy Core} (h' : Ev (Joined r c' g ℓ))
    (ht : Core.Tends r uf (@c') c) :
    GlossData n A.W (A.K c.sec) (c'.fold.scale ℓ) f.W g.W := by
  intro x hx
  have he : c.sec x ≤ rad x := by
    simpa only [sp_tx] using hx.1.2
  rcases lt_or_ge 0.126 (rad x) with hext | hin
  · refine Or.inl ⟨_, continuous_rad.continuousAt.eventually (lt_mem_nhds hext), ?_,
      h'.mono fun hh _ hy => (hh.outer hy.1).symm⟩
    rintro y ⟨(hy : 0.126 < rad y), hyd⟩
    have hsec := ((h.clean.sec_lt_rim y).trans
      (lt_trans (by norm_num [World.rim]) hy)).le
    exact ((hA.data _ hyd hsec).eq_of_nhds.trans (h.outer hy)).symm
  · have hd : x ∈ interior disk := mem_interior_disk.mpr (hin.trans_lt (by norm_num))
    have hnz := rad_pos_iff.mp ((h.clean.sec_pos x).trans_le he)
    have hl : c.sec x - c.b < rad x := (sub_lt_self _ h.clean.b_pos).trans_le he
    refine Or.inr ⟨hd, ?_, ?_⟩
    · filter_upwards [((h.clean.sec_cd hnz).continuousAt.tendsto.sub_const c.b).eventually_lt
          continuous_rad.continuousAt.tendsto hl,
        continuous_rad.continuousAt.eventually
          (gt_mem_nhds (hin.trans_lt (by norm_num) : rad x < 0.14)),
        (hA.data _ hd he).eventuallyEq_nhds] with y hy hy' hy''
      have hty := (ht.fold ⟨hy.le, le_of_lt hy'⟩).of_le (Nat.cast_le.mpr hn)
      exact (Data.tendsCAt_scale hty tendsto_const_nhds).congr
        (Eventually.of_forall fun _ => rfl) hy''.symm
    · have hh : ∀ᶠ z in uf ×ˢ 𝓝 x, ((@c' z.1).fold.scale ℓ).VacAtΛ (-3) z.2 := by
        filter_upwards [
          ((ht.sec hnz).tendsto.sub_const c.b).eventually_lt
            (continuous_rad.continuousAt.tendsto.comp tendsto_snd) hl,
          tendsto_snd.eventually (isOpen_interior.eventually_mem hd),
          tendsto_fst.eventually ht.margin, tendsto_fst.eventually h'] with z hz hd hb hj
        exact (hj.band (by rw [hb]; exact hz.le) hd).2
      obtain ⟨_, hI, O, hO, hIO⟩ := mem_prod_iff.mp hh
      exact ⟨O, hO, (eventually_mem_set.mpr hI).mono fun i hi y hy => @hIO (i, y) ⟨hi, hy⟩⟩

end Joined

/-- Ordinary openness lemma. No power-size required. -/
lemma stable_port [PaneAPI] {f : Shoe} (hf : f.Valid) {P : Shoe → Prop}
    (h : ∀ g : Hy Shoe, Ev (g.Valid) →
      (∀ n, BootChange n f.W g.W) → Ev (P g)) :
    ∃ j, ∃ ε > 0, ∀ g : Shoe, g.Valid → f.Close g j ε → P g := by
  by_contra! hn
  let err (i : ℕ) := (1 : ℝ) / (i + 1)
  have he (i : ℕ) : 0 < err i := by unfold err; positivity
  have te : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hv hc hp using fun i => hn i _ (he i)
  suffices hh : Ev (P (g UIdx.index)) by
    obtain ⟨_, hh'⟩ := hh.exists
    exact hp _ hh'
  refine h (g UIdx.index) (Eventually.of_forall fun _ => hv _) fun n =>
    ⟨hf.boot, Eventually.of_forall (fun _ => (hv _).boot),
     Eventually.of_forall (fun _ => (hc _).ring), ?_⟩
  intro ε hε
  have ti : Tendsto (@UIdx.index) uf atTop := tendsto_atTop.mpr ev_index
  filter_upwards [(te.comp ti).eventually (gt_mem_nhds hε), ev_index n] with _ hε' hn x hx
  exact ⟨(jnorm_mono hn).trans_lt (((hc _).metric x hx).trans hε'),
    (jnorm_mono hn).trans_lt (((hc _).omega x hx).trans hε')⟩

lemma Joined.input_tends [PaneAPI] [Gloss] [SurfaceAPI]
    {r : ℕ} {c : Core} {f : Shoe} {ℓ : ℝ} (h : Joined r c f ℓ)
    {g : Hy Shoe} (hc : ∀ n, BootChange n f.W g.W) :
    Inp.Tends uf (fun i => input (@g i) ℓ) c.toInp := by
  rw [h.matched]
  exact ⟨tendsto_const_nhds, fun x hx =>
    Data.tendsCAt_scale (tends_boot hc
      (mem_interior_disk.mpr (hx.trans_lt (by norm_num)))) tendsto_const_nhds⟩

end Star

namespace Insertion

/-! ### Fixing all prescriptions before the diagonal -/

/-- The seat has genuine calibrated readings. -/
lemma valid_seat [Box.NewsAPI] (Q : Quest) {l : Leg} {q : ℕ}
    (hl : l.Valid q) (hq : Q.K + 1000 ≤ q) (hc : l.HasCut)
    {w : Obs.Dials} (hd : l.HasDiary (q + 50000) Q.fw Q.script w)
    {b : Box} (hp : l.seed.Quiet b) :
    ValidSeat Q q (l.seat b) w := by
  have hf : l.box.FoldCalibration ((Q.K + 10 : ℕ) : ℕ∞ω) :=
    Box.NewsAPI.fold_calibration hl.box
      (by exact_mod_cast show Q.K + 10 + 100 ≤ q by omega)
      (WithTop.coe_le_coe.mpr le_top)
  exact
    { seed := ⟨l, b, hq, hl, hc, hp, rfl, hf, Box.NewsAPI.past_calibration hp.1, hd⟩
      eligible := ⟨_, hl.seed, rfl⟩
      cut_cd := hf.cd_last.of_le (Nat.cast_le.mpr (by omega))
      isOpen := hf.isOpen
      signal_cd := hf.tensorAt (by rw [← Nat.cast_add_one, Nat.cast_le]; omega)
      through := fun p hp => hp.trans_lt (hf.last_between (sph.incl_ne_zero p.2)).2
      pos := add_pos b.catchBound_pos (by norm_num) }

/-- Fixed collapse order. -/
def rank (K : ℕ) := K + 10 ^ 40 + 1000 + 10 ^ 40 * K

/-- Guide roof order. -/
def guide (K : ℕ) := glossPrice (rank K + 100) + rank K + 1000

variable [DeliverySlack]

/-- Folded box order. -/
def degree (K : ℕ) := guide K + DeliverySlack.degree K (guide K) + 1000

variable [CoreKit]

/-- Hidden witness accompanying each prescribed seat. -/
def Setup (Q : Quest) (s : Seat) (w : Obs.Dials) : Prop :=
  ∃ (row : Row) (past : Box),
    row.Valid (degree Q.K) ∧ row.leg.HasCut ∧
    row.leg.HasDiary (degree Q.K + 50000) Q.fw Q.script w ∧
    row.leg.seed.Quiet past ∧
    s = row.leg.seat past ∧ ∀ c, row.reply c → Performs Q.fw Q.script w c

def Settings (m : StarMenu) : Prop :=
  m.skyRank = degree ∧
    (∀ K, DialBand (m.fw K) ∧ ∀ f, m.fw K f → f.Valid) ∧
    ∀ Q, Wanted m.fw Q → Setup Q (m.seat Q) (m.dials Q)

variable [Star.API]

lemma exists_settings : ∃ m, Settings m := by
  let fw K := Issues (degree K)
  have hb K : DialBand (fw K) := Star.API.issue (degree K) (by unfold degree; omega)
  have h (Q : Quest) (hQ : Wanted fw Q) : ∃ s w, Setup Q s w := by
    obtain ⟨row, w, hr, hc, hd, hh⟩ := hQ.firmware.2 Q.script hQ.allows hQ.fastA hQ.fastB
    obtain ⟨past, hp⟩ := hr.leg.seed.2
    exact ⟨_, w, row, past, hr, hc, hd, hp, rfl, hh⟩
  have h' (Q : Quest) : ∃ s w, Wanted fw Q → Setup Q s w := by
    by_cases hQ : Wanted fw Q
    · obtain ⟨s, w, hs⟩ := h Q hQ
      exact ⟨s, w, fun _ => hs⟩
    obtain ⟨f, hf⟩ := (hb 100).exists_of
    obtain ⟨Q₀, _, hQ₀⟩ := wanted_nonempty fw 100 le_rfl f hf hf.1
    obtain ⟨s, w, _⟩ := h Q₀ hQ₀
    exact ⟨s, w, fun hh => (hQ hh).elim⟩
  choose seat w hw using h'
  exact ⟨⟨fw, seat, w, degree⟩, rfl, fun K => ⟨hb K, fun _ hf => hf.1⟩, hw⟩

@[instance_reducible] public def selection : StarMenu := exists_settings.choose

@[expose, instance_reducible] public def menu : StarMenu := selection

lemma settings : Settings menu := exists_settings.choose_spec

public theorem menu_ok [Box.NewsAPI] : @MenuOK menu := by
  let := menu
  refine ⟨fun K _ => settings.2.1 K, fun Q hQ => ?_⟩
  obtain ⟨row, past, hr, hc, hd, hp, he, _⟩ := settings.2.2 Q hQ
  rw [he, settings.1]
  exact valid_seat Q hr.leg (by unfold degree guide rank; omega) hc hd hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Insertion.menu SmoothBranching.ADS.Insertion.menu_ok

end Insertion

/-! ### Transport of through-cut readings -/

open Build

lemma Star.Joined.lower {r : ℕ} {c : Core} {ℓ : ℝ} {f g : Shoe}
    (h : Joined r c g ℓ) (hv : f.Valid) (he : g.ring = f.ring)
    {L : Universe} {μ : V 3 → L.M} (hl : g.Lower L μ) :
    IsLower c ℓ L μ f.base :=
  ⟨h.pos, h.lam, hl.mg, hl.cd, hl.maps, hl.injOn, hl.spacelike, hl.after, hl.boundary,
    by rw [funext hl.mark, he, hv.ring_eq],
    fun z hz => (hl.data hz).trans (congrFun h.data.symm z)⟩

lemma Build.IsUpper.dom_le {r : ℕ} {c : Core} {ℓ : ℝ} {b d : sph 2 → ℝ} {A : Upper}
    (h : IsUpper r c ℓ b A d) {q : cyl} (hq : q.1 ∈ Icc (b q.2) (d q.2)) :
    q ∈ A.W.dom {x ∈ A.K | A.u x ≤ 0} := by
  rcases hq.2.lt_or_eq with he | he
  · have hm : q ∈ A.W.dom {x ∈ A.K | A.u x < 0} := by
      rw [h.dom_pre]
      exact ⟨hq.1, he⟩
    refine Wall.dom_mono ?_ hm
    exact fun _ hx => ⟨hx.1, hx.2.le⟩
  · have hm : q ∈ A.W.dom {x ∈ A.K | A.u x = 0} := by
      rw [h.dom_end]
      exact he
    refine Wall.dom_mono ?_ hm
    exact fun _ hx => ⟨hx.1, hx.2.le⟩

namespace Wall

variable [FGAPI] {M N : Mfd 4} {W : Wall M} {X : Wall N} {k : ℕ∞ω} {U D : Set M} {V : Set N}

lemma Imm.eventually_stress {e : M → N} (i : W.Imm X k U V e)
    (h : W.Good k U) (h' : X.Good k V) (hk : 16 ≤ k) {q : cyl} (hq : q ∈ W.dom U) :
    W.stress U =ᶠ[𝓝 q] X.stress V :=
  (h.dom_open.eventually_mem hq).mono fun _ => i.stress_eq h h' hk

lemma Good.eventually_stress (h : W.Good k U) (h' : W.Good k D)
    (hs : U ⊆ D) (hk : 16 ≤ k) {q : cyl} (hq : q ∈ W.dom U) :
    W.stress U =ᶠ[𝓝 q] W.stress D :=
  (h'.emb_id.toImm.restrict hs subset_rfl).eventually_stress h h' hk hq

end Wall

namespace Insertion

/-- Stamps of the k-test lie between the base and the deadline. -/
def Span (x : ℝ) (t b : sph 2 → ℝ) (k : ℕ) : Prop :=
  ∀ {d : sph 2 → ℝ} {q : cyl}, -(k : ℝ) ≤ q.1 → q.1 ≤ moving x t d q.2 →
    (Tangent.stamp x .future t q).1 ∈ Icc (b q.2) (d q.2)

lemma span {x : ℝ} {t b : sph 2 → ℝ} {k : ℕ} (hx : 0 < x)
    (h : ∀ θ, b θ ≤ t θ - x * ((k + 1 : ℕ) : ℝ)) :
    Span x t b k := by
  intro d q hl hu
  change t q.2 + 1 * x * q.1 ∈ Icc _ _
  rw [one_mul]
  constructor
  · refine (h _).trans ?_
    rw [sub_eq_add_neg, ← mul_neg]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((neg_le_neg (Nat.cast_le.mpr (Nat.le_succ k))).trans hl) hx.le)
  · exact (le_sub_iff_add_le').mp ((le_div_iff₀' hx).mp hu)

variable {Q : Quest} {s : Seat} {w : Obs.Dials}
variable {ℓ : ℝ} {k : ℕ} {b : sph 2 → ℝ}

lemma transfer [Wall.FGAPI] {r : ℕ} {c : Core} {A : Upper} {X : Universe} {a : Runaway X}
    {x : ℝ} {t : sph 2 → ℝ}
    (hr : 16 ≤ r)
    (ht : Continuous t)
    (hs : Span x t b k)
    (h : Through (A.W.dom A.U) (A.W.stress A.U) x t a.d s.cut s.B s.signal Q.K k)
    (ha : a.IsCollapse r)
    (hu : IsUpper r c ℓ b A a.d)
    {V : Set (V 4)} (hv : A.W.Good ((r : ℕ∞ω) + 1) V) (hv' : V ⊆ A.U)
    (hv'' : {p ∈ A.K | A.u p ≤ 0} ⊆ V)
    {e} (he : A.W.Emb X.W ((r : ℕ∞ω) + 1) V a.D e) :
    Through (X.W.dom a.D) (X.W.stress a.D) x t a.d s.cut s.B s.signal Q.K k := by
  refine ⟨h.deadline, fun q hl hh => ?_⟩
  obtain ⟨hm, hp⟩ := h.pulse q hl hh
  have hx : Tangent.stamp x .future t q ∈ A.W.dom V :=
    Wall.dom_mono hv'' (hu.dom_le (hs hl hh))
  have hr' : (16 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hr₂ : (2 : ℕ∞ω) ≤ r := le_trans (by decide) hr'
  refine ⟨hm, hp.congr ht ?_ ?_⟩
  · obtain ⟨p, hp, hpx⟩ := hx
    exact ⟨e p, he.face hp, (he.mark hp).trans hpx⟩
  · obtain ⟨j, hj, hf⟩ := ha
    have hW := hf.full.wall.of_le hr₂ (Nat.cast_le.mpr hj)
    exact ((he.toImm.of_le le_self_add).eventually_stress
      (hv.of_le hr₂ le_self_add) hW hr' hx).symm.trans
        (hv.eventually_stress hu.good hv' (hr'.trans le_self_add) hx)

/-- Tail requirement at the port: can glue with any admitted lower
piece, realizing the singular witness with its through-cut reading. -/
def Land (R : Scale) (o : Offset) (Q : Quest) (s : Seat) (w : Obs.Dials) (k : ℕ)
    (g : Shoe) : Prop :=
  ∀ (L : Universe) (μ : V 3 → L.M), g.Lower L μ →
    Incoming L μ (window R.m o s.bound) →
      ∃ X : Universe, X.MG ∧ X.data = L.data ∧ R.Extra k X o Q s w

variable {R : Scale} {O o : Offset} {f : Shoe}

lemma level [PaneAPI] {ts : List s.exp.Test}
    (hp : Podium R O k s.exp s.bound ts f o)
    (h : ∀ g : Hy Shoe, Ev g.Valid → (∀ n, BootChange n f.W g.W) →
      Ev (Land R o Q s w k g)) :
    R.SLevel k O Q s w ts := by
  obtain ⟨j, ε, hε, hj⟩ := stable_port hp.valid h
  obtain ⟨N, hop, hex, hn⟩ := hp.robust j hε
  refine ⟨o, hp.fits, N, hop, hex, fun u hu => ?_⟩
  obtain ⟨⟨g, L, μ, hv, hc, he, hl, hi⟩, hb⟩ := hn u hu
  obtain ⟨X, hX, he', hE⟩ := hj g hv hc L μ hl hi
  have heq := he'.trans he
  obtain ⟨hcomp, hhit⟩ := hb X hX heq
  exact ⟨X, heq, hcomp, hhit, hE⟩

lemma land [CoreKit] [End.API] [Wall.FGAPI]
    {n : ℕ} (hn : rank Q.K ≤ n)
    (ht : Continuous (o .future))
    (hs : Span R.m (o .future) f.base k)
    (hv : f.Valid)
    {c : Core} {g : Shoe}
    (hc : good n c)
    (hobs : Performs Q.fw Q.script w c)
    (hj : Joined n c g ℓ)
    (he : g.ring = f.ring)
    {A : Upper} {d : sph 2 → ℝ}
    (hu : IsUpper (rank Q.K) c ℓ f.base A d)
    (hr : A.W.edgeMap = f.ring)
    (h : Through (A.W.dom A.U) (A.W.stress A.U) R.m (o .future) d s.cut s.B s.signal Q.K k) :
    Land R o Q s w k g := by
  intro L μ hl hi
  have hm (θ : sph 2) : L.mark (μ θ.val) = A.W.mark (tx 0 θ.val) :=
    (hl.mark θ).trans (congrFun (he.trans hr.symm) θ)
  have hk : 30 ≤ rank Q.K := by unfold rank; omega
  obtain ⟨X, a, hX, hd, ha, hw, hb, rfl, V, e, hv, hv', hv'', he⟩ :=
    End.API.collapse hk hn hc hobs (hj.lower hv he hl) hu hm
  exact ⟨X, hX, hd, a, ha, hw, hb _ hi,
    transfer (le_trans (by decide) hk) ht hs h ha hu hv hv' hv'' he⟩

end Insertion

/-! ### Polishing with deadline stability -/

lemma Sweep.Polished.stress [Wall.FGAPI]
    {n k : ℕ} (hn : k + 16 ≤ n)
    {K U D : Set (V 4)} {W : Wall (flat 4)} {W' : Hy (Wall (flat 4))} {d : Hy Data}
    (h : Polished n W K d W' D) (hs : D ⊆ U) (hu : W.Good n U)
    {q : cyl} (hq : q ∈ W.dom K) :
    StressLimit k uf (fun i => (@W' i).stress D) (W.stress U) q := by
  have hg := h.base.toGood
  have hp : W.param D q ∈ K := by
    obtain ⟨p, hp, rfl⟩ := hq
    have he : W.param D (W.mark p) = p :=
      hg.injOn.leftInvOn_invFunOn ⟨h.sub hp.1, hp.2⟩
    exact he.symm ▸ hp.1
  obtain ⟨O, ho, hm, hd⟩ := h.domain
  have hd' := (tendsto_fst.eventually hd).and (tendsto_snd.eventually (ho.eventually_mem (hm hq)))
  have hqd := Wall.dom_mono h.sub hq
  have hkn : (k : ℕ∞ω) + 1 ≤ n := by exact_mod_cast show k + 1 ≤ n by omega
  have ht := Wall.tends_stress hg hqd
    ((h.metric _ hp).of_le (by exact_mod_cast show k + 3 ≤ n by omega))
    ((h.omega _ hp).of_le hkn)
    ((h.param _ hq).of_le hkn)
    (hd'.mono fun _ h' => h'.1 h'.2)
  have he := hg.eventually_stress hu hs (by exact_mod_cast show 16 ≤ n by omega) hqd
  exact ht.congr (Eventually.of_forall fun _ => rfl) he q (cyl.mem q)

namespace Insertion

variable [Wall.FGAPI] {Q : Quest} {s : Seat} {w : Obs.Dials}
variable {f : Shoe} {A : Roof} {k : ℕ} {ℓ : ℝ} {c : Core}
variable {R : Scale} {O o : Offset}

variable {r₀ : ℕ}

lemma stability
    (hv : ValidSeat Q r₀ s w) (hm : 0 < R.m) (ht : Cd (sph 2) line Q.K (o .future))
    (ha : A.Valid (guide Q.K) f c.sec (c.fold.scale ℓ))
    (hs : Score Q.K (k + 1) s R.m f o A)
    {c' : Hy Core} {W : Hy (Wall (flat 4))} {D : Set (V 4)} (hD : D ⊆ A.U)
    (hp : Polished (rank Q.K + 100) A.W (A.K c.sec) (c'.fold.scale ℓ) W D)
    {B : Hy Upper} {d : Hy (sph 2 → ℝ)}
    (hu : Ev (IsUpper (rank Q.K) c' ℓ f.base B d ∧ B.W = W ∧ B.U = D))
    (hd : ∀ θ, TendsMCAt (sph 2) line (rank Q.K) uf (@d) A.deadline θ) :
    Ev (Through (W.dom D) (W.stress D) R.m (o .future) d s.cut s.B s.signal Q.K k) := by
  have hsp : Span R.m (o .future) f.base k := span hm hs.start
  have hk : Q.K ≤ rank Q.K := by unfold rank; omega
  refine stability_through hs.read ht (fun θ => (hd θ).of_le (Nat.cast_le.mpr hk))
    hv.isOpen hv.signal_cd ?_ ?_
  · intro q hl hh
    have hlow : 2 ≤ rank Q.K + 100 := by omega
    have hhigh : rank Q.K + 100 ≤ guide Q.K := by unfold guide; omega
    refine hp.stress (by omega) hD
      (ha.good.of_le (by exact_mod_cast hlow) (Nat.cast_le.mpr hhigh)) ?_
    rw [ha.dom]
    exact hsp hl hh
  · filter_upwards [hu] with i hi q hl hh
    rw [← hi.2.1, ← hi.2.2]
    refine Wall.dom_mono ?_ (hi.1.dom_le (hsp hl hh))
    exact fun _ hx => hi.1.sub hx.1

variable [DeliverySlack] [PaneAPI] [Gloss] [SecondAPI]
variable [CoreKit] [End.API]

variable [Polish.API]

lemma finish_polish
    (hv : ValidSeat Q r₀ s w) (hm : 0 < R.m) (ht : Cd (sph 2) line Q.K (o .future))
    (hj : Joined (degree Q.K + 50000) c f ℓ)
    (ha : A.Valid (guide Q.K) f c.sec (c.fold.scale ℓ))
    (hs : Score Q.K (k + 1) s R.m f o A)
    {g : Hy Shoe} (hg : ∀ n, BootChange n f.W g.W)
    {c' : Hy Core}
    (hj' : Ev (Joined (degree Q.K + 50000) c' g ℓ))
    (hc : Ev (good (degree Q.K + 50000) c'))
    (hw : Ev (Performs Q.fw Q.script w c'))
    (ht' : Core.Tends (degree Q.K + 50000) uf (@c') c) :
    Ev (Land R o Q s w k g) := by
  let t := rank Q.K + 100
  have hlo : 2 ≤ t := by unfold t; omega
  have hlo' : (2 : ℕ∞ω) ≤ glossPrice t := by
    have : 2 ≤ glossPrice t := by unfold glossPrice; omega
    exact_mod_cast this
  have hhi : glossPrice t ≤ guide Q.K := by unfold t guide; omega
  have hhi' : guide Q.K ≤ degree Q.K + 50000 := by unfold degree; omega
  have hk : rank Q.K ≤ degree Q.K + 50000 :=
    le_trans (by unfold guide; omega) hhi'
  have hp := Polish.API.prep (by unfold guide; omega) hhi' hj.valid hj.clean ha
  obtain ⟨V, hsub, hv', hpan⟩ := hp.pane
  have hmke : A.W.edgeMap = f.ring := funext ha.mark
  obtain ⟨D, W, hd, hp⟩ := Gloss.polish hlo (hpan.downgrade hlo' (Nat.cast_le.mpr hhi))
    hsub hp.drained hp.edge (hg _) hmke.symm (hj.glossData (hhi.trans hhi') ha hj' ht')
  obtain ⟨B, d, hu, hd'⟩ : ∃ (B : Hy Upper) (d : Hy (sph 2 → ℝ)),
      Ev (IsUpper (rank Q.K) c' ℓ f.base B d ∧ B.W = W ∧ B.U = D) ∧
      ∀ θ, TendsMCAt (sph 2) line (rank Q.K) uf (@d) A.deadline θ := by
    obtain ⟨B, d, hu, hd'⟩ := Polish.API.upper (r := rank Q.K) (by unfold rank; omega)
      (by unfold t; omega) (by unfold guide; omega) hhi' hj.valid hj.clean ha
      (hj'.mono fun hj' => hj'.clean) ht' hp
    exact ⟨B, d, hu.mono (fun h => ⟨h.1, h.2.1, h.2.2.1⟩), hd'⟩
  have hr := stability hv hm ht ha hs (hd.trans hv') hp hu hd'
  filter_upwards [hj', hc, hw, (hg 0).edge, hp.edge, hu, hr] with
    i hj' hc hw he he' hu hr
  refine land hk ht.continuous (span hm hs.start) hj.valid hc hw hj' he hu.1 ?_ ?_
  · rw [hu.2.1, he', hmke]
  · rwa [hu.2.1, hu.2.2]

/-! ### Singular stage -/

variable [SurfaceAPI] [CoreClean]

lemma nominal
    {row : Row} {past : Box} {ts : List row.leg.seed.experiment.Test}
    (hv : ValidSeat Q r₀ (row.leg.seat past) w)
    (hr : row.Valid (degree Q.K))
    (hw : ∀ c, row.reply c → Performs Q.fw Q.script w c)
    (h : Nominal Q.K (guide Q.K) (degree Q.K) k R O row past ts ℓ f o c A) :
    R.SLevel k O Q (row.leg.seat past) w ts := by
  have ht : Cd (sph 2) line Q.K (o .future) :=
    (h.podium.fits.smooth _).of_le (WithTop.coe_le_coe.mpr le_top)
  refine level h.podium fun g hg hchange => ?_
  obtain ⟨c', hc, hj, ht'⟩ := hr.perturb_port h.reply (Eventually.of_forall fun _ => h.join.pos)
    hg (h.join.input_tends hchange)
  exact finish_polish hv h.pos ht h.join h.roof h.score hchange hj
    (hc.mono fun hc => hr.good hc) (hc.mono fun hc => hw _ hc) ht'

variable [Request] [ScaleClock] [SweepTime] [DeliveryAPI]

lemma stage
    (hK : 100 ≤ Q.K) (hv : ValidSeat Q r₀ s w) (h : Setup Q s w)
    (ts : List s.exp.Test) :
    Ev (ScaleClock.R.SLevel Request.k SweepTime.O Q s w ts) := by
  obtain ⟨row, past, hr, _, _, hp, rfl, hw⟩ := h
  have hj : Q.K + 1000 ≤ guide Q.K := by unfold guide rank; omega
  have hi := hr.insert hK hj (by unfold degree; omega) (by unfold degree; omega) hp ts
  filter_upwards [hi] with _ hi
  obtain ⟨_, _, _, _, _, h⟩ := hi
  exact nominal hv hr hw h

public theorem star_stage [Star.API] [Box.NewsAPI] : @StarStageAPI menu _ _ _ := by
  let := menu
  let := menu_ok
  exact ⟨fun Q h => stage h.order (MenuOK.valid Q h) (settings.2.2 Q h)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Insertion.star_stage

end Insertion

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
