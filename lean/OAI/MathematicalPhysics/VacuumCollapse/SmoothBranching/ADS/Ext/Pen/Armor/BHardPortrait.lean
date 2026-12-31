module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardChirp

/-!
# Portrait of a window

Oscillation, transverse softness and slot motion in one Armor window.
As in bchirp, one tracks the representative rather than swallowing
its fast oscillation into bounds on amplitude regularity. Even after
stripping, variation on the ruling and variation in transverse
directions are treated differently. Mask shift here is small in hard
windows across the broad transverse reach used for stripped softness.

Window inversion setup in either boost. The `roll` at a point
represents the profile along its ruling. It gives both the exact TT
frame and, later, exact transport for a model with the transverse
derivatives deleted.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

section

open PoseChart ZoomCalc DSL Axis
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}

/-! ## Strips -/

theorem strip_here {c : PoseChart} {y} (hy : y ∈ c.domain k) :
    y ∈ strip k (y 3) := ⟨hy.1, mem_disc_self⟩

theorem disc_strip {y u} (hy : y ∈ strip k u) :
    disc (k.w 104000) y ⊆ strip k u := by
  intro z hz
  constructor
  · have hd := High.mono (disc_transverse hz) (show -k.w 113000 ≤ _ by penfee [])
    simpa only [sub_add_cancel] using! hd.add hy.1
  · have hd : High (k.w 104000) (z 3 - y 3) := High.apply hz 3
    simpa only [sub_add_sub_cancel] using! hd.add hy.2

namespace Aim

/-- Aim valid for this job, with input calibrations. -/
structure Job (k : Key) (r : Stave.Gear) (p : Snap s K) (a : Aim s) : Prop
    extends Room k r p a where
  present : a.f.present p a.e a.q
  api : p.SpotAPI k r
  hall : a.Gallery k p
  chamber : Chamber k r p a.e a.q

section
variable {a : Aim s}

local notation "C" => a.chart p
local notation "W" => a.window k p
local notation "Γ" => PoseChart.screen C p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "M" => a.f.model p a.e a.q
local notation "M'" => a.f.adjusted p a.e a.q

theorem job [SpotTheory] [PorchTheory] (hp : p.Built k r) (ha : a.Valid k p) :
    a.Job k r p where
  porch := PorchTheory.porch hp rfl ⟨a.q.r, ha.face⟩ (Flavor.mass hp.fine _) (Flavor.deep _)
  allowed := ha.allowed
  face := ha.face
  funded := hp.funded ha.face
  present := ha.present
  api := hp.spotAPI
  hall := PorchTheory.gallery hp.ready ha.face ha.allowed
  chamber := PorchTheory.chamber hp ha.face

theorem mem_yard {y} (hy : y ∈ (W).S) : y ∈ (C).yard k := (C).domain_sub hy

theorem mem_strip {y} (hy : y ∈ (W).S) : y ∈ strip k (y 3) := strip_here (c := C) hy

theorem rate_strip {y} (hy : y ∈ (W).S) :
    disc (W).rate y ⊆ strip k (y 3) :=
  (disc_anti (k.mono (by decide))).trans (disc_strip (mem_strip hy))

theorem soft {f} (hf : StripSoft k W f) : (W).Soft f :=
  fun _ hy => (hf _ hy).mono (rate_strip hy)

theorem price_e (y) : ExactPrice 0 ((W).e y) := by
  change ExactPrice 0 (a.wave _ _)
  unfold wave
  split
  · exact .phase _
  · exact .wave _

variable (k p a) in
/-- The chirp and its frequency. Compared with adjusted (i.e.,
detuned) pressure; hence estimate even on virtuals. -/
structure Mime : Prop where
  lifts : LiftsOn (W).e (W).S
  hol {y} : y ∈ (W).S → HolAt (W).e y
  dif {y} : y ∈ (W).S → ∀ i, difZ (W).e y (Pi.single i 1) =
    KC.I * (W).n * KC.ofK (a.waveK p y i) * (W).e y
  waveK : (C).Lacquer k (a.waveK p)
  close {y} : y ∈ (C).yard k → Price (k.w 325000) (a.waveK p y - (M').press (G y))

namespace Job

variable (H : a.Job k r p)
include H

theorem built : p.Built k r := H.porch.built

theorem validAim : a.Valid k p := ⟨H.allowed, H.present⟩

theorem move_face {y} (hy : y ∈ (C).yard k) :
    p.face a.e (a.move p y) := H.porch.faces hy _

theorem strip_sub {t} (ht : t ∈ (C).times) :
    strip k t ⊆ (W).S :=
  fun _ hy => ⟨hy.1, (H.porch.bay_sub ht (strip_sub_bay _ _ hy)).2⟩

theorem wide : (W).Wide (W).S :=
  fun _ hy => (rate_strip hy).trans (H.strip_sub hy.2)

/-- Mask through the porch (both boosts). -/
theorem lacquer_mask : (C).Lacquer k (a.mask p) where
  lifts := (H.porch.mask_lifts H.api).comp (lifts_trans _) (fun _ hy => hy.1)
  hol _ := (H.porch.mask_hol _).comp (hol_trans _) (fun _ hy => hy.1)

end Job
end

namespace Job

/-! ## Hard chirps -/

section
variable {e : Bool} {i : s.Lane} {h : Label} {q : Spot} {pin : Bool → K}

local notation "a" => (Aim.mk e (Flavor.hard i h) q pin : Aim s)
local notation "W" => Aim.window a k p
local notation "C" => Aim.chart a p

variable (H : Job k r p ⟨e, .hard i h, q, pin⟩)
include H

theorem live : p.live e i q := H.present

variable {y : K4}

theorem move_live (hy : y ∈ (W).S) :
    p.live e i ((a).move p y) := by
  rw [← walk_move]
  exact (H.chamber.walk_live hy i).mpr H.live

theorem freeze (hy : y ∈ (W).S) :
    p.SpotFreeze e i q ((a).move p y) := by
  rw [← walk_move]
  exact H.chamber.freeze H.live (mem_yard hy) (H.chamber.time_close hy)

theorem e_hard (hy : y ∈ (W).S) :
    (W).e y = p.part e i q h.canon y :=
  H.chamber.wave H.live h pin hy

open Filter in
theorem near_e (hy : y ∈ (W).S) :
    (W).e =ᶠ[nhdsZ y] p.part e i q h.canon :=
  ⟨_, fun _ hz => H.e_hard (H.wide y hy hz)⟩

theorem hard_mime : (a).Mime k p := by
  let T := H.chamber.frequency (H.chamber.cheap i h.canon)
  exact {
    lifts := by
      have hf : LiftsOn (p.part e i q h.canon) (W).S :=
        let hb := (H.chamber.part_lifts i h.canon).comp
          ((LiftsOn.const q.t).pair (show LiftsOn id (W).S from .id)) (fun _ hy => ⟨trivial, mem_yard hy⟩)
        hb
      exact hf.congr fun _ hy => (H.e_hard hy).symm
    hol hy := (H.chamber.part_hol i h.canon (mem_yard hy)).congr (H.near_e hy).symm
    dif hy j := by
      rw [difZ_congr (H.near_e hy), H.e_hard hy]
      exact H.chamber.part_dif i h.canon (mem_yard hy) j
    waveK := T.kx.toLacquer
    close hy := T.near hy
  }

variable {ct cm : K} {f : K4 → KC}

theorem hard_strip (ht : IntK (ct - p.clkT e q)) (hm : IntK (cm - p.clkM e q))
    (hf : p.HSoft k ct cm h f) :
    StripSoft k W f := by
  obtain ⟨g, hp, rfl, hg⟩ := hf
  intro y hy
  let φ (z : K4) := (z, q.t + (C).jump p (PoseChart.trans z))
  let U := strip k (y 3)
  have hφ : Hol φ U := Hol.id.pair ((Hol.const _).add (H.chamber.jump_hol.comp
    (hol_trans U) (fun _ hz => span_sub hz.1)))
  refine ((H.chamber.peel H.live ht (hg e i H.allowed.2) _ hy.2).comp hφ ?_).congr ?_
  · intro z hz
    refine ⟨⟨span_sub hz.1, hz.2⟩, ?_⟩
    change High _ (q.t + _ - q.t)
    rw [add_sub_cancel_left]
    exact (H.chamber.jump_price hz.1).high (by penfee [])
  · intro z _
    let q' := (p.hPose e q.z q.l).walk p z q.t
    change g (p.clkM e q') (p.hit e q') / p.rep e i h q' = _
    unfold q'
    rw [clkM_walk, walk_move i h pin]
    have he := hp (p.clkM e q) (cm - p.clkM e q) (fun _ => hm)
    rw [add_sub_cancel] at he
    rw [he, div_eq_inv_mul]
    rfl

end

/-! ## Mask chirps -/

section

variable {e : Bool} {j : K} {q : Spot} {pin : Bool → K}

local notation "a" => (Aim.mk e (Flavor.mask j) q pin : Aim s)
local notation "W" => Aim.window a k p
local notation "C" => Aim.chart a p

variable (H : Job k r p ⟨e, .mask j, q, pin⟩)
include H

variable {y : K4}

theorem mask_strip {ct} (ht : IntK (ct - p.clkT e q)) {f}
    (hf : p.MSoft k ct j f) :
    StripSoft k W f := by
  intro y hy
  have hs : axis (y 3) ∈ (C).yard k := ⟨by rw [trans_axis]; exact High.zero, hy.2⟩
  have he : p.face e (q.slide (y 3)) := by
    simpa only [move_axis] using! H.move_face hs
  have sub : strip k (y 3) ⊆ row k (k.w 104000) (y 3) :=
    fun _ hz => ⟨span_sub hz.1, hz.2⟩
  refine ((hf e _ he ht).comp ((H.porch.hol_a_row hy.2).mono sub)
    (fun _ hz => H.porch.a_disc (sub hz))).congr (fun z _ => ?_)
  change f ((W).chart z) / KC.wave (j * (q.t - (q.t - (a).mask p z))) = _
  rw [sub_sub_cancel, div_eq_inv_mul]
  rfl

/-- Mask residual after subtracting the affine angle. -/
private def blur (p : Snap s K) (b : Aim s) (z : K4) : K :=
  b.mask p z - (b.chart p).mask p.mill.ratio 0 - p.mill.n * z 0

private theorem blur_price (hy : y ∈ (C).yard k) : Price (k.w 375000) (blur p a y) := by
  have hd := H.porch.jump_near hy.1
  have he : p.mill.ratio * (C).β ^ 2 = p.mill.n := by
    rw [show (C).β ^ 2 = _ from Flavor.β_mask H.built.fine j]
    exact mul_div_cancel₀ _ (pos_ratio H.built.fine).ne'
  rw [he] at hd
  exact hd

variable [ArcTheory]

private theorem dif_blur (hy : y ∈ (C).yard k) (v : K4) :
    difZ (blur p a) y v = difZ ((a).mask p) y v - p.mill.n * v 0 := by
  have hm := H.lacquer_mask.holAt hy
  have hf := (HolAt.id (x := y)).apply 0
  unfold blur
  rw [(hm.sub (HolAt.const _)).difZ_sub ((HolAt.const _).mul hf),
    hm.difZ_sub (HolAt.const _), (HolAt.const _).difZ_mul hf,
    HolAt.id.difZ_apply, difZ_id, difZ_const, difZ_const, zero_mul, zero_add, sub_zero]

omit [ArcTheory] in
private theorem blur_lacquer : (C).Lacquer k (blur p a) where
  lifts := by unfold blur; zmove [H.lacquer_mask.lifts]
  hol ht := by unfold blur; zmove [H.lacquer_mask.hol ht]; zside

omit H [ArcTheory] in
theorem mask_press (j : K) (G : Mat K) (d : Fin 4) :
    ((Flavor.mask j).adjusted p e q).press G d = Pi.single (M := fun _ => K) d 1 0 := by
  simp only [Flavor.adjusted, Moment.press, R.press, EE.pair]
  fin_cases d <;> simp [SW.Rosen.vec]

theorem mask_close (hy : y ∈ (C).yard k) (G : Mat K) :
    Price (k.w 325000) ((a).maskK p y - ((Flavor.mask j).adjusted p e q).press G) := by
  refine price_pi_iff.mpr fun d => ?_
  have hd : Price 0 (Pi.single d 1 : K4) := price_pi_iff.mpr fun d' => by
    rw [Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero
  have hn := H.built.fine.dials.n
  rw [Pi.sub_apply, maskK, mask_press, div_sub' hn.ne_zero]
  have hr := H.porch.fee_dir H.blur_lacquer hd (fun _ => H.blur_price) hy
  rw [H.dif_blur hy] at hr
  exact (hr.div hn.low).mono (by penfee [])

theorem mask_lacquer [TransferTheory] [FilterTheory] :
    (C).Lacquer k ((a).maskK p) where
  lifts := by
    unfold maskK
    simp only [div_eq_mul_inv]
    exact LiftsOn.pi fun d => (H.porch.lacquer_dir H.lacquer_mask _).lifts.mul (.const _)
  hol ht := by
    unfold maskK
    simp only [div_eq_mul_inv]
    zmove [fun v => (H.porch.lacquer_dir H.lacquer_mask v).hol ht]
    zside

variable [ElemTheory]

omit H [ArcTheory] in
private theorem hat (x) : HolAt KC.wave x := ⟨0, hol_wave x⟩

theorem mask_mime [TransferTheory] [FilterTheory] : (a).Mime k p where
  lifts := ((LiftsOn.const j).mul (H.lacquer_mask.lifts.mono (C).domain_sub)).wave
  hol hy := (hat _).comp ((HolAt.const j).mul (H.lacquer_mask.holAt (mem_yard hy)))
  dif {z} hy d := by
    have hm := H.lacquer_mask.holAt (mem_yard hy)
    change difZ (fun z => KC.wave (j * (a).mask p z)) _ _ =
      KC.I * KC.ofK (2 * K.pi * j * p.mill.n) * KC.ofK ((a).maskK p z d) *
        KC.wave (j * (a).mask p z)
    rw [(hat _).difZ_comp ((HolAt.const j).mul hm), (hasDifZ_wave _ _).difZ,
      (HolAt.const _).difZ_mul hm, difZ_const, zero_mul, zero_add, maskK]
    have hn : KC.ofK p.mill.n ≠ 0 := H.built.fine.dials.n.ofK.ne_zero
    simp only [KC.ofK_mul, KC.ofK_div, KC.ofK_ofNat]
    field_simp
  waveK := H.mask_lacquer
  close hy := H.mask_close hy _

end

variable {a : Aim s}

theorem mime [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
    (H : a.Job k r p) : a.Mime k p := by
  rcases a with ⟨e, f, q, pin⟩
  cases f
  · exact H.hard_mime
  · exact H.mask_mime

/-! ## Accuracy -/

local notation "C" => a.chart p
local notation "W" => a.window k p
local notation "Γ" => PoseChart.screen C p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "M" => a.f.model p a.e a.q
local notation "M'" => a.f.adjusted p a.e a.q

theorem fee : (W).fee = k.w 110000 := rfl

theorem rate : (W).rate = k.w 110000 := rfl

theorem sec_false : (W).secular = false ↔ ¬a.f.secular := by
  rw [Bool.eq_false_iff, Ne, window_secular]

variable (H : a.Job k r p)
include H

theorem speed_lb : k.w 200000 ≤ (W).speed :=
  (speed H.built.fine H.allowed).2.1

theorem speed_ub : (W).speed ≤ k.w 200001 :=
  (speed H.built.fine H.allowed).2.2.trans (by penfee [])

theorem n_exact : ExactPrice (-(W).speed) (W).n :=
  (speed H.built.fine H.allowed).1.ofK

theorem target : (W).target ≤ k.w 200002 := by
  rw [Window.target, Window.slack, fee]
  split
  · penfee [H.speed_ub]
  · penfee []

theorem drift {y} (hy : y ∈ (C).yard k) :
    Price (W).target ((M').press (G y) - (M).press (G y)) := by
  rw [Window.target]
  split
  · rename_i hv
    rw [Flavor.model, ite_eq_left ((window_secular ..).mp hv), sub_self]
    exact Price.zero
  · change Price _ (Moment.pressure _ _ - Moment.pressure _ _)
    rw [← map_sub, Window.slack, fee]
    exact ((H.funded.offset a.f).press (neg_nonpos.mpr (k.pos _).le)
      (H.porch.screen hy).inv).mono (by penfee [])

theorem accuracy (m : a.Mime k p) {y} (hy : y ∈ (C).yard k) :
    Price (W).target ((W).k y - (W).p y) := by
  rw [window_p]
  change Price _ (KC.cvec _ - _)
  rw [← KC.cvec_sub, ← sub_add_sub_cancel (a.waveK p y) ((M').press (G y))]
  exact (((m.close hy).mono (H.target.trans (k.mono (by decide)))).add (H.drift hy)).cvec

end Job

end Aim

end

namespace Aim

open PoseChart Axis ZoomCalc DSL SW.Rosen
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}

/-! ## A roll through each point -/

open ZoomCalc.KC

section

variable (p) (a : Aim s)

local notation "C" => a.chart p
local notation "W" => a.window k p
local notation "Γ" => PoseChart.screen C p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "M" => a.f.model p a.e a.q
local notation "M'" => a.f.adjusted p a.e a.q

/-- The profile along a ruling. -/
def roll (y : K4) : Profile :=
  (p.wing a.e).profile p.nom ((a.move p y).z) ((a.move p y).l)

def charge : KC := ofK (M).a

def wind := cvec (a.f.vel p.mill)

theorem roll_slide (y) (t) : roll p a (slide y t) = roll p a y := by
  rw [roll, move_slide]
  rfl

theorem roll_m (y) : (W).m y = (roll p a y).m (y 3) := by
  rw [window_m, c_metric]
  rfl

theorem roll_u (y) : (W).u y = (roll p a y).u (y 3) := by
  rw [window_u, c_metric]
  rfl

theorem roll_h (y) : (W).h y = (roll p a y).h (wind p a) (y 3) := by
  funext j
  simp only [window_h, c_pols, c_co]
  rfl

theorem roll_amp (y) : (W).amp y = (roll p a y).amp (y 3) := window_amp ..

variable {a p}

theorem roll_p (hv : a.f.secular) (y) :
    (W).p y = (roll p a y).p (wind p a) (charge p a) (y 3) := by
  rw [window_p, Flavor.single hv, Moment.press_single, c_mom]
  rfl

theorem roll_v (hv : a.f.secular) (y) :
    (W).v y = gauge (charge p a)⁻¹ := by
  rw [window_v, Moment.gauge, ite_eq_right (Flavor.secular_not_shadow hv), c_gauge, ofK_inv]
  rfl

theorem roll_b (hv : a.f.secular) (y) : (W).b y = -(charge p a)⁻¹ := by
  rw [window_b _ _ _ _ hv, ofK_neg, ofK_inv]
  rfl

end

/-! ## Estimates in a job -/

variable {a : Aim s}

local notation "C" => a.chart p
local notation "W" => a.window k p
local notation "Γ" => PoseChart.screen C p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "M" => a.f.model p a.e a.q
local notation "M'" => a.f.adjusted p a.e a.q

namespace Job

variable (H : a.Job k r p)
include H

theorem exact_charge : ExactPrice (a.f.depth k p.mill) (charge p a) :=
  (H.funded.long H.allowed).ofK

variable {y : K4}

theorem profile_good (hy : y ∈ (C).yard k) : (roll p a y).Good (y 3) :=
  (H.porch.posed hy).profile_good

theorem profile_at [ArcTheory] (hy : y ∈ (C).yard k) : (roll p a y).At (y 3) :=
  let h := H.api.face (H.move_face hy)
  (H.api.rich.pen a.e).profile_at h.window h.lit

theorem frame [SW.Theory] (hv : a.f.secular) (hy : y ∈ (C).yard k) :
    SW.Frame ((W).u y) ((W).p y) ((W).v y) ((W).h y) := by
  rw [roll_u, roll_p hv, roll_v hv, roll_h]
  exact (H.profile_good hy).frame _ H.exact_charge.ne_zero

theorem ray (hv : a.f.secular) (y) :
    (W).b y * ((W).u y *ᵥ (W).p y) 3 = 1 := by
  rw [roll_b hv, roll_u, roll_p hv, Profile.ray_s, neg_mul_neg, inv_mul_cancel₀ H.exact_charge.ne_zero]

theorem amp_ne (hy : y ∈ (C).yard k) : (W).amp y ≠ 0 :=
  roll_amp .. ▸ (H.profile_good hy).amp_ne

theorem exact_b (hv : a.f.secular) : ExactPrice 0 ((W).b y) := by
  rw [roll_b hv]
  have h := H.exact_charge.inv.neg
  rwa [Flavor.depth, ite_eq_right (Flavor.secular_not_shadow hv), neg_zero] at h

open scoped Armor.Coin

/-! ## Clear fields -/

theorem b (hv : a.f.secular) : (C).Clear k (W).b where
  price _ := (H.exact_b hv).price.mono (by penfee [])
  lifts := by rw [funext (roll_b hv)]; exact LiftsOn.const _
  hol _ := by rw [funext (roll_b hv)]; exact Hol.const _

theorem amp : (C).Clear k (W).amp := by
  rw [funext (window_amp a k p)]
  exact (H.porch.clear H.porch.valid.quarter_inv).ofK

theorem amp_inv : (C).Clear k (fun y => ((W).amp y)⁻¹) := by
  simp only [window_amp, ofK_inv, inv_inv]
  exact (H.porch.clear H.porch.valid.quarter).ofK

theorem vol : (C).Clear k (W).vol :=
  (H.porch.clear H.porch.valid.density).ofK

theorem vol_ne (hy : y ∈ (C).yard k) : (W).vol y ≠ 0 :=
  (H.porch.valid.density_low (H.porch.yard_sub hy)).ofK.ne_zero

theorem vol_inv : (C).Clear k (fun y => ((W).vol y)⁻¹) := by
  change (C).Clear k (fun y => (ofK _)⁻¹)
  simp only [← ofK_inv]
  exact (H.porch.clear H.porch.valid.density_inv).ofK

theorem screen_field : (C).Clear k Γ := H.porch.clear H.porch.valid.screen

omit H in
theorem metric_field {f : K4 → Mat K} (hf : (C).Clear k f) :
    (C).Clear k (fun y => metric (f y)) where
  lifts := by zmove [hf.lifts]
  hol ht := by zmove [hf.hol ht]; zside
  price hy := price_metric (neg_nonpos.mpr (k.pos _).le) (hf.price hy)

theorem m : (C).Clear k (W).m := (metric_field H.screen_field).cmat

theorem u : (C).Clear k (W).u := by
  rw [funext (window_u a k p)]
  exact (metric_field H.lacquer_G).cmat

theorem pol : (C).Clear k (C).pol := H.porch.clear H.porch.valid.pol

theorem h : (C).Clear k (W).h := by
  rw [funext fun y => funext (window_h a k p y)]
  exact {
    lifts := by zmove [H.screen_field.lifts, H.pol.lifts]
    hol ht := by zmove [H.screen_field.hol ht, H.pol.hol ht]; zside
    price hy := by
      have hv := Flavor.vel_price H.built.fine a.f
      have hg := (H.porch.screen hy).price
      have hp := H.porch.light_price H.porch.valid.pol hy
      have hh := price_pols (price_co hg hp (hv.mono (by penfee [])))
      exact price_pi_iff.mpr fun j => (hh.apply j).cmat.mono (by penfee [])
  }

/-! ## Jacobian and conversion bounds -/

theorem jac_ne (hy : y ∈ (C).yard k) :
    ((W).jac y).det ≠ 0 := by
  rw [H.hall.jac_exact hy, ← c_det, H.porch.valid.jac_det]
  simp only [ne_eq, ofK_eq_zero]
  exact mul_ne_zero (pow_ne_zero _ H.porch.boost.ne_zero)
    (H.porch.valid.frame_low (H.porch.yard_sub hy)).ne_zero

theorem price_jac (hy : y ∈ (C).yard k) : Price (-k.w 5) ((W).jac y) := by
  rw [H.hall.jac_exact hy]
  exact (H.porch.light_price H.porch.valid.jac hy).cmat

theorem exact_scale : ExactPrice (-(2 * a.f.height k)) (W).scale := by
  have h := (H.porch.boost.pow 2).inv.ofK
  rw [Nat.cast_ofNat] at h
  exact h

theorem price_jinv (hy : y ∈ (C).yard k) :
    Price (-k.w 400001) ((W).jac y)⁻¹ := by
  rw [H.hall.jac_exact hy, ← cmat_inv]
  exact (H.porch.valid.jac_inv_price (H.porch.yard_sub hy)).cmat.mono
    (by penfee [H.porch.fee_le, a.f.high (k := k)])

theorem lacquer_congr {A R : Type} [Reps A R] [Arcs A] {f g : K4 → A}
    (hf : (C).Lacquer k f) (e : Set.EqOn f g ((C).yard k)) :
    (C).Lacquer k g where
  lifts := hf.lifts.congr e
  hol ht := (hf.hol ht).congr (fun _ hy => e (H.porch.bay_sub ht hy))

theorem jac : (C).Clear k (W).jac where
  toLacquer := H.lacquer_congr (H.porch.clear H.porch.valid.jac).toLacquer.cmat
    (fun _ hy => (H.hall.jac_exact hy).symm)
  price hy := (H.price_jac hy).mono (by penfee [])

theorem jinv : (C).Lacquer k (fun y => ((W).jac y)⁻¹) :=
  H.lacquer_congr (H.porch.lacquer H.porch.valid.jac_inv).cmat (fun _ hy => by
    rw [H.hall.jac_exact hy, cmat_inv])

theorem chart_lacquer : (C).Lacquer k (W).chart :=
  H.porch.lacquer H.porch.valid.hit

theorem bounds : (W).Bounds (k.w 800000) where
  speed := H.speed_ub.trans (k.mono (by decide))
  scale := H.exact_scale.price.mono (by penfee [a.f.high (k := k)])
  scale_inv := H.exact_scale.inv.price.mono (by penfee [H.porch.deep])
  e := fun y _ => (price_e y).price.mono (by penfee [])
  e_inv := fun y _ => (price_e y).inv.price.mono (by penfee [])
  jac := fun _ hy => (H.price_jac (mem_yard hy)).mono (by penfee [])
  jac_inv := fun _ hy => (H.price_jinv (mem_yard hy)).mono (by penfee [])

/-! ## Fluidity -/

omit H in section

variable {A R : Type} [Reps A R] [Arcs A] {f : K4 → A}

theorem fluid (hf : (C).Lacquer k f) : (W).Fluid f where
  lifts := hf.lifts.mono (C).domain_sub
  thick _ hz := (hf.hol hz.2).mono ((rate_strip hz).trans (strip_sub_bay ..))

variable [Prices A]

theorem wet (hf : (C).Clear k f) : (W).Fluid f := fluid hf.toLacquer

theorem light (hf : (C).Clear k f) : (W).Light f :=
  fun _ hy => (hf.price (mem_yard hy)).mono (by rw [fee]; penfee [])

end

omit H in
theorem lacquer_k (m : a.Mime k p) : (C).Lacquer k (W).k where
  lifts := Coin.lifts_cvec m.waveK.lifts
  hol ht := by
    change Hol (fun y => cvec (a.waveK p y)) _
    zmove [m.waveK.hol ht]
    zside

omit H in
theorem thicken_rail {D : Set K4} {r : Rail} {b c : ℝ} (hr : r.Good b D y) (hbc : b ≤ c) :
    r.Good c D y :=
  { hr with
    price_left := hr.price_left.mono (neg_le_neg hbc)
    price_right := hr.price_right.mono (neg_le_neg hbc)
    price_switch := hr.price_switch.mono (neg_le_neg hbc) }

theorem rail (hy : y ∈ (W).S) : ((C).rail a.pin y).Good (W).fee (W).S y :=
  thicken_rail (H.porch.rail hy _) (k.mono (by decide))

omit H in
theorem no_plug : (W).rail y ≠ none := Option.some_ne_none _

omit H in
theorem rail_eq {r} (e : (W).rail y = some r) : r = (C).rail a.pin y :=
  Option.some.inj e.symm

/-! ## Single-window calibration -/

omit H in
theorem sec {p : Snap s K} {k} (hv : (a.window k p).secular = true) : a.f.secular :=
  (window_secular ..).mp hv

theorem good_of_mime [SW.Theory] (m : a.Mime k p) : (W).Good where
  fee := k.pos _
  rate := (k.pos _).le
  speed := by
    refine le_trans ?_ H.speed_lb
    rw [rate, Window.slack, fee]
    split <;> penfee []
  wide := H.wide
  chart := fluid H.chart_lacquer
  jac_good _ hy := H.jac_ne (mem_yard hy)
  jac := wet H.jac
  jac_inv := fluid H.jinv
  scale := H.exact_scale.ne_zero

  n := H.n_exact.ne_zero
  price_n := H.n_exact.price
  price_inv_n := by simpa only [neg_neg] using H.n_exact.inv.price
  e y _ := (price_e y).ne_zero
  lifts_inv_e := m.lifts.inv (fun y _ => (price_e y).ne_zero)
  hol_e _ hy := m.hol hy
  d_e _ hy := m.dif hy
  k := (fluid (lacquer_k m)).thick
  close_k := fun _ hy => H.accuracy m (mem_yard hy)

  setup _ hy := H.hall.setup (mem_yard hy)
  m := (wet H.m).thick
  u := (wet H.u).thick
  p := (wet H.hall.wave_p).thick
  light_m := light H.m
  light_u := light H.u
  light_p := light H.hall.wave_p
  light_v := light H.hall.gauge
  vol _ hy := H.vol_ne (mem_yard hy)
  light_vol := light H.vol
  light_inv_vol := light H.vol_inv
  fine := fun _ _ => by change Price _ (1 - (1 : KC)); rw [sub_self]; exact Price.zero
  light_taper := fun y _ => (H.porch.taper y).ofK.mono (by rw [fee]; penfee [])

  virtual hv _ hy := H.hall.virtual (sec_false.mp hv) _ (mem_yard hy)
  light_inv_q _ := light H.hall.iq

  null hv _ hy := H.hall.null (sec hv) _ (mem_yard hy)
  frame hv _ hy := H.frame (sec hv) (mem_yard hy)
  h _ := wet H.h
  amp _ := (wet H.amp).thick
  inv_amp _ := wet H.amp_inv
  amp_ne _ _ hy := H.amp_ne (mem_yard hy)
  b_ne hv _ _ := (H.exact_b (sec hv)).ne_zero
  lifts_u _ := (wet H.u).lifts
  lifts_inv_vol _ := (wet H.vol_inv).lifts
  lifts_b hv := (wet (H.b (sec hv))).lifts
  light_amp _ := light H.amp
  light_inv_amp _ := light H.amp_inv
  light_b hv := light (H.b (sec hv))
  light_h _ := light H.h
  fineTT _ := fun _ _ => by
    change Price _ (1 - (1 : KC))
    rw [sub_self]
    exact Price.zero
  lifts_fineTT _ := LiftsOn.const _
  socket _ _ _ e := (no_plug e).elim
  rail _ _ hy _ e := rail_eq e ▸ H.rail hy

theorem good [SW.Theory] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory] :
    (W).Good :=
  H.good_of_mime H.mime

/-! ## Calibration of the payload -/

omit H in
theorem boost_inv {β : K} (hb : β ≠ 0) : (boost β)⁻¹ = boost β⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [boost, boost, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one
  simp only [weights]
  split
  · rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
  · split <;> simp [hb]

theorem payload_ijac (hy : y ∈ (C).yard k) :
    ((W).jac y)⁻¹ = (a.payload p y).ijac := by
  rw [H.hall.jac_exact hy, ← cmat_inv, PoseChart.jac, Matrix.mul_inv_rev,
    boost_inv H.porch.boost.ne_zero, ← clipMat_zero_floor ((C).frame y)]
  rfl

theorem payload_factor (hy : y ∈ (C).yard k) :
    ((W).jac y).det / (W).vol y = (a.payload p y).factor := by
  rw [H.hall.jac_exact hy, ← c_det]
  change ofK _ / ofK ((C).density p.nom y) = ofK ((C).β ^ 4 *
    clipInv 0 (Stave.volume (p.nom ((C).hit y))))
  rw [← ofK_div, H.porch.valid.density_eq, H.porch.valid.jac_det, clipInv_zero_floor]
  have hd := (H.porch.valid.frame_low (H.porch.yard_sub hy)).ne_zero
  rw [div_mul_eq_div_div, mul_div_cancel_right₀ _ hd, div_eq_mul_inv]

omit H in
theorem payload_iq :
    ((W).q y)⁻¹ = (a.payload p y).iq := by
  let d := sheet p 0 a.e (a.move p y)
  change (SW.sq (cmat (metric d.G)) (cvec (d.p M)))⁻¹ = ofK (d.iq 0 M)
  rw [← c_sq, ← ofK_inv, Sheet.iq, clipInv_zero_floor]

omit H in
theorem payload_iscale :
    (W).scale⁻¹ = (a.payload p y).iscale := by
  change (ofK _)⁻¹ = _
  rw [← ofK_inv, inv_inv]
  rfl

omit H in
theorem payload_iamp :
    ((W).amp y)⁻¹ = (a.payload p y).iamp := by
  rw [window_amp, ← ofK_inv, inv_inv]
  rfl

theorem payload_exact (hy : y ∈ (C).yard k) :
    (W).pixel y = a.payload p y := by
  rw [Window.pixel, H.payload_factor hy, H.payload_ijac hy, payload_iscale (y := y),
    payload_iamp, payload_iq, H.hall.jac_exact hy, show (W).fine y = 1 from rfl,
    show (W).fineTT y = 1 from rfl, one_mul, one_div]
  rfl

end Job

theorem model_hard {e i h q q'} (he : p.weights e i q = p.weights e i q') :
    (Flavor.hard i h).model p e q = (Flavor.hard i h).model p e q' := by
  simp only [Flavor.model, Flavor.adjusted, he]

namespace Job

variable (H : a.Job k r p)
include H

theorem move_model {y} (hy : y ∈ (W).S) :
    a.f.model p a.e (a.move p y) = M := by
  rcases a with ⟨e, f, q, pin⟩
  cases f
  · exact model_hard (H.freeze hy).weights
  · rfl

theorem pixel {y} (hy : y ∈ (W).S) :
    (W).pixel y = a.f.pixel p 0 a.e (a.move p y) := by
  rw [Flavor.pixel, H.move_model hy]
  exact H.payload_exact (mem_yard hy)

end Job
end Aim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor
