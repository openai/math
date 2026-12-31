module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Pulse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Shelf
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AggregatingAngularProfiles

/-!
# Voicing the final shear

Script recipe → cell pulse. We check admissibility as the voice
for an unseeded slot. The derivative fixes the shear strength;
we have the exact profile on angle fibers. This uses only static
aperture data.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Set
open FinalInsertion NonlinearStack Cadence Sharp
open BufferedCylinder (Day Hall)
open scoped FastCol Estimates

open Recipe Cell
section
variable [Scale]

section
variable [Params] [Marker] [Recipe]

/-- Shear pulse positioned by the recipe, on final coordinate 17. -/
def pulse (z : Position) : Pulse := (focus z, pair z, offset z)

/-- Final unseeded voice; launch P/α₂ in this slope. -/
def shear (z : Position) := (pulse z).bed.P (z.2 17) / α₂

class Shaped [EdgeProfile] : Prop where
  voice : EdgeProfile.voice = shear

end

namespace Booth

/-! ### Static tools -/

variable [p : Params] [Room] [Stage] [Gates]

/-- Original venue of the slot angles (no time). -/
abbrev floor := (flag false).S
/-- Static rate directions. -/
abbrev steps := (flag false).dirs
abbrev Nice := (flag false).Nice

variable {z v : Position} {t : 𝓡}

section
variable [InsertionBounds] [Tuned]

lemma thick : (flag false).Thick :=
  @(Tuned.heading false).w_add

lemma region : DiscRegion 𝓡 floor steps := thick.region

lemma nice_disc {f} (hf : Nice f) (hz : z ∈ floor) (hv : v ∈ steps) :
    Disc (fun t => f (z + t • v)) :=
  let ⟨_, h⟩ := hf.jet
  (DiscMap.of_cjet region hf.reg h hz hv).disc

lemma make_nice {f} (ni : NearlyInternalOn f floor)
    (loop : ∀ k, ∀ z ∈ floor, f (z + Banner.e k) = f z)
    {C : ℝ} (bound : ∀ z ∈ floor, ‖f z‖ ≤ C)
    (disc : ∀ z ∈ floor, ∀ v ∈ steps, Disc (fun t => f (z + t • v))) :
    Nice f :=
  have h : DiscMap 𝓡 floor steps f C :=
    fun _ hz _ hv => (disc _ hz _ hv).bdisc fun _ ht =>
      bound _ (region.add_smul hz hv ht)
  ⟨h.regOn region ni, loop, C, fun _ => h.cjet region ni⟩

end

lemma lease {t' : 𝓡} (hv : v ∈ steps) (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1) :
    Lease (z + t • v) (z + t' • v) := by
  rw [Lease, add_sub_add_left_eq_sub, ← sub_smul, (flag false).cap_linear.map_smul, norm_smul]
  change ‖(flag false).cap v‖ ≤ 1 at hv
  trop [ht, ht', hv]

lemma lease_self : Lease z z := by simp [Lease, Banner.cap]

lemma lease_step (hv : v ∈ steps) (ht : ‖t‖ < 1) :
    Lease z (z + t • v) := by simpa using lease (z := z) hv (t := 0) (by simp) ht

/-! ### Coincidences before the slot

At some positions the incoming data coincide, as do their
derivatives. Covers angle periodicity, slot gates and altering
just the last coordinates. -/

open Filter Topology
variable {u : Position}

/-- Identical label and identical earlier data germs. -/
structure Same (z u : Position) : Prop where
  mem : z ∈ floor
  label : u.1 = z.1
  germ {f} : Before 14 f →
    (fun v => f (v + u)) =ᶠ[𝓝 0] (fun v => f (v + z))

lemma Same.mem' (h : Same z u) : u ∈ floor := ⟨h.label.symm ▸ h.mem.1, trivial⟩

lemma Same.eq (h : Same z u) {f} (hf : Before 14 f) : f u = f z := by
  simpa using (h.germ hf).eq_of_nhds

lemma Same.dirDerivWithin_eq (h : Same z u) {f} (hf : Before 14 f) (d) :
    dirDerivWithin univ d f u = dirDerivWithin univ d f z := by
  have e := (h.germ hf).fderiv_eq (𝕜 := 𝓡)
  simp only [fderiv_comp_add_right, zero_add] at e
  rw [dirDerivWithin_univ, dirDerivWithin_univ, e]

section
variable [InsertionBounds] [Tuned]

lemma same_loop (hz : z ∈ floor) (k) : Same z (z + Banner.e k) := by
  refine ⟨hz, by simp [Banner.e], ?_⟩
  intro f hf
  filter_upwards [((region.isOpen.preimage (continuous_add_const z)).mem_nhds
    (by simpa using hz))] with v hv
  simpa only [← add_assoc] using hf.nice.loops k _ hv

lemma same_gate {i a} (hz : z ∈ floor) (hg : z ∈ Gates.main i a) :
    Same z (z.1, z.2 + a) := by
  refine ⟨hz, rfl, ?_⟩
  intro f hf
  filter_upwards [(((Tuned.heading false).gate i a).preimage
     (continuous_add_const z)).mem_nhds (by simpa using! And.intro hg hz)]
    with v hv
  convert hf.gated (v + z) hv.2 i a hv.1 using 2
  simp [Prod.ext_iff, add_assoc]

lemma same_last (hz : z ∈ floor) (hx : u.1 = z.1)
    (eq : ∀ k, Master.slot k < 16 → u.2 k = z.2 k) :
    Same z u := by
  refine ⟨hz, hx, ?_⟩
  intro f hf
  filter_upwards [((region.isOpen.preimage (continuous_add_const z)).mem_nhds
    (by simpa using hz))] with v hv
  change f (v.1 + u.1, v.2 + u.2) = _
  rw [hx]
  exact hf.early _ hv.1 _ _ (fun k hk => congrArg _ (eq k hk))

lemma same_y (hz : z ∈ floor) (t : 𝓡) :
    Same z (z + t • Banner.e 17) := by
  refine same_last hz (by simp [Banner.e]) ?_
  intro k hk
  have he : k ≠ 17 := by rintro rfl; exact lt_irrefl _ hk
  simp [Banner.e, he]

end

/-! ### Pulse on masks -/

variable [Marker] [Recipe] [Keeper]

lemma lamp_lit (hz : z ∈ floor) (ha : offset z ≠ 0) : lit 14 z = 1 :=
  Keeper.lights_active 14 _ hz (Keeper.offset_active _ hz ha)

lemma pulse_ok (hz : z ∈ floor) (hf : (focus z).OK) : (pulse z).OK :=
  ⟨hf, Keeper.pairs.1.value _ hz, Keeper.offsets.1.value _ hz, Keeper.offset_full _ hz⟩

lemma pulse_lit (hz : z ∈ floor) (hl : lit 14 z ≠ 0) : (pulse z).OK :=
  pulse_ok hz (Keeper.focus_ok _ hz hl _ lease_self)

lemma pulse_off (hz : z ∈ floor) (ha : offset z = 0) :
    (pulse z).bed.P = 0 ∧ (pulse z).bed.W = 0 := by
  have hp : pair z = 0 := by
    by_contra h
    exact zero_ne_one (ha.symm.trans (Keeper.offset_full _ hz h))
  have h (v g) : (pulse z).mix v g = 0 := by
    ext y
    simp [Pulse.mix, Pulse.stem, Pulse.shot, pulse, Pulse.χ, Pulse.taper, ha, hp]
  exact ⟨h .., h ..⟩

lemma shear_off (hz : z ∈ floor) (ha : offset z = 0) : shear z = 0 := by
  simp [shear, (pulse_off hz ha).1]

lemma Same.focus_eq (h : Same z u) : focus u = focus z := by
  rw [focus, focus, h.eq Keeper.peaks.1, h.eq Keeper.axes.1, h.eq Keeper.lenses.1, h.label]

lemma Same.pulse_eq (h : Same z u) : pulse u = pulse z := by
  rw [pulse, pulse, h.focus_eq, h.eq Keeper.pairs.1.toBefore, h.eq Keeper.offsets.1.toBefore]

lemma Same.roll_eq (h : Same z u) : roll 0 u = roll 0 z := by
  refine Prod.ext (funext fun i => Prod.ext (by simp [roll, h.label]) ?_) rfl
  change dose i u = dose i z
  refine congrArg Neg.neg (h.dirDerivWithin_eq ?_ _)
  let q := Keeper.voices i
  exact ⟨q.toNice, q.gated, fun x hx θ η he =>
    q.early x hx θ η (fun k hk => he k (hk.trans_le (slot_strict (Fin.castSucc_lt_last i))))⟩

section
variable [InsertionBounds] [Tuned]

/-! ### Voicing -/

lemma shear_loop (k) : ∀ z ∈ floor, shear (z + Banner.e k) = shear z := by
  intro z hz
  rw [shear, shear, (same_loop hz k).pulse_eq]
  by_cases e : 17 = k
  · subst k; simp [Banner.e, (pulse z).bed_ok.loopP.periodic _]
  · simp [Banner.e, e]

lemma shear_y (hz : z ∈ floor) (t : 𝓡) :
    shear (z + t • Banner.e 17) = (pulse z).bed.P (z.2 17 + t) / α₂ := by
  rw [shear, (same_y hz t).pulse_eq]
  simp [Banner.e]

lemma shear_gate : (flag true).Gated shear := by
  intro z hz i a hg
  rw [shear, shear]
  rcases hg with g | ⟨_, last⟩
  · rw [(same_gate hz g).pulse_eq]
    by_cases e : offset z = 0
    · rw [(pulse_off hz e).1]
      rfl
    have ha : a 17 = 0 :=
      if h : 16 = i then Keeper.solo _ hz (Keeper.offset_active _ hz e) a (h ▸ g)
      else (Tuned.heading false).shift hz.1 g 17 h
    simp [ha]
  · have s : Same z (z.1, z.2 + a) := by
      refine same_last hz rfl fun k hk => ?_
      simp [last k (by rintro rfl; exact lt_irrefl _ hk)]
    rw [s.pulse_eq]
    simp [last 17 (by decide)]

lemma sound (hz : z ∈ floor) :
    Banner.Sound (fun t => shear (z + t • Banner.e 17)) (α₂⁻¹ * (pulse z).bed.W (z.2 17)) := by
  have v : Banner.Sound (fun t => (pulse z).bed.P (z.2 17 + t)) ((pulse z).bed.W (z.2 17)) := by
    have h := (pulse z).bed_ok.loopP
    constructor
    · exact h.ni.after ((NearlyInternalOn.const _).add NearlyInternalOn.id)
    · simpa using HasDerivAt.comp_const_add (z.2 17) 0 ((pulse z).bed_ok.dP (z.2 17 + 0))
    · rw [intervalIntegral_shift_period h.ni h.periodic]
      simpa using (pulse z).intervalIntegral_P 0
  exact (v.scale _).congr fun t => by rw [shear_y hz, div_eq_inv_mul]

lemma shear_d (r : Nice shear) (hz : z ∈ floor) :
    strengthAt shear z = (pulse z).bed.W (z.2 17) := by
  rw [strengthAt, (sound hz).deriv r hz, mul_inv_cancel_left₀ α₂_pos.ne']

end

section

variable [Separated p]

lemma drift (hz : z ∈ floor) (hv : Lease z u) :
    Drift (pulse z) (pulse u) where
  axis := (Keeper.axes.2 _ hz _ hv).trans (by trop [])
  lens := (Keeper.lenses.2 _ hz _ hv).trans (by trop [])
  height := (Keeper.peaks.2 _ hz _ hv).trans (by trop [])
  pair := (Keeper.pairs.2 _ hz _ hv).trans (by trop [])
  offset := (Keeper.offsets.2 _ hz _ hv).trans (by trop [])

lemma shear_price (hz : z ∈ floor) : ‖shear z‖ ≤ ShearAmplifier.cap 806 := by
  by_cases ha : offset z = 0
  · rw [shear_off hz ha]; trop []
  · unfold shear
    have ok := pulse_lit hz (by rw [lamp_lit hz ha]; exact one_ne_zero)
    trop [ok.cost, ok.norm_P (z.2 17)]

lemma shear_pay : Budget fun z => (pulse z).bed.W (z.2 17) := by
  intro z hz
  by_cases ha : offset z = 0
  · dsimp only
    rw [(pulse_off hz ha).2, Pi.zero_apply]
    exact ⟨by trop [], fun h => (h rfl).elim⟩
  have hl : lit 14 z ≠ 0 := by rw [lamp_lit hz ha]; exact one_ne_zero
  have ok := pulse_lit hz hl
  exact ⟨(ok.norm_W _).trans (by trop [ok.cost]), fun _ => hl⟩

end

variable [BufferedCylinder.Day] [Act] [LaunchLabels.Address] [MarkerLaw]

lemma ni_focus : NearlyInternalOn focus floor :=
  ((MarkerLaw.focus_regular.ni.after
    (NearlyInternalOn.id.fst.apply 2)).prod Keeper.peaks.1.nice.reg.ni).prod
    (Keeper.axes.1.nice.reg.ni.prod Keeper.lenses.1.nice.reg.ni)

lemma shear_ni : NearlyInternalOn shear floor := by
  have sent : Sent pulse {z ∈ floor | lit 14 z ≠ 0} :=
    ⟨(ni_focus.prod (Keeper.pairs.1.nice.reg.ni.prod Keeper.offsets.1.nice.reg.ni)).mono
      (fun _ h => h.1), fun _ h => pulse_lit h.1 h.2⟩
  exact niOn_split_mask (Keeper.lights 14).nice.reg.ni
    ((sent.P (NearlyInternalOn.id.snd.apply 17)).div (.const _) (fun _ _ => α₂_pos.ne'))
    ((NearlyInternalOn.const 0).congr fun _ hz => shear_off hz.1
      (by_contra fun e => hz.2 (lamp_lit hz.1 e)))

variable [BufferedCylinder.Hall] [Encore] [Material.Farm] [Location] [Separated p]

omit [Marker] [Recipe] [Keeper] [MarkerLaw] in
lemma step_y (hv : v ∈ steps) : ‖v.2 17‖ ≤ (ShearAmplifier.cap 750)⁻¹ := by
  have h : ‖Room.world.da * v.2‖ ≤ 1 :=
    le_trans (le_max_right ‖Room.dxStatic * v.1‖ _) hv
  have g := (norm_le_pi_norm (Room.world.da * v.2) 17).trans h
  simp only [Pi.mul_apply, Location.da, ite_eq_left le_rfl] at g
  trop [g]

variable [GridOK]

lemma flat_time (hz : z ∈ floor) (hl : lit 14 z ≠ 0) (hv : Lease z u) :
    (focus u).time = (focus z).time := by
  have m := Keeper.nested 14 _ hz hl
  have pz := Keeper.port 14 _ hz (by rw [m]; exact one_ne_zero)
  have q : 0 < Marker.lamp (z.1 2) := Fringe.lower pz (by norm_num) (by norm_num)
  apply MarkerLaw.plateau (.inl q.ne')
  have h : ‖Room.dxStatic * (u.1 - z.1)‖ < 1 :=
    lt_of_le_of_lt (le_max_left _ ‖Room.world.da * (u.2 - z.2)‖) hv
  have g := (norm_le_pi_norm (Room.dxStatic * (u.1 - z.1)) 2).trans_lt h
  simp only [Pi.mul_apply, Pi.sub_apply] at g
  trop [g, Location.dx_z]

variable [InsertionBounds] [Tuned]

/-- Along a static disc touching a light: analytic profile family,
with taper. The stronger-than-taper light ensures uniform control
throughout the disc; even the focus time is fixed. -/
lemma soft (hu : u ∈ floor) (hl : lit 14 u ≠ 0)
    (hz : z ∈ floor) (hv : v ∈ steps)
    (hs : ∀ t : 𝓡, ‖t‖ < 1 → Lease u (z + t • v)) :
    Cell.Soft (fun t => pulse (z + t • v)) where
  ok t ht := pulse_ok (region.add_smul hz hv ht) (Keeper.focus_ok _ hu hl _ (hs t ht))
  drift t ht := by simpa using drift hz (lease_step hv ht)
  disc := by
    have d : Disc fun t => (focus (z + t • v)).time :=
      (Disc.const (focus u).time).congr fun t ht => (flat_time hu hl (hs t ht)).symm
    exact ((d.prodMk (nice_disc Keeper.peaks.1.nice hz hv)).prodMk
      ((nice_disc Keeper.axes.1.nice hz hv).prodMk (nice_disc Keeper.lenses.1.nice hz hv))).prodMk
      ((nice_disc Keeper.pairs.1.nice hz hv).prodMk (nice_disc Keeper.offsets.1.nice hz hv))

/-- Static discs crossing the edge of the support: if not identically
off, we touched a light. -/
lemma shear_disc (hz : z ∈ floor) (hv : v ∈ steps) :
    Disc (fun t => shear (z + t • v)) := by
  have mem (t : 𝓡) (ht : ‖t‖ < 1) := region.add_smul hz hv ht
  by_cases h : ∀ t : 𝓡, ‖t‖ < 1 → offset (z + t • v) = 0
  · exact (Disc.const 0).congr fun t ht => (shear_off (mem t ht) (h t ht)).symm
  push Not at h
  obtain ⟨t, ht, h⟩ := h
  have hl := lamp_lit (mem t ht) h
  have d := soft (mem t ht) (by rw [hl]; exact one_ne_zero) hz hv (fun _ => lease hv ht)
  simp only [shear, div_eq_mul_inv]
  exact (d.P (z.2 17) (step_y hv)).mul (Disc.const _)

/-- Supply the final voice and budget its slope.
For niceness use analyticity on static discs + NI + uniform bound. -/
lemma profile : letI : EdgeProfile := ⟨shear⟩; Profiled :=
  letI : EdgeProfile := ⟨shear⟩
  have nice := make_nice shear_ni shear_loop (fun _ => shear_price)
    (fun _ hz _ hv => shear_disc hz hv)
  { voice :=
      { toNice := ⟨nice.reg, nice.loops, nice.jet⟩
        compact := fun _ hz h => shear_off hz (Keeper.offsets.1.compact _ hz h)
        gated := shear_gate
        early := by
          intro x _ θ θ' he
          rw [show θ = θ' from funext fun k =>
            he _ (Master.slot k).isLt]
        mean := Banner.avg_zero_of_tick nice.reg.ni (k := 17) rfl (fun _ hz => (sound hz).mean) }
    size := fun _ => shear_price
    budget := fun z hz => by
      change ‖strengthAt shear z‖ ≤ _ ∧ (strengthAt shear z ≠ 0 → _)
      rw [shear_d nice hz]
      exact shear_pay z hz }

end Booth

end

theorem shape :
    WStep (HarmonicTransfer.FarApart GridOK Location MarkerLaw Keeper Tuned)
      (EdgeProfile Profiled : Shaped) := by
  filter_upwards with p
  intros
  let v : EdgeProfile := ⟨shear⟩
  exact ⟨v, Booth.profile, ⟨rfl⟩⟩

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
