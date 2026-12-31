module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedLayerRegistration
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic

/-!
# Room masks for tilted islands

The apertures only live in specific regions of labels.
Position the markers, and certify their cost through broad
horizontal widths and appropriate vertical widths.
The outermost level is 64; the actual launch uses much tighter
windows. Thus we can localize not only at full intensity, but
also have a region where costs remain well controlled and with
an open overlap across which to glue.

Also here are basic Q lane indexing and frame geometry.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

open LeadingFrame
open Material
open Cadence
open PolarPhase (pr)

section

variable [Scale]

/-- An inexpensive global scalar on labels. -/
structure Modest (P : Set AsymptoticVector3) (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular f
  jet : ∀ x, JetBound P f x 1

open OfScientific in
lemma bound_dec {m : ℕ} {s : Bool} {e : ℕ} :
    ‖(ofScientific m s e : 𝓡)‖ ≤ 1 := by rw [← fixed_ofScientific]; exact norm_fixed_le _

namespace Modest
variable {P P' : Set AsymptoticVector3} {f g : AsymptoticVector3 → 𝓡}

lemma mono (h : Modest P f) (hP : P' ⊆ P) : Modest P' f :=
  ⟨h.reg, fun x => (h.jet x).mono_set hP⟩

lemma const {c : 𝓡} (h : ‖c‖ ≤ 1) : Modest P (fun _ => c) :=
  ⟨RegularOn.const _, fun _ => (JetBound.const c).mono h⟩

lemma sub (hf : Modest P f) (hg : Modest P g) : Modest P (fun x => f x - g x) :=
  ⟨hf.reg.sub hg.reg, fun x => ((hf.jet x).sub (hg.jet x)).mono (by simp)⟩

lemma mul (hf : Modest P f) (hg : Modest P g) : Modest P (fun x => f x * g x) :=
  ⟨hf.reg.mul hg.reg, fun x => ((hf.jet x).mul (hg.jet x)).mono (by simp)⟩

end Modest

/-! ## Room properties -/

lemma light_nz {x : 𝓡} (h : light 64 x ≠ 0) : 0.3 < x := by
  refine lt_of_not_ge fun h' => (hem_lt le_rfl h).not_ge ?_
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h' _) (by norm_num)).trans' (by norm_num)

lemma light_full {x : 𝓡} (h : 0.74 ≤ x) : light 0 x = 1 :=
  hem_one _ ((mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by norm_num)).trans (by norm_num))

private lemma hem_left_nz {x a k y : 𝓡} (h : hem 64 (k * (x - a)) ≠ 0) (hk : 0 ≤ k)
    (hy : 64 / 100 ≤ k * (y - a)) : x < y :=
  lt_of_not_ge fun e => (hem_lt le_rfl h).not_ge <|
    hy.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right e _) hk)

private lemma hem_left_full {x a k y : 𝓡} (h : x < y) (hk : 0 ≤ k)
    (hy : k * (y - a) ≤ -(1 / 200)) : hem 0 (k * (x - a)) = 1 :=
  hem_one _ ((mul_le_mul_of_nonneg_left (sub_le_sub_right h.le _) hk).trans hy)

structure Port (P : Set AsymptoticVector3) (m : ℕ → AsymptoticVector3 → 𝓡) : Prop where
  fold (x) : Fold 64 (m · x)
  modest (s) : Modest P (m s)

section
variable {P : Set AsymptoticVector3} {f : AsymptoticVector3 → 𝓡}

lemma Modest.port (hf : Modest P f) : Port P (fun s x => hem s (f x)) :=
  ⟨fun _ => fold_hem .., fun s =>
    ⟨(regular_hem s).comp hf.reg (mapsTo_univ ..), fun x => (jet_hem s _).comp_ball (hf.jet x)⟩⟩

lemma Modest.light (hf : Modest P f) : Port P (fun s x => ApertureScript.light s (f x)) :=
  ((Modest.const (by trop)).mul ((Modest.const bound_dec).sub hf)).port

lemma Port.mul {m n} (hm : Port P m) (hn : Port P n) : Port P (fun s x => m s x * n s x) :=
  ⟨fun x => (hm.fold x).mul (hn.fold x), fun s => (hm.modest s).mul (hn.modest s)⟩

end

def shade (m : ℕ → AsymptoticVector3 → 𝓡) : Set AsymptoticVector3 := {x | m 64 x ≠ 1}

variable {P land hot : Set AsymptoticVector3} {m : ℕ → AsymptoticVector3 → 𝓡}

lemma Port.shade_zero (h : Port P m) {s : ℕ} (hs : s < 64) {x} (hx : x ∈ shade m) :
    m s x = 0 :=
  not_not.mp fun h' => hx ((h.fold x).higher hs le_rfl h')

/-- Land covers even the outermost mask. -/
def Confined (land : Set AsymptoticVector3) (m : ℕ → AsymptoticVector3 → 𝓡) :=
  ∀ x, m 64 x ≠ 0 → x ∈ land

lemma Port.shade_open (h : Port P m) : OpenRep (shade m) :=
  (OpenRep.compl_singleton 1).preimage (h.modest 64).reg.ni

lemma Confined.cover (h : Confined land m) (x : AsymptoticVector3) : x ∈ land ∨ x ∈ shade m := by
  by_cases hx : m 64 x = 1
  · left; exact h x (by rw [hx]; exact one_ne_zero)
  · right; exact hx

/-- Coverage of a transaction: targeted stress on hot labels,
at full intensity, with a margin inside the land.
This doesn't require confinement of the port. -/
structure Market (land hot : Set AsymptoticVector3) (m : ℕ → AsymptoticVector3 → 𝓡) : Prop where
  open_ : OpenRep land
  cover : ∃ U, OpenRep U ∧ (∀ x : AsymptoticVector3, x ∈ land ∨ x ∈ U) ∧ ∀ x ∈ U, x ∉ hot
  full (x) : x ∈ hot → m 0 x = 1

lemma Market.inside (h : Market land hot m) : hot ⊆ land := by
  obtain ⟨_, _, hc, hu⟩ := h.cover
  exact fun x hx => (hc x).resolve_right fun hy => hu x hy hx

lemma Port.market (h : Port P m) (hc : Confined land m) (ho : OpenRep land)
    (hf : ∀ x ∈ hot, m 0 x = 1) : Market land hot m where
  open_ := ho
  full := hf
  cover := ⟨_, h.shade_open, hc.cover, fun x hx hx' =>
    one_ne_zero ((hf x hx').symm.trans (h.shade_zero (by decide) hx))⟩

variable [p : Params] [Farm]

/-! ## I and O -/

def hotI [Badge] : Set AsymptoticVector3 := {x | 0.74 ≤ chiP x}
abbrev hotO := yard 6.12

class RoomsP [Badge] : Prop where
  portI : Port broad roomI
  coversI : Confined landI roomI
  marketI : Market landI hotI roomI
  portO : Port broad roomO
  coversO : Confined shoreO roomO
  fullO : ∀ x ∈ landO, roomO 0 x = 1
  marketO : Market landO hotO roomO

variable [HarmonicTransfer.FarApart]

private lemma marker [YardLaws] : Modest broad Farm.garden.mark := by
  refine ⟨YardLaws.bands.marker.reg, fun x => (YardLaws.jet x).mono_set ?_⟩
  intro v hv
  change ‖v‖ ≤ _
  exact le_trans hv (by trop)

private lemma beacon {r χ} (h : Beacon.Station r χ) : Modest broad χ := by
  refine ⟨h.reg, fun x => ?_⟩
  have j := h.jets x
  rw [← um_box_eq] at j
  exact (j.map.narrow (by trop) (by trop) (by trop)).cjet
    ((norm_mono (h.range x).1 (h.range x).2).trans (by trop))

end

theorem roomsP : WStep (HarmonicTransfer.FarApart YardLaws Badged Lamp) (: RoomsP) := by
  filter_upwards with p
  intros
  have a : Port broad roomI := (beacon Badged.stationP).light
  have b : Confined landI roomI := fun x h =>
    Or.inl ((by norm_num : (0.25 : 𝓡) ≤ 0.3).trans (light_nz h).le)
  have c : Port broad roomO :=
    ((Modest.const (by trop)).mul (marker.sub (.const bound_dec))).port
  have h : ∀ x ∈ landO, roomO 0 x = 1 := by
    intro x hx
    have e : Farm.garden.mark x < fixed (6.13 : ℝ) :=
      yard_lt (by norm_num : (6.129 : ℝ) < 6.13) hx
    rw [fixed_ofScientific] at e
    exact hem_left_full e (by norm_num) (by norm_num)
  refine ⟨a, b, a.market b (Lamp.gloss Badged.stationP).region (fun _ => light_full),
    c, ?_, h, ?_⟩
  · intro x hx
    left
    rw [fixed_ofScientific]
    exact (hem_left_nz hx (by norm_num) (by norm_num)).le
  · refine ⟨YardLaws.region _, ?_, fun x hx =>
      h x (yard_mono (by norm_num : (6.12 : ℝ) ≤ 6.129) hx)⟩
    obtain ⟨K, cl, h₁, h₂⟩ :=
      YardLaws.margin (by norm_num : (6.12 : ℝ) < 6.129) (by norm_num)
    exact ⟨Kᶜ, cl.cSet.openRep_compl, fun x => (em (x ∈ K)).imp_left (fun h => h₂ h),
      fun _ hx hy => hx (h₁ hy)⟩

/-! ## Q -/

open FinalInsertion

theorem lanes {M : Fin 6 → Prop} (h : ∀ i, M (ord i)) (g : ∀ i, M (cyan i))
    (i : Fin 6) : M i :=
  @Fin.addCases 3 3 M h g i

lemma both_ord {X : Type*} (f g : Fin 3 → X) (i) :
    both f g (ord i) = f i := by simp [both, ord]

lemma both_cyan {X : Type*} (f g : Fin 3 → X) (i) :
    both f g (cyan i) = g i := by simp only [both, cyan, Fin.addCases_right]

lemma station_ord (i) : station (ord i) = .ordinary i := by simp only [station, both_ord]

lemma station_cyan (i) : station (cyan i) = .beacon i := by simp only [station, both_cyan]

lemma station_injective : Function.Injective station := by
  intro i j
  induction i using lanes <;> induction j using lanes <;>
    simp only [station_ord, station_cyan] <;> rintro h <;> cases h <;> rfl

section

variable [Scale] [p : Params] [Farm] [Badge] [LaunchLabels.Address] [BufferedCylinder.Day] [Act]

def hotQ (i : Fin 6) : Set AsymptoticVector3 :=
  (station i).patch 0.001 ∩ both (fun _ => yard 6.38) (fun _ => {x | 0.74 ≤ chiQ x}) i

def weft : Set AsymptoticVector3 := {v | v ∈ broad ∧ ‖v 2‖ ≤ (pr 800)⁻¹}

class RoomsQ [Collars] : Prop where
  port (i) : Port weft (roomQ i)
  land (i) : Confined (landQ i) (roomQ i)
  shore (i) : Confined shoreQ (roomQ i)
  market (i) : Market (landQ i) (hotQ i) (roomQ i)

variable [Collars] [CollarLaw]

private lemma roomQ_port [YardLaws] [HarmonicTransfer.FarApart] [Badged] (i) :
    Port weft (roomQ i) := by
  have a : Modest weft (station i).collar := by
    refine ⟨CollarLaw.reg _, fun x => (CollarLaw.jet _ x).mono_set fun v hv => ?_⟩
    have e : ‖v‖ ≤ (pr 300)⁻¹ := hv.1
    have e' := hv.2
    exact ⟨by trop [e], by trop [e']⟩
  unfold roomQ
  apply a.light.mul
  have e : weft ⊆ broad := fun _ h => h.1
  induction i using lanes
  · simp only [both_ord]
    exact ((Modest.const (by trop)).mul ((marker.mono e).sub (.const bound_dec))).port
  · simp only [both_cyan]
    exact ((beacon Badged.stationQ).mono e).light

variable [StationLaw] [Lamp]

private lemma roomQ_region {i x} (h : roomQ i 64 x ≠ 0) :
    x ∈ landQ i ∧ x ∈ shoreQ := by
  have h' := light_nz (left_ne_zero_of_mul h)
  obtain ⟨hx, hi⟩ := CollarLaw.support _ ((by norm_num : (0 : 𝓡) < 0.3).trans h').ne'
  have hu : x ∈ (station i).U :=
    ⟨yard_mono (by norm_num) hx, StationLaw.mono _ (by norm_num) hi⟩
  suffices x ∈ yard 6.7 ∧ x ∈ landQ i from
    ⟨this.2, this.1, mem_iUnion.mpr ⟨i, hu⟩⟩
  have h2 := right_ne_zero_of_mul h
  induction i using lanes
  · simp only [both_ord] at h2
    constructor
    · left
      rw [fixed_ofScientific]
      exact (hem_left_nz h2 (by norm_num) (by norm_num)).le
    · rw [landQ, both_ord, inter_univ]
      exact hu
  · simp only [both_cyan] at h2
    have hχ : x ∈ bright chiQ :=
      Or.inl ((by norm_num : (0.25 : 𝓡) ≤ 0.3).trans (light_nz h2).le)
    rw [landQ, both_cyan]
    exact ⟨yard_mono (by norm_num) (Lamp.cyan hχ).1, hu, hχ⟩

private lemma roomQ_full (i x) (h : x ∈ hotQ i) : roomQ i 0 x = 1 := by
  obtain ⟨hx, hx'⟩ := h
  have cuff (e : x ∈ yard 7.1) : light 0 ((station i).collar x) = 1 := by
    rw [CollarLaw.inside _ ⟨e, StationLaw.mono _ (by norm_num) hx⟩]
    exact light_full (by norm_num)
  induction i using lanes
  · rw [both_ord] at hx'
    rw [roomQ, both_ord, cuff (yard_mono (by norm_num) hx'), one_mul]
    have e : Farm.garden.mark x < fixed (6.4 : ℝ) :=
      yard_lt (by norm_num : (6.38 : ℝ) < 6.4) hx'
    rw [fixed_ofScientific] at e
    exact hem_left_full e (by norm_num) (by norm_num)
  · rw [both_cyan] at hx'
    have e : x ∈ bright chiQ := Or.inl ((by norm_num : (0.25 : 𝓡) ≤ 0.74).trans hx')
    rw [roomQ, both_cyan, cuff (yard_mono (by norm_num) (Lamp.cyan e).1), one_mul]
    exact light_full hx'

end

theorem roomsQ :
    WStep (HarmonicTransfer.FarApart YardLaws Badged Lamp StationLaw CollarLaw) (: RoomsQ) := by
  filter_upwards with p
  intros
  have hl (i) : Confined (landQ i) (roomQ i) := fun _ h => (roomQ_region h).1
  refine ⟨roomQ_port, hl, fun i x h => (roomQ_region h).2, fun i =>
    (roomQ_port i).market (hl i) ((StationLaw.openU _).inter ?_) (roomQ_full i)⟩
  induction i using lanes
  · rw [both_ord]
    exact .univ
  · rw [both_cyan]
    exact (Lamp.gloss Badged.stationQ).region

/-! ## Frame of a Q station -/

section

open scoped Matrix
variable [Scale]

lemma ray_two (i) : ray i 2 = 0 := rfl

private lemma spin_cross (v : AsymptoticVector3) : O2.spin v = asymptoticUnitVec 2 ⨯₃ v := by
  funext j
  rw [cross_apply]
  fin_cases j <;> simp [asymptoticUnitVec]

private lemma frameQ_cross [Params] (i) :
    (frameQ i).y ⨯₃ (frameQ i).d = -ray i := by
  change asymptoticUnitVec 2 ⨯₃ O2.spin (ray i) = -ray i
  rw [spin_cross, cross_cross_eq_smul_sub_smul',
    asymptoticUnitVec_dotProduct, asymptoticUnitVec_dotProduct, ray_two]
  simp [asymptoticUnitVec]

wvariable StationLaw

lemma ray_dot (i) : ray i ⬝ᵥ ray i = 1 := by
  rw [dotProduct_hor, ray_two, zero_mul, add_zero, ray, hor_inj2]
  exact StationLaw.unit _

lemma ray_norm (i) : ‖ray i‖ = 1 := by rw [ray, norm_inj2]; exact StationLaw.norm _

lemma frameQ_orientation (i) : (frameQ i).Ω = -1 := by
  rw [GramTriple.Ω, frameQ_cross, dotProduct_neg]
  change -((ray i + ShearAmplifier.α • asymptoticUnitVec 2) ⬝ᵥ ray i) = _
  rw [add_dotProduct, smul_dotProduct, ray_dot,
    asymptoticUnitVec_dotProduct, ray_two, smul_zero, add_zero]

lemma frameQ_kx (i) : (frameQ i).kx = ray i := by
  rw [GramTriple.kx, frameQ_orientation, frameQ_cross, neg_one_smul, neg_neg]

lemma frameQ_ky (i) : (frameQ i).ky = asymptoticUnitVec 2 - ShearAmplifier.α • ray i := by
  rw [GramTriple.ky, frameQ_orientation, neg_one_smul]
  change -(O2.spin (ray i) ⨯₃ (ray i + ShearAmplifier.α • asymptoticUnitVec 2)) = _
  rw [spin_cross, cross_cross_eq_smul_sub_smul]
  have e : (asymptoticUnitVec 2 : AsymptoticVector3) 2 = 1 := Pi.single_eq_same _ _
  simp [dotProduct_add, dotProduct_smul, asymptoticUnitVec_dotProduct,
    dotProduct_asymptoticUnitVec, ray_two, ray_dot, e]

end

/-! ## Consequences for the scripts -/

variable [Scale] [Params] [Farm]

structure Scenery (P shore : Set AsymptoticVector3) {n} (c : Script n) (t : ℝ) : Prop where
  legal : c.Legal
  menu (i) : LaneMenu (c.lane i) t
  room : Port P c.room
  lane (i) : Port P (c.lane i).room
  shore_room : c.rinse → Confined shore c.room
  shore_lane (i) : Confined shore (c.lane i).room

lemma Scenery.make {n} {P shore : Set AsymptoticVector3} {c : Script n} {t J d : ℝ}
    (grid : GridCost c.mesh c.α J d) (linear : c.mesh.bend = none)
    (bias : 0 < c.ε) (menu : ∀ i, LaneMenu (c.lane i) t)
    (room : Port P c.room) (lane : ∀ i, Port P (c.lane i).room)
    (shore_room : c.rinse → Confined shore c.room)
    (shore_lane : ∀ i, Confined shore (c.lane i).room)
    (rinse : c.rinse →
      (∀ i, (c.lane i).room = c.room) ∧ Function.Injective (fun i => (c.lane i).bin))
    (plain : c.rinse = false → ∀ x i j,
      (c.lane i).room 64 x ≠ 0 → (c.lane j).room 64 x ≠ 0 → i = j) :
    Scenery P shore c t :=
  ⟨{
     envelope := room.fold
     lane := fun i => (lane i).fold
     same := fun i h => (rinse h).1 i
     uniqueBin := fun h => (rinse h).2
     uniqueRoom := plain
     top := fun i => (menu i).last
     J := grid.edge
     whole := grid.whole
     linear := linear
     step := grid.step
     tilt := grid.tilt
     bias := bias
   }, menu, room, lane, shore_room, shore_lane⟩

variable [Badge] [Lamp]

section
open RoomsP

variable [RoomsP]

lemma sceneryI : Scenery broad shoreI scoreI (price 353.1) :=
  have confined := fun x h => Lamp.landI (coversI x h)
  Scenery.make Lamp.gridP rfl Lamp.epsP.1 Lamp.menuI portI (fun _ => portI)
    (fun _ => confined) (fun _ => confined) (fun h => by cases h)
    (fun _ _ _ _ _ _ => Subsingleton.elim ..)

lemma sceneryO : Scenery broad shoreO scoreO (price 348) :=
  Scenery.make Lamp.gridP rfl Lamp.epsP.1 Lamp.menuO portO (fun _ => portO)
    (fun _ => coversO) (fun _ => coversO) (fun _ => ⟨fun _ => rfl, fun _ _ h => h⟩)
    (fun h => by cases h)

end

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Collars] [StationLaw] [RoomsQ]

lemma sceneryQ (peak) : Scenery weft shoreQ (scoreQ peak) (speeds 1.091) := by
  have r : Port weft (scoreQ peak).room :=
    ⟨fun _ => ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ => rfl⟩,
      fun _ => Modest.const (c := 1) (by simp)⟩
  refine Scenery.make Lamp.gridQ rfl Lamp.epsQ.1 Lamp.menuQ r RoomsQ.port
    (fun h => by cases h) RoomsQ.shore (fun h => by cases h) ?_
  intro _ x i j hi hj
  exact station_injective
    (StationLaw.unique (RoomsQ.land i x hi).1.2 (RoomsQ.land j x hj).1.2)

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
