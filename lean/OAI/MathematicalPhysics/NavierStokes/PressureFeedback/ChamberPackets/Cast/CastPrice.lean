module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cast.Floor
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Bands

/-!
# Price the impulses

Here we get both physical prices (`Runs.jet`, `Runs.label_price`)
and rough rates (`Runs.heard`). We base the physical prices on
sharp *values* in rated coordinates, via
the Col jet interpolation trick, then reading on a section.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped MovingDomain OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace PressureFeedback.ChamberPackets.Cast

open Hyperfinite hiding Ang
open Set MovingDomain Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Cadence
open FinalInsertion FinalInsertion.Gallery FinalInsertion.Nominal
open Cargo (PacketField fee)
open VX VX.Theater
open LayerGeneration
open Real (exp)

set_option autoImplicit false

open Runway

/-!
## Rough rates on slots

Rate algebra used both in accessing the K variations and in
deployment. Think `Deck.Vector`, but

* on slots, not the Deck sea;
* arena, tighter angle occupancy;
* one fixed vertical rate;
* a time rate chosen **after** specifying the domain;
* standard probe spectrum part of every scalar predicate.
-/

section
wvariable HarmonicTransfer.FarApart

theorem scaled {r : 𝓡} (hr : ‖r‖ ≤ fee 400) {b v} (hv : v ∈ cap b) :
    r • v ∈ oversized b := by
  have aux {x c : ℝ} (h : x ≤ exp c) :=
    (mul_le_mul_of_nonneg_left h (norm_nonneg r)).trans
      (mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _))
  refine ⟨?_, (pi_norm_le_iff_of_nonneg (by tfast)).mpr (fun i => ?_), ?_, fun i => ?_⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, norm_smul]
  · exact aux hv.1.1
  · exact (aux (hv.1.2 i)).trans (by split <;> tfast)
  · exact (aux (hv.1.2 2)).trans (by tfast)
  · exact aux (hv.2 i)

theorem cap_sub (b) : cap b ⊆ oversized b :=
  fun v hv => one_smul 𝓡 v ▸ scaled (r := 1) (by rw [norm_one]; tfast) hv

wvariable Runway

theorem Runway.thick (a : Leg) :
    ∀ᶠ b in atTop, JetThick (seats a.slot) (cap b) :=
  (fat a).mono fun b hb _ hz _ hv => hb _ hz _ (cap_sub b hv)

end

@[expose] section
variable [Scale]
variable {I : Set 𝓡}

theorem cap_anti [Params] : Antitone cap :=
  fun _ _ h => Relay.Deck.cap_mono h le_rfl

theorem cap_id [Params] (b z) : PositiveOrderJetBound (cap b) (fun y => y) z (cap b) :=
  .id Relay.Deck.zero_mem_cap Subset.rfl

variable [Material.Farm]

theorem openSeats (h : OpenRep I) (s : OpenRep arena) : OpenRep (seats I) :=
  h.prod (s.prod .univ)

theorem move_angle {z} (h : z ∈ seats I) (θ) : z + (0, 0, θ) ∈ seats I :=
  ⟨by simpa using h.1, by simpa using h.2.1, trivial⟩

variable [Params] [BufferedCylinder.Day] [Act] [LaunchLabels.Address] [Marker]

namespace Wave

variable {f g : Pt → 𝓡}

theorem jet (h : Wave I f) : ∃ C, ∀ᶠ b in atTop, ∀ z ∈ seats I, JetBound (cap b) f z C := by
  obtain ⟨b, C, j⟩ := h.rate
  exact ⟨C, (eventually_ge_atTop b).mono fun _ hb z hz => (j z hz).mono_set (cap_anti hb)⟩

theorem const (r : 𝓡) : Wave I (fun _ => r) :=
  ⟨.const _, ⟨0, _, fun _ _ => .const _⟩, fun _ _ _ => rfl, fun _ _ => StdBandR.const _,
    fun _ _ _ _ _ _ => rfl⟩

theorem add (h : Wave I f) (k : Wave I g) : Wave I (fun z => f z + g z) := by
  obtain ⟨_, a⟩ := h.jet
  obtain ⟨_, b⟩ := k.jet
  obtain ⟨_, p, q⟩ := (a.and b).exists
  exact ⟨h.reg.add k.reg, ⟨_, _, fun z hz => (p z hz).add (q z hz)⟩,
    fun i z hz => congrArg₂ _ (h.period i z hz) (k.period i z hz),
    fun z hz => StdBandR.add (h.tune z hz) (k.tune z hz),
    fun _ t _ x _ _ => congrArg₂ _ (h.quiet _ t _ x _ _) (k.quiet _ t _ x _ _)⟩

theorem mul (h : Wave I f) (k : Wave I g) : Wave I (fun z => f z * g z) := by
  obtain ⟨_, a⟩ := h.jet
  obtain ⟨_, b⟩ := k.jet
  obtain ⟨_, p, q⟩ := (a.and b).exists
  exact ⟨h.reg.mul k.reg, ⟨_, _, fun z hz => (p z hz).mul (q z hz)⟩,
    fun i z hz => congrArg₂ _ (h.period i z hz) (k.period i z hz),
    fun z hz => StdBandR.mul (h.tune z hz) (k.tune z hz),
    fun _ t _ x _ _ => congrArg₂ _ (h.quiet _ t _ x _ _) (k.quiet _ t _ x _ _)⟩

theorem neg (h : Wave I f) : Wave I (fun z => -f z) := by
  simpa using (const (-1)).mul h

theorem sub (h : Wave I f) (k : Wave I g) : Wave I (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type} {f : ι → Pt → 𝓡} (h : ∀ i, Wave I (f i)) (s : Finset ι) :
    Wave I (fun z => ∑ i ∈ s, f i z) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => add) (const 0) fun i _ => h i

theorem mono (h : Wave I f) {J} (s : J ⊆ I) : Wave J f where
  reg := h.reg.mono (prod_mono s Subset.rfl)
  rate := let ⟨_, _, j⟩ := h.rate; ⟨_, _, fun z hz => j z ⟨s hz.1, hz.2⟩⟩
  period i z hz := h.period i z ⟨s hz.1, hz.2⟩
  tune z hz := h.tune z ⟨s hz.1, hz.2⟩
  quiet t ht := h.quiet t (s ht)

theorem congr (h : Wave I f) (op : IsOpen (seats I)) (e : EqOn g f (seats I)) :
    Wave I g where
  reg := h.reg.congr e
  rate := let ⟨_, _, j⟩ := h.rate; ⟨_, _, fun z hz =>
    (j z hz).congr (mem_of_superset (op.mem_nhds hz) e)⟩
  period i z hz := by rw [e (move_angle hz _), e hz, h.period _ _ hz]
  tune z hz := by
    rw [show Relay.Deck.cycle g z = Relay.Deck.cycle f z from
      funext fun _ => e ⟨hz.1, hz.2.1, trivial⟩]
    exact h.tune z hz
  quiet _ ht _ hx θ η :=
    (e ⟨ht, hx.1, trivial⟩).trans ((h.quiet _ ht _ hx θ η).trans (e ⟨ht, hx.1, trivial⟩).symm)

end Wave

namespace Band

variable {f g : PacketField}

theorem add (h : Band I f) (k : Band I g) : Band I (fun z => f z + g z) :=
  fun i => (h i).add (k i)

theorem sub (h : Band I f) (k : Band I g) : Band I (fun z => f z - g z) :=
  fun i => (h i).sub (k i)

theorem smul (h : Band I f) (r : 𝓡) : Band I (r • f) :=
  fun i => (Wave.const r).mul (h i)

theorem cross (h : Band I f) (k : Band I g) : Band I (fun z => f z ⨯₃ g z) := by
  intro i
  fin_cases i
  · exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  · exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  · exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))

theorem mono (h : Band I f) {J} (s : J ⊆ I) : Band J f :=
  fun i => (h i).mono s

theorem congr (h : Band I f) (op : IsOpen (seats I)) (e : EqOn g f (seats I)) :
    Band I g :=
  fun i => (h i).congr op fun _ hz => congrFun (e hz) i

theorem reg (h : Band I f) : RegularOn f (seats I) :=
  .pi fun i => (h i).reg

theorem jet (h : Band I f) : ∃ C, ∀ᶠ b in atTop, ∀ z ∈ seats I, JetBound (cap b) f z C := by
  choose c j using fun i => (h i).jet
  obtain ⟨C, hC⟩ := Finite.exists_le c
  refine ⟨max C 0, ?_⟩
  filter_upwards [eventually_all.mpr j] with _ a z hz
  exact .pi (le_max_right _ _) fun i => (a i z hz).mono ((hC i).trans (le_max_left _ _))

end Band

def Organ (I : Set 𝓡) (f : Pt → AsymptoticMatrix3) :=
  ∀ i j, Wave I (fun z => f z i j)

namespace Organ
variable {f : Pt → AsymptoticMatrix3}

theorem mulVec (h : Organ I f) {g : PacketField} (k : Band I g) :
    Band I (fun z => f z *ᵥ g z) :=
  fun i => Wave.sum (fun j => (h i j).mul (k j)) Finset.univ

theorem adj (h : Organ I f) : Organ I (fun z => (f z).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two,
    Matrix.submatrix_apply]
  exact (Wave.const _).mul (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _)))

theorem inverse (h : Organ I f) (op : IsOpen (seats I))
    (d : ∀ z ∈ seats I, (f z).det = 1) : Organ I (fun z => (f z)⁻¹) :=
  fun i j => (h.adj i j).congr op fun z hz => by
    simp only [inv_of_det_one (d z hz)]

end Organ

namespace Wave

theorem glue {f : Pt → 𝓡} {ι : Type} [Finite ι] (J : ι → Set 𝓡)
    (cover : ∀ t ∈ I, ∃ i, t ∈ J i) (op : ∀ i, OpenRep (seats (J i)))
    (h : ∀ i, Wave (J i) f) : Wave I f where
  reg := (regularOn_iUnion op (fun i => (h i).reg)).mono fun z hz =>
    let ⟨i, x⟩ := cover z.1 hz.1
    mem_iUnion.mpr ⟨i, x, hz.2⟩
  rate := by
    choose c k using fun i => (h i).jet
    obtain ⟨C, hC⟩ := Finite.exists_le c
    obtain ⟨b, j⟩ := (eventually_all.mpr k).exists
    refine ⟨b, C, fun z hz => ?_⟩
    obtain ⟨i, e⟩ := cover z.1 hz.1
    exact (j i z ⟨e, hz.2⟩).mono (hC i)
  period k z hz :=
    let ⟨i, e⟩ := cover z.1 hz.1
    (h i).period k z ⟨e, hz.2⟩
  tune z hz :=
    let ⟨i, e⟩ := cover z.1 hz.1
    (h i).tune z ⟨e, hz.2⟩
  quiet t ht :=
    let ⟨i, e⟩ := cover t ht
    (h i).quiet t e

end Wave

namespace Band

variable {f : PacketField}

theorem glue {ι : Type} [Finite ι] (J : ι → Set 𝓡)
    (cover : ∀ t ∈ I, ∃ i, t ∈ J i) (op : ∀ i, OpenRep (seats (J i)))
    (h : ∀ i, Band (J i) f) : Band I f :=
  fun x => Wave.glue J cover op fun i => h i x

theorem period (h : Band I f) (i) (z) (hz : z ∈ seats I) :
    f (z + (0, 0, Pi.single i 1)) = f z :=
  funext fun k => (h k).period i z hz

theorem quiet (h : Band I f) (t) (ht : t ∈ I) (x) (hx : x ∈ arena \ angle) (θ η) :
    f (t, x, θ) = f (t, x, η) :=
  funext fun k => (h k).quiet t ht x hx θ η

theorem mk (reg : RegularOn f (seats I)) {b C}
    (jet : ∀ z ∈ seats I, JetBound (cap b) f z C)
    (period : ∀ i z, z ∈ seats I → f (z + (0, 0, Pi.single i 1)) = f z)
    (tune : ∀ z ∈ seats I, ∀ i, StdBandR (fun ξ => Relay.Deck.cycle f z ξ i))
    (quiet : ∀ t ∈ I, ∀ x ∈ arena \ angle, ∀ θ η, f (t, x, θ) = f (t, x, η)) :
    Band I f :=
  fun i => ⟨reg.apply i, ⟨b, C, fun z hz => (jet z hz).apply i⟩,
    fun k z hz => congrFun (period k z hz) i, fun z hz => tune z hz i,
    fun t ht x hx θ η => congrFun (quiet t ht x hx θ η) i⟩

end Band

end

section
variable [Scale] [p : Params] [FinalInsertion.Stage]

theorem seat_unseat {E : Type} (β) (f : FinalInsertion.Ang → Stage → E) :
    seat β (unseat f) = f β := by
  funext z
  simp [seat, unseat, watch]

theorem unseat_seat {E : Type} (f : Pt → E) :
    unseat (fun β => seat β f) = f := by
  funext z
  simp [seat, unseat, watch]

end

section
variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [Material.Farm] [LaunchLabels.Address] [Marker]
variable [FinalInsertion.Stage] [Nominal] [FinalInsertion.Room] [Gates]

namespace Runs

variable {m : Show} {ψ : Shape} {D : Roles} {h : Vec} (r : Runs m ψ D h)
  {i : ℕ} (hi : i ≤ nodeV)

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Material.Farm] [LaunchLabels.Address] [Marker] in
theorem spool_eq (β) : seat β (castLeg m ψ D i) = spool (atPhase ψ β) (flux β)
    (seat β (m.leg i).Y) (seat β (D i)) := by
  rw [castLeg, seat_unseat]

include r hi

theorem bar (β) : Bar (m.leg i).slot arena ink (flux β) (seat β (m.leg i).Y)
    (seat β (castLeg m ψ D i)) h := by
  rw [spool_eq]
  exact (r.spun hi β).bar

end Runs
end

section
variable [Scale] [p : Params] [FinalInsertion.Stage]

theorem unseat_back {E : Type} (f : Pt → E) (t x θ) :
    seat (θ - Stage.reed.phase x) f (t, x) = f (t, x, θ) :=
  congrFun (unseat_seat f) (t, x, θ)

wvariable Floor HarmonicTransfer.FarApart

omit [HarmonicTransfer.FarApart] in
private theorem beat {I} (op : OpenRep I) {f} (h : Wave I f) (v) :
    Wave I (dirDerivWithin univ v f) := by
  have o := (openSeats op Floor.stage).isOpen
  refine ⟨h.reg.cds_univ o [v], ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, C, j⟩ := h.rate
    obtain ⟨_, p, k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (show cap b ∈ 𝓝 0 from Relay.Deck.cap_nhds)
    exact ⟨b, _, fun z hz => (j z hz).dirDerivWithin_of_ball_subset p k v⟩
  · intro i z hz
    rw [← dirDerivWithin_comp_add_right]
    exact dirDerivWithin_congr_near (mem_of_superset (o.mem_nhds hz) fun _ hy => h.period i _ hy) v
  · exact fun _ hz => Relay.Deck.band_cycle_dirDerivWithin o (fun _ => move_angle) h.reg h.tune hz v
  · exact Relay.Deck.quiet_dirDerivWithin op.isOpen Floor.zone h.quiet v

private def label : Pt →L[𝓡] AsymptoticVector3 :=
  (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)

private theorem root (i) (I) :
    Wave I (fun z => Stage.reed.phase z.2.1 i) := by
  refine ⟨(Floor.phase.comp RegularOn.id.snd.fst (mapsTo_univ ..)).apply i,
    ⟨0, fee 836, fun z hz => ?_⟩, fun _ _ _ => by simp,
    fun z _ => StdBandR.const (Stage.reed.phase z.2.1 i),
    fun _ _ _ _ _ _ => rfl⟩
  refine ((Floor.jet hz.2.1).comp (f := fun z : Pt => z.2.1) (x := z)
    ((cap_id _ _).clm label ?_)).apply i
  intro v hv
  change v.2.1 ∈ Master.window
  exact ⟨(norm_hor_le _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun j => (hv.1.2 j).trans (by split <;> tfast)), (hv.1.2 2).trans (by tfast)⟩

private theorem chord {I} (op : OpenRep I) (j k) :
    Wave I (fun z => dirDerivWithin univ (asymptoticUnitVec j) Stage.reed.phase z.2.1 k) := by
  convert beat op (root k I) (0, asymptoticUnitVec j, 0) using 1
  funext z
  have p := Floor.phase.regAt (x := z.2.1) univ_mem
  rw [← p.cdr.dirDerivWithin_apply]
  symm
  refine ((p.apply k).cdr.dirDerivWithin_comp (f := label) (x := z)
    (RegularAt.id.snd.fst).cdr (mapsTo_univ ..) _).trans ?_
  rw [show dirDerivWithin univ ((0, asymptoticUnitVec j, 0) : Pt) label z =
    asymptoticUnitVec j by rw [dirDerivWithin_univ, label.fderiv]; rfl]
  rfl

-- Dummy to use the seat calculus in `Relay.LeafOps` (only the phase matters).
private def keyboard : Relay.Deck :=
  ⟨⟨⟨0, 0⟩, ∅, ∅⟩, ∅, Stage.reed.phase, 0, 0, 0, 0⟩

omit [HarmonicTransfer.FarApart] in
private theorem pulse {I} (op : OpenRep I) {f} (h : Band I f) (d) :
    Band I (dirDerivWithin univ d f) :=
  fun i =>
    let o := (openSeats op Floor.stage).isOpen
    (beat op (h i) d).congr o fun _ hz =>
      ((h.reg.regAt (o.mem_nhds hz)).cdr.dirDerivWithin_apply i d).symm

omit [HarmonicTransfer.FarApart] in
private theorem tempo {I} (op : OpenRep I) {f : PacketField} (h : Band I f) :
    Band I (unseat fun β => MovingDomain.dot (seat β f)) := by
  have o := (openSeats op Floor.stage).isOpen
  refine (pulse op h (1, 0)).congr o ?_
  rintro ⟨t, x, θ⟩ hz
  exact (keyboard.sect_time Floor.phase _
    (h.reg.regAt (o.mem_nhds ⟨hz.1, hz.2.1, trivial⟩))).trans
      (unseat_back (dirDerivWithin univ (1, 0) f) t x θ)

private theorem keys {I} (op : OpenRep I) {f : PacketField} (h : Band I f) :
    Organ I (unseat fun β => MovingDomain.frame (seat β f)) := by
  intro i j
  have b : Wave I (fun z => keyboard.tack j f z i) := by
    simp_rw [Relay.Deck.tack_eq, Pi.add_apply, Finset.sum_apply]
    exact (pulse op h _ i).add (Wave.sum (fun k => (chord op j k).mul (pulse op h _ i)) _)
  have o := (openSeats op Floor.stage).isOpen
  refine b.congr o ?_
  rintro ⟨t, x, θ⟩ hz
  let β := θ - Stage.reed.phase x
  have r : Regular keyboard.phase := Floor.phase
  have a := h.reg.regAt (x := (t, x, keyboard.phase x + β)) (o.mem_nhds ⟨hz.1, hz.2.1, trivial⟩)
  exact congrFun (((keyboard.sect_regular r β a).dirDerivWithin_right _).trans
    ((keyboard.sect_tack r β a j).trans (unseat_back _ t x θ))) i

private theorem song {I} (op : OpenRep I) {ψ} (h : Band I (sing ψ)) :
    Band I (unseat fun β z => Gallery.flux ψ β z.2) := by
  have k := keys op h
  intro i
  fin_cases i
  · exact (k 2 1).sub (k 1 2)
  · exact (k 0 2).sub (k 2 0)
  · exact (k 1 0).sub (k 0 1)

wvariable Scripted Flood

theorem Runs.heard {m ψ D h} (r : Runs m ψ D h) {i} (hi : i ≤ nodeV) (hp : nodeF ≤ i) :
    Band (m.leg i).slot (castLeg m ψ D i) ∧
    Band (m.leg i).slot (pulledBeam m ψ D i) := by
  have op := (m.leg i).open_slot
  have o := (openSeats op Floor.stage).isOpen
  have ok := m.watch hi
  have prime := m.prime hi hp
  have y := Flood.position _ ok prime
  have d := r.tracks hi hp
  have S := ((keys op y).inverse o (fun z hz =>
    (r.bar hi _).move.vol _ ⟨hz.1, hz.2.1⟩)).mulVec d
  constructor
  · refine ((Flood.launch r.letter.toScript _).add
      (S.cross (song op (Flood.launch Scripted.writes _)))).congr o ?_
    rintro ⟨t, x, θ⟩ -
    simp only [castLeg, unseat, spool, unseat_back, SupplementaryPaths.dz, atPhase, sing]
    rw [add_sub_cancel]
  · refine (((tempo op d).sub ((keys op (tempo op y)).mulVec S)).sub (r.air hi)).congr o ?_
    rintro ⟨t, x, θ⟩ hz
    simp only [pulledBeam, unseat, castBeam, Function.comp_apply, Runs.spool_eq]
    rw [(r.spun hi _).beam (t, x) ⟨hz.1, hz.2.1⟩,
      VorticityClearance.stir, seat_unseat, MovingDomain.along,
      unseat_back, unseat_back, Matrix.mulVec_mulVec]
    rfl

end

/-! ## Physical pricing -/

private abbrev row [Scale] [Params] := Metric.closedBall (0 : AsymptoticVector3) (fee 882)⁻¹

section
variable [Scale] [Params] [HarmonicTransfer.FarApart]

open Material in
private theorem put_row {Y f : AsymptoticVector3 → AsymptoticVector3} {Ω K}
    (g : MovingDomain.Place Ω Y) (sub : MovingDomain.Inset Ω K) (support : MovingDomain.Inside Ω K f)
    (j : ∀ x ∈ Ω, JetBound row Y x 1)
    (u : ∀ x ∈ Ω, JetBound row f x (fee 910)) (z) :
    JetBound (Metric.closedBall 0 (fee 930)⁻¹) (MovingDomain.put Ω Y f) z (fee 930) := by
  by_cases h : z ∈ Y '' Ω
  case neg =>
    exact ((JetBound.const 0).congr (g.eventually_put_off sub support h)).mono
      (norm_zero.trans_le (by tfast))
  obtain ⟨x, hx, rfl⟩ := h
  have a : Metric.closedBall (0 : AsymptoticVector3) (fee 910)⁻¹ ⊆ row :=
    Metric.closedBall_subset_closedBall (by tfast)
  have jY : Soft (fee 910) Y x := ((j x hx).mono_set a).mono (by tfast)
  refine Soft.raise (Soft.down jY (by tfast)
    (by rw [g.vol x hx, norm_one]; tfast) ?_) (by tfast) (by tfast)
  exact ((u x hx).mono_set a).congr (mem_of_superset (g.nhds hx) fun _ hy => g.put_apply hy)

end

section
variable [Scale] [p : Params]
wvariable Floor HarmonicTransfer.FarApart

private theorem section_map {x} (hx : x ∈ arena) (t b β) :
    PositiveOrderJetBound row (fun y => (t, y, Stage.reed.phase y + β)) x (cap b) := by
  have sub : {v | ‖v‖ ≤ (fee 812)⁻¹} ⊆ Master.window :=
    fun v h => ⟨(norm_hor_le v).trans (le_trans h (by tfast)),
      (norm_le_pi_norm _ 2).trans (le_trans h (by tfast))⟩
  have j : PositiveOrderJetBound row Stage.reed.phase x {v | ‖v‖ ≤ (fee 801)⁻¹} := by
    rw [row, ← um_box_eq]
    exact ((Floor.jet hx).mono_set sub).map.narrow (by tfast) (by tfast) (by tfast)
  have z : (0 : AsymptoticVector3) ∈ row :=
    Metric.mem_closedBall_self (by tfast)
  refine ((PositiveOrderJetBound.const t (mem_singleton (0 : 𝓡))).prod
    ((PositiveOrderJetBound.id z Subset.rfl).prod (j.add_const β))).mono ?_
  rintro ⟨_, v, a⟩ ⟨rfl, hv, ha⟩
  refine ⟨⟨norm_zero.trans_le (Real.exp_nonneg _), ?_⟩,
    fun i => (norm_le_pi_norm _ i).trans (le_trans ha (by
      unfold Relay.Deck.angleRate; split <;> tfast))⟩
  rw [mem_closedBall_zero_iff] at hv
  exact fun i => (norm_le_pi_norm _ i).trans (hv.trans (by split <;> tfast))

wvariable Runway

private theorem seated {a : Leg} {f : PacketField}
    (g : Band a.slot f) {A} (h : ∀ z ∈ seats a.slot, ‖f z‖ ≤ A)
    (β) {t} (ht : t ∈ a.slot) {x} (hx : x ∈ arena) :
    JetBound row (MovingDomain.freeze (seat β f) t) x A := by
  obtain ⟨_, j⟩ := g.jet
  obtain ⟨b, k, d⟩ := (j.and (thick a)).exists
  refine JetBound.comp (f := (fun y => (t, y, Stage.reed.phase y + β))) ?_ (section_map hx t b β)
  exact g.reg.interp (openSeats a.open_slot Floor.stage).isOpen Subset.rfl
    d.step k h _ ⟨ht, hx, trivial⟩

section
wvariable Flood Scripted

private theorem flux_norm (β) {x} (hx : x ∈ arena) :
    ‖flux β x‖ ≤ fee 884 := by
  have g := Flood.launch Scripted.writes Leg.station.slot
  have ht : t2.start nodeV ∈ Leg.station.slot :=
    Show.station ▸ Show.long.start le_rfl
  have j : JetBound row
    (fun y => Gallery.atPhase picture.potential β y • asymptoticUnitVec 2) x (fee 854) :=
    seated g (fun z _ => by
      rw [sing, norm_smul, norm_asymptoticUnitVec, mul_one]
      exact (Scripted.writes.jet _).norm) β ht hx
  rw [flux, Gallery.flux, ccurl_eq_axial]
  exact (norm_axial_le _).trans ((j.cjac (by tfast) Subset.rfl).norm.trans (by tfast))

end

wvariable Release Flood

private theorem pos_row {a : Leg} (ok : a.Watch) (prime : a.prime)
    (β) {t} (ht : t ∈ a.slot) {x} (hx : x ∈ arena) :
    JetBound row (MovingDomain.freeze (seat β a.Y) t) x 1 :=
  seated (Flood.position a ok prime) (fun z hz => (Release.safe a ok z hz).here)
    β ht hx

end

namespace Runs

wvariable Floor HarmonicTransfer.FarApart Runway Release Flood Scripted

variable {m : Show} {ψ : Shape} {D : Roles} {h : Vec} (r : Runs m ψ D h)
  {i : ℕ} (hi : i ≤ nodeV)
include r hi

variable (β : FinalInsertion.Ang)

/-- Sharp impulse values. Even early on, if given a bound on the frame. -/
theorem label_price (z) (hz : z ∈ (m.leg i).slot ×ˢ arena) :
    let y := seat β (m.leg i).Y
    let k := seat β (castLeg m ψ D i)
    (nodeF ≤ i ∨ ‖MovingDomain.frame y z‖ ≤ fee 898) →
      ‖k z‖ ≤ m.ticket * fee 899 ∧ ‖MovingDomain.worldForm y k z‖ ≤ m.ticket * fee 899 := by
  intro y k hf
  have f : ‖MovingDomain.frame y z‖ ≤ fee 898 :=
    hf.elim (fun p => ((pos_row (m.watch hi) (m.prime hi p) β hz.1 hz.2).cjac
      (by tfast) Subset.rfl).norm.trans (by tfast)) id
  have vol : (MovingDomain.frame y z).det = 1 := (r.bar hi β).move.vol z hz
  have v : ‖(MovingDomain.frame y z)⁻¹‖ ≤ fee 898.1 :=
    (norm_inv_matrix_unit (by simp [vol]) f).trans (show fee 898 ^ 2 ≤ _ by tfast)
  have t : 0 ≤ m.ticket := by cases m <;> tfast
  have w : ‖k z‖ ≤ m.ticket * fee 898.5 := by
    unfold k
    rw [spool_eq, spool]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [SupplementaryPaths.dz, norm_smul, norm_asymptoticUnitVec, mul_one]
      exact (r.cheap _).trans (le_mul_of_one_le_right t (by tfast))
    · have d : ‖seat β (D i) z‖ ≤ m.ticket := r.price hi _ ⟨hz.1, hz.2, trivial⟩
      refine (norm_crossProduct_le ..).trans
        ((mul_le_mul ((norm_mulVec_le ..).trans (mul_le_mul v d (norm_nonneg _) (by tfast)))
          (flux_norm β hz.2) (norm_nonneg _) (mul_nonneg (by tfast) t)).trans ?_)
      rw [mul_comm _ m.ticket, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by tfast) t
  refine ⟨w.trans (mul_le_mul_of_nonneg_left (by tfast) t),
    (norm_mulVec_le ..).trans ((mul_le_mul ((Matrix.norm_transpose _).trans_le v)
      w (norm_nonneg _) (by tfast)).trans ?_)⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by tfast) t

private theorem sent_row (p : nodeF ≤ i) (hf : Band (m.leg i).slot (castLeg m ψ D i))
    {t} (ht : t ∈ (m.leg i).slot) {x} (hx : x ∈ arena) :
    JetBound row (MovingDomain.freeze (MovingDomain.worldForm (seat β (m.leg i).Y)
      (seat β (castLeg m ψ D i))) t) x (fee 910) := by
  have a (z) (hz : z ∈ seats (m.leg i).slot) : ‖castLeg m ψ D i z‖ ≤ fee 901 := by
    rw [← unseat_seat (castLeg m ψ D i), unseat]
    exact (r.label_price hi _ _ ⟨hz.1, hz.2.1⟩ (.inl p)).1.trans (by cases m <;> tfast)
  have j := seated hf a β ht hx
  have u := pos_row (m.watch hi) (m.prime hi p) β ht hx
  refine ((((u.cjac (by tfast) Subset.rfl).adjugate.transpose.mulVec j).mono
    (by tfast)).congr ?_)
  filter_upwards [Floor.stage.isOpen.mem_nhds hx] with v hv
  rw [MovingDomain.freeze, MovingDomain.worldForm,
    inv_of_det_one ((r.bar hi β).move.vol (t, v) ⟨ht, hv⟩)]
  rfl

end Runs

section
wvariable Floor HarmonicTransfer.FarApart Runway Release Flood Scripted

/-- Physical rough rate at season-relevant times. -/
theorem Runs.jet {m ψ D h} (r : Runs m ψ D h) {i} (hi : i ≤ nodeV) (p : nodeF ≤ i)
    {t} (ht : t ∈ (m.leg i).slot) (β y) :
    JetBound (Metric.closedBall 0 (fee 930)⁻¹)
      (MovingDomain.freeze (impulse arena (seat β (m.leg i).Y)
        (seat β (castLeg m ψ D i))) t) y (fee 930) :=
  let g := r.bar hi β
  put_row (g.place ht) g.inset (g.sent_inside_freeze ht)
    (fun _ hx => pos_row (m.watch hi) (m.prime hi p) β ht hx)
    (fun _ hx => r.sent_row hi β p (r.heard hi p).1 ht hx) y

end

end PressureFeedback.ChamberPackets.Cast

end

end OAI.MathematicalPhysics.NavierStokes
