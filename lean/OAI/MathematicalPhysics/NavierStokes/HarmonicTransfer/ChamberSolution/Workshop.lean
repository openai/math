module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Across
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Forge
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.ProofInk
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Geometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Restore.PhysicalLayerRestore
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Witness
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Annals: returning to slot units

Return physical layers as well as the trials under them
(`workshop`, producing the `Annals` and `Report`).

* Realization: apply verification to the two trials, after
  promotion to slot units; glue actual physical layers on the overlap.
* Idle: history on the whole window and insensitivity up to the kick.
  For that we have a second application of alignment, comparing slices
  of idle vs. actual trials. No need for a canonical choice
  of physical layer: matching on the relevant slice follows from the
  display and realization predicates.
* Delivery of particles: each era also delivers transport for the
  entire film, which in particular delivers transport for seeds
  (support using germs at zero stress).
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Set ThroughLayer
open scoped FastCol

/-! ## Realization -/

section
open Slot
open PhysicalLayer (Trial)
variable [Scale]

lemma physical_congr {T : Trial} {L M : Vortex}
    (h : PhysicalLayer.Physical T L) (e : EqOn M L T.base) :
    PhysicalLayer.Physical T M where
  toScene := h.toScene
  baseRep := h.baseRep
  pull {s} m i j := by rw [e m.1]; exact h.pull m i j
  history := {
    toEvolving := h.history.toEvolving.congr (fun _ _ => rfl) (fun _ _ => rfl) e.symm
    frame := fun p hp => by rw [e hp]; exact h.history.frame p hp }
  price _ _ p hp tag := (h.price p hp tag).price_congr
    (e.symm.eventuallyEq_of_mem (h.history.isOpen.mem_nhds hp))
  vel s m := by rw [Vortex.b, e m.1]; exact h.vel s m
  a s m := by rw [e m.1]; exact h.a s m
  w s m := by rw [e m.1]; exact h.w s m
  closed s m := by rw [e m.1]; exact h.closed s m
  force s m := by rw [e m.1]; exact h.force s m
  bVac s m := by rw [Vortex.b, e m.1.1]; exact h.bVac s m
  zero s m := by rw [e m.1.1]; exact h.zero s m

variable [Params]

lemma promote_tag [FarApart] [Skyline]
    {f : Reel} {F C e k T} (h : f.Reach F C e late terminalRate k T)
    (q) (hq : q ∈ T.promote.base) :
    PhysicalLayer.SceneTag (tagCost ^ 10) (spanWidth q.1) T.promote q := by
  have g := h.tag (Trial.earlier q) hq
  rw [terminalRate, show (Trial.earlier q).1 = term q.1 by rfl, slot_term] at g
  exact PhysicalLayer.Restore.tag (by trop []) (by trop []) (by trop []) le_rfl g

variable [Capacity] [MovingLoop] [MovingLoop.Wind] [EmissionCurve] [Skyline] [Prelude] [Finale]

variable {p : Prompt} {L R : Trial}

lemma Pair.coeff (h : Pair p L R) : R.promote.coeff = Prod.snd := by
  funext b
  change vStar / hStar * R.coeff (Trial.earlier b) = _
  rw [h.showR.coeff]
  exact accel_mul _

variable [Seam.Floe] [FinaleLaw] [FarApart] [MovingLoop.Room]

lemma Pair.air (h : Pair p L R) (s : Spot) (m : s ∈ R.promote.world) :
    R.promote.H s = input p s.1.1 s.2 := by
  have b := h.promote_base ▸ m.1
  have rest := calm b.1
  rw [input, Pi.add_apply, funext rest.potential, Incident.slotVel]
  change vStar • R.H (Trial.lab s) = _
  rw [h.showR.incident (show Trial.lab s ∈ R.world from ⟨m.1, trivial⟩), cgrad_const, zero_add]
  exact congrArg (vStar • ·) (FinaleLaw.incident h.ok _ b.2 _ (term_late.mpr b.1) _)

variable [Seam.Iced]

/-- One layer works in both eras, thanks to slice alignment.
Only agree on the layer, not necessarily on all verification fields. -/
lemma Pair.realize [NearlyInternal.ColKernelTheory] (h : Pair p L R) :
    ∃ l, PhysicalLayer.Physical L l ∧ PhysicalLayer.Physical R.promote l := by
  obtain ⟨l, a⟩ := PhysicalLayer.verify L (h.showL.base.symm ▸ open_base open_first)
    (.inl h.left.direct) ⟨_, fun b m => ⟨_, h.left.firstEra.tag b m⟩⟩
  obtain ⟨r, c⟩ := PhysicalLayer.verify R.promote (h.promote_base.symm ▸ open_base open_second)
    (.inr ⟨_, PhysicalLayer.Restore.dynamic h.dynamic⟩)
    ⟨_, fun b m => ⟨_, promote_tag h.right.toReach b m⟩⟩
  classical
  refine ⟨(fun b => if b ∈ L.base then l b else r b),
    physical_congr a (fun _ m => ite_eq_left m), physical_congr c ?_⟩
  intro b m
  by_cases n : b ∈ L.base
  · simp only [ite_eq_left n]
    rw [h.promote_base] at m
    rw [h.showL.base] at n
    exact PhysicalLayer.Physical.aligned a c (h.aligned ⟨⟨n.1, m.1⟩, m.2⟩)
  · exact ite_eq_right n

lemma assemble [FirstLaw] [NearlyInternal.ColKernelTheory] [EmissionCurve.Props]
    [Layout] [ChargingGeometry.Selected] [SkylineLaw]
    (p : Prompt) :
    ∃ L R l, p.OK → Pair p L R ∧ PhysicalLayer.Physical L l ∧ PhysicalLayer.Physical R.promote l := by
  by_cases m : p.OK
  · obtain ⟨L, a⟩ := FirstLaw.play m
    obtain ⟨R, c⟩ := (evening_good m).realize
    have pair : Pair p L R := ⟨m, a, c⟩
    obtain ⟨l, h⟩ := pair.realize
    exact ⟨_, _, _, fun _ => ⟨pair, h⟩⟩
  · let t : Trial := ⟨⟨0, ∅, 0, ∅, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0⟩
    exact ⟨t, t, 0, fun o => (m o).elim⟩

end

/-! ## Idle: comparing slices -/

section
open Slot Filter
open PhysicalLayer (Trial)

variable [Scale]

lemma strand_slice {T : Trial} (a : PhysicalLayer.Scene T) {b x} (m : (b, x) ∈ T.film) :
    T.strand (b, x) = dirDerivWithin univ (T.w (b, x)) (fun y => T.Y (b, y)) x :=
  ((a.reg (a.filmFull m)).dirDerivWithin_right _).symm

variable [Params]

/-- Even partial agreement on a single stress slice gives physical
alignment at that stress. `Aligned` is designed not to require any
stress derivatives. -/
lemma same_slice [Skyline] {T U : Trial} {f g : Reel} {I J : Set 𝓡} {F k}
    (h : f.Displays F I k T) (h' : g.Displays F I k U)
    (a : PhysicalLayer.Scene T) (a' : PhysicalLayer.Scene U)
    {b} (hb : b ∈ base I) (ht : b.1 ∈ J) (e : (f b.2).Alike J (g b.2)) :
    PhysicalLayer.Aligned T U b := by
  have agree {x : AsymptoticVector3} (m : (b, x) ∈ floorSet I) :
      T.Y (b, x) = U.Y (b, x) ∧ T.V (b, x) = U.V (b, x) ∧ T.w (b, x) = U.w (b, x) := by
    have c := readPin_covers (x 2)
    have r := h.atPin m c
    have r' := h'.atPin m c
    let p := readPin (x 2)
    have d : f.patch p (b, x) = g.patch p (b, x) :=
      e _ _ ⟨ht, p.y_mem, c.mem m.2⟩
    exact ⟨by rw [r.Y, r'.Y, Reel.place, Reel.place, d],
      cyl_inj _ (by rw [r.V, r'.V, d]), by rw [r.w, r'.w, d]⟩
  have films : T.film = U.film := by
    unfold PhysicalLayer.Slab.film PhysicalLayer.Slab.strip
    rw [h.base, h'.base, h.top, h'.top]
  have u : IsOpen (floorSet I) := h.full ▸ a.fullOpen
  refine ⟨h.base.symm ▸ hb, h'.base.symm ▸ hb, ?_, ?_⟩
  · intro x m
    have n := films ▸ m
    have l := h.full ▸ a.filmFull m
    obtain ⟨y, v, w⟩ := agree l
    refine ⟨x, n, y, v, by rw [h.a, h'.a], ?_⟩
    rw [strand_slice a m, strand_slice a' n, h.cut, h'.cut, w]
    congr 1
    apply dirDerivWithin_congr_near
    exact (((continuous_const.prodMk continuous_id).tendsto x).eventually
      (u.eventually_mem l)).mono fun _ z => (agree z).1
  · intro x m
    exact ⟨x, films.symm ▸ m, (agree (h'.full ▸ a'.filmFull m)).1⟩

lemma promote_aligned {T U : Trial} {b}
    (h : PhysicalLayer.Aligned T U (Trial.earlier b)) :
    PhysicalLayer.Aligned T.promote U.promote b where
  left := h.left
  right := h.right
  toRight x m := by
    obtain ⟨y, n, z, v, e, c⟩ := h.toRight x m
    refine ⟨y, n, congrArg (rStar • ·) z, ?_, e, ?_⟩
    · rw [PhysicalLayer.Restore.vel, PhysicalLayer.Restore.vel]
      exact congrArg _ v
    · rw [PhysicalLayer.Restore.strand, PhysicalLayer.Restore.strand,
        smul_comm _ rStar, smul_comm _ rStar]
      exact congrArg _ c
  toLeft y n := by
    obtain ⟨x, m, z⟩ := h.toLeft y n
    exact ⟨x, m, congrArg (rStar • ·) z⟩

lemma base_split [FarApart] : base hours = base first ∪ base second := by
  rw [hours_split, base, union_prod]
  rfl

variable [Capacity] [MovingLoop.Wind] [Annals] {p : Prompt}

lemma Headlines.historic {T I D} (h : Headlines p I T D) :
    (Annals.layer p).Historic (ChamberSolution.base I) (fun s => input p s.1) Prod.snd := by
  rw [← h.base]
  exact ⟨h.history.toEvolving.congr
    (fun q m => funext fun x => h.H (q, x) ⟨m, trivial⟩)
    (fun _ _ => congrFun h.coeff _) (fun _ _ => rfl), h.history.frame⟩

variable [MovingLoop] [FarApart] [EmissionCurve] [Skyline] [Prelude] [Finale] [Report]

lemma News.historic (h : News p) :
    (Annals.layer p).Historic (ChamberSolution.base hours) (fun s => input p s.1) Prod.snd := by
  have l := h.leftHead.historic
  have r := h.rightHead.historic
  rw [base_split]
  exact ⟨l.toEvolving.union r.toEvolving (open_base open_first) (open_base open_second),
    fun p m => Or.elim m (l.frame p) (r.frame p)⟩

variable [Seam.Floe] [FinaleLaw] [FirstLaw] [NearlyInternal.ColKernelTheory]

lemma idle (ok : p.OK) (h : News p) (g : News p.idle)
    (b) (m : b ∈ base hours) (k : b.1 ≤ kick) :
    Annals.layer p b = Annals.layer p.idle b := by
  rw [base_split] at m
  rcases m with m | m
  · apply PhysicalLayer.Physical.aligned h.leftHead.toPhysical g.leftHead.toPhysical
    apply same_slice h.firstEra.toDisplays g.firstEra.toDisplays
      h.leftHead.toScene g.leftHead.toScene m m.1
    rw [FirstLaw.idle]
    exact fun _ _ _ _ => rfl
  · apply PhysicalLayer.Physical.aligned h.rightHead.toPhysical g.rightHead.toPhysical
    have t := term_late.mpr m.1
    exact promote_aligned
      (same_slice (J := late ∩ Iic (term kick)) h.secondEra.toDisplays g.secondEra.toDisplays
        h.dynamic.toScene g.dynamic.toScene ⟨t, m.2⟩
        ⟨t, term_mono k⟩ (FinaleLaw.idle ok _ m.2))

end

/-!
## Delivery of particles

In each era we already have transport in the slightly enlarged chart,
verification of the film in physical coordinates, and cost tags in
the chart coordinates. We combine these and keep track of locations,
including end clearance of the beam.

For clearance we use the reference collars into which the films fit.
-/

open PhysicalLayer Report

section
variable [Scale] [P : Params]

/-! ### Clearance -/

/-- The rail collar itself clears the beam. -/
theorem emissionCurve_clear
    [EmissionCurve] [EmissionCurve.Props] [FarApart]
    {s} (hs : s ∈ second) {y : AsymptoticVector3} (hy : ‖y 2‖ < 1) :
    Slot.clearance s (Slot.rStar • EmissionCurve.chart y) := by
  have hr : 0 < ‖Slot.rStar‖ := norm_pos_iff.mpr Slot.rStar_pos.ne'
  constructor
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (EmissionCurve.Track.size y hy) hr.le).trans_eq
      (mul_inv_cancel₀ hr.ne')
  intro h1
  let z := -(Slot.term s * U) • (asymptoticUnitVec 2 : AsymptoticVector3)
  have hc : Slot.center s = Slot.rStar • z := by
    simpa only [Slot.slot_term] using Slot.center_slot (Slot.term s)
  rw [hc, ← smul_sub, cmag_smul, abs_of_pos Slot.rStar_pos,
    div_eq_mul_one_div, mul_le_mul_iff_right₀ Slot.rStar_pos]
  by_contra! h
  have far := EmissionCurve.Track.aperture_clear (Time.norm_le (Slot.term_dom hs.2 h1)) h.le y hy
  norm_num [z] at far

theorem right_clear
    [EmissionCurve] [EmissionCurve.Props] [FarApart] [Skyline]
    {f : Reel} {T} (h : f.Reach rail (EmissionCurve.collar (base late)) f.vac
      late terminalRate terminalCoeff T) {s σ x}
    (hx : x ∈ T.promote.shell σ s) :
    Slot.clearance s x := by
  obtain ⟨z, hz, rfl⟩ := Slab.mem_shell.mp hx
  obtain ⟨_, g⟩ := h.inlay
  let a : Spot := ((Slot.term s, σ), z)
  have m : a ∈ T.full := ⟨hz.1, g.cover hz.2⟩
  rw [show T.promote.Y ((s, σ), z) = Slot.rStar • T.Y a by rfl, g.eqn m]
  exact emissionCurve_clear (term_late.mp (h.base ▸ m.1).1) (EmissionCurve.Track.narrow (g.maps m))

omit [Params] in
theorem rev_le (θ : 𝓡) (v : 𝓡 × 𝓡) :
    cmag (MovingLoop.rev θ v) ≤ cmag v := by
  have le {x : 𝓡} (hx : |x| ≤ 1) : |v.1 * x| ≤ max |v.1| |v.2| := by
    rw [abs_mul]
    exact le_max_of_le_left (mul_le_of_le_one_right (abs_nonneg _) hx)
  obtain ⟨i, hi⟩ := cmag_pi_max (MovingLoop.rev θ v)
  rw [hi, cmag_real, cmag_prod, cmag_real, cmag_real]
  clear hi
  fin_cases i
  · exact le (abs_ccos_le_one _)
  · exact le (abs_csin_le_one _)
  · exact le_max_right _ _

section
variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem charging_small {z : Spot} (ht : ‖z.2 2‖ < 1) :
    cmag (Gap.chart z) ≤ 1e12 := by
  have hτ : cmag (z.2 2 • MovingLoop.nu (z.1.1, z.2 0)) ≤ 1 := by
    apply (col_lt zero_le_one _).le
    rw [norm_one, norm_cmag, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (MovingLoop.Room.jet_nu _).norm).trans_lt ht
  apply (rev_le _ _).trans
  exact (cmag_add_le ..).trans ((add_le_add (MovingLoop.Room.small_Y _) hτ).trans (by norm_num))

variable [Capacity] [Skyline] [Prelude] [FirstLaw] {p : Prompt} {T : Trial}

theorem left_small (ok : p.OK) (h : Preview p T) {s σ x}
    (hx : x ∈ T.shell σ s) :
    s ∈ first ∧ cmag x ≤ 1e12 := by
  obtain ⟨z, hz, rfl⟩ := Slab.mem_shell.mp hx
  obtain ⟨_, g⟩ := h.firstEra.inlay
  have m : ((s, σ), z) ∈ T.full := ⟨hz.1, g.cover hz.2⟩
  have hq := h.firstEra.base ▸ hz.1
  refine ⟨hq.1, ?_⟩
  rw [g.eqn m]
  exact charging_small ((FirstLaw.narrow ok (g.maps m)).trans_le (MovingLoop.Room.r_upper _))

theorem left_clear (ok : p.OK) (h : Preview p T) {s σ x}
    (hx : x ∈ T.shell σ s) :
    Slot.clearance s x :=
  have g := left_small ok h hx
  ⟨(norm_mono_cmag g.2).trans (by
      rw [show (1e12 : 𝓡) = 1000000000000 by norm_num]
      exact (norm_ofNat_col _).le),
    fun hs => (Slot.onset_lt_one.not_ge (hs.trans g.1.2.le)).elim⟩

end

/-! ### Transport in chart coordinates -/

def chartRide (T : Trial) (I : Set 𝓡) : Prop :=
  Carries I (fun s x => T.v ((s, 0), x)) (fun _ => T.sleeve) tagCost

theorem ride [Skyline]
    {f : Reel} {F C e I R k T} (h : f.Reach F C e I R k T) :
    chartRide T I := by
  unfold chartRide Slab.sleeve
  rw [h.top]
  exact (h.ferries _ zero_mem_disk).carries (h.duct _ zero_mem_disk)

/-- Chart transport survives passage from terminal to slot time,
simply by affine change of variable. -/
theorem promote_ride {T : Trial} (h : chartRide T late) :
    chartRide T.promote second := by
  let v : 𝓡 → AsymptoticVector3 → AsymptoticVector3 := fun s x => T.v ((s, 0), x)
  let d := Slot.hStar⁻¹
  have e (s) : -d + s*d = Slot.term s := by
    rw [Slot.term, div_eq_mul_inv, sub_mul, one_mul]
    exact neg_add_eq_sub _ _
  have hv : (fun s x => T.promote.v ((s, 0), x)) = timeChange v (-d) d := by
    funext s x
    rw [timeChange, e]; rfl
  unfold chartRide
  rw [hv]
  intro s t i x hx
  have j : uIcc (-d+s*d) (-d+t*d) ⊆ late := by
    rw [e, e]
    intro u hu
    have hu := Slot.slot_mono.mapsTo_uIcc hu
    rw [Slot.slot_term, Slot.slot_term] at hu
    exact i hu
  obtain ⟨y, hy, hy', m, st⟩ := h j hx
  refine ⟨_, hy.time_change, hy', fun _ ht => m _ (affine_uIcc ht), ?_⟩
  rw [clin_timeChange]
  exact st.time_change

variable [Capacity] [MovingLoop.Wind] [Annals]

/-! ### Returning both sets of results from the same trials -/

variable {p : Prompt}

namespace Headlines

variable {I : Set 𝓡} {T : Trial} {D : 𝓡 → ℝ}

theorem seed_image (h : Headlines p I T D) {s x}
    (hs : s ∈ I) (hx : (Annals.layer p).Seed s x) :
    x ∈ T.shell 0 s :=
  h.toPhysical.seed (by rw [h.base]; exact ⟨hs, zero_mem_disk⟩) hx

theorem carries (h : Headlines p I T D) :
    (Annals.layer p).Carries parcelCost (input p) I := by
  intro s t i x hx
  obtain ⟨y, hy, hy', -, st⟩ := h.stable i (h.seed_image (i left_mem_uIcc) hx)
  exact ⟨y, hy, hy', st⟩

theorem contain (h : Headlines p I T D) {s σ x}
    (hq : (s, σ) ∈ ChamberSolution.base I) (hx : Annals.layer p (s, σ) x ≠ 0) :
    Slot.clearance s x := by
  apply h.clear (σ := σ)
  by_contra n
  apply hx
  apply h.toPhysical.zero ((s, σ), x)
  exact Slab.vacuum_of_outside (h.base.symm ▸ hq) n

theorem send [NearlyInternal.ColKernelTheory]
    (h : Physical T (Annals.layer p)) (base : T.base = ChamberSolution.base I)
    (H : ∀ s ∈ T.world, T.H s = input p s.1.1 s.2) (coeff : T.coeff = Prod.snd)
    (hr : chartRide T I) {A}
    (tag : ∀ q ∈ T.base, SceneTag A (D q.1) T q)
    (le₁ : tagCost * A ^ 8 ≤ parcelCost)
    (le₂ : A ^ 1000 ≤ parcelCost)
    (clear : ∀ {s σ x}, x ∈ T.shell σ s → Slot.clearance s x) :
    Headlines p I T D where
  base := base
  clear := clear
  H := H
  coeff := coeff
  toPhysical := h
  stable := by
    have m (s) (hs : s ∈ I) : (s, 0) ∈ T.base :=
      base.symm ▸ (show (s, 0) ∈ ChamberSolution.base I from ⟨hs, zero_mem_disk⟩)
    intro s t i x hx
    obtain ⟨y, hy, hy', z, st⟩ := h.shell m (fun a ha => ⟨_, tag _ (m a ha)⟩) hr
      (v := input p) (fun a ha u => H ((a, 0), u) ⟨m a ha, trivial⟩) i hx
    exact ⟨y, hy, hy', z, st.weaken le₁⟩
  cost q hq :=
    let m := base.symm ▸ hq
    (h.price _ m (tag q m)).weaken le₂ le_rfl (tag q m).pos.le

end Headlines

variable [FarApart] [MovingLoop] [Skyline] [EmissionCurve]
  [Prelude] [Finale] [Report] [MovingLoop.Room] [FirstLaw]

lemma Pair.news [EmissionCurve.Props] [Seam.Floe] [Seam.Iced] [FinaleLaw]
    [NearlyInternal.ColKernelTheory]
    (h : Pair p (Report.left p) (Report.right p))
    (a : Physical (Report.left p) (Annals.layer p))
    (b : Physical (Report.right p).promote (Annals.layer p)) : News p where
  toPreview := h.left
  secondEra := h.right.toReach
  dynamic := h.dynamic
  leftHead := by
    refine Headlines.send a h.showL.base h.left.air h.showL.coeff
      (ride h.left.firstEra) (A := tagCost) ?_ (by trop []) (by trop [])
      (left_clear h.ok h.left)
    intro q hq
    simpa using h.left.firstEra.tag q hq
  rightHead := Headlines.send b h.promote_base h.air h.coeff
    (promote_ride (ride h.right.toReach))
    (promote_tag h.right.toReach)
    (by trop []) (by trop []) (right_clear h.right.toReach)
  aligned _ m := h.aligned m
  together x t d q := ⟨backSpace x, rfl, rfl, (h.share ⟨t, d⟩ q).symm⟩

theorem parcel (ok : p.OK) (h : News p) : Parcel p where
  price_first := h.leftHead.cost
  price_second := h.rightHead.cost
  carries_first := h.leftHead.carries
  carries_second := h.rightHead.carries
  seed_small hs hx := (left_small ok h.toPreview (h.leftHead.seed_image hs hx)).2
  containment {s} _ _ m hx := by
    rcases hours_split.subset m.1 with hs | hs
    · exact h.leftHead.contain ⟨hs, m.2⟩ hx
    · exact h.rightHead.contain ⟨hs, m.2⟩ hx

end

/-! ## Assembly -/

public theorem workshop
    [NearlyInternal.ColKernelTheory] :
    WStep (MovingLoop.Room FarApart FirstLaw FinaleLaw Seam.Iced EmissionCurve.Props
      SkylineLaw) (Annals Report ReportLaw AnnalsLaw : ParcelLaw) := by
  filter_upwards
  intros
  choose left right layer h using assemble
  let _ : Annals := ⟨layer⟩
  let _ : Report := ⟨left, right⟩
  have report : ReportLaw :=
    ⟨fun ok => (h _ ok).1.news (h _ ok).2.1 (h _ ok).2.2⟩
  have ann : AnnalsLaw :=
    ⟨fun o => (ReportLaw.news o).historic,
     fun o => idle o (ReportLaw.news o) (ReportLaw.news o.idle)⟩
  exact ⟨inferInstance, inferInstance, report, ann, ⟨fun o => parcel o (ReportLaw.news o)⟩⟩

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
