module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Chart.Tangent
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Place
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Frame
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.CalculusInLayerCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Restore.PhysicalLayerRestore

/-!
# Late reel and alignment across the overlap

* The second yarn `evening`. Transfer of axisymmetry and launch match,
  estimates on the stationary frame, and input for unrolling.
* `Pair`: two trials from the displays for early and late reels. On the
  overlap, variation by the coordinate change `back` identifies their
  position charts and velocities (up to scaling) even in the thickened
  slab `floorSet`; it even identifies differentials. Deduce irrotational
  collars at launch for the late trial; also actual alignment of the
  trials on their films on the whole overlap.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Filter Set FiberEquations
open scoped Matrix Topology FastCol

variable [Scale] [par : Params]

open Slot Seam ThroughLayer
open PhysicalLayer (ax Trial)

/-! ## The coordinate change and transfer of launch matches -/

lemma overlap_sub : overlap ⊆ late := fun _ h => h.2

lemma open_overlap : IsOpen overlap :=
  (open_first.isOpen.inter open_second.isOpen).preimage (by unfold slot; fun_prop)

section

variable [MovingLoop] [MovingLoop.Wind] [Floe]

def backSpace (x : AsymptoticVector3) : AsymptoticVector3 := ![ξ (x 0), x 1, x 2]

def back (s : Spot) : Spot := ((slot s.1.1, s.1.2), backSpace s.2)

lemma back_studio {p : StripGridPoint} {s} (hs : s ∈ studio overlap p) : back s ∈ studio first p :=
  ⟨⟨hs.1.1.1, hs.1.2⟩, hs.2⟩

lemma back_ax (s) (a : 𝓡) : back (s + a • ax 1) = back s + a • ax 1 := by
  simp [back, ax]
  ext i; fin_cases i <;> simp [backSpace, asymptoticUnitVec]

end

namespace Patch.IceRel

variable {d h₀ : 𝓡} {f f' g g' : Patch 𝓡}

lemma tie (r : IceRel d h₀ f g) (hd : d ≠ 0) {i} (hw : f.w i = asymptoticUnitVec 1) :
    g.w i = asymptoticUnitVec 1 := by
  unfold Patch.w Patch.tie at hw
  rw [r.thread] at hw
  funext j
  fin_cases j
  · exact (mul_eq_zero.mp (show d * g.thread.wx = 0 by exact congrFun hw 0)).resolve_left hd
  · exact congrFun hw 1
  · exact congrFun hw 2

lemma angle (r : IceRel d h₀ f g) (a : f.vel.a = 0) : g.vel.a = 0 := by
  rw [r.vel] at a
  exact (mul_eq_zero.mp (show vStar * g.vel.a = 0 from a)).resolve_left vStar_pos.ne'

lemma agree (r : IceRel d h₀ f g) (r' : IceRel d h₀ f' g') (hd : d ≠ 0)
    (eq : Patch.head f = Patch.head f') : Patch.head g = Patch.head g' := by
  rw [Patch.head, Patch.head, r.vel, r'.vel, r.h, r'.h, r.m, r'.m] at eq
  obtain ⟨v, k⟩ := Prod.mk.inj eq
  obtain ⟨h, m⟩ := Prod.mk.inj k
  exact Prod.ext (smul_right_injective _ vStar_pos.ne' v)
    (Prod.ext (mul_left_cancel₀ rStar_pos.ne' (add_right_cancel h))
      (mul_left_cancel₀ (inv_ne_zero hd) (mul_left_cancel₀ (pow_ne_zero _ rStar_pos.ne') m)))

end Patch.IceRel

namespace Reel.Follows

variable [MovingLoop] [MovingLoop.Wind] [Floe] [EmissionCurve] [FarApart] {f g : Reel}
variable (r : g.Follows ξ dj shift charge f overlap)
include r

lemma at_pin {p : StripGridPoint} {s} (hs : s ∈ studio overlap p) :
    Patch.IceRel (dj (s.2 0)) (shift (s.2 0)) (f.patch p (back s)) (g.patch p s) :=
  (r _ (disk_loose hs.1.2)).cell _ _ (s := probe p s) ⟨hs.1.1, p.y_mem, hs.2⟩

lemma roll [Iced] (h : f.Roll first) : g.Roll overlap where
  tie p _ hs := (r.at_pin hs).tie (dj_ne _) (h.tie p (back_studio hs))
  angle p _ hs := (r.at_pin hs).angle (h.angle p (back_studio hs))
  spin p s a hs := by
    have e := r.at_pin (Yarn.Good.glide hs a 1 (by decide))
    rw [show (s + a • ax 1).2 0 = s.2 0 by simp [ax, asymptoticUnitVec], back_ax] at e
    exact e.agree (r.at_pin hs) (dj_ne _) (h.spin p a (back_studio hs))
  seams a hs d := by
    obtain ⟨l, k⟩ := near_rooms a hs d
    exact (r.at_pin l).agree (r.at_pin k) (dj_ne _) (h.seams a (back_studio l).1 d)

end Reel.Follows

/-! ## The late reel -/

namespace Stage

open EmissionCurve

variable [EmissionCurve] [EmissionCurve.Props]

lemma wall_regular : Regular rail.wall :=
  (Track.pReg.prod Track.nReg).after RegularOn.id.snd

lemma wall_cap [FarApart] (x) :
    JetBound {d | ‖d‖ ≤ Real.exp (-par.B 240)} rail.wall x fare := by
  refine (((Track.pJet _).prod (Track.nJet _)).comp_snd ?_).mono (by trop [])
  exact fun d h => (norm_snd_le d).trans (le_trans h (by trop []))

lemma jac_pos (n) {h} (hh : ‖h‖ < 1) : 0 < rail.jac n h := by
  have r : Frame.Smooth rail := wall_regular
  have x : HasRegularDerivAlongAt n.1 (0, 1) Prod.snd 1 := HasRegularDerivAlongAt.id.snd
  have e := (((x.after _ (regular_r.regAt univ_mem)).prod (x.after _ (regular_z.regAt univ_mem))).prod
    ((x.after _ (regular_nr.regAt univ_mem)).prod (x.after _ (regular_nz.regAt univ_mem)))).eqn
  change rail.diff n = _ at e
  rw [Frame.jac, r.g_eq, Frame.er, Frame.ez, e]
  let y := ![n.x, n.a, h]
  exact mul_pos (Chart.R_bound (y := y) hh).1 (Chart.g_bound (y := y) hh).1

end Stage

lemma run_late : Run late := ⟨open_late.isOpen, ord_late⟩

lemma late_bounded [FarApart] (t) (ht : t ∈ late) : ‖t‖ ≤ Real.exp (par.B 242) := by
  rw [← term_slot t, term]
  trop [hours_norm (second_hours ht)]

section
variable [Capacity] [Finale] [EmissionCurve]

def evening (p : Prompt) : Yarn where
  I := late
  run := run_late
  start := term seam
  start_mem := term_seam_late
  f := Finale.reel p
  F := rail
  C := EmissionCurve.collar (base late)
  ext := (Finale.reel p).vac
  R := terminalRate
  k := terminalCoeff
  K := overlap
  cost := lateFare

variable [MovingLoop] [MovingLoop.Wind] [Floe] [Skyline] [Prelude]
variable [FinaleLaw] [FirstLaw] [FarApart] {p : Prompt} [MovingLoop.Room] [Iced]

/-- Density at launch handed down by the prelude; sustain positivity
(including back through the overlap) in the terminal trial. -/
lemma finale_dense (ok : p.OK) {σ} (hs : σ ∈ loose) :
    (Finale.reel p σ).Dense late (Real.exp (par.B 242)) :=
  have g := FirstLaw.handoff ok σ hs _ (FinaleLaw.follows ok σ hs) term_seam_overlap
  (((FinaleLaw.phase ok).stamp σ hs).sustain run_late (by trop []) term_seam_late g).mono Subset.rfl
    (by trop [])

variable [EmissionCurve.Props]

lemma evening_good (ok : p.OK) : (evening p).Good where
  print := (FinaleLaw.phase ok).toPrints
  cost := show lateFare ≤ _ from by trop []
  regular_k := RegularOn.id.mul (RegularOn.const _)
  zero := zero_mul _
  dense := fun _ hs => finale_dense ok (disk_loose hs)
  bounded := late_bounded
  sub := overlap_sub
  start := term_seam_overlap
  roll := (FinaleLaw.follows ok).roll (FirstLaw.roll ok)
  valid := EmissionCurve.Track.valid (open_base open_late)
  base := rfl
  period := rfl
  reg := Stage.wall_regular
  wall := Stage.wall_cap
  place _ _ := rfl
  jac hs := Stage.jac_pos _ (EmissionCurve.Track.narrow hs)
  tube q s hs := by
    refine ⟨hs.1, ?_⟩
    change |((evening p).f.patch q s).h - 0| < _
    rw [sub_zero]
    exact (FinaleLaw.phase ok).within _ (disk_loose hs.1.2) _ _ _ (Yarn.probe_site hs)
  clear := (FinaleLaw.phase ok).clear

end

/-! ## The pair: floors and coordinate change -/

def floorSet (I : Set 𝓡) : Set Spot := base I ×ˢ {x | x 2 ∈ wide.dom}

lemma floor_open {I} (ho : IsOpen I) : IsOpen (floorSet I) :=
  (ho.prod open_disk.isOpen).prod (wide.isOpen_dom.preimage (continuous_apply 2))

lemma late_mem {s} (hs : s ∈ floorSet overlap) : s ∈ floorSet late :=
  ⟨⟨overlap_sub hs.1.1, hs.1.2⟩, hs.2⟩

lemma label_floor {b x} (hb : b ∈ base (first ∩ second)) (hx : x 2 ∈ wide.dom) :
    Trial.label (b, x) ∈ floorSet overlap :=
  ⟨⟨show slot (term b.1) ∈ _ from (slot_term b.1).symm ▸ hb.1, hb.2⟩, hx⟩

namespace Reel.Displays

variable [Skyline]
variable {f : Reel} {F : Frame} {I : Set 𝓡} {k : 𝓡 → 𝓡} {T : Trial} (h : f.Displays F I k T)
include h

lemma full : T.full = floorSet I := by
  unfold PhysicalLayer.Slab.full PhysicalLayer.Slab.strip
  rw [h.base, h.levels]
  rfl

lemma atPin {p s} (hs : s ∈ floorSet I) (hp : p.Covers (s.2 2)) : f.AtPin F T p s :=
  (h.pin (h.full.symm ▸ hs) hp).self_of_nhds

end Reel.Displays

section
variable [Capacity] [MovingLoop] [MovingLoop.Wind] [EmissionCurve] [Skyline] [Prelude] [Finale]

structure Pair (p : Prompt) (L R : Trial) : Prop where
  ok : p.OK
  left : Preview p L
  right : (evening p).Outcome R

end

section

variable [MovingLoop] [MovingLoop.Wind]

lemma calm [FarApart] [MovingLoop.Room] {t} (ht : t ∈ second) :
    MovingLoop.RestAt t ChargingGeometry.calm :=
  MovingLoop.Room.pause_calm (ChargingGeometry.after_calm (second_calm ht).le)

variable [Floe]

lemma back_floor {s} (hs : s ∈ floorSet overlap) : back s ∈ floorSet first :=
  ⟨⟨hs.1.1.1, hs.1.2⟩, hs.2⟩

lemma back_label (b) (x) : back (Trial.label (b, x)) = (b, backSpace x) :=
  Prod.ext (Prod.ext (slot_term _) rfl) rfl

variable [EmissionCurve] [Iced]

lemma back_place [FarApart] [MovingLoop.Room] {n : Node} (ht : slot n.t ∈ second) (h) :
    charge.place (n.old ξ) (oldHeight n.x h) = rStar • rail.place n h := by
  let z := oldHeight n.x h
  have a := calm ht
  change MovingLoop.rev n.a (MovingLoop.Y (slot n.t, ξ n.x) + z • MovingLoop.nu (slot n.t, ξ n.x)) = _
  rw [a.Y, a.nu]
  change MovingLoop.rev _ (MovingLoop.chart ((ChargingGeometry.calm, ξ n.x), oldHeight n.x h)) = _
  rw [chart_ξ]
  exact Cavity.rev_smul ..

def pull (i : Fin 3) (x : 𝓡) := if i = 0 then dj x else 1

private lemma cd_back (s : Spot) (i) :
    HasRegularDerivAlongAt s (ax i) back (pull i (s.2 0) • ax i) := by
  have g := regular_ξ.regAt (x := s.2 0) univ_mem
  have d : dirDerivWithin univ (asymptoticUnitVec i 0) ξ
    (s.2 0) = asymptoticUnitVec i 0 * dj (s.2 0) := by
    rw [← dirDerivWithin_ξ, ← smul_eq_mul, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]
  have u : HasRegularDerivAlongAt s (ax i) (fun t => ξ (t.2 0))
    (asymptoticUnitVec i 0 * dj (s.2 0)) :=
    ((HasRegularDerivAlongAt.id.snd.apply 0).after ξ g).of_eq d
  unfold back backSpace slot
  jets
  refine Prod.ext (by simp [ax]) (funext fun j => ?_)
  by_cases e : i = 0
  · subst i; fin_cases j <;> simp [ax, asymptoticUnitVec, pull]
  · fin_cases j <;> simp [ax, asymptoticUnitVec, pull, e, Ne.symm e]

/-- Transfer a derivative from early chart to terminal chart. -/
lemma across {s} {x y : Spot → AsymptoticVector3} {k : 𝓡} (ne : k ≠ 0)
    (r : RegularAt x (back s))
    (e : ∀ᶠ t in 𝓝 s, x (back t) = k • y t) (i) :
    dirDerivWithin univ (ax i) y s = k⁻¹ • pull i
      (s.2 0) • dirDerivWithin univ (ax i) x (back s) := by
  have a : y =ᶠ[𝓝 s] fun t => k⁻¹ • x (back t) := e.mono fun _ h => by
    dsimp only
    rw [h, inv_smul_smul₀ ne]
  rw [dirDerivWithin_congr_near a, ((HasRegularDerivAlongAt.const _).smul
    ((cd_back s i).after x r)).eqn, dirDerivWithin_smul_dir]
  simp

lemma back_onto : Function.Surjective backSpace := by
  intro x
  refine ⟨![arctic (x 0), x 1, x 2], funext fun i => ?_⟩
  fin_cases i
  · exact ξ_arctic _
  · rfl
  · rfl

end

namespace Pair

variable [Capacity] [MovingLoop] [MovingLoop.Wind] [EmissionCurve] [Skyline] [Prelude] [Finale]
variable {p : Prompt} {L R : Trial} {s : Spot} (h : Pair p L R)

include h

lemma showL : (Prelude.reel p).Displays charge first id L := h.left.firstEra.toDisplays

lemma showR : (Finale.reel p).Displays rail late terminalCoeff R := h.right.toDisplays

lemma promote_base : R.promote.base = base second := by
  ext b
  change Trial.earlier b ∈ R.base ↔ _
  rw [h.showR.base]
  exact and_congr term_late Iff.rfl

lemma atlas : PhysicalLayer.Atlas R.toSlab := h.right.scene.toAtlas

lemma top : L.top = R.top := h.showL.top.trans h.showR.top.symm

lemma on_floor (m : s ∈ R.full) (t : s.1.1 ∈ overlap) : s ∈ floorSet overlap := by
  rw [h.showR.full] at m
  exact ⟨⟨t, m.1.2⟩, m.2⟩

variable (hs : s ∈ floorSet overlap)
include hs

lemma rfull : s ∈ R.full := h.showR.full.symm ▸ late_mem hs

variable [Floe]

lemma lfull : back s ∈ L.full := h.showL.full.symm ▸ back_floor hs

lemma faces (m : s ∈ R.faces) : back s ∈ L.faces :=
  ⟨(h.lfull hs).1, show s.2 2 ∈ ({0, L.top} : Set 𝓡) from h.top.symm ▸ m.2⟩

lemma inside (m : s ∈ R.inside) : back s ∈ L.inside :=
  ⟨(h.lfull hs).1, show s.2 2 ∈ Ioo 0 L.top from h.top.symm ▸ m.2⟩

lemma film (m : s ∈ R.film) : back s ∈ L.film :=
  ⟨(h.lfull hs).1, show s.2 2 ∈ Icc 0 L.top from h.top.symm ▸ m.2⟩

/-! ## Transfer to the launch -/

variable [FinaleLaw] [FarApart]

lemma vel : L.V (back s) = vStar • R.V s := by
  have c := readPin_covers (s.2 2)
  apply cyl_inj (node (back s)).a
  rw [(h.showL.atPin (back_floor hs) c).V, Trip.cyl_smul]
  change _ = vStar • Trip.cyl (node s).a _
  rw [(h.showR.atPin (late_mem hs) c).V]
  exact ((FinaleLaw.follows h.ok).at_pin ⟨hs.1, c.mem hs.2⟩).vel

lemma agrees (m : s ∈ R.faces) : R.V s = R.Vvac (R.place s) := by
  obtain ⟨i, e⟩ := Gap.face_some m
  have el : (back s).2 2 = Gap.faceLevel L.toSlab i := by
    cases i
    · exact e
    · exact e.trans h.top.symm
  apply smul_right_injective _ vStar_pos.ne'
  dsimp only
  rw [← h.vel hs, h.left.bank i (h.faces hs m) el, h.right.trace s i m e]
  exact (FinaleLaw.follows h.ok _ (disk_loose hs.1.2)).vacuum i (n := node s) hs.1.1

variable [Iced]

lemma dV (i) :
    dirDerivWithin univ (ax i) R.V s = vStar⁻¹ • pull i
      (s.2 0) • dirDerivWithin univ (ax i) L.V (back s) :=
  across vStar_pos.ne' (h.left.direct.VAt (h.lfull hs))
    (((floor_open open_overlap).eventually_mem hs).mono
    fun _ ht => h.vel ht) i

variable [MovingLoop.Room]

lemma Y : L.Y (back s) = rStar • R.Y s := by
  have c := readPin_covers (s.2 2)
  rw [(h.showL.atPin (back_floor hs) c).Y, (h.showR.atPin (late_mem hs) c).Y]
  have e := (FinaleLaw.follows h.ok).at_pin (s := s) ⟨hs.1, c.mem hs.2⟩
  rw [Reel.place, e.h]
  exact back_place (n := node s) hs.1.1.2 _

lemma dY (i) :
    dirDerivWithin univ (ax i) R.Y s = rStar⁻¹ • pull i
      (s.2 0) • dirDerivWithin univ (ax i) L.Y (back s) :=
  across rStar_pos.ne' (h.left.direct.reg (h.lfull hs))
    (((floor_open open_overlap).eventually_mem hs).mono
    fun _ ht => h.Y ht) i

lemma closed (c : L.ClosedAt (back s)) : R.ClosedAt s := by
  intro i j
  rw [h.dV hs, h.dY hs, h.dV hs, h.dY hs]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [c i j]
  ring

lemma closed_face (m : s ∈ R.faces) :
    ∀ᶠ z in 𝓝 s, z ∈ R.inside → R.ClosedAt z := by
  have t := (cd_back s 1).reg.diff.continuousAt.eventually
    (h.left.direct.closed _ (h.faces hs m))
  filter_upwards [(floor_open open_overlap).eventually_mem hs, t] with z hz e hz'
  exact h.closed hz (e (h.inside hz hz'))

lemma strand (m : s ∈ R.film) : L.strand (back s) = rStar • R.strand s := by
  rw [Trial.strand, Trial.strand, h.left.direct.angular _ (h.film hs m),
    (h.right.symmetry _ (h.rfull hs) hs.1.1).1]
  change _ = _ • dirDerivWithin _ (ax 1) _ _
  rw [h.dY hs, pull, ite_eq_right (by decide), one_smul, smul_inv_smul₀ rStar_pos.ne']
  rfl

omit hs

/-- The terminal trial is ready for dynamic verification. At launch
we have symmetry and closed collars by overlap with a directly
verifiable trial; at other times the trace law will suffice. -/
lemma dynamic : PhysicalLayer.Dynamic R (term seam) where
  toScene := h.right.scene
  interval := by
    rw [h.showR.base]
    exact fun _ b _ t => ⟨ord_late.uIcc_subset term_seam_late b.1 t, b.2⟩
  forward := h.right.forward
  angular s m e := (h.right.symmetry s (h.atlas.filmFull m) (e.symm ▸ term_seam_overlap)).1
  symmetric s m e := (h.right.symmetry s (h.atlas.filmFull m) (e.symm ▸ term_seam_overlap)).2
  agrees s m e := h.agrees (h.on_floor (h.atlas.facesFull m)
    (e.symm ▸ term_seam_overlap)) m
  closed s m e :=
    (h.closed_face (h.on_floor (h.atlas.facesFull m)
      (e.symm ▸ term_seam_overlap)) m).mono fun _ a b _ => a b
  kinematic := h.right.kinematic
  dynamic := h.right.dynamic

/-! ## Alignment on the overlap -/

variable {b : 𝓡 × 𝓡} (hb : b ∈ base (first ∩ second))
include hb

lemma share {x : AsymptoticVector3} (hx : x 2 ∈ wide.dom) :
    L.Y (b, backSpace x) = R.promote.Y (b, x) :=
  (back_label b x) ▸ h.Y (label_floor hb hx)

/-- Even after promotion to slot units the trials are aligned:
on their films they agree up to a relabeling. This involves the
strand as well as velocity. -/
lemma aligned : PhysicalLayer.Aligned L R.promote b := by
  have a : b ∈ L.base := by rw [h.showL.base]; exact ⟨hb.1.1, hb.2⟩
  have d : b ∈ R.promote.base := by rw [h.promote_base]; exact ⟨hb.1.2, hb.2⟩
  have wide_mem (x) (m : (b, x) ∈ R.promote.film) : x 2 ∈ wide.dom :=
    wide.Icc_dom (h.showR.top ▸ (show x 2 ∈ Icc 0 R.top from m.2))
  refine ⟨a, d, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := back_onto y
    have m : (b, x) ∈ R.promote.film :=
      ⟨d, show x 2 ∈ Icc 0 R.top from h.top ▸ hy.2⟩
    have hs := label_floor hb (wide_mem x m)
    refine ⟨x, m, h.share hb (wide_mem x m), ?_, ?_, ?_⟩
    · rw [PhysicalLayer.Restore.vel, ← back_label]; exact h.vel hs
    · rw [h.showL.a, ← h.showR.a]; rfl
    · rw [PhysicalLayer.Restore.strand, ← h.strand hs m, back_label, h.showL.cut, ← h.showR.cut]; rfl
  · intro x m
    exact ⟨backSpace x, ⟨a, show x 2 ∈ Icc 0 L.top from h.top.symm ▸ m.2⟩,
      h.share hb (wide_mem x m)⟩

end Pair
end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
