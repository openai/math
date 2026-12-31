module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Canonical
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SheetCirculationService
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Fat.Length.ReferenceInverseLengthInFatWake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TransportUniquenessOnStrip
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SheetCirculation.KelvinIdentityOnFoldedSheet
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Fare
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Compact.Radial
import OAI.Analysis.NormEstimates.Absorption
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates OAI.Combinatorics.Fin

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set

open scoped FastPack

namespace SheetCirculation

variable [Scale]

open HarmonicTransfer.Frame Fat.Length

/-!
## One-sided string energy

Through the compact wake, horizontal vorticity on the ideal reference
is governed by a two-by-two system. The fast q shear is potentially
troublesome but cancels by Hamiltonian compatibility; here we take the
resulting equations (`Shape`). There is a single nonperturbative term,
diagonal and nonnegative. We drop it for a *backward* estimate. This
leads to noncollapse and approximate preservation of angular component
up to small relative error. To estimate inverse length (pitch), it then
suffices to have one narrow proxy, for axial component.
-/

@[expose] public section

open Motion

theorem cash_eval {f : PhysQ} {a} (h : ‖f‖ ≤ a) (x) : ‖f x‖ ≤ a :=
  (f.norm_apply_le x).trans h

theorem pde_bound {w f u a} [Compact.Weight u] (h : TrainBound w f u a) :
    ∀ i, TrainBound w (pde i f) u (‖physK‖ * a) :=
  cases_fin_three h.dz h.da h.dq

/-- Proxy for string vector. Divergence-weighted Lie transport,
moderate derivatives (via train cost), exact start. -/
structure Curl (l : Motion) (v : Arrow) : Prop where
  bound (j) : TrainBound .wide (v j) 1 (Real.exp 20)
  seam (j) : TrigonometricField.Silent (v j - angle j)
  bracket (j) : l.bracket v j = -(l.div * v j)

def horiz (v : Arrow) (x) := max ‖v 0 x‖ ‖v 1 x‖

/-- Approximately diagonal dynamics for the horizontal components;
the third (speed) component is controlled as well. -/
structure Shape (l : Motion) (v : Arrow) (d : PhysQ) : Prop extends Curl l v where
  cruise : l.Cruise
  forward : l.Forward
  nonneg : ∀ x ∈ physQ.dom, 0 ≤ cre (d x)
  behind : ∀ x ∈ physQ.dom, z x ≤ 0 → d x = 0
  axial : ∀ x ∈ physQ.dom,
    ‖(l.D (v 0) - d * v 0) x‖ ≤ tiny / zSpan (z x) * horiz v x
  side : ∀ x ∈ physQ.dom,
    ‖l.D (v 1) x‖ ≤ tiny / zSpan (z x) * horiz v x
  speed : ∀ x ∈ physQ.dom, ‖v 2 x‖ ≤ max 1 (horiz v x)

/-! ## One-sided propagation -/

variable {l : Motion} {a b : 𝓡} {p : 𝓡 → QSite}

variable {v : Arrow} {d : PhysQ}

theorem horiz_nonneg (v) (x) : 0 ≤ horiz v x :=
  (norm_nonneg _).trans (le_max_left ..)

theorem tiny_small : tiny < 1 := by tfast

namespace Shape

variable (s : Shape l v d)

private theorem pay {x M} (h : horiz v x ≤ M) :
    tiny / zSpan (z x) * horiz v x ≤ tiny * M / zSpan (z x) := by
  rw [mul_div_right_comm tiny]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (by tfast) (zSpan_pos _).le)

include s

private theorem sway (h : l.Route (uIcc a b) p) {M} (top : ∀ t ∈ uIcc a b, horiz v (p t) ≤ M) :
    ‖v 1 (p b) - v 1 (p a)‖ ≤ tiny * M :=
  h.toll s.forward fun t ht => (s.side _ (h.maps ht)).trans (pay (top t ht))

/-- Horizontal norm cannot grow backwards. -/
theorem backward (h : l.Route (uIcc a b) p) (hab : a ≤ b) :
    ∀ t ∈ uIcc a b, horiz v (p t) ≤ horiz v (p b) := by
  apply (AbsorptionTest.boundsOn ..).absorb_max (horiz_nonneg ..) tiny_small
  · exact ⟨_, fun _ _ => max_le_max (TrigonometricField.norm_apply_le ..)
      (TrigonometricField.norm_apply_le ..)⟩
  intro M _ top u hu
  have sub := uIcc_subset_uIcc hu right_mem_uIcc
  have le : u ≤ b := (uIcc_of_le hab ▸ hu : u ∈ Icc a b).2
  have ax := (h.mono sub).drag_back s.forward s.nonneg le
    (fun t ht => (s.axial _ (h.maps (sub ht))).trans (pay (top t (sub ht))))
  have ang := s.sway (h.mono sub) (fun t ht => top t (sub ht))
  exact max_le (ax.trans (max_le_max (le_max_left ..) le_rfl))
    (um_pass (le_max_of_le_right (um_symm ang)) (le_max_of_le_left (le_max_right ..)))

/-- Noncollapse and angular persistence. Behind, both components stay put. -/
theorem anchors (x) (hx : x ∈ physQ.dom) :
    1 ≤ horiz v x ∧ ‖v 1 x - 1‖ ≤ tiny * horiz v x ∧
      (z x ≤ 0 → ‖v 0 x‖ ≤ tiny * horiz v x) := by
  let a := min Time.start (Frame.t x)
  let b := Frame.t x
  have ha : a ∈ timeTile.dom := by
    change min Time.start b ∈ _
    rcases le_total Time.start b with h | h
    · exact (min_eq_left h).symm ▸ Time.start_mem
    · exact (min_eq_right h).symm ▸ hx.1.1.1.1.1
  obtain ⟨p, px, r⟩ := s.cruise.route hx ha
  rw [uIcc_comm] at r
  change l.Route (uIcc a b) p at r
  have hab : a ≤ b := min_le_right ..
  have he : Early (Frame.t (p a)) :=
    (r.time _ left_mem_uIcc).symm ▸ early_start.mono (min_le_left ..)
  have za : v 0 (p a) = 0 := sub_eq_zero.mp (s.seam 0 _ (r.maps left_mem_uIcc) he)
  have aa : v 1 (p a) = 1 := sub_eq_zero.mp (s.seam 1 _ (r.maps left_mem_uIcc) he)
  have top := s.backward r hab
  change p b = x at px
  rw [← px]
  refine ⟨?_, ?_, ?_⟩
  · have h := top _ left_mem_uIcc
    rw [horiz, za, aa, norm_one] at h
    exact le_trans (le_max_right _ _) h
  · rw [← aa]
    exact s.sway r top
  · intro hz
    rw [← sub_zero (v 0 (p b)), ← za]
    apply r.toll s.forward
    intro u hu
    have le : u ≤ b := (uIcc_of_le hab ▸ hu : u ∈ Icc a b).2
    have hr := r.mono (uIcc_subset_uIcc hu right_mem_uIcc)
    have hd := s.behind _ (r.maps hu) (((hr.advance s.forward).1 le).trans hz)
    have g := (s.axial _ (r.maps hu)).trans (pay (top u hu))
    rwa [TrigonometricField.sub_apply, TrigonometricField.mul_apply, hd, zero_mul, sub_zero] at g

end Shape

/-! ## Pitch around the fixed reference -/

private theorem normalize_near {u v : 𝓒} {a : 𝓡} {k : 𝓒} {M : ℝ}
    (hM : max ‖u‖ ‖v‖ = M) (hk : k = ratio a)
    (hu : ‖u - a‖ ≤ tiny * M) (hv : ‖v - 1‖ ≤ tiny * M) :
    ‖k‖ * M = 1 ∧ ‖(k * u) ^ 2 + (k * v) ^ 2 - 1‖ ≤ tiny := by
  have proxy : max ‖a‖ 1 = M := by
    rw [← hM] at hu hv ⊢
    have n : ‖((a : 𝓒), (1 : 𝓒))‖ = ‖(u, v)‖ :=
      um_eq_rel tiny_small (max_le (um_symm hu) (um_symm hv))
    simpa [Prod.norm_def] using n
  have km : ‖k‖ * M = 1 := by
    rw [hk, norm_algebraMap', norm_ratio, ← proxy, inv_mul_cancel₀ (by positivity)]
  refine ⟨km, ?_⟩
  have id : k ^ 2 * ((a : 𝓒) ^ 2 + 1 ^ 2) = 1 := by
    rw [hk]
    simpa using congrArg (algebraMap 𝓡 𝓒) (Fat.Length.normalize a)
  rw [← id]
  rw [mul_pow, mul_pow, ← mul_add, ← mul_sub, add_sub_add_comm, sq_sub_sq, sq_sub_sq]
  trop [hM.le, proxy.le, hu, hv, km.le]

/-- Pitch certificate from the one axial packet proxy. -/
theorem Shape.pitch (s : Shape l v d) {f} (h : Input f)
    (hf : ∀ x ∈ physQ.dom, ‖v 0 x - f.playQ x‖ ≤ tiny * horiz v x) :
    ∃ k, Pitch .compact k ∧ Defect k v := by
  obtain ⟨k, bound, approx⟩ := h.inverse

  have point x (hx : x ∈ physQ.dom) :
      (∀ i, ‖k x * v i x‖ ≤ 1) ∧ ‖(k x * v 0 x) ^ 2 + (k x * v 1 x) ^ 2 - 1‖ ≤ tiny := by
    obtain ⟨lower, side, axial⟩ := s.anchors x hx
    obtain ⟨a, e, ahead, behind⟩ := approx x hx
    have close : ‖v 0 x - a‖ ≤ tiny * horiz v x := by
      rcases lt_or_ge 0 (z x) with hz | hz
      · exact um_trans (hf x hx) ((ahead hz).trans (le_mul_of_one_le_right (by tfast) lower))
      · simpa [behind hz] using axial hz

    obtain ⟨cost, test⟩ := normalize_near rfl e close side
    have n : ∀ i, ‖v i x‖ ≤ horiz v x :=
      cases_fin_three (le_max_left ..) (le_max_right ..) ((s.speed x hx).trans (max_le lower le_rfl))
    exact ⟨fun i => (norm_mul_le_of_le le_rfl (n i)).trans_eq cost, test⟩

  refine ⟨k, ⟨bound.fit ?_, ?_⟩,
    fun i => TrigonometricField.norm_le fun x hx => (point x hx).1 i, ?_⟩
  · ext x hx
    obtain ⟨_, e, _⟩ := approx x hx
    simp [e]
  · intro x hx
    obtain ⟨_, e, _⟩ := approx x hx
    rw [e, cre_ofReal]
    exact ratio_pos _
  · refine lt_of_le_of_lt (TrigonometricField.norm_le fun x hx => ?_) tiny_small
    simpa using (point x hx).2

end

/-!
## Kelvin calculation on the fixed compact reference

Here we identify the necessary exact identities for the play.
`force` in the Kelvin file has the sign of minus the pressure gradients.
The taper of old area is flat wherever it matters, by disjointness of
its gradient support from short perturbations.
-/

open Ride hiding tiny
open Wake
open Motion (pde Arrow)

def sheet (r : Reference) : Sheet := ⟨r.motion, r.x.Y, r.x.Z⟩

variable {r : Reference} (hr : r.Canonical)
local notation "sh" => (sheet r)

section

open Packet

theorem play_ax (f : Qpkt) : pde 0 (playQ f) = playQ (dz f) := (playQ_dz _).symm
theorem play_ang (f : Qpkt) : pde 1 (playQ f) = playQ (da f) := (playQ_da _).symm
theorem play_sp (f : Qpkt) : pde 2 (playQ f) = playQ (dq f) := (Kit.play_Grid_dq _).symm

theorem speed_ang : pde 1 (Grid.speed : PhysQ) = 0 := Grid.Straight.angle
theorem speed_ax : pde 0 (Grid.speed : PhysQ) = 0 := Grid.Straight.axis
theorem speed_sp : pde 2 (Grid.speed : PhysQ) = 1 := Grid.Straight.slope

theorem play_extinct {Z} {f} (hf : ZeroOnZ Z f)
    {x} (hx : x ∈ physQ.dom) (hz : z x ∈ Z) :
    playQ f x = 0 :=
  deckQ.play_apply_eq_zero hx (fun i => hf i _ (deckQ.dom hx) hz)

theorem D_short (m : Motion) {f} (hf : Short f)
    {x} (hx : x ∈ physQ.dom) (hz : ‖emissionTimescale‖ < ‖z x‖) :
    m.D (playQ f) x = 0 := by
  let U := (Column {z | ‖emissionTimescale‖ < ‖z‖} : Set QSite)
  have ho : IsOpen U := isOpen_lt continuous_const Frame.z.continuous.norm
  have h : TrigonometricField.ZeroOn U (playQ f) := fun _ hy hw => play_extinct hf hy hw
  have d : TrigonometricField.ZeroOn U (m.D (playQ f)) :=
    (((h.pd ho _).add ((h.pd ho _).mul_left _)).add
      ((h.pd ho _).mul_left _)).add ((h.pd ho _).mul_left _)
  exact d _ hx hz

theorem closed_of {f : Arrow}
    (a : pde 0 (f 1) = pde 1 (f 0)) (b : pde 2 (f 0) = pde 0 (f 2))
    (c : pde 2 (f 1) = pde 1 (f 2)) : Closed f :=
  cases_fin_three (cases_fin_three rfl a b.symm)
    (cases_fin_three a.symm rfl c.symm) (cases_fin_three b c rfl)

theorem closed_pressure {f : Arrow} (p : Qpkt) (hp : dq p = 0)
    (a : f 0 = playQ (-gz p)) (b : f 1 = playQ (-da p)) (c : f 2 = 0) :
    Closed f := by
  apply closed_of
  · rw [a, b, play_ax, play_ang, map_neg dz, map_neg da, da_gz]
  · have : dq (gz p) = 0 := calc
      _ = gz (dq p) := pd_gz _ _
      _ = 0 := by rw [hp, map_zero]
    rw [a, c, play_sp, map_neg dq, this, neg_zero, map_zero, map_zero]
  · have : dq (da p) = 0 := calc
      _ = da (dq p) := pd_da _ _
      _ = 0 := by rw [hp, map_zero]
    rw [b, c, play_sp, map_neg dq, this, neg_zero, map_zero, map_zero]

include hr

theorem center : (sh).Z = r.x.dY := hr.toGood.free_x.Z_eq

theorem area_split : (sh).Y = r.x.Y₀ + (sh).Z := by
  rw [center hr]
  rfl

theorem qZ : pde 2 (sh).Z = 0 := (hr.toGood.tight .wide).q

theorem old_time : TrigonometricField.dt r.x.Y₀ = 0 := by
  change TrigonometricField.dt (playQ r.kit.Y₀) = 0
  rw [← playQ_dt, hr.solution.choose_spec.ready.old.Y_t, map_zero]

theorem old_ax {x} (hx : x ∈ physQ.dom) (hz : ‖z x‖ ≤ ‖emissionTimescale‖) :
    pde 0 r.x.Y₀ x = 0 := by
  change pde 0 (playQ r.kit.Y₀) x = 0
  rw [play_ax]
  exact play_extinct hr.flat hx hz

theorem old_ang : pde 1 r.x.Y₀ = 0 := by
  change pde 1 (playQ r.kit.Y₀) = 0
  rw [play_ang, hr.solution.choose_spec.ready.old.Y_a, map_zero]

theorem old_sp : pde 2 r.x.Y₀ = 0 := by
  change pde 2 (playQ r.kit.Y₀) = 0
  rw [play_sp, hr.solution.choose_spec.ready.old.Y_q, map_zero]

theorem taper {v : PhysQ} (hv : ∀ x ∈ physQ.dom, ‖emissionTimescale‖ < ‖z x‖ → v x = 0)
    (i) : pde i r.x.Y₀ * v = 0 := by
  revert i
  apply cases_fin_three
  · refine TrigonometricField.ext fun x hx => ?_
    rw [TrigonometricField.mul_apply]
    rcases le_or_gt ‖z x‖ ‖emissionTimescale‖ with hz | hz
    · rw [old_ax hr hx hz, zero_mul]
      rfl
    · rw [hv x hx hz, mul_zero]
      rfl
  · rw [old_ang hr, zero_mul]
  · rw [old_sp hr, zero_mul]

theorem taper_H (i) : pde i r.x.Y₀ * (sh).H = 0 := by
  refine taper hr (fun x hx hz => ?_) i
  rw [Sheet.H, center hr]
  exact D_short r.motion hr.short hx hz

theorem taper_v (i) : pde i r.x.Y₀ * (sh).l.v = 0 := by
  change _ * r.motion.v = 0
  rw [hr.toGood.v]
  exact taper hr (fun _ hx hz => play_extinct hr.short_v hx hz) i

theorem taper_transport :
    (sh).l.D r.x.Y₀ * (sh).H = 0 := by
  change (TrigonometricField.dt r.x.Y₀ + _ * pde 0 _ + _ * pde 1 _ + _ * pde 2 _) * _ = _
  rw [old_time hr, old_ang hr, old_sp hr, mul_zero, mul_zero, zero_add, add_zero, add_zero,
    mul_assoc, taper_H hr, mul_zero]

theorem force_z :
    (sh).force 0 = playQ r.kit.fz :=
  hr.toGood.free_x.horizontal (hr.toGood.success .wide).equation

theorem force_a :
    (sh).force 1 = playQ r.kit.fa :=
  hr.toGood.free_x.azimuthal (hr.toGood.success .wide).equation

variable [Challenge]

theorem area_near : ‖(sh).area - 1‖ < 1 :=
  ((hr.toGood.near .wide).estimates hr.toGood).Y.norm.trans_lt (by tfast)

theorem sheet_clear : (sh).Clear where
  unit := near_unit (area_near hr)
  force := by
    obtain ⟨p, _, hq, _, hz, ha⟩ := hr.solution.choose_spec.ready.pressure
    apply closed_pressure p hq
    · rw [force_z hr, hz]
    · rw [force_a hr, ha]
    · rw [Sheet.force, qZ hr, mul_zero, add_zero]
      exact Motion.D_zero _
  qY := by rw [area_split hr, map_add, old_sp hr, qZ hr, add_zero]
  qZ := qZ hr
  radial := by
    rw [area_split hr, Motion.D_add, add_mul, taper_transport hr, zero_add]
    rfl
  flat_H i := by rw [area_split hr, map_add, add_mul, taper_H hr, zero_add]
  flat_v i := by rw [area_split hr, map_add, add_mul, taper_v hr, zero_add]

end

/-!
## Stiff bounds

Charging some terms a small fare (so additionally getting wake decay).
Recall `tiny = ‖kd‖⁻¹`, looser than even the cutback in `SmallFare`,
to also accommodate the cross-damping term since compact pitch is
bounded by `tiny`.
-/

open Sheet

abbrev Cheap (f) := Fare .wide f 1 tiny
abbrev Paid (f) := TrainBound .wide f 1 1

section

variable {f g : PhysQ}

theorem cheap (hf : SmallFare .wide f) : Cheap f :=
  (hf.reweight _).up (by tfast)

theorem Cheap.paid (hf : Cheap f) : Paid f := hf.trainBound.mono tiny_small.le

theorem Cheap.point (hf : Cheap f) {x} (hx : x ∈ physQ.dom) :
    ‖f x‖ ≤ tiny / zSpan (z x) :=
  (hf.bound x hx).trans
    (div_le_div_of_nonneg_left (by tfast) (zSpan_pos _) (le_max_right ..))

theorem Cheap.right (hf : Cheap f) (hg : Paid g) : Cheap (f * g) :=
  (hf.mul_bound hg).up (mul_one _).le

theorem Cheap.left (hf : Cheap f) (hg : Paid g) : Cheap (g * f) :=
  mul_comm f g ▸ hf.right hg

theorem Paid.prod (hf : Paid f) (hg : Paid g) : Paid (f * g) :=
  (hf.mul hg).mono (mul_one _).le

theorem Cheap.zero : Cheap 0 := Fare.zero.up (by tfast)

include hr in
theorem graph_cheap : ∀ i, Cheap (pde i (sh).Z) :=
  let t := hr.toGood.tight .wide
  cases_fin_three (cheap t.dz) (cheap t.da) (by rw [qZ hr]; exact Cheap.zero)

include hr in
theorem z_cheap : Cheap (Q 0 Grid.damp (sh).l.u - Grid.damp) := by
  have h : Cheap (Q 0 Grid.damp ((sh).l.u - Grid.speed)) := cheap (hr.toGood.tight .wide).b.z
  rwa [Q_sub, show Q 0 Grid.damp Grid.speed = Grid.damp from
    by rw [Q, speed_ax, speed_sp, mul_one, zero_add]] at h

theorem cross_cheap : Cheap crossDamp := by
  have hp : ‖(Grid.pitch : PhysQ)‖ ≤ tiny := by
    apply (deckQ.norm_play_le Compact.pitch).trans
    rw [Compact.pitch, Pack.norm_single, Compact.pitchFld, TrigonometricField.norm_snd]
    exact Compact.pitchOk.d_bound.trans (by tfast)
  exact (((damp_fare .wide).reweight _).mul_bound (((Facts.speed .wide).reweight _).mul
    ((Facts.pitch .wide).train.bound_one hp))).up (by simp)

include hr in
theorem a_cheap : Cheap (Q 1 crossDamp (sh).l.u) := by
  have h : Cheap (Q 1 crossDamp ((sh).l.u - Grid.speed)) := cheap (hr.toGood.tight .wide).b.a
  rw [Q_sub, show Q 1 crossDamp Grid.speed = crossDamp from
    by rw [Q, speed_ang, speed_sp, mul_one, zero_add]] at h
  simpa using h.add_same cross_cheap

variable [Challenge]
include hr

theorem area_paid : Paid (sh).area := by
  rw [← sub_add_cancel (sh).area 1]
  exact ((((hr.toGood.near .wide).estimates hr.toGood).Y.reweight 1).mono (by tfast)).add_same
    TrainBound.one

theorem inverse_paid : Paid (sh).inv :=
  inverse_induction (area_near hr) (area_paid hr)
    (TrainBound.closed ..) TrainBound.one (fun _ _ => TrainBound.sub_same)
    (fun _ _ => Paid.prod)

theorem radial_paid : Paid (sh).h :=
  (inverse_paid hr).prod (cheap (hr.toGood.tight .wide).H).paid

theorem form_paid (i) : Paid ((sh).form i) := by
  have b : ∀ i, Paid ((sh).base i) :=
    cases_fin_three ((hr.toGood.motion_u .wide).reweight _)
      ((area_paid hr).prod ((hr.toGood.motion_v .wide).reweight _)) Cheap.zero.paid
  exact (b i).add_same ((radial_paid hr).prod (graph_cheap hr i).paid)

/-- The curl on the corrected directions has small fare. -/
theorem transverse : Cheap ((sh).skewQ Grid.damp crossDamp) := by
  have h i d (g : SmallFare .wide (Q i d (sh).H)) : Cheap (Q i d (sh).h) := by
    rw [(sheet_clear hr).Q_h, two_mul, add_mul]
    have z := (graph_cheap hr i).right (radial_paid hr)
    exact Cheap.left ((cheap g).sub_same (z.add_same z)) (inverse_paid hr)
  have t := hr.toGood.tight .wide
  have b : Cheap (Q 0 Grid.damp (sh).ang) := cheap t.s.z
  exact (b.add_same ((h 0 Grid.damp t.H_soft.z).right (graph_cheap hr 1).paid)).sub_same
    ((a_cheap hr).add_same ((h 1 crossDamp t.H_soft.a).right (graph_cheap hr 0).paid))

end

/-! ## Vorticity -/

section

variable [Challenge]
include hr

local notation "w" => (vort sh)

theorem seam (k) : TrigonometricField.Silent (w k - angle k) := by
  let free : Arrow := ![Grid.speed, 0, 0]
  have twist : ∀ i, curl free i = angle i := by
    apply cases_fin_three
    · change pde 1 (0 : PhysQ) - pde 2 0 = 0
      simp
    · change pde 2 (Grid.speed : PhysQ) - pde 0 0 = 1
      rw [speed_sp, map_zero, sub_zero]
    · change pde 0 0 - pde 1 (Grid.speed : PhysQ) = 0
      rw [speed_ang, map_zero, sub_zero]
  have b : ∀ i, TrigonometricField.Silent ((sh).base i - free i) := by
    have h := (hr.toGood.success .wide).silent
    apply cases_fin_three
    · change TrigonometricField.Silent (r.motion.u - Grid.speed)
      rw [hr.toGood.u, add_sub_cancel_left]
      exact h.du
    · change TrigonometricField.Silent (_ * r.motion.v - 0)
      rw [sub_zero, hr.toGood.v]
      exact h.dv.mul_left _
    · change TrigonometricField.Silent ((0 : PhysQ) - 0)
      rw [sub_zero]
      exact .zero
  have f i : TrigonometricField.Silent ((sh).form i - free i) := by
    rw [form, add_sub_right_comm, center hr]
    exact (b i).add (((hr.toGood.near .wide).dY.pd _).mul_left _)
  rw [← twist, vort, curl, curl, skew, skew, sub_sub_sub_comm, ← map_sub, ← map_sub]
  exact ((f _).pd _).sub ((f _).pd _)

/-- Speed shears give the horizontal pair via a small perturbation
of an isometry. In particular vorticity controls shear. -/
theorem shear (x) :
    ‖pde 2 (sh).l.u x‖ ≤ horiz w x ∧
    ‖pde 2 (sh).l.v x‖ ≤ horiz w x ∧
    ‖w 0 x - (-pde 2 (sh).ang) x‖ ≤ tiny * horiz w x := by
  let pair := ((-pde 2 (sh).ang) x, pde 2 (sh).l.u x)
  have c := sheet_clear hr
  have inv := cash_eval (inverse_paid hr).norm x
  have u : ‖pde 2 (sh).l.u x‖ ≤ ‖pair‖ := le_max_right ..
  have v : ‖pde 2 (sh).l.v x‖ ≤ ‖pair‖ := by
    have e : pde 2 (sh).l.v = (sh).inv * pde 2 (sh).ang := by
      rw [c.ang_q, ← mul_assoc, mul_comm (sh).inv, c.area_inv, one_mul]
    have n : ‖(-pde 2 (sh).ang) x‖ ≤ ‖pair‖ := le_max_left ..
    rw [TrigonometricField.neg_apply, norm_neg] at n
    rw [e, TrigonometricField.mul_apply]
    exact um_mul_left inv n
  have h : ‖pde 2 (sh).h x‖ ≤ ‖pair‖ := by
    rw [c.shear, TrigonometricField.mul_apply, TrigonometricField.add_apply,
      TrigonometricField.mul_apply, TrigonometricField.mul_apply]
    have z i := cash_eval (graph_cheap hr i).paid.norm x
    exact um_mul_left inv (um_add (um_mul_right u (z _)) (um_mul_right v (z _)))
  have term i : ‖(pde 2 (sh).h * pde i (sh).Z) x‖ ≤ tiny * ‖pair‖ := by
    rw [TrigonometricField.mul_apply, mul_comm tiny]
    exact norm_mul_le_of_le h (cash_eval (graph_cheap hr i).trainBound.norm x)
  have ax : ‖w 0 x - (-pde 2 (sh).ang) x‖ ≤ tiny * ‖pair‖ := by
    rw [c.axial, TrigonometricField.neg_apply,
      TrigonometricField.neg_apply, ← neg_sub', norm_neg, TrigonometricField.add_apply,
      add_sub_cancel_left]
    exact term _
  have len : horiz w x = ‖pair‖ := by
    change ‖(w 0 x, w 1 x)‖ = _
    apply um_eq_rel tiny_small
    refine max_le ax ?_
    change ‖w 1 x - pde 2 (sh).l.u x‖ ≤ _
    rw [c.side, TrigonometricField.add_apply, add_sub_cancel_left]
    exact term _
  rw [len]
  exact ⟨u, v, ax⟩

theorem response (i) {m} {x} (hx : x ∈ physQ.dom)
    (hz : Cheap (Q 0 Grid.damp ((sh).l.vel i) - m))
    (ha : Cheap (Q 1 crossDamp ((sh).l.vel i)))
    (hq : ‖pde 2 ((sh).l.vel i) x‖ ≤ horiz w x)
    (hi : ‖w i x‖ ≤ horiz w x) :
    ‖((sh).l.D (w i) - m * w 0) x‖ ≤ tiny / zSpan (z x) * horiz w x := by
  rw [(sheet_clear hr).shifted i Grid.damp crossDamp, TrigonometricField.sub_apply,
    TrigonometricField.add_apply, TrigonometricField.add_apply,
    TrigonometricField.mul_apply, TrigonometricField.mul_apply,
      TrigonometricField.mul_apply, TrigonometricField.mul_apply]
  have d : Cheap (sh).l.div := cheap (hr.toGood.tight .wide).div
  exact um_sub
    (um_add (um_add (norm_mul_le_of_le (hz.point hx) (le_max_left ..))
      (norm_mul_le_of_le (ha.point hx) (le_max_right ..)))
      (norm_mul_le_of_le ((transverse hr).point hx) hq))
    (norm_mul_le_of_le (d.point hx) hi)

theorem shape : Shape r.motion w Grid.damp where
  seam := seam hr
  bound _ :=
    ((pde_bound (form_paid hr _) _).sub_same (pde_bound (form_paid hr _) _)).mono (by tfast)
  bracket := (sheet_clear hr).bracket
  cruise := hr.toGood.cruise
  forward := hr.toGood.forward
  nonneg := damp_nonneg
  behind x hx hz := by
    by_contra d
    have p : 0 < Bw := cpowN_pos _
    exact p.not_ge ((damp_support hx d).1.trans hz)
  axial _ hx := response hr 0 hx (z_cheap hr) (a_cheap hr) (shear hr _).1 (le_max_left ..)
  side _ hx := by
    have t := (hr.toGood.tight .wide).v
    have h := response hr 1 hx ((cheap t.z).sub_same Cheap.zero) (cheap t.a)
      (shear hr _).2.1 (le_max_right ..)
    rw [zero_mul, sub_zero] at h
    exact h
  speed x _ := by
    rw [(sheet_clear hr).speed Grid.damp crossDamp, TrigonometricField.add_apply,
      TrigonometricField.add_apply, TrigonometricField.mul_apply,
      TrigonometricField.mul_apply]
    exact um_add (um_add' (cash_eval (transverse hr).paid.norm x)
      (um_mul_left (cash_eval (Facts.damp .wide).norm x) (le_max_left ..)))
      (le_max_of_le_right (um_mul_left (cash_eval cross_cheap.paid.norm x) (le_max_right ..)))

end

/-!
## Angular timbre of the reference

The one-sided energy argument controlled the *lower* length. Here
we supply a narrow proxy and upper length information for horizontal
vorticity. For angular momentum in particular we need the peak estimate on
K labels so that even after axial differentiation there is the
-.2881 gain. This gives the desired bounds on speed derivatives
via radial regularity.
-/

open Compact Packet

abbrev dim := Real.exp (-0.289)
abbrev peak := Real.exp (-0.429)

theorem slow {i} (h : ¬ Label.isK i) : ‖Label.k i‖ ≤ ‖kd‖ := by
  rcases Label.cases i with a | a | a
  · exact False.elim (h a)
  · exact a.norm_k.le
  · rw [a.k_eq]
    exact (norm_fixed_le _).trans (by tfast)

theorem cap (x) : Compact.R .narrow x = ‖B‖ := by simp [Compact.R, radialRate]

section

variable {f : Qpkt} (n : ‖f‖ ≤ dim)

include n

theorem freq (hp : ‖kp f‖ ≤ peak) (i x) :
    ‖cI * Width.narrow.κ i * f i x‖ ≤ slope := by
  have k := Width.narrow.norm_κ_le_k i
  by_cases hi : Label.isK i
  · have a := (Packet.norm_at_le (kp f) i x).trans hp
    rw [kp_apply, ite_eq_left hi] at a
    trop [k.trans hi.norm_k.le, a]
  · trop [k.trans (slow hi), (Packet.norm_at_le f i x).trans n]

variable (h : CompactSym .narrow f) {x} (hx : x ∈ qSlab.dom)
include h hx

theorem trade (i) :
    ‖dq f i x‖ ≤ max tiny (‖arm x‖ * ‖Packet.dz f i x‖) := by
  refine (speed_trade hx (f i)).trans (max_le_max ?_ le_rfl)
  refine ((h i).rad.at_norm hx).pd.val.trans ?_
  rw [cap]
  have cheap := (Pack.norm_apply_le f i).trans n
  exact (mul_le_mul_of_nonneg_right cheap (norm_nonneg _)).trans (by tfast)

theorem tail (hp : ‖kp f‖ ≤ peak) (i) :
    ‖(-dq f) i x‖ ≤ max tiny (slope * ‖z x‖) := by
  rw [Pack.neg_apply, TrigonometricField.neg_apply, norm_neg]
  refine (trade n h hx i).trans (max_le_max le_rfl ?_)
  rw [mul_comm slope]
  refine mul_le_mul (arm_le x) ?_ (norm_nonneg _) (norm_nonneg _)
  exact um_pass ((h.dz_est hx fun _ _ => (Packet.norm_at_le ..).trans n).trans (by tfast))
    (freq n hp i x)

theorem core : ‖(-dq f) 0 x‖ ≤ tiny := by
  rw [Pack.neg_apply, TrigonometricField.neg_apply, norm_neg]
  refine (trade n h hx 0).trans (max_le le_rfl ?_)
  have a : ‖arm x‖ * zRate .narrow (z x) ≤ ‖B‖ :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)).trans
      ((arm_normal .narrow x).trans (cap x).le)
  refine (mul_le_mul_of_nonneg_left (h.dz_zero_est hx) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul a n (norm_nonneg _) (norm_nonneg _)).trans (by tfast)

end

theorem axial_proxy :
    playQ (-dq (r.kit.s r.run)) = -pde 2 (sh).ang := by
  rw [map_neg, ← play_sp, Kit.play_s]
  rfl

include hr

theorem ang_rate : Qpkt.YRate (r.kit.s r.run) := by
  have y : Qpkt.YRate r.kit.Y := hr.Yrate.add hr.dYrate
  rw [Kit.s, two_mul, hr.toGood.free.v_eq]
  exact (y.add y).mul hr.y_v qyRateOK

theorem input : Input (-dq (r.kit.s r.run)) := by
  obtain ⟨_, h⟩ := hr.solution
  have n : ‖r.kit.s r.run‖ ≤ dim := h.s.norm.trans (by tfast)
  refine ⟨h.spin_sym.dq.neg, ((ang_rate hr).pd _ qyRateOK).neg, play_star ?_,
    fun _ hx => tail n h.spin_sym hx h.angular_peak, fun _ hx => core n h.spin_sym hx⟩
  have y : star r.kit.Y = r.kit.Y := by
    rw [Kit.Y, star_add, hr.real_kit.Y₀, hr.real_kit.dY]
  change star (-Packet.pd _ (r.kit.s r.run)) = -Packet.pd _ (r.kit.s r.run)
  rw [star_neg, ← Packet.pd_star, Kit.s, hr.toGood.free.v_eq, two_mul, star_mul',
    hr.real_run.dv, star_add, y]

variable [Challenge]

/-- Reference string proxy: curl carries the vector-density;
pitch normalizes its horizontal components up to small error. -/
public theorem reference : ∃ v k, Curl r.motion v ∧ Pitch .compact k ∧ Defect k v := by
  obtain ⟨k, hk⟩ := (shape hr).pitch (input hr) fun x _ => by
    rw [axial_proxy]
    exact (shear hr x).2.2
  exact ⟨_, k, (shape hr).toCurl, hk⟩

end SheetCirculation
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
