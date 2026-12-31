module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Route
import Mathlib.Analysis.Calculus.FDeriv.Linear
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Fare

/-!
# Displacement for the Jacobi test

## Reference frame

Build a moving back frame (`Motion.Back`) by retarded transport.
Initialize it early by the free frame: subtract time times free speed
from the axial coordinate. Its Jacobian needs to stay invertible
as a train matrix; for this we also transport an inverse volume.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion

open Analysis.AsymptoticField Motion
open scoped FastPack Matrix

section

open TrigonometricField (Silent dt dz)

variable [Scale]

private abbrev speed : PhysQ := Packet.playQ Compact.speed

variable {w : Width} {l : Motion}

/-! ### Clock -/

open PacketClock

private def time : PhysQ := deckQ.play (Pack.single 0 (clock qSlab))

private theorem time_train : Train w time := by
  apply CompactSym.train
  apply Packet.Macro.compact (clock_macro _ _)
  intro i
  apply TrigonometricField.Rate.of_pd_eq_zero (fun _ _ => norm_nonneg _)
  rw [Pack.single_apply]
  split
  · exact pd_zero _ rfl
  · exact map_zero _

private theorem time_pd (v) :
    TrigonometricField.pd v time = TrigonometricField.const (Frame.t v) :=
  TrigonometricField.pd_linear _ _ (fun _ hx =>
    (Packet.playQ_single _ hx).trans (clock_apply (deckQ.dom hx))) v

private theorem time_zero (v) (hv : Frame.t v = 0) : TrigonometricField.pd v time = 0 := by
  rw [time_pd, hv, map_zero]
  rfl

private theorem D_time (l : Motion) : l.D time = 1 := by
  have t : dt time = 1 := by rw [dt, time_pd, Frame.t_et, map_one]; rfl
  have z : dz time = 0 := time_zero _ rfl
  have a : da time = 0 := time_zero _ rfl
  have q : Motion.dq time = 0 := time_zero _ rfl
  rw [Motion.D, t, z, a, q]
  simp only [mul_zero, add_zero]

/-! ### Free speed -/

private theorem dz_speed : dz speed = 0 := Ride.Grid.Straight.axis

private theorem D_speed : l.D speed = l.w := by
  have t : dt speed = 0 := Ride.Grid.Straight.time
  have a : da speed = 0 := Ride.Grid.Straight.angle
  have q : Motion.dq speed = 1 := Ride.Grid.Straight.slope
  rw [Motion.D, t, dz_speed, a, q, mul_zero, mul_zero, mul_one, add_zero, add_zero, zero_add]

theorem speed_train : Train w (Packet.playQ Compact.speed) :=
  Compact.compact_speed.train

/-! ### Trains and matrices -/

private theorem adj_train (A : Matrix (Fin 3) (Fin 3) PhysQ)
    (h : ∀ i j, Train w (A i j)) :
    Train w A.det ∧ ∀ i j, Train w (A.adjugate i j) := by
  let S := Train.algebra w
  let B : Matrix (Fin 3) (Fin 3) S := Matrix.of fun i j => ⟨A i j, h i j⟩
  rw [show A = S.val.mapMatrix B from rfl, ← S.val.map_det, ← S.val.map_adjugate]
  exact ⟨B.det.prop, fun i j => (B.adjugate i j).prop⟩

private theorem jac_train {b : Back} (hb : ∀ i, Train w (b.B i))
    (i j) : Train w (b.jac i j) := by
  rw [Back.jac, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  apply Train.add
  · split
    · exact .one
    · exact .zero
  · exact (hb i).pd _

private theorem det_early {b : Back} (hd : Silent (b.d - 1))
    (hb : ∀ i j, j ≤ i → Silent (pde j (b.B i))) :
    Silent (b.d * b.jac.det - 1) := by
  intro x hx he
  let e : PhysQ →+* 𝓒 := TrigonometricField.ev x
  have d : e b.d = 1 := by
    apply sub_eq_zero.mp
    rw [← e.map_one, ← map_sub]
    exact hd x hx he
  have entry (i j) (ji : j ≤ i) :
      e.mapMatrix b.jac i j = e ((1 : Matrix (Fin 3) (Fin 3) PhysQ) i j) := by
    change e (b.jac i j) = _
    rw [Back.jac, Matrix.add_apply, Matrix.of_apply, map_add, add_eq_left]
    exact hb i j ji x hx he
  have upper : (e.mapMatrix b.jac).BlockTriangular id := by
    intro i j h
    change j < i at h
    rw [entry i j h.le, Matrix.one_apply, ite_eq_right h.ne', map_zero]
  change e (b.d * b.jac.det - 1) = _
  rw [map_sub, map_one, map_mul, d, one_mul, e.map_det,
    Matrix.det_of_isUpperTriangular upper, sub_eq_zero]
  exact Finset.prod_eq_one fun i _ => by rw [entry i i le_rfl, Matrix.one_apply_eq, map_one]

structure FrameOK (w : Width) (l : Motion) (b : Back) : Prop where
  good : b.Good l
  jac (i j) : Train w (b.jac i j)
  inv (i j) : Train w (b.inv i j)

/-! ### Working on the reference -/

open Wake (Quiet)
variable [Challenge]

/-- We have scalar transport, with the free motion at startup. -/
structure Free (w : World) (r : Wake.Reference) (l : Motion) : Prop where
  ref : r.Good
  carried : Wake.Carried w.width r l
  axial : l.u - Packet.playQ Compact.speed ∈ Quiet w.width
  v : l.v ∈ Quiet w.width
  drift : l.w ∈ Quiet w.width
  mass : Train w.width l.m

variable {W : World} {ref : Wake.Reference}

private theorem div_quiet (h : Free W ref l) : l.div ∈ Quiet W.width := by
  have u : dz l.u ∈ Quiet W.width := by
    rw [← sub_zero (dz l.u), ← dz_speed, ← map_sub]
    exact Quiet.pd h.axial _
  exact Quiet.add (Quiet.add u (Quiet.pd h.v _)) (Quiet.pd h.drift _)

/-! ### Constructing the frame -/

variable [Wake.TransportLaw]

private theorem Free.adv (h : Free W ref l) {f} (hf : f ∈ Quiet W.width) :
    ∃ g ∈ Quiet W.width, l.D g = f ∧ (Wake.Agrees f 0 → Wake.Agrees g 0) := by
  obtain ⟨F, m⟩ := Wake.TransportLaw.retarded W h.ref false
  refine ⟨_, m.quiet h.carried hf, ?_, m.front h.carried hf⟩
  simpa [Motion.op] using m.solves h.carried hf

private theorem finish (h : Free W ref l) (b : Back)
    (moves : b.Moves l)
    (td : Train W.width b.d) (tb : ∀ i, Train W.width (b.B i))
    (sd : Silent (b.d - 1)) (sb : ∀ i j, j ≤ i → Silent (pde j (b.B i))) :
    FrameOK W.width l b := by
  have tj := jac_train tb
  obtain ⟨det, adj⟩ := adj_train _ tj
  refine ⟨⟨moves, sub_eq_zero.mp (Wake.TransportLaw.unique W h.ref h.carried
    ⟨(td.mul det).sub .one, det_early sd sb⟩ ?_)⟩, tj, fun i j => td.mul (adj i j)⟩
  rw [D_sub, D_one, sub_zero, moves.invariant]

private theorem axial (h : Free W ref l) :
    ∃ z, Train W.width z ∧ l.D z = -l.u ∧ Silent (dz z) := by
  have e : l.u - speed - time * l.w ∈ Quiet W.width :=
    Quiet.sub h.axial (Quiet.mul time_train h.drift)
  obtain ⟨r, qr, dr, _⟩ := h.adv e
  refine ⟨-(r + time * speed), (qr.1.add (time_train.mul speed_train)).neg, ?_, ?_⟩
  · rw [D_neg, D_add, dr, D_mul, D_time, D_speed, one_mul, add_comm speed,
      ← add_assoc, sub_add_cancel, sub_add_cancel]
  · have t : dz time = 0 := time_zero _ rfl
    have prod : dz (time * speed) = _ := TrigonometricField.pd_mul _ _ _
    change _ = dz time * _ + _ * dz speed at prod
    rw [map_neg, map_add, prod, t, dz_speed, zero_mul, mul_zero, add_zero, add_zero]
    exact (qr.2.pd _).neg

/-- Construct all three offsets and the volume. -/
theorem frame (h : Free W ref l) : ∃ b, FrameOK W.width l b := by
  obtain ⟨z, tz, dz', sz⟩ := axial h
  have neg {f} (hf : f ∈ Quiet W.width) : -f ∈ Quiet W.width := ⟨hf.1.neg, hf.2.neg⟩
  obtain ⟨a, qa, da', _⟩ := h.adv (neg h.v)
  obtain ⟨q, qq, dq', _⟩ := h.adv (neg h.drift)
  obtain ⟨F, m⟩ := Wake.TransportLaw.retarded W h.ref true
  have hf := m.quiet h.carried (div_quiet h)
  let f := F (l, l.div)
  let b : Back := (![z, a, q], 1 + f)
  refine ⟨b, finish h b ⟨?_, ?_⟩ (Train.one.add hf.1) ?_ ?_ ?_⟩
  · intro i
    fin_cases i
    · exact dz'
    · exact da'
    · exact dq'
  · change l.D (1 + f) = _ * (1 + f)
    rw [D_add, D_one, zero_add, mul_add, mul_one]
    exact sub_eq_iff_eq_add.mp (m.solves h.carried (div_quiet h))
  · intro i
    fin_cases i
    · exact tz
    · exact qa.1
    · exact qq.1
  · change Silent (1 + f - 1)
    rw [add_sub_cancel_left]
    exact hf.2
  · intro i j hj
    fin_cases i
    · obtain rfl : j = 0 := Fin.le_zero_iff.mp hj
      exact sz
    · exact qa.2.pd _
    · exact qq.2.pd _

end

/-!
## The displacement

Solve the Lie transport equation using the back frame and scalar
transport, and check this gives the right density variation by
continuity and scalar uniqueness. Keep wake support throughout.
-/

/-! ### Transport of a divergence -/

variable [Scale]

private theorem advected {l k : Motion}
    (c : Jac.Continuity l k) {s} (hs : l.bracket s = k.vel) :
    let x := k.m + ∑ i, pde i (l.m * s i)
    l.D x + l.div * x = 0 := by
  dsimp only
  have b i : l.D (s i) - ∑ j, s j * pde j (l.vel i) = k.vel i := by
    rw [← hs, bracket, along_sum]
  have f : l.density l.m = 0 := by rw [density_eq]; exact c.cont
  rw [← density_div, map_add, map_sum]
  simp only [density_pde, density_mul, f, zero_mul, zero_add, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← map_sum, ← Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← map_sub, ← mul_sub, b]
  rw [density_sum, add_assoc, ← Finset.sum_add_distrib]
  simp only [← map_add, add_sum_three]
  exact c.lin

/-! ### Via conjugation -/

variable {w : Width} {l k : Motion}

private theorem still_mul {x y} (hx : Train w x) (hy : Still w y) : Still w (x * y) :=
  ⟨Wake.Quiet.mul hx hy.1,
    fun _ hp => by rw [TrigonometricField.mul_apply,
      hy.2 hp, TrigonometricField.zero_apply, mul_zero]⟩

private theorem still_add {x y} (hx : Still w x) (hy : Still w y) : Still w (x + y) :=
  ⟨Wake.Quiet.add hx.1 hy.1, fun _ hp => by rw [TrigonometricField.add_apply,
    hx.2 hp, hy.2 hp, TrigonometricField.zero_apply, add_zero]⟩

private theorem mv {A : Matrix (Fin 3) (Fin 3) PhysQ} (ha : ∀ i j, Train w (A i j))
    {v : Arrow} (hv : ∀ i, Still w (v i)) (i) :
    Still w ((A *ᵥ v) i) := by
  have h j := still_mul (ha i j) (hv j)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact still_add (still_add (h _) (h _)) (h _)

private theorem gone {x} (hx : Still w x) : Jac.Gone x := by
  intro p hp h
  rcases h with t | z
  · exact hx.1.2 p hp t
  · exact hx.2 (x := p) ⟨hp, z⟩

variable [Challenge] [Wake.TransportLaw] {W : World} {ref : Wake.Reference}
variable (h : Free W ref l) (hk : Initial W.width k)
include h hk

private theorem mass (c : Jac.Continuity l k) {s} (hs : l.bracket s = k.vel)
    (still : ∀ i, Still W.width (s i)) :
    k.m + ∑ i, pde i (l.m * s i) = 0 := by
  apply Wake.TransportLaw.mass W h.ref h.carried _ (advected c hs)
  have quiet i := Wake.Quiet.pd (still_mul h.mass (still i)).1 (advanceDir i)
  rw [Fin.sum_univ_three]
  exact Wake.Quiet.add hk.m.1 (Wake.Quiet.add (Wake.Quiet.add (quiet _) (quiet _)) (quiet _))

private theorem displacement : ∃ s, l.bracket s = k.vel ∧ ∀ i, Still W.width (s i) := by
  obtain ⟨b, hb⟩ := frame h
  have v (i) : Still W.width (k.vel i) := by
    fin_cases i
    · exact hk.u
    · exact hk.v
    · exact hk.drift
  have p (i) : ∃ x, l.D x = b.pull k.vel i ∧ Still W.width x := by
    have q := mv hb.jac v i
    obtain ⟨x, qx, e, a⟩ := h.adv q.1
    exact ⟨x, e, qx, a q.2⟩
  choose r dr ok using p
  refine ⟨b.push r, ?_, mv hb.inv ok⟩
  rw [hb.good.bracket_push, funext dr, hb.good.push_pull]

omit h hk in
theorem shift {b : Jac.Base} {c : Jac.Change} (hf : Free W ref b.l)
    (hi : Initial W.width c.l) (hc : Jac.Continuity b.l c.l) :
    ∃ ξ, Jac.Shift b c ξ := by
  obtain ⟨t, ht, still⟩ := displacement hf hi
  exact ⟨t, ht, mass hf hi hc ht still, fun i => gone (still i)⟩

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
