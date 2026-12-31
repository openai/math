module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.NC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NC
public import OAI.MathematicalPhysics.NewtonianGravity.KickNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

/-! # Analyticity and computability properties for header kicks and actions -/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB

variable {d : ℕ} {A : Alphabet d}

/-! ## Preservation of goodness -/

theorem good_qtrans (v : Fin d → ℝ) : (qtrans v).Good := by
  let z : Pairs d ℝ := Sum.elim v (fun _ => 0)
  have h : Pairs.castVec Complex.ofRealHom z = qvec v := by
    funext a
    cases a
    · rfl
    · exact map_zero Complex.ofRealHom
  rw [qtrans, ← h]
  exact Lift.Good.translate z

theorem good_diag (j : Fin d → ℤ) : (diag j).Good := by
  let u : ℝˣ := Units.mk0 2 (NeZero.ne _)
  have e : Units.map Complex.ofRealHom.toMonoidHom u = twoU :=
    Units.ext (map_ofNat Complex.ofRealHom 2)
  have h := Lift.Good.linear (Sp.scale (fun i => u ^ j i))
  rw [Sp.map_scale] at h
  simp only [map_zpow, e] at h
  exact h

theorem good_place (v : Fin d → ℝ) (n : Fin d → ℕ) :
    (place v n).Good :=
  (good_qtrans v).mul (good_diag _)

private theorem good_shape_one (s : Shape d) : (s.lift (1 : ℂ)).Good := by
  simpa only [Complex.ofReal_one] using Lift.Good.shape s 1

theorem Kickable.good {T : Lift d ℂ} (h : Kickable T) : T.Good := by
  induction h with
  | one => exact .one
  | mul _ _ ha hb => exact ha.mul hb
  | inv _ ha => exact ha.inv
  | qtrans => exact good_qtrans _
  | diag => exact good_diag _
  | turn i => simpa only [Sp.map_turn] using Lift.Good.linear (Sp.turn i)
  | square | cubic | mix => exact good_shape_one _

/-! ## Computability -/

open Filter NC

section
universe u
variable {α : Type u} {m : Mode} {C : Ctx α}

@[nc] theorem runs_twoU : RunsUnit m C (fun _ => twoU) :=
  RunsUnit.const twoU (show RunsR m C (fun _ => (2 : ℂ)) from by nc)

@[nc] theorem runs_qvec {v : α → Fin d → ℝ} (hv : RunsR m C v) :
    RunsR m C (fun a => qvec (v a)) :=
  .pi (Sum.rec (fun i => (hv.apply i).ofReal) (fun _ => .zero))

@[nc] theorem runs_qtrans {v : α → Fin d → ℝ} (hv : RunsR m C v) :
    RunsLift m C (fun a => qtrans (v a)) :=
  .translate (runs_qvec hv)

@[nc] theorem runs_diag {j : α → Fin d → ℤ}
    (hj : ∀ i, Runs m C (fun a => j a i))
    (hp : ∀ i, C.Poly (fun a => (j a i).natAbs)) :
    RunsLift m C (fun a => diag (j a)) :=
  .linear (.scale (fun i => runs_twoU.zpow (hj i) (hp i)))

@[nc] theorem runs_place {v : α → Fin d → ℝ} {n : α → Fin d → ℕ}
    (hv : RunsR m C v)
    (hn : ∀ i, Runs m C (fun a => n a i))
    (hp : ∀ i, C.Poly (fun a => n a i)) :
    RunsLift m C (fun a => place (v a) (n a)) := by
  unfold place
  refine (runs_qtrans hv).mul (runs_diag (fun i => (hn i).intNatCast.intNeg) (fun i => ?_))
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  exact hp i

theorem runs_pow_half {n : α → ℕ} (hn : Runs m C n) (hp : C.Poly n) :
    RunsR m C (fun a => ((2 : ℝ) ^ n a)⁻¹) := by
  simp only [← inv_pow]
  exact RunsR.pow_nat (by nc) hn hp

theorem Kickable.runs {T : Lift d ℂ} (h : Kickable T) :
    RunsLift m C (fun _ => T) := by
  induction h with
  | one => exact .one
  | mul _ _ ha hb => exact ha.mul hb
  | inv _ ha => exact ha.inv
  | qtrans v h => exact runs_qtrans (.pi (fun i => (h i).nc.runsR))
  | diag => exact runs_diag (fun _ => .const _) (fun _ => IsPoly.const _)
  | turn => exact .linear (.turn (.const _))
  | square | cubic | mix => exact .shape (.const _) .one

@[nc] theorem Format.runs_eps {f : α → Format} (hf : Runs m C f)
    (hp : C.Poly (fun a => (f a).shift)) : RunsR m C (fun a => (f a).eps) :=
  runs_pow_half (runs_shift hf) hp

@[nc] theorem Format.runs_unit {f : α → Format} (hf : Runs m C f)
    (hp : C.Poly (fun a => (f a).shift)) : RunsR m C (fun a => (f a).unit) :=
  runs_pow_half ((Runs.const 2).mul (runs_shift hf)) ((IsPoly.const 2).mul hp)

@[nc] theorem Pulse.runs_pos {p : α → Pulse d} {f : α → Format}
    (hp : Runs m C p) (hf : Runs m C f) (hs : C.Poly (fun a => (f a).shift)) :
    RunsLift m C (fun a => (p a).pos (f a)) := by
  refine RunsLift.switch (A := fun a p => pos p (f a)) ?_ hp
  intro v
  cases v with
  | turn => exact .linear (.turn (.const _))
  | double => exact .linear (.squeeze (.const _) runs_twoU)
  | square | cubic | mix => exact .shape (.const _) .one
  | move => exact .shape (.const _) (Format.runs_unit hf hs).ofReal

@[nc] theorem Pulse.runs_act {p : α → Pulse d} {f : α → Format} {r : α → Bool}
    (hp : Runs m C p) (hf : Runs m C f) (hr : Runs m C r)
    (hs : C.Poly (fun a => (f a).shift)) :
    RunsLift m C (fun a => (p a).act (f a) (r a)) :=
  RunsLift.switch (A := fun a b => (p a).act (f a) b)
    (Bool.rec (runs_pos hp hf hs) (runs_pos hp hf hs).inv) hr

namespace Token

open Rev

private def selection : Token d → ℕ → Option (Pulse d × Bool)
  | .pulse p r en, x => bif en.read x then some (p, r) else none
  | _, _ => none

private theorem selected (t : Token d) (f : Format) (x : ℕ) :
    (selection t x).elim 1 (fun q => q.1.act f q.2) = t.act f x := by
  cases t with
  | pulse _ _ en =>
    rw [selection, act]
    cases en.read x <;> rfl
  | _ => rfl

variable {t : α → Token d} {x : α → ℕ}

private theorem runs_selection (ht : Runs m C t) (hx : Runs m C x) :
    Runs m C (fun a => selection (t a) (x a)) := by
  apply runs_cases ht
  · intro _ _ _ _ h
    exact (Runs.const none).congr (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ _ _ _ _ _ h
    exact (Runs.const none).congr (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ _ _ e _ _ _ hp hr hw h
    exact ((Wire.runs_read hw (hx.lift e)).cond ((hp.pair hr).finite some) (.const none)).congr
      (h.mono (fun _ ha => by rw [ha]; rfl))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact (Runs.const none).congr (h.mono (fun _ ha => by rw [ha]; rfl))

@[nc] theorem runs_act {f : α → Format}
    (ht : Runs m C t) (hf : Runs m C f) (hx : Runs m C x)
    (hs : C.Poly (fun a => (f a).shift)) :
    RunsLift m C (fun a => (t a).act (f a) (x a)) := by
  refine (RunsLift.switch
    (A := fun a i => Option.elim i 1 (fun q : Pulse d × Bool => q.1.act (f a) q.2)) ?_
    (runs_selection ht hx)).congr (Eventually.of_forall (fun _ => selected ..))
  rintro (_ | p)
  · exact .one
  · exact Pulse.runs_act (.const p.1) hf (.const p.2) hs

end Token

/-! ## Ports -/

@[nc] theorem Score.runs_origin (S : Score A) {l : α → A.Label} (hl : Runs m C l) :
    RunsR m C (fun a => S.origin (l a)) :=
  .pi (fun i => .natCast (hl.finite (fun j => S.port j i)))

@[nc] theorem Gateway.runs_shift {g : α → Gateway A} {x : α → ℕ}
    (hg : Runs m C g) (hx : Runs m C x)
    (hs : C.Poly (fun a => (g a).slide)) :
    RunsR m C (fun a => (g a).shift (x a)) :=
  let hk := Alphabet.runs_slide (runs_label hg)
  .pi (fun i =>
    .ite ((hk.eq (.const (some i))).and ((hx.testBit (.const 1)).eq (.const true)))
      (runs_pow_half (runs_slide hg) hs) .zero)

theorem Score.Valid.runs_act {S : Score A} (h : S.Valid)
    {i : α → S.Tag} (hi : Runs m C i) :
    RunsLift m C (fun a => (S.slot (i a)).act) :=
  RunsLift.switch (A := fun _ j => (S.slot j).act) (fun j => (h.slots j).kick.runs) hi

end

namespace Engine.Spec

variable {α : Type} {m : Mode} {C : Ctx α} {E : Engine A}
variable {b : α → Boot} {c : α → Clock} {x : α → ℕ} {g : α → Gateway A}

@[nc] theorem runs_head (h : E.Spec)
    (hb : Runs m C b) (hc : Runs m C c) (hx : Runs m C x)
    (hw : C.Poly (fun a => (b a).width)) :
    RunsLift m C (fun a => E.head (b a) (c a) (x a)) :=
  runs_place (h.runs_center hb hc hx hw)
    (fun i => (Runs.const (E.ecc i)).mul (Boot.runs_width hb))
    (fun i => (IsPoly.const (E.ecc i)).mul hw)

@[nc] theorem runs_portOffset (h : E.Spec)
    (hb : Runs m C b) (hc : Runs m C c) (hg : Runs m C g) (hx : Runs m C x)
    (hw : C.Poly (fun a => (b a).width))
    (hs : C.Poly (fun a => (g a).slide)) :
    RunsR m C (fun a => E.portOffset (b a) (c a) (g a) (x a)) :=
  (h.runs_pad hb hc hg (Gateway.runs_erase hg hx) hw).add
    (Gateway.runs_shift hg hx hs)

@[nc] theorem runs_port (h : E.Spec)
    (hb : Runs m C b) (hc : Runs m C c) (hg : Runs m C g) (hx : Runs m C x)
    (hw : C.Poly (fun a => (b a).width))
    (hp : C.Poly (fun a => (g a).mag))
    (hs : C.Poly (fun a => (g a).slide)) :
    RunsLift m C (fun a => E.port (b a) (c a) (g a) (x a)) :=
  runs_place ((E.score.runs_origin (Gateway.runs_label hg)).add
      (h.runs_portOffset hb hc hg hx hw hs))
    (fun _ => Gateway.runs_mag hg) (fun _ => hp)

end Engine.Spec

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB
