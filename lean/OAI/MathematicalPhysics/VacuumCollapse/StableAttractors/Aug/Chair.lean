module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Field
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Join
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Mixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugParameter

/-!
# Solving the seam problem

After the single-slab analysis and the linear theory we can solve the nonlinear
seam problem. We work directly on a negligible monad in the polynomial
problem (including the ordinary case by constant families).

We invert the equation by the moved Jacobian from Field. While inverting at
a fixed level doesn't depend smoothly on parameters, applying this inverse
to regular data does. This follows via finite interpolation (`Mixed`).
The seam problem then reduces readily to a Banach IFT.

Used for the ordinary branch in BranchAPI, and negligible correction
in PolyAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Chair

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive BoardMemo
@[expose] public section
noncomputable section

open Scale

/-! ## Return map -/

open Set Filter Topology
open Source (Config)

variable {c : Config} [c.Ready] {n k : ℕ}
section

/-- Unknown space. -/
abbrev Unknown (c : Config) (n : ℕ) := Seat c n (workHi c)

theorem atRoof : Range c (roof c (forceReg c)) := ⟨by costs c [], le_rfl⟩

variable (C : Chair c n)

abbrev Open := C.Ask × Unknown c n

/-- IVP input corresponding to the pair of parameters and unknowns,
at the unknown level. -/
def launch : C.Open →L[ℝ] C.game.Entry (workHi c) :=
  let proj := ContinuousLinearMap.snd ℝ C.Ask (Unknown c n)
  (((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)) +
    (C.turn.comp ((ContinuousLinearMap.snd ..).comp proj))).prod
    ((ContinuousLinearMap.fst ..).comp proj)

/-- Same, lowered. -/
def moveIn : C.Open →L[ℝ] C.game.In :=
  (C.game.lower atHigh.base_le).comp C.launch

theorem move_send (a : C.Ask) (x : Unknown c n) :
    (C.moveIn (a, x)).1.send C.move = a.1.send C.move + C.control x.2 := by
  change (a.1 + C.turn x.2).send _ = _
  rw [Drive.add, C.send]

theorem move_zero (x : Unknown c n) :
    C.moveIn (0, x) = C.sit atHigh x := Prod.ext (zero_add _) rfl

theorem move_state (a : C.Ask) (x : Unknown c n) :
    (C.moveIn (a, x)).2.val = x.1.val := by
  have h : (C.moveIn (a, x)).2 = Leaf.lower atHigh.base_le x.1 := rfl
  rw [h, Leaf.lower_val]

variable (F : C.game.IVP 0)

/-- Regularizing right hand side: bias less the smoothing part,
and the target. -/
def R (z : C.Open) : Seat c n (roof c (forceReg c)) :=
  (F.bias C.s.L (C.moveIn z) - F.slope C.s.L (C.sit atHigh z.2), z.1.2)

/-- Invert at the roof and drop. -/
def inv (z : C.Open) :=
  (dropSeat atHigh.2).comp (Ring.inverse (C.J F atRoof (C.moveIn z)))

/-- Return map for our fixed-point problem.
This map is smooth, unlike direct seam iteration. -/
def reply (z : C.Open) := C.inv F z (C.R F z)

/-- Desired equation for the unknowns. -/
def Closes (a : C.Ask) (x : Unknown c n) :=
  F.predict C.s.L (C.moveIn (a, x)) = x.1.val ∧ C.read x.1.val x.2 = a.2

variable {K : Scale} {C} {p : ℋ (Play c)}
namespace Setup

variable {F : ℋ (C.game.IVP 0)} (h : C.Setup K p F)
include h

theorem rhs : K.PolyAt 14 (C.R F) 0 := by
  have hi := PolyAt.id (K := K) (n := 14) (x := (0 : ℋ C.Open)) Modt.zero
  have hb := (h.bias h.here).preL_zero C.moveIn
  have hs := (hi.snd.fixL (C.sit atHigh)).clm (h.slope h.here)
  exact (hb.sub hs).prodMk hi.fst.snd

theorem inv : K.PolyAt 13 (C.inv F) 0 := by
  have good i (hi : i ∈ Icc (workHi c) (roof c (forceReg c))) : Range c i :=
    ⟨atHigh.1.trans hi.1, hi.2⟩
  have hi := polyAt_inverse_loss (Seat c n) dropSeat drop_drop (n := 13) (r := 18)
    (lo := workHi c) (hi := roof c (forceReg c)) (by costs c []) (K := K) (x := 0)
    (fun i hi => C.J F (good i hi)) (fun i hi => fun d => Ring.inverse (C.J F (good i hi) d))
    (fun i hi _ hd =>
      let hs := h.strong (negl_sub_origin.mp hd) (good i hi) hi.1
      ⟨hs.left, hs.right, hs.2⟩)
    (fun i j hi hj le _ hd =>
      h.compatible (negl_sub_origin.mp hd) (good i hi) (good j hj) le)
    (fun i hi j hj => h.poly (good i hi) (good j hj))
  exact hi.preL_zero C.moveIn

theorem reply_smooth : K.PolyAt 13 (C.reply F) 0 :=
  h.inv.clm_apply (h.rhs.lower (by decide))

/-! ### Derivative at zero -/

theorem bias_zero : Ev (F.bias C.s.L 0 = 0) := by
  evt [h.capture h.refl le_rfl, h.here, (h.prop h.here Negl.zero (k := 10) le_rfl).1.ev]
    with hc ht hm
  have e := hc.2 _ ht
  rw [Game.IVP.predict, Prod.snd_zero, Leaf.zero, hm.choose_spec.zero,
    zero_add, sub_self] at e
  exact Leaf.ext e

theorem R_origin :
    Ev (C.R F (0, 0) = 0 ∧
      HasFDerivAt (𝕜 := ℝ) (fun x => C.R F (0, x)) 0 0) := by
  evt [h.bias_zero, ((h.bias h.here).has (by decide)).1] with hb hd
  simp only [R, move_zero]
  constructor
  · rw [ContinuousLinearMap.map_zero, hb, ContinuousLinearMap.map_zero, sub_self]
    rfl
  · have dh := deriv_through (hd.sub (F.slope C.s.L).hasFDerivAt) (C.sit atHigh)
    rw [sub_self, ContinuousLinearMap.zero_comp] at dh
    exact dh.prodMk (hasFDerivAt_const _ _)

open ContinuousLinearMap

theorem reply_origin :
    Ev (C.reply F (0, 0) = 0 ∧
      HasFDerivAt (𝕜 := ℝ) (fun y => C.reply F (0, y)) 0 0) := by
  evt [(h.inv.has (by decide)).1, h.R_origin] with hi hr
  refine ⟨by rw [reply, hr.1, ContinuousLinearMap.map_zero], ?_⟩
  let i := inr ℝ C.Ask (Unknown c n)
  have dh := (hi.comp 0 i.hasFDerivAt).clm_apply hr.2
  simp only [hr.1, ContinuousLinearMap.map_zero, add_zero, comp_zero] at dh
  exact dh

theorem reply_closes {a : ℋ C.Ask} {x : ℋ (Unknown c n)} (ha : K.Negl a) (hx : K.Negl x) :
    Ev (C.reply F (a, x) = x ↔ C.Closes F a x) := by
  have hd := (ha.prodMk hx).fixL C.moveIn
  evt [(h.strong hd atHigh le_rfl).left, (h.strong hd atRoof atHigh.2).right,
    h.compatible hd atHigh atRoof atHigh.2, h.formula hd atHigh] with hl hr hc hj
  have he : C.J F atHigh (C.moveIn (a, x)) (C.reply F (a, x)) =
      dropSeat atHigh.2 (C.R F (a, x)) := by
    rw [reply, Chair.inv, comp_apply, ← hc, hr _]
  have e := hl.injective.eq_iff (a := x) (b := C.reply F (a, x))
  rw [eq_comm, ← e, he, Prod.ext_iff, J_snd]
  have leaf_eq (x y : Board c (workHi c)) : x = y ↔ x.val = y.val :=
    ⟨congrArg _, Leaf.ext⟩
  rw [leaf_eq, hj, seat_drop]
  simp only [R, Leaf.sub, Closes, Game.IVP.predict, move_state]
  rw [sub_left_inj, sub_eq_iff_eq_add', eq_comm (a := x.1.val)]
  rfl

end Setup

/-- Solution of the seam problem. -/
structure Solution (C : Chair c n) (K : Scale) (p : ℋ (Play c)) (F : ℋ (C.game.IVP 0))
    (f : ℋ (C.Ask → Unknown c n)) : Prop extends C.Setup K p F where
  smooth : K.PolyAt 12 f 0
  start_zero : Ev (f 0 = 0)
  unique {a : ℋ C.Ask} {x : ℋ (Unknown c n)} (ha : K.Negl a) (hx : K.Negl x) :
    Ev (C.Closes F a x ↔ x = f a)

theorem Setup.solution {F : ℋ (C.game.IVP 0)} (h : C.Setup K p F) :
    ∃ f, C.Solution K p F f := by
  obtain ⟨f, hf, hz, hu⟩ := implicit_zero (n := 12) (by decide) h.reply_smooth h.reply_origin
  refine ⟨f, h, hf, hz, ?_⟩
  intro a x ha hx
  evt [h.reply_closes ha hx, hu a ha x (negl_sub_origin.mpr hx)] with he hu
  exact he.symm.trans (eq_comm.trans hu)

namespace Solution
variable {F : ℋ (C.game.IVP 0)} {f : ℋ (C.Ask → Unknown c n)} (h : C.Solution K p F f)
    {a : ℋ C.Ask}
include h

theorem negl (ha : K.Negl a) : K.Negl (f a) :=
  (h.smooth.negl (by decide) (negl_sub_origin.mpr ha)).congr (h.start_zero.mono fun e => by
    rw [e, sub_zero])

theorem closes (ha : K.Negl a) : Ev (C.Closes F a (f a)) :=
  (h.unique ha (h.negl ha)).mono fun e => e.mpr rfl

end Solution
end

/-! ## Back to periodic solutions -/

variable {K : Scale} {C : Chair c n} {p q : ℋ (Play c)}
  {a : ℋ C.Ask} {w : ℋ (X n)}

/-- Trial on the monad; nearness imposes no condition on the seam. -/
structure Contest (C : Chair c n) (K : Scale) (p : ℋ (Play c))
    (a : ℋ C.Ask) (w : ℋ (X n)) (q : ℋ (Play c)) : Prop where
  trial : Ev (C.Trial p (a.1.send C.move) a.2 w q)
  knob : K.Negl w
  path : K.Negl (p.delta q)

omit [c.Ready] in
theorem Contest.feed (e : C.Contest K p a w q) :
    Ev (q.feed = p.feed + (a.1 + C.turn w).send C.move) := by
  evt [e.trial] with e
  rw [Drive.add, C.send, e.feed, add_assoc]

namespace Solution
variable {F : ℋ (C.game.IVP 0)} {f : ℋ (C.Ask → Unknown c n)}
    (h : C.Solution K p F f) (ha : K.Negl a)
include h ha

theorem guest (e : C.Contest K p a w q) : Guest K p C.move q := by
  have hd := ha.fst.add (e.knob.fixL C.turn)
  exact ⟨h.tweak h.box le_rfl hd e.feed, e.trial.mono fun e => e.stage,
    e.trial.mono fun e => e.candidate, e.path⟩

/-- Every trial in the monad is captured by the solution. In
particular the state component of the solution is the seam increment. -/
theorem catches (e : C.Contest K p a w q) :
    C.game.Hit K p 0 q (C.launch (a, f a)) ∧ Ev (w = (f a).2) := by
  have g := h.guest ha e
  obtain ⟨v, hv, he⟩ := h.toVenue.seam g (k := workHi c) (by costs c [])
  have hx := hv.prodMk e.knob
  have hit : C.game.Hit K p 0 q (C.launch (a, (v, w))) :=
    ⟨g, (by intro e; cases e), e.feed, he, (ha.prodMk hx).fixL C.launch⟩
  have hs : Ev ((v, w) = f a) := by
    evt [h.unique ha hx, e.trial, h.predicted hit atHigh.base_le le_rfl, he]
      with hu e hc he
    refine hu.mp ⟨hc.1, ?_⟩
    dsimp only
    rw [he, e.read]
  refine ⟨⟨g, hit.compat, ?_, ?_, (ha.prodMk (h.negl ha)).fixL C.launch⟩,
    hs.mono fun e => congrArg Prod.snd e⟩
  · evt [hs, hit.feed_eq] with hs he
    rw [← hs, he]
  · evt [hs, hit.state] with hs he
    rw [← hs, he]

theorem twins {q' : ℋ (Play c)} {w' : ℋ (X n)}
    (e : C.Contest K p a w q) (e' : C.Contest K p a w' q') :
    Ev (w = w' ∧ q.Twin q') := by
  obtain ⟨hit, hw⟩ := h.catches ha e
  obtain ⟨hit', hw'⟩ := h.catches ha e'
  have s := h.venue hit
  have t := h.venue hit'
  evt [hw, hw', s.prepare.rolls, t.prepare.rolls, hit.feed_eq, hit'.feed_eq,
    h.predicted hit atHigh.base_le le_rfl, h.predicted hit' atHigh.base_le le_rfl]
    with hw hw' hq hq' fq fq' h h'
  refine ⟨hw.trans hw'.symm, hq.looped.twin hq'.looped (fq.trans fq'.symm) ?_⟩
  rw [show C.s.block = C.game.I 0 by simp [Stage.block, Game.I]]
  exact h.2.symm.trans h'.2

theorem realize (he : Ev (Cyl.Periodic (a.1.send C.move).force C.s.L)) :
    ∃ q, C.Contest K p a (f a).2 q := by
  have hx := h.negl ha
  have hw : Ev ((C.moveIn (a, f a)).2.val.Has (c.r+1)) := by
    evt []
    rw [move_state]
    exact (f a).1.has.lower (Nat.cast_le.mpr (by costs c []))
  have he' : Ev (Cyl.Periodic ((C.moveIn (a, f a)).1.send C.move).force C.s.L) := by
    evt [he]
    rw [move_send]
    change Cyl.Periodic (_ + 0) _
    rwa [add_zero]
  have hc := h.closes ha
  obtain ⟨q, hit⟩ := h.close (fun _ hp => hp.close) rfl rfl
    ((ha.prodMk hx).fixL C.moveIn) hw he' (hc.mono fun h =>
      h.1.trans (C.move_state ..).symm)
  refine ⟨q, ?_, hx.snd, hit.path⟩
  evt [hc, hit.stage, hit.candidate, hit.feed_eq, hit.state] with hc hs hq hf he
  refine ⟨hs, ?_, hq, ?_⟩
  · exact hf.trans ((congrArg (p.feed + ·) (C.move_send ..)).trans (add_assoc ..).symm)
  · rw [← he, move_state, hc.2]

end Solution

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Chair
