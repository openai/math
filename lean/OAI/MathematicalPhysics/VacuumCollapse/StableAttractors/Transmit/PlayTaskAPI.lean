module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Play
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Casting -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Realization of plays as blocks

Main theorem `Play.task`. The abstract optical designs from `PlayAPI`
can actually be realized as ideal cells with zero flight times allowed,
in the parametrization of `Cell`.

Organization (namespace `Transmit.CastGraph`):

* `Walk`, `read_walk`: graph walks package into such cells, tracking
  responses, safety and rank on pose gaps.
* `Models`: invariant; walks achieving specified response, safety
  and steering, with any allowed endpoint frames.
* `Stroke.render`: realize bends and flights as walks;
  `reset`: freely change frames.
* `models`: every play can be realized.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

-- begin internal

namespace CastGraph
open scoped Entries

open Set Filter Topology
open Play
open scoped Cache

/-! ## Gap surjectivity -/

variable {n J : ℕ} {G : Met} {D : District} {span τ : ℝ}

def endpoint (G : Met) (s t u : ℝ) (p : Move) : Pose :=
  path G s t u p.1 p.2

theorem gap_deriv (m : Mold n) (p : Motions n) (L : Fin n → Move →L[ℝ] Pose)
    (hl : ∀ i, HasFDerivAt
      (endpoint G (m.start i) (m.bendTime i) (m.stop i)) (L i) (p i))
    (w : Motions n) :
    fderiv ℝ (m.gaps G) p w = gaps 0 0 (fun i => (w i).1) (fun i => L i (w i)) := by
  refine Moves.velocity (y := m.gaps G p) ?_
  unfold Mold.gaps gaps
  refine Moves.sub (Moves.pi ?_) (Moves.pi ?_)
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact Moves.const ..
    | cast j => simp only [Fin.snoc_castSucc]; exact ((Moves.id p w).apply j).fst
  · intro i
    induction i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact Moves.const ..
    | succ j => simp only [Fin.cons_succ]; exact ((Moves.id p w).apply j).trans (.of_has (hl j))

abbrev Shifts := Pose → Pose

/-- Homogeneous steering of the endpoint pose implies gap surjectivity. -/
theorem gap_rank (m : Mold n) (p : Motions n) (v : Fin (n+1) → Shifts)
    (a : v 0 = 0) (b : v (Fin.last _) = id)
    (steer : ∀ i, ∃ L : Move →L[ℝ] Pose,
      HasFDerivAt (endpoint G (m.start i) (m.bendTime i) (m.stop i)) L (p i) ∧
      ∀ y, ∃ q, L (v i.castSucc y, q) = v i.succ y) :
    Function.Surjective (fderiv ℝ (m.gaps G) p) := by
  choose L hl ht using steer
  intro d
  -- First open-loop; then superpose a steered solution to fix the final endpoint.
  let e := route (fun i z => L i (z+d i.castSucc, 0)) 0
  let y := -(e + d) (Fin.last _)
  choose q hq using fun i => ht i y
  let w : Motions n := fun i =>
    ((e+d) i.castSucc, 0) + (v i.castSucc y, q i)
  refine ⟨w, ?_⟩
  rw [gap_deriv m p L hl]
  have left : (Fin.snoc (fun i => (w i).1) 0 : Gaps n) = e + d + fun i => v i y := by
    funext i
    rw [Pi.add_apply]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, b, id_eq, add_neg_cancel]
    | cast j => rw [Fin.snoc_castSucc]; rfl
  have right : (Fin.cons 0 (fun i => L i (w i)) : Gaps n) = e + fun i => v i y := by
    funext i
    rw [Pi.add_apply]
    induction i using Fin.cases with
    | zero => simp only [e, route_zero, a, Fin.cons_zero, zero_add]; rfl
    | succ j =>
      simp only [Fin.cons_succ, w, map_add, hq]
      unfold e
      rw [route_succ]
      rfl
  unfold gaps
  rw [left, right, add_sub_add_right_eq_sub, add_sub_cancel_left]

/-! ## A graph of casts with conditions on the running aperture and shifts -/

/-- As we build a block, we track endpoints, responses to inputs in
ordinary aperture coordinates at the start (reporting in co-moving
physical Jacobi coordinates at the vertex), and a set of pose variations
(aiming for all possible final poses from initial variation zero). -/
structure Vertex (J : ℕ) where
  e : Endpt
  r : Response J
  v : Shifts

def Vertex.input (x : Vertex J) (G : Met) (τ : ℝ) (a : Tests J) (w : Pose) : Pose :=
  x.e.ofPhysical G τ (x.r a w)

abbrev Wanted (J : ℕ) := Tests J → Pose → Prop

section
variable (G D span τ)

/-- A single edge (one parameterized leg). `s` gives bend time
and casting parameter; `k` gives the kick family. The running
responses compose correctly (`pass`); safety requests are met
throughout the leg, testing verticality in ordinary coordinates
(`clear`); poses can vary as requested (`steer`). -/
structure Across (want : Wanted J) (x y : Vertex J) (s : Spot) (k : Tests J → Kick J) : Prop where
  meet : Meet G x.e y.e s.1
  ordered : x.e.time ≤ s.1 ∧ s.1 ≤ y.e.time
  good : (rejoin G x.e y.e s).Good G
  safe : SafePassage D G span ((rejoin G x.e y.e s).leg G (0 : Kick 0))
  steer : ∃ L : Move →L[ℝ] Pose,
    HasFDerivAt (endpoint G x.e.time s.1 y.e.time) L (Endpt.motion G x.e y.e s.1) ∧
    ∀ p, ∃ q, L (x.v p, q) = y.v p
  diff : Differentiable ℝ k
  pass (a w) :
    ((rejoin G x.e y.e s).leg G (k a)).apOut G J (x.input G τ a w) = y.input G τ a w
  clear (a w) (hw : want a w) (u θ) (h : ((rejoin G x.e y.e s).leg G (k a)).Stage u θ) :
    (fderiv ℝ (((rejoin G x.e y.e s).leg G (k a)).ap G J u θ ∘ x.input G τ a) 0 w).1 ≠ 0

end

abbrev Walk (_g : Ground G D span) (τ : ℝ) (want : Wanted J) :=
  Relation.TransGen fun x y => ∃ s k, Across G D span τ want x y s k

variable {g : Ground G D span} {want : Wanted J}

theorem to_seq {A : Type*} {r : A → A → Prop} {x y : A}
    (h : Relation.TransGen r x y) :
    ∃ (n : ℕ) (p : Fin (n+1) → A), 0 < n ∧ p 0 = x ∧ p (Fin.last _) = y ∧
      ∀ i : Fin n, r (p i.castSucc) (p i.succ) := by
  induction h with
  | @single y h =>
    exact ⟨1, ![x, y], Nat.succ_pos _, rfl, rfl, fun i => Subsingleton.elim 0 i ▸ h⟩
  | @tail y z _ h ih =>
    obtain ⟨n, p, _, a, b, q⟩ := ih
    refine ⟨n+1, Fin.snoc p z, Nat.succ_pos _, ?_, Fin.snoc_last .., ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact a
    · intro i
      rw [Fin.snoc_castSucc]
      induction i using Fin.lastCases with
      | last => rw [b, Fin.succ_last, Fin.snoc_last]; exact h
      | cast j => rw [← Fin.castSucc_succ, Fin.snoc_castSucc]; exact q j

theorem read_walk {x y : Vertex J} (h : Walk g τ want x y)
    (a : x.e.Good G) (b : y.e.Good G)
    (initial : ∀ a w, x.input G τ a w = w)
    (zero : x.v = 0) (final : y.v = id) :
    ∃ (n : ℕ) (b : Block n) (k : Tests J → Kicks J n),
      0 < n ∧ b.Exact D G span ∧ b.left = x.e ∧ b.right = y.e ∧
      Function.Surjective (fderiv ℝ (b.mold.gaps G) b.motions) ∧
      Differentiable ℝ k ∧
      ∀ a w, b.transfer G (k a) w = y.input G τ a w ∧
        (want a w → b.Safe G (k a) w) := by
  obtain ⟨n, p, hn, rfl, rfl, across⟩ := to_seq h
  choose s k hk using across
  let B := runBlock G (fun i => (p i).e) s
  let K (a : Tests J) : Kicks J n := fun i => k i a
  refine ⟨n, B, K, hn, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · exact
      { left := a
        right := b
        sound := fun i => (hk i).good
        safe := fun i => (hk i).safe
        ordered := fun i => (hk i).ordered
        join := runBlock_joined g.flowing fun i => (hk i).meet
        straight := rfl }
  · exact gap_rank _ _ (fun i => (p i).v) zero final fun i => (hk i).steer
  · exact differentiable_pi.mpr fun i => (hk i).diff
  · intro c
    have pass (w) (j) : B.pass G (K c) w j = (p j).input G τ c w := by
      induction j using Fin.induction with
      | zero => exact (initial ..).symm
      | succ i ih => rw [Block.pass_succ, ih]; exact (hk i).pass ..
    refine fun w => ⟨pass .., fun hw i u θ hstage => ?_⟩
    unfold Block.through
    simp only [pass]
    exact (hk i).clear c w hw u θ hstage

/-! ## The invariant for realizing plays -/

open Endpt (mint)

def Pointed (r : Response J) : Prop :=
  (∀ a, r a 0 = 0) ∧ ∀ a, Differentiable ℝ (r a)

/-- A response is modeled if it can be performed on the graph with arbitrary
starting prefix response, shifts satisfying the steering condition, good
frames at the endpoints, and safety requests satisfying the safety
condition. -/
structure Models (g : Ground G D span) (τ : ℝ) (x y : X 4)
    (f : Response J) (safe : Wanted J) (can : X 3 → X 3 → Prop) : Prop where
  left : x ∈ D.region
  right : y ∈ D.region
  pointed : Pointed f
  walk {F H : Mat 4} {r : Response J} {v v' : Shifts} {want : Wanted J}
    (hF : (g.junction left).Fine F)
    (hH : (g.junction right).Fine H)
    (hr : Pointed r)
    (hv : ∀ p, can (v p).1 (v' p).1)
    (hw : ∀ a w, want a w → safe a (fderiv ℝ (r a) 0 w)) :
    Walk g τ want ⟨mint G x F, r, v⟩ ⟨mint G y H, fun a => f a ∘ r a, v'⟩

theorem Pointed.comp {f r : Response J} (hf : Pointed f) (hr : Pointed r) :
    Pointed (fun a => f a ∘ r a) :=
  ⟨fun a => by simp only [Function.comp_apply, hr.1, hf.1], fun a => (hf.2 a).comp (hr.2 a)⟩

theorem Models.thenPlay {x y z : X 4} {f₁ f₂ : Response J} {safe₁ safe₂ : Wanted J}
    {can₁ can₂ : X 3 → X 3 → Prop}
    (h₁ : Models g τ x y f₁ safe₁ can₁) (h₂ : Models g τ y z f₂ safe₂ can₂) :
    Models g τ x z (fun a w => f₂ a (f₁ a w))
      (fun a w => safe₁ a w ∧ safe₂ a (fderiv ℝ (f₁ a) 0 w))
      (fun u w => ∃ v, can₁ u v ∧ can₂ v w) := by
  refine ⟨h₁.left, h₂.right, h₂.pointed.comp h₁.pointed, ?_⟩
  intro F H r v v' want hF hH hr hv hw
  obtain ⟨M, hM⟩ := (g.junction h₁.right).some_fine
  choose δ hd₁ hd₂ using hv
  let vm : Shifts := fun p => (δ p, 0)
  refine (h₁.walk (v' := vm) hF hM hr hd₁ (fun a w e => (hw a w e).1)).trans
    (h₂.walk hM hH (h₁.pointed.comp hr) hd₂ ?_)
  intro a w e
  rw [fderiv_comp _ (h₁.pointed.2 a _) (hr.2 a _), hr.1]
  exact (hw a w e).2

/-! ## Geometry of a single stroke -/

open Mat

variable {s t : ℝ} {z : Pose} {F H : Mat 4} {a b : X 2}

/-- A bend from F to H immediately followed by a (possibly zero-duration)
flight with initial pose z. -/
structure Stroke (g : Ground G D span) (s t : ℝ) (z : Pose)
    (F H : Mat 4) (a b : X 2) : Prop where
  hx : Ray.event s z ∈ D.region
  fine : (g.junction hx).Fine F
  step : (g.junction hx).Step F a b
  post : F.mm (bend a b) = H
  point : Pointing G s z H
  le : s ≤ t
  short : t - s < span
  path : ∀ u ∈ Icc s t, Admitted D u (Ray.flow G 0 s u z)

namespace Stroke

def arrival (G : Met) (s t : ℝ) (z : Pose) (H : Mat 4) : Endpt :=
  mint G (Ray.event t (Ray.flow G 0 s t z)) (carry G s t z H)

theorem arrival_raw (g : Ground G D span) (p : Pointing G s z H) (t : ℝ) :
    (arrival G s t z H).Raw G := Endpt.mint_raw (p.carry g.flowing t).toEquipped

variable (h : Stroke g s t z F H a b)
include h

def left (_h : Stroke g s t z F H a b) : Endpt := mint G (Ray.event s z) F
def right (_h : Stroke g s t z F H a b) : Endpt := arrival G s t z H
def cast : Cast := rejoin G h.left h.right (s, b)

theorem raw_left : h.left.Raw G :=
  Endpt.mint_raw h.fine.toEquipped

theorem raw_right : h.right.Raw G :=
  arrival_raw g h.point t

theorem right_pose : h.right.z = Ray.flow G 0 s t z :=
  Endpt.mint_pose (h.point.carry g.flowing t)

theorem back : Ray.flow G 0 h.right.time s h.right.z = z := by
  rw [h.right_pose]
  exact (g.flowing.flows s t h.point.ne).flow_symm

theorem meet : Meet G h.left h.right s where
  first := (h.raw_left.good g.flowing).ne
  last := (h.raw_right.good g.flowing).ne
  pos := by rw [h.back, show h.left.time = s from rfl, Ray.flow_self]; rfl

theorem left_frame : h.left.sendFrame G s = F := by
  rw [Endpt.sendFrame, h.raw_left.frame g.flowing, show h.left.time = s from rfl, carry_self]
  rfl

theorem right_frame : h.right.sendFrame G s = H := by
  rw [Endpt.sendFrame, h.raw_right.frame g.flowing, h.right_pose]
  exact g.flowing.carry_back h.point.ne s t H

theorem decode :
    h.cast.Good G ∧ h.cast.tiltVec G = a ∧ h.cast.turn G = b :=
  h.meet.exact_bend g.flowing (h.raw_left.good g.flowing) (h.raw_right.good g.flowing)
    h.step.ne (by rw [h.right_frame, h.left_frame, h.post])

theorem incoming : h.cast.incoming G = F := h.left_frame

variable (k : Kick J)

theorem frame : (h.cast.leg G k).F = F.mm (tilt a) := by
  change (h.cast.incoming G).mm (tilt (h.cast.tiltVec G)) = _
  rw [h.incoming, h.decode.2.1]

def mid (_h : Stroke g s t z F H a b) (θ : ℝ) := F.mm (bend a (θ • b))

def midpose (θ : ℝ) : Pose := (z.1, nose (G (Ray.event s z)) (h.mid θ))

theorem mid_one : h.mid 1 = H := by rw [mid, one_smul, h.post]

theorem midpose_one : h.midpose 1 = z := by rw [midpose, h.mid_one, h.point.nose]

theorem mid_point (θ : ℝ) : Pointing G s (h.midpose θ) (h.mid θ) :=
  ⟨h.fine.toEquipped.byBend (g.junction h.hx).temporal a (θ • b), g.flowing.temporal _, rfl⟩

theorem mid_frame (θ : ℝ) :
    (h.cast.leg G k).frame θ = (h.mid θ).mm (tilt a) := by
  rw [Cast.frame, Cast.wheel, h.incoming, h.decode.2.1, h.decode.2.2]; rfl

theorem before : (h.cast.leg G k).before G = h.left.z := Ray.flow_self

theorem event : (h.cast.leg G k).event G = Ray.event s z := by
  rw [Leg.event, h.before]
  rfl

theorem sweep (θ : ℝ) : (h.cast.leg G k).sweep G θ = h.midpose θ := by
  rw [Leg.sweep, h.event, h.before, h.mid_frame]
  exact Prod.ext rfl (nose_tilt ..)

theorem safe : SafePassage D G span (h.cast.leg G k) where
  short := h.short
  stage {u θ} stage := by
    rw [Leg.pose, h.sweep]
    change Admitted _ _ (Ray.flow _ _ s _ _)
    rcases (show s ≤ u from stage.1.1).eq_or_lt with rfl | lt
    · rw [Ray.flow_self]
      exact ⟨h.hx, h.step.sweep θ stage.2.1⟩
    · rw [stage.2.2.2 lt, h.midpose_one]
      exact h.path u stage.1
  ruling := by
    rw [Leg.ruling, Leg.pole, h.event, h.frame]
    exact h.step.pole

end Stroke

def join : Move →L[ℝ] Pose :=
  ((ContinuousLinearMap.fst ..).comp (.fst ..)).prod (.snd ..)

theorem Stroke.deriv (h : Stroke g s t z F H a b) :
    HasFDerivAt (endpoint G s s t) ((fly G s t z).comp join)
      (Endpt.motion G h.left h.right s) := by
  have u : endpoint G s s t = (Ray.flow G 0 s t) ∘ join := by
    funext p
    rw [endpoint, Transmit.path, Ray.flow_self]
    rfl
  have w : join (Endpt.motion G h.left h.right s) = z := by
    rw [Endpt.motion, h.back]
    rfl
  rw [u]
  refine HasFDerivAt.comp _ ?_ join.hasFDerivAt
  rw [w]
  exact (g.flowing.flows s t h.point.ne).differentiableAt.hasFDerivAt

/-! ## Aperture of a stroke -/

def weighted (τ s : ℝ) (F : Mat 4) := F.mm (weight (Real.exp (s-τ)))

/-- Physical Jacobi flight in frame H (given in cylinder units). -/
def move (G : Met) (τ s t : ℝ) (z : Pose) (H : Mat 4) : Op :=
  drift (physical G τ) s t z (weighted τ s H)

/-- Kick in the analogous frame, including change of the pole. -/
def hit (r : ℝ) (a : X 2) (k : Kick J) (θ : ℝ) (w : Pose) : Pose :=
  let L := lensBase r a
  align L (jump k θ (align L.inv w))

theorem base_regular {r : ℝ} (hr : r ≠ 0) (a : X 2) :
    (lensBase r a).det ≠ 0 := by rw [lensBase_det]; exact pow_ne_zero _ hr

theorem hit_formula {r : ℝ} (hr : r ≠ 0) (a : X 2) (k : Kick J) (θ : ℝ) (w : Pose) :
    hit r a k θ w =
      (w.1, w.2 + θ • (lensBase r a).tp.mv (force k ((lensBase r a).mv w.1))) := by
  have n := base_regular hr a
  simp only [hit, jump, align_apply, Mat.inv_inv n, mv_add, mv_smul, ← mm_mv,
    ← tp_mm, inv_mm_self n, one_mv, tp_one]

theorem hit_zero (r : ℝ) (a : X 2) (k : Kick J) (θ : ℝ) :
    hit r a k θ 0 = 0 := by simp only [hit, map_zero, jump_zero]

theorem hit_passive {r : ℝ} (hr : r ≠ 0) (a : X 2) (θ : ℝ) :
    hit r a (0 : Kick J) θ = id := by
  funext w
  rw [hit_formula hr, force_passive, mv_zero, smul_zero, add_zero]
  rfl

theorem hit_diff (r : ℝ) (a : X 2) (k : Kick J) (θ : ℝ) :
    Differentiable ℝ (hit r a k θ) := by
  intro w
  have h : CAt 1 (hit r a k θ) w :=
    (jump_cat (.const k) (.const θ) (align _).contDiff.contDiffAt).clm _
  exact h.differentiableAt (by simp)

theorem move_same (p : Pointing G s z H) (τ : ℝ) :
    move G τ s s z H = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro w
  unfold move drift
  simp only [Ray.flow_self, Ray.transport_self, one_mm,
    ContinuousLinearMap.comp_apply, fly_self]
  exact (p.weigh τ).valid.to_from ..

namespace Stroke

theorem fly_move (g : Ground G D span) (p : Pointing G s z H) (τ t : ℝ) (w : Pose) :
    fly G s t z (fromJac (physical G τ) s z (weighted τ s H) w) =
      (arrival G s t z H).ofPhysical G τ (move G τ s t z H w) := by
  have pose := Endpt.mint_pose (p.carry g.flowing t)
  have v := ((p.carry g.flowing t).weigh τ).valid
  unfold arrival Endpt.ofPhysical Endpt.physicalFrame move drift weighted
  simp only [pose, Endpt.mint_sketch, Endpt.mint_time, ContinuousLinearMap.comp_apply,
    fly, physical_flow, ← carry_phys]
  exact (v.from_to ..).symm

/-- In ordinary coordinates, every stage has exactly a hit followed by
a physical Jacobi flight, with chart changes at both ends. -/
theorem aperture (h : Stroke g s t z F H a b) (τ : ℝ) (k : Kick J)
    (u θ : ℝ) (w : Pose) :
    (h.cast.leg G k).ap G J u θ (h.left.ofPhysical G τ w) =
      (arrival G s u (h.midpose θ) (h.mid θ)).ofPhysical G τ
        (move G τ s u (h.midpose θ) (h.mid θ) (hit (Real.exp (s-τ)) a k θ w)) := by
  rw [← fly_move g (h.mid_point θ), ← stencil_leg]
  have ht : (h.cast.leg G k).t = s := rfl
  have hs : (h.cast.leg G k).start = s := rfl
  simp only [Stencil.run, stencil, ContinuousLinearMap.comp_apply, ht, hs,
    fly_self, Cast.kick, h.before, h.frame, h.sweep, h.mid_frame]
  have nz := Real.exp_ne_zero (s-τ)
  have init :
      toJac (physical G τ) s h.left.z (F.mm (weight (Real.exp (s-τ))))
        (h.left.ofPhysical G τ w) = w :=
    ((h.raw_left.pointing g.flowing).weigh τ).valid.to_from ..
  rw [toJac_phys G s τ, fromJac_phys G s τ,
    toJac_mm (base_regular nz a) (jbase_pole F nz a), init,
    fromJac_mm (jbase_pole (h.mid θ) nz a)]
  rfl

end Stroke

/-! ## Safety through a stroke and rendering an edge -/

/-- A running response is fresh if its position derivative
is nonzero on all test requests. -/
structure Fresh (want : Wanted J) (r : Response J) : Prop where
  pointed : Pointed r
  ne (a w) : want a w → (fderiv ℝ (r a) 0 w).1 ≠ 0

variable {r : Response J}

theorem pointed_hit (R : ℝ) (a : X 2) (k : Tests J → Kick J) (θ : ℝ) :
    Pointed (fun c => hit R a (k c) θ) :=
  ⟨fun _ => hit_zero .., fun _ => hit_diff _ _ _ _⟩

theorem Fresh.hit' (h : Fresh want r) {R : ℝ} (nz : R ≠ 0) (a : X 2)
    (k : Tests J → Kick J) (θ : ℝ) :
    Fresh want (fun c => hit R a (k c) θ ∘ r c) := by
  let p := (pointed_hit R a k θ).comp h.pointed
  refine ⟨p, fun c w hw => ?_⟩
  have eq : (fun w => ((hit R a (k c) θ ∘ r c) w).1) = fun w => (r c w).1 := by
    funext w
    rw [Function.comp_apply, hit_formula nz]
  have e := congrArg (fun f => fderiv ℝ f 0 w) eq
  rw [fderiv.fst (p.2 c 0), fderiv.fst (h.pointed.2 c 0)] at e
  exact fun hz => h.ne c w hw (e.symm.trans hz)

theorem pointed_op (T : Op) : Pointed (fun _ : Tests J => ⇑T) :=
  ⟨fun _ => map_zero _, fun _ => T.differentiable⟩

theorem fresh_op (T : Op) (p : Pointed r)
    (hw : ∀ c w, want c w → (T (fderiv ℝ (r c) 0 w)).1 ≠ 0) :
    Fresh want (fun c => T ∘ r c) := by
  refine ⟨(pointed_op T).comp p, fun c w h => ?_⟩
  rw [fderiv_comp _ T.differentiableAt (p.2 c _), T.fderiv]
  exact hw c w h

theorem Fresh.ordinary (h : Fresh want r) (g : Ground G D span) (τ : ℝ)
    {e : Endpt} (he : e.Raw G) :
    Fresh want (fun c => e.ofPhysical G τ ∘ r c) := by
  apply fresh_op _ h.pointed
  intro c w hw hz
  let u := fderiv ℝ (r c) 0 w
  have id : e.toPhysical G τ (e.ofPhysical G τ u) = u :=
    ((he.pointing g.flowing).weigh τ).valid.to_from ..
  apply h.ne c w hw
  change u.1 = 0
  rw [← id, Endpt.toPhysical, toJac, liftIn_apply]
  change (e.ofPhysical G τ u).1 = 0 at hz
  rw [hz, mv_zero]

/-- Rendering a stroke into a concrete leg, assuming safety at
the start and throughout the flight, and the steering relation. -/
theorem Stroke.render (h : Stroke g s t z F H a b)
    (hr : Fresh want r)
    (k : Tests J → Kick J) (hk : Differentiable ℝ k)
    (hm : ∀ u ∈ Ioc s t, Fresh want (fun c =>
      move G τ s u z H ∘ hit (Real.exp (s-τ)) a (k c) 1 ∘ r c))
    {v v' : Shifts}
    (hv : ∀ p, ∃ q, fly G s t z ((v p).1, q) = v' p) :
    Walk g τ want ⟨h.left, r, v⟩
      ⟨h.right, (fun c => move G τ s t z H ∘ hit (Real.exp (s-τ)) a (k c) 1 ∘ r c), v'⟩ := by
  refine .single ⟨(s, b), k, {
    meet := h.meet
    ordered := ⟨le_rfl, h.le⟩
    good := h.decode.1
    safe := h.safe _
    steer := ⟨_, h.deriv, hv⟩
    diff := hk
    pass := ?_
    clear := ?_ }⟩
  · intro c w
    change (h.cast.leg G (k c)).ap G J t 1 (h.left.ofPhysical G τ (r c w)) = _
    rw [h.aperture, h.midpose_one, h.mid_one]
    rfl
  · intro c w hw u θ stage
    let A := arrival G s u (h.midpose θ) (h.mid θ)
    let R : Response J := fun d =>
      move G τ s u (h.midpose θ) (h.mid θ) ∘ hit (Real.exp (s-τ)) a (k d) θ ∘ r d
    have fresh : Fresh want R := by
      unfold R
      rcases (show s ≤ u from stage.1.1).eq_or_lt with rfl | lt
      · rw [move_same (h.mid_point _)]
        exact hr.hit' (Real.exp_ne_zero _) a k θ
      · rw [stage.2.2.2 lt, h.midpose_one, h.mid_one]
        exact hm u ⟨lt, stage.1.2⟩
    have e :
        (h.cast.leg G (k c)).ap G J u θ ∘ (fun w => h.left.ofPhysical G τ (r c w)) =
        A.ofPhysical G τ ∘ R c :=
      funext fun _ => h.aperture ..
    change (fderiv ℝ ((h.cast.leg G (k c)).ap G J u θ ∘
      (fun w => h.left.ofPhysical G τ (r c w))) 0 w).1 ≠ 0
    rw [e]
    exact (fresh.ordinary g τ (arrival_raw g (h.mid_point θ) u)).ne c w hw

/-! ## Zero-time bends -/

variable {x : X 4} {hx : x ∈ D.region} {v v' : Shifts}

theorem bend_here (fine : (g.junction hx).Fine F)
    (step : (g.junction hx).Step F a b)
    (hr : Fresh want r)
    (k : Tests J → Kick J) (hk : Differentiable ℝ k)
    (hv : ∀ p, (v p).1 = (v' p).1) :
    Walk g τ want ⟨mint G x F, r, v⟩
      ⟨mint G x (F.mm (bend a b)),
       fun c => hit (Real.exp (x 0-τ)) a (k c) 1 ∘ r c, v'⟩ := by
  let H := F.mm (bend a b)
  obtain ⟨s, z, rfl, eq⟩ : ∃ (s : ℝ) (z : Pose), x = Ray.event s z ∧ nose (G x) H = z.2 :=
    ⟨x 0, (X.tail x, nose (G x) H), (X.cons_tail _).symm, rfl⟩
  have hf := step.fine fine
  have h : Stroke g s s z F H a b := {
    hx := hx
    fine := fine
    step := step
    post := rfl
    point := ⟨hf.toEquipped, g.flowing.temporal _, eq⟩
    le := le_rfl
    short := by rw [sub_self]; exact g.pos
    path := by
      intro u hu
      obtain rfl := hu.1.antisymm hu.2
      rw [Ray.flow_self]
      exact ⟨hx, by rw [← eq]; exact hf.mem⟩ }
  have steer : ∀ p, ∃ q, fly G s s z ((v p).1, q) = v' p :=
    fun p => ⟨(v' p).2, by rw [fly_self, hv]⟩
  have e := h.render (τ := τ) hr k hk (fun _ hu => (hu.1.not_ge hu.2).elim) steer
  rw [move_same h.point, Stroke.right, Stroke.arrival, Ray.flow_self, carry_self] at e
  exact e

/-- We can freely change frame (and momentum shifts) at an event,
with no effect on physical aperture response at all. -/
theorem reset (f : (g.junction hx).Fine F) (h : (g.junction hx).Fine H)
    (hr : Fresh want r)
    (hv : ∀ p, (v p).1 = (v' p).1) :
    Walk g τ want ⟨mint G x F, r, v⟩ ⟨mint G x H, r, v'⟩ := by
  have reach := f.reaches h
  clear h
  induction reach generalizing v' with
  | step step =>
    have e := bend_here (τ := τ) f step hr (fun _ => 0) (differentiable_const _) hv
    rw [hit_passive (Real.exp_ne_zero _)] at e
    exact e
  | trans first _ ih ik =>
    exact (ih f (v' := v) (fun _ => rfl)).trans (ik (first.fine f) hv)

theorem models_hit (g : Ground G D span) (τ : ℝ)
    (hx : x ∈ D.region) (a : X 2)
    (k : Tests J → Kick J) (hk : Differentiable ℝ k) :
    Models g τ x x (fun c => hit (Real.exp (x 0-τ)) a (k c) 1)
      (fun _ w => w.1 ≠ 0) Eq := by
  refine ⟨hx, hx, pointed_hit _ a k 1, ?_⟩
  obtain ⟨F, b, f, step⟩ := (g.junction hx).custom_step a
  intro _ _ r v v' want h₁ h₂ p hv hw
  have hr : Fresh want r := ⟨p, hw⟩
  exact (reset h₁ f hr (v' := v) (fun _ => rfl)).trans
    ((bend_here f step hr k hk hv).trans
      (reset (step.fine f) h₂ (hr.hit' (Real.exp_ne_zero _) a k 1) (fun _ => rfl)))

/-! ## The lenses -/

def pole (R α : ℝ) : X 2 := ![-(R * α), 0]

theorem coordinate_pole (R α : ℝ) (x : X 3) :
    scrC ((lensBase R (pole R α)).mv x) = R * coordinate α x := by
  let L := lensBase R (pole R α)
  change (⟨(L.mv x) 0, (L.mv x) 1⟩ : ℂ) = _
  unfold L
  apply Complex.ext <;> simp [coordinate] <;>
    entries (defs := [lensBase, pole])

theorem injection_pole (R α : ℝ) (z : ℂ) :
    (lensBase R (pole R α)).tp.mv (injectBar z) =
      fun i => (↑R * z * line α i).re := by
  change (lensBase R (pole R α)).tp.mv ![z.re, -z.im, 0] = _
  funext i
  fin_cases i <;> simp [line] <;>
    entries (defs := [lensBase, pole])

theorem realize_lens (α : ℝ) {R : ℝ} (nz : R ≠ 0)
    {j : ℕ} (pos : 1 ≤ j) (bound : j ≤ J)
    {c : Tests J → ℂ} (smooth : ∀ a, CAt ⊤ c a) :
    ∃ k : Tests J → Kick J, Differentiable ℝ k ∧
      (fun a => hit R (pole R α) (k a) 1) = lensMap α j c := by
  let n : Fin J := ⟨j-1, by omega⟩
  have e : n.val+1 = j := Nat.sub_add_cancel pos
  refine ⟨fun a i => if i = n then c a / (R : ℂ)^(j+1) else 0, ?_, ?_⟩
  · apply differentiable_pi.mpr
    intro i
    by_cases h : i = n
    · simp only [ite_eq_left h, div_eq_mul_inv]
      exact fun a => ((smooth a).differentiableAt (by simp)).mul_const _
    · simp only [ite_eq_right h]
      exact differentiable_const _
  · funext a w
    have key (z : ℂ) :
        (R : ℂ) * (c a / ↑R^(j+1) * (↑R * z)^j) = c a * z^j := by
      have ne : (R : ℂ) ≠ 0 := by exact_mod_cast nz
      rw [mul_pow, pow_succ]
      field_simp
    rw [hit_formula nz, one_smul, force, injection_pole, coordinate_pole]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e, key]
    rfl

/-! ## Flights -/

theorem point_fine (g : Ground G D span)
    (p : Pointing G s z F) (hz : Admitted D s z) :
    (g.junction hz.1).Fine F := by
  refine ⟨p.toEquipped, ?_⟩
  change nose (G (Ray.event s z)) F ∈ _
  rw [p.nose]
  exact hz.2

theorem Stroke.models (h : Stroke g s t z F H a b) (τ : ℝ) :
    Models (J := J) g τ (Ray.event s z) (Ray.event t (Ray.flow G 0 s t z))
      (fun _ => ⇑(move G τ s t z H))
      (fun _ w => ∀ u ∈ Icc s t, (move G τ s u z H w).1 ≠ 0)
      (steers G s t z) := by
  have adm := h.path t (right_mem_Icc.mpr h.le)
  have hf := point_fine g (h.point.carry g.flowing t) adm
  refine ⟨h.hx, adm.1, pointed_op _, ?_⟩
  intro _ _ r v v' want h₁ h₂ p hv hw
  have fresh (u) (hu : u ∈ Icc s t) :
      Fresh want (fun c => move G τ s u z H ∘ r c) :=
    fresh_op _ p fun c w e => hw c w e u hu
  have hr : Fresh want r := by
    have fs := fresh s (left_mem_Icc.mpr h.le)
    rw [move_same h.point] at fs
    exact fs
  choose q hq using hv
  let m : Shifts := fun i => fly G s t z ((v i).1, q i)
  have e := h.render (τ := τ) (v := v) (v' := m) hr (fun _ => 0) (differentiable_const _)
  rw [hit_passive (Real.exp_ne_zero _)] at e
  exact (reset h₁ h.fine hr (v' := v) (fun _ => rfl)).trans
    ((e (fun u hu => fresh u ⟨hu.1.le, hu.2⟩) (fun i => ⟨q i, rfl⟩)).trans
      (reset hf h₂ (fresh t (right_mem_Icc.mpr h.le)) hq))

theorem models_flight (g : Ground G D span)
    (h : Flight (physical G τ) D span s t z F) :
    Models (J := J) g τ (Ray.event s z) (Ray.event t (Ray.flow (physical G τ) 0 s t z))
      (fun _ => ⇑(drift (physical G τ) s t z F))
      (fun _ w => ∀ u ∈ Icc s t, (drift (physical G τ) s u z F w).1 ≠ 0)
      (steers (physical G τ) s t z) := by
  have nz : z.2 ≠ 0 :=
    fun hz => g.district.corridor.ne _ h.start.1 (hz ▸ h.start.2)
  have p : Pointing (physical G τ) s z F :=
    Aimed.of_vel ((g.flowing.phys τ).temporal _) h.frame h.det nz h.velocity
  let H := F.mm (weight (Real.exp (τ-s)))
  have hh : Pointing G s z H := p.unweigh
  have eq : weighted τ s H = F := by
    unfold weighted H
    rw [mm_assoc, weight_exp, sub_add_sub_cancel, sub_self, Real.exp_zero, weight_one, mm_one]
  have f := point_fine g hh h.start
  obtain ⟨a, b, step⟩ := f.step
  have l : Stroke g s t z (H.mm (bend a b)) H a (-b) := {
    hx := h.start.1
    fine := step.fine f
    step := step.reverse
    post := by rw [mm_assoc, ← bend_add, add_neg_cancel, bend_zero, mm_one]
    point := hh
    le := h.ordered
    short := h.short
    path := fun u hu => by rw [← physical_flow G τ]; exact h.path u hu }
  unfold steers fly
  rw [physical_flow, ← eq]
  exact l.models τ

/-! ## Conclusion -/

theorem models (g : Ground G D span) {x y} {f : Response J} {safe can}
    (h : Play (physical G τ) D span x y f safe can) :
    Models g τ x y f safe can := by
  induction h with
  | @lens x hx α _ pos bound _ smooth =>
    obtain ⟨k, hk, eq⟩ := realize_lens α (Real.exp_ne_zero (x 0 - τ)) pos bound smooth
    rw [← eq]
    exact models_hit g τ hx _ k hk
  | flight h => exact models_flight g h
  | thenPlay _ _ i j => exact i.thenPlay j
  | restrict _ h h' i =>
    refine ⟨i.left, i.right, i.pointed, ?_⟩
    intro _ _ _ _ _ _ h₁ h₂ p v w
    exact i.walk h₁ h₂ p (fun p => h' _ _ (v p)) (fun a y e => h a _ (w a y e))

end CastGraph

open CastGraph

-- end internal

/-- Realize a fully steerable play in cell parameters, tracking the
aperture response and safety on the horizontal sheet in label coordinates. -/
public theorem Play.task {G : Met} {D : District} {span τ : ℝ} {t : Task} {J : ℕ}
    {f : Response J} {safe : Tests J → Pose → Prop}
    (h : Play (physical G τ) D span t.1.1.event t.1.2.event f safe (fun _ _ => True))
    (g : Ground G D span) (s : SimpleTask G D t) :
    ∃ (n : ℕ) (b : Block n) (k : Tests J → Kicks J n),
      0 < n ∧ b.Exact D G span ∧ b.left = t.1.1 ∧ b.right = t.1.2 ∧
      Function.Surjective (fderiv ℝ (b.mold.gaps G) b.motions) ∧
      Differentiable ℝ k ∧
      ∀ a y, b.response G (k a) t.2 (horizontal y) = taskProbe G τ t f (a, y) ∧
        (safe a (t.1.1.changeIn G τ (horizontal y)) →
          b.Safe G (k a) (b.left.enter G (horizontal y))) := /-impl-/ by
  let T := t.1.1.toPhysical G τ
  let want : Wanted J := fun a w => safe a (T w)
  have walk : Walk g τ want
      ⟨t.1.1, fun _ => ⇑T, 0⟩ ⟨t.1.2, fun a => f a ∘ T, id⟩ := by
    have q := (models g h).walk (want := want) (v := 0) (v' := id)
      (s.left.fine g) (s.right.fine g) (pointed_op T) (fun _ => trivial)
      (fun a w hw => by simpa only [T.fderiv] using hw)
    rw [s.left.mint, s.right.mint] at q
    exact q
  obtain ⟨n, b, k, hn, hb, L, R, rank, diff, M⟩ :=
    read_walk walk (s.left.good g.flowing) (s.right.good g.flowing)
      (fun _ _ => ((s.left.pointing g.flowing).weigh τ).valid.from_to ..) rfl rfl
  refine ⟨n, b, k, hn, hb, L, R, rank, diff, fun a y => ?_⟩
  constructor
  · rw [Block.response, L, R, (M ..).1, Endpt.enter, Endpt.exit,
      s.left.frame g.flowing, s.right.frame g.flowing]
    rfl
  · rw [L, Endpt.enter, s.left.frame g.flowing]
    exact (M ..).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
