module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth.Runs
import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops
import OAI.MathematicalPhysics.NewtonianGravity.Two.Pass
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compiling roads to sender and receiver

The compiler wires disks from either test annulus to the corresponding
machine port at the current depth. Following child-to-parent
links back to the outermost root stretches these disks in momentum
directions, while compressing away the initial offset in position.
At the root we hit a target test of prescribed size, since we include
at least one link. This works even at unbounded depth with just
**fixed** C¹ constraints on each link's error. Indeed we straighten
the momentum projection exactly at every step and keep the remaining
position error uniformly bounded.

First we prove the geometric part: if the initial branch and each link
have realizations of prescribed accuracy (see `Leg`), disks in the two
test annuli access token targets via roads. Each step in this argument
is planar; we carry along the corresponding token spaces to certify
access.

Next we build the compiler request, adding two special branches.
The initial branch legs are furnished by the routes; remaining legs
by the reproducing machine link estimates.

See `highway` and the interface in `D.Depth.Runs`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth.Road

open Symp Metric Set Filter Function
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
open Renewal Force

abbrev E := Rn 2

section Geometry

/-- Position offset. -/
def offset : E := Pi.single 0 (1/2)

/-- Region of the annulus used. -/
def zone (b : Bool) : Set Plane := closedBall (annulusCenter b) (1/3)

/-- Turn from annulus disk to momentum graph at port, nominal model. -/
def elbow (b : Bool) (z : Plane) : Plane :=
  (offset - z.2, z.1 - (annulusCenter b).1)

/-- A leg of the journey in two coordinate frames. `b = false` always
means send (forward), `b = true` receive (backward). -/
def Leg (t : Token) (b : Bool) (X Y : Plane → PC 3)
    (S : Set Plane) (model : Plane → Plane) : Prop :=
  ∃ (f : Plane → Plane) (n : ℕ), ∀ z ∈ S,
    ContDiffAt ℝ 2 f z ∧ CBound 1 (f - model) z (1/1024) ∧
    (t.slice .space).Carries b n (X z) (Y (f z))

theorem offset_norm : ‖offset‖ = 1/2 := by
  rw [offset, Pi.norm_single, Real.norm_of_nonneg (by positivity)]

/-! ## Graph straightening -/

structure Immersion (f : E → E) (x : E) : Prop where
  reg : ContDiffAt ℝ 2 f x
  rank : Injective (fderiv ℝ f x)

theorem Immersion.comp {f g : E → E} {x} (hg : Immersion g (f x)) (hf : Immersion f x) :
    Immersion (g ∘ f) x where
  reg := hg.reg.comp x hf.reg
  rank := by
    rw [fderiv_comp x (hg.reg.differentiableAt (by decide))
      (hf.reg.differentiableAt (by decide))]
    exact hg.rank.comp hf.rank

/-- The disk domain maintained after each leg. -/
def core : Set E := closedBall 0 (1/8)

/-- Slightly wider disk, used before straightening. -/
def skirt : Set E := closedBall 0 (1/5)

structure Graph (a : E) (g : E → E) : Prop where
  reg : ∀ x ∈ core, ContDiffAt ℝ 2 g x
  near : ∀ x ∈ core, CBound 1 (fun y => g y - a) x (1/128)

lemma core_bound {x} (h : x ∈ core) : ‖x‖ ≤ 1/8 :=
  mem_closedBall_zero_iff.mp h

lemma skirt_bound {x} (h : x ∈ skirt) : ‖x‖ ≤ 1/5 :=
  mem_closedBall_zero_iff.mp h

lemma cb_id {x : E} (h : ‖x‖ ≤ 1) : CBound 1 id x 1 :=
  CBound.id.mono (max_le le_rfl h)

/-- Momentum reparametrization, by a small implicit correction. -/
theorem reparam {p : E → E} (reg : ∀ y ∈ skirt, ContDiffAt ℝ 2 p y)
    (near : ∀ y ∈ skirt, CBound 1 (fun z => p z - z) y (1/256)) :
    ∃ ρ, ∀ x ∈ core, ρ x ∈ skirt ∧ Immersion ρ x ∧ p (ρ x) = x ∧ CBound 1 ρ x 2 := by
  let sum (z : E × E) := z.1 + z.2
  let err y := -(p y - y)
  let B : Set E := closedBall 0 (1/32)
  -- Want `corr x = err (x + corr x)`.
  let corr := U.fixed B (err ∘ sum)
  let ρ x := x + corr x
  refine ⟨ρ, fun x hx => ?_⟩
  have lands (y) (hy : y ∈ B) : sum (x, y) ∈ skirt :=
    mem_closedBall_zero_iff.mpr <| (norm_add_le ..).trans
      ((add_le_add (core_bound hx) (mem_closedBall_zero_iff.mp hy)).trans (by est))
  have step (y) (hy : y ∈ B) :
      (err ∘ sum) (x, y) ∈ interior B ∧
      ContDiffAt ℝ 2 (err ∘ sum) (x, y) ∧ ‖fderiv ℝ (err ∘ sum) (x, y)‖ ≤ 1/32 := by
    have hreg := ((reg _ (lands y hy)).sub contDiffAt_id).neg
    have he : CBound 1 err (sum (x, y)) (1/256) := (near _ (lands y hy)).neg
    refine ⟨ball_subset_interior_closedBall <|
        mem_ball_zero_iff.mpr (he.norm_le.trans_lt (by est)),
      hreg.comp _ (contDiffAt_fst.add contDiffAt_snd), ?_⟩
    have hi := U.DOne.id (x, y)
    have hs : U.DOne sum (x, y) (1+1) := hi.fst.add hi.snd
    exact ((U.DOne.of he).comp hs).bound.trans (by est)
  obtain ⟨hc, cd, bound, eqn⟩ := U.fixed_contraction (by decide)
    (isCompact_closedBall ..) ⟨0, mem_closedBall_self (by positivity)⟩
    (convex_closedBall ..) (by est) step
  have hits : p ∘ ρ =ᶠ[𝓝 x] id := by
    refine eqn.mono fun z hz => ?_
    change -(p (z + corr z) - (z + corr z)) = corr z at hz
    change p (z + corr z) = z
    vector [hz]
  have regρ : ContDiffAt ℝ 2 ρ x := contDiffAt_id.add cd
  have hρ : ρ x ∈ skirt := lands _ hc
  refine ⟨hρ, ⟨regρ, ?_⟩, hits.self_of_nhds, ?_⟩
  · have hi : Injective ((fderiv ℝ p (ρ x)).comp (fderiv ℝ ρ x)) := by
      rw [← fderiv_comp x ((reg _ hρ).differentiableAt (by decide))
        (regρ.differentiableAt (by decide)), hits.fderiv_eq, fderiv_id]
      exact injective_id
    exact Injective.of_comp (f := fderiv ℝ p (ρ x)) hi
  · have hcorr : CBound 1 corr x (1/32) := cBound_one (cd.of_le (by decide))
      (mem_closedBall_zero_iff.mp hc) bound
    have hi := cb_id ((core_bound hx).trans (by est))
    exact (hi.add hcorr).mono (by est)

variable {a : E}

/-- Trim and straighten a disk roughly parameterized by its momentum.
A new position graph and a regular change of parameters. -/
theorem straighten {H : E → Plane}
    (reg : ∀ x ∈ skirt, ContDiffAt ℝ 2 H x)
    (near : ∀ x ∈ skirt, CBound 1 (fun y => H y - (a, y)) x (1/256)) :
    ∃ g, Graph a g ∧ ∃ ρ, ∀ x ∈ core,
      ρ x ∈ skirt ∧ Immersion ρ x ∧ H (ρ x) = (g x, x) := by
  obtain ⟨ρ, h⟩ := reparam (p := fun z => (H z).2)
    (fun x hx => (reg x hx).snd) (fun x hx => (near x hx).snd)
  refine ⟨fun x => (H (ρ x)).1, ⟨?_, ?_⟩, ρ, ?_⟩
  · intro x hx
    obtain ⟨hρ, hi, _⟩ := h x hx
    exact ((reg _ hρ).comp x hi.reg).fst
  · intro x hx
    obtain ⟨hρ, _, _, hb⟩ := h x hx
    exact ((near _ hρ).fst.comp hb).mono (by norm_num)
  · intro x hx
    obtain ⟨hρ, hi, he, _⟩ := h x hx
    exact ⟨hρ, hi, Prod.ext rfl he⟩

/-! ## Traveling with disks -/

/-- Arrived at a position graph. -/
def Reaches (t : Token) (b : Bool) (start : E → PC 3)
    (Y : Plane → PC 3) (a : E) : Prop :=
  ∃ g, Graph a g ∧ ∃ (k : E → E) (n : ℕ), ∀ x ∈ core,
    k x ∈ ball 0 (1/4) ∧ Immersion k x ∧
    (t.slice .space).Carries b n (start (k x)) (Y (g x, x))

/-- A disk correctly positioned for the nominal model of one leg. -/
structure Enters (F : E → Plane) (S : Set Plane) (model : Plane → Plane) (a : E) :
    Prop where
  lands : MapsTo F skirt S
  reg : ∀ x ∈ skirt, ContDiffAt ℝ 2 F x
  bound : ∀ x ∈ skirt, CBound 1 (fun y => F y - F x) x 2
  aim : ∀ x ∈ skirt, CBound 1 (fun y => model (F y) - (a, y)) x (1/512)

variable {t : Token} {b : Bool} {X Y : Plane → PC 3} {start : E → PC 3}

/-- Basic travel rule. The last hypothesis lets us either start the
journey here or concatenate. -/
theorem Leg.travel {S model} (leg : Leg t b X Y S model)
    {F} (ent : Enters F S model a)
    (prefixing : ∀ n, ∃ (k : E → E) (m : ℕ), ∀ x ∈ skirt,
      k x ∈ ball 0 (1/4) ∧ Immersion k x ∧
      ∀ y, (t.slice .space).Carries b n (X (F x)) y →
        (t.slice .space).Carries b m (start (k x)) y) :
    Reaches t b start Y a := by
  obtain ⟨f, n, hf⟩ := leg
  have reg x (hx : x ∈ skirt) : ContDiffAt ℝ 2 (f ∘ F) x :=
    (hf _ (ent.lands hx)).1.comp _ (ent.reg _ hx)
  have near x (hx : x ∈ skirt) :
      CBound 1 (fun y => f (F y) - (a, y)) x (1/256) := by
    have err := (hf _ (ent.lands hx)).2.1.comp' (ent.bound x hx)
    exact ((err.add (ent.aim x hx)).congr
      (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)).mono (by norm_num)
  obtain ⟨g, hg, ρ, hρ⟩ := straighten reg near
  obtain ⟨k, m, hk⟩ := prefixing n
  refine ⟨g, hg, k ∘ ρ, m, fun x hx => ?_⟩
  obtain ⟨hρ, hi, he⟩ := hρ x hx
  obtain ⟨hk, hi', hpre⟩ := hk _ hρ
  rw [← he]
  exact ⟨hk, hi'.comp hi, hpre _ (hf _ (ent.lands hρ)).2.2⟩

/-! ## First leg from annulus to port -/

lemma enters_elbow {F : E → Plane}
    (reg : ∀ x ∈ skirt, ContDiffAt ℝ 2 F x)
    (near : ∀ x ∈ skirt,
      CBound 1 (fun y => F y - (annulusCenter b + (y, 0))) x (1/512)) :
    Enters F (zone b) (elbow b) offset where
  reg := reg
  lands x hx := by
    rw [zone, mem_closedBall, dist_eq_norm]
    have he : ‖F x - annulusCenter b‖ ≤
        ‖F x - (annulusCenter b + (x, 0))‖ + ‖(x, (0 : E))‖ :=
      (congrArg norm (show F x - annulusCenter b =
        F x - (annulusCenter b + (x, 0)) + (x, 0) by vector)).trans_le (norm_add_le ..)
    apply he.trans
    have hx' : ‖(x, (0 : E))‖ ≤ 1/5 :=
      max_le (skirt_bound hx) (by rw [norm_zero]; est)
    exact (add_le_add (near x hx).norm_le hx').trans (by est)
  bound x hx := by
    have hi : CBound 1 (fun y : E => (y, (0 : E))) x 1 :=
      ((cb_id ((skirt_bound hx).trans (by est))).prodMk CBound.zero).mono (by est)
    refine (((near x hx).add hi).mono (by est : (1 : ℝ)/512 + 1 ≤ 2)).sub_center.congr
      (Eventually.of_forall fun y => ?_)
    dsimp only
    vector
  aim x hx := by
    have h := near x hx
    refine ((h.snd.neg.prodMk h.fst).mono (max_le le_rfl le_rfl)).congr
      (Eventually.of_forall fun y => ?_)
    dsimp only [elbow, annulusCenter, pos]
    vector

variable {σ mark : ℝ} {d : E → Plane}

lemma put_eq (σ mark : ℝ) :
    (rootFrame σ mark).put =
      fun z => (z.1, Pi.single 1 mark + σ^2 • z.2) := by
  funext z
  apply Prod.ext
  · change 0 + 1 * z.1 = z.1
    rw [zero_add, one_mul]
  · rfl

lemma skirt_sub : skirt ⊆ ball 0 (1/4) :=
  closedBall_subset_ball (by est)

theorem Leg.first (leg : Leg t b X Y (zone b) (elbow b))
    (hσ : 0 < σ) (hσ' : σ ≤ 1/8192) (hmark : |mark| ≤ 2 * σ)
    (hd : AnnulusDisk b d) :
    Reaches t b (X ∘ (rootFrame σ mark).put ∘ d) Y offset := by
  refine leg.travel (F := (rootFrame σ mark).put ∘ d) ?_ (fun n => ?_)
  · rw [put_eq]
    refine enters_elbow (fun x hx => ?_) (fun x hx => ?_)
    · have h := hd.regular _ (ball_subset_closedBall (skirt_sub hx))
      exact h.fst.prodMk (contDiffAt_const.add (h.snd.const_smul _))
    · have h := hd.approx _ (ball_subset_closedBall (skirt_sub hx))
      have hmark' := (CBound.const (Pi.single 1 mark : E)).add (h.snd.const_smul (σ^2))
      refine ((h.fst.prodMk hmark').congr (Eventually.of_forall fun y => ?_)).mono ?_
      · dsimp only [comp_apply, annulusCenter, pos]
        vector
      · rw [Pi.norm_single, Real.norm_eq_abs]
        est [hσ, hσ', hmark]
  · refine ⟨id, n, fun x hx => ⟨skirt_sub hx, ⟨contDiffAt_id, ?_⟩, fun _ h => h⟩⟩
    rw [fderiv_id]; exact injective_id

/-! ## Following links -/

variable {q : Request 2} {M : ℝ}

theorem Reaches.next (arrived : Reaches t b start X a) (ha : ‖a‖ ≤ 1/2)
    (hr : q.radius = 1) (hM : 16 ≤ M)
    (leg : Leg t b X Y (q.band M) (linkModel M)) :
    Reaches t b start Y 0 := by
  obtain ⟨g, hg, k, n, hk⟩ := arrived
  -- Pre-contract the disk by 1/M parametrically.
  let u : E → E := fun y => M⁻¹ • y
  have hp : 0 < M := by est [hM]
  have hu (x) : Immersion u x := by
    refine ⟨contDiffAt_id.const_smul _, ?_⟩
    change Injective (fderiv ℝ (M⁻¹ • id) x)
    rw [fderiv_const_smul differentiableAt_id, fderiv_id]
    exact smul_right_injective E (inv_ne_zero hp.ne')
  have hu' (x) (hx : x ∈ skirt) : CBound 1 u x M⁻¹ :=
    ((cb_id ((skirt_bound hx).trans (by est))).const_smul M⁻¹).mono (by est [hp])
  have hi : M⁻¹ ≤ 1/8 := by est [hM]
  have maps : MapsTo u skirt core :=
    fun x hx => mem_closedBall_zero_iff.mpr ((hu' x hx).norm_le.trans hi)
  have pos (x) (hx : x ∈ skirt) : CBound 1 (g ∘ u) x 1 := by
    have hnear := hg.near _ (maps hx)
    have hub := (hu' x hx).mono (hi.trans (by est : (1 : ℝ)/8 ≤ 1))
    exact (((hnear.comp hub).add (CBound.const a)).congr
      (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)).mono
      (by rw [Nat.factorial_one]; est [ha])
  refine leg.travel (F := fun y => (g (u y), u y)) ⟨?_, ?_, ?_, ?_⟩ (fun m => ?_)
  · intro x hx
    exact ⟨hr.symm ▸ (pos x hx).norm_le,
      (hu' x hx).norm_le.trans (by rw [hr, one_div])⟩
  · intro x hx
    exact ((hg.reg _ (maps hx)).comp _ (hu x).reg).prodMk (hu x).reg
  · intro x hx
    exact ((pos x hx).prodMk (hu' x hx)).sub_center.mono (by est [hi])
  · intro x hx
    -- Momentum is restored exactly in the link model.
    have zero : CBound 1 (fun _ => (0 : E)) x 0 := CBound.zero
    refine ((((pos x hx).const_smul (M⁻¹ ^ 3)).prodMk zero).congr
      (Eventually.of_forall fun y => ?_)).mono (by est [hM])
    rw [linkModel_apply hp.ne']
    dsimp only [u, comp_apply]
    vector [hp]
  · refine ⟨k ∘ u, n + m, fun x hx => ?_⟩
    obtain ⟨hb, hi, hc⟩ := hk _ (maps hx)
    exact ⟨hb, hi.comp (hu x), fun _ => hc.trans⟩

theorem backtrack (hr : q.radius = 1) (hM : 16 ≤ M)
    (port : ℕ → Plane → PC 3)
    (leg : ∀ j, Leg t b (port (j+1)) (port j) (q.band M) (linkModel M))
    (i : ℕ) (hi : 0 < i)
    (arrived : Reaches t b start (port i) offset) :
    Reaches t b start (port 0) 0 := by
  have aux (j) (h : Reaches t b start (port j) 0) :
      Reaches t b start (port 0) 0 := by
    induction j with
    | zero => exact h
    | succ j ih => exact ih (h.next (by rw [norm_zero]; est) hr hM (leg j))
  obtain _ | j := i
  · exact (Nat.lt_irrefl _ hi).elim
  · exact aux j (arrived.next offset_norm.le hr hM (leg j))

/-! ## Transfer to token test -/

/-- The final centered graph at root fits in the soft model box
and is accurate enough. -/
lemma final_graph {J : Job} (hδ : J.model.δ = width)
    {g} (hg : Graph 0 g) :
    let e x := (g x, x)
    Aimed J.model.δ (J.model.δ / 4) e ∧
    ∀ x ∈ ball 0 J.model.δ, x ∈ core ∧ e x ∈ J.model.box ∧ ContDiffAt ℝ 2 e x := by
  have in_core : closedBall 0 J.model.δ ⊆ core :=
    closedBall_subset_closedBall (by rw [hδ, width]; est)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hz : CBound 1 (fun _ => (0 : E)) x 0 := CBound.zero
    refine (((hg.near x (in_core hx)).prodMk hz).mono ?_).congr ?_
    · rw [hδ, width]; est
    · exact Eventually.of_forall fun y => Prod.ext rfl (sub_self y)
  · have hxc := in_core (ball_subset_closedBall hx)
    refine ⟨hxc, mem_closedBall_zero_iff.mpr (max_le ?_ ?_),
      (hg.reg _ hxc).prodMk contDiffAt_id⟩
    · have hb : ‖g x - 0‖ ≤ 1/128 := (hg.near _ hxc).norm_le
      rw [sub_zero] at hb
      exact hb.trans (by rw [hδ, width]; est)
    · exact (mem_ball_zero_iff.mp hx).le.trans (by rw [hδ, width]; est)

/-- The geometric part of `OnRoads`. -/
theorem roads {J : Job} {w : Return} {R K θ} {i : ℕ} {C : PC 3 → PC 3}
    (hJ : J.Ok) (hw : w.Valid J R K θ)
    (hr : q.radius = 1) (hM : 16 ≤ M) (hi : 0 < i)
    (hσ : 0 < σ) (hσ' : σ ≤ 1/8192) (hmark : |mark| ≤ 2 * σ)
    (port : Bool → ℕ → Plane → PC 3)
    (hC : ∀ z, C (pcUp z) = X ((rootFrame σ mark).put z))
    (hδ : J.model.δ = width)
    (hport : ∀ b, port b 0 = w.coords ∘ pcUp ∘ J.model.target b)
    (first : ∀ b, Leg w.token b X (port b i) (zone b) (elbow b))
    (links : ∀ b j, Leg w.token b (port b (j+1)) (port b j) (q.band M) (linkModel M)) :
    Roads w.token C := by
  intro b d hd

  -- Travel to root.
  have arrived := backtrack hr hM (port b) (links b) i hi
    ((first b).first hσ hσ' hmark hd)
  obtain ⟨g, hg, k, n, hk⟩ := arrived

  -- Pass the token test.
  let e x := (g x, x)
  obtain ⟨aimed, he⟩ := final_graph hδ hg
  obtain ⟨e', htest, he'⟩ := hw.transfer b e aimed
  refine ⟨e', htest, k, n, fun x hx => ?_⟩
  rw [hw.δ_eq] at hx
  obtain ⟨hx', hy, cd⟩ := he x hx
  obtain ⟨hk, hi, carries⟩ := hk x hx'
  refine ⟨hk, hi.reg, hi.rank, ?_, ?_⟩
  · -- Still C² in actual planar coordinates.
    obtain ⟨_, _, hc⟩ := hw.chart.chart
    have ht := (hJ.valid.smooth b).self_of_nhdsSet (e x) hy
    exact ((contDiffAt_planar (hc.analytic.contDiffAt.of_le le_top)).comp _
      ((ht.of_le (by decide)).comp _ cd)).congr_of_eventuallyEq
      (he'.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  · have heq : pcUp (w.token.target b (e' x)) = port b 0 (e x) := by
      rw [hport]
      exact (congrArg pcUp (he' hx)).trans (up_planar (hw.chart.refl _).symm)
    rw [heq, hC]
    exact carries

end Geometry

/-! ## Installing the two extra branches -/

/-- In either direction the branch word is written starting at
the send/receive port. Its inverse implements `elbow`. -/
def branch (b : Bool) : SyncBranch 2 where
  dom := closedBall (offset, 0) (1/3)
  word := Word.turnAll (fun _ => 1) ++ Word.translate ((annulusCenter b).1, offset)

lemma branch_valid (b) : (branch b).Valid := by
  refine ⟨isCompact_closedBall .., convex_closedBall ..,
    ⟨_, mem_closedBall_self (by est)⟩, ?_⟩
  refine (Word.dyadic_turnAll (fun _ => IsDyad.one)
    (fun _ => by rw [inv_one]; exact IsDyad.one)).append (Word.dyadic_translate ?_)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · change IsDyad ((Pi.single 0 (annulusX b) : E) i)
    rw [Pi.single_apply]
    split
    · cases b <;> unfold annulusX <;> simp
    · exact IsDyad.zero
  · change IsDyad ((Pi.single 0 (1/2) : E) i)
    rw [Pi.single_apply]
    split
    · exact IsDyad.one.div_two
    · exact IsDyad.zero

lemma branch_act (b) (z) :
    (branch b).word.act z = annulusCenter b + (z.2, offset - z.1) := by
  have rot : (Word.turnAll (fun _ => 1)).act z = (z.2, -z.1) := by
    simpa only [inv_one, one_mul] using!
      Word.act_turnAll (a := fun _ => 1) (fun _ => one_ne_zero) z
  dsimp only [branch]
  rw [Word.act_append, rot, Word.act_translate]
  unfold annulusCenter pos
  vector

lemma act_elbow (b) (z) : (branch b).word.act (elbow b z) = z := by
  rw [branch_act]
  unfold elbow annulusCenter pos
  vector

lemma rev_act (b) : (branch b).word.rev.act = elbow b := by
  funext z
  exact (congrArg (branch b).word.rev.act (act_elbow b z).symm).trans
    (Word.rev_act_act ..)

lemma branch_image (b) : (branch b).image = zone b := by
  have mem (z) : (branch b).word.act z ∈ zone b ↔ z ∈ (branch b).dom := by
    change dist _ _ ≤ _ ↔ dist _ _ ≤ _
    rw [branch_act, dist_eq_norm, dist_eq_norm,
      add_sub_cancel_left, Prod.norm_def, Prod.norm_def]
    change max ‖z.2‖ ‖offset - z.1‖ ≤ _ ↔ max ‖z.1 - offset‖ ‖z.2 - 0‖ ≤ _
    rw [sub_zero, norm_sub_rev, max_comm]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem _).mpr hx
  · exact fun hz => ⟨_, (mem _).mp (by rwa [act_elbow]), act_elbow b z⟩

lemma branch_band (b) {r : SyncReq 2} (hr : r.radius = 1) :
    (branch b).dom ⊆ r.band := by
  intro z hz
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp
    (show max (dist z.1 offset) (dist z.2 0) ≤ 1/3 from hz)
  rw [dist_zero_right] at h₂
  rw [dist_eq_norm] at h₁
  refine ⟨?_, ?_⟩
  · rw [hr, Prod.norm_def]
    exact max_lt
      ((norm_le_norm_sub_add z.1 offset).trans_lt (by est [h₁, offset_norm]))
      (h₂.trans_lt (by est))
  · intro he
    rw [he, zero_sub, norm_neg, offset_norm] at h₁
    exact not_le_of_gt (by est) h₁

theorem request (p : Program) (hp : p.Valid) :
    ∃ r : SyncReq 2, r.Valid ∧ r.radius = 1 ∧ Covers r p ∧
      branch false ∈ r.send ∧ branch true ∈ r.recv := by
  -- One word realization for each gate.
  choose w hw using (fun g : p.gates => hp.allowable g.1 g.2)
  let letter (g : p.gates) : SyncBranch 2 := ⟨g.1.dom, w g⟩
  have target (g) : (letter g).image = g.1.target :=
    congrArg (fun f => f '' g.1.dom) (hw g).2
  have := hp.finite.to_subtype
  have hfamily : SyncReq.Family (range letter) := by
    refine ⟨finite_range _, ?_, ?_, ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨hp.compact _ g.2, hp.convex _ g.2, hp.nonempty _ g.2, (hw g).1⟩
    · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ ne
      exact hp.inputs g.2 h.2 (fun e => ne (congrArg _ (Subtype.ext e)))
    · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ ne
      change Disjoint (letter g).image (letter h).image
      rw [target, target]
      exact hp.outputs g.2 h.2 (fun e => ne (congrArg _ (Subtype.ext e)))

  -- Add our roads as singleton families.
  have alone (b) : SyncReq.Family {branch b} :=
    ⟨finite_singleton _, by rintro x (rfl : x = _); exact branch_valid b,
      pairwiseDisjoint_singleton .., pairwiseDisjoint_singleton ..⟩
  let r : SyncReq 2 := ⟨range letter, {branch false}, {branch true}, 1⟩
  have band b : ∀ x ∈ ({branch b} : Set _), x.dom ⊆ r.band := by
    rintro x (rfl : x = _)
    exact branch_band b rfl
  have image (b) : (branch b).image ⊆ closedBall (annulusCenter b) (1/2) := by
    rw [branch_image]
    exact closedBall_subset_closedBall (by est)
  refine ⟨r, ⟨one_pos, hfamily, alone _, alone _, ?_, ?_, band _, band _⟩,
    rfl, ?_, rfl, rfl⟩
  · rintro x (rfl : x = _) _ ⟨g, rfl⟩
    exact (hp.send _ g.2).symm.mono_left (image false)
  · rintro x (rfl : x = _) _ ⟨g, rfl⟩
    rw [target]
    exact (hp.receive _ g.2).symm.mono_left (image true)
  · exact fun g hg => ⟨_, mem_range_self _, rfl, (hw ⟨g, hg⟩).2⟩

/-! ## From machine runs to legs -/

open Sync

variable {m : Machine 2}

def frame (w : Return) (L : Layer m) (p : m.Phase) : Plane → PC 3 :=
  w.coords ∘ pcUp ∘ (L.A p)

/-- Tolerance for a single layer to give us the first leg (annulus to port). -/
def WorksAt (W : m.Phase) (b : Bool) (δ : ℝ) : Prop :=
  ∀ {J} {w : Return} {R K θ}, w.Valid J R K θ →
    ∀ {L : Layer m} {n}, L.Runs w.Q J.disk n → Root L.T 2 δ →
      Leg w.token b (frame w L W) (frame w L (m.port b)) (zone b) (elbow b)

theorem via_route (estimate : Estimate) (hm : m.Regular) (W : m.Phase) (b : Bool)
    {l S word}
    (h : Realizes (if b then m.port b else W) (if b then W else m.port b) l S word)
    (hS : IsCompact S) (hsrc : src S word b = zone b)
    (he : ⇑(orient b word.equiv) = elbow b) :
    ∃ δ > 0, WorksAt W b δ := by
  -- Estimate this fixed finite path from W to port (traveling backwards if `b`).
  obtain ⟨ε, hε, C, hC, reads⟩ := estimate hm hS h 1
  let δ := min ε ((1/1024)/C)
  have hδ : 0 < δ := lt_min hε (by positivity)
  have cost : C * δ ≤ 1/1024 := (le_div_iff₀' hC).mp (min_le_right ..)
  let u := if b then [] else l
  have hu : u <+: l := by unfold u; split; exact List.nil_prefix; exact List.prefix_refl _
  have nominal_eq : ⇑(probe l b u nominal) = elbow b := by
    rw [← he, ← h.run_nominal]
    cases b <;> rfl

  refine ⟨δ, hδ, ?_⟩
  intro J w R K θ hw L n runs root
  refine ⟨probe l b u L.T, l.length * n, fun x hx => ?_⟩
  have hx' : x ∈ cthickening ε (src S word b) :=
    self_subset_cthickening _ (hsrc.symm ▸ hx)
  have ht : Root L.T 2 ε := root.mono (min_le_left ..)
  refine ⟨((reads.conformal ht b u hu).analytic _ hx').contDiffAt, ?_, ?_⟩
  · rw [← nominal_eq]
    exact (reads.compare ht (root_nominal hε.le) hδ
      (root.small.mono (by decide) le_rfl) b x hx' u hu).mono cost
  · have goes := runs.goes hw (List.length_pos_iff.mpr h.nonempty) h.trail
      (Layer.playable_probe reads ht hx')
    cases b
    · exact goes
    · rw [probe_true_nil, Equiv.apply_symm_apply] at goes
      exact goes

variable {r : SyncReq 2}

theorem get_first (estimate : Estimate) (hm : m.Regular) (rts : Routes m r)
    (hs : branch false ∈ r.send) (hr : branch true ∈ r.recv) (b : Bool) :
    ∃ δ > 0, WorksAt rts.W b δ := by
  cases b
  · refine via_route estimate hm _ _ (rts.send_ok ⟨_, hs⟩) ?_
      (branch_image false) (rev_act false)
    change IsCompact (branch false).image
    rw [branch_image]
    exact isCompact_closedBall ..
  · exact via_route estimate hm _ _ (rts.recv_ok ⟨_, hr⟩)
      (branch_valid true).compact (branch_image true) (rev_act true)

/-- Uniformly small tolerance for every level. Here we simultaneously
extract the actual link legs between consecutive levels. -/
theorem along_levels {s : Scheme m} {q M θ k D η C}
    (ready : s.Ready q M θ k D η C) (hk : 4 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {J} {w : Return} {R K angle}, w.Valid J R K angle →
      ∀ {L : Layer m} {n}, L.Runs w.Q J.disk n → Root L.T k ε →
        ∀ i,
          (L.level s M i).Runs w.Q J.disk (s.len ^ i * n) ∧
          Root (L.level s M i).T 2 δ ∧
          ∀ b, Leg w.token b (frame w (L.level s M (i+1)) (m.port b))
            (frame w (L.level s M i) (m.port b)) (q.band M) (linkModel M) := by
  let ε := min η (min δ (1/1024) / C)
  have hε : 0 < ε := lt_min ready.tolerance (div_pos (lt_min hδ (by est)) ready.cost)
  have hη : ε ≤ η := min_le_left ..
  have hM : M⁻¹ ∈ Icc 0 1 := by constructor <;> est [ready.radix]

  refine ⟨ε, hε, ?_⟩
  intro J w R K angle hw L n runs root i
  have err := ready.error root hε hη i
  rw [← Layer.level_table] at err
  have cost : C * ε * (M⁻¹ ^ i)^D ≤ min δ (1/1024) := by
    rw [← pow_mul]
    exact (mul_le_of_le_one_right (mul_pos ready.cost hε).le
      (pow_le_one₀ hM.1 hM.2)).trans
        ((le_div_iff₀' ready.cost).mp (min_le_right ..))
  have safe := Layer.safe_level ready (L := L) (root.mono hη) i
  have run := runs.level ready (root.mono hη) i
  refine ⟨run, ⟨safe.regular, ?_⟩, fun b => ?_⟩
  · intro l b x hx
    exact ((err.table l b x hx).of_le (by omega)).mono (le_min_iff.mp cost).1
  · rw [Layer.level_succ]
    refine ⟨s.link (L.level s M i).T b, _, fun x hx =>
      ⟨((safe.link b).analytic x hx).contDiffAt, ?_,
        run.link hw ready.toPlanned safe b hx⟩⟩
    rw [← show s.link nominal b = linkModel M from ready.toPlanned.link_nominal b]
    exact ((err.link b x hx).of_le (by omega)).mono (le_min_iff.mp cost).2

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth.Road

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth
open Road
open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

public theorem highway : Sync.Estimate → Highway := by
  intro estimate p hp
  obtain ⟨r, hr, hr₁, cover, send, recv⟩ := request p hp
  refine ⟨r, hr, hr₁, cover, 16, ?_⟩
  intro q _ hq m rts s M θ k D η C ready hM hk
  choose δ hδ first using get_first estimate ready.enlarges.toRegular rts send recv
  obtain ⟨ε, hε, levels⟩ := along_levels ready hk (lt_min (hδ false) (hδ true))
  refine ⟨ε, hε, 1/8192, by est, ?_⟩

  intro w J R K angle hJ hw L n runs aligned root i hi σ hσ hσ' mark hmark chart hc
  let F j := frame w (L.level s M j)
  have data := levels hw runs root
  refine roads (X := F i rts.W) hJ hw hq hM hi hσ hσ' hmark
    (fun b j => F j (m.port b)) hc aligned.1 ?_ ?_ (fun b j => (data j).2.2 b)
  · intro b
    rw [aligned.2]
    rfl
  · intro b
    refine first b hw (data i).1 ((data i).2.1.mono ?_)
    cases b
    · exact min_le_left ..
    · exact min_le_right ..

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth
