module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Pulse
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Score
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.Calculus.JetBounds.Basic

/-! # Paying for a packet score

This layer handles the costs of the imposed velocities,
not of any jumps in vorticity tracks.

* Before periodization: a **real motion** on Euclidean space.
  This may have severe winding. We don't need any overall control of
  its map norm (even at endpoints); we place costs on its Eulerian
  velocity.
* It need not be harmonically realizable exactly. Pay for a very close
  pulse train whose spatial slices belong to a client-specified set,
  e.g. harmonic gradients in the workspace.
* Outside a **seat** where we might mangle the labels, we pay for
  tame geometry too: the motion is that of a cheap **tether**, which
  even returns to identity.
* All these costs, in final clock, combine by *max*.
* Periodize the velocity; this is available for the score in the cell.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity

/-- Control budget. Period `L`, price `P`, tolerance `ε`; all
velocity pulses must share profile `β`, vanish outside `S` and have
spatial slices in `A`. -/
structure ControlBudget where
  L : ℝ
  P : ℝ
  ε : ℝ
  β : ℝ → ℝ
  S : Set R3
  A : Set (R3 → R3)
  /-- Exterior protection is guaranteed off this set of labels. -/
  seat : Set R3
  /-- Allowed instantaneous poses of the exterior motion, as forward
  and inverse maps. -/
  pose : (R3 → R3) → (R3 → R3) → Prop

namespace ControlBudget

/-- Conditions normally imposed on a budget. -/
structure Good (p : ControlBudget) : Prop where
  prof : PotentialSynthesis.Profile p.β
  one_le : 1 ≤ p.P
  nonneg : 0 ≤ p.ε
  zero : 0 ∈ p.A
  scale : ∀ r : ℝ, Set.MapsTo (r • ·) p.A p.A
  id_pose : p.pose id id

/-- A tame exterior motion, or *tether*. It carries joint as well as spatial
jet bounds. During an event it represents exterior label evolution
(no claim on interior). -/
structure Tether (p : ControlBudget) (a b : ℝ) (F : Motion) : Prop where
  rest : ∀ t, t ∉ Ioo a b → F t = id
  supp : F.SupportedIn p.S
  bound : F.Bound p.P
  pose : ∀ t, p.pose (F t) (F.symm t)

open Motion PotentialSynthesis

/-- The real motion can be afforded at this budget. -/
structure Event (p : ControlBudget) (a b : ℝ) (F : Motion) : Prop extends F.IsMove a b where
  order : a ≤ b
  supp : F.SupportedIn p.S
  vel : F.VelBound p.P
  wave : ∃ w, ScoreOn a b F p.β p.S p.A p.P p.ε w
  tether : ∃ U, p.Tether a b U ∧ ∀ t x, x ∉ p.seat → F t x = U t x

/-- Same notion, expressed in terms of the velocity and naming its
witnessing wave train. -/
def PaidBy (p : ControlBudget) (a b : ℝ) (u w : ℝ → R3 → R3) : Prop :=
  ∃ F : Motion, u = F.velocity ∧ p.Event a b F ∧ ScoreOn a b F p.β p.S p.A p.P p.ε w

/-- A performance of this velocity is affordable. -/
def Paid (p : ControlBudget) (a b : ℝ) (u : ℝ → R3 → R3) : Prop :=
  ∃ w, p.PaidBy a b u w

variable {p q : ControlBudget} {a b c t : ℝ} {F G : Motion}

theorem Event.paid (h : p.Event a b F) : p.Paid a b F.velocity :=
  h.wave.imp fun _ s => ⟨F, rfl, h, s⟩

theorem Event.one_le (h : p.Event a b F) : 1 ≤ p.P :=
  h.tether.elim fun _ g => g.1.bound.one_le

theorem Event.pos (h : p.Event a b F) : 0 < p.P :=
  one_pos.trans_le h.one_le

theorem Good.pos (h : p.Good) : 0 < p.P :=
  one_pos.trans_le h.one_le

/-! ## Event calculus -/

theorem Event.vel_add (h : p.Event a b F) (g : p.Event b c G) :
    (F.trans G).velocity = F.velocity + G.velocity :=
  funext (h.velocity_seq g.toIsMove)

namespace Tether

lemma before (h : p.Tether a b F) (ht : t ≤ a) : F t = id :=
  h.rest t (fun u => ht.not_gt u.1)

lemma after (h : p.Tether a b F) (ht : b ≤ t) : F t = id :=
  h.rest t (fun u => ht.not_gt u.2)

lemma left (h : p.Tether b c G) (F : Motion) (t : ℝ) (ht : t ≤ b) :
    F.trans G t = F t := by
  change G t ∘ _ = _
  rw [h.before ht]; rfl

lemma right (h : p.Tether a b F) (G : Motion) (t : ℝ) (ht : b ≤ t) :
    F.trans G t = G t := by
  change _ ∘ F t = _
  rw [h.after ht]; rfl

lemma seq (h : p.Tether a b F) (g : p.Tether b c G)
    (hab : a ≤ b) (hbc : b ≤ c) : p.Tether a c (F.trans G) where
  rest t ht := by
    rcases le_total t b with hb | hb
    · rw [g.left F t hb]; exact h.rest t (fun u => ht (Ioo_subset_Ioo le_rfl hbc u))
    · rw [h.right G t hb]; exact g.rest t (fun u => ht (Ioo_subset_Ioo hab le_rfl u))
  supp := h.supp.trans g.supp
  bound := by
    apply Motion.bound_of_agreesAt
    intro t
    rcases le_total t b with hb | hb
    · exact ⟨F, ⟨_, hb, uniqueDiffOn_Iic b, g.left F⟩, h.bound⟩
    · exact ⟨G, ⟨_, hb, uniqueDiffOn_Ici b, h.right G⟩, g.bound⟩
  pose t := by
    rcases le_total t b with hb | hb
    · rw [g.left F t hb, Motion.symm_eq_of_eq (g.left F t hb)]; exact h.pose t
    · rw [h.right G t hb, Motion.symm_eq_of_eq (h.right G t hb)]; exact g.pose t

lemma reflect (h : p.Tether a b F) :
    p.Tether a b (F.reparam (fun t => a + b - t) (contDiff_const.sub contDiff_id)) where
  rest _ ht := h.rest _ (fun ⟨_, _⟩ => ht ⟨by linarith, by linarith⟩)
  supp := h.supp.reparam _ _
  bound := by
    rw [← mul_one p.P]
    exact h.bound.reparam le_rfl _ (-1) (a + b) (by simp [sub_eq_neg_add]) (by simp)
  pose _ := h.pose _

end Tether

theorem Event.refl (hp : p.Good) (le : a ≤ b) : p.Event a b Motion.refl where
  toIsMove := Motion.refl_isMove
  order := le
  supp := Motion.supportedIn_refl
  vel := Motion.refl_velBound hp.pos.le
  wave := ⟨_, .refl hp.zero hp.nonneg⟩
  tether := ⟨_, ⟨fun _ _ => rfl, Motion.supportedIn_refl, Motion.refl_bound.mono hp.one_le,
    fun _ => hp.id_pose⟩, fun _ _ _ => rfl⟩

/-- No losses here (even with vast numbers of operations). -/
theorem Event.seq (h : p.Event a b F) (g : p.Event b c G) :
    p.Event a c (F.trans G) where
  toIsMove := h.toIsMove.seq g.toIsMove h.order g.order
  order := h.order.trans g.order
  supp := h.supp.trans g.supp
  vel := VelBound.playSeq h.vel g.vel h.order g.order h.toIsMove g.toIsMove
  wave := by
    obtain ⟨_, f⟩ := h.wave
    obtain ⟨_, k⟩ := g.wave
    exact ⟨_, f.seq k h.order g.order h.toIsMove g.toIsMove⟩
  tether := by
    obtain ⟨U, hu, eu⟩ := h.tether
    obtain ⟨V, hv, ev⟩ := g.tether
    refine ⟨_, hu.seq hv h.order g.order, fun t x hx => ?_⟩
    rw [Motion.trans_apply, eu t x hx]
    rcases le_total t b with hb | hb
    · rw [g.start t hb, hv.left U t hb]; rfl
    · rw [hu.after hb, hu.right V t hb]
      exact ev t x hx

theorem Event.pad {d} (h : p.Event a b F) (hp : p.Good) (l : c ≤ a) (r : b ≤ d) :
    p.Event c d F :=
  ((Event.refl hp l).seq h).seq (.refl hp r)

theorem Event.reverse (hp : p.Good) (h : p.Event a b F) :
    p.Event a b (F.back a b) where
  toIsMove := h.back
  order := h.order
  supp := h.supp.back a b
  vel := VelBound.playBack h.vel h.pos a b
  wave := by
    obtain ⟨_, g⟩ := h.wave
    exact ⟨_, g.back hp.prof.symm h.pos (fun _ hx => by simpa using hp.scale (-1) hx)⟩
  tether := by
    obtain ⟨U, hu, eu⟩ := h.tether
    refine ⟨_, hu.reflect, fun t x hx => ?_⟩
    have hi : F.symm b x = x := by
      apply (F.bijective b).injective
      rw [F.apply_symm_apply, eu _ _ hx, hu.after le_rfl]; rfl
    rw [Motion.back_apply, hi, eu _ _ hx]
    rfl

structure Covers (p q : ControlBudget) : Prop where
  len : p.L = q.L
  cost : p.P ≤ q.P
  error : p.ε ≤ q.ε
  profile : p.β = q.β
  supp : p.S ⊆ q.S
  harm : p.A ⊆ q.A
  seat : p.seat ⊆ q.seat
  pose {f g} : p.pose f g → q.pose f g

/-- Replace the fields admitted by a budget, retaining its numerical
and geometric constraints. -/
def withFields (p : ControlBudget) (A : Set (R3 → R3)) : ControlBudget :=
  { p with A }

/-- For budget validity, the allowed fields need only contain zero and
be closed under scalar multiplication. -/
theorem Good.withFields (h : p.Good) {A : Set (R3 → R3)} (zero : 0 ∈ A)
    (scale : ∀ r : ℝ, Set.MapsTo (r • ·) A A) : (p.withFields A).Good :=
  { h with zero, scale }

/-- Every event remains admissible if the field class is enlarged. -/
theorem covers_withFields {A : Set (R3 → R3)} (h : p.A ⊆ A) :
    p.Covers (p.withFields A) :=
  ⟨rfl, le_rfl, le_rfl, rfl, Set.Subset.rfl, h, Set.Subset.rfl, fun pose => pose⟩

theorem Covers.event (c : Covers p q) (h : p.Event a b F) :
    q.Event a b F where
  toIsMove := h.toIsMove
  order := h.order
  supp := h.supp.mono c.supp
  vel := h.vel.mono h.pos c.cost
  wave := by
    obtain ⟨w, g⟩ := h.wave
    rw [← c.profile]
    exact ⟨w, (g.mono h.pos c.cost c.error).subset c.supp c.harm⟩
  tether := by
    obtain ⟨U, g, e⟩ := h.tether
    exact ⟨U, ⟨g.rest, g.supp.mono c.supp, g.bound.mono c.cost, fun t => c.pose (g.pose t)⟩,
      fun t x hx => e t x (fun y => hx (c.seat y))⟩

/-! ## Quoted prices

Unit-slot events can be placed in shorter slots, multiplying
prices to cover the retiming. Our error allowance in a quote is
proportional to the quote itself. -/

def bid (p : ControlBudget) (Q : ℝ) : ControlBudget :=
  { p with P := Q, ε := Q * (p.ε / p.P) }

variable {P Q : ℝ}

theorem Good.ratio (h : p.Good) : 0 ≤ p.ε / p.P :=
  div_nonneg h.nonneg h.pos.le

theorem Good.bid (h : p.Good) (hP : 1 ≤ P) : (p.bid P).Good :=
  { h with one_le := hP, nonneg := mul_nonneg (zero_le_one.trans hP) h.ratio }

theorem Good.raise (h : p.Good) (le : P ≤ Q) : Covers (p.bid P) (p.bid Q) :=
  ⟨rfl, le, mul_le_mul_of_nonneg_right le h.ratio, rfl, subset_rfl, subset_rfl, subset_rfl, id⟩

theorem Event.slot (hp : p.Good) (h : (p.bid P).Event 0 1 F)
    (hQ : 1 ≤ Q) (hab : a < b) (hq : (b - a)⁻¹ ≤ Q) :
    (p.bid (P * Q)).Event a b (F.slot a b) where
  toIsMove := h.toIsMove.slot hab
  order := hab.le
  supp := h.supp.slot a b
  vel := VelBound.playSlot h.vel h.pos hQ hab hq
  wave := by
    obtain ⟨_, g⟩ := h.wave
    rw [show (p.bid (P * Q)).ε = (p.bid P).ε * Q from mul_right_comm ..]
    exact ⟨_, g.slot h.pos hQ hp.scale hab hq⟩
  tether := by
    obtain ⟨U, g, e⟩ := h.tether
    refine ⟨_, ⟨?_, g.supp.slot a b, g.bound.slot hQ hab hq, fun _ => g.pose _⟩, fun _ => e _⟩
    intro t ht
    apply g.rest
    simp only [mem_Ioo, lt_div_iff₀ (sub_pos.mpr hab), zero_mul, sub_pos,
      div_lt_iff₀ (sub_pos.mpr hab), one_mul, sub_lt_sub_iff_right]
    exact ht

/-- Put the event into a slot at final cost. We need enough
multiplicative slack in the bid to absorb time compression. -/
theorem Event.cash (hp : p.Good) (h : (p.bid P).Event 0 1 F)
    (le : P ≤ p.P) (dt : P ≤ (b - a) * p.P) :
    p.Event a b (F.slot a b) := by
  have pos : 0 < P := h.pos
  have t := pos_of_mul_pos_left (pos.trans_le dt) hp.pos.le
  have s := h.slot hp ((one_le_div pos).mpr le) (sub_pos.mp t) (by
    rwa [le_div_iff₀ pos, inv_mul_le_iff₀ t])
  rw [mul_div_cancel₀ _ pos.ne', bid, mul_div_cancel₀ _ hp.pos.ne'] at s
  exact s

/-! ## Unpacking the fields -/

/-- Exterior particles see the given velocity along their trails. -/
def Tracks (p : ControlBudget) (F : Motion) (u : ℝ → R3 → R3) : Prop :=
  ∀ t x, x ∉ p.seat → F.velocity t (F t x) = u t (F t x)

structure Field (p : ControlBudget) (a b M : ℝ) (u : ℝ → R3 → R3) : Prop where
  rest : ∀ t, t ∉ Ioo a b → u t = 0
  supp : ∀ t x, x ∉ p.S → u t x = 0
  div : ∀ t, coordDivergence (u t) = 0
  smooth : ContDiff ℝ ∞ (Function.uncurry u)
  jet : ∀ k z, JetBoundAt k 2 p.P⁻¹ (Function.uncurry u) z M

variable {M N : ℝ} {u v w : ℝ → R3 → R3}

theorem Field.sub_of (h : p.Field a b M u)
    (rest : ∀ t, t ∉ Ioo a b → v t = 0)
    (supp : ∀ t x, x ∉ p.S → v t x = 0)
    (div : ∀ t, coordDivergence (v t) = 0) (smooth : ContDiff ℝ ∞ (Function.uncurry v))
    (jet : ∀ k z, JetBoundAt k 2 p.P⁻¹ (Function.uncurry (u - v)) z N) :
    p.Field a b N (u - v) := by
  refine ⟨?_, ?_, ?_, h.smooth.sub smooth, jet⟩
  · intro t ht; rw [Pi.sub_apply, h.rest _ ht, rest _ ht, sub_self]
  · intro t x hx
    rw [Pi.sub_apply, Pi.sub_apply, h.supp _ _ hx, supp _ _ hx, sub_self]
  intro t; funext x
  have diff {w : ℝ → R3 → R3} (hw : ContDiff ℝ ∞ (Function.uncurry w)) :
      DifferentiableAt ℝ (w t) x :=
    ((hw.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)) x
  rw [Pi.sub_apply, coordDivergence_op.sub_pi (diff h.smooth) (diff smooth),
    h.div, div, Pi.zero_apply, sub_self]

theorem Event.field (h : p.Event a b F) : p.Field a b p.P F.velocity where
  rest t ht := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    exact ht.elim (h.velocity_start t) (h.velocity_stop t)
  supp t _ hx := h.supp.velocity t hx
  div := F.coordDivergence_velocity
  smooth := F.smooth_velocity
  jet := h.vel

theorem PaidBy.field (h : p.PaidBy a b u w) : p.Field a b p.P u := by
  obtain ⟨_, rfl, g, -⟩ := h
  exact g.field

theorem PaidBy.error (h : p.PaidBy a b u w) : p.Field a b p.ε (u - w) := by
  obtain ⟨_, rfl, g, s⟩ := h
  exact g.field.sub_of s.pulsed.rest s.support s.solenoidal s.smooth s.error

theorem PaidBy.tether (h : p.PaidBy a b u w) :
    ∃ U, p.Tether a b U ∧ p.Tracks U u := by
  obtain ⟨F, rfl, g, -⟩ := h
  obtain ⟨U, hu, eu⟩ := g.tether
  refine ⟨U, hu, fun t x hx => ?_⟩
  have hf := F.hasDerivAt t x
  rw [show (fun s => F s x) = (fun s => U s x) from funext fun s => eu s x hx,
    eu t x hx] at hf
  exact (U.hasDerivAt t x).unique hf

theorem PaidBy.wave_field (h : p.PaidBy a b u v) :
    p.Field a b (p.P + p.ε) v := by
  rw [← sub_sub_cancel u v]
  have g := h.error
  exact h.field.sub_of g.rest g.supp g.div g.smooth
    (fun k z => (h.field.jet k z).sub (g.jet k z))

theorem PaidBy.wave_score (h : p.PaidBy a b u v) :
    ScoreOn a b Motion.refl p.β p.S p.A p.P (p.P + p.ε) v :=
  have f := h.wave_field
  let ⟨_, _, _, s⟩ := h
  { s with error := fun k z => cost_iff.mpr (f.jet k z) }

end ControlBudget

/-! ## Periodic scores -/

/-- A packet score is affordable if its imposed field during the
score is the periodization of an affordable velocity. See
`performs_iff` for the equivalent formulation with the full motion.
Thus the imposed field corresponds to the reference motion, not to
the very close harmonic pulses; the discrepancy is charged as an
error elsewhere. -/
def MotionSchedule.Performs (s : MotionSchedule) (p : ControlBudget) : Prop :=
  s.a ≤ s.b ∧ ∃ u, p.Paid s.a s.b u ∧ ∀ t ∈ s.I, s.H t = periodize p.L (u t)

variable {p q : ControlBudget} {s r : MotionSchedule}

theorem MotionSchedule.performs_iff : s.Performs p ↔
    ∃ F, p.Event s.a s.b F ∧ ∀ t ∈ s.I, s.H t = periodize p.L (F.velocity t) := by
  constructor
  · rintro ⟨_, _, ⟨_, _, rfl, h, _⟩, g⟩
    exact ⟨_, h, g⟩
  · rintro ⟨_, h, g⟩
    exact ⟨h.order, _, h.paid, g⟩

theorem MotionSchedule.performs_zero (hp : p.Good) (hab : s.a ≤ s.b) (h : ∀ t ∈ s.I, s.H t = 0) :
    s.Performs p := by
  refine performs_iff.mpr ⟨_, .refl hp hab, fun t ht => ?_⟩
  rw [h t ht, Motion.velocity_refl]
  funext x; simp [periodize]

theorem MotionSchedule.Performs.seq (hs : s.Performs p) (hr : r.Performs p) (h : s.b = r.a) :
    (s.seq r).Performs p := by
  obtain ⟨F, f, hf⟩ := performs_iff.mp hs
  obtain ⟨G, g, hg⟩ := performs_iff.mp hr
  rw [← h] at g
  refine performs_iff.mpr ⟨_, f.seq g, fun t ht => ?_⟩
  change (if t < s.b then s.H t else r.H t) = _
  split
  · rename_i k
    rw [g.velocity_left F k.le]
    exact hf t ⟨ht.1, k.le⟩
  · rename_i k
    rw [f.velocity_right G (not_lt.mp k)]
    exact hg t ⟨h ▸ not_lt.mp k, ht.2⟩

theorem ControlBudget.Covers.performs (c : Covers p q) (h : s.Performs p) : s.Performs q := by
  obtain ⟨_, e, g⟩ := MotionSchedule.performs_iff.mp h
  exact MotionSchedule.performs_iff.mpr ⟨_, c.event e, c.len ▸ g⟩

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
