module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.Loom.Adjoint

/-!
# Synthesis

Paper III §§N2–3. Achieve the two goals Plays and Listens of Adjoint,
using only the primitive Rules of Loom to interface to paths!

* Send.plays: actuator, by projecting carried memory into the mean
  constraint.
* Sensor.listens: sensing. General primitive sensor, using adjoint
  balance; from it, realize the three readings we need (incident,
  pointwise displacement observation, projected observation). Plus
  direct reading of the hold.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw
open AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Spool.Loom
open scoped QuickWeave

variable [Scale] [Params] [Loom]

section

/-!
## Actuator implementation

Implement the two kicks from node `i` (now and at the next decision),
and the retained memory. For each transported component use a balanced
force for the projected kick. Its moment term also gives the projected
retention, via the rank-one rule.
-/

namespace Send

open Matrix

variable [HarmonicTransfer.FarApart] [Rules]

/-- Carrying memory through matrix M. -/
def carry (M : Node → AsymptoticVector3 → AsymptoticMatrix3) (i : Node)
    (f : Input) (x : AsymptoticVector3) : AsymptoticVector3 :=
  M i x *ᵥ f x

/-- At destination node `u i`, project this carried memory. -/
def π (M : Node → AsymptoticVector3 → AsymptoticMatrix3) (u : Node → Node) (i : Node) (f : Input) :=
  Latch.project (time (u i)) (carry M i f)

variable {M : Node → AsymptoticVector3 → AsymptoticMatrix3}

/-- Mean of carried memory. -/
def μ (M : Node → AsymptoticVector3 → AsymptoticMatrix3) (i : Node) (f : Input) :=
  (pic i).vol Ω (carry M i f)

omit [Rules] in
/-- Carried component is masked input; payment gives mean component. -/
theorem mask (hM : Bill leaf M (cost 548)) (j : Fin 3) :
    ∃ w, Mask r.ink w (cost 650) ∧ ∀ i f, Leg.plus.Test f →
      (∀ x ∈ Ω, w i x ⬝ᵥ f x = carry M i f x j) ∧ pay i (w i) f = μ M i f j := by
  obtain ⟨χ, h, one⟩ := pad_mask (ι := Node) room.pen
  let w i x := χ x • M i x j
  refine ⟨w, (h.modify (h.bill.smul (hM.rowApply j)) (fun _ _ e => by rw [e, zero_smul])).mono
    (by tfast), ?_⟩
  intro i f hf
  have e (x) (hx : x ∈ Ω) : w i x ⬝ᵥ f x = carry M i f x j := by
    by_cases m : x ∈ r.pen
    · unfold w
      rw [(one _ m).self_of_nhds, Pi.one_apply, one_smul]
      rfl
    · simp [carry, (hf.support rfl).zero_at hx m]
  refine ⟨e, ?_⟩
  have hs : Source Ω (carry M i f) :=
    source ((hM.tab i).reg.mulVec hf.reg) (Inside.of_zero fun _ hx hn => by
      rw [carry, ((hf.support rfl).mono penR).zero_at hx hn, mulVec_zero])
  exact ((pic i).vol_congr e).trans ((shot i).vol_clm openΩ hs (ContinuousLinearMap.proj j))

variable {u : Node → Node} {h k : Node → 𝓡 → 𝓡}

/-- A single carried component, kicked (`h`) and retained (`k`)
using the projection at `u`. -/
theorem one_component (hM : Bill leaf M (cost 548)) (hu : Change u)
    (hh : Chime .plus h (cost 641)) (hk : Chime .plus k (cost 641)) (j : Fin 3) :
    Yields .plus (fun i f p =>
        h i p.1 • ((carry M i f p.2 j) • asymptoticUnitVec j -
          a.P (time (u i), p.2) *ᵥ (μ M i f j • asymptoticUnitVec j)))
      (fun i f => bundle 0 0 (fun p =>
        k i p.1 • (a.P (time (u i), p.2) *ᵥ (μ M i f j • asymptoticUnitVec j)))) := by
  have n := norm_asymptoticUnitVec j
  obtain ⟨w, hw, e⟩ := mask hM j
  have m := (P_mask _ n).pull hu
  have kick := Rules.balanced (σ := .plus) hw ((hh.tone _ n.le).mono (by tfast))
    (((hh.neg.shape m).widen baseInk).mono (by tfast)) ?_
  have sh := ((hk.shape m).widen (baseR.trans room.core.subset)).mono
    (B := cost 650) (by tfast)
  have hold := Rules.rank (σ := .plus) hw
    (Shape.bundle (.zero sh.bill.nonneg) (.zero sh.bill.nonneg) sh)
  refine (Rules.add kick hold).congr ?_ ?_
  · intro i f hf p hp
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, castForce]
    rw [(e i f hf).1 _ hp.2, (e i f hf).2]
    rw [mulVec_smul, smul_sub, neg_smul, smul_neg, sub_eq_add_neg]
    simp only [smul_smul, mul_comm]
  · intro i f hf p hp
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, (e i f hf).2]
    funext z
    fin_cases z <;> simp [bundle, mulVec_smul]
    exact smul_comm ..
  · intro i t ht
    change _ + (g.shot t).vol Ω
      (fun x => -h i t • (a.P (time (u i), x) *ᵥ asymptoticUnitVec j)) = 0
    rw [vie.vol_eq board (venue.span ht) (time_mem (u i)),
      (shot (u i)).vol_smul openΩ
        (source (m.bill.tab i).reg ((m.inside i).mono baseR)),
      game.mean _ (time_span _) _, neg_smul, add_neg_cancel]

/-- Dual pulse: deliver the complement of the projection, retain the projection. -/
theorem pulse (hM : Bill leaf M (cost 548)) (hu : Change u)
    (hh : Chime .plus h (cost 641)) (hk : Chime .plus k (cost 641)) :
    Yields .plus (fun i f p => h i p.1 • (carry M i f p.2 - π M u i f p.2))
      (fun i f => bundle 0 0 (fun p => k i p.1 • π M u i f p.2)) := by
  have e i f x :
      π M u i f x = a.P (time (u i), x) *ᵥ μ M i f :=
    congrArg (a.P (time (u i), x) *ᵥ ·)
      (vie.vol_eq board (time_mem (u i)) (time_mem i) (carry M i f))
  refine (Yields.sum (u := Finset.univ)
    (fun j _ => one_component hM hu hh hk j)).congr ?_ ?_
  · intro i f _ p _
    beta_reduce
    rw [← Finset.smul_sum, Finset.sum_sub_distrib,
      sum_smul_asymptoticUnitVec, ← mulVec_sum, sum_smul_asymptoticUnitVec, e]
  · intro i f _ p _
    funext z
    beta_reduce
    rw [Finset.sum_apply]
    fin_cases z <;> simp [bundle, e, ← Finset.smul_sum, ← mulVec_sum, sum_smul_asymptoticUnitVec]

/-- The actuator. -/
public theorem plays [Latched] : Plays := by
  have now : Chime .plus l.kick (cost 641) :=
    ⟨latch.boot, fun i t ht hn => by_contra fun ne =>
      hn (lt_of_le_of_lt (add_le_add le_rfl clock_gap) (latch.late i t ht ne))⟩
  have silent : Chime .plus (fun _ _ => (0 : 𝓡)) (cost 641) :=
    ⟨Bill.zero.mono (Real.exp_pos _).le, fun _ _ _ _ => rfl⟩
  have next : Chime .plus (fun i => l.kick (l.next i)) (cost 641) :=
    ⟨now.bill.pull latch.next, fun i t ht hn =>
      now.waits _ t ht (fun late =>
        hn (lt_of_le_of_lt (add_le_add (latch.next_time i) le_rfl) late))⟩
  have hold : Chime .plus l.hold (cost 641) :=
    ⟨latch.pause, fun i t ht hn => by_contra fun ne =>
      hn (lt_of_le_of_lt (add_le_add le_rfl clock_gap) (latch.late_hold i t ht ne))⟩
  let M : Node → AsymptoticVector3 → AsymptoticMatrix3 := fun _ _ => 1
  have hM : Bill leaf M (cost 548) :=
    Bill.const ((Tab.const 1).mono (by rw [norm_one]; exact one_le_cost _))
  refine (Rules.add (pulse hM Change.id now silent)
    (pulse (latch.movement.restrict old_leaf) latch.next next.neg hold)).congr ?_ ?_
  · intro i f _ p _
    have e : carry M i f = f := funext fun _ => one_mulVec _
    simp only [Latch.toss, Latch.now, Pi.add_apply, π, e, neg_smul]
    exact sub_eq_add_neg _ _
  · intro i f _ p _
    simp only [Pi.add_apply]
    funext z
    fin_cases z <;> simp [bundle]
    rfl

end Send

end

section

/-!
## Basic rules for sensors

Additivity and direct reading of held memory.
-/

theorem pay_zero (i) (f) : pay i f (fun _ => 0) = 0 := by
  simp [pay, Shot.pairs]

omit [Params] [Loom] in
public theorem plait_add (x y z : Spindle) : plait (x + y) z = plait x z + plait y z := by
  simp [plait, add_dotProduct, Finset.sum_add_distrib]

namespace Audible

variable [Rules]

theorem zero : Audible 0 where
  source _ _ := .zero
  make := by
    refine ⟨_, _, Rules.zero _, fun s i f _ => ?_⟩
    change Ticket _ (pay i f (fun _ => 0))
    rw [pay_zero]
    exact Ticket.zero.congr (by intro _ _; simp [plait])

theorem add {φ ψ} (h : Audible φ) (k : Audible ψ) : Audible (φ + ψ) where
  source s i := (h.source s i).add (k.source s i)
  make := by
    obtain ⟨_, _, f, hf⟩ := h.make
    obtain ⟨_, _, g, hg⟩ := k.make
    refine ⟨_, _, Rules.add f g, ?_⟩
    intro s i v hv
    have e : pay i v ((φ + ψ) s i) = pay i v (φ s i) + pay i v (ψ s i) :=
      ((pic i).vol_congr (fun _ _ => dotProduct_add ..)).trans ((shot i).vol_add openΩ
        ((h.source s i).dot_left hv) ((k.source s i).dot_left hv))
    rw [e]
    refine ((hf _ _ _ hv).add (hg _ _ _ hv)).congr ?_
    intro _ _
    simp only [Pi.add_apply, add_dotProduct, plait_add]
    exact add_add_add_comm ..

theorem sum {ι : Type} {φ : ι → Story → Node → Input} (h : ∀ j, Audible (φ j)) (u : Finset ι) :
    Audible (fun s i x => ∑ j ∈ u, φ j s i x) := by
  classical
  induction u using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end Audible

/-! ### Sampling -/

variable [Latched]

theorem bell (i : Node) : RegularOn (fun p => l.listen i p.1) b.dom :=
  (latch.ear.tab i).reg.comp RegularOn.id.fst fun _ hp => hp.1

variable {Y : FieldOn AsymptoticVector3}

theorem sample_reg (h : RegularOn Y b.dom) (i) : RegularOn (l.sample i Y) Ω :=
  reg_interval board ((bell i).smul h) start_mem finish_mem

theorem sample_hold (s : Story) (i) : Source Ω (l.sample i s.hold) :=
  source (sample_reg s.hold_reg i)
    ((natural_integrate board start_mem).holds
      ((s.base.mono baseR).smul _) finish finish_mem)

/-- Transposing the latch sample. -/
theorem Ticket.sample (h : RegularOn Y b.dom) (i) {f : Input}
    (hf : b.Payload (fun p => f p.2 ⬝ᵥ Y p)) :
    Ticket (fun p => l.listen i p.1 * (f p.2 ⬝ᵥ Y p)) (pay i f (l.sample i Y)) := by
  refine of_interval (time_mem i) (hf.smul_left (bell i)) ((pic i).vol_congr ?_)
  intro x hx
  refine (intervalIntegral_congr ?_).trans
    (intervalIntegral_clm ((reg_column ((bell i).smul h) hx).ni.mono
    (board.interval.uIcc_subset start_mem finish_mem))
    (dotProductBilin 𝓡 𝓡 (f x)).toContinuousLinearMap)
  exact fun t _ => (dotProduct_smul (l.listen i t) (f x) (Y (t, x))).symm

open Matrix
variable [Rules] [HarmonicTransfer.FarApart]

/-- Read any slot of the spool locally (via a matrix mask). -/
theorem direct (j : Fin 3) {M : Node → AsymptoticVector3 → AsymptoticMatrix3}
    (h : Mask r.pen M (cost 549)) :
    ∃ Z, Yields .minus 0 Z ∧
      ∀ i f p z, plait (Z i f p) z =
        l.listen i p.1 * ((M i p.2 *ᵥ f p.2) ⬝ᵥ z j) := by
  have w := (early.shape h).mono (B := cost 650) (by tfast)
  let J i (p : Event) : Reed := Pi.single j (l.listen i p.1 • M i p.2)
  have r : Shape .minus id r.pen J (cost 650) := by
    refine .pi w.bill.nonneg ?_
    intro k
    by_cases hk : k = j
    · simpa only [J, hk, Pi.single_eq_same] using w
    · simp only [J, Pi.single_eq_of_ne hk]
      exact .zero w.bill.nonneg
  refine ⟨_, Rules.reed r, ?_⟩
  intro i f p z
  rw [plait, Finset.sum_eq_single j]
  · rw [weave, show J i p j = _ from Pi.single_eq_same .., smul_mulVec, smul_dotProduct]
    rfl
  · intro k _ hk
    simp [weave, J, hk]
  · simp

/-- Direct reading of the hold. -/
theorem held : Audible (fun s i => l.sample i s.hold) where
  source := sample_hold
  make := by
    obtain ⟨χ, hχ, one⟩ := pad_mask (ι := Node) room.base
    have mask : Mask r.pen (fun _ x => χ x • (1 : AsymptoticMatrix3)) (cost 549) :=
      (hχ.modify (hχ.bill.smul (.const (.const _))) (fun _ _ h => by rw [h, zero_smul])).mono
        (by rw [norm_one]; tfast)
    obtain ⟨Z, hZ, e⟩ := direct 2 mask
    refine ⟨_, _, hZ, fun s i f hf => ?_⟩
    have pay := payload s.hold_reg (s.base.mono baseR)
    refine (Ticket.sample s.hold_reg i
      (pay.dot_left (hf.comp RegularOn.id.snd (fun _ hp => hp.2)))).congr ?_
    intro p hp
    simp only [Pi.zero_apply, zero_dotProduct, zero_add, e, smul_mulVec, one_mulVec]
    congr 1
    change _ ⬝ᵥ s.hold p = _
    by_cases hx : p.2 ∈ r.base
    · rw [(one _ hx).self_of_nhds, Pi.one_apply, one_smul]
    · rw [s.base.zero_at (sub hp) hx, dotProduct_zero, dotProduct_zero]

end

section

/-!
## A general sensor

We derive a primitive sensor with three readings:
1. a pointwise component of the sampled, shifted displacement;
2. its moment against a vector w;
3. an incident reading.

The sum of readings multiplies a mask m; this is a memory
contribution (`message`). To prove audible, we construct forces and
spool threads on memory tests f. There will be local contributions
depending pointwise on m · f (reading 1), and rank-one contributions
depending on its moment as a scalar (readings 2 and 3). The message
may use only one reading, but in the implementation, local forces
need rank-one forces to balance them.
-/

variable [Latched]

/-- Sampled restored displacement. -/
def Story.reading (s : Story) (i : Node) : Input :=
  l.sample i (s.Y + s.Δ)

omit [Latched] in
theorem Story.data_reg (s : Story) : RegularOn (s.Y + s.Δ) b.dom :=
  s.response.add s.shift

theorem Story.reading_reg (s : Story) (i) : RegularOn (s.reading i) Ω :=
  sample_reg s.data_reg i

namespace Sensor

/-- Nonlocal reading. -/
def moment (w : Node → Input) (φ : Node → FieldOn AsymptoticVector3) (s : Story) (i : Node) : 𝓡 :=
  pay i (w i) (s.reading i) + pairs v g (φ i) s.team.Q

/-- Target of a primitive sensor. -/
def message (m : Node → Input) (c : AsymptoticVector3)
    (w : Node → Input) (φ : Node → FieldOn AsymptoticVector3)
    (s : Story) (i : Node) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (c ⬝ᵥ s.reading i x + moment w φ s i) • m i x

variable {m w : Node → Input} {c : AsymptoticVector3} {φ : Node → FieldOn AsymptoticVector3}

/-- The rank terms of the sensor, chosen to balance a given local
force with vector profile h. -/
structure Rank (h : Node → 𝓡 → AsymptoticVector3)
    (w : Node → Input) (φ : Node → FieldOn AsymptoticVector3)
    (H : Node → FieldOn AsymptoticVector3) (Z : Node → FieldOn Spindle) : Prop where
  force : Listening H (cost 650)
  thread : Shape .minus id r.desk Z (cost 650)
  balanced : ∀ i, ∀ t ∈ span, h i t + g.volume Ω (H i) t = 0
  ticket : ∀ s : Story, ∀ i,
    Ticket (fun p => H i p ⬝ᵥ s.Y p + plait (Z i p) (s.spool p)) (moment w φ s i)

variable [HarmonicTransfer.FarApart] [Projection]
variable {h : Node → 𝓡 → AsymptoticVector3}

omit [Latched] in
/-- Thread for auxiliary-state term, cut off for support. -/
theorem auxiliary {ψ} (p : Tested ψ (cost 646)) :
    ∃ z, Shape .minus id r.desk z (cost 650) ∧ ∀ s : Story, ∀ i, ∀ q ∈ b.dom,
      z i q ⬝ᵥ s.e q = -(tr (ψ i) q ⬝ᵥ s.e q) := by
  obtain ⟨χ, pad, one⟩ := pad_mask (ι := Node) room.core
  refine ⟨(fun i q => -(χ q.2 • tr (ψ i) q)), ?_, ?_⟩
  · refine Shape.neg ⟨(pad.bill.static.smul p.toShape.transfer_price).mono (by tfast), ?_, ?_⟩
    · intro i
      exact .of_zero fun q hq hn => by rw [(pad.inside i).zero_at hq.2 hn, zero_smul]
    · intro i t ht hn x hx
      beta_reduce
      rw [(p.waits i).transfer t ht hn x hx, smul_zero]
  · intro s i q hq
    beta_reduce
    by_cases hx : q.2 ∈ v.R
    · rw [(one _ hx).self_of_nhds, Pi.one_apply, one_smul, neg_dotProduct]
    · rw [s.inner.zero_at hq hx, dotProduct_zero, dotProduct_zero, neg_zero]

/-- Basic sampling mask. -/
abbrev Mark (w : Node → Input) := Mask r.base w (cost 548)

omit [Latched] [HarmonicTransfer.FarApart] [Projection] in
theorem src (h : Mark w) (i) : Source Ω (w i) :=
  source (h.bill.tab i).reg ((h.inside i).mono baseR)

/-- Key: rank-one contributions to cancelled-mean sensor.

We want profile H=R (sampling bell times mask w) to pick out
the moment of sampled displacement Y; also thread R against Δ,
so we actually get the moment of sampled *shifted* displacement.
And we want to test incident data Q against φ.

Change φ to ψ preserving incident pairing. By the adjoint identity,
using H=R−adj(ψ) against Y and thread −tr(ψ) against e gets the
moment for Y *plus* that incident pairing! And ψ can be chosen
to enforce the desired mean for H, namely −h to balance the
local contribution. -/
theorem rank (hh : Chime .minus h (cost 641)) (hw : Mark w)
    (hφ : Tested φ (cost 642)) :
    ∃ H Z, Rank h w φ H Z := by
  let R i (p : Event) := l.listen i p.1 • w i p.2
  have r : Listening R (cost 642) := (early.shape hw).mono (by tfast)
  have m := r.impulse
  have target : Chime .minus (fun i t => h i t + g.volume Ω (R i) t) (cost 643) :=
    ⟨(hh.bill.add m.bill).mono (by tfast),
      fun i t ht hn => by rw [hh.waits i t ht hn, m.waits i t ht hn, add_zero]⟩
  obtain ⟨ψ, p, mean, pair⟩ := balance hφ target
  obtain ⟨z, aux, e⟩ := auxiliary p
  refine ⟨fun i q => R i q + -adj (ψ i) q, fun i => bundle (z i) (R i) 0,
    (r.add p.adjoint.neg).mono (by tfast),
    aux.bundle ((r.widen (baseR.trans room.core.subset)).mono (by tfast))
      (.zero aux.bill.nonneg),
    ?_, ?_⟩
  · intro i t ht
    simp only [← sub_eq_add_neg]
    have tm := venue.span ht
    have eq : g.volume Ω (fun q => R i q - adj (ψ i) q) t =
        g.volume Ω (R i) t - g.volume Ω (adj (ψ i)) t :=
      (vie.shot tm).vol_sub openΩ ((r.payload i).source tm) ((p.adjoint.payload i).source tm)
    rw [eq, mean i t ht, ← add_sub_assoc, sub_self]
  · intro s i
    have sample := Ticket.sample s.data_reg i
      (((src hw i).static b.U).dot_right s.data_reg)
    have echo := s.adjoint (p.toShape.payload i) (p.waits i).final
    refine (sample.add (pair s i)).cancel echo ?_
    intro q hq
    simp [plait, bundle, Story.spool, Fin.sum_univ_succ, R, smul_dotProduct, add_dotProduct,
      dotProduct_add, mul_add, e s i q (sub hq)]
    abel

/-- Spatial local term to pair against sampled displacement. -/
def part (m : Node → Input) (c : AsymptoticVector3) (i : Node)
    (f : Input) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (m i x ⬝ᵥ f x) • c

omit [Latched] [HarmonicTransfer.FarApart] [Projection] in
theorem part_source (hm : Mark m) {f : Input} (hf : RegularOn f Ω) (i : Node) :
    Source Ω (part m c i f) :=
  ((src hm i).dot_right hf).smul_right (.const _)

omit [HarmonicTransfer.FarApart] [Projection] in
/-- Testing the message: local and rank-one parts. -/
theorem price (hm : Mark m) {f : Input} (hf : RegularOn f Ω) (s : Story) (i : Node) :
    pay i f (message m c w φ s i) =
      pay i (part m c i f) (s.reading i) + pay i (m i) f * moment w φ s i := by
  have r := (src hm i).dot_right hf
  rw [mul_comm]
  refine ((pic i).vol_congr ?_).trans (((shot i).vol_add openΩ
    ((part_source (c := c) hm hf i).dot_right (s.reading_reg i))
    (r.smul_left (.const (moment w φ s i)))).trans
    (congrArg (_ + ·) ((shot i).vol_smul openΩ r _)))
  intro x _
  beta_reduce
  rw [message, part, dotProduct_smul, smul_dotProduct, dotProduct_comm (f x),
    add_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

open Matrix
variable [Rules]

omit [Projection] in
/-- Local contribution (local force will be delivered later as part of a balanced pair). -/
theorem pointwise (hm : Mark m) (hc : ‖c‖ ≤ 1) :
    ∃ L, Yields .minus 0 L ∧
      ∀ (s : Story) i f, RegularOn f Ω →
      Ticket (fun p =>
          (((m i p.2 ⬝ᵥ f p.2) • (l.listen i p.1 • c)) ⬝ᵥ s.Y p) +
          plait (L i f p) (s.spool p))
        (pay i (part m c i f) (s.reading i)) := by
  have mask := (hm.widen room.base.subset).modify
    ((Bill.const ((Tab.const c).mono hc)).vecMulVec hm.bill)
    (fun _ _ e => by rw [e, vecMulVec_zero])
  obtain ⟨L, hL, e⟩ := direct 1 (mask.mono (by tfast))
  refine ⟨L, hL, fun s i f hf => ?_⟩
  refine (Ticket.sample s.data_reg i (((part_source (c := c) hm hf i).static b.U).dot_right
    s.data_reg)).congr ?_
  intro p _
  beta_reduce
  rw [e, vecMulVec_mulVec, op_smul_eq_smul, Pi.add_apply, part, dotProduct_add, mul_add,
    smul_comm _ (l.listen _ _), smul_dotProduct]
  rfl

omit [Latched] [Params] [Loom] [HarmonicTransfer.FarApart] [Projection] [Rules] in
theorem plait_smul (d : 𝓡) (w z : Spindle) :
    plait (d • w) z = d * plait w z := by
  simp [plait, smul_dotProduct, Finset.mul_sum]

/-- Our general sensor. -/
theorem audible (hm : Mark m) (hc : ‖c‖ ≤ 1) (hw : Mark w)
    (hφ : Tested φ (cost 642)) : Audible (message m c w φ) where
  source s i := (src hm i).smul_left
    (((RegularOn.const _).dot (s.reading_reg i)).add (.const _))
  make := by
    have h := early.tone _ hc
    obtain ⟨H, Z, p⟩ := rank h hw hφ
    obtain ⟨L, localOp, localTicket⟩ := pointwise hm hc
    have mask : Mask Leg.minus.mask m (cost 650) :=
      (hm.widen room.base.subset).mono (by tfast)
    refine ⟨_, _, Rules.add
      (Rules.balanced mask (h.mono (by tfast)) (p.force.widen baseInk) p.balanced)
      (Rules.add localOp (Rules.rank mask p.thread)), ?_⟩
    intro s i f hf
    rw [price hm hf]
    refine ((localTicket s i f hf).add ((p.ticket s i).mul _)).congr ?_
    intro q _
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, zero_add, castForce]
    rw [add_dotProduct, plait_add, plait_smul, smul_dotProduct (pay _ _ _), smul_eq_mul,
      add_add_add_comm, mul_add]

end Sensor

end

section

/-!
## Sensor implementation: final step
-/

namespace Sensor
open Matrix

variable {m : Node → Input}

theorem blank : Mark (fun _ _ => 0) :=
  ⟨Bill.zero.mono (Real.exp_pos _).le, fun _ => .zero⟩

theorem reverse (hm : Mark m) : Mark (fun i x => -m i x) :=
  hm.modify hm.bill.neg (fun _ _ h => by rw [h, neg_zero])

theorem silent : Tested (fun _ _ => 0) (cost 642) where
  toShape := .zero (Real.exp_pos _).le
  slope _ := by
    rw [show dot (fun _ => (0 : AsymptoticVector3)) =
      fun _ => 0 from funext fun _ => dirDerivWithin_const ..]
    exact Tab.zero.mono (Real.exp_pos _).le

theorem no_fee [Latched] (s : Story) (i) : pay i (fun _ => 0) (s.reading i) = 0 := by
  simp [pay, Shot.pairs]

theorem no_incident (s : Story) : pairs v g (fun _ => 0) s.team.Q = 0 := by
  simp [pairs, Shot.pairs, slice, intervalIntegral_const]

variable [HarmonicTransfer.FarApart]

/-! ### Incident readings -/

theorem cloak (j : Fin n) : Mark (fun i => a.cloak (i, j)) :=
  ⟨(game.budget.restrict old_leaf).pull (.prod .id (.const _)),
    fun _ => game.outer _⟩

theorem hear (j : Fin n) : Tested (fun i => a.hear (i, j)) (cost 642) where
  bill := ((game.hear.restrict plan_web.box).pull (.prod .id (.const _))).mono (by tfast)
  holds _ := game.inner _
  waits i t ht hn x hx := by
    by_contra h
    apply hn
    refine (game.buffer (i, j) (t, x) ⟨ht, hx⟩ h).trans_le (sub_le_sub_left ?_ _)
    exact le_of_not_gt fun h =>
      (not_lt_of_ge (AsymptoticField.norm_mono mesh_pos.le h.le))
        (by rw [norm_cpowN, norm_mesh]; tfast)
  slope _ := ((game.derivative _).restrict plan_web.box).mono (by tfast)

/-- Incident reading gives the term in aim beyond beta. -/
theorem incident [Latched] [Projection] [Rules] :
    Audible (fun s i => aim v g a s.c s.team i - beta s.c i) := by
  convert Audible.sum (fun j => audible (reverse (cloak j)) (c := 0) (by simp)
    blank (hear j)) Finset.univ using 1
  funext s i x
  simp only [Pi.sub_apply, aim, beta, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [message, moment, zero_dotProduct, no_fee, zero_add, zero_add, sub_smul, smul_neg]
  rw [sub_right_comm, sub_self, zero_sub]

/-! ### Displacement readings -/

/-- B frozen at the node. -/
def curl (i : Node) := slice g.B (time i)

theorem rotor : Mask r.base curl (cost 545) :=
  ⟨freeze curl_price, fun i => game.curl _ (time_mem i)⟩

theorem column (j : Fin 3) : Mark (fun i x => (curl i x).col j) :=
  (rotor.modify (rotor.bill.col j)
    (fun _ _ e => by rw [e]; rfl)).mono (by tfast)

theorem row (j : Fin 3) : Mark (fun i x => curl i x j) :=
  (rotor.modify (rotor.bill.rowApply j)
    (fun _ _ e => by rw [e]; rfl)).mono (by tfast)

variable [Latched]

/-- Observation of the shifted displacement. -/
def seen (s : Story) (i : Node) := l.see i (s.Y + s.Δ)

omit [HarmonicTransfer.FarApart] in
theorem seen_eq (s : Story) (i : Node) (x : AsymptoticVector3) :
    seen s i x = curl i x *ᵥ s.reading i x := rfl

theorem seen_source (s : Story) (i : Node) : Source Ω (seen s i) :=
  source ((rotor.bill.tab i).reg.mulVec (s.reading_reg i))
    (.of_zero fun _ hx hn => by
      rw [seen_eq, ((rotor.inside i).mono baseR).zero_at hx hn, zero_mulVec])

variable [Projection] [Rules]

/-- Minus observation, pointwise readings, writing B in columns. -/
theorem point : Audible (fun s i x => -seen s i x) := by
  convert Audible.sum (fun j => audible (reverse (column j)) (norm_asymptoticUnitVec j).le
    blank silent) Finset.univ using 1
  funext s i x
  rw [seen_eq, mulVec_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [message, moment, no_incident, no_fee, add_zero, add_zero, asymptoticUnitVec_dotProduct,
    smul_neg, op_smul_eq_smul]
  rfl

/-- Projected observation, moment readings, writing B in rows. -/
theorem projected :
    Audible (fun s i => Latch.project (time i) (seen s i)) := by
  convert Audible.sum (fun j => audible (P_mask _ (norm_asymptoticUnitVec j)) (c := 0) (by simp)
    (row j) silent) Finset.univ using 1
  funext s i x
  rw [Latch.project, mulVec_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [message, moment, no_incident, zero_dotProduct,
    zero_add, add_zero, asymptoticUnitVec, mulVec_single,
    op_smul_eq_smul, op_smul_eq_smul, one_smul]
  exact congrArg (· • _) ((shot i).vol_clm openΩ (seen_source s i)
    (ContinuousLinearMap.proj j)).symm

/-- The sensor. -/
public theorem listens : Listens := by
  unfold Listens
  convert (incident.add (point.add projected)).add held using 1
  funext s i x
  simp only [Story.goal, Latch.record, Pi.add_apply, Pi.sub_apply, seen]
  abel

end Sensor

end

end Spool.Loom

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
