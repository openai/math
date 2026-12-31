module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.Nodal.Mesh
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpacetimeVolumeAndDivergence
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Memory and replay estimate (Stability of the nodal strategy, Part 1)

Fix `[Bout]`: any run of the latch strategy `K` from `Mesh`.
That strategy attempts to maintain a target state `z` as follows.

* Subtract the contribution `B y` of the displacement from `z`: the
  remainder obeys a passive evolution + kicks (to small error).
* So set this remainder by a kick, using a recent reading of `y`.
  Save what the remainder *should be* in the memory. This can be
  passed forward and reset at the next node.
* Due to balance, there is one component that we don't try to track
  this way; we aim up to translation lifts (`inlay`).

Here, we prove `replay`: agreement (essentially) of the remainder
with the interpolated memory, since (in vacuum coordinates) the
change in remainder on each tile matches the change in memory.
The local equations and telescoping are robust: we estimate the
discrepancy in a spatial norm, given a bootstrap bound on the run,
allowing for errors and narrow pulses. This estimate says nothing
yet about the success of the aiming; that comes out of the memory
formula (`slip_price` here and ultimately `accurate` and `two_aims` in
Part 2). Part 2 will also use a continuous equation for the impulse
to control the missing component and close all budgets.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Spool.Nodal
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale] [Params]

open Loom
variable [Loom]

/-- Setup for a stability test. -/
class Bout where
  c : Contest (Pin n)
  s : Team
  d : ℝ
  trial : Trial v g a c s d
  m : Memory
  z : FieldOn AsymptoticVector3
  y : FieldOn AsymptoticVector3
  e : ℝ
  run : K.Run c s m z y e

/-! ## Finite bounds to start absorption -/

abbrev level (k) := (plain k).spatial Ω
abbrev space := level 4

section
variable {T U : Set 𝓡} {f : FieldOn AsymptoticVector3}

/-- Slices of a compactly supported family, on compact time sets, have
a uniform spatial bound in each finite order. Use three directional
derivatives as the next families in an induction on order. -/
lemma finite_price (hu : IsOpen U) (ht : KSet T) (su : T ⊆ U) (hf : Payload U Ω f) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ T, Tab (level k) (slice f t) M := by
  induction k generalizing f with
  | zero =>
    obtain ⟨R, hk, sr, hs⟩ := hf.packed
    obtain ⟨M, h⟩ := ((ht.prod hk).image
      (hf.reg.ni.mono (prod_mono su sr))).isBounded.exists_norm_le
    refine ⟨_, le_sup_left (b := M), fun t h' => ?_⟩
    have r := (hf.source (su h')).reg
    refine Tab.of_cjet rfl r le_sup_left (fun x hx _ => ⟨r.regAt (op.mem_nhds hx), ?_⟩)
    rintro (_ | _) hd
    · change ‖f (t, x)‖ ≤ _
      by_cases hm : x ∈ R
      · exact (h _ ⟨_, ⟨h', hm⟩, rfl⟩).trans le_sup_right
      · rw [(hs t (su h')).zero_at hx hm, norm_zero]; exact le_sup_left
    · exact False.elim (hd _ List.mem_cons_self)
  | succ k ih =>
    obtain ⟨A, hA, h⟩ := ih hf
    choose M nn tabs using fun i : Fin 3 => ih (hf.deriv hu op (0, asymptoticUnitVec i))
    obtain ⟨L, hL⟩ := (finite_range M).bddAbove
    have n : 0 ≤ A ⊔ L := hA.trans le_sup_left
    refine ⟨_, n, fun t h' => Tab.of_succ rfl (((h t h').level (Nat.zero_le k)).mono le_sup_left)
      (fun d hd => ?_)⟩
    have terms (i) : Tab (level k)
      (fun x => d i • dirDerivWithin univ (0, asymptoticUnitVec i) f (t, x)) (A ⊔ L) :=
      ((Tab.const _).smul (tabs i t h')).mono
        ((mul_le_of_le_one_left (nn i) ((norm_le_pi_norm d i).trans
          (width_small hd))).trans ((hL (mem_range_self i)).trans le_sup_right))
    refine (Tab.sum n (s := Finset.univ) (fun i _ => terms i)).congr op ?_
    intro x hx
    have he := hf.reg.regAt (x := (t, x)) ((hu.prod op).mem_nhds ⟨su h', hx⟩)
    refine (he.dirDerivWithin_right d).trans ?_
    have eq : (0, d) = ∑ i, d i • ((0, asymptoticUnitVec i) : Event) := by
      ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, asymptoticUnitVec, Pi.single_apply]
    rw [eq]
    simp only [dirDerivWithin, map_sum, map_smul]

end

open Bout
section
variable [Bout]

def floor := c.size ⊔ cost 623 * e

/-- Candidate gross bounds. Memory and state are priced in the
spatial norm of level 4 throughout; the lower bound absorbs input
and error at their respective exchange rates. -/
def Reserves := {A | floor ≤ A ∧
  (∀ i, Tab space (m i) A) ∧
  (∀ t ∈ span, Tab space (slice z t) A)}

/-- Smallest budget. -/
def M := sInf Reserves

lemma z_payload : b.Payload z := payload run.state run.support

lemma funded : M ∈ Reserves := by
  have ne : Reserves.Nonempty := by
    obtain ⟨A, -, ha⟩ := finite_price board.openU.isOpen kSet_Icc venue.span z_payload 4
    have fm : Payload (Index.tube Node) Ω (fun p => m (Index.tick p.1) p.2) :=
      ⟨run.store.joint, v.R, venue.inner, RΩ, fun t _ => run.inside (Index.tick t)⟩
    obtain ⟨B, -, hb⟩ := finite_price Index.isOpen_tube Index.idx_kSet Index.idx_tube fm 4
    refine ⟨floor ⊔ (A ⊔ B), le_sup_left, fun i => ?_, fun t ht =>
      (ha _ ht).mono (le_trans le_sup_left le_sup_right)⟩
    apply Tab.mono (A := B) _ (le_trans le_sup_right le_sup_right)
    rw [← Index.tick_encode i]
    exact hb _ (Index.mem i)
  exact ⟨le_csInf ne (fun _ h => h.1), fun i => Tab.sInf ne (fun _ h => h.2.1 i),
    fun _ ht => Tab.sInf ne (fun _ h => h.2.2 _ ht)⟩

lemma lowest {A} (h : A ∈ Reserves) : M ≤ A :=
  csInf_le ⟨floor, fun _ h => h.1⟩ h

lemma size_M : c.size ≤ M := le_trans le_sup_left funded.1
lemma err_M : cost 623 * e ≤ M := le_trans le_sup_right funded.1

lemma M_nn : 0 ≤ M := trial.contest.nonneg.trans size_M
lemma d_nn : 0 ≤ d := trial.sizes.1

/-- Sharp error scale (still proportional to the bootstrap size). -/
abbrev dust := (cost 605)⁻¹ * M

/-- Bulk target. -/
def load := dust ⊔ d

lemma dust_le : dust ≤ load := le_sup_left
lemma d_le : d ≤ load := le_sup_right
lemma load_nn : 0 ≤ load := d_nn.trans d_le

lemma m_base (i) : Tab space (m i) M := funded.2.1 _
lemma z_base {t} (ht : t ∈ span) : Tab space (slice z t) M := funded.2.2 _ ht

abbrev err := Classical.choose run.momentum

lemma err_price : Tab ((plain 4).box b) err e := (Classical.choose_spec run.momentum).1

end

/-! ## Common background estimates -/

variable {t u : 𝓡}

lemma photo (ht : t ∈ span) : (g.shot t).OK Ω := vie.shot (venue.span ht)

lemma dom (ht : t ∈ span) {x} (hx : x ∈ Ω) : (t, x) ∈ b.dom := ⟨venue.span ht, hx⟩

omit [Loom] in
lemma between_span (hu : u ∈ span) (ht : t ∈ span) : uIcc u t ⊆ span :=
  ordConnected_Icc.uIcc_subset hu ht

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] {f : FieldOn E} {A : ℝ}

lemma at_time (hf : Tab ((plain 4).box b) f A) (ht : t ∈ span) :
    Tab space (slice f t) A :=
  hf.slice (venue.span ht) ht

/-- An increment budget from pricing the derivative along the intervening slices. -/
lemma increment [ModelVectorSpace E E₀] (hf : RegularOn f b.dom) (hu : u ∈ span) (ht : t ∈ span)
    (h : ∀ r ∈ uIcc u t, Tab space (slice (dot f) r) A) :
    Tab space (slice f t - slice f u) (‖t - u‖ * A) :=
  (Tab.interval_of_slice board (hf.cds_univ board.isOpen [(1, 0)]) (venue.span hu)
    (venue.span ht) h).congr op fun _ hx =>
      (interval_eq_sub board hf (venue.span hu) (venue.span ht) hx (fun _ _ => rfl)).symm

lemma norm_vol [ModelVectorSpace E E₀] (ht : t ∈ span)
    {w : AsymptoticVector3 → E} (hs : Source Ω w) (h : Tab space w A) :
    ‖(g.shot t).vol Ω w‖ ≤ cost 545 ^ 3 * A :=
  (photo ht).norm_vol openΩ hs (Real.exp_pos _).le h.nonneg
    (fun _ hx => day.rate.Y.norm (dom ht hx) (span_wide ht)) (fun _ hx => h.norm hx trivial)

end

abbrev G : FieldOn AsymptoticMatrix3 := fun p => (g.L p).G

section
open Drum.Gives
variable [HarmonicTransfer.FarApart]

omit [Loom] in
lemma plan_plain : plan.Gives (plain 4) := design_plain (by trop)

lemma lamp (ht : t ∈ span) : Tab space (slice g.L t) (cost 545) :=
  at_time (day.rate.L.restrict sunny_plain.box) ht

lemma atAv (ht : t ∈ span) : Tab space (slice g.Av t) (cost 545) := (lamp ht).fst.snd
lemma atV (ht : t ∈ span) : Tab space (slice g.V t) (cost 545) := (lamp ht).fst.fst

lemma atG (ht : t ∈ span) : Tab space (slice G t) (cost 546) :=
  (atV ht).adjugate.transpose.mono (by trop)

lemma atP (ht : t ∈ span) : Tab space (slice a.P t) (cost 548) :=
  at_time (game.price.restrict plan_plain.box) ht

lemma atB (ht : t ∈ span) : Tab space (slice g.B t) (cost 545) :=
  let p := at_time (day.rate.A.restrict sunny_plain.box) ht
  (p.transpose.sub p).mono (le_of_eq (max_self _))

lemma dotV (ht : t ∈ span) : Tab space (slice (dot g.V) t) (cost 546) :=
  (((atAv ht).matMul (atV ht)).congr op
    (fun _ hx => (vie.D_V board (dom ht hx)).eqn)).mono (by trop)

lemma dotB (ht : t ∈ span) : Tab space (slice (dot g.B) t) (cost 546) :=
  ((((atAv ht).matMul (atB ht)).add ((atB ht).matMul (atAv ht))).neg.congr op
    (fun _ hx => (vie.D_B board (dom ht hx)).eqn)).mono (by trop)

end

/-! ## Sampling estimate -/

/-- On any subinterval, approximate the pulse integral by a single
sample multiplied by the increment of the step function: price the
spatial error by the norm of the difference from this sample on the
pulse. Differentiate under the integral sign and use the centered
estimate; pulse height and width cancel. -/
lemma pulse_estimate (hu : u ∈ span) (ht : t ∈ span)
    {f : FieldOn AsymptoticVector3} (hf : RegularOn f b.dom)
    {w : AsymptoticVector3 → AsymptoticVector3} (hw : RegularOn w Ω)
    (a : 𝓡) {A} (hA : 0 ≤ A)
    (close : ∀ r ∈ uIcc u t, pulse a r ≠ 0 → Tab space (slice f r - w) A) :
    Tab space (interval u t (fun p => pulse a p.1 • f p) -
      (rise a t - rise a u) • w) A := by
  let j p := pulse a p.1 • (f p - w p.2)
  have rp := pulse_regular a
  have subI := board.interval.uIcc_subset (venue.span hu) (venue.span ht)
  have hj : RegularOn j b.dom :=
    (rp.after RegularOn.id.fst).smul (hf.sub (hw.comp RegularOn.id.snd (fun _ hp => hp.2)))
  suffices Tab space (interval u t j) A by
    refine this.congr op fun x hx => ?_
    have rn := rp.ni.mono (subset_univ (uIcc u t))
    rw [Pi.sub_apply, Pi.smul_apply, ← pulse_vector, interval,
      ← intervalIntegral_sub (rn.smul ((reg_column hf hx).ni.mono subI)) (rn.smul (.const _))]
    exact intervalIntegral_congr fun _ _ => (smul_sub _ _ _).symm
  have reg := reg_interval board hj (venue.span hu) (venue.span ht)
  refine ⟨reg, hA, fun _ hx _ => .of_bound (reg.regAt (op.mem_nhds hx)) (fun _ _ h₁ h₂ h₃ => ?_)⟩
  rw [cds_interval board hj (venue.span hu) (venue.span ht) hx]
  refine norm_intervalIntegral_le_of_center ((reg_column (reg_cds_slice board hj _) hx).ni.mono subI)
    a fun r hr => ?_
  suffices ∃ B, Tab space (slice j r) B ∧ ‖r - a‖ * B ≤ A by
    obtain ⟨_, bnd, h⟩ := this
    exact (mul_le_mul_of_nonneg_left ((bnd.pass _ hx trivial).bound _ _ h₁ h₂ h₃)
      (norm_nonneg _)).trans h
  by_cases he : pulse a r = 0
  · refine ⟨0, Tab.zero.congr op (by intro x _; simp [slice, j, he]), by simpa⟩
  refine ⟨_, (Tab.const (pulse a r)).smul (close r hr he), ?_⟩
  trop [pulse_narrow he, pulse_size a r, hA]

/-!
## Equations on a tile

At each step, `incoming` is the carried previous memory, zero at
the first decision; the effective kick is new memory minus incoming,
projected to zero mean and played on that decision's pulse.
The amount projected out is charged only at the error scale,
because the held signal replicates the incoming mean exactly
across the listen pulse.

Here volume means are taken in shot coordinates.
-/

abbrev Profile := AsymptoticVector3 → AsymptoticVector3

/-- A lift, at one time. -/
abbrev inlay (t : 𝓡) (w : AsymptoticVector3) : Profile := fun x => a.P (t, x) *ᵥ w
abbrev μ (t) (f : Profile) := (g.shot t).vol Ω f

section
variable {f q : Profile}

lemma μ_zero (t) : μ t 0 = 0 := Shot.vol_zero _ _

lemma μ_inlay (ht : t ∈ span) (w) : μ t (inlay t w) = w :=
  game.mean t ht w

lemma μ_add (ht : t ∈ span) (hf : Source Ω f) (hq : Source Ω q) :
    μ t (f + q) = μ t f + μ t q := (photo ht).vol_add openΩ hf hq

lemma μ_sub (ht : t ∈ span) (hf : Source Ω f) (hq : Source Ω q) :
    μ t (f - q) = μ t f - μ t q := (photo ht).vol_sub openΩ hf hq

lemma μ_smul (ht : t ∈ span) (hf : Source Ω f) (r : 𝓡) :
    μ t (r • f) = r • μ t f := (photo ht).vol_smul openΩ hf r

abbrev offset i f := inlay (time i) (μ (time i) f)

lemma offset_zero (i) : offset i 0 = 0 := by
  funext x
  rw [offset, μ_zero, inlay, Matrix.mulVec_zero]
  rfl

variable [HarmonicTransfer.FarApart]

lemma tab_inlay (ht : t ∈ span) (w) : Tab space (inlay t w) (cost 548 * ‖w‖) :=
  (atP ht).mulVec (Tab.const _)

lemma inlay_source (ht : t ∈ span) (w) : Source Ω (inlay t w) :=
  (source (atP ht).reg ((game.lift _ (venue.span ht)).mono baseR)).map
    (tab_inlay ht w).reg (fun x _ e => by
      unfold slice at e
      rw [inlay, e, Matrix.zero_mulVec])

end

variable [Bout] {i : Node}
section

abbrev intended := aim v g a c s

lemma aim_mean (i) :
    Source Ω (intended i) ∧ μ (time i) (intended i) = 0 := by
  let r j := c.signal (i, j) - pairs v g (a.hear (i, j)) s.Q
  have h j := source (game.budget.store.slice (i, j)) ((game.outer (i, j)).mono baseR)
  have hs j := (h j).smul_left (RegularOn.const (r j))
  refine ⟨.sum fun j _ => hs j, ((photo (time_span i)).vol_sum openΩ (fun j _ => hs j)).trans ?_⟩
  exact Finset.sum_eq_zero fun j _ => ((photo (time_span i)).vol_smul openΩ (h j) _).trans (by
    rw [show (pic i).vol Ω (a.cloak (i, j)) = 0 from game.meanFree (i, j), smul_zero])

lemma m_source (i) : Source Ω (m i) := source (run.store.slice i) (run.inside i)

abbrev sent (i) := K.transport i (m i)
abbrev incoming (i) := sent (prev i)

lemma sent_last : sent last = 0 := by
  funext x
  simp [sent, Latch.transport, K]

lemma inc_first : incoming first = 0 := by rw [incoming, prev_first, sent_last]

variable [HarmonicTransfer.FarApart]

lemma incoming_bill : Bill space incoming (cost 548 * M) :=
  ((valid.movement.restrict plan_plain.spatial).mulVec ⟨run.store, m_base⟩).pull change_prev

lemma inc_source (i) : Source Ω (incoming i) :=
  (m_source (prev i)).map (incoming_bill.store.slice i) (fun _ _ h => by
    rw [incoming, sent, Latch.transport, h, Matrix.mulVec_zero])

abbrev obs (i) := K.see i y

/-- Translation rate retained in the memory after observation. -/
def credit (i) := μ (time i) (obs i) + μ (time i) (incoming i)

/-- Error in the prescription of memory: if the hold delivers
the previous mean, the only loss is the memory equation error. -/
def slip (i) := m i + obs i - intended i - inlay (time i) (credit i)

lemma obs_source (i) : Source Ω (obs i) := by
  have hs := reg_interval board
    (((valid.ear.store.slice i).comp RegularOn.id.fst (fun _ h => h.1)).smul run.displacement)
    start_mem finish_mem
  have hg := source (atB (time_span i)).reg ((game.curl _ (time_mem i)).mono baseR)
  exact hg.map (hg.reg.mulVec hs) fun _ _ h => by
    unfold slice at h
    rw [obs, Latch.see, h, Matrix.zero_mulVec]

lemma slip_source (i) : Source Ω (slip i) :=
  (((m_source i).add (obs_source i)).sub (aim_mean i).1).sub (inlay_source (time_span i) _)

/-! ## Reading the hold -/

lemma on_air (h : listen i t ≠ 0) (x) :
    K.held m (t, x) = offset i (incoming i) x := by
  change total (fun j => hold j t • offset (after j) (sent j) x) = _
  rw [total_single (prev i)]
  · by_cases hi : i = first
    · rw [hi, prev_first, sent_last, inc_first, offset_zero, offset_zero]
      exact smul_zero _
    · rw [holds hi h, one_smul, after_prev hi]
  · intro j hj
    rw [show hold j t = 0 from ?_, zero_smul]
    by_contra ne
    obtain ⟨a, b⟩ := isolated ne h
    exact hj (by rw [← b, prev_after a])

lemma sampling (i) :
    K.sample i (K.held m) = offset i (incoming i) := by
  funext x
  change intervalIntegral start finish (fun t => listen i t • K.held m (t, x)) = _
  trans intervalIntegral start finish (fun t => listen i t • offset i (incoming i) x)
  · refine intervalIntegral_congr fun t _ => ?_
    by_cases h : listen i t = 0
    · simp [h]
    · rw [on_air h]
  · unfold listen
    rw [pulse_vector, listen_mass, one_smul]

lemma slip_price (i) : Tab space (slip i) e := by
  refine (run.memory i).congr op fun x _ => ?_
  rw [Latch.record, sampling]
  change (m i x + obs i x - intended i x) - inlay (time i) (credit i) x =
    m i x - (intended i x - (obs i x - offset i (obs i) x) + offset i (incoming i) x)
  unfold credit offset inlay
  rw [Matrix.mulVec_add]
  abel

/-- Net change in memory. -/
abbrev jump i := m i - incoming i

abbrev waste i := offset i (jump i)

/-- The delivered field (before scaling by the pulse). -/
abbrev delivery i := jump i - waste i

lemma jump_source (i) : Source Ω (jump i) := (m_source i).sub (inc_source i)
lemma waste_source (i) : Source Ω (waste i) := inlay_source (time_span i) _
lemma delivery_source (i) : Source Ω (delivery i) := (jump_source i).sub (waste_source i)

lemma delivery_free (i) : μ (time i) (delivery i) = 0 := by
  rw [delivery, μ_sub (time_span i) (jump_source i) (waste_source i),
    waste, offset, μ_inlay (time_span i), sub_self]

/-- The mean of the kick that would implement the memory change
is already cheap, by the memory equation. -/
lemma lost (i) : μ (time i) (jump i) = μ (time i) (slip i) := by
  have ht := time_span i
  have h : Source Ω (m i + obs i) := (m_source i).add (obs_source i)
  have h' : Source Ω (m i + obs i - intended i) := h.sub (aim_mean i).1
  rw [jump, slip, μ_sub ht (m_source i) (inc_source i),
    μ_sub ht h' (inlay_source ht _), μ_inlay ht, μ_sub ht h (aim_mean i).1, (aim_mean i).2,
    μ_add ht (m_source i) (obs_source i), credit]
  abel

lemma waste_price (i) : Tab space (waste i) (cost 549 * e) := by
  have h := norm_vol (time_span i) (slip_source i) (slip_price i)
  change ‖μ (time i) (slip i)‖ ≤ _ at h
  rw [waste, offset, lost]
  exact (tab_inlay (time_span i) _).mono (by trop [h, run.nonneg])

/-! ## Kicks on the tile -/

omit [Bout] [Loom] [HarmonicTransfer.FarApart] in
lemma sparse_varies (f : Node → AsymptoticVector3) (i : Node) (single : ∀ j, j ≠ i → f j = 0) :
    Varies f := by
  classical
  rw [show f = fun j => if j = i then f i else 0 by
    funext j
    split
    · subst j; rfl
    · exact single j ‹_›]
  exact (sel i).branch_ite (.const _) (.const _)

abbrev kicks := K.kicks m

omit [HarmonicTransfer.FarApart] in
lemma silent (ht : t ∈ dawnSpan) : slice kicks t = 0 := by
  funext x
  unfold slice kicks Latch.kicks Latch.toss Latch.now
  have h : ∀ j, K.kick j t = 0 := kick_dawn ht
  simp [h, total_zero]

/-- The latch's hyperfinite formula resolves into a single delivery
on each tile. Split before summing, since a node contributes to two
different deliveries. -/
lemma plays (ht : t ∈ tile i) :
    slice kicks t = kick i t • delivery i := by
  funext x
  let play (j : Node) (f : Profile) := kick j t • (f x - offset j f x)
  let plus j := play j (m j)
  let minus j := play (after j) (sent j)
  have mute j (ne : j ≠ i) (f) : play j f = 0 := by
    have h : kick j t = 0 := not_ne_iff.mp fun hn => ne (kick_unique ht hn)
    simp [play, h]
  have bz j : play j 0 = 0 := by unfold play; rw [offset_zero, sub_self, smul_zero]
  have hp : ∀ j, j ≠ i → plus j = 0 := fun j ne => mute j ne _
  have hm : ∀ j, j ≠ prev i → minus j = 0 := by
    intro j ne
    by_cases h : j = last
    · unfold minus
      rw [h, sent_last, bz]
    exact mute _ (fun e => ne (by rw [← e, prev_after h])) _

  have eq : minus (prev i) = play i (incoming i) := by
    unfold minus
    by_cases h : i = first
    · rw [h, prev_first, sent_last, inc_first, bz, bz]
    · rw [after_prev h]
  change total (fun j => plus j - minus j) = play i (jump i)
  rw [total_sub (sparse_varies _ _ hp) (sparse_varies _ _ hm),
    total_single _ hp, total_single _ hm, eq]
  unfold plus play offset inlay jump
  rw [μ_sub (time_span i) (m_source i) (inc_source i), Pi.sub_apply, Matrix.mulVec_sub,
    ← smul_sub, sub_sub_sub_comm]

lemma kicks_free (ht : t ∈ span) :
    Source Ω (slice kicks t) ∧ μ t (slice kicks t) = 0 := by
  rcases cover ht with h | ⟨i, h⟩
  · rw [silent h]
    exact ⟨Source.zero, μ_zero t⟩
  rw [plays h]
  refine ⟨(delivery_source i).smul_left (.const _), ?_⟩
  have he : μ t (delivery i) = 0 :=
    (vie.vol_eq board (venue.span ht) (time_mem i) _).trans (delivery_free i)
  rw [μ_smul ht (delivery_source i), he, smul_zero]

end

/-!
## Telescoping defects

In pulled vacuum coordinates, state minus rotational displacement
moves only by the kicks and errors. Across a tile the kick accumulates
the change of memory, to small error. Thus at a decision time the
difference between pulled remainder and pulled incoming memory is
tiny (`defect_bound`). Across a tile we have an accurate interpolation.
-/

open Matrix

lemma momentum {p} (hp : p ∈ b.slab span) :
    dot z p + g.Av p *ᵥ z p =
      g.B p *ᵥ g.vo Ω s.Q z p + kicks p + err p :=
  (Classical.choose_spec run.momentum).2.2 p hp

/-- State minus rotational displacement. -/
def remnant : FieldOn AsymptoticVector3 := fun p => z p - g.B p *ᵥ y p

/-- Pulling to the vacuum frame. -/
abbrev pull (t : 𝓡) (f : Profile) : Profile :=
  fun x => (g.V (t, x))ᵀ *ᵥ f x

abbrev path : FieldOn AsymptoticVector3 := fun p => (g.V p)ᵀ *ᵥ remnant p

lemma path_reg : RegularOn path b.dom :=
  vie.regV.transpose.mulVec (run.state.sub (vie.regB.mulVec run.displacement))

lemma path_deriv {p} (hp : p ∈ b.slab span) :
    dot path p = (g.V p)ᵀ *ᵥ (kicks p + err p) := by
  have h := Loom.sub hp
  refine (vie.D_pull board h (z := remnant) ?_).eqn
  have hy := (board.dot_at run.displacement h).of_eq (run.kinematics p hp)
  refine ((board.dot_at run.state h).sub (vie.twist board h hy)).of_eq ?_
  rw [remnant, mulVec_sub, eq_sub_of_add_eq (momentum hp)]
  abel

/-! ### Memory coordinates -/

abbrev outgoing i := pull (time i) (m i)
abbrev arriving i := pull (time i) (incoming i)

omit [Bout] in
lemma undo (ht : t ∈ span) {x} (hx : x ∈ Ω) :
    slice G t x * (g.V (t, x))ᵀ = 1 :=
  (vie.spot _ (dom ht hx)).lamp.GV

/-- Passing the memory to the next tile is exact in pulled coordinates. -/
lemma carry_pull (hi : i ≠ last) : EqOn (arriving (after i)) (outgoing i) Ω := by
  classical
  intro x hx
  have h : (g.V (time (after i), x))ᵀ * (g.L (time (after i), x)).G = 1 :=
    mul_eq_one_comm.mp (undo (time_span (after i)) hx)
  have e : K.carry i = shift i := ite_eq_right hi
  rw [arriving, incoming, prev_after hi, pull, sent, Latch.transport, e, shift,
    mulVec_mulVec, ← Matrix.mul_assoc, h, one_mul]

lemma arriving_first : arriving first = 0 := by
  funext x
  rw [arriving, inc_first, pull, Pi.zero_apply, mulVec_zero]

lemma jump_pull (i) :
    pull (time i) (jump i) = outgoing i - arriving i := by
  funext x
  rw [pull, jump, Pi.sub_apply, mulVec_sub]
  rfl

/-! ### Local comparison -/

variable [HarmonicTransfer.FarApart]

abbrev tiny := (cost 615)⁻¹ * M

/-- Remainder when integrating a local formula for the pulled kicks. -/
lemma driven (hu : u ∈ span) (ht : t ∈ span)
    {f : FieldOn AsymptoticVector3} (hf : RegularOn f b.dom)
    (rep : ∀ r ∈ uIcc u t, ∀ x, (g.V (r, x))ᵀ *ᵥ kicks (r, x) = f (r, x)) :
    Tab space (slice path t - slice path u - interval u t f) tiny := by
  let error p := (g.V p)ᵀ *ᵥ err p
  have he : RegularOn error b.dom := vie.regV.transpose.mulVec err_price.reg
  have h := between_span hu ht
  have sub := h.trans venue.span
  have p := Tab.interval_of_slice board he (venue.span hu) (venue.span ht) (fun r hr =>
    (atV (h hr)).transpose.mulVec (at_time err_price (h hr)))
  refine (p.mono (by trop [span_small hu, span_small ht, err_M, M_nn])).congr op ?_
  intro x hx
  refine sub_eq_of_eq_add' ?_
  refine (interval_eq_sub (f := f + error) board path_reg (venue.span hu) (venue.span ht)
    hx (fun r hr => ?_)).symm.trans
      (intervalIntegral_add ((reg_column hf hx).ni.mono sub) ((reg_column he hx).ni.mono sub))
  rw [path_deriv (p := (r, x)) ⟨h hr, hx⟩, mulVec_add, rep r hr]
  rfl

omit [Bout] in
lemma pull_change (hu : u ∈ span) (ht : t ∈ span) {f : Profile} {A}
    (pf : Tab space f A) :
    Tab space (pull t f - pull u f) ((‖t - u‖ * cost 546) * A) := by
  have p := increment vie.regV hu ht (fun _ hr => dotV (between_span hu ht hr))
  refine (p.transpose.mulVec pf).congr op ?_
  intro x _
  beta_reduce
  rw [Pi.sub_apply, Pi.sub_apply, transpose_sub, sub_mulVec]
  rfl

lemma close_jump (ht : t ∈ span) (h : kick i t ≠ 0) :
    Tab space (pull t (delivery i) - pull (time i) (jump i)) tiny := by
  have p := pull_change (f := jump i) (time_span i) ht ((m_base i).sub (incoming_bill.tab i))
  have q := (atV ht).transpose.mulVec (waste_price i)
  refine ((p.sub q).mono (by trop [kick_narrow h, err_M, M_nn])).congr op ?_
  intro x _
  change (slice g.V t x)ᵀ *ᵥ (jump i x - waste i x) - _ =
    (pull t (jump i) x - _) - _
  rw [mulVec_sub, sub_right_comm]
  rfl

/-- Increment on a tile = weight × change in memory, to
per-tile accuracy `tiny` (paying for pulse width and run errors). -/
lemma across (ht : t ∈ tile i) :
    Tab space (slice path t - slice path (time i) - weight i t • pull (time i) (jump i))
      tiny := by
  let f p := (g.V p)ᵀ *ᵥ delivery i p.2
  have hf : RegularOn f b.dom :=
    vie.regV.transpose.mulVec ((delivery_source i).reg.comp RegularOn.id.snd (fun _ h => h.2))
  have hw : RegularOn (pull (time i) (jump i)) Ω :=
    (atV (time_span i)).reg.transpose.mulVec (jump_source i).reg
  have ts := tile_sub i ht
  have p := driven (time_span i) ts (((pulse_regular (later i)).after RegularOn.id.fst).smul hf)
    (fun r hr x => by
      change _ *ᵥ slice kicks r x = _
      rw [plays ((tile_ord i).uIcc_subset (left_mem i) ht hr), Pi.smul_apply, mulVec_smul]
      rfl)
  have q := pulse_estimate (time_span i) ts hf hw (later i) p.nonneg
    (fun _ hr => close_jump (between_span (time_span i) ts hr))
  rw [show rise (later i) (time i) = 0 from weight_start i, sub_zero] at q
  exact ((p.add q).mono (max_le le_rfl le_rfl)).congr op (fun _ _ => (sub_add_sub_cancel ..).symm)

/-! ## Defect -/

/-- Error comparing the path at a decision to the memory carried in. -/
def defect i := slice path (time i) - arriving i

lemma defect_store : Store Ω defect :=
  ((Store.const path_reg).atTime time_varies time_mem).sub
    ((((Store.const vie.regV.transpose).atTime time_varies time_mem).joint).mulVec
      incoming_bill.store.joint)

lemma defect_init : Tab space (defect first) tiny := by
  have p := driven start_span (time_span first)
    (RegularOn.const (0 : AsymptoticVector3)) fun r hr x => by
    change _ *ᵥ slice kicks r x = _
    rw [uIcc_of_le (time_span first).1] at hr
    rw [silent hr, Pi.zero_apply, mulVec_zero]
  refine p.congr op fun x hx => ?_
  have init : slice path start x = 0 := by
    rw [slice, path, remnant, (run.initial x hx).1, (run.initial x hx).2, mulVec_zero,
      sub_zero, mulVec_zero]
  simp [defect, arriving_first, init, interval]

lemma defect_step (hi : i ≠ last) : Tab space (defect (after i) - defect i) tiny := by
  have p := across (right_mem i)
  rw [weight_end, one_smul, jump_pull, right, ite_eq_right hi] at p
  refine p.congr op fun x hx => ?_
  simp only [defect, Pi.sub_apply, carry_pull hi hx]
  exact sub_sub_sub_comm ..

/-- The previous two estimates telescope. The joint regularity in
`defect_store` justifies doing so even though the number of steps
is an infinite integer. -/
lemma defect_bound (i) : Tab space (defect i) dust :=
  (telescope op defect_store defect_init (fun _ => defect_step) i).mono
    (by trop [norm_size_node, M_nn])

/-! ## Interpolate the memory -/

/-- Interpolate from y to x using the progress weight on a tile. -/
abbrev blend {E : Type} [AddCommMonoid E] [Module 𝓡 E]
    (i) (t) (x y : E) :=
  weight i t • x + (1 - weight i t) • y

section
omit [Bout] [Loom] [HarmonicTransfer.FarApart]
variable {E : Type} [AddCommGroup E] [Module 𝓡 E]

lemma other_price i t : ‖1 - weight i t‖ ≤ 1 := by trop [weight_price i t]

lemma blend_same (x : E) : blend i t x x = x := by
  rw [blend, ← add_smul, add_sub_cancel, one_smul]

lemma blend_sub (x y w v : E) :
    blend i t (x - y) (w - v) = blend i t x w - blend i t y v := by
  unfold blend
  rw [smul_sub, smul_sub, sub_add_sub_comm]

end

section
omit [Bout] [HarmonicTransfer.FarApart]

lemma blend_price (i) (t) {A} {f h : Profile} (x : Tab space f A) (y : Tab space h A) :
    Tab space (blend i t f h) A :=
  (((Tab.const _).smul x).add ((Tab.const _).smul y)).mono (max_le
    (mul_le_of_le_one_left x.nonneg (weight_price i t))
    (mul_le_of_le_one_left y.nonneg (other_price i t)))

lemma pull_blend (x y : Profile) :
    pull t (blend i t x y) = blend i t (pull t x) (pull t y) := by
  funext v
  rw [pull, blend, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, mulVec_add, mulVec_smul, mulVec_smul]
  rfl

end

open Classical in
abbrev prior (i : Node) : Profile := if i = first then 0 else m (prev i)

lemma pull_interp (ht : t ∈ tile i) :
    Tab space (slice path t - blend i t (outgoing i) (arriving i)) dust := by
  have p := across ht
  rw [jump_pull] at p
  rw [show _ - blend i t _ _ = (slice path t - slice path (time i) -
    weight i t • (outgoing i - arriving i)) + defect i from ?_]
  · exact (p.add (defect_bound i)).mono (by trop [M_nn])
  unfold blend defect
  rw [sub_smul, one_smul, smul_sub]
  abel

lemma outgoing_close (ht : t ∈ span) (h : ‖t - time i‖ ≤ ‖mesh‖) :
    Tab space (pull t (m i) - outgoing i) dust :=
  (pull_change (time_span i) ht (m_base i)).mono (by trop [h, M_nn])

lemma arriving_close (ht : t ∈ tile i) :
    Tab space (pull t (prior i) - arriving i) dust := by
  unfold prior
  split
  · subst i
    rw [arriving_first, sub_zero]
    refine (Tab.zero.mono (by trop [M_nn])).congr op ?_
    intro x _
    rw [pull, Pi.zero_apply, mulVec_zero]
  · next ne =>
      have h := carry_pull (prev_ne ne)
      rw [after_prev ne] at h
      exact (outgoing_close (tile_sub i ht) (near_prev ht ne)).congr op
        (fun _ hx => congrArg (_ - ·) (h hx))

/-- On a tile, state minus rotational displacement tracks
the memory, interpolating from the prior value (zero if at the
first node). Indeed the pulled version follows from `across` and
the telescoped defect estimate; the change in vacuum frame
across a tile is small by mesh size. -/
theorem replay (ht : t ∈ tile i) :
    Tab space (slice remnant t - blend i t (m i) (prior i)) (cost 546 * dust) := by
  have ts := tile_sub i ht
  have p := blend_price i t (outgoing_close ts (near ht)) (arriving_close ht)
  rw [blend_sub, ← pull_blend] at p
  have q : Tab space (slice path t - pull t (blend i t (m i) (prior i))) dust :=
    (((pull_interp ht).sub p).mono (max_le le_rfl le_rfl)).congr op
      (fun _ _ => (sub_sub_sub_cancel_right ..).symm)
  refine ((atG ts).mulVec q).congr op fun x hx => ?_
  beta_reduce
  simp only [Pi.sub_apply, slice, path, pull]
  rw [← mulVec_sub, mulVec_mulVec, show G (t, x) * _ = 1 from undo ts hx, one_mulVec]

end PressureFeedback.PressureLaw.Spool.Nodal

end

end OAI.MathematicalPhysics.NavierStokes
