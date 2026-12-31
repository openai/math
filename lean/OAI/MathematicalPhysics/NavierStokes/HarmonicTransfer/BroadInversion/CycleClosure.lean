module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Power
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Shift
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Jac.obiForceAndResponseMoments

/-!
# Closing the cycle

## Angular lookup

Waking packets in a mode pair correspond exactly to the physical
`Pair` predicate. In one direction, read off the pair coefficients
directly. For the other, freeze spacetime and y at an arbitrary
point. The frozen packets (with *constant* coefficients) are still
recovered by playback, since the temporal labels here are all zero.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion

open Analysis.AsymptoticField
open scoped FastPack

section

open Set
open Bridge hiding mode

variable [Scale] {a : ℤ} {d : ℚ} {f : Ypk} {w : Width}

private abbrev duo (i : Label) (g : Bool → TrigonometricField ySlab) : Ypk :=
  Pack.single i (g false) + Pack.single (-i) (g true)

private theorem play_duo (g) :
    EqOn (deckY.play (duo (Label.shift a d) g))
      (pairSum a d (fun e => g e)) physY.dom := by
  intro x hx
  rw [duo, map_add, deckY.play_single, deckY.play_single, TrigonometricField.add_apply,
    deckY.voice_apply _ _ hx, deckY.voice_apply _ _ hx]
  rfl

/-! ### Freezing -/

private theorem tc {i : Label} (hi : i.low) (z : 𝓒) :
    TrigonometricField.TSlow .wide i (TrigonometricField.const (b := ySlab) z) := by
  rw [TrigonometricField.TSlow, TrigonometricField.tenv_zero_freq hi.ω_eq]
  exact .const (fun _ _ => Width.wide.tRate_pos.le) _

private def ice (s : BandPt) (f : Ypk) : Ypk :=
  Pack.map ((algebraMapCLM 𝓒 (TrigonometricField ySlab)).comp (TrigonometricField.evL s)) f

private theorem frozen (s : BandPt) (h : f ∈ waking w) :
    Packet.TSlow .wide (ice s f) := by
  intro i
  by_cases hi : i.low
  · exact tc hi (f i s)
  rw [ice, Pack.map_apply, Packet.wake_tl h.1.macro h.2 hi, map_zero]
  exact .zero

private theorem play_ice {s} (hs : s ∈ ySlab.dom) (f : Ypk)
    {x : YPt} (hx : x ∈ physY.dom) :
    deckY.play (ice s f) x = deckY.play f (placeY s x.θ x.ψ) :=
  (deckY.hasSum_play_apply (ice s f) hx).unique (deckY.hasSum_play_apply f
    (x := placeY s x.θ x.ψ) (placeY_mem.mpr hs))

private theorem mode_pair (h : f ∈ waking w)
    (p : Pair a d (Packet.playY f)) : mode (Label.shift a d) f := by
  intro l h₁ h₂
  refine TrigonometricField.ext fun s hs => ?_
  let i := Label.shift a d
  have low : i.low := rfl
  have low' : Label.low (-i) := Label.low_neg.mpr low
  let g e := TrigonometricField.const (b := ySlab) (extract a d (Packet.playY f) e s)
  have slow : Packet.TSlow .wide (duo i g) :=
    (Packet.TSlow.single (tc low _)).add (.single (tc low' _))
  have eq : ice s f = duo i g := by
    apply (deckY.play_inj (frozen s h) slow).mp
    refine TrigonometricField.ext fun x hx => ?_
    rw [play_ice hs _ hx, play_duo g hx]
    exact p.hasPair.eq (placeY_mem.mpr hs)
  change ice s f l s = _
  rw [eq, duo, Pack.add_apply, Pack.single_of_ne h₁, Pack.single_of_ne h₂, add_zero]

/-! ### From mode to pair -/

private def entry (f : Ypk) (i : Label) (e : Bool) :=
  if e = true ∧ -i = i then 0 else f (sign e i)

private theorem from_entry {i} (m : mode i f) : duo i (entry f i) = f := by
  refine Pack.ext fun j => ?_
  rw [duo, Pack.add_apply]
  by_cases h : j = i
  · rw [h, Pack.single_self]
    change f i + _ = _
    by_cases d : -i = i
    · rw [entry, ite_eq_left ⟨rfl, d⟩, d, Pack.single_self, add_zero]
    · rw [Pack.single_of_ne (Ne.symm d), add_zero]
  rw [Pack.single_of_ne h, zero_add]
  by_cases h' : j = -i
  · subst j
    rw [Pack.single_self, entry, ite_eq_right (fun z => h z.2)]
    rfl
  · rw [Pack.single_of_ne h', m j h h']

private theorem record (h : f ∈ waking w) (m : mode (Label.shift a d) f) :
    HasPair a d (Packet.playY f) (fun e => entry f (Label.shift a d) e) where
  field e := by
    unfold entry
    split
    · exact .zero
    · exact wake_field h _
  eq := by
    have p := play_duo (a := a) (d := d) (entry f (Label.shift a d))
    rw [from_entry m] at p
    exact p
  mono := by
    rintro rfl rfl s _
    rw [entry, show Label.shift 0 0 = 0 from rfl, neg_zero, ite_eq_left ⟨rfl, rfl⟩]
    rfl

theorem pair_of_mode (h : f ∈ waking w) (m : mode (Label.shift a d) f) :
    Pair a d (Packet.playY f) :=
  (record h m).pair

/-- To budget every extract, budget packet entries at the two labels. -/
theorem encode_entry (h : f ∈ waking w) (m : mode (Label.shift a d) f) (e : Bool) :
    EqOn (f (sign e (Label.shift a d))) (extract a d (Packet.playY f) e) ySlab.dom ∨
    EqOn (fun _ => 0) (extract a d (Packet.playY f) e) ySlab.dom := by
  have eq := (record h m).eq_extract e
  unfold entry at eq
  split at eq
  · exact .inr eq
  · exact .inl eq

/-- Conversely, any nonzero packet entry is a canonical extract;
it also must be at one of the two signs. -/
theorem decode_entry (h : f ∈ waking w) (p : Pair a d (Packet.playY f))
    {l M C} (hc : Allow (Label.shift a d) M l C) :
    f l = 0 ∨ C = M ∧ ∃ e,
      l = sign e (Label.shift a d) ∧
      EqOn (extract a d (Packet.playY f) e) (f l) ySlab.dom := by
  have m := mode_pair h p
  rcases hc with hC | ⟨_, h₁, h₂⟩
  · have eq := (record h m).eq_extract
    rcases eq_or_ne l (Label.shift a d) with rfl | h₁
    · exact .inr ⟨hC, false, rfl, (eq false).symm⟩
    rcases eq_or_ne l (-Label.shift a d) with rfl | h₂
    · refine .inr ⟨hC, true, rfl, ?_⟩
      have e := (eq true).symm
      rw [entry, ite_eq_right (fun z => h₁ z.2)] at e
      exact e
    exact .inl (m l h₁ h₂)
  · exact .inl (m l h₁ h₂)

end

/-!
## Pricing via Jacobi

Pass from the price of a waking drive (geometry and pressure) to the
forcing hypotheses, and from the physical response to moment budgets
on packets. This includes exact mode preservation: we need the
zero-cost assertion off the mode pair, even though the Jacobi
estimate has a strict positivity condition on the main budget.
-/

section

open ElasticDrive
open Bridge (sign Pair extract)

variable [Scale] {a : ℤ} {d : ℚ} {M : ℝ} {k : Bank} {f : Ypk} {w : Width}

private abbrev note (a : ℤ) (d : ℚ) (e : Bool) := sign e (Label.shift a d)

omit [Scale] in
private theorem dc (d e) : Label.m (note a d e) = 0 ↔ a = 0 := by
  cases e
  · rfl
  · exact neg_eq_zero

private theorem cr (a d e) : Label.cr (note a d e) = 1 := by
  have h : Label.low (Label.shift a d) := rfl
  cases e
  · exact h.cr_eq
  · exact (Label.low_neg.mpr h).cr_eq

private theorem exchange {P g m n} (h : Grade P k m (order m) g M) (hm : m = 0 ↔ n = 0) :
    Grade P k n (order n) g M := by
  have o : order m = order n := by simp [order, hm]
  have wt' : wt k m = wt k n := by funext x; simp [wt, hm]
  unfold Grade
  rw [← o, ← wt']
  exact h

/-! ### To Jacobi -/

private theorem via_plus (h : f ∈ waking w) (m : mode (Label.shift a d) f)
    {e} (hf : Plus (f (note a d e)) M) :
    Plus (extract a d (Packet.playY f) e) M := by
  rcases encode_entry h m e with he | he
  · exact hf.congr he
  · exact (BandEnergy.zero.mono hf.nonneg).congr he

private theorem mode_gz {i} (m : mode i f) : mode i (Packet.gz f) := by
  intro l ha hb
  rw [Packet.gz_apply, m l ha hb]
  split
  · exact smul_zero _
  · exact map_zero _

private theorem mode_da {i} (m : mode i f) : mode i (Packet.da f) := by
  intro l ha hb
  rw [Packet.da_apply, m l ha hb, smul_zero]

private theorem plus_da {i} (hf : Plus (f i) M) :
    Plus (Packet.da f i) M := by
  rw [Packet.da_apply]
  exact (hf.const_mul _).mono (mul_le_of_le_one_left hf.nonneg (Label.norm_im_le _))

private theorem plus_gz {e} (hf : Plus (f (note a d e)) M) :
    Plus (Packet.gz f (note a d e)) M := by
  rw [Packet.gz_apply]
  split
  · rw [cr, one_smul]; exact hf
  · exact hf.dz.congr fun _ hx => (TrigonometricField.pd_apply _ _ hx).symm

theorem forcing
    {v} (hv : v ∈ driveWake w) (h : Quota k v (Label.shift a d) M)
    (hM : 0 < M) (y r) : Jac.Forcing k a d (Jac.delta v y r) M := by
  have hy := hv.2.1
  have hz := wake_gz hv.2.2
  have ha := wake_da hv.2.2
  obtain ⟨my, mp⟩ := h.mode
  have mz := mode_gz mp
  have ma := mode_da mp
  have p e := (h (l := note a d e) .atCost).p
  refine ⟨hM, pair_of_mode hy my, pair_of_mode hz mz, pair_of_mode ha ma,
    fun e => ?_, fun e => via_plus hz mz (plus_gz (p e)), fun e => via_plus ha ma (plus_da (p e))⟩
  rcases encode_entry hy my e with he | he
  · exact (exchange (h .atCost).y (dc d e)).congr he
  · exact (Grade.zero.mono hM.le).congr he

/-! ### From Jacobi -/

variable {l : Label} {C : ℝ}

private theorem decode_grade (h : f ∈ waking w) {q : PhysY}
    (hp : Packet.playY f = q) (p : Pair a d q)
    (hc : Allow (Label.shift a d) M l C) (nn : 0 ≤ C)
    (g : (Label.m l = 0 ↔ a = 0) →
      ∀ e, Grade .minus k a (order a) (extract a d q e) M) :
    Grade .minus k (Label.m l) (order (Label.m l)) (f l) C := by
  subst q
  rcases decode_entry h p hc with hf | ⟨rfl, e, rfl, he⟩
  · rw [hf]; exact Grade.zero.mono nn
  · exact (exchange (g (dc d e) e) (dc d e).symm).congr he

private theorem decode_red (h : f ∈ waking w) {q : PhysY}
    (hp : Packet.playY f = q) (p : Pair a d q)
    (hc : Allow (Label.shift a d) M l C) (nn : 0 ≤ C)
    (g : ∀ e, Minus (Jac.reduce a (extract a d q e)) (premium * M)) :
    Minus (Packet.red f l) (premium * C) := by
  rw [Packet.red_apply]
  subst q
  rcases decode_entry h p hc with hf | ⟨rfl, e, rfl, he⟩
  · rw [hf, map_zero, smul_zero, ite_self]
    exact BandEnergy.zero.mono (mul_nonneg (Real.exp_pos _).le nn)
  · specialize g e
    rw [Jac.reduce] at g
    split at g
    next ha =>
      rw [ite_eq_left ((dc d e).mpr ha), cr, inv_one, one_smul]
      refine g.congr fun _ hx => ?_
      exact (cds_congr_nhds (he.eventuallyEq_of_mem (ySlab.isOpen.mem_nhds hx))
        [_]).trans (TrigonometricField.pd_apply _ _ hx).symm
    next ha =>
      rw [ite_eq_right ((dc d e).not.mpr ha)]
      exact g.congr he

theorem respond {b : Jac.Base} {c : Jac.Change} {y : Bundle}
    (hy : y.output.n ∈ waking w ∧ y.output.j ∈ waking w ∧ y.raw ∈ waking w)
    (hr : Jac.Reports b c y) (h : Jac.Response k a d b c M)
    (hM : 0 ≤ M) (hc : Allow (Label.shift a d) M l C) :
    Fare k y.output l C := by
  have nn := hc.nonneg hM
  refine ⟨decode_grade hy.1 hr.n h.pairMass hc nn (fun _ => h.mass),
    fun ha => decode_grade hy.2.1 hr.j h.pairFlux hc nn (fun eq => h.flux (eq.mp ha)), ?_⟩
  have eq : Packet.playY (-y.raw) = c.bend b := by rw [map_neg, hr.raw, neg_neg]
  have neg := decode_red ((waking w).neg_mem hy.2.2) eq h.pairBend hc nn h.bend
  rw [hr.g, ← neg_neg y.raw, map_neg]
  exact neg.neg

end

/-!
## Closing

Assemble all the pieces:

* displacement via reference transport;
* physical linearization, chart, and estimates via the Jacobi response;
* the derivative thus contracts a single-mode budget;
* so high powers are small on the waking subspace.
-/

open ElasticDrive

section

variable [Scale] [Challenge] [ElasticDrive.Base] [GratingSpectrum]
  [Vacuum] [Reference] [Wake.Factory] [Ride.Solver]
  [CastLaw] [Admission]

variable [Wake.Law]

private theorem free_ref (w : World) (i) :
    Free w (wakeRef i) (Jac.reference i).l := by
  have d := Admission.ok w.width i
  have n := Admission.near d
  have ref := Admission.ref i
  have g := CastLaw.good w d
  have t := g.trains
  exact ⟨ref, (Wake.Law.solves w ref n).carried n,
    ⟨t.u.train.sub speed_train, fun x hx ht => sub_eq_zero.mpr (g.early_u x hx ht)⟩,
    ⟨t.v.train, g.early_v⟩, ⟨t.w_drift.train, g.early_w⟩, t.m.train⟩

variable [Baseline] [Wake.TransportLaw]

private theorem charge {i w D v y} (hp : Path i w D v y)
    {a d M} (hM : 0 < M) (h : Quota i v (Label.shift a d) M)
    {l C} (hc : Allow (Label.shift a d) (discount * M) l C) :
    Fare i y.output l C := by
  obtain ⟨r, ok, reports⟩ := hp.solution
  obtain ⟨k, chart⟩ := Baseline.chart i
  obtain ⟨ξ, hξ⟩ := shift (b := Jac.reference i) (c := Jac.delta v y r)
    (free_ref w i) hp.initial hp.continuity
  have resp := Jac.response (Baseline.ok i) (Baseline.slow i) ok hξ chart
    (forcing hp.wake h hM y r)
  exact respond hp.out_wake reports resp (mul_nonneg (Real.exp_pos _).le hM.le) hc

end

theorem buildWakeDecay :
    WStep (CoreLaw CoreLocality ReferenceLaw Vacuum ExteriorPotential.API ExteriorPotential.Join
      ElasticOpLaw ElasticDryLaw FormLaw WakeOpLaw
      CastLaw CastOpLaw Admission Baseline
      VacTT BendTT Wake.Law Wake.TransportLaw)
      (: Extension.WakeDecay) := by
  filter_upwards
  intros
  suffices h : Contracts Extension.L from ⟨h.decay⟩
  refine ⟨Extension.problem.linear, diagonal, ?_⟩
  intro a d x M hx hM bill
  constructor
  · intro l C hc w i
    obtain ⟨D, y, hp, eq⟩ := path_step hx w i
    rw [eq]
    exact charge hp hM (bill.quota hx w i) hc
  · have nn : 0 ≤ Real.exp 1e4 * M := by positivity
    simp only [pi_norm_le_iff_of_nonneg nn]
    intro w i
    obtain ⟨D, y, hp, eq⟩ := path_step hx w i
    rw [eq]
    exact hp.bound (bill.quota hx w i)

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
