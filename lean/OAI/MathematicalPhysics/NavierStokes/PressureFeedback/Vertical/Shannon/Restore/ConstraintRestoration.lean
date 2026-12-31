module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Porta
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Master.PhasesForKStage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RRCost
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Shannon.Restore.Primitive
import OAI.Analysis.AsymptoticField.DirectionalJets


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Vertical.Shannon.Restore
open Relay

open Analysis.AsymptoticField PressureFeedback Set Filter
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [param : Params]
variable {e : Ship} {g : Deck} {b h : ℝ} {f : Pt → AsymptoticVector3}

/-! ## Violations of the raw cut and their horizontal closure -/

/-- Divergence constraint on sections. -/
def Sol (e : Ship) (g : Deck) (b : ℝ) (f : Pt → AsymptoticVector3) : Prop :=
  ∀ p ∈ g.labels b, ∑ i, e.D i f p i = 0

/-- Curl constraint. -/
def Pot (e : Ship) (g : Deck) (b : ℝ) (f : Pt → AsymptoticVector3) : Prop :=
  ∀ p ∈ g.labels b, ∀ i j, e.D i f p j = e.D j f p i

omit [Params] in
/-- Closedness of the curl 2-form. -/
lemma closed {w a : AsymptoticVector3 → AsymptoticVector3}
    {x} (pw : RegularAt w x) (ra : RegularAt a x)
    {i j : Fin 3}
    (h : (fun y => dirDerivWithin univ (asymptoticUnitVec i) w y j)
      =ᶠ[𝓝 x] fun y => dirDerivWithin univ (asymptoticUnitVec j) w y i)
    (hi : (fun y => a y i) =ᶠ[𝓝 x]
      fun y => dirDerivWithin univ (asymptoticUnitVec 2) w y i -
        dirDerivWithin univ (asymptoticUnitVec i) w y 2)
    (hj : (fun y => a y j) =ᶠ[𝓝 x]
      fun y => dirDerivWithin univ (asymptoticUnitVec 2) w y j -
        dirDerivWithin univ (asymptoticUnitVec j) w y 2) :
    dirDerivWithin univ (asymptoticUnitVec i) a x j =
      dirDerivWithin univ (asymptoticUnitVec j) a x i := by
  have d u v k := ((pw.cd (asymptoticUnitVec v)).cdat (asymptoticUnitVec u)).apply k
  have h' := dirDerivWithin_congr_near h (asymptoticUnitVec 2)
  rw [(d 2 i j).eqn, (d 2 j i).eqn] at h'
  rw [← ra.cdr.dirDerivWithin_apply, ← ra.cdr.dirDerivWithin_apply,
    dirDerivWithin_congr_near hj, dirDerivWithin_congr_near hi,
    ((d i 2 j).sub (d i j 2)).eqn, ((d j 2 i).sub (d j i 2)).eqn,
    pw.dirDerivWithin_comm (asymptoticUnitVec i) (asymptoticUnitVec 2),
      pw.dirDerivWithin_comm (asymptoticUnitVec j) (asymptoticUnitVec 2),
      h', pw.dirDerivWithin_comm (asymptoticUnitVec i) (asymptoticUnitVec j)]

section Cut
variable [Separated param] [FinalInsertion.Master.Law] (rg : Range e g b) (hh : vert ≤ h)
variable (hf : g.Vector b h f) {p : Pt}
include rg hh hf

lemma cut_sol (hf' : Sol e g b f) (hp : p ∈ g.labels b) :
    ∑ i, e.D i (cut.run f) p i = err e f p 2 := by
  rw [Fin.sum_univ_three, ← sub_eq_zero, add_sub_assoc]
  refine (((((valid_sieve vert).horiz rg hf (i := 0) (by decide) hp).get 0).add
    (((valid_sieve vert).horiz rg hf (i := 1) (by decide) hp).get 1)).add
    ((cut_vert rg hh hf hp).get 2)).equal (.zero _ _) fun z hz => ?_
  have hz' := hf' _ ((valid_sieve vert).labels rg hp hz)
  rw [Fin.sum_univ_three] at hz'
  simp only [Pi.smul_apply, ← smul_add]
  rw [hz', smul_zero]

variable (hf' : Pot e g b f)
include hf'

omit hh [FinalInsertion.Master.Law] in
lemma cut_flat (hp : p ∈ g.labels b) {i j} (hi : i ≠ 2) (hj : j ≠ 2) :
    e.D i (cut.run f) p j = e.D j (cut.run f) p i := by
  have v := valid_sieve vert
  refine ((v.horiz rg hf hi hp).get j).equal ((v.horiz rg hf hj hp).get i) fun z hz => ?_
  simp only [Pi.smul_apply]
  rw [hf' _ ((valid_sieve vert).labels rg hp hz) i j]

lemma cut_curl (hp : p ∈ g.labels b) {i} (hi : i ≠ 2) :
    e.D 2 (cut.run f) p i - err e f p i = e.D i (cut.run f) p 2 := by
  have v := valid_sieve vert
  refine ((cut_vert rg hh hf hp).get i).equal ((v.horiz rg hf hi hp).get 2) fun z hz => ?_
  simp only [Pi.smul_apply]
  rw [hf' _ ((valid_sieve vert).labels rg hp hz) 2 i]

/-- Apply closure on a section to see the curl violation is horizontally closed. -/
lemma err_flat (hp : p ∈ g.labels b) {i j} (hi : i ≠ 2) (hj : j ≠ 2) :
    e.D i (err e f) p j = e.D j (err e f) p i := by
  obtain ⟨t, x, θ⟩ := p
  obtain ⟨θ, rfl⟩ := (Equiv.addLeft (g.phase x)).surjective θ
  change e.D i _ (t, x, g.phase x + θ) j = e.D j _ (t, x, g.phase x + θ) i
  have rc := (SieveOps.vector rg lt_vert.le hf).reg.holdLeft hp.1
  have ra := (vector_err rg hh hf).reg.holdLeft hp.1
  have n := rg.toYard.openW.mem_nhds hp.2.1
  have reg {k : Pt → AsymptoticVector3} (r : RegularOn (MovingDomain.freeze k t) (g.W ×ˢ univ)) :
      RegularAt (MovingDomain.freeze (g.sect θ k) t) x :=
    (r.comp (RegularOn.id.prod (rg.toYard.regular_phase.onSet.add (.const _)))
      (fun _ h => ⟨h, trivial⟩)).regAt n
  have hy' {y} (hy : y ∈ g.W) : (t, y, g.phase y + θ) ∈ g.labels b := ⟨hp.1, hy, trivial⟩
  rw [← rg.toYard.dirDerivWithin_sect ra hp.2.1, ← rg.toYard.dirDerivWithin_sect ra hp.2.1]
  refine closed (reg rc) (reg ra) ?_ ?_ ?_
  · filter_upwards [n] with y hy
    rw [rg.toYard.dirDerivWithin_sect rc hy, rg.toYard.dirDerivWithin_sect rc hy]
    exact cut_flat rg hf hf' (hy' hy) hi hj
  all_goals
    filter_upwards [n] with y hy
    rw [rg.toYard.dirDerivWithin_sect rc hy, rg.toYard.dirDerivWithin_sect rc hy,
      ← cut_curl rg hh hf hf' (hy' hy) (by assumption), sub_sub_cancel]
    rfl

/-- Primitive also horizontally closed, by commutation. -/
lemma mend_flat (hp : p ∈ g.labels b) {i j} (hi : i ≠ 2) (hj : j ≠ 2) :
    e.D i (mend e f) p j = e.D j (mend e f) p i := by
  have eq {i} (hi : i ≠ 2) :=
    (validT rg).horiz rg (vector_err rg hh hf) hi hp
  refine ((eq hi).get j).equal ((eq hj).get i) fun z hz => ?_
  simp only [Pi.smul_apply]
  have mem : (T e).shift p z ∈ g.labels b := (validT rg).labels rg hp hz
  rw [err_flat rg hh hf hf' mem hi hj]

end Cut

/-! ## Repair formulas and prices -/

/-- A vertically-cheap replacement. -/
structure Deal (g : Deck) (b : ℝ) (f k : Pt → AsymptoticVector3) (X : ℝ) : Prop where
  ok : g.Vector b vert k
  debt : g.Debt (f - k) X
  eq : ∀ p ∈ g.here, p.2.1 ∉ g.core → f p = k p

variable {X Y : ℝ} {k f' k' : Pt → AsymptoticVector3}

lemma Deal.mono (h : Deal g b f k X) (le : X ≤ Y) : Deal g b f k Y :=
  ⟨h.ok, h.debt.mono le, h.eq⟩

lemma Deal.add (h : Deal g b f k X) (h' : Deal g b f' k' X) :
    Deal g b (f + f') (k + k') X where
  ok := h.ok.add h'.ok
  debt := by rw [add_sub_add_comm]; exact h.debt.add h'.debt
  eq p hp hx := congrArg₂ (· + ·) (h.eq p hp hx) (h'.eq p hp hx)

lemma Deal.sub (h : Deal g b f k X) (h' : Deal g b f' k' X) :
    Deal g b (f - f') (k - k') X where
  ok := h.ok.sub h'.ok
  debt := by rw [sub_sub_sub_comm]; exact h.debt.sub h'.debt
  eq p hp hx := congrArg₂ (· - ·) (h.eq p hp hx) (h'.eq p hp hx)

def leg (e : Ship) (f : Pt → AsymptoticVector3) (i j k : Fin 3) :=
  act (fun x => wind e (x 2) i) (fun p => Matrix.single j k 1 *ᵥ mend e f p)

/-- Velocity replacement: raw cut minus wind times primitive of divergence violation. -/
def floatSol (e : Ship) (f : Pt → AsymptoticVector3) :=
  cut.run f - (leg e f 0 0 2 + leg e f 1 1 2)

/-- Closed-form replacement: add wind dotted with primitive of curl violation to vertical. -/
def floatPot (e : Ship) (f : Pt → AsymptoticVector3) :=
  cut.run f + (leg e f 0 2 0 + leg e f 1 2 1)

section Deals
variable [Separated param] (rg : Range e g b) (hf : g.Vector b h f)
variable {d : ℝ} (hd : 0 ≤ d) (pay : Sieve.Tail g d f)
include rg hf hd pay

lemma cutDeal : Deal g b f (cut.run f) (ShearAmplifier.cap 858 * d) := by
  obtain ⟨h₁, h₂⟩ := Hear.high_tail rg hf.toSymbol pay hd lt_vert.le
  exact ⟨SieveOps.vector rg lt_vert.le hf, h₁.mono (by trop [hd]),
    fun p hp hx => sub_eq_zero.mp (h₂ p hp hx)⟩

variable [FinalInsertion.Master.Law] (hh : vert ≤ h)
include hh

lemma legDeal (i j k) : Deal g b 0 (leg e f i j k) (ShearAmplifier.cap 858 * d) := by
  let E : AsymptoticMatrix3 := Matrix.single j k 1
  have size : ‖E‖ ≤ 1 := by
    rw [Matrix.norm_le_iff one_pos.le]
    intro i j
    simp only [E, Matrix.single_apply]
    split <;> simp
  refine ⟨(windGuard rg i).vector lt_vert.le
    ((vector_mend rg hh hf).mulVec (.const E) (fun _ _ _ _ => StdBandR.const _)), ?_, ?_⟩
  · have debt : g.Debt (fun p => E *ᵥ mend e f p) (ShearAmplifier.cap 858 * d) := by
      intro p hp
      have c := debt_mend rg hh hf hd pay p hp
      exact (c.mulVec E).mono (mul_le_of_le_one_left c.nonneg size)
    rw [zero_sub, ← one_mul (ShearAmplifier.cap 858 * d)]
    exact ((windGuard rg i).debt debt).neg
  · intro p hp hx
    have z := inside_mend rg hh hf p (g.here_labels b hp) (fun l => hx (rg.lanes_core l))
    simp [leg, act, z]

lemma dealSol : Deal g b f (floatSol e f) (ShearAmplifier.cap 858 * d) := by
  have l := legDeal rg hf hd pay hh
  simpa [floatSol] using (cutDeal rg hf hd pay).sub ((l 0 0 2).add (l 1 1 2))

lemma dealPot : Deal g b f (floatPot e f) (ShearAmplifier.cap 858 * d) := by
  have l := legDeal rg hf hd pay hh
  simpa [floatPot] using (cutDeal rg hf hd pay).add ((l 0 2 0).add (l 1 2 1))

end Deals

/-! ## Constraint calculation -/

section

lemma floatSol_apply (e : Ship) (f) (p) (i) :
    floatSol e f p i = cut.run f p i - wind e (p.2.1 2) i * mend e f p 2 := by
  fin_cases i <;> simp [floatSol, leg, act, Matrix.single_mulVec, wind_z]

lemma floatPot_vert (e : Ship) (f) (p) :
    floatPot e f p 2 = cut.run f p 2 + (wind e (p.2.1 2) 0 * mend e f p 0 +
      wind e (p.2.1 2) 1 * mend e f p 1) := by
  simp [floatPot, leg, act, Matrix.single_mulVec]

lemma floatPot_flat (e : Ship) (f) (p) {i} (hi : i ≠ 2) :
    floatPot e f p i = cut.run f p i := by
  simp [floatPot, leg, act, Matrix.single_mulVec, hi]

variable [Separated param] [FinalInsertion.Master.Law]
variable (rg : Range e g b) (hh : vert ≤ h) (hf : g.Vector b h f)
include rg hh hf

lemma horiz {p} (hp : p ∈ g.labels b) {i} (hi : i ≠ 2) (j k) :
    HasRegularDerivAlongAt p (oar e i p) (fun z => wind e (z.2.1 2) j * mend e f z k)
      (wind e (p.2.1 2) j * e.D i (mend e f) p k) := by
  have w : HasRegularDerivAlongAt p (oar e i p) (fun z => wind e (z.2.1 2)) 0 :=
    ((HasRegularDerivAlongAt.id.snd.fst.apply 2).after _ ((wind_regular rg).regAt univ_mem)).of_eq
      (by simp [oar, asymptoticUnitVec, Ne.symm hi, dirDerivWithin_zero_dir])
  have d := flatD (at_label rg (vector_mend rg hh hf).toSymbol hp) e i
  simpa using (w.apply j).mul (d.apply k)

lemma restore_sol (vs : g.Vector b vert (floatSol e f))
    (hs : Sol e g b f) : Sol e g b (floatSol e f) := by
  intro p hp
  have entry i : e.D i (floatSol e f) p i =
      e.D i (cut.run f) p i - wind e (p.2.1 2) i * e.D i (mend e f) p 2 := by
    have c := (flatD (at_label rg (SieveOps.vector rg lt_vert.le hf).toSymbol hp) e i).apply i
    rw [← ((flatD (at_label rg vs.toSymbol hp) e i).apply i).eqn]
    simp_rw [floatSol_apply]
    obtain rfl | hi := eq_or_ne i 2
    · simpa [wind_z] using c.eqn
    · exact (c.sub (horiz rg hh hf hp hi i 2)).eqn
  simp_rw [entry]
  rw [Finset.sum_sub_distrib, cut_sol rg hh hf hs hp, Fin.sum_univ_three, wind_z, zero_mul, add_zero,
    undo_mend rg hh hf hp, sub_self]

lemma restore_pot (vs : g.Vector b vert (floatPot e f))
    (hs : Pot e g b f) : Pot e g b (floatPot e f) := by
  intro p hp
  have c := flatD (at_label rg (SieveOps.vector rg lt_vert.le hf).toSymbol hp) e
  have s := flatD (at_label rg vs.toSymbol hp) e
  have flat i {j} (hj : j ≠ 2) : e.D i (floatPot e f) p j = e.D i (cut.run f) p j := by
    rw [← ((s i).apply j).eqn]
    simp_rw [floatPot_flat _ _ _ hj]
    exact ((c i).apply j).eqn
  have up {i} (hi : i ≠ 2) : e.D i (floatPot e f) p 2 = e.D 2 (floatPot e f) p i := by
    rw [flat _ hi, ← ((s i).apply 2).eqn]
    simp_rw [floatPot_vert]
    have d := horiz rg hh hf hp hi
    refine (((c i).apply 2).add ((d 0 0).add (d 1 1))).eqn.trans ?_
    have commute (j) := mend_flat rg hh hf hs hp hi (j := j)
    rw [commute 0 (by decide), commute 1 (by decide),
      undo_mend rg hh hf hp, ← cut_curl rg hh hf hs hp hi, sub_add_cancel]
  intro i j
  obtain rfl | hi := eq_or_ne i 2 <;> obtain rfl | hj := eq_or_ne j 2
  · rfl
  · exact (up hj).symm
  · exact up hi
  · rw [flat _ hj, flat _ hi]
    exact cut_flat rg hf hs hp hi hj

end

/-! ## Return from replacements in RR -/

/-- Propagate away-from-core support to the sea collar. -/
lemma support (hf : g.Symbol b h f) (full : g.full b)
    (zero : ∀ p ∈ g.here, p.2.1 ∉ g.core → f p = 0) :
    ∀ p ∈ g.labels b, p.2.1 ∉ g.core → f p = 0 := by
  rintro ⟨t, x⟩ ⟨⟨s, hs, hst⟩, hx⟩ ho
  obtain ⟨C, j⟩ := hf.jet
  apply norm_le_zero_iff.mp
  refine full.extrapolate (C := C) (hf.reg.holdRight hx) ?_ hs
    (fun y hy _ => by rw [zero (y, x) ⟨hy, hx⟩ ho, norm_zero]) t hst
  intro z hz
  refine (j (z, x) ⟨hz, hx⟩).left ?_
  intro v hv
  have z : (0 : Pt) ∈ Deck.cap b h := Deck.zero_mem_cap
  exact ⟨⟨by simpa using hv, z.1.2⟩, z.2⟩

/-- Velocity history in the defect. -/
def trail (g : Deck) (f : Pt → AsymptoticVector3) (p : Pt) : AsymptoticVector3 :=
  intervalIntegral g.start p.1 fun t => f (t, p.2)

section

omit [Params]

lemma span {p} (hp : p ∈ g.here) {t} (ht : t ∈ uIcc g.start p.1) :
    t ∈ g.span ∧ t ≤ p.1 := by
  rw [uIcc_of_le hp.1.1] at ht
  exact ⟨⟨ht.1, ht.2.trans hp.1.2⟩, ht.2⟩

lemma trail_ni (n : NearlyInternalOn f g.here) : NearlyInternalOn (trail g f) g.here :=
  NearlyInternalOn.ci (n.comp (.prod NearlyInternalOn.id.snd NearlyInternalOn.id.fst.snd)
    (fun _ h => ⟨(span h.1 h.2).1, h.1.2⟩)) (.const _) NearlyInternalOn.id.fst

lemma trail_sub (n : NearlyInternalOn f g.here)
    (m : NearlyInternalOn k g.here) {p} (hp : p ∈ g.here) :
    trail g (f - k) p = trail g f p - trail g k p :=
  intervalIntegral_sub ((n.holdRight hp.2).mono (fun _ h => (span hp h).1))
    ((m.holdRight hp.2).mono (fun _ h => (span hp h).1))

end

lemma trail_debt (rg : Range e g b) (n : NearlyInternalOn f g.here) (debt : g.Debt f X) :
    g.Debt (trail g f) X := by
  intro p hp
  refine (Rate.integral (F := fun t => Deck.cycle f (t, p.2)) (l := g.start) (r := p.1)
    ?_ ?_).mono (mul_le_of_le_one_left (debt p hp).nonneg (rg.short_span hp.1))
  · exact n.comp (Deck.regular_roll.ni.after
      ((NearlyInternalOn.id.fst.prod (.const p.2)).prod NearlyInternalOn.id.snd))
      (fun _ h => ⟨(span hp h.1).1, hp.2.1, trivial⟩)
  · intro t ht
    exact (debt (t, p.2) ⟨(span hp ht).1, hp.2⟩).rise
      (rg.mono _ (span hp ht).2)

/-- Returning from replacements in the final price bound. -/
lemma Deal.returnCost (D : Deal g b f k X) (ok : g.OK) {Y} (le : X ≤ Y)
    (h : g.Costs k Y) : g.Costs f Y := by
  simpa using ((D.debt.mono le).add (h.debt ok (D.ok.reg.ni.mono (g.here_labels b)))).costs

variable [Separated param] (rg : Range e g b)
include rg

def gram (g : Deck) (f : Pt → AsymptoticVector3) (p : Pt) :=
  (g.F p)ᵀ *ᵥ (g.F p *ᵥ f p)

lemma gramDeal (D : Deal g b f k X) :
    Deal g b (gram g f) (gram g k) (ShearAmplifier.cap 849 * (ShearAmplifier.cap 849 * X)) where
  ok := D.ok.gram (rg.F.mono le_rfl (by separate)) rg.tame
  debt := by
    refine (rg.coatF.transpose.mulVec rg (rg.coatF.mulVec rg D.debt)).congr fun p _ => ?_
    simp [gram, Matrix.mulVec_sub]
  eq p hp hx := by simp [gram, D.eq p hp hx]

variable {p : Post} {l : Leaf} {c : Call} {d : ℝ}

/-- Re-price the defect via the replacement budgets. -/
lemma newBill (old : Candidate g b h p l)
    (vc : Vertically g c) (hd : 0 ≤ d)
    (paid : g.Costs (l.defect g c.pulse) d) {l' : Leaf}
    (da : Deal g b l.a l'.a (ShearAmplifier.cap 858 * d))
    (dk : Deal g b l.k l'.k (ShearAmplifier.cap 864 * d)) :
    g.Costs (l'.defect g c.pulse) (ShearAmplifier.cap 864 * d) := by
  have na := old.a.reg.ni.mono (g.here_labels b)
  have ma := da.ok.reg.ni.mono (g.here_labels b)
  have debt : g.Debt (l.defect g c.pulse) (ShearAmplifier.cap 864 * d) := by
    obtain ⟨r, _, s, eq⟩ := vc
    have pulse := (s.reg.ni.mono (g.here_labels r)).congr eq.symm
    refine (paid.debt rg.ok ?_).mono (by trop [hd])
    exact ((old.k.reg.ni.mono (g.here_labels b)).add
      (rg.coatB.ni.mulVec (trail_ni na))).sub pulse
  have tmp := rg.coatB.mulVec rg (trail_debt rg (f := l.a - l'.a) (na.sub ma) da.debt)
  refine ((debt.sub (dk.debt.add (tmp.mono (by trop [hd])))).congr ?_).costs
  intro z hz
  simp only [Pi.sub_apply, trail_sub na ma hz, Matrix.mulVec_sub]
  unfold Leaf.defect trail
  abel

variable [FinalInsertion.Master.Law] [NearlyInternal.ColKernelTheory] (full : g.full b)
include full

/-- Combine the two repairs; the nonlocal matching transfers by `Candidate.swap`. -/
lemma reduce (old : Candidate g b h p l) (hh : vert ≤ h) (hd : 0 ≤ d)
    (ta : Sieve.Tail g d l.a) (tq : Sieve.Tail g d (l.grad g)) :
    ∃ l', Candidate g b vert p l' ∧
      Deal g b l.a l'.a (ShearAmplifier.cap 858 * d) ∧
        Deal g b l.k l'.k (ShearAmplifier.cap 864 * d) := by
  have v := old.grad (rg.F.mono le_rfl (le_trans (by separate) hh)) rg.tame
  have sol : Sol e g b l.a :=
    fun z hz => (rg.toYard.div_iff (old.a.reg.holdLeft hz.1) hz.2.1).mp
      (fun θ => old.div θ _ hz.1 _ hz.2.1) z.2.2
  have pot : Pot e g b (l.grad g) :=
    fun z hz => (rg.toYard.curl_iff (v.reg.holdLeft hz.1) hz.2.1).mp
      (fun θ => old.curl θ _ hz.1 _ hz.2.1) z.2.2
  have da := dealSol rg old.a hd ta hh
  have dq := dealPot rg v hd tq hh
  let a := floatSol e l.a
  let q := floatPot e (l.grad g)
  let l' : Leaf := ⟨q + gram g a, a⟩
  have grad : l'.grad g = q := funext fun _ => add_sub_cancel_right _ _
  have dk : Deal g b l.k l'.k (ShearAmplifier.cap 864 * d) := by
    rw [show l.k = l.grad g + gram g l.a from funext fun _ => (sub_add_cancel ..).symm]
    exact (dq.mono (by trop [hd])).add ((gramDeal rg da).mono (by trop [hd]))
  refine ⟨l', Candidate.swap _ rg.toYard.regular_phase rg.toYard rg.toClearance
    old dk.ok da.ok ?_ ?_ ?_ ?_, da, dk⟩
  · exact support dk.ok.toSymbol full fun z hz hx =>
      (dk.eq z hz hx).symm.trans (old.core z (g.here_labels b hz) hx)
  · intro θ t ht x hx
    exact (rg.toYard.div_iff (da.ok.reg.holdLeft ht) hx).mpr
      (fun θ => restore_sol rg hh old.a da.ok sol (t, x, θ) ⟨ht, hx, trivial⟩) θ
  · rw [grad]
    intro θ t ht x hx
    exact (rg.toYard.curl_iff (dq.ok.reg.holdLeft ht) hx).mpr
      (fun θ => restore_pot rg hh v dq.ok pot (t, x, θ) ⟨ht, hx, trivial⟩) θ
  · exact fun t ht x hx θ => da.eq (t, x, θ) ⟨ht, hx.1, trivial⟩ hx.2

/-- From packet tests to RR by applying low read on the new candidate. -/
public lemma rough (go : Sieve.Tails g b)
    {Y c} (vc : Vertically g c) (low : Low g b Y c)
    {h} (hh : vert ≤ h) : Rough g b h Y c := by
  intro p l old d hd paid
  obtain ⟨ta, tq⟩ := go vc h hh old d hd paid
  obtain ⟨l', new, da, dk⟩ := reduce rg full old hh hd ta tq
  obtain ⟨u, res, promise⟩ := low new (by trop [hd]) (newBill rg old vc hd paid da dk)
  refine ⟨u, res, fun X price loss le => ?_⟩
  obtain ⟨err, k, a⟩ := promise X price (by trop [loss, hd]) le
  exact ⟨err, dk.returnCost rg.ok (by trop [loss, hd]) k, da.returnCost rg.ok (by trop [loss, hd]) a⟩

end PressureFeedback.Vertical.Shannon.Restore

end

end OAI.MathematicalPhysics.NavierStokes
