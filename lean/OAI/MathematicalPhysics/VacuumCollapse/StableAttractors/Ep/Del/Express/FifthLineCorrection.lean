module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Express.FifthLineSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex

/-!
# Correct by delayed launches (PLine.3)

Choose packet templates for early launch and delayed corrections;
reduce the comparison with target to hypotheses on branch symbols
at launch. Next: `Fifth.Line.Stem`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Express

set_option autoImplicit false

noncomputable section

open ER Fifth

open scoped Dominance Price
open Packet Line
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive FastComplex

/-! ## Templates -/

def physMap : Bundle →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (BIndex.y j)

def testMap : Bundle →L[ℂ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (BIndex.c j)

open ContinuousLinearMap in
def fillMap : (Fin 2 → ℂ) →L[ℂ] Bundle :=
  (pi (BIndex.build 0 proj 0)).copy (fun x => BIndex.build 0 x 0) <| by
    funext v i
    rcases i with _ | _ | _ <;> rfl

abbrev Color := PS.Z3 → Matrix (Fin 2) (Fin 2) ℂ

variable [Epoch]

section
variable [Cur]

/-- Packet symbol action (linear in symbol). -/
def op (i : BID) (m : Ply) (y : CMsg) : Color →ₗ[ℂ] CMsg where
  toFun := fun g => cpOp (birth i) (launch i m) g y
  map_add' := fun _ _ => funext fun _ => cpOp_add_left ..
  map_smul' := fun _ _ => funext fun _ => cpOp_smul_left ..

/-- Fill after `op`: tune the physical data by a symbol action on a physical template. -/
def tune (i : BID) (m : Ply) (y : CMsg) : Color →ₗ[ℂ] Script :=
  (fillMap.toLinearMap.compLeft _).comp (op i m y)

/-- Reduced variation in packet symbol coordinates. -/
def reduced (i : BID) (h : TenF) (w : PS.Z3) :=
  (target i.2 .early).red .P i.1 (linLowLF h) (center w)

/-- Correct one of:
* a low frame action,
* reduced emission error on one planner basis element.
-/
def pen (i : BID) (j : Column) (w : PS.Z3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match j with
  | .inl k => frame (Pi.single k 1) w
  | .inr k => -reduced i (planBasis k) w

/-- Physical part of nominal branch data. -/
def ink (i : BID) : CMsg := phy (home i)

/-- The late pieces target corrections at the early launch.
Insertable branch data then, and at the late time by propagation. -/
def changeAtEarly (i : BID) (j : Column) : Script :=
  tune i .early (ink i) (pen i j)

def changeAtLate (i : BID) (j : Column) : Script :=
  step i (launch i .early) 0 (changeAtEarly i j) (launch i (.late j))

/-- Late template for sending the column, propagated. -/
def lateY (i : BID) (j : Column) : CMsg := phy (changeAtLate i j)

/-- Templates. Always the same as at early epoch index zero. -/
def template (n : ℕ) : Ply → CMsg
  | .early => ink (0, n)
  | .late j => lateY (0, n) j

def actual (v : Fifth.Low) (i : BID) : CLight :=
  ∑ m, mail i m (template i.2 m) v

end

/-! ## Admissibility -/

variable {i : ℋ BID} {v : ℋ Fifth.Low} {y : ℋ CMsg}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Load (i : ℋ BID) (r : ℝ) (f : ℋ (X 3 → E)) :=
  Packed (birth i).parcel f (K.val ^ r)

variable {r s : ℝ} {f : ℋ (X 3 → E)}

theorem load_mono (hf : Load i r f) (h : r ≤ s) : Load i s f :=
  hf.mono (by dominance only [h])

theorem load_smul0 (hf : Load i r f) {a : ℋ ℝ} (ha : K.Bd 0 a) :
    Load i r (a • f) :=
  (hf.real_smul ha.dom).mono (by dominance only)

theorem load_phy {z : ℋ Script} (hz : Load i r z) : Load i r (phy z) :=
  hz.fixed physMap

end

variable [Kit]

theorem response (i : ℋ BID) :
    Aim.Response (target i.2 .early) .P :=
  ScreenKit.response (Schedule.target_valid _ _) (by intro h; cases h)

theorem neg_reduced (i : ℋ BID) {l : ℋ LF} (hl : PrintDir l) :
    Through i .early (fun z => - (target i.2 .early).red .P i.1 l z) 70 where
  sym _ h := ((response i).sym i.1 hl h).neg
  radial _ h := ((response i).radial i.1 hl _ h).neg

theorem ink_packed (hi : Born i) : Load i (10*p) (ink i) :=
  load_phy (PostKit.each hi).home_packed

omit [Kit] in
theorem quiet_zero (i : ℋ BID) : Quiet i 0 :=
  fun _ _ _ _ => .zero

variable [Ladder]

theorem early_le (hi : Born i) (m : Ply) : Ev (launch i .early ≤ launch i m) := by
  evt [early_eq hi, start hi m] with he hs
  exact he.le.trans hs.1

theorem pen_ok (hi : Born i) (j : Column) :
    SliceOK (birth i) (launch i .early) (pen i j) 70 := by
  cases j with
  | inl k =>
    have h := (port hi .early).frame_sym (K.const_bd (Pi.single k 1))
    exact ⟨fun x ξ hx hk => (h.sym x ξ hx hk).mono (by dominance only), h.radial⟩
  | inr k =>
    exact (neg_reduced i (PrintKit.clean_dir (SamplePlan.clean k))).ok hi

theorem early_packed (hi : Born i) (j : Column) :
    Load i 71 (changeAtEarly i j) := by
  have h := (ink_packed hi).cp (shape hi) (air hi .early) (pen_ok hi j)
  exact (h.fixed fillMap).mono (by dominance only)

theorem late_packed (hi : Born i) (j : Column) :
    Load i 71 (changeAtLate i j) :=
  ((port hi .early).posted (quiet_zero i) (by norm_num) (early_packed hi j)).step_packed
    (start hi (.late j)) (early_le hi _)

theorem ink_msg (hi : Born i) : Message i (ink i) :=
  load_mono (ink_packed hi) (by price only)

theorem late_msg (hi : Born i) (j : Column) : Message i (lateY i j) :=
  load_phy (late_packed hi j)

theorem template_zero {n : ℋ ℕ} (hn : Born (0, n)) (m : Ply) :
    Message (0, n) (template n m) := by
  cases m with
  | early => exact ink_msg hn
  | late j => exact late_msg hn j

theorem template_msg (hi : Born i) (m : Ply) :
    Message i (template i.2 m) := by
  simpa only [BID.shift, zero_add, Prod.mk.eta] using
    msg_shift (i := (0, i.2)) hi (template_zero hi m) i.1

/-! ## Flight comparison

Assume sharp **symbol-level** estimates at the launches. Show that these
bring about the desired change to the flight, through precision.
Temporarily index all design columns at this very epoch; we use the result
at epoch zero and get the comparison on all other epochs by shift.
-/

section
variable [Cur]

def physical (i : BID) (m : Ply) (v : Fifth.Low) (w : PS.Z3) :=
  (target i.2 m).phys v (m.emit i.1) (center w)

def constraint (i : BID) (m : Ply) (v : Fifth.Low) (w : PS.Z3) :=
  (target i.2 m).con v (m.emit i.1) (center w)

end

/-- Through growth exponent `r` on modes for this launch, constraint branch ≈ 0,
physical branch ≈ gain times identity **after** adding symbol `A`. -/
def Sends (i : ℋ BID) (m : Ply) (v : ℋ Fifth.Low)
    (d : ℋ ℝ) (A : ℋ Color) (r : ℝ) : Prop :=
  ∀ ⦃w : ℋ PS.Z3⦄, Mode i m w →
    K.Bd r (physical i m v w + A w - d • 1) ∧ K.Bd r (constraint i m v w)

/-- Contract for comparing to target (`stamp`).
At early launch, add the pen combination and subtract the cue symbol
to get identity in physical; late, already just a copy times the drive
coefficient. -/
structure Transmission (i : ℋ BID) (v : ℋ Fifth.Low) (l : ℋ LF)
    (F : ℋ FVec) (c : ℋ (Column → ℝ)) : Prop where
  born : Born i
  calm : Calm
  good : Low.Good v
  small : RangeLF i (-1.6*b) v.lf
  clean : EulerClean 20 (-1.80*b) v.lf
  paid : Paid i l F
  quadratic : RangeLF i (-2*b) (v.lf - l)
  coeff (j : Column) : K.Bd (-uBudget+100) (c j)
  early : Sends i .early v 1 ((∑ j, c j • pen i j) - cue i.1 l F) (-uBudget-0.08)
  late (j : Column) : Sends i (.late j) v (c j) 0 (-uBudget-100)

/-! ### From mode estimates to data -/

section
omit [Kit] [Ladder]
variable [Cur] (i : BID) (m : Ply) (v : Fifth.Low) (y : CMsg) (x : X 3)

theorem op_one :
    op i m y 1 x = cpOp (birth i) (launch i m) (fun _ => (1 : ℂ)) y x := by
  change cpOp _ _ _ _ _ = _
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  change Matrix.mulVec 1 _ = (1 : ℂ) • _
  rw [Matrix.one_mulVec, one_smul]

theorem phys_seed :
    physMap (seed i m y v x) = op i m y (physical i m v) x := by
  rw [seed, cpOp, map_sum]; rfl

theorem test_seed :
    testMap (seed i m y v x) =
      cpOp (birth i) (launch i m) (constraint i m v) y x := by
  rw [seed, cpOp, map_sum]; rfl

end

theorem op_id {r : ℝ} (hi : Born i) (m : Ply) (hy : Load i r y)
    {x : ℋ (X 3)} (hx : Ev (x ∈ (birth i).parcel.box)) :
    K.Negl (op i m y 1 x - y x) := by
  simp only [op_one]
  exact (hy.cp_id (shape hi) (launch i m) hx).negl (by dominance only)

/-- Use the physical part of reference data as template. If constraint
data are small, then through the damping precision, in the two visible
blocks: actual seed plus tuning action = gain times reference. -/
theorem Sends.margin {m : Ply} {d : ℋ ℝ} {A : ℋ Color} {r s : ℝ}
    (h : Sends i m v d A r) (hi : Born i) (hd : K.Bd 0 d)
    {z : ℋ Script} (hy : Load i s (phy z))
    (hz : Margin i (-9*b) (Line.test z)) (hc : r+s+18*a ≤ -uBudget-0.07)
    {f : ℋ Script}
    (hf : Ev (f = seed i m (phy z) v + tune i m (phy z) A - d • z)) :
    Margin i (-uBudget-0.07) (Line.test f) ∧ Margin i (-uBudget-0.07) (phy f) := by
  constructor <;> intro x hx
  · have ht := op_bd (g := constraint i m v) hy (shape hi)
      (fun _ hk => (h (mode hi m hx hk)).2)
    refine ((ht.mono hc).sub ((hd.smul (hz x hx)).mono (by unfold uBudget; price only))).congr ?_
    evt [hf] with e
    rw [e, ← test_seed]
    change _ = (testMap (seed i m (phy z) v x) + 0) - d • Line.test z x
    rw [add_zero]
  · have hp : K.Bd (-uBudget-0.07)
        (op i m (phy z) (physical i m v + A - d • 1) x) :=
      (op_bd (g := physical i m v + A - d • 1) hy (shape hi)
        (fun _ hk => (h (mode hi m hx hk)).1)).mono hc
    -- Convert identity symbol to template itself using packet localization.
    have hid := hd.smul (op_id hi m hy hx (-uBudget-0.07))
    rw [zero_add] at hid
    refine (hp.add hid).congr ?_
    evt [hf] with e
    rw [e, map_sub, LinearMap.map_smul_of_tower, map_add, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_sub, sub_add_sub_cancel, ← phys_seed]
    rfl

/-! ### From data to mail -/

section
omit [Kit] [Ladder]

/-- Match mail profiles wherever billing is moderate (e.g. in slot). -/
def Near (i : ℋ BID) (f g : ℋ CLight) :=
  ∀ y : ℋ (X 4), K.Modt (bill i y) →
    K.Bd (-uBudget-0.06) (bill i y • (f y - g y))

namespace Near
variable {f g q r : ℋ CLight}

theorem negl (h : ∀ y : ℋ (X 4), K.Negl (f y - g y)) : Near i f g := by
  intro y hy
  dominance only [h y, hy]

theorem refl : Near i f f :=
  negl fun _ => by simp only [sub_self]; exact .zero

theorem symm (h : Near i f g) : Near i g f := fun y hy => by
  simpa only [← smul_neg, neg_sub] using (h y hy).neg

theorem trans (h : Near i f g) (k : Near i g q) : Near i f q := fun y hy => by
  simpa only [← smul_add, sub_add_sub_cancel] using (h y hy).add (k y hy)

theorem add (h : Near i f g) (k : Near i q r) : Near i (f+q) (g+r) := fun y hy => by
  simp only [Pi.add_apply, add_sub_add_comm, smul_add]
  exact (h y hy).add (k y hy)

end Near
end

namespace Transmission

variable {l : ℋ LF} {F : ℋ FVec} {c : ℋ (Column → ℝ)}
  (h : Transmission i v l F c)

include h

theorem damp (m : Ply) {f g : ℋ Script}
    (hf : Initial i f) (hg : Initial i g)
    (hfg : Margin i (-uBudget-0.07) (Line.test (f - g)) ∧
      Margin i (-uBudget-0.07) (phy (f - g))) :
    Near i (post i (launch i m) v.lf f) (post i (launch i m) v.lf g) := fun y _ =>
  ((port h.born m).damp (quiet i h.good) h.clean hf hg
    (by unfold uBudget; price only) hfg.1 hfg.2 y).mono (by price only)

omit [Kit] in
theorem tame (j : Column) : K.Bd 0 (c j) :=
  (h.coeff j).mono (by unfold uBudget; price only)

/-- For corrections, exploit small coefficient: can replace low input by nominal. -/
theorem nominal (m : Ply) (j : Column) {f : ℋ Script} (hf : Initial i f) :
    Near i (post i (launch i m) v.lf (c j • f)) (c j • post i (launch i m) 0 f) := by
  have ht := port h.born m
  refine Near.trans (g := c j • post i (launch i m) v.lf f)
    (.negl (ht.post_smul (quiet i h.good) hf (h.tame j))) ?_
  intro y _
  have hd := ht.post_lip (quiet i h.good) (quiet_zero i) (by simpa using h.small) hf y
  simp only [Pi.smul_apply, ← smul_sub]
  exact (((h.coeff j).smul hd).congr (Ev.all (smul_comm ..))).mono (by price only)

/-- Mail `g` can be attributed, through accuracy, to posting `f`
at the early launch. -/
def Attributes (i : ℋ BID) (l : ℋ LF) (f : ℋ Script) (g : ℋ CLight) :=
  Initial i f ∧ Near i g (post i (launch i .early) l f)

theorem delayed (j : Column) :
    Attributes i v.lf (c j • changeAtEarly i j) (mail i (.late j) (lateY i j) v) := by
  have he : Initial i (changeAtEarly i j) :=
    load_mono (early_packed h.born j) (by norm_num)
  have hl : Initial i (changeAtLate i j) :=
    load_mono (late_packed h.born j) (by norm_num)
  have hp := port h.born .early
  have hs := start h.born (.late j)
  have hy := late_msg h.born j
  -- Use damping to replace the late seed by propagated data times coefficient.
  refine ⟨load_smul0 he (h.tame j), (h.damp (.late j) (init h.born _ hy h.good)
    (load_smul0 hl (h.tame j)) ?_).trans ?_⟩
  · refine (h.late j).margin h.born (h.tame j) hy
      (hp.step_c h.calm he (fun _ _ => .zero) hs (early_le h.born _))
      (by price only) (Ev.all ?_)
    intro _
    rw [map_zero, add_zero]
    rfl
  -- Reduce to nominal and use consistency of posting along the flight.
  · refine (h.nominal _ j hl).trans ((h.nominal _ j he).trans (.negl ?_)).symm
    intro y
    have hd := (hp.posted (quiet_zero i) le_rfl he).continues hs (early_le h.born _) y
    simp only [Pi.smul_apply, ← smul_sub]
    unfold changeAtLate
    dominance only [hd, h.tame j]

omit h [Epoch] [Kit] [Ladder] in
theorem accumulate {ι E F : Type} [Fintype ι] [AddCommMonoid E] [AddCommMonoid F]
    {r : E → F → Prop} {u : E} {w : F} {f : ι → E} {g : ι → F}
    (add : ∀ {a b c d}, r a b → r c d → r (a+c) (b+d))
    (seed : r u w) (each : ∀ j, r (f j) (g j)) :
    r (u + ∑ j, f j) (w + ∑ j, g j) := by
  refine Finset.sum_hom_rel (r := fun x y => r (u+x) (w+y)) (by simpa) ?_
  intro j x y xy
  rw [add_left_comm u, add_left_comm w]
  exact add (each j) xy

/-- Actual early launch, adjusted by the corrections. -/
def adjusted [Cur] (i : BID) (v : Fifth.Low) (c : Column → ℝ) : Script :=
  seed i .early (ink i) v + ∑ j, c j • changeAtEarly i j

/-- Sum all the corrections, using additivity of posting in powers. -/
theorem combine :
    Attributes i v.lf (adjusted i v c)
      (mail i .early (ink i) v + ∑ j, mail i (.late j) (lateY i j) v) := by
  simp only [adjusted, ← Finset.sum_fn, ← Pi.add_def]
  refine accumulate ?_ ⟨init h.born _ (ink_msg h.born) h.good, .refl⟩ h.delayed
  rintro _ _ _ _ ⟨ha, xa⟩ ⟨hb, xb⟩
  refine ⟨ha.add hb, (xa.add xb).trans (Near.symm (.negl ?_))⟩
  exact (port h.born .early).post_add (quiet i h.good) ha hb

theorem comparison :
    Near i (mail i .early (ink i) v + ∑ j, mail i (.late j) (lateY i j) v) (stamp i l F) := by
  have p := PostKit.each h.born
  have ht : Initial i (ticket i l F) := load_mono (p.ticket_packed h.paid) (by price only)
  obtain ⟨ha, hx⟩ := h.combine
  -- Now that we are back at the early time, use damping once more,
  -- this time comparing adjusted data with ticket.
  refine hx.trans ((h.damp _ ha ht ?_).trans ?_)
  · refine h.early.margin h.born (K.const_bd 1) (ink_packed h.born)
      (fun _ hz => (p.home_c h.calm _ hz).mono (by price only)) (by price only) ?_
    evt [early_eq h.born] with he
    have e : ticket i l F = home i + tune i .early (ink i) (cue i.1 l F) := by
      unfold ticket
      dsimp only
      rw [← he]
      rfl
    rw [adjusted, e, one_smul, map_sub, map_sum]
    simp only [changeAtEarly, LinearMap.map_smul_of_tower]
    unfold ink
    abel
  · -- Finally replace the low input, at quadratic cost.
    intro y _
    have hd := (port h.born .early).post_lip
      (quiet i h.good) h.paid.quiet h.quadratic ht y
    refine (hd.mono (by unfold uBudget; price only)).congr ?_
    evt [early_eq h.born] with he
    rw [he]
    rfl

end Transmission

/-! ### Consequences for actual mail -/

omit [Kit] [Ladder] in
theorem ply_sum {E : Type} [AddCommMonoid E] (f : Ply → E) :
    ∑ m, f m = f .early + ∑ j, f (.late j) := by
  let e : Unit ⊕ Column ≃ Ply :=
    { toFun := Sum.elim (fun _ => .early) Ply.late
      invFun := fun
        | .early => .inl ()
        | .late j => .inr j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [← e.sum_comp f, Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

/-- Sharp launch estimates imply billed comparison with the corrected post.
Use at slot (bill is moderate there). -/
theorem actual_stamp {n : ℋ ℕ} {l : ℋ LF} {F : ℋ FVec} {c : ℋ (Column → ℝ)}
    (h : Transmission (0, n) v l F c) {x : ℋ (X 4)}
    (hb : K.Modt (bill (0, n) x)) :
    K.Bd (-uBudget-0.06)
      (bill (0, n) x • (actual v (0, n) x - stamp (0, n) l F x)) := by
  simp only [actual, ply_sum]
  exact h.comparison x hb

theorem actual_echo (hi : Born i) {v' : ℋ Fifth.Low}
    (hv : Low.Good v) (hv' : Low.Good v')
    {τ : RefTime} (hs : Low.Sync τ v v') (ht : τ.past = false) (x : ℋ (X 4)) :
    K.Negl (actual v i x - actual v' (i.shift τ.epochs) (x + τ.offset)) := by
  simp only [actual, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact fun r => Scale.Bd.sum _ (fun m _ =>
    mail_echo hi m (template_msg hi m) hv hv' hs ht x r)

omit [Ladder] in
theorem actual_supp :
    Ev (∀ v i x, actual v i x ≠ 0 → x 0 ∈ window (birth i)) := by
  evt [mail_supp] with h
  intro v i x hx
  by_contra ho
  apply hx
  rw [actual, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => by_contra fun hn => ho (h _ _ _ _ _ hn)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Express
