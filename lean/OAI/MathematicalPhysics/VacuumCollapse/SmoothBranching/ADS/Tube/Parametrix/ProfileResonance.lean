module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix.ProfileHardSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftAPI

/-!
# Reading off polarization from the strobe

Two steps suffice to find ourselves in `Layers`, with the following
more precise information. Associated to the *input* state we have
two arrays of pure modes:

* `launch`, the leading potential amplitude, exactly polarized on
  the slab, of price 0;
* `fore`, a corresponding coframe amplitude, of price 2,
  satisfying the exact leading torsion equation. It induces zero
  speed shift.

After one strobe, the hard potential is within price 1 of `launch`.
After two that continues to hold, the coframe is within price 3 of
`fore`, and on pure modes the *corrected* launch predicts the potential
to price 1.9. These statements use the table bounds for soft variables
(e.g., via `Step`); otherwise they are insensitive to the precise soft
evolution.

We use these results both at intermediate steps of the iteration
(for the current and kinetic corrections) and on the final output
(to retain the polarization and torsion information for stability).

The second part uses polarization to simplify resonant products
and verify the kinetic transport model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Toll.Tactic DecArith FilterAll

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

section
open Broadcast Function
open Lines Rules
local infixl:65 " ⊹ " => stack
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [Setup]
abbrev Foot := Frm (V 4)

section
variable [UIdx]

def Solo (k : Charge) := Band k ∧ ∃ s, Single s k

open Classical in
def sift (a : Hard E) : Hard E := fun k => if Solo k then a k else 0

variable [Load]

def aim (x : State) : Hard Pot := dial gaugeA (pot seed) ⊹ dial tt (pot x)

def launch (x : State) : Hard Pot := sift (aim x)

def lead (k : Charge) (y : V 4) (a : Pot) : Foot :=
  legs (cmpF k y (beamF y a))

def heel (x : State) : Hard Foot :=
  dial gaugeE (shoe seed) ⊹
  tick (fun k y => mapC (lead k y) (launch x k y))

def fore (x : State) : Hard Foot := sift (heel x)

omit [Setup] [UIdx] [Load] in
lemma skim_shoe (d : Shade) (k : Charge) (x : State) (y : V 4) :
    skim d (shoe x k) y = (pulse d k x y).e :=
  pulse_map d k linear.Split.e x y

lemma lead_lin (k : Charge) (y : V 4) : IsLinearMap ℝ (lead k y) := by
  unfold lead; constructor
  · intro _ _; rw [(beamF_lin _).map_add, map_add, linear.legs.map_add]
  · intro _ _; rw [(beamF_lin _).map_smul, map_smul, linear.legs.map_smul]

lemma skim_aim (d : Shade) (k : Charge) (x : State) (y : V 4) :
    skim d (aim x k) y =
      gaugeA k y (skim d (pot seed k) y) + tt k y (skim d (pot x k) y) := by
  simp only [aim, stack, skim, comp_apply, dial, Pi.add_apply, note_add, note_play]

lemma skim_heel (d : Shade) (k : Charge) (x : State) (y : V 4) :
    skim d (heel x k) y =
      gaugeE k y (skim d (shoe seed k) y) +
      w^2 • lead k y (skim d.step (launch x k) y) := by
  simp only [heel, stack, skim, comp_apply, dial, Pi.add_apply, note_add, note_play, tick,
    note_smul, note_rot, note_map _ (lead_lin _ _)]

end

variable {s : Bool} {k : Hy Charge}

omit [Setup] in
lemma skim_sub (d : Shade) (f g : Fld (CX E)) :
    skim d (f-g) = skim d f - skim d g :=
  funext fun y => note_sub d (f y) (g y)

omit [NormedSpace ℝ E] in
lemma Pure.sift_eq (h : Pure s k) (a : Hy (Hard E)) : Ev (sift a k = a k) :=
  filter_all _ => ite_eq_left (show Solo k from ⟨¡h.band, s, ¡h.single⟩)

omit [NormedSpace ℝ E] in
lemma sift_mixed (a : Hy (Hard E)) (h : Ev (Mixed k)) : Ev (sift a k = 0) :=
  h.mono fun m => ite_eq_right (show ¬Solo k from fun ⟨_, _, h⟩ => h.not_mixed m)

omit [NormedSpace ℝ E] in
lemma sift_invalid (a : Hy (Hard E)) (h : ¬Valid k) : Ev (sift a k = 0) :=
  (ev_not.mpr h).mono fun m => ite_eq_right (show ¬Solo k from fun ⟨b, _, h⟩ => m ⟨h.ne, b⟩)

omit [Setup] in
lemma skim_zero (d : Shade) : skim d (E := E) 0 = 0 := funext fun _ => note_zero _

variable [Pick]

lemma Pure.launch_eq (h : Pure s k) (x : Hy State) :
    Ev (launch x k = aim x k) := h.sift_eq _

lemma Pure.fore_eq (h : Pure s k) (x : Hy State) :
    Ev (fore x k = heel x k) := h.sift_eq _

section

variable {v : ℝ} {a b : Hy (Hard E)}

lemma sift_price
    (h : ∀ (s : Bool) (k : Hy Charge), Hit s k → Speck q s v (a k)) :
    Chime q v (sift a) := by
  intro s k hs
  by_cases hk : Valid k
  · have t : Hit s k := ⟨hk.band, hs⟩
    rcases t.split with m|m
    · exact (h s k t).congr ((m.sift_eq a).mono Eq.symm)
    · exact Speck.zero.congr ((sift_mixed a m).mono Eq.symm)
  · exact Speck.zero.congr ((sift_invalid a hk).mono Eq.symm)

variable [Ready]

lemma sift_compare (ha : Fair a)
    (mixed : ∀ (s : Bool) (k : Hy Charge), Hit s k → Ev (Mixed k) → Speck q s v (b k))
    (all : ∀ (s : Bool) (k : Hy Charge), Hit s k → Speck q s v (a k - b k)) :
    Chime q v (a - sift b) := by
  intro s k hs
  change Speck _ _ _ (a k - sift b k)
  by_cases hk : Valid k
  · have t : Hit s k := ⟨hk.band, hs⟩
    rcases t.split with m|m
    · exact (all s k t).congr ((m.sift_eq b).mono fun e => by rw [e])
    · exact ((all s k t).add (mixed s k t m)).congr
        ((sift_mixed b m).mono fun e => by rw [e, sub_zero, sub_add_cancel])
  · refine Speck.zero.congr ?_
    filter_upwards [invalid ha hk, sift_invalid b hk] with _ e f
    rw [e, f, sub_self]

lemma hear_diff [FiniteDimensional ℝ E] {f g : HF (CX E)}
    (h : ∀ d : Shade, Speck q s v (skim d f - skim d g)) :
    Speck q s v (f-g) :=
  hear_all fun d => (h d).congr (.of_forall (skim_sub _ _ _).symm)

lemma skim_gap [FiniteDimensional ℝ E] {f g : HF (CX E)} (d : Shade)
    (h : Speck q s v (f-g)) : Speck q s v (skim d f - skim d g) :=
  (price_note d h).congr (.of_forall (skim_sub _ _ _))

end

lemma Box.pot_fair {x : Hy State} (b : Box x) : Fair (pot x) :=
  b.loose.toFair.map linear.Split.a

lemma Box.shoe_fair {x : Hy State} (b : Box x) : Fair (shoe x) :=
  b.loose.toFair.map linear.Split.e

variable [Ready]

lemma shoe_price {v c w : ℝ} {x : Hy State} (h : Table v c w x.1 x.2) :
    Chime q v (shoe x) :=
  let g := h.chimeU.map linear.legs
  g

variable [SymAPI]

lemma lead_price (h : Hit s k) {v : ℝ} {a : HF Pot} (ha : Speck q s v a) :
    Speck q s v (fun y => lead k y (a y)) := by
  change Speck _ _ _ (fun y => legs (run (cmpF k y) (beamF y (a y))))
  toll [h.valid.price SymAPI.cmpF, beamF_price ha]

section
variable {x : Hy State} (b : Box x)
include b

lemma Box.aim_skim (h : Hit s k) (d : Shade) :
    Speck q s 0 (skim d (aim x k)) := by
  refine Speck.congr (f := fun y => run (gaugeA k y) (skim d (pot seed k) y) +
      run (tt k y) (skim d (pot x k) y)) ?_ (.of_forall (funext (skim_aim _ _ _)).symm)
  toll [h.valid.price SymAPI.gaugeA, seed_box.skim_pot_price h d, h.valid.price SymAPI.tt,
    b.skim_pot_price h d]

lemma Box.launch_price : Chime q 0 (launch x) :=
  sift_price fun _ _ h => hear_all (b.aim_skim h)

lemma Box.heel_skim (h : Hit s k) (d : Shade) :
    Speck q s 2 (skim d (heel x k)) := by
  refine Speck.congr (f := fun y => run (gaugeE k y) (skim d (shoe seed k) y) +
      w^2 • lead k y (skim d.step (launch x k) y)) ?_ (.of_forall (funext (skim_heel _ _ _)).symm)
  toll [h.valid.price SymAPI.gaugeE, price_note d (shoe_price (x := seed) initial_table s k h.active),
    squareSpot, lead_price h (price_note d.step (b.launch_price s k h.active))]

lemma Box.fore_price : Chime q 2 (fore x) :=
  sift_price fun _ _ h => hear_all (b.heel_skim h)

end

section

lemma aim_mixed (x : Hy State) (h : Hit s k) (m : Ev (Mixed k)) :
    Speck q s 1 (aim x k) := by
  have p : Speck q s 1 (pot seed k) := given.mixedA s k m
  refine Speck.congr (f := fun y => playC (gaugeA k y) (pot seed k y))
    (by toll [h.valid.price SymAPI.gaugeA, p]) ?_
  filter_upwards [shape k, m] with _ sh hm
  funext y
  simp only [aim, dial, stack, Pi.add_apply, sh.tt_mixed hm, Pi.zero_apply,
    (linearLeft playC_bi _).map_zero, add_zero]

lemma heel_mixed (x : Hy State) (h : Hit s k) (m : Ev (Mixed k)) :
    Speck q s 3 (heel x k) := by
  have p : Speck q s 3 (shoe seed k) := given.mixedE s k m
  refine Speck.congr (f := fun y => playC (gaugeE k y) (shoe seed k y))
    (by toll [h.valid.price SymAPI.gaugeE, p]) ?_
  have z : Ev (launch x k = 0) := sift_mixed _ m
  filter_upwards [z] with _ hz
  funext y
  simp only [heel, dial, stack, Pi.add_apply, tick, hz, Pi.zero_apply,
    (mapC_lin (lead_lin _ _)).map_zero, rotC_lin.map_zero, smul_zero, add_zero]

end

/-! ## Two strobe steps -/

section

variable {x y : Hy State} (p : Step x y) (h : Valid k) (d : Shade)
include p h

lemma Step.aim_kept : Ev (slab.EqOn (skim d (aim y k)) (skim d (aim x k))) := by
  filter_upwards [p.hard, p.first.reading h] with _ e g w hw
  have a : pulse d k y w = note d (strobe x k w) := by
    rw [pulse, skim, comp_apply, e]
  rw [skim_aim, skim_aim, skim_pot _ _ y, skim_pot _ _ x, a, (g w hw).tt_out]

lemma Step.pot_algebra : Ev (slab.EqOn (skim d (pot y k))
    (fun w' => skim d (aim x k) w' + w^2 • run (cmpH k w') (wake d.step k x w').H)) := by
  filter_upwards [p.hard, p.first.reading h] with _ e g z hz
  have a : pulse d k y z = note d (strobe x k z) := by
    rw [pulse, skim, comp_apply, e]
  beta_reduce
  rw [skim_aim, skim_pot, skim_pot, skim_pot, a, (g z hz).a, run]

lemma Step.shoe_algebra : Ev (slab.EqOn (skim d (shoe y k)) (fun z =>
    gaugeE k z (skim d (shoe seed k) z) + w^2 • legs (cmpF k z (wake d.step k x z).F))) := by
  filter_upwards [p.hard, p.first.reading h] with _ e g z hz
  have a : pulse d k y z = note d (strobe x k z) := by
    rw [pulse, skim, comp_apply, e]
  beta_reduce
  rw [skim_shoe, skim_shoe, a, (g z hz).e]
end

/-- What we know after *one* step about the potential, or after two. -/
structure Focus (x y : Hy State) : Prop where
  input : Box x
  tight : Tight y
  pot_close : Chime q 1 (pot y - launch x)

structure Detail (x z : Hy State) : Prop extends Focus x z where
  corrected {s : Bool} {k : Hy Charge} : Pure s k →
    Speck q s 1.9 (pot z k - Fast.correct k (launch x k))
  shoe_close : Chime q 3 (shoe z - fore x)

section

variable {x y : Hy State} (g : Focus x y) (h : Hit s k) (d : Shade)

omit [SymAPI] in
lemma Focus.pot_gap (g : Focus x y) (h : Hit s k) (d : Shade) :
    Speck q s 1 (skim d (pot y k) - skim d (launch x k)) :=
  skim_gap d (g.pot_close s k h.active)

variable [EngineAPI] [SepAPI]
include g h

lemma Focus.wake_vs_slow :
    Speck q s (-0.1) ((Res.H ∘ wake d k y) - Fast.slowR (skim d (launch x k))) := by
  have e := slowR_comparison (g.tight.skim_pot_price h d).fine
    (price_note d (g.input.launch_price s k h.active)).fine (g.pot_gap h d)
  refine Speck.congr (((e.mono (by darith)).add (g.tight.trio_price h d)).add
    ((g.tight.grease_price h d).mono (by darith))) ?_
  filter_upwards [g.tight.wake_eq d k] with _ r
  rw [r, add_sub_right_comm, add_sub_right_comm]

lemma Focus.wake_vs_F :
    Speck q s 1 (fun z => (wake d k y z).F - beamF z (skim d (launch x k) z)) := by
  have e := g.tight.flank_step h d g.tight.table le_rfl
  refine Speck.congr (((e.map linear.Res.F).mono (by darith)).add (beamF_price (g.pot_gap h d))) ?_
  refine .of_forall (funext fun z => ?_)
  rw [wake_F, Pi.add_apply, Pi.sub_apply, (beamF_lin z).map_sub, add_sub_assoc]
end

section
variable [EngineAPI] [SepAPI] {x y z : Hy State}

private lemma Step.kept_focus (p : Step y z) (b : Box x)
    (c : ∀ (k : Hy Charge), Valid k → ∀ d,
      Ev (slab.EqOn (skim d (aim y k)) (skim d (aim x k)))) : Focus x z := by
  refine ⟨b, p.last, sift_compare p.last.pot_fair (fun _ _ => aim_mixed x) ?_⟩
  intro s k h
  refine hear_diff fun d => ?_
  refine speck_agree ((p.last.skim_pot_price h d).sub (b.aim_skim h d))
    (g := fun u => w^2 • run (cmpH k u) ((Res.H ∘ wake d.step k y) u))
    (by toll [squareSpot, h.valid.price SymAPI.cmpH, p.first.wakeH_price h d.step]) ?_
  filter_upwards [p.pot_algebra h.valid d, c k h.valid d] with _ e f u hu
  rw [Pi.sub_apply, e hu, ← f hu]
  exact add_sub_cancel_left _ _

lemma Step.focus (p : Step x y) : Focus x y :=
  p.kept_focus p.first (fun _ _ _ => .of_forall (fun _ => rfl))

omit [SymAPI] [EngineAPI] [SepAPI] in
private lemma raise_H {k : Hy Charge} {f : HF (Tri HP)}
    (m : Spot slab q 0 (cmpH k)) (h : Speck q s (-0.1) f) :
    Speck q s 1.9 (fun u => w^2 • run (cmpH k u) (f u)) := by
  toll [squareSpot, m, h]

private lemma Step.corrected (p : Step x y) (r : Step y z) (h : Pure s k) :
    Speck q s 1.9 (pot z k - Fast.correct k (launch x k)) := by
  refine hear_diff fun d => ?_
  have e := price_note d (correct_price h.valid (p.first.launch_price s k h.active))
  refine speck_agree ((r.last.skim_pot_price h.toHit d).sub e)
    (raise_H (h.valid.price SymAPI.cmpH) (p.focus.wake_vs_slow h.toHit d.step)) ?_
  filter_upwards [p.aim_kept h.valid d, r.pot_algebra h.valid d, h.launch_eq x] with _ i j l u hu
  have e : skim d (Fast.correct k (launch x k)) u = skim d (launch x k) u +
      w^2 • cmpH k u (Fast.slowR (skim d.step (launch x k)) u) := note_correct _ _ _ _
  rw [Pi.sub_apply, j hu, e]
  beta_reduce
  rw [i hu, ← l, add_sub_add_left_eq_sub, Pi.sub_apply]
  simp only [comp_apply, run, map_sub, smul_sub]

omit [SymAPI] [EngineAPI] [SepAPI] in
private lemma raise_F {k : Hy Charge} {f : HF (Two TAlg)}
    (m : Spot slab q 0 (cmpF k)) (h : Speck q s 1 f) :
    Speck q s 3 (fun u => w^2 • legs (run (cmpF k u) (f u))) := by
  toll [squareSpot, m, h]

lemma Step.detail (p : Step x y) (r : Step y z) : Detail x z := by
  refine ⟨r.kept_focus p.first (fun _ => p.aim_kept), p.corrected r,
    sift_compare r.last.shoe_fair (fun _ _ => heel_mixed x) ?_⟩
  intro s k h
  refine hear_diff fun d => ?_
  have t := price_note d (shoe_price (x := z) r.last.table s k h.active)
  refine speck_agree (t.sub (p.first.heel_skim h d))
    (raise_F (h.valid.price SymAPI.cmpF) (p.focus.wake_vs_F h d.step)) ?_
  filter_upwards [r.shoe_algebra h.valid d] with _ i u hu
  rw [Pi.sub_apply, i hu, skim_heel]
  beta_reduce
  rw [add_sub_add_left_eq_sub]
  simp only [run, lead, map_sub, linear.legs.map_sub, smul_sub]

end

/-! ## Exact polarization of the leading arrays -/

section
omit [Pick] [Ready] [SymAPI]

omit [Setup] in
lemma wedge_long (p : V 4) (a : V 4) :
    wedgeK p (long4 p a) = 0 := by
  have m : (fun i j => p i • p j • a - p j • p i • a) = fun _ _ => 0 := by
    funext i j; rw [smul_comm, sub_self]
  refine (congrArg two m).trans (Prod.ext rfl ?_)
  funext i; fin_cases i <;> rfl

variable [Load]

def chief (s : Bool) (y : V 4) (a : Pot) :=
  wedge₂ (optic s y) (loop y a)

lemma chief_lin (s : Bool) (y : V 4) : IsLinearMap ℝ (chief s y) := by
  unfold chief; constructor
  · intro _ _; rw [(loop_lin _).map_add, bi_wedge₂.add_right]
  · intro _ _; rw [(loop_lin _).map_smul, bi_wedge₂.smul_right]

lemma polar_iff {y : V 4} {a : Pot} : Polar s y a ↔ chief s y a = 0 := by
  rw [Polar, chief, loop, kin_here]

lemma polar_zero (s : Bool) (y : V 4) : Polar s y 0 :=
  polar_iff.mpr (chief_lin _ _).map_zero

lemma polar_add {y : V 4} {a b : Pot} (h : Polar s y a) (g : Polar s y b) :
    Polar s y (a+b) := by
  rw [polar_iff] at *
  rw [(chief_lin ..).map_add, h, g, add_zero]

lemma polar_sub {y : V 4} {a b : Pot} (h : Polar s y a) (g : Polar s y b) :
    Polar s y (a-b) := by
  rw [polar_iff] at *
  rw [(chief_lin ..).map_sub, h, g, sub_self]

variable [UIdx]

structure Aligned (s : Bool) (k : Charge) (y : V 4) (a : CX Pot) (e : CX Foot) : Prop where
  polar (d) : Polar s y (note d a)
  null_speed (d) : speed s y (note d e) = 0
  torsion (d) :
    freq • wedgeK (moment k y) (note d.step e) + de (beamF y (note d a)) = 0

lemma aligned_zero (s : Bool) (k : Charge) (y : V 4) : Aligned s k y 0 0 where
  polar d := by rw [note_zero]; exact polar_zero ..
  null_speed d := by rw [note_zero, map_zero]
  torsion d := by
    rw [note_zero, note_zero, (linearRight (bi.wedgeK (E := V 4)) _).map_zero, smul_zero,
      (beamF_lin y).map_zero, linear.de.map_zero, add_zero]

variable {j : Charge} {y : V 4}

lemma aligned_of (rows : Rows j y) (sh : Shape j) (hs : Single s j)
    (a : CX Pot) (e : CX Foot) (b : Shade → Foot)
    (ha : ∀ d, Polar s y (note d a))
    (he : ∀ d, note d e = gaugeE j y (b d) + w^2 • lead j y (note d.step a)) :
    Aligned s j y a e := by
  have tor (d) : wedgeK (moment j y) (lead j y (note d a)) = de (beamF y (note d a)) ∧
      speed s y (lead j y (note d a)) = 0 :=
    rows.torsion hs (ha d) _
  refine ⟨ha, fun d => ?_, fun d => ?_⟩
  · rw [he, map_add, map_smul, (tor _).2, rows.speed_gauge hs, smul_zero, add_zero]
  · rw [he, bi.wedgeK.add_right, sh.gaugeE_eq, wedge_long, zero_add, bi.wedgeK.smul_right, (tor _).1]
    rw [freq, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ wpos.ne'), one_smul, note_back,
      (beamF_lin _).map_neg, linear.de.map_neg, neg_add_cancel]

lemma launch_solo (h : Solo j) (x : State) : launch x j = aim x j := ite_eq_left h
lemma fore_solo (h : Solo j) (x : State) : fore x j = heel x j := ite_eq_left h

lemma aligned_joint (rows : Rows j y) (sh : Shape j) (i : Illuminated s y) (hs : Single s j)
    (solo : Solo j) (x : State) :
    Aligned s j y (launch x j y) (fore x j y) := by
  refine aligned_of rows sh hs _ _ (fun d => skim d (shoe seed j) y) ?_ ?_
  · intro d
    change Polar s y (skim d (launch x j) y)
    rw [launch_solo solo, skim_aim, rows.gaugeA_single hs, sh.tt_single hs]
    exact polar_add (i.kin_long _) (i.kin_send _)
  · intro d
    rw [fore_solo solo]
    exact skim_heel d j x y

lemma aligned_off (x : State) (solo : Solo j)
    (p : pot x j y = 0) (a : pot seed j y = 0) (e : shoe seed j y = 0) :
    Aligned s j y (launch x j y) (fore x j y) := by
  have l : launch x j y = 0 := by
    rw [launch_solo solo, aim]
    simp only [dial, stack, Pi.add_apply, a, p, play_zero, add_zero]
  have f : fore x j y = 0 := by
    rw [fore_solo solo, heel]
    simp only [dial, stack, Pi.add_apply, tick, e, l, play_zero, (mapC_lin (lead_lin _ _)).map_zero,
      rotC_lin.map_zero, smul_zero, add_zero]
  rw [l, f]
  exact aligned_zero ..

structure Lamps : Prop where
  shape (k : Charge) : Shape k
  light (s : Bool) : ∀ y ∈ slab ∩ closure (tube s (r/2)), Illuminated s y
  rows : ∀ k, k ≠ 0 → Band k → ∀ y ∈ slab ∩ joint k, Rows k y

lemma Lamps.joint (l : Lamps) (hy : y ∈ slab ∩ joint j) (hs : j s ≠ 0) :
    Illuminated s y :=
  l.light s y ⟨hy.1, hy.2 _ hs⟩

def ChorusLine (x : State) := ∀ s k, Single s k → ∀ y ∈ slab,
  Aligned s k y (launch x k y) (fore x k y)

lemma launch_no (x : State) (h : ¬Solo j) : launch x j = 0 := ite_eq_right h
lemma fore_no (x : State) (h : ¬Solo j) : fore x j = 0 := ite_eq_right h

end

lemma lamps : Ev Lamps := by
  filter_upwards [SymAPI.shape, SymAPI.illuminates, SymAPI.rows, loaded] with _ sh i rows l
  have g : r / 2 < r * 0.8 := by darith [collar_half]
  exact ⟨sh, fun s y hy => i s y ⟨hy.1, l.closure_tube g hy.2⟩, rows⟩

lemma Box.sheet {x : Hy State} (b : Box x) : Ev (ChorusLine x) := by
  filter_upwards [lamps, b.pot_fair.legal, seed_box.pot_fair.legal, seed_box.shoe_fair.legal] with _ l p a e
  intro s j hs y hy
  by_cases m : Solo j
  · by_cases h : y ∈ joint j
    · exact aligned_joint (l.rows j hs.ne m.1 y ⟨hy, h⟩) (l.shape j)
        (l.joint ⟨hy, h⟩ hs.1) hs m x
    · exact aligned_off x m (p.carried _ _ h) (a.carried _ _ h) (e.carried _ _ h)
  · rw [launch_no _ m, fore_no _ m, Pi.zero_apply, Pi.zero_apply]
    exact aligned_zero ..

/-! ## The layer conditions -/

def twistLeg [UIdx] [Load] (k : Charge) (a : Fld Pot) (e : Fld Foot) : Fld (Two (V 4)) :=
  fun y => freq • wedgeK (moment k y) (e y) + de (beamF y (a y))

section
open scoped PolyFamily
omit [Pick] [Ready] [SymAPI]
variable [Load] (d : Shade) (k : Charge) (x : State)

lemma skim_polarLeak (s : Bool) :
    skim d (fun y => polarLeak s y (x.2 k y)) = fun y => chief s y (skim d (pot x k) y) := by
  funext y
  change note d (leftC wedge₂ (optic s y) (leftC kinetic (leg y) (pot x k y))) = _
  rw [note_left _ bi_wedge₂, note_left _ bi.kinetic]
  rfl

variable [UIdx]

lemma skim_torsionLeak [EngineAPI] :
    skim d (fun y => torsionLeak k y (x.2 k y)) =
      twistLeg k (skim d (pot x k)) (skim d.step (shoe x k)) := by
  have g : IsLinearMap ℝ (map₂ (Prod.fst : HP → V 4)) := by poly_fam
  funext y
  change note d (freq • rotC (leftC wedgeK (moment k y) (shoe x k y)) +
    (refSol y).I.Ω • mapC (map₂ Prod.fst) (leftC kinetic (leg y) (pot x k y))) = _
  rw [note_add, note_smul, note_rot, note_left _ bi.wedgeK,
    note_smul, note_map _ g, note_left _ bi.kinetic,
    twistLeg, beamF, EngineAPI.Fℓ_de]
  rfl

lemma twist_zero : twistLeg k 0 0 = 0 := by
  funext y; rw [twistLeg, Pi.zero_apply, Pi.zero_apply, (beamF_lin y).map_zero,
    (linearRight (bi.wedgeK (E := V 4)) _).map_zero, linear.de.map_zero, smul_zero, add_zero, Pi.zero_apply]

lemma twist_sub (a b : Fld Pot) (e f : Fld Foot) :
    twistLeg k (a-b) (e-f) = twistLeg k a e - twistLeg k b f := by
  funext y
  simp only [twistLeg, Pi.sub_apply, (beamF_lin y).map_sub,
    (linearRight (bi.wedgeK (E := V 4)) _).map_sub, linear.de.map_sub, smul_sub]
  abel

end

section
omit [SymAPI]

lemma chief_price {v : ℝ} {a : HF Pot} (h : Speck q s v a) :
    Speck q s v (fun y => chief s y (a y)) := by
  unfold chief
  toll [(optic_spot s).rate q0, loop_price h]

lemma twist_price {v t : ℝ} {a : HF Pot} {e : HF Foot} (hk : Valid k)
    (ha : Speck q s v a) (he : Speck q s t e) (ht : v+2 ≤ t) :
    Speck q s v (twistLeg k a e) := by
  unfold twistLeg
  toll [freqSpot, hk.pSpot, he.mono ht, beamF_price ha]
end

section
variable {x z : Hy State}

lemma Focus.polar_layer (f : Focus x z) (hs : Ev (Single s k)) :
    Speck q s 1 (fun y => polarLeak s y (z.2 k y)) := by
  refine hear_all fun d => ?_
  simp only [skim_polarLeak]
  have h := hs.mono fun g => g.1
  refine speck_agree (chief_price (price_note d (box_pot f.tight.toBox s k h)))
    (chief_price (skim_gap d (f.pot_close s k h))) ?_
  filter_upwards [f.input.sheet, hs] with _ sheet g y hy
  have t : chief s y (skim d (launch x k) y) = 0 :=
    polar_iff.mp ((sheet _ _ g y hy).polar d)
  beta_reduce
  rw [Pi.sub_apply, (chief_lin s y).map_sub, t, sub_zero]

variable [EngineAPI] (f : Detail x z)
include f

lemma Detail.torsion_layer (hs : Ev (Single s k)) :
    Speck q s 1 (fun y => torsionLeak k y (z.2 k y)) := by
  refine hear_all fun d => ?_
  simp only [skim_torsionLeak]
  have h := hs.mono fun g => g.1
  by_cases hk : Valid k
  · refine speck_agree (twist_price hk (price_note d (box_pot f.tight.toBox s k h))
      (price_note d.step (shoe_price f.tight.table s k h)) (by darith))
      (twist_price hk (skim_gap d (f.pot_close s k h)) (skim_gap d.step (f.shoe_close s k h))
       (by darith)) ?_
    filter_upwards [f.input.sheet, hs] with _ sheet g y hy
    have t : twistLeg k (skim d (launch x k)) (skim d.step (fore x k)) y = 0 :=
      (sheet _ _ g y hy).torsion d
    rw [twist_sub, Pi.sub_apply, t, sub_zero]
  · refine Speck.zero.congr ?_
    filter_upwards [invalid f.tight.pot_fair hk, invalid f.tight.shoe_fair hk] with _ p e
    rw [p, e, skim_zero, skim_zero, twist_zero]

lemma Detail.layers : Layers z.1 z.2 := by
  refine ⟨f.tight.table, fun s k m => ?_, fun s k m => ?_, fun _ _ => f.polar_layer,
    fun _ _ => f.torsion_layer⟩
  · change Speck _ _ _ (shoe z k)
    have t : Ev (fore x k = 0) := sift_mixed _ m
    exact (f.shoe_close s k (m.mono fun h => h s)).congr
      (t.mono fun e => by beta_reduce; rw [Pi.sub_apply, e, sub_zero])
  · change Speck _ _ _ (pot z k)
    have t : Ev (launch x k = 0) := sift_mixed _ m
    exact (f.pot_close s k (m.mono fun h => h s)).congr
      (t.mono fun e => by beta_reduce; rw [Pi.sub_apply, e, sub_zero])

end

/-! ## Launch differences -/

omit [Setup] [Pick] [Ready] [SymAPI] in
lemma play_twice {L : E →L[ℝ] E} (h : ∀ x, L (L x) = L x) (a : CX E) :
    playC L (playC L a) = playC L a :=
  Prod.ext (h _) (h _)

omit [Pick] [Ready] [SymAPI] in
lemma launch_diff [UIdx] [Load] {k : Charge} (hk : Solo k) (x z : State) (y : V 4) :
    (launch x k - launch z k) y = playC (tt k y) (pot x k y - pot z k y) := by
  simp only [launch_solo hk, aim, dial, stack, Pi.sub_apply, Pi.add_apply,
    add_sub_add_left_eq_sub, (linearRight playC_bi (tt k y)).map_sub]

omit [Pick] [Ready] [SymAPI] in
lemma pureSolo (h : Pure s k) : Ev (Solo k) :=
  filter_all _ => ⟨¡h.band, s, ¡h.single⟩

variable {x z : Hy State} (b : Box x) (c : Box z) (h : Pure s k)
include b c h

lemma Box.launch_diff_tt :
    Ev (Fast.PureTT k (launch x k - launch z k)) := by
  filter_upwards [h.valid.rows, pureSolo h, b.pot_fair.carried k, c.pot_fair.carried k]
    with _ r solo bx cz y hy
  rw [launch_diff solo]
  by_cases hj : y ∈ joint k
  · exact play_twice (r y ⟨hy, hj⟩).tt_idem _
  · rw [bx _ hj, cz _ hj, sub_self, play_zero, play_zero]

omit [SymAPI] in
lemma Box.launch_diff_initial :
    Ev (∀ y : V 4, y 0 = firstTime → (launch x k - launch z k) y = 0) := by
  filter_upwards [pureSolo h, b.old.hard, c.old.hard, span] with _ solo bx cz g y hy
  have hp : y ∈ past := mark_past g ⟨hy.ge, hy.le.trans first_mark.le⟩
  have e : pot x k y = pot z k y :=
    congrArg (mapC Split.a) ((bx k hp).trans (cz k hp).symm)
  rw [launch_diff solo, e, sub_self, play_zero]

end

/-!
# Resonant products

Continuing the tube parametrix, we treat two quadratic source terms:
the current (`rush`) and the quadratic part of the kinetic form
(`knot`). Approximate them by `reson` and `braid` respectively. Use
leading polarized modes of the potential, leading modes of the coframe
and the soft coframe.

The crucial algebra is in pure modes of these products (for the current,
also the zero mode). In fact:

* Same-sheet polarized pair current is an **exact** null square. It
  produces an aligned source in the soft problem. It vanishes in the
  cokernel of the hard kinetic equation.
* The same-sheet kinetic quadratic interaction, upon fast exterior
  differentiation and cokernel projection, vanishes as well. The term
  from soft coframe doesn't vanish, and is the speed correction that
  necessitates phase shift.
* Cross-sheets don't contribute in these modes: we are dealing with
  leading *pure* amplitudes.

With this understood we verify the error bounds for using the
fast polarization solver.
-/

open Broadcast Function
open Lines Rules
local infixl:65 " ⊹ " => stack
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [Setup]

/-! ## Approximating the quadratic terms -/

section
variable [UIdx] [Load]

def noteA (x : State) : Amp Pot := (0, launch x)
def noteL (x : State) : Amp (Two HP) := serve kinetic leg (noteA x)
def noteE (x z : State) : Amp Foot := (Split.e ∘ z.1, fore x)

def reson (x : State) := mix link (noteA x) (noteL x)
def braid (x z : State) := mix kinetic (noteE x z) (noteA x)

end

omit [Setup] [NormedSpace ℝ E] in
lemma hardOnly_add (x y : Amp E) : hardOnly (x+y) = hardOnly x + hardOnly y :=
  Prod.ext (zero_add _).symm rfl

section
variable [UIdx] {B : E → F → G} (h : IsBilinearMap ℝ B)
include h

lemma mix_add_left (x y : Amp E) (z : Amp F) :
    mix B (x+y) z = mix B x z + mix B y z := by
  have r : IsBilinearMap ℝ (flip B) := reverse_bi h
  simp only [mix, Prod.fst_add, (serve_bi h).add_left,
    (serve_bi r).add_right, hardOnly_add, blend, (hum_bi h).add_left, format_lin.map_add]
  abel

lemma mix_add_right (x : Amp E) (y z : Amp F) :
    mix B x (y+z) = mix B x y + mix B x z := by
  have r : IsBilinearMap ℝ (flip B) := reverse_bi h
  simp only [mix, Prod.fst_add, (serve_bi h).add_right,
    (serve_bi r).add_left, hardOnly_add, blend, (hum_bi h).add_right, format_lin.map_add]
  abel

lemma mix_gap (x x' : Amp E) (y y' : Amp F) :
    mix B (x-x') y ⊹ mix B x' (y-y') = mix B x y - mix B x' y' := by
  unfold stack
  rw [eq_sub_iff_add_eq, add_assoc, ←mix_add_right h, sub_add_cancel, ←mix_add_left h, sub_add_cancel]
end

section
variable [Pick]

lemma Weight.congr {d : ℕ} {v : ℝ} {u t : Hy (Amp E)}
    (h : Weight d v u) (e : Ev (u=t)) : Weight d v t :=
  ⟨h.soft.congr (e.mono fun z => congrArg Prod.fst z),
    h.hard.congr (e.mono fun z => congrArg Prod.snd z)⟩

variable [Ready] {x y : Hy State}

lemma Box.note_price [SymAPI] (b : Box x) : Weight 1 0 (noteA x) :=
  ⟨Fog.zero, b.launch_price⟩

lemma Focus.note_gap (f : Focus x y) :
    Weight 1 0.9 (mapA Split.a y - noteA x) := by
  refine ⟨?_, f.pot_close.mono (by darith)⟩
  change Fog _ _ _ _ (Split.a ∘ y.1 - 0)
  simp only [sub_zero]
  exact f.tight.table.soft.aFog.mono (by push_cast; darith) (by push_cast; darith)

lemma Focus.lab_gap (f : Focus x y) :
    Weight 1 0.9 (lab y - noteL x) := by
  refine (f.note_gap.serve_const bi.kinetic legSpot).congr (.of_forall ?_)
  intro
  rw [lab, noteL, eq_sub_iff_add_eq, ←(serve_bi bi.kinetic).add_right, sub_add_cancel]

lemma Focus.current_gap [SymAPI] (f : Focus x y) :
    Weight 2 0.9 (rush y - reson x) := by
  have m := f.note_gap.mix link_bi f.tight.loose.lab_weight
  have n := f.input.note_price.mix link_bi f.lab_gap
  exact ((m.mono (by darith)).join (n.mono (by darith))).congr (.of_forall (mix_gap link_bi ..))

omit [Ready] in
lemma Detail.foot_gap (f : Detail x y) :
    Weight 0 3 (mapA Split.e y - noteE x y) := by
  refine ⟨?_, f.shoe_close⟩
  change Fog _ _ _ _ (Split.e ∘ y.1 - Split.e ∘ y.1)
  simp only [sub_self]; exact Fog.zero

variable [SymAPI]

lemma Detail.foot_price (f : Detail x y) :
    Weight 0 1.9 (noteE x y) :=
  ⟨f.tight.loose.e_weight.soft, f.input.fore_price.mono (by darith)⟩

lemma Detail.braid_gap (f : Detail x y) :
    Weight 1 2.8 (knot y - braid x y) := by
  have m := f.foot_gap.mix bi.kinetic (f.tight.loose.weight.map linear.Split.a)
  have n := f.foot_price.mix bi.kinetic f.note_gap
  exact ((m.mono (by darith)).join (n.mono (by darith))).congr (.of_forall (mix_gap bi.kinetic ..))

end

/-! ## Which interactions can occur -/

def sectionOf (i : Charge) : Bool := decide (i false = 0)

omit [Setup] in
lemma section_active {i : Charge} (hi : i ≠ 0) : i (sectionOf i) ≠ 0 := by
  obtain ⟨s, hs⟩ := active_sheet hi
  unfold sectionOf
  by_cases h : i false = 0
  · rw [decide_eq_true h]
    cases s
    · exact (hs h).elim
    · exact hs
  · rw [decide_eq_false h]; exact h

section
variable [UIdx]

def seats (s : Bool) := (overtones 0).filter (sectionOf · = s)

/-- If both inputs are solo, they must be on the given sheet. -/
def Resonant (s : Bool) (k : Charge) (t : Finset Charge) : Prop :=
  ∀ i ∈ t, Solo i → Solo (k-i) → Single s i ∧ Single s (k-i)

lemma seats_res (s : Bool) : Resonant s 0 (seats s) := by
  rintro i hi ⟨_, u, hu⟩ -
  have e := (Finset.mem_filter.mp hi).2
  have m := section_active hu.ne
  rw [e] at m
  obtain rfl := hu.sheet m
  exact ⟨hu, by rw [zero_sub]; exact single_neg.mpr hu⟩

omit [Setup] [UIdx] in
private lemma single_input {s u v : Bool} {i j k : Charge}
    (h : Single s k) (hi : Single u i) (hj : Single v j) (e : k = i+j) :
    Single s i := by
  by_cases q : s = u
  · exact q.symm ▸ hi
  have z := hi.2 s (Ne.symm q)
  have p := h.1
  rw [e, Pi.add_apply, z, zero_add] at p
  obtain rfl := hj.sheet p
  have l := h.2 u q
  rw [e, Pi.add_apply, hj.2 u q, add_zero] at l
  exact (hi.1 l).elim

lemma single_res {s : Bool} {k : Charge} (h : Single s k) :
    Resonant s k (overtones k) := by
  rintro i _ ⟨_, u, hi⟩ ⟨_, v, hj⟩
  exact ⟨single_input h hi hj (by abel), single_input h hj hi (by abel)⟩

end

def strum (t : Finset Charge) (B : E → F → G) (u : Amp E) (v : Amp F) (k : Charge) :
    Fld (CX G) :=
  ∑ i ∈ t, fun x => biC B (u.2 i x) (v.2 (k-i) x)

omit [Setup] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma bi_note_mem {B : E → F → G} {x : CX E} {y : CX F} (P : Submodule ℝ G)
    (h : ∀ d e : Shade, B (note d x) (note e y) ∈ P) (d : Shade) :
    note d (biC B x y) ∈ P := by
  have a := P.sub_mem (h .re .re) (h .im .im)
  have b := P.add_mem (h .re .im) (h .im .re)
  cases d
  · exact a
  · exact P.neg_mem b
  · exact P.neg_mem a
  · exact b

lemma strum_res [UIdx] {t : Finset Charge} {k : Charge} {s : Bool} {y : V 4}
    {B : E → F → G} {u : Amp E} {v : Amp F}
    (hb : IsBilinearMap ℝ B) (r : Resonant s k t)
    (hu : ∀ i, ¬Solo i → u.2 i y = 0) (hv : ∀ j, ¬Solo j → v.2 j y = 0)
    (P : Submodule ℝ G)
    (h : ∀ i j, Single s i → Single s j → ∀ d e,
      B (note d (u.2 i y)) (note e (v.2 j y)) ∈ P)
    (d : Shade) : note d (strum t B u v k y) ∈ P := by
  rw [strum, Finset.sum_apply]
  have e (f : Charge → CX G) : note d (∑ i ∈ t, f i) = ∑ i ∈ t, note d (f i) :=
    map_sum (note_lin d).mk' f t
  rw [e]
  refine P.sum_mem fun i hi => ?_
  by_cases a : Solo i
  · by_cases b : Solo (k-i)
    · obtain ⟨hi, hj⟩ := r i hi a b
      exact bi_note_mem P (h _ _ hi hj) d
    · rw [hv _ b, (linearRight (biC_bi hb) _).map_zero, note_zero]
      exact P.zero_mem
  · rw [hu _ a, (linearLeft (biC_bi hb) _).map_zero, note_zero]
    exact P.zero_mem

variable {s : Bool}

section
variable [UIdx] [Load] (x z : State) (y : V 4)

/-- Partial beat sum. -/
def beatCurrent (t : Finset Charge) (k : Charge) : Fld (CX Current) :=
  strum t link (noteA x) (noteL x) k

def beatSide (s : Bool) : Fld Current :=
  Prod.fst ∘ beatCurrent x (seats s) 0

lemma noteA_soft : (noteA x).1 y = 0 := rfl

lemma noteL_soft : (noteL x).1 y = 0 :=
  (linearRight bi.kinetic _).map_zero

lemma noteA_no (i : Charge) (h : ¬Solo i) : (noteA x).2 i y = 0 :=
  congrFun (launch_no x h) y

lemma noteE_no (i : Charge) (h : ¬Solo i) : (noteE x z).2 i y = 0 :=
  congrFun (fore_no x h) y

lemma noteL_no (i : Charge) (h : ¬Solo i) : (noteL x).2 i y = 0 := by
  change leftC kinetic (leg y) ((noteA x).2 i y) = _
  rw [noteA_no x y i h, (linearRight (leftC_bi bi.kinetic) _).map_zero]

lemma reson_soft :
    (reson x).1 y = beatSide x false y + beatSide x true y := by
  have e : beatCurrent x (seats false) 0 + beatCurrent x (seats true) 0 =
      hum link (noteA x) (noteL x) 0 := by
    have t : seats true = (overtones 0).filter (fun i => ¬sectionOf i = false) := by simp [seats]
    rw [t]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  rw [reson, mix_soft, Pi.add_apply, noteA_soft, (linearLeft link_bi _).map_zero,
    zero_add, ←e]
  rfl

variable {k : Charge}

lemma reson_hard (hk : k ≠ 0) :
    (reson x).2 k y = beatCurrent x (overtones k) k y := by
  rw [reson, mix_hard _ _ hk]
  simp only [Pi.add_apply, noteA_soft, noteL_soft, (linearLeft (leftC_bi link_bi) _).map_zero,
    (linearRight (rightC_bi link_bi) _).map_zero, zero_add]
  rfl

omit [UIdx] in
lemma aligned_link (l : Illuminated s y) {a b : Pot} (ha : Polar s y a) (hb : Polar s y b) :
    link a (loop y b) ∈ ℝ ∙ whole s y := by
  rw [link]
  change (2:ℝ)⁻¹ • JC (refSol y).e a b ∈ _
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr ⟨_, (l.JC_whole ha hb).symm⟩)

lemma aligned_current (l : Illuminated s y) (hy : y ∈ slab) (f : ChorusLine x)
    {t : Finset Charge} (r : Resonant s k t) (d : Shade) :
    note d (beatCurrent x t k y) ∈ ℝ ∙ whole s y := by
  refine strum_res link_bi r (noteA_no x y) (noteL_no x y) _ ?_ d
  intro i j hi hj p q
  have e : note q ((noteL x).2 j y) = loop y (note q (launch x j y)) :=
    note_left q bi.kinetic (leg y) _
  rw [e]
  exact aligned_link y l ((f s i hi y hy).polar p) ((f s j hj y hy).polar q)

lemma reson_sound (l : Illuminated s y) (hy : y ∈ slab) (f : ChorusLine x)
    (hk : Single s k) (d : Shade) (i : Tcr) :
    soundOut s y (HJ i (pulse d k (reson x) y)) = 0 := by
  obtain ⟨c, e⟩ := Submodule.mem_span_singleton.mp
    (aligned_current x y l hy f (single_res hk) d)
  rw [pulse, skim, comp_apply, reson_hard _ _ hk.ne, ← e, bi.HJ.smul_right,
    map_smul, l.soundOut_whole, smul_zero]

omit [UIdx] in
lemma leg_sound (l : Illuminated s y) (a : Pot) (ha : Polar s y a) (e : Foot) :
    soundOut s y (wedge₂ (optic s y) (kinetic e a)) =
      -speed s y e • hear s y a := by
  rw [kin_as]
  exact l.soundOut_speed ha e

lemma aligned_braid (l : Illuminated s y) (hy : y ∈ slab) (f : ChorusLine x)
    (hk : Single s k) (d : Shade) :
    soundOut s y (wedge₂ (optic s y)
      (note d (hum kinetic (noteE x z) (noteA x) k y))) = 0 := by
  let L : Two HP →ₗ[ℝ] V 2 :=
    (soundOut s y).toLinearMap.comp (linearRight bi_wedge₂ (optic s y)).mk'
  refine strum_res bi.kinetic (single_res hk) (noteE_no x z y) (noteA_no x y) (LinearMap.ker L) ?_ d
  intro i j hi hj p q
  change soundOut s y (wedge₂ _ (kinetic (note p (fore x i y)) (note q (launch x j y)))) = 0
  rw [leg_sound _ l _ ((f s j hj y hy).polar q), (f s i hi y hy).null_speed p, neg_zero, zero_smul]

lemma braid_hard (hk : k ≠ 0) (d : Shade) :
    pulse d k (braid x z) y =
      kinetic (z.1 y).e (note d (launch x k y)) +
      note d (hum kinetic (noteE x z) (noteA x) k y) := by
  rw [pulse, skim, comp_apply, braid, mix_hard _ _ hk]
  simp only [Pi.add_apply, noteA_soft, (linearRight (rightC_bi bi.kinetic) _).map_zero,
    add_zero, note_add, note_left _ bi.kinetic]
  rfl

lemma braid_sound (l : Illuminated s y) (hy : y ∈ slab) (f : ChorusLine x)
    (hk : Single s k) (d : Shade) :
    soundOut s y (freq • wedge₂ (moment k y) (pulse d k (braid x z) y)) =
      -((winding s (k s) : ℝ) * drift s z.1 y) • hear s y (note d (launch x k y)) := by
  rw [hk.moment, Pi.smul_apply, bi_wedge₂.smul_left, smul_smul, freq, beat_norm, map_smul,
    braid_hard _ _ _ hk.ne, bi_wedge₂.add_right, map_add, aligned_braid x z y l hy f hk d,
    add_zero, leg_sound y l _ ((f s k hk y hy).polar d), smul_smul, mul_neg]
  rfl
end

section
variable [UIdx] [Load]

def clean (d : Shade) (k : Charge) (x z : State) (y : V 4) :=
  HJ (refSol y).I (pulse d k (reson x) y) +
    wedge₂ (notch z k y) (loop y (skim d.step (launch x k) y)) +
    freq • wedge₂ (moment k y) (pulse d.step k (braid x z) y)

lemma clean_sound (d : Shade) {k : Charge} {x : State} (z : State) {y : V 4}
    (l : Illuminated s y) (hy : y ∈ slab) (f : ChorusLine x) (hk : Single s k) :
    soundOut s y (clean d k x z y) =
      (dot4 (notch z k y) (beam s y) - winding s (k s) * drift s z.1 y) •
        hear s y (note d.step (launch x k y)) := by
  rw [clean, map_add, map_add, reson_sound x y l hy f hk, zero_add,
    braid_sound x z y l hy f hk, loop, kin_here, skim, comp_apply, l.soundOut_angle ((f s k hk y hy).polar _)]
  rw [sub_eq_add_neg, add_smul]

end

section
variable [Pick] [Ready]

lemma Weight.pulse_gap [FiniteDimensional ℝ E] {u v : Hy (Amp E)} {n : ℕ} {r : ℝ} {k : Hy Charge}
    (w : Weight n r (u-v)) (h : Hit s k) (d : Shade) :
    Speck q s r (pulse d k u - pulse d k v) :=
  skim_gap d (w.hard s k h.active)

lemma Detail.trio_gap [SymAPI] {x z : Hy State} (f : Detail x z) {k : Hy Charge}
    (h : Hit s k) (d : Shade) :
    Speck q s 0.8 (trio d k z - clean d k x z) := by
  refine Speck.congr (f := fun y =>
    HJ (refSol y).I ((pulse d k (rush z) - pulse d k (reson x)) y) +
    wedge₂ (notch z k y) (loop y ((skim d.step (pot z k)-skim d.step (launch x k)) y)) +
    freq • wedge₂ (moment k y) ((pulse d.step k (knot z) - pulse d.step k (braid x z)) y))
    ?_ (.of_forall (funext fun y => ?_))
  · toll [refSpot, f.current_gap.pulse_gap h d, f.tight.notch_price h.valid,
      loop_price (f.pot_gap h d.step), freqSpot, h.valid.pSpot, f.braid_gap.pulse_gap h d.step]
  · simp only [Pi.sub_apply, trio, pulse_loop, clean, (linearRight bi.HJ _).map_sub,
      (loop_lin y).map_sub, (linearRight (bi_wedge₂ (E := HP)) _).map_sub, smul_sub]
    abel
end

/-! ## Aligned soft source -/

variable [Pick] [Ready]

omit [Pick] in
lemma seats_cost (s : Bool) : Size 0 (Nat.cast (R := ℝ) (seats s).card) := by
  refine Size.real.mpr (.trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_)
    (Size.real.mp (overtones_cost 0)))
  exact .of_forall (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..)))

variable [SymAPI] {x : Hy State}

lemma Box.side_price (b : Box x) (s : Bool) :
    Speck q s 0 (beatSide x s) := by
  refine Speck.map (L := Prod.fst) linFst (f := beatCurrent x (seats s) 0) ?_
  refine Speck.hsum (seats_cost s) fun i hi => ?_
  have w := b.note_price
  have u : Weight 1 0 (noteL x) := w.serve_const bi.kinetic legSpot
  obtain ⟨g, h⟩ := overtones_ne (hi.mono fun e => (Finset.mem_filter.mp e).1)
  refine (bi_active link_bi w.hard u.hard g h (s := s) ?_).mono (by darith)
  filter_upwards [hi, g] with _ m n
  left
  rw [← (Finset.mem_filter.mp m).2]
  exact section_active n

lemma Box.side_aligned (b : Box x) (s : Bool) :
    Ev (∀ y ∈ slab, beatSide x s y ∈ ℝ ∙ whole s y) := by
  filter_upwards [(b.side_price s).supp, lamps, b.sheet] with _ c l f y hy
  by_cases h : y ∈ closure (tube s (r/2))
  · exact aligned_current x y (l.light s y ⟨hy, h⟩) hy f (seats_res s) .re
  · rw [c y h]; exact Submodule.zero_mem _

def spray [Load] (g : Fld Current) : Fld Res :=
  fun y => drip (refSol y) (g y)

omit [Setup] [Pick] [Ready] [SymAPI] in
lemma spray_lin [Load] : IsLinearMap ℝ spray :=
  ⟨fun _ _ => funext fun _ => drip_bi.add_right _ _ _,
    fun _ _ => funext fun _ => drip_bi.smul_right _ _ _⟩

omit [Pick] [Ready] [SymAPI] in
lemma drip_whole [Load] (u : Split) (y : V 4) :
    (drip u (whole s y)).H = -u.I.Ω • Soft.pp s y := by
  funext i
  rw [drip, Pi.smul_apply, Soft.pp]
  exact Prod.ext (smul_zero _).symm rfl

lemma Box.side_lead (b : Box x) (s : Bool) :
    Soft.Lead s (spray (beatSide x s)) where
  profile :=
    have a : Speck q s 0 (spray (beatSide x s)) := by
      unfold spray; toll [refSpot, b.side_price s]
    (a.rod qpos 2).mono (by push_cast; darith)
  slots := .of_forall (fun y => by rw [spray, drip]; exact ⟨rfl, rfl⟩)
  aligned := by
    filter_upwards [b.side_aligned s] with _ h y hy
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.mp (h y hy)
    rw [spray, ←e, drip_bi.smul_right, linear.Res.H.map_smul, drip_whole, smul_smul]
    exact ⟨_, rfl⟩

omit [Pick] [Ready] [SymAPI] in
lemma spray_pair [UIdx] [Load] (x : State) :
    spray (reson x).1 = spray (beatSide x false) + spray (beatSide x true) := by
  rw [← spray_lin.map_add]
  exact congrArg spray (funext (reson_soft x))

/-! ## Verification for the fast solver

We'll be given a speed estimate from the soft solver. On core arguments,
the speed correction sampled along the central plane (minus base's)
matches the actual one to order 2; to higher order late.
-/

def Window [UIdx] (m t : ℝ) : Prop :=
  m = 0 ∨ (m = b/10 ∧ separated ≤ t)

def slip [Load] (s : Bool) (u : Fld Split) (y : V 4) :=
  heart s u y - heart s base y - drift s u (chart s y)

def Tracking (z : Hy State) : Prop :=
  ∀ (s : Bool) (m : ℝ) (y : Hy (V 4)), RayCore y → Ev (Window m (y 0)) →
    Size (2+m) (slip s z.1 y)

variable {m : ℝ}

omit [Pick] [Ready] [SymAPI] in
lemma window_split {t : Hy ℝ} (h : Ev (Window m t)) :
    m = 0 ∨ (m = b/10 ∧ Ev (separated ≤ t)) :=
  (ev_or.mp h).imp ev_const.mp (fun e => (ev_and.mp e).imp ev_const.mp id)

omit [SymAPI] in
private lemma core_reduce {f : HF E} {v : ℝ} (hf : Speck q s v f)
    (g : ∀ z : Hy (V 4), RayCore z → Ev (Window m (z 0)) → Size m (f (chart s z)))
    (y : Hy (V 4)) (hy : Ev (y ∈ slab)) (ht : Ev (Window m (y 0))) : Size m (f y) := by
  by_cases h : Ev (y ∈ closure (tube s (r/2)))
  · let z : Hy (V 4) := back s y
    have u : Ev (OnRay s y z) :=
      filter_all _ => onRay_back ((¡loaded).closure_tube (collar_half.trans collar_inner) ¡h)
    have a : Ev (z ∈ slab ∩ disc r) :=
      filter_all _ => ⟨((¡u).inSlab ¡loaded).mp ¡hy, (¡u).valid⟩
    have t : Ev (Window m (z 0)) := by
      filter_upwards [u, loaded, ht] with _ p l t
      rw [←p.time l]
      exact t
    have b : Size m (f (chart s z)) := by
      by_cases c : Size 1 (transverse z)
      · exact g z ⟨a, c⟩ t
      · exact hf.rapid z a c m
    exact b.congr (filter_all _ => ((¡u).read (¡hf.fine).2).symm)
  · exact Size.zero.congr (filter_all _ => ((¡hf.supp) y ¡(ev_not.mpr h)).symm)

def leftover [Load] [UIdx] (d : Shade) (k : Charge) (x z : State) :=
  (Res.H ∘ wake d k z) -
  Fast.slowR (skim d (Fast.correct k (launch x k))) -
  clean d k x z

variable [EngineAPI] [SepAPI] {k : Hy Charge} {z : Hy State}

namespace Detail

variable (f : Detail x z) (h : Pure s k) (d : Shade)
include f h

lemma remainder_price : Speck q s 0.8 (leftover d k x z) := by
  have a := slowR_comparison (f.tight.skim_pot_price h.toHit d).fine
    (price_note d (correct_price h.valid (f.input.launch_price s k h.active))).fine
    (skim_gap d (f.corrected h))
  have t := f.trio_gap h.toHit d
  refine Speck.congr (((a.mono (by darith)).add t).add
    ((f.tight.grease_price h.toHit d).mono (by darith))) ?_
  filter_upwards [f.tight.wake_eq d k] with _ e
  rw [leftover, e]
  abel

omit [EngineAPI] [SepAPI] in
lemma clean_ray {u : Hy (V 4)} (hu : RayCore u) :
    Ev (run (cok k (chart s u)) (clean d k x z (chart s u)) =
      (winding s (k s) : ℝ) • slip s z.1 u •
        run (hear s (chart s u)) (skim d.step (launch x k) (chart s u))) := by
  have a := core_disc hu.2 (r/2) (by darith [Setup.r_pos])
  filter_upwards [lamps, loaded, f.input.sheet, h.single, f.tight.kick_ray h.single hu, a, hu.1]
    with _ l L c hk kick a hz
  have hz := (L.slab_chart s u).mpr hz.1
  have i := l.light s _ ⟨hz, subset_closure (chart_mem_tube s a)⟩
  rw [run, (l.shape k).cok_single hk, clean_sound d z i hz c hk, notch, kick, ← mul_sub,
    slip, smul_smul, run, skim, comp_apply]

omit [EngineAPI] [SepAPI] in
lemma peel {u : Hy (V 4)} (hu : Ev (u ∈ slab)) :
    Ev (note d (test_cok z k u - Fast.predict k (launch x k) u) =
      run (cok k u) (leftover d k x z u) + run (cok k u) (clean d k x z u)) := by
  filter_upwards [f.tight.reading h.valid, hu] with _ g hu
  rw [note_sub, (g u hu).signal, Fast.predict, note_play, note_slow, run, run,
    ← map_add, leftover, Pi.sub_apply, sub_add_cancel, Pi.sub_apply, map_sub, comp_apply]

lemma core_cost (t : Tracking z) {u : Hy (V 4)}
    (hu : RayCore u) (ht : Ev (Window m (u 0))) :
    Size m (note d (test_cok z k (chart s u) - Fast.predict k (launch x k) (chart s u))) := by
  have hm : m ≤ 0.8 := by
    rcases window_split ht with rfl | ⟨rfl, _⟩
    · darith
    · darith [Setup.b_le]
  have p := (RayPt.of_chart s hu.1).slabX
  refine Size.congr ?_ ((f.peel h d p).mono Eq.symm)
  refine Size.add ?_ (Size.congr ?_ ((f.clean_ray h d hu).mono Eq.symm))
  · refine Size.mono ?_ hm
    toll [(h.valid.price SymAPI.cok).val p, (f.remainder_price h d).val hu.1]
  · toll [turn_cost h.band s, t s m u hu ht, (SymAPI.hear s).spot.val p,
      (price_note d.step (f.input.launch_price s k h.active)).val hu.1]

lemma model_error (t : Tracking z) (y : Hy (V 4))
    (hy : Ev (y ∈ slab)) (ht : Ev (Window m (y 0))) :
    Size m (test_cok z k y - Fast.predict k (launch x k) y) := by
  have a := f.input.launch_price s k h.active
  refine core_reduce ((f.tight.cok_price h.toHit).sub
    ((predict_price h.valid a).mono (by darith))) ?_ y hy ht
  intro u hu ht
  let e (d : Shade) : Hy (V 2) :=
    note d (test_cok z k (chart s u) - Fast.predict k (launch x k) (chart s u))
  have p (d : Shade) : Size m (e d) := f.core_cost h d t hu ht
  change Size m (e .re, e .im)
  toll [p .re, p .im]

lemma model (t : Tracking z) :
    Fast.Model s k (test_cok z k) (launch x k) where
  single := h.single
  band := h.band
  input := ⟨_, f.tight.cok_price h.toHit⟩
  input_past := f.tight.cok_past k
  amp := f.input.launch_price s k h.active
  polar := by
    filter_upwards [f.input.sheet, h.single] with _ a hk y hy
    exact ⟨(a s k hk y hy).polar .re, (a s k hk y hy).polar .im⟩
  error y hy := f.model_error h t y hy (.of_forall (.inl rfl))

variable {x' z' : Hy State}

lemma gap_error (t : Tracking z) (g : Detail x' z') (t' : Tracking z')
    (y : Hy (V 4)) (hy : Ev (y ∈ slab)) (ht : Ev (Window m (y 0))) :
    Size m ((test_cok z k - test_cok z' k) y - Fast.predict k (launch x k-launch x' k) y) := by
  refine ((f.model_error h t y hy ht).sub (g.model_error h t' y hy ht)).congr ?_
  have p := predict_sub h.valid (f.model h t).amp (g.model h t').amp
  filter_upwards [p] with _ e
  rw [e, Pi.sub_apply, Pi.sub_apply]
  abel

lemma gap_model (t : Tracking z) (g : Detail x' z') (t' : Tracking z') :
    Fast.Model s k (test_cok z k-test_cok z' k) (launch x k-launch x' k) where
  single := h.single
  band := h.band
  input := ⟨_, (f.tight.cok_price h.toHit).sub (g.tight.cok_price h.toHit)⟩
  input_past := by
    filter_upwards [f.tight.cok_past k, g.tight.cok_past k] with _ e a y hy
    rw [Pi.sub_apply, e hy, a hy, Pi.zero_apply, sub_self]
  amp := (f.model h t).amp.sub (g.model h t').amp
  polar := by
    filter_upwards [(f.model h t).polar, (g.model h t').polar] with _ a c y hy
    exact ⟨polar_sub (a y hy).1 (c y hy).1, polar_sub (a y hy).2 (c y hy).2⟩
  error y hy := f.gap_error h t g t' y hy (.of_forall (.inl rfl))

lemma gap_boost (t : Tracking z) (g : Detail x' z') (t' : Tracking z') :
    Fast.Boost k (test_cok z k-test_cok z' k) (launch x k-launch x' k) where
  polarized := f.input.launch_diff_tt g.input h
  init := f.input.launch_diff_initial g.input h
  late y hy := f.gap_error h t g t' y (hy.mono And.left) (hy.mono fun j => .inr ⟨rfl, j.2⟩)

end Detail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix
