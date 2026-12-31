module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof.Meter

/-!
# Transpose the displacement solver

We already know the displacement response on canonical coordinates
and that the pinned part is exactly solvable, with a price estimate
and preservation of high angular frequencies. We now transpose
to *make arbitrary data*, i.e. a jet with desired visible coordinates
and desired vector of constraint rows. This works on either background.

* Test against the columns of the inverse: this recovers all the
  remaining coordinates. We get estimates (including for existing
  solutions) and the basis for a creation formula.
* To ensure the formula actually realizes all constraints, we show
  detecting against these columns is enough. This uses superposition,
  hence needs the liftable family. It's important to work up to
  a bigger width.
* The two variants for the means address the slowly varying tones.
  For solving we restore means to the pins (invoking `Pays` for
  estimates). For recovering jets from the *ordinary* visible
  coordinates, we can use the ordinary pins instead, avoiding that
  loss entirely.

The toric obstruction in `TuneIn` is seen by exact torque. `Pays`
covers division for the *near*-obstruction in the purely slow sector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

variable {D R : Type} [Reps D R] {U : Set D}
variable {G : Rest} {l : Label} {w p r : ℝ} {v v' x y : Ribbon}
variable {a : Mark} {A Z : Song} {h k : MF}

/-! ## Auxiliary forms of the pairing -/

theorem above_spin (hx : Above w x) : Above w (spin x) := by
  intro a ha; simp [spin,hx a.flip ha]

theorem above_add (hx : Above w x) (hy : Above w y) : Above w (x+y) := by
  intro a ha; rw [Pi.add_apply,hx a ha,hy a ha,add_zero]

section
variable [RoundKit] [GenericTheory]

theorem dot_zero_right (hx : Padded x) : dot x 0 = 0 := by
  obtain ⟨w,h⟩ := hx
  obtain ⟨z,hz⟩ := exists_cover w
  rw [h.dot_eq .zero hz]
  simp

theorem omega_add_spin (hv : Padded v) (hx : Padded x) (hy : Padded y) :
    omega (v + spin x) y = omega v y + dot x y := by
  rw [← omega_spin hx hy]
  exact add_dot hv hx.spin hy.spin

theorem omega_against_high (hv : Pad w v) (hx : Padded x) (hh : Above w x) :
    omega v x = 0 := by
  obtain ⟨z,hz⟩ := exists_cover w
  have e a : v a * spin x a = 0 := by
    rcases eq_or_ne (v a) 0 with h|h
    · rw [h,zero_mul]
    rw [above_spin hh _ (hv.freq _ h),mul_zero]
  rw [omega,hv.dot_eq hx.spin hz]
  simp_rw [e]
  simp

end

theorem Stick.sub (H : Stick l w h) (K' : Stick l w k) : Stick l w (h-k) := by
  simpa [sub_eq_add_neg] using H.add (K'.smul (-1))

theorem Stick.zero_of (H : Stick l w h) (hp : ∀ p, JetPrice p h) : h = 0 := by
  funext X
  let Y := Function.update X 2 0
  have hy : Y 2 = 0 := by simp [Y]
  have e := H.ruler Y hy (X 2)
  rw [zero_of_price (fun p => (hp p Y hy).1),zero_of_price (fun p => (hp p Y hy).2)] at e
  simpa [Y] using e

namespace Facing

variable [RoundKit] [Surface] [ArcTheory] [ProfileTheory]

theorem stick_inj [Edge] (F : Facing G l w) (H : Stick l w h) (K' : Stick l w k)
    (e : track l G 0 h = track l G 0 k) : h = k := by
  have z : track l G 0 (h-k) = 0 := by rw [F.track_sub H.reg K'.reg,e,sub_self]
  have S := H.sub K'
  refine sub_eq_zero.mp (S.zero_of fun p => ?_)
  simpa using F.jet_price S.reg S.flo S.normal (z ▸ Pad.zero)
    (p := p+101*w) (by rw [z]; exact Price.zero)

end Facing

variable [Request] [Design] [Forecast] {s : Stage} {i : Beat} {o : Option Rest} {M : Prop}

/-! ## Visible slots at the given choice of pins -/

def seen (s : Stage) (i : Beat) (M : Prop) :=
  mask fun a => ¬ Seat s i M a.flip

theorem seen_base (s : Stage) (hz : M → i.2 = 0) :
    seen s i M = sight s i := by rw [seen,seat_base s hz,sight_mask]

theorem seen_neg (s : Stage) (i : Beat) (M) : seen s (-i) M = seen s i M := by
  rw [seen,seat_neg,seen]

theorem seen_pad (s : Stage) (i : Beat) (M) (hv : Pad w v) :
    Pad w (seen s i M v) :=
  hv.mask ((liftsOn_seat s M (.const i) (liftsOn_flip .id)).not)

theorem split (s : Stage) (i : Beat) (M) (hv : Pad w v) :
    ∃ x, Sheet s (-i) M w x ∧ v = seen s i M v + spin x := by
  refine ⟨_,Sheet.trim _ _ _ hv.spin.neg,?_⟩
  rw [trim,seat_neg, ← spin_neg, mask_spin,spin_spin]
  funext a
  by_cases h : Seat s i M a.flip <;> simp [seen,mask,h]

theorem seen_spin (hx : Sheet s (-i) M w x) : seen s i M (spin x) = 0 := by
  rw [seen,←seat_neg s i,mask_spin]
  convert spin_zero using 2
  funext a
  rw [mask,Mark.flip_flip]
  split
  · exact mask_eq_iff.mp hx.fixed a ‹_›
  · rfl

theorem Sheet.dot_trim [GenericTheory] [RoundKit] (hx : Sheet s i M w x)
    (hy : Pad r y) : dot x y = dot x (PinProof.trim s i M y) :=
  dot_eq_of_prod hx.pad.padded hy.padded hx.pad.padded
    (Sheet.trim _ _ _ hy).pad.padded fun a => by
      by_cases h : Seat s i M a
      · rw [PinProof.trim, mask_pos h]
      rw [mask_eq_iff.mp hx.fixed a h, zero_mul, zero_mul]

/-! ## Working below top width -/

structure Work (s : Stage) (o : Option Rest) (i : Beat) (w : ℝ) : Prop
    extends Scene s o i w where
  width : w ≤ s.bandN

/-- Bigger width covering the test box. -/
def wide (s : Stage) := 1.5*s.bandN

def key (s : Stage) : Zed :=
  Classical.epsilon fun z => Covers s.bandN z ∧ Price (-wide s) z.val

abbrev box (s : Stage) := Mark.box (key s)

theorem below_wide (s : Stage) : s.bandN < wide s := by
  unfold wide; linarith [bandN_pos s]

theorem wide_below (s : Stage) : wide s < 2*s.bandN := by
  unfold wide; linarith [bandN_pos s]

theorem key_spec (s : Stage) : Covers s.bandN (key s) ∧ Price (-wide s) (key s).val :=
  Classical.epsilon_spec (cutoff (bandN_pos s).le (below_wide s))

theorem member_price (h : a ∈ box s) : Price (-wide s) a.key.val :=
  key_price (key_spec s).2 h

namespace Work

theorem neg (C : Work s o i w) : Work s o (-i) w :=
  ⟨C.toScene.neg,C.width⟩

theorem le (C : Work s o i w) : w ≤ wide s :=
  C.width.trans (below_wide s).le

theorem big (C : Work s o i w) : Scene s o i (wide s) :=
  C.toScene.mono C.le (wide_below s).le

theorem in_box (C : Work s o i w) (ha : Price (-w) a.key.val) : a ∈ box s :=
  (key_spec s).1 _ (ha.mono (neg_le_neg C.width))

end Work

/-! ## Columns -/

def Active (s : Stage) (i : Beat) (M : Prop) (a : Mark) :=
  a ∈ box s ∧ Seat s i M a

open Classical in
def stab (s : Stage) (i : Beat) (M : Prop) (a : Mark) : Ribbon :=
  if Active s i M a then tap a else 0

theorem stab_apply (s : Stage) (i M) {a b} (h : b ≠ a) :
    stab s i M a b = 0 := by
  unfold stab
  split <;> simp [tap,h]

theorem sheet_stab_of (h : Active s i M a → Price (-w) a.key.val) :
    Sheet s i M w (stab s i M a) := by
  constructor
  · unfold stab
    split
    · exact pad_single (h ‹_›) _
    · exact .zero
  · apply mask_eq_iff.mpr
    intro b hb
    rcases eq_or_ne b a with rfl|e
    · rw [stab,ite_eq_right (fun h => hb h.2)]; rfl
    · exact stab_apply _ _ _ e

theorem sheet_stab (s : Stage) (i M a) : Sheet s i M (wide s) (stab s i M a) :=
  sheet_stab_of (fun h => member_price h.1)

theorem price_stab (s : Stage) (i M a) : Price 0 (stab s i M a) := by
  unfold stab
  split
  · exact price_tap a
  · exact Price.zero

def col (s : Stage) (o : Option Rest) (i : Beat) (M : Prop) (a : Mark) :=
  dial s o i M (stab s i M a)

theorem Sheet.inactive (C : Work s o i w) (hx : Sheet s i M w x)
    (h : ¬Active s i M a) : x a = 0 :=
  of_not_not fun e => h ⟨C.in_box (hx.pad.freq _ e),of_not_not fun n =>
    e (mask_eq_iff.mp hx.fixed _ n)⟩

theorem dot_stab [GenericTheory] [RoundKit] (C : Work s o i w) (hx : Sheet s i M w x)
    (a) : dot x (stab s i M a) = x a := by
  unfold stab
  split
  · rename_i h
    exact (dot_comm ..).trans (dot_tap (member_price h.1) hx.pad.padded)
  · exact (dot_zero_right hx.pad.padded).trans (hx.inactive C ‹_›).symm

theorem rows_stab (s : Stage) (M) {b : D → Beat} {a : D → Mark}
    (hb : LiftsOn b U) (ha : LiftsOn a U) :
    Rows (fun d => stab s (b d) M (a d)) U := by
  classical
  have h : LiftsOn (fun d => Active s (b d) M (a d)) U :=
    (liftsOn_box _ ha).and (liftsOn_seat s M hb ha)
  unfold Rows Function.uncurry stab tap
  simp only [ite_apply, Pi.single_apply, Pi.zero_apply]
  exact (Rows.ofLiftsOn h).if_then_else
    ((LiftsOn.id.snd.eq (Rows.ofLiftsOn ha)).if_then_else (.const 1) (.const 0)) (.const _)

section

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

namespace Work

theorem columns (C : Work s o i w) (M a) :
    Score s i M (wide s) (col s o i M a) ∧ reading s o i M (col s o i M a) = stab s i M a :=
  C.big.dialed (sheet_stab ..)

theorem big_voice (C : Work s o i w) (M a) :
    Voiced (twist s i) (wide s) (col s o i M a) :=
  (C.columns M a).1.voice

theorem big_pad (C : Work s o i w) (M a) :
    Pad (wide s) (response s o i (col s o i M a)) :=
  C.big.facing.pad_sway (C.big_voice M a)

theorem voice (C : Work s o i w) (M) (ha : Price (-w) a.key.val) :
    Voiced (twist s i) w (col s o i M a) :=
  (C.dialed (M := M) (sheet_stab_of fun _ => ha)).1.voice

theorem zero (C : Work s o i w) (ha : ¬Active s i M a) : col s o i M a = 0 := by
  rw [col,stab,ite_eq_right ha,C.dial_zero]

theorem high (C : Work s o i w) (M) (ha : ¬Price (-w) a.key.val) :
    HighVoice (twist s i) w (col s o i M a) :=
  C.big.dial_high (sheet_stab ..) C.toScene fun _ hb =>
    stab_apply _ _ _ fun e => ha (e ▸ hb)

theorem dot_col (C : Work s o i w) (hx : Sheet s i M w x) (a) :
    dot x (response s o i (col s o i M a)) = x a := by
  rw [hx.dot_trim (C.big_pad M a)]
  change dot x (reading s o i M _) = _
  rw [(C.columns M a).2,dot_stab C hx]

end Work

theorem rows_col (M) {b : D → Beat} {a : D → Mark}
    (hb : LiftsOn b U) (ha : LiftsOn a U) (C : ∀ d ∈ U, Work s o (b d) w) :
    Rows (fun d => col s o (b d) M (a d)) U :=
  rows_dial hb (rows_stab s M hb ha) (fun d hd => (C d hd).big)
    (fun _ _ => sheet_stab ..) (wide_below s) (fun _ _ => price_stab _ _ _ _)

end

/-! ## Column completeness -/

omit [Request] [Design] [Forecast] in
private theorem integral_zero {μ : MeasureZ D} {f : D → KC}
    (h : ∀ d ∈ μ.set, f d = 0) : ∫ᶻ d, f d ∂μ = 0 :=
  (integralZ_congr h).trans (by simp)

theorem score_chorus [GenericTheory] [IntegrationTheory] {μ : MeasureZ D} [μ.Finite]
    {z : D → Song} (hz : Rows z μ.set) (hv : ∀ d ∈ μ.set, Score s i M w (z d)) :
    Score s i M w (chorus μ z) := by
  refine ⟨voiced_chorus hz (fun d hd => (hv d hd).voice),fun h j hj => ?_⟩
  exact (coeff_integral _ (hz.rapply j) _).trans (integral_zero
    (fun d hd => (hv d hd).normalized h j hj))

theorem Scene.reading_chorus [GenericTheory] [IntegrationTheory]
    [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
    [RoundKit] [Edge] [Surface]
    {μ : MeasureZ D} [μ.Finite] {z : D → Song}
    (C : Scene s o i w) (hz : Rows z μ.set)
    (hv : ∀ d ∈ μ.set, Score s i M w (z d)) (ha : Price (-w) a.key.val) :
    reading s o i M (chorus μ z) a = ∫ᶻ d, reading s o i M (z d) a ∂μ := by
  by_cases h : Seat s i M a
  · simp only [reading,trim,mask,h,↓reduceIte]
    exact C.facing.sway_chorus hz (fun d hd => (hv d hd).voice) ha
  simp [reading,trim,mask,h]

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

/-- Test on all scores by superposition. -/
theorem Work.echo_test (C : Work s o i w) (hl : Lifts A)
    (he : ∀ a, echo A (col s o i M a) = 0)
    (hz : Score s i M w Z) : echo A Z = 0 := by
  let v := reading s o i M Z
  have hv : Sheet s i M w v := C.sheet hz
  let z (a : box s) := v a • col s o i M a
  let μ := tabZ (box s)
  have hr : Rows z μ.set :=
    (rows_col M (.const i) LiftsOn.id.val (fun _ _ => C)).rsmul
      (LiftsOn.id.val.post hv.pad.lifts)
  have ok : ∀ a ∈ μ.set, Score s i M (wide s) (z a) := fun _ _ =>
    (C.columns M _).1.smul _
  have H := score_chorus hr ok
  have r a : reading s o i M (z a) = v a • stab s i M a :=
    (C.big.reading_smul (C.columns M a).1 _).trans (congrArg _ (C.columns M a).2)
  suffices Z = chorus μ z by
    rw [this, echo_chorus hl hr]
    exact integral_zero fun a _ => by unfold z; rw [echo_comm,echo_smul,echo_comm,he,mul_zero]
  symm
  apply C.big.reading_inj H (hz.mono C.le)
  funext a
  change _ = v a
  by_cases ha : Price (-wide s) a.key.val
  swap
  · rw [(C.big.sheet H).pad.van ha,(hv.pad.mono C.le).van ha]
  rw [C.big.reading_chorus hr ok ha]
  simp only [r,Pi.smul_apply,smul_eq_mul]
  by_cases h : a ∈ box s
  · unfold μ
    rw [tabInt_single ⟨a,h⟩]
    · change v a * stab s i M a a = _
      by_cases hh : Active s i M a
      · simp [stab,hh,tap]
      rw [hv.inactive C hh,zero_mul]
    · intro b hb
      rw [stab_apply _ _ _ (fun e => hb (Subtype.ext e.symm)),mul_zero]
  · refine Eq.trans (integral_zero fun b _ => ?_) (hv.inactive C (fun e => h e.1)).symm
    rw [stab_apply _ _ _ (fun e : a = b.val => h (e ▸ b.property)),mul_zero]

end

theorem voiced_tuneIn (h : TuneIn s w i A) : Voiced (twist s i) w A :=
  .make h.uniform h.twist

/-- Signed response Song, in constraint units. -/
abbrev rung (s : Stage) (o : Option Rest) := tuneRow (ground s o) 0

theorem Scene.tune [ProfileTheory] [Surface] [ArcTheory] [TransferTheory] [FilterTheory]
    (C : Scene s o i w) (H : Stick (toneAt s o i) w h) :
    TuneIn s w i (rung s o h) := by
  have hv := C.facing.voiced_tune H.uniform H.flo
  refine ⟨C.tick,hv.uniform,hv.head,?_⟩
  rintro rfl
  obtain ⟨p,hp⟩ := C.facing.vac
  have e := H.flo
  rw [toneAt_zero] at e
  exact (Surface.torque C.facing.valid C.facing.gaussian).toric_mean H.reg H.normal.sym
    e.still hp

theorem tune_zero (hi : Tick s i) : TuneIn s w i 0 :=
  let hv : Voiced (twist s i) w 0 := .zero
  ⟨hi,hv.uniform,hv.head,fun _ _ _ => mean_const _⟩

theorem tune_sub {B} (ha : TuneIn s w i A) (hb : TuneIn s w i B) :
    TuneIn s w i (A-B) :=
  let hv := (voiced_tuneIn ha).sub (voiced_tuneIn hb)
  ⟨ha.tick,hv.uniform,hv.head,fun e _ h =>
    by simp only [Pi.sub_apply,mean_sub,ha.mean_zero e _ h,hb.mean_zero e _ h,sub_self]⟩

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

/-- Test completeness. At zero beat ignore toric means by solvability. -/
theorem Work.total (C : Work s o i w) (ha : TuneIn s w i A)
    (he : ∀ a, echo A (col s o (-i) True a) = 0) : A = 0 := by
  have hv := voiced_tuneIn ha
  suffices h : ∀ j k, coeff (twist s i) (part A j) k = 0 by
    funext u j
    have e : part A j = (0 : K → KC) := by
      rw [← (RoundKit.coeff (hv j).round).play,← (RoundKit.coeff (Round.zero (m := twist s i))).play,
        coeff_zero,show coeff (twist s i) (part A j) = 0 from funext (h j)]
    exact congrFun e u
  intro j k
  by_cases hk : Price (-w) k.val
  swap
  · exact of_not_not (fun n => hk (((RoundKit.coeff (hv j).round).bars C.nonneg C.tone
      (hv j).uniform).freq k n))
  by_cases hb : i = 0 ∧ toric j ∧ k = 0
  · obtain ⟨rfl,hj,rfl⟩ := hb
    rw [twist_zero, coeff_at_zero]
    exact ha.mean_zero rfl _ hj
  let f := solo (twist s (-i)) k
  let Z : Song := fun u => Pi.single j (f u)
  have hz : part Z j = f := funext fun _ => Pi.single_eq_same ..
  have hz' j' (h : j' ≠ j) : part Z j' = 0 := funext fun _ => Pi.single_eq_of_ne h _
  have sf := RoundKit.solo (twist s (-i)) k
  rw [coeff_eq_mean, ← twist_neg]
  have sZ : Score s (-i) True w Z := by
    constructor
    · intro a
      rcases eq_or_ne j a with rfl|h
      · rw [hz]; exact ⟨sf.round,sf.uniform C.nonneg C.neg.tone hk⟩
      · rw [hz' _ (Ne.symm h)]; exact Vocal.zero
    · intro d a ha
      have hi : i = 0 := neg_eq_zero.mp (Prod.ext d.1 (d.2 trivial))
      rcases eq_or_ne j a with rfl|h
      · rw [hz]
        exact (sf.coeff 0).trans (ite_eq_right (fun hk => hb ⟨hi,ha,hk⟩))
      · rw [hz' _ (Ne.symm h),coeff_zero]; rfl
  have t := C.neg.echo_test ha.uniform.lifts he sZ
  exact (mean_congr (fun u => (mul_comm (f u) _).trans (dotProduct_single (A u) _ j).symm)).trans t

end

/-! ## The transpose formula -/

/-- Ribbon storing missing coordinates. -/
def shadow (s : Stage) (o : Option Rest) (i : Beat) (M : Prop)
    (A : Song) (v : Ribbon) : Ribbon :=
  fun a =>
    let Z := col s o (-i) M a
    echo A Z - omega v (response s o (-i) Z)

/-- Completion from constraint rows and visible data. -/
def totalize (s : Stage) (o : Option Rest) (i : Beat) (M : Prop)
    (A : Song) (v : Ribbon) :=
  v + spin (shadow s o i M A v)

/-- The jet. -/
def issue (s : Stage) (o : Option Rest) (i : Beat) (A : Song) (v : Ribbon) :=
  grant (ground s o) (toneAt s o i) (totalize s o i True A v)

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

theorem rows_shadow (M) {b : D → Beat} {A : D → Song} {v : D → Ribbon}
    (hb : LiftsOn b U) (ha : Rows A U) (hv : Rows v U)
    (C : ∀ d ∈ U, Work s o (b d) w) (pd : ∀ d ∈ U, Pad w (v d)) :
    Rows (fun d => shadow s o (b d) M (A d) (v d)) U := by
  let U' : Set (D × Mark) := U ×ˢ Set.univ
  have pr := (LiftsOn.id (U := U')).fst
  have B d (hd : d ∈ U') := (C d.1 hd.1).neg
  have h := hb.neg.comp pr (fun _ h => h.1)
  have hc := rows_col M h LiftsOn.id.snd B
  have hr := rows_response h hc (fun d hd => (B d hd).big)
    (fun d hd => (B d hd).big_voice M _)
  have hd := Rows.dot (hv.pull pr (fun _ h => h.1)) hr.spin (fun d h => pd d.1 h.1)
    (fun d h => ((B d h).big_pad M _).padded.spin)
  exact (liftsOn_echo (ha.pull pr (fun _ h => h.1)) hc).sub hd

namespace Work

theorem high_col (C : Work s o i w) (M) (ha : ¬Price (-w) a.key.val) :
    Above w (response s o i (col s o i M a)) :=
  C.big.facing.above_sway (C.big_voice M _) C.facing (C.high M ha)

theorem shadow_pad (C : Work s o i w) (M)
    (ha : Voiced (twist s i) w A) (hv : Pad w v) :
    Sheet s (-i) M w (shadow s o i M A v) := by
  have B := C.neg
  constructor
  · constructor
    · exact (rows_shadow M (.const i) (Rows.rconst ha.uniform.lifts) (Rows.rconst hv.lifts)
        (fun _ _ => C) (fun _ _ => hv)).slice (d := (0:K)) (Set.mem_univ _)
    · intro a h
      by_contra hh
      exact h (sub_eq_zero.mpr ((echo_tall (by rw [twist_neg,neg_neg]; exact ha)
        (B.high M hh)).trans (omega_against_high hv (B.big_pad M a).padded
          (B.high_col M hh)).symm))
  · apply mask_eq_iff.mpr
    intro a h
    simp only [shadow]
    rw [B.zero (fun t => h t.2)]
    have z : response s o (-i) 0 = 0 := B.facing.sway_zero
    rw [z,echo_comm,echo_zero,omega,spin_zero,dot_zero_right hv.padded,sub_zero]

theorem total_pad (C : Work s o i w) (M) (ha : TuneIn s w i A) (hv : Pad w v) :
    Pad w (totalize s o i M A v) :=
  hv.add (C.shadow_pad _ (voiced_tuneIn ha) hv).pad.spin

/-- Column testing, the criterion for the missing coordinates. -/
theorem criterion (C : Work s o i w) (hh : Reg h) (hf : Flo (toneAt s o i) h)
    (hs : SymF h) (hv : Pad w v) (hx : Sheet s (-i) M w x)
    (e : edge s o i h = v + spin x) :
    x = shadow s o i M A v ↔ ∀ a, echo (rung s o h - A) (col s o (-i) M a) = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro a
  let Z := col s o (-i) M a
  let y := response s o (-i) Z
  have hy := (C.neg.big_pad M a).padded
  have hv' : Voiced (-(toneAt s o i).ell) (wide s) Z :=
    twist_neg s i ▸ C.neg.big_voice M a
  have t : echo (rung s o h) Z = omega (edge s o i h) y :=
    (C.big.facing.echo_sway hh hs hf hv').trans (by
      change omega (edge _ _ _ _) _ = omega (edge _ _ _ _) (sway _ (toneAt s o (-i)) _)
      rw [toneAt_neg])
  change x a = echo A Z - omega v y ↔ echo _ Z = 0
  have d : dot x y = x a := C.neg.dot_col hx a
  rw [echo_sub,t,e,omega_add_spin hv.padded hx.pad.padded hy,d,sub_eq_zero]
  exact eq_sub_iff_add_eq'

theorem recovery (C : Work s o i w) (hh : Reg h) (hf : Flo (toneAt s o i) h)
    (hs : SymF h) (pd : Pad w (edge s o i h))
    (er : rung s o h = A) (ev : seen s i M (edge s o i h) = v) :
    Sheet s (-i) M w (shadow s o i M A v) ∧
      edge s o i h = totalize s o i M A v := by
  subst A v
  obtain ⟨x,hx,e⟩ := split _ _ M pd
  have ex := (C.criterion (A := rung s o h) hh hf hs (seen_pad _ _ M pd) hx e).mpr (by simp)
  subst x; exact ⟨hx,e⟩

theorem issued (C : Work s o i w) (ha : TuneIn s w i A) (hv : Pad w v)
    (he : seen s i True v = v) :
    let h := issue s o i A v
    Stick (toneAt s o i) w h ∧
      rung s o h = A ∧ seen s i True (edge s o i h) = v := by
  let h := issue s o i A v
  have hx := C.shadow_pad True (voiced_tuneIn ha) hv
  obtain ⟨st,e⟩ := C.facing.granted (C.total_pad True ha hv)
  change Stick _ _ h at st
  change edge s o i h = v + spin (shadow s o i True A v) at e
  refine ⟨st, sub_eq_zero.mp (C.total (tune_sub (C.tune st) ha)
    ((C.criterion st.reg st.flo st.normal.sym hv hx e).mp rfl)), ?_⟩
  change seen s i True (edge s o i h) = v
  rw [e]
  exact (mask_add ..).trans ((congrArg₂ _ he (seen_spin hx)).trans (add_zero _))

theorem of_stick (C : Work s o i w) (hh : Stick (toneAt s o i) w h)
    (er : rung s o h = A) (ev : seen s i True (edge s o i h) = v) :
    issue s o i A v = h := by
  have F := C.facing
  have pd := F.rules.pad F.nonneg F.uni hh.uniform hh.flo F.ell (x := 0)
  have e := (C.recovery hh.reg hh.flo hh.normal.sym pd er ev).2
  rw [issue,←e]
  obtain ⟨st,he⟩ := F.granted pd
  exact F.stick_inj st hh he

theorem issued_high (C : Work s o i w) (hv : Pad w v)
    (B : Work s o i r) (ht : Above r v) (x j k) :
    Tall (twist s i) r (fun u => issue s o i 0 v (section4 x u) j k) := by
  suffices h : Above r (shadow s o i True 0 v) from
    C.facing.tall_grant (C.total_pad True (tune_zero C.tick) hv) B.facing
      (above_add ht (above_spin h)) x j k
  intro a ha
  simp only [shadow,echo_zero]
  have hp := B.neg.facing.pad_sway (B.neg.voice True ha)
  rw [omega_skew hv.padded hp.padded,omega_against_high hp hv.padded ht,neg_zero,sub_zero]

end Work

theorem rows_issue {b : D → Beat} {A : D → Song} {v : D → Ribbon}
    (hb : LiftsOn b U) (ha : Rows A U) (hv : Rows v U)
    (C : ∀ d ∈ U, Work s o (b d) w)
    (ta : ∀ d ∈ U, TuneIn s w (b d) (A d)) (pd : ∀ d ∈ U, Pad w (v d)) :
    Rows (fun d => issue s o (b d) (A d) (v d)) U := by
  by_cases h : U.Nonempty
  · obtain ⟨d,hd⟩ := h
    exact (C d hd).facing.rows_grant (hb.post (toneAt_lifts _ _))
      (hv.radd (rows_shadow True hb ha hv C pd).spin)
      fun d hd => (C d hd).total_pad True (ta d hd) (pd d hd)
  · exact (Rows.rzero).rcongr (fun d hd => (h ⟨d,hd⟩).elim)

end

/-! ## Price of recovering missing data -/

/-- Pay for the extra toric mean divider only when restoring the pins. -/
def Ticket (s : Stage) (i : Beat) (M : Prop) (p : ℝ) (A : Song) :=
  Lifts A ∧ Price p A ∧ (M → Pays s i p A)

namespace Work

section

variable [GenericTheory] [IntegrationTheory] [ElemTheory]

/-- Mean pairing: pay with the slow coefficient for the huge component. -/
theorem payment (C : Work s o i w) (ha : Ticket s i M p A)
    (hz : Voiced (twist s (-i)) w Z) (hp : Volume s (-i) M r Z) :
    Price (p+r) (echo A Z) := by
  rw [echo_sum]
  refine Price.sum fun j _ => ?_
  obtain ⟨c,cz,h,hc⟩ := hp j
  let m := twist s (-i)
  have b : Price (p+r) (mean (fun u => A u j * (Z u j - hum m c u))) :=
    price_mean ((ha.1.apply j).mul ((hz.uniform.lifts.apply j).sub (hum_vocal C.neg.tone c).lifts))
      (price_pi_iff.mpr fun u => (((ha.2.1.apply u).apply j)).mul (h.apply u))
  simp only [mul_sub,mean_sub] at b
  rw [← sub_add_cancel (mean _) (mean (fun u => A u j * hum m c u))]
  apply b.add
  have e : mean (fun u => A u j * hum m c u) = c * coeff (twist s i) (part A j) 0 := by
    rw [coeff_eq_mean, ← twist_neg, ← mean_cmul]
    exact mean_congr fun u => (mul_comm _ _).trans (mul_assoc ..)
  rw [e]
  by_cases good : (dc (-i) ∧ ¬ dropMean (-i) M) ∧ toric j
  swap
  · rw [cz good,zero_mul]; exact Price.zero
  rw [dropMean_neg,show dc (-i) = dc i by simp [dc]] at good
  obtain ⟨⟨d,t⟩,hj⟩ := good
  have pay := ha.2.2 (of_not_not fun n => t ⟨d,fun h => (n h).elim⟩)
  let a := coeff (twist s i) (part A j) 0
  have pa : Price p ((↑(twist s i) : KC)⁻¹ * a) := by
    rw [← KC.ofK_inv,← KC.smul_def]
    exact pay.slow d (restored d t) j hj
  have nz : (↑(twist s i) : KC) ≠ 0 := by simp [C.ne d t]
  rw [twist_neg,KC.ofK_neg,neg_mul,price_neg_iff] at hc
  exact (show (↑(twist s i) : KC)⁻¹ * a * (↑(twist s i) * c) = c * a from by field_simp; try ring)
    ▸ pa.mul hc

end

section

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

/-- Recovery estimate with either pin convention. -/
theorem estimate_ticket (C : Work s o i w) (hh : Reg h) (hf : Flo (toneAt s o i) h)
    (hn : NormalF h) (pd : Pad w (edge s o i h))
    (ta : Ticket s i M p (rung s o h))
    (hp : Price p (seen s i M (edge s o i h)))
    (loss : r ≤ p-cost s w-203*w) : JetPrice r h := by
  let v := seen s i M (edge s o i h)
  let x := shadow s o i M (rung s o h) v
  obtain ⟨hx,e⟩ := C.recovery hh hf hn.sym pd rfl (rfl : _ = v)
  have hw := C.nonneg
  have px : Price (p-cost s w-102*w) x := by
    refine price_pi_iff.mpr fun a => ?_
    by_cases ha : Price (-w) a.key.val
    swap
    · rw [show x a = 0 from hx.pad.van ha]
      exact Price.zero
    have B := C.neg
    have pv := B.dial_volume (sheet_stab_of fun _ => ha) (price_stab _ _ M a)
    have hz := B.voice M ha
    have hv := seen_pad s i M pd
    exact ((C.payment ta hz pv).mono (by linarith)).sub
      ((hv.dot_price (B.facing.pad_sway hz).padded.spin hw hp
        (price_spin (B.cost_response hz pv))).mono (by linarith))
  have py : Price (p-cost s w-102*w) (edge s o i h) := by
    rw [e]
    exact (hp.mono (by unfold cost; linarith [freqLow_pos s])).add (price_spin px)
  intro X hu
  obtain ⟨a,b⟩ := C.facing.jet_price hh hf hn pd py X hu
  exact ⟨a.mono (by linarith),b.mono (by linarith)⟩

theorem issued_price (C : Work s o i w) (ha : TuneIn s w i A) (hv : Pad w v)
    (he : seen s i True v = v) (pa : Pays s i p A) (pv : Price p v)
    (loss : r ≤ p-cost s w-203*w) :
    JetPrice r (issue s o i A v) :=
  let ⟨st,e,t⟩ := C.issued ha hv he
  let F := C.facing
  C.estimate_ticket (M := True) st.reg st.flo st.normal
    (F.rules.pad C.nonneg F.uni st.uniform st.flo C.tone)
    (by rw [e]; exact ⟨ha.uniform.lifts,pa.price,fun _ => pa⟩) (by rwa [t]) loss

theorem estimate (C : Work s o i w) (hh : Reg h) (hf : Flo (toneAt s o i) h)
    (hn : NormalF h) (pd : Pad w (edge s o i h))
    (ta : Price p (rung s o h)) (hp : Price p (sight s i (edge s o i h)))
    (loss : r ≤ p-cost s w-203*w) : JetPrice r h := by
  apply C.estimate_ticket (M := False) hh hf hn pd _
    (by rw [seen_base s False.elim]; exact hp) loss
  obtain ⟨u,hu⟩ := hh
  exact ⟨((C.facing.mono (le_max_left w u)).voiced_tune (hu.mono' (le_max_right ..))
    hf).uniform.lifts,ta,False.elim⟩

end
end Work

/-! ## Kick -/

theorem kick_seen (h : KickIn s i A v) : seen s i True v = v := by
  by_cases e : i.2 = 0
  · rw [seen_base s (fun _ => e)]
    exact h.sighted
  rw [h.zero e]
  exact mask_zero _

theorem loss_kick (s : Stage) (p : ℝ) :
    p - kickFee s ≤ p - cost s s.bandN - 203*s.bandN := by
  have : cost s s.bandN + 203*s.bandN ≤ kickFee s := by
    unfold cost; xpay s.weight_pos []
  linarith

theorem work_band [ProfileTheory] (hs : s.Valid) (hc : Calm s G) (hi : Tick s i) :
    Work s (some G) i s.bandN :=
  ⟨scene_band hs hc hi,le_rfl⟩

theorem work_thin [ProfileTheory] (hs : s.Valid) (hc : Calm s G) (hi : Tick s i)
    (hw : w ≤ s.bandN) (ht : Thin s G w) (hl : Price (-w) (lab s i)) :
    Work s (some G) i w :=
  ⟨scene_pen hs hc hi ht (hw.trans (by xpay s.weight_pos [])) hl,hw⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

theorem kick_build (hs : s.Valid) (hc : Calm s G) :
    ∃ op, KickSpec s G op := by
  let o := some G
  refine ⟨issue s o,?_⟩
  have C {i} := work_band hs hc (i := i)
  have H {i A v} (h : KickIn s i A v) :=
    (C h.tick).issued h.toTuneIn h.pad (kick_seen h)
  constructor
  · intro i a v h
    obtain ⟨st,e,t⟩ := H h
    exact ⟨st.normal,st.ruler,st.uniform,st.flo,e,fun d => by
      rw [seen_base _ (fun _ => d)] at t; exact t⟩
  · intro i a v p h pa pv
    exact (C h.tick).issued_price h.toTuneIn h.pad (kick_seen h) pa pv (loss_kick s p)
  · intro i a v w h hw ht hl ua hv
    have B := work_thin hs hc h.tick hw ht hl
    exact (B.issued {h.toTuneIn with uniform := ua} hv (kick_seen h)).1.uniform
  · intro i v w h _ hw ht hl
    exact (C h.tick).issued_high h.pad (work_thin hs hc h.tick hw ht hl)
  · intro i a b v w h k
    obtain ⟨ha,ea,ta⟩ := H h
    obtain ⟨hb,eb,tb⟩ := H k
    have F := (C h.tick).facing
    apply (C h.tick).of_stick (ha.add hb)
    · exact (F.tune_add ha.reg hb.reg).trans (congrArg₂ _ ea eb)
    · rw [edge,F.rules.add _ _ ha.reg hb.reg]
      exact (mask_add ..).trans (congrArg₂ _ ta tb)
  · intro i a v c h
    obtain ⟨st,e,t⟩ := H h
    have F := (C h.tick).facing
    apply (C h.tick).of_stick (st.smul c)
    · exact (F.tune_smul st.reg c).trans (congrArg _ e)
    · rw [edge,F.rules.smul _ _ _ st.reg]
      exact (mask_smul ..).trans (congrArg _ t)
  · intro i a v h
    obtain ⟨st,e,t⟩ := H h
    have F := (C h.tick).facing
    have rev := (C h.tick).rev
    apply (C h.tick).neg.of_stick (by rw [toneAt_neg]; exact st.revF)
    · exact (F.tune_rev rev st.reg st.normal.sym).trans (congrArg _ e)
    · rw [edge,toneAt_neg,F.rules.rev rev st.reg st.flo,seen_neg]
      exact (mask_revR ..).trans (congrArg _ t)
  · intro i a v h
    obtain ⟨st,e,t⟩ := H h
    have F := (C h.tick).facing
    apply (C h.tick).neg.of_stick (by rw [toneAt_neg]; exact st.bar)
    · exact (F.tune_conj st.reg).trans (congrArg _ e)
    · rw [edge,toneAt_neg,F.rules.conjugate _ _ st.reg,seen_neg]
      exact (mask_conjR ..).trans (congrArg _ t)
  · exact fun hb ha hv h _ _ => rows_issue hb ha hv
      (fun d hd => C (h d hd).tick)
      (fun d hd => (h d hd).toTuneIn) (fun d hd => (h d hd).pad)

theorem kick_estimate (hs : s.Valid) (hc : Calm s G) (hi : Tick s i)
    (hh : Reg h) (hf : Flo (lab s i) h) (ha : Around s.bandN 0 h) (hn : NormalF h)
    (ta : Price p (tuneRow (pen s G) 0 h)) (hp : Price p (sight s i (mid s G i h))) :
    JetPrice (p - kickFee s) h :=
  (work_band hs hc hi).estimate hh hf hn ((Edge.mid hs hc).pad hi hf hh ha)
    ta hp (loss_kick s p)

theorem kick_plane (hs : s.Valid) (hi : Tick s i) (d : i.2 = 0) :
    KickPlane s i := by
  have C : Work s none i (freqLow s) :=
    ⟨scene_low hs hi, by xpay s.weight_pos []⟩
  constructor
  · intro v hv h
    have t : seen s i True = sight s i := seen_base s (fun _ => d)
    obtain ⟨st,e,r⟩ := C.issued (tune_zero hi) hv (by rw [t,←h,sight_keep])
    rw [t] at r
    exact ⟨_,st.normal,st.ruler,st.uniform,st.flo,e,r⟩
  · intro h p hn hu hf ta hp
    have F := C.facing
    apply C.estimate (.of_uniform hu) hf hn
      (F.rules.pad C.nonneg F.uni hu hf C.tone) ta hp
    have : cost s (freqLow s) + 203*freqLow s ≤ crumb s / 2 := by
      unfold cost; xpay s.weight_pos []
    linarith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof
