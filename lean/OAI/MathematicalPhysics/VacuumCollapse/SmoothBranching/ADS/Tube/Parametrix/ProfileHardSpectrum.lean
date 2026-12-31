module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix.ProfileResidual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.FastAPI

/-!
# Hard modes of the residual

Continue the tube parametrix (`Residual`). Here we zoom in on
a single hard mode of `err`. Split off the principal symbol, leaving
a `wake`. We track that wake to different precisions in different
rows:
* First three rows: cost 0 in the Speck price; in the F row we win
  another order (for a tight input) after taking out a principal
  *algebraic* term in the kinetic amplitude.
* Kinetic row (H): cost −1, on account of slow derivatives. More
  precisely, it's the slow linearized operator of `Fast`, plus three
  terms of cost −0.1, plus an error of cost 0.9. The three are crucial
  and must be tracked: they come from the null-square current, the phase
  correction, and differentiating the quadratic part of the kinetic form.

We work one real component at a time, with a simple `Shade` convention
that makes it easy to read off a factor i.

Using these calculations we define the hard update (`strobe`) and
prove its leading improvement on the table.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

open scoped Toll.Tactic DecArith FilterAll PolyFamily
open Broadcast Function
open Lines Rules
local infixl:65 " ⊹ " => stack
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

inductive Shade
  | re
  | mi
  | mr
  | im

def Shade.step : Shade → Shade
  | .re => .mi
  | .mi => .mr
  | .mr => .im
  | .im => .re

def note (d : Shade) (x : CX E) : E :=
  match d with
  | .re => x.1
  | .mi => -x.2
  | .mr => -x.1
  | .im => x.2

section

variable (d : Shade)

@[toll_rule]
lemma note_lin : IsLinearMap ℝ (note (E := E) d) := by
  cases d <;> constructor <;> intros <;> simp [note, add_comm]

lemma note_zero : note (E := E) d 0 = 0 := (note_lin d).map_zero

lemma note_add (x y : CX E) : note d (x+y) = note d x + note d y :=
  (note_lin d).map_add x y

lemma note_sub (x y : CX E) : note d (x-y) = note d x - note d y :=
  (note_lin d).map_sub x y

lemma note_smul (c : ℝ) (x : CX E) : note d (c • x) = c • note d x :=
  (note_lin d).map_smul c x

section
omit [NormedSpace ℝ E]
lemma note_rot (x : CX E) : note d (rotC x) = note d.step x := by
  cases d <;> simp [note, Shade.step, rotC]

lemma note_back (x : CX E) : note d.step.step x = - note d x := by
  cases d <;> simp [note, Shade.step]

lemma note_ext {x y : CX E} (h : ∀ d : Shade, note d x = note d y) : x = y :=
  Prod.ext (h .re) (h .im)

end

lemma note_map {L : E → F} (h : IsLinearMap ℝ L) (x : CX E) :
    note d (mapC L x) = L (note d x) := by
  cases d <;> simp [note, mapC, h.map_neg]

lemma note_left {B : E → F → G} (h : IsBilinearMap ℝ B) (x : E) (y : CX F) :
    note d (leftC B x y) = B x (note d y) :=
  note_map d (linearRight h x) y

lemma note_play (L : E →L[ℝ] F) (x : CX E) : note d (playC L x) = L (note d x) :=
  note_map d L.isLinear x

def skim (f : Fld (CX E)) : Fld E := note d ∘ f

lemma note_grad [FiniteDimensional ℝ E] {f : Fld (CX E)} (hf : Fine f) (x : V 4) :
    note d (gradC f x) = parts (skim d f) x := by
  rw [gradC_eq hf]
  funext i
  rw [parts, skim, pd_wave_linear (note_lin d) hf i]
  cases d <;> rfl

variable (k : Charge)
def pulse (u : Amp E) : Fld E := skim d (u.2 k)

lemma pulse_add (u v : Amp E) (y : V 4) :
    pulse d k (u ⊹ v) y = pulse d k u y ⊹ pulse d k v y :=
  note_add d (u.2 k y) (v.2 k y)
lemma pulse_map {L : E → F} (h : IsLinearMap ℝ L) (u : Amp E) (y : V 4) :
    pulse d k (mapA L u) y = L (pulse d k u y) :=
  note_map d h (u.2 k y)

lemma pulse_serve {B : E → F → G} (h : IsBilinearMap ℝ B) (f : Fld E) (u : Amp F) (y : V 4) :
    pulse d k (serve B f u) y = B (f y) (pulse d k u y) :=
  note_left d h (f y) (u.2 k y)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma pulse_zip (u : Amp E) (v : Amp F) (y : V 4) :
    pulse d k (zip u v) y = (pulse d k u y, pulse d k v y) := by
  cases d <;> rfl

end

section
variable [Setup] [Pick] [Ready]
  {s : Bool} {r : ℝ} {f : HF (CX E)}

lemma price_note [FiniteDimensional ℝ E] (d : Shade) (h : Speck q s r f) :
    Speck q s r (skim d f) :=
  h.map (L := note d) (note_lin d)

lemma hear_all [FiniteDimensional ℝ E] (h : ∀ d : Shade, Speck q s r (skim d f)) :
    Speck q s r f := by
  change Speck _ _ _ (fun y => (skim .re f y, skim .im f y))
  toll [h .re, h .im]

end

lemma d_along (p : V 4) (x : Two E) : d₂ (along p x) = wedge₂ p x := by
  unfold d₂ wedge₂ w12
  congr 1
  funext i j k
  rw [along]
  have h : IsLinearMap ℝ (fun z : Two E => z.get j k) := by poly_fam
  exact h.map_smul ..

lemma kin_as (e : Frm (V 4)) (p : V 4) (a : Pot) :
    wedge₂ p (kinetic e a) = Wave.kin (legsMat e) p a := by
  rw [Wave.kin_eq]
  rfl
lemma kin_here [Load] (y : V 4) (p : V 4) (a : Pot) :
    wedge₂ p (kinetic (leg y) a) = Wave.kin (frame y) p a :=
  kin_as (leg y) p a

variable [Setup]

section

variable [UIdx] [Load]

def freq : ℝ := (w^2)⁻¹

def notch (x : State) : Charge → Fld (V 4) := kick (chord x)

variable (d : Shade) (k : Charge) (x : State)

/-- Slow differentiated mode, including the phase correction. -/
def db (u : Amp E) : Fld (Frm E) := fun y =>
  note d (gradC (u.2 k) y) + along (notch x k y) (pulse d.step k u y)

/-- Principal differentiation (the phase without correction). -/
def top (u : Amp E) : Fld (Frm E) := fun y =>
  freq • along (moment k y) (pulse d.step k u y)

/-- Terms at least one order down at the tight bounds. -/
def flank : Fld Res := fun y =>
  strikeD (db d k x (mapA Split.I x) y, db d k x (mapA Split.U x) y,
           db d k x (mapA Split.b x) y, 0) ⊹
  bridge (refSol y) (mute (pulse d k x y)) ⊹
  pulse d k (eddy x) y ⊹ pulse d k scrap y

def front : Fld Res := fun y =>
  flank d k x y ⊹ flare (refSol y) (pulse d k (lab x) y) ⊹
  drip (refSol y) (pulse d k (rush x) y)

/-- The whole wake after removing the principal symbol. -/
def wake : Fld Res := fun y =>
  front d k x y ⊹ curl (db d k x (lab x) y) ⊹
  curl (db d k x (knot x) y + top d k (knot x) y)

lemma pulse_slope (n : pitch x = tone (chord x)) (u : Amp E) (y : V 4) :
    pulse d k (slope (pitch x) u) y = db d k x u y + top d k u y := by
  rw [n]
  change note d (gradC (u.2 k) y + accent (freq • moment k y + notch x k y) (u.2 k y)) = _
  rw [note_add, accent, note_rot, note_left _ along_bi, along_bi.add_left, along_bi.smul_left,
    add_comm (freq • _), ← add_assoc]
  rfl

omit [Setup] [UIdx] in
lemma pulse_lab (y : V 4) :
    pulse d k (lab x) y = kinetic (leg y) (pulse d k x y).a := by
  rw [lab, pulse_serve _ _ bi.kinetic, pulse_map _ _ linear.Split.a]

omit [Setup] [UIdx] [Load] in
private lemma strike_plus (i j m n p u v z) :
    strikeD (i+p, j+u, m+v, n+z) =
      strikeD (p, u, v, z) ⊹ strikeD (i, j, m, 0) ⊹ curl n := by
  have e : strikeD (0, 0, 0, n) = curl n := by
    rw [strikeD, curl, linear.d₁.map_zero, linear.d₂.map_zero]
  unfold stack
  rw [←e, ←strikeD_lin.map_add, ←strikeD_lin.map_add]
  simp only [Prod.mk_add_mk, add_zero]
  rw [add_comm i, add_comm j, add_comm m, add_comm n]

omit [Setup] [UIdx] [Load] in
private lemma strike_smul (c : ℝ) (i j m n) :
    strikeD (c • i, c • j, c • m, c • n) = c • strikeD (i, j, m, n) :=
  strikeD_lin.map_smul c (i, j, m, n)

lemma strike_top (s : Shape k) (y : V 4) :
    strikeD (top d k (mapA Split.I x) y, top d k (mapA Split.U x) y,
             top d k (mapA Split.b x) y, top d k (lab x) y) =
      freq • symbol k y (pulse d.step k x y) := by
  unfold top
  rw [strike_smul, s.symbol_eq, pulse_map _ _ linear.Split.I, pulse_map _ _ linear.Split.U,
    pulse_map _ _ linear.Split.b, pulse_lab, strikeD, d_along, d_along, kin_here]
  rfl

omit [Setup] [UIdx] [Load] in
private lemma regroup (a b c e f g j h i : Res) :
    (a ⊹ b ⊹ c ⊹ e ⊹ f) ⊹ (g ⊹ j ⊹ h) ⊹ i =
    a ⊹ ((b ⊹ e ⊹ h ⊹ i) ⊹ f ⊹ j ⊹ c ⊹ g) := by
  unfold stack
  abel

lemma with_wake (s : Shape k) (n : pitch x = tone (chord x)) (y : V 4) :
    pulse d k (err x) y = freq • symbol k y (pulse d.step k x y) ⊹ wake d k x y := by
  simp only [err, full, raw, spine, gyre, pulse_add, pulse_map _ _ strikeD_lin, pulse_zip,
    pulse_serve _ _ bridge_bi, pulse_map _ _ mute_lin, pulse_serve _ _ flare_bi,
    pulse_serve _ _ drip_bi, pulse_map _ _ curl_lin, pulse_slope _ _ _ n,
    strike_plus, strike_top _ _ _ s, wake, front, flank]
  exact regroup ..

end

def pot (x : State) : Hard Pot := (mapA Split.a x).2
def shoe (x : State) := (mapA Split.e x).2

omit [Setup] in
lemma skim_pot (d : Shade) (k : Charge) (x : State) (y : V 4) :
    skim d (pot x k) y = (pulse d k x y).a :=
  pulse_map d k linear.Split.a x y

def loop [Load] (y : V 4) (a : Pot) := kinetic (leg y) a

def beamF [Load] (y : V 4) (a : Pot) := Fℓ (refSol y).I (loop y a)

omit [Setup] in
lemma loop_lin [Load] (y : V 4) : IsLinearMap ℝ (loop y) :=
  linearRight bi.kinetic _

omit [Setup] in
lemma beamF_lin [Load] (y : V 4) : IsLinearMap ℝ (beamF y) :=
by
  constructor
  · intro _ _; unfold beamF; rw [(loop_lin _).map_add, bi.Fℓ.add_right]
  · intro _ _; unfold beamF; rw [(loop_lin _).map_smul, bi.Fℓ.smul_right]

section
variable [UIdx] [Load] (d : Shade) (k : Charge) (x : State) (y : V 4)

omit [Setup] [UIdx] in
lemma pulse_loop :
    pulse d k (lab x) y = loop y (skim d (pot x k) y) := by
  rw [pulse_lab, skim_pot, loop]

set_option backward.isDefEq.respectTransparency.types false in
lemma wake_first :
    (wake d k x y).E = (front d k x y).E ∧
    (wake d k x y).F = (front d k x y).F ∧
    (wake d k x y).G = (front d k x y).G := by
  simp only [wake, stack, curl, linear.Res.E.map_add, linear.Res.F.map_add,
    linear.Res.G.map_add]
  simp [Res.E, Res.F, Res.G]

lemma wake_F :
    (wake d k x y).F = (flank d k x y).F + beamF y (skim d (pot x k) y) := by
  have f (u j) : (drip u j).F = 0 := by rw [drip]; rfl
  rw [(wake_first ..).2.1, front]
  simp only [stack, linear.Res.F.map_add, pulse_loop, f, add_zero, flare, beamF]
  rfl

/-- Three principal defects in the kinetic transport law. -/
def trio : Tri HP :=
  HJ (refSol y).I (pulse d k (rush x) y) +
    wedge₂ (notch x k y) (pulse d.step k (lab x) y) +
    freq • wedge₂ (moment k y) (pulse d.step k (knot x) y)

def grease : Tri HP :=
  (flank d k x y).H + d₂ (db d k x (knot x) y)

omit [Setup] [UIdx] [Load] in
private lemma parcel (h v j : Tri HP) (f n a b : Frm (Two HP)) (g : ℝ) :
    h+v+j+d₂ (f+n)+d₂ (a+g•b) =
    (d₂ f+v)+(j+d₂ n+g•d₂ b)+(h+d₂ a) := by
  simp only [linear.d₂.map_add, linear.d₂.map_smul]
  abel

lemma wake_H (h : Fine ((lab x).2 k)) :
    (wake d k x y).H =
    Fast.slowR (skim d (pot x k)) y + trio d k x y + grease d k x y := by
  have a (u z) : (flare u z).H = Hℓ u.U z := by rw [flare]; rfl
  have j (u z) : (drip u z).H = HJ u.I z := by rw [drip]; rfl
  have c (z) : (curl z).H = d₂ z := by rw [curl]; rfl
  have l : (fun z => kinetic (refSol z).e (skim d (pot x k) z)) = pulse d k (lab x) :=
    funext fun z => (pulse_loop d k x z).symm
  simp only [wake, front, stack, linear.Res.H.map_add, a, j, c]
  rw [db, top, note_grad d h, parcel, d_along, d_along]
  rw [Fast.slowR, l]
  rfl

end

/-! ## Modes constantly in use -/

variable {s : Bool} {k : Hy Charge}

structure Hit (s : Bool) (k : Hy Charge) : Prop where
  band : Ev (Band k)
  active : Ev (k s ≠ 0)

structure Pure (s : Bool) (k : Hy Charge) : Prop extends Hit s k where
  single : Ev (Single s k)

lemma Hit.valid (h : Hit s k) : Valid k := by
  have n : Ev (k ≠ 0) := h.active.mono fun a e => a (by rw [e]; rfl)
  exact n.and h.band

lemma Pure.make (a : Ev (Band k)) (b : Ev (Single s k)) : Pure s k :=
  ⟨⟨a, b.mono fun h => h.1⟩, b⟩

lemma Valid.ne (h : Valid k) : Ev (k ≠ 0) := Ev.mono h And.left
lemma Valid.band (h : Valid k) : Ev (Band k) := Ev.mono h And.right

lemma Hit.split (h : Hit s k) : Pure s k ∨ Ev (Mixed k) := by
  rcases ev_or.mp (h.active.mono single_or_mixed) with g|g
  · exact .inl ⟨h, g⟩
  · exact .inr g

lemma Valid.hit (h : Valid k) : ∃ s, Hit s k :=
  (ev_active_sheet h.ne).imp fun _ a => ⟨h.band, a⟩

lemma invalid {a : Hy (Hard E)} [Pick] (h : Fair a) (hk : ¬ Valid k) :
    Ev (a k = 0) := by
  by_cases hs : SmallCharge k
  · have hz : Ev (k = 0) := by
      by_contra n
      exact hk ((ev_not.mpr n).and hs.band)
    filter_upwards [hz, h.mean] with _ z m
    rw [z, m]
  · exact h.little.vanish hs

section
variable [Pick] {r : ℝ}

lemma chime_hit {a : Hy (Hard E)} (h : Fair a)
    (g : ∀ s (k : Hy Charge), Hit s k → Speck q s r (a k)) : Chime q r a := by
  intro s k hs
  by_cases hk : Valid k
  · exact g s k ⟨hk.band, hs⟩
  · exact Speck.zero.congr ((invalid h hk).mono Eq.symm)

variable [Ready]

section
variable {t : ℝ} {f g : HF E}

lemma speck_agree (hf : Speck q s r f)
    (hg : Speck q s t g) (e : Ev (slab.EqOn f g)) : Speck q s t f := by
  have sub : Speck q s (min r t) (f-g) :=
    (hf.mono (min_le_left ..)).sub (hg.mono (min_le_right ..))
  have d : Dim slab (f-g) := by
    refine Dim.eq Dim.zero sub.fine ?_
    exact e.mono fun h x hx => (sub_eq_zero.mpr (h hx)).symm
  exact ((Speck.ghost q0 d sub.supp t).add hg).congr (.of_forall (sub_add_cancel ..))

lemma pulse_price [FiniteDimensional ℝ E] {u : Hy (Amp E)} (d : Shade)
    (h : Chime q r u.2) (hs : Hit s k) : Speck q s r (pulse d k u) :=
  price_note d (h s k hs.active)

end

omit [Pick] [Ready] in
lemma freqSpot : Spot slab q (-2) (fun _ => freq) := n2_cost.crest q

omit [Pick] [Ready] in
lemma squareSpot : Spot slab q 2 (fun _ => w^2) := by
  refine Size.crest ?_ _
  simpa using (Size.wp 2)

@[toll_rule]
lemma regularTimes : Toll.Times (specks q s) (sleek slab q) (specks q s) :=
  specksSleekTimes q0 le_rfl

lemma loop_price {a : HF Pot} (h : Speck q s r a) :
    Speck q s r (fun y => loop y (a y)) := by
  unfold loop; toll [h, legSpot]

lemma beamF_price {a : HF Pot} (h : Speck q s r a) :
    Speck q s r (fun y => beamF y (a y)) := by
  unfold beamF; toll [loop_price h, refSpot]

lemma slowR_price {a : HF Pot} (h : Speck q s r a) :
    Speck q s (r-1) (Fast.slowR a) := by
  change Speck _ _ _ (fun y => d₂ (parts (fun z => loop z (a z)) y) +
    Hℓ (refSol y).U (loop y (a y)))
  toll [(loop_price h).parts q0 q1, loop_price h, refSpot]

omit [Ready] in
lemma box_pot {x : Hy State} (h : Box x) : Chime q 0 (pot x) :=
  h.loose.chimeA

lemma Valid.pSpot (h : Valid k) : Spot slab q 0 (moment k) :=
  (moment_spot h.band).rate q0

section
variable {v c w : ℝ} {x : Hy State}

lemma mute_price (g : Table v c w x.1 x.2) : Chime q v (mapA mute x).2 :=
  g.chimeI.pair (g.chimeU.pair (g.chimeB.pair (Chime.zero (E := Pot))))

end

namespace Box

variable {x : Hy State} (b : Box x)
include b

lemma skim_pot_price (h : Hit s k) (d : Shade) : Speck q s 0 (skim d (pot x k)) :=
  price_note d (box_pot b s k h.active)

lemma rush_price (h : Hit s k) (d : Shade) : Speck q s 0 (pulse d k (rush x)) :=
  pulse_price d b.loose.rush_weight.hard h

lemma knot_price (h : Hit s k) (d : Shade) : Speck q s 1.9 (pulse d k (knot x)) :=
  pulse_price d b.loose.knot_weight.hard h

lemma lab_price (h : Hit s k) (d : Shade) : Speck q s 0 (pulse d k (lab x)) :=
  pulse_price d b.loose.lab_weight.hard h

lemma wake_eq (d : Shade) (k : Hy Charge) :
    Ev (Res.H ∘ wake d k x =
      Fast.slowR (skim d (pot x k)) + trio d k x + grease d k x) :=
  ((b.loose.voice 0).lab.hard.fine k).mono fun hf => funext fun y => wake_H _ _ _ y hf

variable [SymAPI]

lemma notch_price (h : Valid k) : Spot slab q (-0.1) (notch x k) :=
  b.sounds.tune.kickSpot k h.band

variable (h : Hit s k) (d : Shade)

include h
lemma db_price [FiniteDimensional ℝ E] {u : Hy (Amp E)}
    (g : Chime q r u.2) : Speck q s (r-1) (db d k x u) := by
  unfold db
  toll [gradC_speck (g _ _ h.active), pulse_price d.step g h, b.notch_price h.valid]

lemma trio_price : Speck q s (-0.1) (trio d k x) := by
  unfold trio
  toll [refSpot, b.rush_price h d, b.notch_price h.valid, b.lab_price h d.step, freqSpot, h.valid.pSpot,
    b.knot_price h d.step]

variable [EngineAPI] [SepAPI]

lemma flank_step {v c : ℝ} (g : Table v c 0 x.1 x.2) (hv : v ≤ 2) :
    Speck q s (v-1) (flank d k x) := by
  have m : Speck q s v (fun y => mute (pulse d k x y)) :=
    (pulse_price d (mute_price g) h).congr (.of_forall (funext (pulse_map _ _ mute_lin _)))
  have z : Ev (InTube s (scrap.2 k)) :=
    filter_all _ => (carried_iff.mp ¡(scrap_song.fair.carried k)) s ¡h.active
  have sc : Speck q s 2 (pulse d k scrap) :=
    price_note d (Speck.ghost q0 (scrap_hard k) z 2)
  unfold flank stack
  toll [
    b.db_price h d (u := mapA Split.I x) g.chimeI,
    b.db_price h d (u := mapA Split.U x) g.chimeU,
    b.db_price h d (u := mapA Split.b x) g.chimeB, refSpot, m,
    (pulse_price d b.loose.eddy_weight.hard h).mono (show v-1 ≤ _ by darith [hv]),
    sc.mono (show v-1 ≤ _ by darith [hv])]

lemma flank_price : Speck q s 0.99 (flank d k x) :=
  (b.flank_step h d b.loose (by darith)).mono (by darith)

lemma front_price : Speck q s 0 (front d k x) := by
  unfold front stack
  toll [b.flank_price h d, refSpot, b.lab_price h d, b.rush_price h d]

lemma grease_price : Speck q s 0.9 (grease d k x) := by
  unfold grease
  toll [b.flank_price h d, b.db_price h d b.loose.knot_weight.hard]

lemma wakeH_price : Speck q s (-1) (Res.H ∘ wake d k x) :=
  Speck.congr (by toll [slowR_price (b.skim_pot_price h d), b.trio_price h d, b.grease_price h d])
    ((b.wake_eq d k).mono Eq.symm)

end Box

/-! ## Slow mode calculation tools -/

section
omit [Pick] [Setup] [Ready]
variable [Load]

lemma slowR_neg (a : Fld Pot) : Fast.slowR (-a) = -Fast.slowR a := by
  have e : (fun z => kinetic (refSol z).e ((-a) z)) = -(fun z => kinetic (refSol z).e (a z)) :=
    funext fun z => (loop_lin z).map_neg _
  have p (l : Fld (Two HP)) (y : V 4) : parts (-l) y = -parts l y := by
    funext i
    simp [parts, pd, fderiv_neg]
  funext y
  rw [Fast.slowR, e]
  simp only [Fast.slowR, p, Pi.neg_apply, (linear.d₂ (E := HP)).map_neg, (linearRight bi.Hℓ _).map_neg,
    neg_add]

lemma note_slow (d : Shade) (a : Fld (CX Pot)) (y : V 4) :
    note d (Fast.slow a y) = Fast.slowR (skim d a) y := by
  cases d with
  | re | im => rfl
  | mi => exact congrFun (slowR_neg (skim .im a)).symm y
  | mr => exact congrFun (slowR_neg (skim .re a)).symm y

lemma slowR_sub (hf : Fine refSol) {a b : Fld Pot} (ha : Fine a) (hb : Fine b) :
    Fast.slowR (a-b) = Fast.slowR a - Fast.slowR b := by
  let l (u : Fld Pot) (z) := kinetic (refSol z).e (u z)
  have m {u : Fld Pot} (h : Fine u) : Fine (l u) :=
    Fine.bi bi.kinetic (hf.map linear.Split.e) h
  have e : l (a-b) = l a - l b := funext fun z => (loop_lin z).map_sub _ _
  funext y
  have p : parts (l a - l b) y = parts (l a) y - parts (l b) y :=
    funext fun i => pd_sub ((m ha).diff y) ((m hb).diff y)
  let g (u) := d₂ (parts (l u) y) + Hℓ (refSol y).U (l u y)
  change g (a-b) = g a - g b
  unfold g
  rw [e, p, Pi.sub_apply, (linear.d₂ (E := HP)).map_sub, (linearRight bi.Hℓ _).map_sub]
  abel

lemma slow_sub (hf : Fine refSol) {a b : Fld (CX Pot)} (ha : Fine a) (hb : Fine b) :
    Fast.slow (a-b) = Fast.slow a - Fast.slow b := by
  funext y
  apply note_ext; intro d
  have e : skim d (a-b) = skim d a - skim d b :=
    funext fun _ => note_sub d _ _
  rw [Pi.sub_apply, note_sub, note_slow, note_slow, note_slow, e]
  have m {v : Fld (CX Pot)} (h : Fine v) : Fine (skim d v) := h.map (L := note d) (note_lin _)
  exact congrFun (slowR_sub hf (m ha) (m hb)) y

end

section
omit [Pick] [Ready]
variable [Load] [UIdx] (k : Charge)

lemma note_correct (d : Shade) (a : Fld (CX Pot)) (y : V 4) :
    note d (Fast.correct k a y) = note d (a y) +
      w^2 • cmpH k y (Fast.slowR (skim d.step a) y) := by
  rw [Fast.correct, note_add, note_smul, note_rot, note_play, note_slow]

lemma correct_sub (hf : Fine refSol) {a b : Fld (CX Pot)} (ha : Fine a) (hb : Fine b) :
    Fast.correct k (a-b) = Fast.correct k a - Fast.correct k b := by
  funext y
  simp only [Fast.correct, slow_sub hf ha hb, Pi.sub_apply,
    (linearRight playC_bi (cmpH k y)).map_sub, (rotC_lin (E := Pot)).map_sub, smul_sub]
  abel

end

lemma slow_price {a : HF (CX Pot)} (h : Speck q s r a) : Speck q s (r-1) (Fast.slow a) :=
  hear_all fun d => (slowR_price (price_note d h)).congr
    (.of_forall (funext fun y => (note_slow d a y).symm))

lemma slowR_comparison {a b : HF Pot} (ha : Ev (Fine a)) (hb : Ev (Fine b))
    (h : Speck q s r (a-b)) :
    Speck q s (r-1) (Fast.slowR a - Fast.slowR b) :=
  (slowR_price h).congr (filter_all _ => slowR_sub ¡ref_fine ¡ha ¡hb)

omit [Ready] in
lemma Valid.price (h : Valid k)
    {f : [UIdx] → [Load] → Charge → Fld E} (g : Pricing f) :
    Spot slab q 0 (f k) :=
  (g.spot h.band).rate q0

section
variable [SymAPI] (h : Valid k) {a b : HF (CX Pot)}
include h

lemma correct_price (ha : Speck q s r a) : Speck q s r (Fast.correct k a) := by
  unfold Fast.correct
  toll [ha, squareSpot, h.price SymAPI.cmpH, slow_price ha]

lemma predict_price (ha : Speck q s r a) : Speck q s (r-1) (Fast.predict k a) := by
  unfold Fast.predict
  toll [h.price SymAPI.cok, slow_price (correct_price h ha)]

lemma predict_sub (ha : Speck q s r a) (hb : Speck q s r b) :
    Ev (Fast.predict k (a-b) = Fast.predict k a - Fast.predict k b) := by
  filter_upwards [ref_fine, ha.fine, hb.fine, (correct_price h ha).fine, (correct_price h hb).fine]
    with _ r ha hb pa pb
  funext y
  simp only [Fast.predict, correct_sub _ r ha hb, slow_sub r pa pb, Pi.sub_apply,
    (linearRight playC_bi (cok k y)).map_sub]

end

end

/-! ## The strobe and its exact properties

This is an update of the hard modes, resetting their gauge to that of
`tones`, and taking one step with the symbol parametrix for the
complementary rows of the residual. It preserves the TT mode exactly.
It is also the source of polarization and of gains in the profile table.

The definitions operate independently at each parameter point.
-/

def dial (L : Charge → Fld (E →L[ℝ] F)) (a : Hard E) : Hard F :=
  fun j y => playC (L j y) (a j y)

def tick [UIdx] (a : Hard E) : Hard E :=
  fun j y => w^2 • rotC (a j y)

def strobe [UIdx] [Load] (x : State) : Hard Split :=
  (x.2 - dial gauge (x.2-tones)) ⊹ tick (test_cmp x)

omit [Setup] in
lemma dial_lin (L : Charge → Fld (E →L[ℝ] F)) : IsLinearMap ℝ (dial L) :=
  ⟨fun _ _ => funext fun _ => funext fun _ => playC_bi.add_right _ _ _,
   fun _ _ => funext fun _ => funext fun _ => playC_bi.smul_right _ _ _⟩

lemma tick_lin [UIdx] : IsLinearMap ℝ (tick (E := E)) := by
  constructor
  · intro x y
    funext j z
    simp only [tick, Pi.add_apply, rotC_lin.map_add, smul_add]
  · intro c x
    funext j z
    simp only [tick, Pi.smul_apply, rotC_lin.map_smul]
    rw [smul_comm]

lemma test_cmp_dial [UIdx] [Load] (x : State) : test_cmp x = dial cmp (err x).2 := rfl

lemma test_cok_dial [UIdx] [Load] (x : State) :
    test_cok x = dial cok (mapA Res.H (err x)).2 := rfl

section
variable [Pick] {u : Hy (ℝ → State)}

protected lemma Plot.test_cok (h : Plot u) : Plot (fun t => test_cok (u t)) := by
  simp only [test_cok_dial]
  exact (h.err.map linear.Res.H).snd.linear (.of_forall (dial_lin cok))

protected lemma Plot.strobe (h : Plot u) : Plot (fun t => strobe (u t)) := by
  simp only [Parametrix.strobe, test_cmp_dial]
  have e := h.err.snd.linear (L := dial cmp) (.of_forall (dial_lin cmp))
  have r := (h.snd.sub (.const tones)).linear (L := dial gauge) (.of_forall (dial_lin gauge))
  exact (h.snd.sub r).join (e.linear (.of_forall tick_lin))

end

def Choir (u : Hy (Par → Hard E)) := Ev (∀ j, Family (fun p => u p j))

section
variable {u v : Hy (Par → Hard E)}

lemma Choir.sub (h : Choir u) (g : Choir v) : Choir (fun p => u p - v p) := by
  unfold Choir at *
  exact filter_all _ => fun j => ((¡h) j).sub ((¡g) j)

lemma Choir.join (h : Choir u) (g : Choir v) : Choir (fun p => u p ⊹ v p) := by
  unfold Choir at *
  exact filter_all _ => fun j => ((¡h) j).add ((¡g) j)

lemma Flock.choir {u : Hy (Par → Amp E)} (h : Flock u) :
    Choir (fun p => (u p).2) := h.hard

variable [FiniteDimensional ℝ E]

protected lemma Choir.dial [FiniteDimensional ℝ F] (h : Choir u)
    {L : [UIdx] → [Load] → Charge → Fld (E →L[ℝ] F)} (g : Pricing L) :
    Choir (fun p => letI := data p; dial L (u p)) := by
  unfold Choir at *
  exact filter_all _ => fun j => Family.bi (L := playC) playC_bi ((¡g.family) j) ((¡h) j)

protected lemma Choir.tick (h : Choir u) : Choir (fun p => tick (u p)) := by
  unfold Choir at *
  exact filter_all _ => fun j => (((¡h) j).map (L := rotC) rotC_lin).waveScale (w^2)

end

section
variable [Ready] [SymAPI] {u : Hy (Par → State)}

protected lemma Flock.test_cok (h : Flock u) :
    Choir (fun p => letI := data p; test_cok (u p)) := by
  simp only [test_cok_dial]
  exact (h.err.map linear.Res.H).choir.dial SymAPI.cok

protected lemma Flock.strobe (h : Flock u) :
    Choir (fun p => letI := data p; strobe (u p)) := by
  simp only [Parametrix.strobe, test_cmp_dial]
  have t : Choir (fun p => letI := data p; tones) := seed_flock.choir
  exact (h.choir.sub ((h.choir.sub t).dial SymAPI.gauge)).join
    (h.err.choir.dial SymAPI.cmp).tick

end

variable [Pick]

omit [Setup] [Pick] in
lemma play_zero (L : E →L[ℝ] F) : playC L 0 = 0 :=
  (linearRight playC_bi _).map_zero

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : [UIdx] → [Load] → Charge → Fld (E →L[ℝ] F)}
    {a : Hy (Hard E)} (h : Fair a) (g : Pricing L)
include h g

lemma dial_fine (k : Hy Charge) : Ev (Fine (dial L a k)) :=
  filter_all _ => Fine.bi (L := playC) playC_bi (((¡g.family) k).fine param) ¡(h.fine k)

lemma dial_fair (p : Ev (∀ j, L (-j) = L j)) : Fair (dial L a) := by
  refine fair_diag h (dial_fine h g) (fun k => ?_) (fun _ => ?_)
  · filter_upwards [h.reality k, p] with _ e hp y
    rw [dial, dial, e, hp]
    exact (conjC_map (L k y).isLinear _).symm
  · exact .of_forall fun _ e => by rw [dial, e, play_zero]

lemma tick_dial_fair (p : Ev (∀ j, L (-j) = -L j)) : Fair (tick (dial L a)) := by
  refine fair_diag h (fun k => ?_) (fun k => ?_) (fun _ => ?_)
  · exact filter_all _ => ((¡(dial_fine h g k)).map (L := rotC) rotC_lin).smul (w^2)
  · filter_upwards [h.reality k, p] with _ e hp y
    rw [tick, tick, dial, dial, e, hp, Pi.neg_apply, conjC_lin.map_smul, conjC_rot]
    simp [playC, mapC, rotC, conjC]
  · exact .of_forall fun _ e => by rw [tick, dial, e, play_zero, rotC_lin.map_zero, smul_zero]

end

lemma fair_join {a b : Hy (Hard E)} (h : Fair a) (g : Fair b) : Fair (a ⊹ b) := h.add g

variable [Ready] [SymAPI]

lemma Valid.rows (h : Valid k) : Ev (∀ y ∈ slab ∩ joint k, Rows k y) :=
  filter_all _ => (¡SymAPI.rows) k ¡h.ne ¡h.band

lemma shape (k : Hy Charge) : Ev (Shape k) :=
  filter_all _ => (¡SymAPI.shape) k

section
variable {x : Hy State} (b : Box x)
include b

lemma Box.cok_fair : Fair (test_cok x) := by
  simp only [test_cok_dial]
  exact dial_fair (b.err.fair.map linear.Res.H) SymAPI.cok
    (SymAPI.shape.mono fun e j => (e j).cok_neg)

lemma Box.strobe_fair : Fair (strobe x) := by
  have g := dial_fair (b.loose.toFair.sub tones_fair) SymAPI.gauge
    (SymAPI.shape.mono fun e j => (e j).gauge_neg)
  simp only [strobe, test_cmp_dial]
  exact fair_join (b.loose.toFair.sub g) (tick_dial_fair b.err.fair SymAPI.cmp
    (SymAPI.shape.mono fun e j => (e j).cmp_neg))

lemma Box.cok_price (h : Hit s k) : Speck q s (-2) (test_cok x k) := by
  unfold test_cok
  toll [h.valid.price SymAPI.cok, b.err.weight.hard s k h.active]

lemma Box.cmp_price (h : Hit s k) : Speck q s (-2) (test_cmp x k) := by
  unfold test_cmp
  toll [h.valid.price SymAPI.cmp, b.err.weight.hard s k h.active]

lemma Box.cok_past (k : Hy Charge) : Ev (past.EqOn (test_cok x k) 0) := by
  filter_upwards [b.err_past.hard] with _ e y hy
  have z : (Parametrix.err x).2 k y = 0 := e k hy
  rw [test_cok, z, (mapC_lin linear.Res.H).map_zero, play_zero, Pi.zero_apply]

end

omit [Pick] [Ready] [SymAPI] in
lemma strobe_at [UIdx] [Load] (x : State) (j : Charge) (y : V 4) :
    strobe x j y =
      x.2 j y - playC (gauge j y) (x.2 j y - tones j y) + w^2 • rotC (test_cmp x j y) := rfl

lemma Box.strobe_past {x : Hy State} (b : Box x) :
    Ev (∀ j, past.EqOn (strobe x j) (tones j)) := by
  filter_upwards [b.old.hard, b.err_past.hard] with _ a e j y hy
  have z : (Parametrix.err x).2 j y = 0 := e j hy
  have t : x.2 j y = tones j y := a j hy
  rw [strobe_at, t, sub_self, play_zero, test_cmp, z, play_zero, rotC_lin.map_zero, smul_zero, add_zero, sub_zero]

lemma Box.strobe_price {x : Hy State} (b : Box x) : Chime q 0 (strobe x) := by
  refine chime_hit b.strobe_fair ?_
  intro s k h
  obtain hx := b.loose.weight.hard s k h.active
  have ht : Speck q s 0 (tones k) := initial_table.chime (by darith) le_rfl s k h.active
  change Speck _ _ _ (fun y => x.2 k y - playC (gauge k y) (x.2 k y - tones k y) +
    w^2 • rotC (test_cmp x k y))
  toll [hx, ht, h.valid.price SymAPI.gauge, squareSpot, b.cmp_price h]

def liftA (a : Pot) : Split := (0, 0, 0, a)

omit [Setup] [Pick] [Ready] [SymAPI] in
@[toll_rule]
lemma liftA_lin : IsLinearMap ℝ liftA := by
  unfold liftA; poly_fam

section
omit [Pick] [Ready] [SymAPI]
variable [UIdx] [Load] {k : Charge} (d : Shade) (x : State) (y : V 4)

lemma note_strobe :
    note d (strobe x k y) =
      pulse d k x y - gauge k y (pulse d k x y - pulse d k seed y)
      + w^2 • cmp k y (pulse d.step k (err x) y) := by
  rw [strobe_at, test_cmp, note_add, note_sub, note_play, note_sub, note_smul, note_rot, note_play]
  simp only [pulse, skim, comp_apply, seed]

structure Reading (k : Charge) (x : State) (y : V 4) : Prop where
  shape : Shape k
  gauge_out (d : Shade) :
    gauge k y (note d (strobe x k y)) = gauge k y (pulse d k seed y)
  tt_out (d : Shade) :
    tt k y (note d (strobe x k y)).a = tt k y (pulse d k x y).a
  budget (d : Shade) :
    note d (strobe x k y) =
      gauge k y (pulse d k seed y) + liftA (tt k y (pulse d k x y).a) +
      w^2 • cmp k y (wake d.step k x y)
  signal (d : Shade) :
    note d (test_cok x k y) = cok k y (wake d k x y).H

omit [Setup] [UIdx] [Load] in
private lemma cancel_balance (a b c e j : Split) :
    a - (b-c) + (- (a-b-e) + j) = c+e+j := by abel

variable (sh : Shape k)
    (m : Rows k y ∨ (x.2 k y = 0 ∧ strobe x k y = 0 ∧ tones k y = 0))
include sh in
lemma cmp_a (v : Res) : (cmp k y v).a = cmpH k y v.H := by rw [sh.cmp_eq]; rfl

include sh in
lemma gauge_a (v : Split) : (gauge k y v).a = gaugeA k y v.a := by rw [sh.gauge_eq]; rfl

include m

private lemma read_gauge :
    gauge k y (note d (strobe x k y)) = gauge k y (pulse d k seed y) := by
  rcases m with h|⟨_, e, t⟩
  · rw [note_strobe, map_add, map_sub, h.gauge_idem, map_smul, h.gauge_cmp, map_sub,
      smul_zero, add_zero, sub_sub_cancel]
  · change _ = gauge k y (note d (tones k y))
    rw [e, t]

include sh

private lemma read_tt :
    tt k y (note d (strobe x k y)).a = tt k y (pulse d k x y).a := by
  rcases m with h|⟨z, e, _⟩
  · rw [note_strobe, linear.Split.a.map_add, linear.Split.a.map_sub, linear.Split.a.map_smul,
      gauge_a _ sh, cmp_a _ sh, map_add, map_sub, h.tt_gaugeA, map_smul, h.tt_cmpH,
      smul_zero, add_zero, sub_zero]
  · simp only [e, pulse, skim, comp_apply, z]

variable (n : pitch x = tone (chord x))
include n

private lemma read_budget :
    note d (strobe x k y) =
      gauge k y (pulse d k seed y) + liftA (tt k y (pulse d k x y).a) +
      w^2 • cmp k y (wake d.step k x y) := by
  have back : pulse d.step.step k x y = -pulse d k x y := note_back d (x.2 k y)
  have c :
      cmp k y (symbol k y (pulse d k x y)) =
        pulse d k x y - gauge k y (pulse d k x y) - liftA (tt k y (pulse d k x y).a) := by
    rcases m with h|⟨z, _⟩
    · exact h.cmp_symbol _
    · simp only [pulse, skim, comp_apply, z, note_zero, map_zero, linear.Split.a.map_zero, liftA_lin.map_zero, sub_self]
  rw [note_strobe, with_wake _ _ _ sh n, back, stack]
  simp only [map_sub, map_add, map_smul, map_neg, c]
  rw [smul_add, freq, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ wpos.ne'), one_smul]
  exact cancel_balance ..

private lemma read_signal :
    note d (test_cok x k y) = cok k y (wake d k x y).H := by
  have zero : cok k y (symbol k y (pulse d.step k x y)).H = 0 := by
    rcases m with h|⟨z, _⟩
    · rw [sh.symbol_eq]
      exact h.cok_kin _
    · simp only [pulse, skim, comp_apply, z, note_zero, map_zero, linear.Res.H.map_zero]
  have e : note d ((err x).2 k y) = pulse d k (err x) y := rfl
  rw [test_cok, note_play, note_map _ linear.Res.H, e, with_wake _ _ _ sh n,
    stack, linear.Res.H.map_add, linear.Res.H.map_smul, map_add, map_smul, zero, smul_zero, zero_add]

lemma read : Reading k x y :=
  ⟨sh, fun d => read_gauge d x y m, fun d => read_tt d x y sh m,
    fun d => read_budget d x y sh m n, fun d => read_signal d x y sh m n⟩

end

lemma Box.reading {x : Hy State} (b : Box x) (h : Valid k) :
    Ev (∀ y ∈ slab, Reading k x y) := by
  filter_upwards [shape k, h.rows, b.sounds.tone, b.loose.carried k, b.strobe_fair.carried k,
    tones_fair.carried k] with _ sh r n e f g y hy
  refine read x y sh ?_ n
  by_cases m : y ∈ joint k
  · exact .inl (r y ⟨hy, m⟩)
  · exact .inr ⟨e y m, f y m, g y m⟩

section
omit [Pick] [Ready] [SymAPI]
variable [UIdx] [Load] {k : Charge} {x : State} {y : V 4}
    (g : Reading k x y)
include g

set_option backward.isDefEq.respectTransparency.types false in
lemma Reading.tail (d : Shade) :
    mute (note d (strobe x k y)) =
      gauge k y (mute (pulse d k seed y)) + w^2 • mute (cmp k y (front d.step k x y)) := by
  have a (u : Split) : mute (gauge k y u) = gauge k y (mute u) := by
    rw [g.shape.gauge_eq, g.shape.gauge_eq]
    have z : (mute u).a = 0 := rfl
    rw [z, map_zero]
    rfl
  have b (p) : mute (liftA p) = 0 := rfl
  have c : mute (cmp k y (wake d.step k x y)) = mute (cmp k y (front d.step k x y)) := by
    obtain ⟨e, f, h⟩ := wake_first d.step k x y
    rw [g.shape.cmp_eq, g.shape.cmp_eq, e, f, h]
    simp only [mute, Split.I, Split.U, Split.b]
  rw [g.budget, mute_lin.map_add, mute_lin.map_add, mute_lin.map_smul, a, b, add_zero, c]

lemma Reading.a (d : Shade) :
    (note d (strobe x k y)).a =
      gaugeA k y (pulse d k seed y).a + tt k y (pulse d k x y).a +
      w^2 • cmpH k y (wake d.step k x y).H := by
  rw [g.budget, linear.Split.a.map_add, linear.Split.a.map_add, linear.Split.a.map_smul,
    gauge_a _ g.shape, cmp_a _ g.shape]
  rfl

lemma Reading.e (d : Shade) :
    (note d (strobe x k y)).e =
      gaugeE k y (pulse d k seed y).e +
      w^2 • legs (cmpF k y (wake d.step k x y).F) := by
  have z (p) : (liftA p).e = 0 := rfl
  rw [g.budget, linear.Split.e.map_add, linear.Split.e.map_add, linear.Split.e.map_smul,
    g.shape.gauge_e, z, add_zero, g.shape.cmp_eq]
  rfl

end

variable [EngineAPI] [SepAPI]

lemma Box.mute_strobe {x : Hy State} (b : Box x) :
    Chime q 2 (fun j => mapC mute ∘ strobe x j) := by
  refine chime_hit (b.strobe_fair.map mute_lin) (fun s j h => hear_all fun d => ?_)
  refine speck_agree (price_note d ((b.strobe_price.map mute_lin) s j h.active)) (g :=
    (fun y => run (gauge j y) (mute (pulse d j seed y)) +
      w^2 • mute (run (cmp j y) (front d.step j x y)))) ?_ ?_
  · have m : Speck q s 2 (fun y => mute (pulse d j seed y)) :=
      (pulse_price d (mute_price (x := seed) initial_table) h).congr
        (.of_forall (funext (pulse_map _ _ mute_lin _)))
    toll [h.valid.price SymAPI.gauge, m, squareSpot, h.valid.price SymAPI.cmp, b.front_price h d.step]
  · filter_upwards [b.reading h.valid] with _ r y hy
    rw [skim, comp_apply, comp_apply, note_map _ mute_lin]
    simp only [(r y hy).tail d, run]

lemma Box.strobe_table {x : Hy State} (b : Box x) {f : HF Split}
    (h : FogVector q 2 1.95 f) : Table 2 1.95 0 f (strobe x) :=
  let i := b.mute_strobe.map linear.Split.I
  let u := b.mute_strobe.map linear.Split.U
  let z := b.mute_strobe.map linear.Split.b
  ⟨b.strobe_fair, h, i, u, z, b.strobe_price.map linear.Split.a⟩

structure Tight (x : Hy State) : Prop extends Box x where
  table : Table 2 1.95 0 x.1 x.2

omit [SymAPI] [EngineAPI] [SepAPI] in
lemma Tight.make {x : Hy State} (h : Table 2 1.95 0 x.1 x.2)
    (e : MatchPast x seed) : Tight x :=
  ⟨⟨h.mono (by darith) (by darith) le_rfl, e⟩, h⟩

/-- One strobe from a loose state to a tight one. -/
structure Step (x y : Hy State) : Prop where
  first : Box x
  last : Tight y
  hard : Ev (y.2 = strobe x)

lemma Step.make {x : Hy State} (b : Box x) {f : HF Split} (h : FogVector q 2 1.95 f)
    (e : Ev (past.EqOn f base)) : Step x (f, strobe x) :=
  ⟨b, Tight.make (b.strobe_table h) ⟨e, b.strobe_past⟩, .of_forall rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix
