module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre.Decor

/-!
# Publication

Transforms the LF response of the Engine back to physical printed
output channels. In particular transfers its equations (including
errors) to physical jets, and supplies symbol/plot costs and the
sharp estimates.

At the Engine, all channels refer to top slot outputs. These are
computed stripped at the **current** phase and after reset of scalar
variation, in LF units (see `Decor`). In the printed outputs the phases
are put back including variation; physical units restored; but we do
*not* undo the scalar reset.

* Publication rule (`out`) and correctness (`Sample.cert` etc.);
  `script` and `page` for intermediate stages.
* Sharp estimates on the published force channels (`Focus.calibration`
  and `Focus.discrepancy`), using the spectrum at incident faces.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre

set_option autoImplicit false

open scoped Accelerate Reckon.DualCache
set_option synthInstance.maxSize 512

open scoped Price

open ER DualNumber
open Ring (inverse)
open Ep (K)

open Finset

section
open scoped Reckon

variable {ι : Type}

/-! ## Top slot transformations

For any twist and return morphism, put the phases back and
restore physical units on top outputs via `top`, `targets`.
In our application the twist is the current high one;
we return via tint, not shade.

Important: we can compute compatibility errors after returning
by instead computing in the twisted ring with a top-slot encoding,
then returning the top coefficient of the errors. Indeed:

* On the target side we could compute with a top-slot encoding too,
  by linearity (see `Engine.top_match` etc.; here we have no twist).
* The band link transfers these computations by homogeneity
  (`band_vec` and `reckon`).
-/

section
variable {R S : Type} [CommRing R] [CommRing S]
variable {D : Diff (Fin 4) R} {E : Diff (Fin 4) S} {t : D.Twist Slot}

namespace Return
variable (h : Return t E)

def top (n : ℕ) (x : ι → R) : ι → S :=
  (h.L ^ n * h.M univ) • vecMap h.map x

def targets (x : Targets R) : Targets S where
  f := h.top 2 x.f
  p := h.top 2 x.p
  g := h.top 1 x.g

lemma band_const (x : R) : h.band.map (Nil.C x) = Nil.C (h.map x) := by
  refine Nil.ext fun s => ?_
  change (h.slotMap _).coeff _ = _
  rw [h.coeff_map, Nil.coeff_C, Nil.coeff_C]
  split
  · subst s; simp [M]
  · rw [RingHom.map_zero, mul_zero]

variable [Algebra ℚ R] [Algebra ℚ S]

lemma band_top (n : ℕ) (x : ι → R) :
    h.band.link.vec n (Engine.atTop x) (Engine.atTop (h.top n x)) := by
  refine fun i => h.band.nat.mpr (Nil.ext fun s => ?_)
  rw [h.band_coeff]
  simp only [Engine.atTop, vecMap, Nil.coeff_single]
  split
  · subst s; rfl
  · rw [RingHom.map_zero, mul_zero]

lemma band_vector {v : ι → R} {w : ι → S} (k : vecMap h.map v = h.L • w) :
    h.band.link.vec (-1) (vecMap Nil.C v) (vecMap Nil.C w) := by
  have ki (i) : h.map (v i) = h.L * w i := congrFun k i
  refine fun i => h.band.negative ?_
  rw [vecMap, h.band_const, ki, RingHom.map_mul]; rfl

variable {b : Sheet R} {c : Sheet S} (g : b.Good) (e : zoom h.L (vecMap h.map b) = c)
include g e

lemma good : c.Good := e ▸ ⟨(g.map h.map).det, (g.map h.map).u00⟩

lemma fields_C : h.band.link.Fields (vecMap Nil.C b) (vecMap Nil.C c) := by
  have gm : Sheet.Good (vecMap (@Nil.C Slot _ _) b) := g.map Nil.C
  convert h.band.fields gm using 1
  subst c
  funext i
  simp only [vecMap, zoom_apply, h.band_const, RingHom.map_mul, RingHom.map_pow]
  rfl

lemma matchErr (x : Targets R) :
    (h.targets x).matchErr E c =
      h.top 2 (coeffV ((Engine.targets x).matchErr t.diff (vecMap Nil.C b)) univ) := by
  rw [← Engine.top_match E (h.good g e)]
  apply h.band_vec
  dsimp only [Targets.matchErr, Engine.targets, targets]
  reckon [h.fields_C g e, h.band_top 2 x.f, h.band_top 2 x.p, h.band_top 1 x.g]

lemma divErr (x : Targets R) :
    (h.targets x).divErr E c =
      h.top 3 (coeffV ((Engine.targets x).divErr t.diff (vecMap Nil.C b)) univ) := by
  rw [← Engine.top_div E (h.good g e)]
  apply h.band_vec
  dsimp only [Targets.divErr, Engine.targets, targets]
  reckon [h.fields_C g e, h.band_top 2 x.p]

lemma covariance (x y : Targets R) (lift : Ten R) {v : Four R} {w : Four S}
    (k : vecMap h.map v = h.L • w) :
    covErr E c w (h.targets x) (h.targets y) (h.top 0 lift) =
      h.top 2 (coeffV (covErr t.diff (vecMap Nil.C b) (vecMap Nil.C v)
        (Engine.targets x) (Engine.targets y) (Engine.atTop lift)) univ) := by
  rw [← Engine.top_cov E (h.good g e)]
  apply h.band_vec
  dsimp only [covErr, Engine.targets, targets]
  reckon [h.band_vector k, h.fields_C g e, h.band_top 2 x.p, h.band_top 2 y.p, h.band_top 0 lift]

end Return
end

/-! ## Channels -/

section
variable {R : Type}

/-- Bind together two sets of targets that have the same nominal
components, plus an extra variation for the lift. -/
def splice (x y : Targets R[ε]) (z : Ten R[ε]) : Ink → R
  | .F i => (x.f i).fst
  | .dF i => (x.f i).snd
  | .new i => (y.f i).snd
  | .P i => (x.p i).fst
  | .dP i => (x.p i).snd
  | .newP i => (y.p i).snd
  | .G i => (x.g i).fst
  | .dG i => (x.g i).snd
  | .newG i => (y.g i).snd
  | .lift i => (z i).snd

lemma targets_eq {x y : Targets R} (hf : x.f = y.f) (hp : x.p = y.p) (hg : x.g = y.g) :
    x = y := by cases x; cases y; cases hf; cases hp; cases hg; rfl

lemma pair_eq {x y : ι → R[ε]} (h : fstV x = fstV y) (k : sndV x = sndV y) : x = y :=
  funext fun i => TrivSqZeroExt.ext (congrFun h i) (congrFun k i)

variable {x y : Targets R[ε]} {z : Ten R[ε]}

lemma splice_canon
    (hf : fstV y.f = fstV x.f) (hp : fstV y.p = fstV x.p) (hg : fstV y.g = fstV x.g) :
    Ink.canon (splice x y z) = y :=
  targets_eq (pair_eq hf.symm rfl) (pair_eq hp.symm rfl) (pair_eq hg.symm rfl)

variable [CommRing R]

lemma splice_paid [Algebra ℚ R] {W : Worth R} {a : ℝ}
    (hx : Engine.Paid W x a) (hy : Engine.Paid W y a)
    (hz : (W.dual 0).vec a z) : W.vec a (splice x y z) := by
  obtain ⟨_, _, _⟩ := hx
  obtain ⟨_, _, _⟩ := hy
  intro s
  cases s <;> dsimp only [splice] <;> reckon

lemma fst_smul (x : R[ε]) (y : ι → R[ε]) : fstV (x • y) = x.fst • fstV y := rfl

end

/-! ## Emission in the scene algebra -/

variable [Epoch] [Ladder] {T : Theatre .lit} {a b : ℝ}

/-- Factor to emit a response channel of weight n ≤ 4. Restore units
and phase variation on a top slot, while still peeled by the nominal
phase. Indeed `wash` is the sum of tints. See `Point.send_emit`. -/
def topFactor (T : Theatre .lit) (n : ℕ) : T.R[ε] :=
  still (T.Li ^ (4-n)) * bump T.wash

def emit (n : ℕ) (x : ι → T.R[ε]) := T.topFactor n • x

def emitted (x : Targets T.R[ε]) : Targets T.R[ε] where
  f := emit 2 x.f
  p := emit 2 x.p
  g := emit 1 x.g

lemma emit_same (n : ℕ) {x y : ι → T.R[ε]} (h : fstV x = fstV y) :
    fstV (emit n x) = fstV (emit n y) := by simp only [emit, fst_smul, h]

lemma unscale (x : ι → T.R[ε]) :
    still (T.L^2) • emit 2 x = bump T.wash • x := by
  rw [emit, topFactor, smul_smul, ← mul_assoc, ← still_mul,
    show 4-2 = 2 from rfl, ← mul_pow, T.L_mul, one_pow, still_one, one_mul]

lemma topFactor_pay (s : Set T.Point) (n : ℕ) (ha : 0 ≤ a) :
    ((cost s).dual a).pay 1 (T.topFactor n) := by
  have v : T.W.pay 0 (T.Li ^ (4-n)) := by
    simpa only [mul_zero] using pow_pay (T.Li_pay.mono (b := 0) (by price [T.prices])) (4-n)
  exact ((still_pay (restrict v s)).mul
    (bump_pay (restrict T.wash_pay s) (show (0:ℝ) ≤ 1 by price) (by price))).mono (by price)

section
variable (T)

/-- Ink after `emit`; still nominally stripped. -/
def script : Ink → T.R :=
  splice (emitted T.response.actual) (emitted T.response.canon)
    (emit 0 (pairVar 0 T.response.lift))

lemma script_actual : Ink.actual T.script = emitted T.response.actual := rfl

lemma script_canon : Ink.canon T.script = emitted T.response.canon :=
  splice_canon (emit_same _ T.correct.sameF) (emit_same _ T.correct.sameP)
    (emit_same _ T.correct.sameG)

lemma script_lift :
    pairVar 0 (fun i => T.script (.lift i)) = emit 0 (pairVar 0 T.response.lift) := by
  refine pair_eq ?_ rfl
  rw [emit, fst_smul]
  exact (smul_zero _).symm

variable {s : Set T.Point}

lemma emit_pay {x} (h : Engine.Paid (cost s) x a) :
    Engine.Paid (cost s) (emitted x) (1+a) :=
  ⟨h.1.smul (topFactor_pay s _ le_rfl),
   h.2.1.smul (topFactor_pay s _ le_rfl),
   h.2.2.smul (topFactor_pay s _ le_rfl)⟩

lemma script_pay (h : T.response.Paid (cost s) a) :
    (cost s).vec (1+a) T.script :=
  splice_paid (T.emit_pay h.1) (T.emit_pay h.2.1)
    (Worth.vec.smul (fun i => ⟨.zero, (h.2.2 i).mono (by price)⟩)
      (topFactor_pay s _ le_rfl))

lemma script_cost : T.W.vec 10000 T.script :=
  (T.script_pay (s := Set.univ) T.correct.cost).mono (by price)

end

/-! ## Physical emission -/

namespace Point
variable (p : T.Point)

def sent := p.pass T.D_tint

lemma send_emit {n : ℕ} (hn : n ≤ 4) (x : ι → T.R[ε]) :
    still (p.O univ) • vecMap p.te (emit n x) = p.sent.top n x := by
  rw [emit, vec_smul, smul_smul]
  have e : p.ev T.L ^ n * p.nominal.M univ = p.O univ * p.ev (T.Li ^ (4-n)) :=
    p.weight_factor _ _ hn
  change _ = (still (p.ev T.L) ^ n * (p.pass T.D_tint).M univ) • vecMap p.te x
  rw [Theatre.topFactor, RingHom.map_mul, p.te_still, p.te_bump, p.pass_M,
    T.tint_sum, ← mul_assoc, ← mul_assoc, ← still_mul, ← still_pow, ← still_mul, e]

/-- Jets of the intended printout. We will prove this encodes
the returned targets. -/
def page : Ink → Germ := p.O univ • vecMap p.ev T.script

lemma send_pair {n : ℕ} (hn : n ≤ 4) {x y : ι → T.R[ε]} (e : y = emit n x) :
    pairVar (p.O univ • vecMap p.ev (fstV y)) (p.O univ • vecMap p.ev (sndV y)) =
      p.sent.top n x := by
  rw [← p.send_emit hn, ← e]
  exact (still_pair ..).symm

lemma actual : Ink.actual p.page = p.sent.targets T.response.actual :=
  targets_eq
    (p.send_pair (by decide) (congrArg Targets.f T.script_actual))
    (p.send_pair (by decide) (congrArg Targets.p T.script_actual))
    (p.send_pair (by decide) (congrArg Targets.g T.script_actual))

lemma canon : Ink.canon p.page = p.sent.targets T.response.canon :=
  targets_eq
    (p.send_pair (by decide) (congrArg Targets.f T.script_canon))
    (p.send_pair (by decide) (congrArg Targets.p T.script_canon))
    (p.send_pair (by decide) (congrArg Targets.g T.script_canon))

lemma lift :
    pairVar 0 (fun i => p.page (.lift i)) = p.sent.top 0 (pairVar 0 T.response.lift) := by
  rw [← p.send_pair (by decide) T.script_lift]
  change _ = pairVar (p.O univ • vecMap p.ev 0) _
  rw [vec_zero, smul_zero]; rfl

lemma opay : (K.jetWorth 1).pay 0 (p.O univ) :=
  (p.osc_jet _).jBd_iff.mpr (p.osc_sym _)

/-- So error budgets are also affordable in physical jets. -/
lemma cheap_top (n : ℕ) (hn : n ≤ 4) {v : ι → Band T.R[ε]}
    (h : (T.engine.budget.nil 0).vec Engine.tolOut v) :
    cheap 1 (-1.97 * Ep.b) (p.sent.top n (coeffV v univ)) := by
  have u : T.engine.budget.vec Engine.tolOut (coeffV v univ) :=
    fun i => (h i univ).mono (by simp)
  have y : (dCost 1).vec (1 + Engine.tolOut)
      (vecMap p.te (emit n (coeffV v univ))) :=
    ((p.pays (by price [T.prices])).dual _).vec
      (u.smul (topFactor_pay Set.univ _ (by price)))
  rw [← p.send_emit hn]
  exact (y.smul (still_pay p.opay)).mono (by price)

lemma equations {x : Sheet T.R[ε]} {y : Sheet DGerm} (g : x.Good)
    (e : zoom p.jump.L (vecMap p.te x) = y)
    {t : Targets T.R[ε]} (h : T.engine.Equations x t) :
    Targets.Correct 1 (-1.97 * Ep.b) y (p.sent.targets t) where
  matches_eq := by rw [p.sent.matchErr g e]; exact p.cheap_top _ (by decide) h.1
  divergence := by rw [p.sent.divErr g e]; exact p.cheap_top _ (by decide) h.2

lemma vector :
    vecMap p.sent.map (pairVar 0 T.chart) = p.sent.L • pairVar 0 p.vec := by
  have e : vecMap p.ev T.chart = p.ev T.L • p.vec := funext p.chart_eq
  change vecMap p.te _ = still (p.ev T.L) • _
  rw [p.te_pair, vec_zero, e, still_pair, smul_zero]

/-- Transfer the equations. See `Contract`. -/
lemma sealed : Sealed 1 (-1.97 * Ep.b) p.ba p.bc p.vec p.page where
  actual := by rw [p.actual]; exact p.equations T.good_act p.zoom_act T.correct.actual
  canon := by rw [p.canon]; exact p.equations T.good_can p.zoom_can T.correct.canon
  covariance := by
    rw [p.actual, p.canon, p.lift,
      p.sent.covariance T.good_can p.zoom_can _ _ _ p.vector]
    exact p.cheap_top _ (by decide) T.correct.covariance

/-! ## The overridden force channels -/

/-- Scalar reset restored on all four slots. -/
def reset := p.ev (4 * T.reset)

lemma shade_top (n : ℕ) (x : ι → T.R[ε]) :
    (p.pass T.D_shade).top n x = bump p.reset • p.sent.top n x := by
  have e : (p.pass T.D_shade).M univ = (p.pass T.D_tint).M univ * bump p.reset := by
    rw [p.pass_M, p.pass_M, T.shade_sum, T.tint_sum, RingHom.map_add, bump_add, ← mul_assoc]
    rfl
  -- Match both sides with `p.jump` and `p.te` (avoids directly
  -- comparing projections of two different returns).
  change (p.jump.L ^ n * (p.pass T.D_shade).M univ) • vecMap p.te x =
    bump p.reset • ((p.jump.L ^ n * (p.pass T.D_tint).M univ) • vecMap p.te x)
  rw [e, ← mul_assoc, smul_smul, mul_comm _ (bump p.reset)]

/-- In particular, what the page carries in its actual-force
channel is forced: the return would give the physical source
with shade rather than tint (by calibration). -/
lemma source_top : p.source = bump p.reset • (Ink.actual p.page).f := by
  rw [p.actual]
  dsimp only [Return.targets]
  rw [← p.shade_top, T.correct.force]
  dsimp only [engine, Return.top]
  -- Match these normal forms directly (speed).
  with_reducible_and_instances exact p.calibrated.force

open Scale

lemma reset_jet :
    K.HasJet p.x (fun _ => Complex.ofReal (4 * p.k.w.reset)) p.reset := by
  rw [reset, RingHom.map_mul, map_ofNat]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h : K.HasJet p.x (fun _ => (4:ℂ)) 4 := by
    simpa only [map_ofNat] using (HasJet.rat (K := K) (x := p.x) (R := ℂ) 4)
  exact h.mul (T.reset_rep p)

lemma F_jet : K.CJ p.x p.k.u.force (fun i => p.page (.F i)) := by
  change K.CJ _ _ (fstV (Ink.actual p.page).f)
  rw [← bump_fst p.reset, ← p.source_top]
  exact p.cj_force

lemma dF_jet :
    K.CJ p.x (fun x => p.k.v.force x - (4 * p.k.w.reset) • p.k.u.force x)
      (fun i => p.page (.dF i)) := by
  have e : sndV (Ink.actual p.page).f = sndV p.source - p.reset • fstV p.source := by
    rw [p.source_top, restore_vec, bump_fst, add_sub_cancel_right]
  change K.CJ _ _ (sndV (Ink.actual p.page).f)
  rw [e]
  simp only [← Complex.coe_smul]
  exact fun i => (p.cj_force_v i).sub (p.reset_jet.mul (p.cj_force i))

/-! ## Mute -/

variable {j : Slot}

lemma mute_amp {x : ℋ (X 4)} (m : Burst.Mute p.k.p p.k.u j x)
    (n : Burst.Mute p.k.p p.k.v j x)
    (k : Sight.Seg (p.k.p.eye j.1) x p.x) :
    vecMap p.te (T.engine.amp j) = 0 := by
  rw [amp_eq, vec_smul, p.te_pair, ping, pong, vec_smul, vec_smul,
    p.mute_slot ((T.raw_rep j).cj p) k m, p.mute_slot ((T.rawV_rep j).cj p) k n, smul_zero]
  exact smul_zero _

lemma silent {s : Set T.Point} {v : ι → T.R[ε]}
    (h : ∀ p ∈ s, vecMap p.te v = 0) :
    ((cost s).dual b).vec a v := by
  have hv (p : T.Point) (hp : p ∈ s) : (T.Wjet.dual b).vec a (vecMap p.te v) := by
    rw [h p hp]; exact .zero
  exact fun i => ⟨fun p hp => (hv p hp i).1, fun p hp => (hv p hp i).2⟩

/-- If a slot is muted, its amplitude on a ray is free
(i.e., payable at any price), so all response channels are free
at this point. -/
lemma mute (m : Burst.Mute p.k.p p.k.u j p.x) (n : Burst.Mute p.k.p p.k.v j p.x) :
    p.page = 0 := by
  have muted (a) : T.response.Paid (bills (localize p) none) a := by
    apply T.correct.mute (j := j) (p.four.coverage le_rfl).engine
    refine fun _ => silent ?_
    rintro _ ⟨_, hy, rfl⟩
    exact mute_amp _ m n hy
  have h : vecMap p.ev T.script = 0 := funext fun i =>
    jet_separates T.d _ fun a =>
      ((T.script_pay (muted (a-1))).mono (by price)) i p rfl
  rw [page, h, smul_zero]

end Point

/-! ## Printing -/

/-- The two actual-force channels are known: physical nominal force
and reduced variation. Affirmatively print them, to get the exact
rule there even for garbage inputs. -/
def override (k : Packet .lit) (w : Printout) : Printout
  | x, .F i => k.u.force x i
  | x, .dF i => k.v.force x i - (4*k.w.reset) • k.u.force x i
  | x, s => w x s

section
variable (T)

def draft : ℋ (Packet .lit → Printout) :=
  fun k x s => osc k univ x * (T.script s).field k x

/-- Our internal rule. -/
def out : ℋ (Packet .lit → Printout) :=
  fun k => override k (T.draft k)

def stripped : ℋ (Packet .lit → Printout) :=
  fun k => k.p.strip (T.out k)

variable {T} (p : T.Point)

lemma draft_cj : K.CJ p.x (T.draft p.k) p.page :=
  fun s => (p.osc_jet _).mul ((T.script s).rep p)

lemma out_cj : K.CJ p.x (T.out p.k) p.page := by
  intro s
  cases s with
  | F i => exact p.F_jet i
  | dF i => exact p.dF_jet i
  | _ => exact draft_cj p _

lemma stripped_cj : K.CJ p.x (T.stripped p.k) (vecMap p.ev T.script) := by
  simp only [stripped, ← peel_top]
  exact p.cj_peel.mpr (out_cj p)

lemma out_cost : K.Sym 1 100000 (T.out p.k) p.x :=
  (cj_sym (out_cj p)).mp
    ((((p.pays (by price [T.prices])).vec T.script_cost).smul p.opay).mono (by price))

lemma out_mute {i : Slot} (m : Burst.Mute p.k.p p.k.u i p.x)
    (n : Burst.Mute p.k.p p.k.v i p.x) :
    K.Negl (T.out p.k p.x) :=
  (out_cj p).zero_iff.mp (p.mute m n) []

lemma Sample.cert (r : T.Sample) :
    Certified r.k.u.b r.k.v.b r.k.w.chart (T.out r.k) where
  cost _ hx := out_cost (r.pt hx)
  sealed x hx := by
    have e : Jc x (T.out r.k) = (r.pt hx).page := cj_eq (out_cj (r.pt hx))
    rw [e]
    exact (r.pt hx).sealed

variable (T)

lemma stripped_rep : RepC T.script T.stripped := fun s p => stripped_cj p s

lemma stripped_mild : T.Mild 10000 T.stripped := T.stripped_rep.mild T.script_cost

end

/-! ## Values of the two force channels used for sharp estimates

What happens upon stripping (nominal phase) and multiplying
by L², as in the statement of calibration? `nominal_val`, `varied_val`:
we get the LF output (`nominal`, `varied`) with wash times nominal
added to varied. Indeed, as in the calculation with the scalar reset,
it suffices to project a dual number identity (`force_code`).
-/

def ValC (p : T.Point) (u : ι → T.R) (z : ℋ (ι → ℂ)) : Prop :=
  ∀ i, Val p (u i) (z i)

namespace ValC
variable {p : T.Point} {u v : ι → T.R} {z w : ℋ (ι → ℂ)}

lemma sub (h : ValC p u z) (g : ValC p v w) : ValC p (u-v) (z-w) :=
  fun i => (h i).sub (g i)

lemma smul (h : ValC p u z) {x : T.R} {y : ℋ ℂ}
    (g : Val p x y) : ValC p (x • u) (y • z) :=
  fun i => g.mul (h i)

lemma congr (h : ValC p u z) (e : Ev (z = w)) : ValC p u w :=
  fun i => (h i).congr (e.mono fun k => congrFun k i)

lemma real_smul (h : ValC p u z) {x : T.R} {y : ℋ ℝ}
    (g : Val p x (Complex.ofReal y)) : ValC p (x • u) (y • z) :=
  (h.smul g).congr (.all (by intro; simp))

lemma bd [Fintype ι] (h : ValC p u z) {s : Set T.Point}
    (k : (cost s).vec a u) (hp : p ∈ s) : K.Bd a z :=
  .pi fun i => (h i).bd (k i p hp)

end ValC

section
def nominal (T : Theatre .lit) := fstV T.response.canon.f
def varied (T : Theatre .lit) := sndV T.response.canon.f

lemma force_code (T : Theatre .lit) :
    bump T.wash • T.response.canon.f = still (T.L^2) • (Ink.canon T.script).f := by
  rw [T.script_canon]
  exact (unscale _).symm

lemma nominal_script (T : Theatre .lit) :
    T.nominal = T.L^2 • (fun i => T.script (.F i)) := by
  rw [nominal, ← bump_fst T.wash, T.force_code]
  rfl

lemma varied_script (T : Theatre .lit) :
    T.varied + T.wash • T.nominal = T.L^2 • (fun i => T.script (.new i)) := by
  rw [nominal, varied, ← restore_vec, T.force_code, still_smul_snd]; rfl

namespace Point
variable (p : T.Point)

lemma L_sq : Val p (T.L^2) (Complex.ofReal (p.k.p.L^2)) := by
  simp only [Complex.ofReal_mul, pow_two]; exact (T.L_rep.val p).mul (T.L_rep.val p)

lemma nominal_val :
    ValC p T.nominal (p.k.p.L^2 • p.k.p.strip p.k.u.force p.x) := by
  rw [nominal_script]
  exact ValC.real_smul (fun i => (T.stripped_rep (.F i)).val p) p.L_sq

lemma varied_val :
    ValC p (T.varied + T.wash • T.nominal)
      (p.k.p.L^2 • p.k.p.strip (newForce (T.out p.k)) p.x) := by
  rw [varied_script]
  exact ValC.real_smul (fun i => (T.stripped_rep (.new i)).val p) p.L_sq

end Point
end

end

/-!
# Sharp calibration

Finally access the engine's sharp estimates on `nominal` and `varied`,
which use spectral input.

* The single amplitude jets of `Spectrum` have scene lifts (`Spectral`).
  Get their symbol regularity, completing the hypotheses on that side.
* Identify Helix readings by homogeneity.
* Lift sharp spectral estimates (`Clear`).
* So in the sharp setting get the dust law and discrepancy estimates
  for the published forces.
-/

variable {ι : Type}

/-! ## Lifting the spectrum jet

These are jets of the single amplitudes through first derivatives,
but with the LF oscillation stripped only **after** differentiation.
Thus we get the low-twist derivative, which here simply uses a sum
of an LF-scaled scene derivative and a multiple of the field
(`lfDeriv`); see `low_grad` for the frequency correspondence.
-/

variable [Epoch] [Ladder] {T : Theatre .lit}

namespace RepC
variable {u v : ι → T.R} {f g : ℋ (Track .lit (ι → ℂ))}

lemma congr (h : RepC u f) (e : ∀ p : T.Point, Ev (f p.k p.x = g p.k p.x)) :
    RepC u g := fun i => (h i).congr (fun p => (e p).mono fun k => congrFun k i)

lemma add (h : RepC u f) (k : RepC v g) : RepC (u+v) (fun b x => f b x + g b x) :=
  fun i => (h i).add (k i)

lemma smul (h : RepC u f) {a : T.R} {z : ℋ (Track .lit ℂ)} (k : Rep a z) :
    RepC (a • u) (fun b x => z b x • f b x) :=
  fun i => k.mul (h i)

lemma pd [Fintype ι] (h : RepC u f) (i : Fin 4) :
    RepC (vecMap (T.d0 i) u) (fun b => pd i (f b)) :=
  fun r p => by rw [vecMap, p.d0]; exact (h.cj p).pd i r

lemma val (h : RepC u f) (p : T.Point) : ValC p u (f p.k p.x) :=
  fun i => (h i).val p

end RepC

def sampleJet [Cur] (j : Slot) (u : Packet .lit → Burst) (b : Option (Fin 4))
    (k : Packet .lit) (x : X 4) := Spectrum.jet k.p (u k) j x b

section
omit [Ladder]
variable [Cur] (j : Slot) (u : Packet .lit → Burst) (k : Packet .lit)

lemma sampleJet_eq (b) (x) :
    sampleJet j u b k x = ex (-bass k j x) • faceJet ((u k).face k.p j) x b := by
  rcases j with ⟨a, _|_⟩
  · simp [bass, sampleJet, Spectrum.jet, ex_zero]
  · rfl

lemma sampleJet_none (x) :
    sampleJet j u none k x = (K.val : ℂ) • (u k).stripped k.p {j} x := by
  rw [sampleJet_eq, faceJet, Burst.face, Burst.stripped, phase_single, neg_add, ex_add,
    smul_smul, smul_smul]
  congr 1; ring

lemma sampleJet_pd (i) (x)
    (hb : DifferentiableAt ℝ (bass k j) x)
    (hd : DifferentiableAt ℝ (fun y => ex (bass k j y)) x)
    (ha : DifferentiableAt ℝ (sampleJet j u none k) x) :
    sampleJet j u (some i) k x = pd i (sampleJet j u none k) x +
      (Complex.I * pd i (bass k j) x) • sampleJet j u none k x := by
  have e : (u k).face k.p j =
      fun y => ex (bass k j y) • sampleJet j u none k y := by
    funext y
    rw [sampleJet_eq, smul_smul, ex_mul_neg, one_smul]; rfl
  rw [sampleJet_eq, faceJet, e, pd_smul i hd ha, pd_ex hb, add_comm (pd ..),
    smul_add, smul_smul, smul_smul, ← mul_assoc, ex_neg_mul, one_mul, one_smul]

end

/-- Represents the value component, at finite budget sufficient
for the regularity requested in `Spectrum`. -/
structure Spectral (u : ℋ (Packet .lit → Burst)) (j : Slot) (a : Ten T.R) : Prop where
  rep : RepC a (sampleJet j u none)
  pay : T.W.vec 110 a

section
variable (T)

lemma nominal_spectrum (j) : Spectral Packet.u j (T.ping j) :=
  ⟨((T.raw_rep _).smul T.K_rep).congr (fun _ => .all (sampleJet_none ..).symm),
    (T.ping_pay _).mono (by price)⟩

lemma varied_spectrum (j) : Spectral Packet.v j (T.pong j) :=
  ⟨((T.rawV_rep _).smul T.K_rep).congr (fun _ => .all (sampleJet_none ..).symm),
    T.pong_pay _⟩

lemma lf_deriv (j) (a) (i) :
    T.L • T.engine.lfDeriv j a i =
      vecMap (T.d0 i) a + (T.L * T.rig.low.freq j i) • a := by
  have e : (T.engine.low j i).fst = T.rig.low.freq j i := T.low_fst ..
  rw [Engine.lfDeriv, smul_add, smul_smul, e]
  congr 1
  exact funext fun r => (T.d0_eq ..).symm

variable {T}

namespace Spectral
variable {u : ℋ (Packet .lit → Burst)} {j : Slot} {a : Ten T.R} (h : Spectral u j a)
include h

lemma derivative (i : Fin 4) :
    RepC (T.L • T.engine.lfDeriv j a i) (sampleJet j u (some i)) := by
  rw [T.lf_deriv]
  refine ((h.rep.pd i).add (h.rep.smul (T.low_grad j i))).congr fun p => ?_
  have b := p.bass_reg j
  have a := (h.rep.mild h.pay).regular p
  apply ((b.uc.diff le_top).and ((b.kcis.uc.diff le_top).and (a.uc.diff le_top))).mono
  rintro _ ⟨hb, hd, ha⟩
  exact (sampleJet_pd _ _ _ _ _ hb hd ha).symm

lemma regular (p : T.Point) :
    K.Sym T.d 10000 (Spectrum.jet p.k.p (u p.k) j) p.x := by
  apply Gauge.Sym.pi
  intro b
  cases b with
  | none => exact (h.rep.mild (h.pay.mono (by price))).regular p
  | some i =>
    refine ((h.derivative i).mild ?_).regular p
    rw [T.lf_deriv]
    refine Worth.vec.add ?_
      ((h.pay.smul (T.L_pay.mul ((T.stage.tones j).1 i))).mono (by price [T.prices]))
    exact fun r => (slope0 _ (h.pay r) i).mono (by price [T.prices])

end Spectral

lemma Sample.regular (r : T.Sample) : Spectrum.Regular T.d r.k.p r.k.u r.k.v :=
  fun _ _ hx => ⟨(T.nominal_spectrum _).regular (r.pt hx),
                   (T.varied_spectrum _).regular (r.pt hx)⟩

end

/-! ## Helix readings, in LF units

Use integer-graded polynomial homogeneity: each grade states
which power of L has to be supplied to recover the physical quantity.
The transfer is done on values throughout World; this will suffice by
interpolation.
-/

def weight (T : Theatre .lit) (d : ℤ) : T.R := ↑(T.L_unit.unit ^ d)

namespace Point
variable (p : T.Point)

def tuning : PolyRel Cur ℂ T.R where
  rel d f u := Val p (T.weight d * u) (f ‹Cur›)
  zero d := by rw [mul_zero]; exact .zero
  rat q := by simpa [weight] using Val.rat (p := p) q
  add h k := by rw [mul_add]; exact h.add k
  mul h k := by
    rw [weight, zpow_add, Units.val_mul, mul_mul_mul_comm]
    exact h.mul k

lemma tuned {z : ℋ ℂ} {u : T.R} :
    p.tuning.rel 0 (@z) u ↔ Val p u z := by
  change Val _ _ _ ↔ _
  simp [weight]

lemma high {z : ℋ ℂ} {u : T.R} (h : Val p (T.L * u) z) :
    p.tuning.rel 1 (@z) u := by
  change Val _ _ _
  simpa [weight] using h

lemma low {z : ℋ ℂ} {u : T.R} (h : Val p u z) :
    p.tuning.rel (-1) (@z) (T.L * u) := by
  change Val _ _ _
  have e : ↑T.L_unit.unit⁻¹ * (T.L * u) = u := Units.inv_mul_cancel_left ..
  rwa [weight, zpow_neg, zpow_one, e]

lemma tuned_pd [Fintype ι] {v : ι → T.R} {f : ℋ (Track .lit (ι → ℝ))}
    (h : RepR v f) (i k) :
    p.tuning.rel 1 (fun _inst => pd i (f p.k) p.x k) (T.D i (v k)) :=
  p.high (by rw [← d0_eq]; exact (h.pd i).val p k)

lemma tuned_z (i) :
    p.tuning.rel 1 (fun _inst => Complex.ofReal (Raw.z (p.k.u.b.a p.x) i)) (T.lowBase.z i) := by
  apply p.high
  change Val p (T.L * (T.Li * T.ref.z i)) _
  rw [← mul_assoc, T.L_mul, one_mul]
  exact (T.reference.rep (.a (.z i))).val p

lemma chart_pd (i k) :
    Val p (d4 T.D T.chart i k) (pd i p.k.w.chart.v p.x k) := by
  change Val p (T.D i (T.L * T.v k)) _
  rw [T.D.mul, T.L_rep.const_D, zero_mul, zero_add, ← d0_eq]
  exact (T.v_rep.pd i).val p k

def row (j : Slot) : ℋ PolFrame := (p.k.w.row j).frame

lemma row_eq (j : Slot) : Ev (frame j.1 p.k = p.row j) := by
  rcases j with ⟨a, _|_⟩
  · exact p.lit.window.frames.mono fun k => k a
  · exact .all rfl

lemma n_val (j : Slot) : ValR p (T.n j.1) ((p.row j).n p.x) :=
  ((T.n_rep _).val p).congr ((p.row_eq j).mono fun k => by rw [k])

lemma axis_val (j : Slot) (i) : ValR p (T.axis j.1 i) ((p.row j).e p.x i) :=
  ((T.axis_rep _ i).val p).congr ((p.row_eq j).mono fun k => by rw [k])

lemma k_eq (j : Slot) : T.engine.k j = T.kappa j := by
  change (inverse T.current.h * T.current.imag j).fst = _
  rw [T.current_k]
  rfl

def tone (j : Slot) : ℋ ℂ := Helix.imag (p.k.p.pos j) * K.val

lemma k_val (j : Slot) : Val p (T.L * T.kappa j) (p.tone j) := by
  rw [T.L_kappa, mul_comm]
  exact ((T.imag_rep _).mul T.K_rep).val p

lemma tuned_inv_k (j : Slot) :
    p.tuning.rel (-1) (fun _inst => (p.tone j)⁻¹) (inverse (T.engine.k j)) := by
  have h := (p.k_val j).inv (T.L_unit.mul (T.kappa_spec j).2.1)
  have k := p.low h
  rw [mul_comm T.L (T.kappa j), Ring.inverse_mul (.inr T.L_unit),
    ← mul_assoc, Ring.mul_inverse_cancel _ T.L_unit, one_mul] at k
  rw [k_eq]
  exact k

/-- This is just the corresponding circular polarization axis
(the screen frame agrees between slots of a beam). -/
def hears (j : Slot) (a : Four T.R) (h : ℋ Bool) :=
  ValC p a (Helix.circ (Helix.imag h) (Helix.up ∘ (p.row j).e p.x))

lemma reading {u : ℋ (Packet .lit → Burst)} {j} {v : Ten T.R} (g : Spectral u j v)
    {a : Four T.R} {h : ℋ Bool} (k : p.hears j a h) :
    Val p (T.engine.T j a v)
      (Helix.read p.k.u.b (p.k.p.eye j.1) (p.row j) (p.k.p.pos j) h K.val p.x
        (Spectrum.jet p.k.p (u p.k) j p.x)) := by
  apply p.tuned.mp
  apply Helix.T.polyrel p.tuning 0 1
  all_goals try simp only [tuned]
  · exact p.g_val
  · exact p.u_val
  · exact p.tuned_pd T.reference.g
  · exact p.tuned_z
  · exact (T.p_rep _).val p
  · exact p.tuned_pd (T.p_rep _)
  · exact p.n_val _
  · exact k
  · exact p.tuned_inv_k j
  · exact g.rep.val p
  · exact fun i r => p.high ((g.derivative i).val p r)

lemma chart_reading {j : Slot} {a : Four T.R} {h : ℋ Bool} (k : p.hears j a h) :
    Val p
      (Helix.chart T.can.snd.g T.chart (d4 T.D T.chart) T.boost
        T.lowBase.z (T.P j.1) (d4 T.D (T.P j.1)) (T.n j.1) (T.axis j.1) a
        (T.ping j) (T.engine.lfDeriv j (T.ping j)))
      (Helix.readChart p.k.u.b (p.k.p.eye j.1) (p.row j) p.k.v.b p.k.w.chart h p.x
        (Spectrum.jet p.k.p p.k.u j p.x)) := by
  have g := T.nominal_spectrum j
  apply p.tuned.mp
  apply Helix.chart.polyrel p.tuning 0 0 1
  all_goals try simp only [tuned]
  · exact T.can_metric.val p
  · exact fun i => p.low (T.v_rep.val p i)
  · exact p.chart_pd
  · exact T.boost_rep.val p
  · exact p.tuned_z
  · exact (T.p_rep _).val p
  · exact p.tuned_pd (T.p_rep _)
  · exact p.n_val _
  · exact p.axis_val j
  · exact k
  · exact g.rep.val p
  · exact fun i r => p.high ((g.derivative i).val p r)

lemma rain_val (a) :
    Val p (T.rain a) (p.k.p.L * Complex.I * dBeta a p.k p.x) :=
  ((T.L_rep.val p).mul (T.i_rep.val p)).mul ((T.chirp_rep a).val p)

/-- On the face the label variation doesn't contribute to the phase
adjustment. Thus the engine reset term in dT will match Spectrum. -/
lemma fac {j : Slot} (foot : Ev (dBeta j.1 p.k p.x = 0)) :
    Val p (T.shade j - T.engine.k j * (T.chart ⬝ᵥ T.P j.1))
      (p.k.w.reset + p.tone j *
        (dPhi j.1 p.k p.x - p.k.w.chart.v p.x ⬝ᵥ (p.k.p.eye j.1).cov p.x : ℝ)) := by
  have z : Val p (T.mist j) 0 := by
    unfold mist
    split
    · exact (p.rain_val _).congr (foot.mono fun h => by simp [h])
    · exact .zero
  rw [shade, tint, k_eq, chart, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_comm _ T.L]
  exact (((z.add ((p.k_val j).mul ((T.adjustment_rep _).val p))).add (T.reset_rep.val p)).sub
    ((p.k_val j).mul ((T.v_rep.val p).dot ((T.p_rep _).val p)))).congr
      (.all (by intro; rw [Complex.ofReal_sub]; ring))

lemma T_val {j : Slot} {a : Four T.R} {h : ℋ Bool} (k : p.hears j a h) :
    Val p (T.engine.T j a (fstV (T.engine.amp j)))
      (Spectrum.T p.k.p p.k.u p.k.w j h p.x) := by
  rw [amp_fst]
  exact p.reading (T.nominal_spectrum j) k

variable {q : Engine.Reading T.R} (axes : q.screen = T.axis)
include axes

/-- The sum in the definition of engine dT recovers `pong`, physical variation of
the single amplitude with nominal phase peeled. So by the two Helix
formulas and vanishing at the foot we get the desired variation reading. -/
lemma dT_val (shade : q.reset = T.shade)
    {j : Slot} {a : Four T.R} {h : ℋ Bool} (k : p.hears j a h)
    (foot : Ev (dBeta j.1 p.k p.x = 0)) :
    Val p (T.engine.dT q j a)
      (Spectrum.dT p.k.p p.k.u p.k.v p.k.w j h p.x) := by
  unfold Engine.dT
  dsimp only
  rw [axes, shade, amp_fst, amp_snd, sub_add_cancel]
  exact ((p.reading (T.varied_spectrum j) k).add (p.chart_reading k)).sub
    ((p.fac foot).mul (p.reading (T.nominal_spectrum j) k))

lemma circ {j : Slot} {i : T.R} {h : ℋ Bool}
    (k : Val p i (Helix.imag h)) :
    p.hears j (Helix.circ i (q.screen j.1)) h := by
  rw [axes]
  exact fun r => (p.axis_val j 0 r).add (k.mul (p.axis_val j 1 r))

lemma positive (j : Slot) : p.hears j (T.engine.pos q j) (p.k.p.pos j) := by
  apply p.circ axes
  change Val p (T.current.imag j).fst _
  rw [current_imag]
  exact (T.imag_rep _).val p

lemma negative (j : Slot) : p.hears j (T.engine.neg q j) (!p.k.p.pos j) := by
  apply p.circ axes
  change Val p (-(T.current.imag j).fst) _
  rw [current_imag]
  exact ((T.imag_rep j).val p).neg.congr
    (.all (by intro; cases p.k.p.pos j <;> simp [Helix.imag]))

end Point

/-! ## Traces at one sample

Here we fix one input calculation (a sample) and payload witnessing
`Fits`. These need not move in a plot family. The measured functions
lead, shift are made into algebra elements simply by repeating this
particular sample's fields across the family, then tracing everywhere
to make them globally along-constant.

In comparing spectra it suffices to identify fields at the level of
values throughout World at this sample. Global-in-space rough
estimates plus a good estimate at the observation point then
give corresponding jet estimates along the beam segment.
-/

abbrev ScalarField := X 4 → ℂ

/-- Traced scene quantity realizes this physical field on the
world of one particular sample. -/
structure OnFace (p : T.Point) (a : Bool) (u : T.R) (f : ℋ ScalarField) : Prop where
  trace : T.trace a u = u
  agree (y : ℋ (X 4)) (hy : World y) : Val (p.pt hy) u (f y)

lemma repeat_field_mild (T : Theatre .lit) {f : ℋ ScalarField} {b : ℝ}
    (h : ∀ y : ℋ (X 4), World y → K.Sym T.d b f y) : T.Mild b (fun _ => f) :=
  ⟨fun p => h p.x p.hx, fun _ _ hx => .const (h _ hx).kval.modt⟩

namespace OnFace
variable {p : T.Point} {a : Bool} {u v : T.R} {f g : ℋ ScalarField} {b c : ℝ}

lemma val (h : OnFace p a u f) : Val p u (f p.x) := h.agree p.x p.hx

lemma mul (h : OnFace p a u f) (k : OnFace p a v g) :
    OnFace p a (u*v) (fun y => f y * g y) :=
  ⟨by rw [RingHom.map_mul, h.trace, k.trace], fun y hy => (h.agree y hy).mul (k.agree y hy)⟩

lemma sub (h : OnFace p a u f) (k : OnFace p a v g) :
    OnFace p a (u-v) (fun y => f y - g y) :=
  ⟨by rw [RingHom.map_sub, h.trace, k.trace], fun y hy => (h.agree y hy).sub (k.agree y hy)⟩

lemma of_foot
    (h : ∀ (y : ℋ (X 4)) (hy : World y), Val ((p.pt hy).foot a) u (f y)) :
    OnFace p a (T.trace a u) f :=
  ⟨trace_trace .., fun y hy =>
    ⟨(h y hy).modt, (h y hy).asc.trans (Point.read_trace ..).symm⟩⟩

/-- Lift as a repeated field; then trace in the scene, making
the result along-constant globally. -/
def collect (T : Theatre .lit) (a : Bool) (f : ℋ ScalarField)
    (h : ∀ y : ℋ (X 4), World y → K.Sym T.d b f y) : T.R :=
  T.trace a (T.repeat_field_mild h).take

lemma collect_on_face {h : ∀ y : ℋ (X 4), World y → K.Sym T.d b f y}
    (k : ∀ y : ℋ (X 4), World y → Ev (f ((p.k.p.eye a).foot y) = f y)) :
    OnFace p a (collect T a f h) f :=
  of_foot fun y hy => ((T.repeat_field_mild h).rep.val _).congr (k y hy)

end OnFace

/-- Fixed observation point; the payload assumption here
is global in its sample's world. -/
structure Focus (T : Theatre .lit) extends T.Point where
  t : ℋ Payload
  fits : Fits T.d k.p k.u k.v k.w t

lemma restrict_vec {a : ℝ} {v : ι → T.R} (h : T.W.vec a v) (s : Set T.Point) :
    (cost s).vec a v := fun i => restrict (h i) _

namespace Focus
variable (p : T.Focus) {r : ℝ}

def lead (j : Slot) : ℋ ScalarField := Spectrum.lead p.k.p p.k.w p.t j
def shift (j : Slot) : ℋ ScalarField := Spectrum.shift p.k.p p.k.u p.k.v p.k.w j

abbrev fees := bills (localize p.toPoint)

lemma rough (j) (y : ℋ (X 4)) (hy : World y) :
    Spectrum.Data T.e T.d 4 p.k.p p.k.u p.k.v p.k.w p.t j y :=
  p.lit.spectrum hy p.regular p.fits (p.pt hy).four j

/-- Transfer a spectral estimate on a physical face quantity to the
scene algebra (jet price on the ray segment). -/
lemma pay (h : Bound p.toPoint r) (j : Slot) {c : ℝ → ℝ} {u : T.R} {f : ℋ ScalarField}
    (g : OnFace p.toPoint j.1 u f)
    (estimate : ∀ {b : ℝ} {y : ℋ (X 4)},
      Spectrum.Data T.e T.d b p.k.p p.k.u p.k.v p.k.w p.t j y → K.Sym T.d (c b) f y) :
    (p.fees (some j.1)).pay (c r) u := by
  have fine := estimate (p.lit.spectrum p.hx p.regular p.fits h j)
  have k := p.jet (fun y hy => estimate (p.rough j y hy)) g.agree p.hx
  rintro _ ⟨_, hy, rfl⟩
  exact trace_seg p.toPoint _ g.trace (k.jBd_iff.mpr fine) hy

/-- The sharp input. Shade (includes both phase variation and
scalar reset); screen axes from row frames; lifts of lead and shift. -/
def q : Engine.Reading T.R where
  screen := T.axis
  reset := T.shade
  lead j := OnFace.collect T j.1 (p.lead j) (fun y hy => (p.rough j y hy).lead_cost)
  shift j := OnFace.collect T j.1 (p.shift j) (fun y hy => (p.rough j y hy).shift_cost)

lemma lead_face (j) : OnFace p.toPoint j.1 (p.q.lead j) (p.lead j) := by
  dsimp only [q]
  apply OnFace.collect_on_face
  intro y hy
  apply (((p.eye j.1).foot_foot hy).and ((p.eye j.1).foot_eq hy)).mono
  rintro _ ⟨e1, e2, _⟩
  unfold lead Spectrum.lead M
  rw [e1, e2]

lemma shift_face (j) : OnFace p.toPoint j.1 (p.q.shift j) (p.shift j) := by
  dsimp only [q]
  exact .collect_on_face (fun _ hy => p.lit.shift_foot hy j)

lemma response_face {j : Slot} {a : Four T.R} {h : ℋ Bool}
    (k : ∀ (y : ℋ (X 4)) (hy : World y), (p.pt hy).hears j a h) :
    OnFace p.toPoint j.1 (T.trace j.1 (T.engine.T j a (fstV (T.engine.amp j))))
      (fun y => Spectrum.T p.k.p p.k.u p.k.w j h ((p.k.p.eye j.1).foot y)) ∧
    OnFace p.toPoint j.1 (T.trace j.1 (T.engine.dT p.q j a))
      (fun y => Spectrum.dT p.k.p p.k.u p.k.v p.k.w j h ((p.k.p.eye j.1).foot y)) := by
  constructor
  · exact .of_foot (fun _ hy => ((p.pt hy).foot j.1).T_val (k _ _))
  · exact .of_foot (fun _ hy => ((p.pt hy).foot j.1).dT_val rfl rfl (k _ _)
      (p.lit.channel hy j.1).foot)

/-- Improve the cost of the varied amplitude from the spectral regularity. -/
lemma pong_price (j : Slot) :
    (p.fees (some j.1)).vec 1.05 (T.pong j) := by
  rintro i _ ⟨y, hy, rfl⟩
  have hv := (T.varied_spectrum j).rep i (p.pt hy.1)
  exact hv.jBd_iff.mpr (((p.lit.jet_var hy.1 p.regular p.fits j).apply none).apply i)

lemma clear (h : Bound p.toPoint r) : T.engine.Clear T.e p.fees r p.q := by
  have pos (j : Slot) := p.response_face (h := p.k.p.pos j)
    (fun _ hy => (p.pt hy).positive (q := p.q) rfl j)
  have neg (j : Slot) := p.response_face (h := !p.k.p.pos j)
    (fun _ hy => (p.pt hy).negative (q := p.q) rfl j)
  exact {
    screen := T.screen
    transverse := T.transverse
    null := T.n_null
    reset := T.D_shade
    trace j := (p.shift_face j).trace
    axes j i := restrict_vec (T.axis_pay j i) _
    dP j := restrict_vec (T.dp_pay j) _
    da j := restrict_vec (T.da_pay j) _
    amp j := by
      rw [amp_snd]
      exact ((p.pong_price j).mono (by price)).sub
        ((restrict_vec ((T.ping_pay j).smul (T.shade_pay j)) _).mono (by price))
    lead j := p.pay h j (p.lead_face j) Spectrum.Data.lead_cost
    shift j := p.pay h j (p.shift_face j) Spectrum.Data.shift_cost
    plus j := p.pay h j ((pos j).1.sub (p.lead_face j)) Spectrum.Data.positive
    dPlus j := p.pay h j ((pos j).2.sub ((p.shift_face j).mul (p.lead_face j))) Spectrum.Data.variation
    minus j := p.pay h j (neg j).1 Spectrum.Data.negative
    dMinus j := p.pay h j (neg j).2 Spectrum.Data.negative_var
  }

end Focus

/-! ## Recovering the dust column -/

section
open scoped ER.PolyRel.Tactic
omit [Epoch] [Ladder]

open ER.Raw

lemma column_real (u : Ten ℝ) (n m a b : Four ℝ) :
    columnDust u n m a b = Weather.column u n m a b := by
  have k (x y z : ℝ) : x * y / (2*z) = half * x * y * z⁻¹ := by
    rw [half, map_div₀, RingHom.map_one, map_ofNat]; ring
  have h (x y z : ℝ) : -1 / (x*y*z) = -(x⁻¹ * y⁻¹ * z⁻¹) := by ring
  simp only [columnDust, Weather.column, Ring.inverse_eq_inv, k, h, neg_mul]
  simp only [div_eq_mul_inv]

/-- Relate the physical dust column to the algebraic one,
assuming the latter has unit denominators and we can invert
on such related pairs. Thus just a polynomial transfer. -/
lemma column_transfer {X R : Type} [CommRing R] [Algebra ℚ R] (P : PolyRel X ℝ R)
    {u : Ten R} {n m a b : Four R} {U : X → Ten ℝ} {N M A B : X → Four ℝ}
    (rule : ∀ {f r}, P.rel 0 f r → IsUnit r → P.rel 0 (fun x => inverse (f x)) (inverse r))
    (hu : ∀ i, P.rel 0 (fun x => U x i) (u i))
    (hn : ∀ i, P.rel 0 (fun x => N x i) (n i)) (hm : ∀ i, P.rel 0 (fun x => M x i) (m i))
    (ha : ∀ i, P.rel 0 (fun x => A x i) (a i)) (hb : ∀ i, P.rel 0 (fun x => B x i) (b i))
    (h00 : IsUnit (unpack u 0 0)) (aa : IsUnit (bil u a a)) (bb : IsUnit (bil u b b))
    (am : IsUnit (bil u a m)) (bn : IsUnit (bil u b n)) (i) :
    P.rel 0 (fun x => columnDust (U x) (N x) (M x) (A x) (B x) i)
      (Weather.column u n m a b i) := by
  simp only [column_real, Weather.column, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
  polyrel <;> with_reducible assumption

end

def expected (T : Theatre .lit) :=
  Weather.expected T.engine.everywhere

namespace Point

def column (p : T.Point) : ℋ (Ten ℝ) :=
  columnDust (invTen (p.k.u.b.g p.x))
    ((p.k.p.eye false).cov p.x) ((p.k.p.eye true).cov p.x)
    (p.k.p.freq false p.x) (p.k.p.freq true p.x)

lemma column_val (p : T.Point) :
    ValR p T.expected p.column :=
  column_transfer p.real
    (fun h k => (Val.inv h k).congr (.all (by simp [Ring.inverse_eq_inv])))
    p.u_val ((T.p_rep false).val p) ((T.p_rep true).val p)
    ((T.a_rep _).val p) ((T.a_rep _).val p)
    T.reference.funded.u00 (T.self_unit _).1 (T.self_unit _).1
    (T.across_unit false).1 (T.across_unit true).1

end Point

/-! ## Calibrated estimates -/

namespace Focus
variable (p : T.Focus) {r : ℝ}

def spot : Worth T.R := p.fees none
def intensity := p.q.leadPair false * p.q.leadPair true
def signal := p.q.shiftPair false + p.q.shiftPair true

/-- What we get from sharpness of the engine output on this input. -/
lemma estimates (h : Bound p.toPoint r) (hr : r ≤ 4) :
    p.spot.vec 0 T.nominal ∧
    p.spot.vec (-0.5 * Ep.l) (T.nominal - p.intensity • T.expected) ∧
    p.spot.vec (r - 0.8 * T.e) (T.varied - p.signal • T.nominal) := by
  have report := T.correct.sharp (h.coverage hr).engine (p.clear h)
  exact ⟨report.cost, report.nominal, report.variation⟩

lemma intensity_val :
    Val p.toPoint p.intensity (∏ j, p.lead j p.x) := by
  have pair a := (p.lead_face (a, true)).val.mul (p.lead_face (a, false)).val
  simp only [Fintype.prod_prod_type, Fintype.prod_bool]
  exact ((pair false).mul (pair true)).congr (.all (mul_comm ..))

lemma calibrate_val :
    ValC p.toPoint (p.intensity • T.expected)
      (calibrate p.k.p p.k.u p.k.w p.t p.x) :=
  fun i => (p.intensity_val.mul (p.column_val i)).congr (.all (mul_comm ..))

lemma calibration :
    K.Bd 0 (p.k.p.L^2 • p.k.p.strip p.k.u.force p.x) ∧
    K.Bd (-0.4 * Ep.l) (p.k.p.L^2 • p.k.p.strip p.k.u.force p.x -
      calibrate p.k.p p.k.u p.k.w p.t p.x) := by
  obtain ⟨h, k, _⟩ := p.estimates p.four le_rfl
  exact ⟨p.nominal_val.bd h rfl, ((p.nominal_val.sub p.calibrate_val).bd k rfl).mono (by price)⟩

lemma toll (h : Bound p.toPoint r) (hr : r ≤ 4) :
    p.spot.pay r (p.signal + T.wash) := by
  have cov := h.coverage hr
  have center := cov.engine.ok.localize
  have pair (a) : p.spot.pay r (p.q.shiftPair a) := center _ <|
    ((p.clear h).shift (a, true)).add ((p.clear h).shift (a, false))
  refine ((pair false).add (pair true)).add ?_
  exact .sum _ fun a _ => (((restrict T.L_pay _).mul (restrict T.sized.i _)).mul
    (center _ (cov.chirp a))).mono (by price)

/-- Total shifts plus phase reintroduction is exactly the desired
incoming discrepancy coefficient. -/
lemma incoming_val :
    Val p.toPoint (p.signal + T.wash) (incoming p.k.p p.k.u p.k.v p.k.w p.x) := by
  have twins {u : Bool → T.R} {z : ℋ (Bool → ℂ)} (k : ∀ a, Val p.toPoint (u a) (z a)) :
      Val p.toPoint (∑ a, u a) (∑ a, z a) := by
    simp only [Fintype.sum_bool]
    exact (k _).add (k _)
  rw [signal, add_comm (p.q.shiftPair false), ← Fintype.sum_bool, wash, ← sum_add_distrib]
  unfold incoming
  apply twins
  intro a
  refine (((p.shift_face (_, true)).val.add (p.shift_face (_, false)).val).add
    (p.rain_val _)).congr (.all ?_)
  intro
  simp only [shift, Spectrum.shift, Bool.false_eq_true, ↓reduceIte, sub_add_cancel,
    dBeta, Spectrum.dBeta, smul_dotProduct, smul_eq_mul, Complex.ofReal_mul]
  rw [mul_comm _ Complex.I, mul_assoc]

lemma discrepancy (h : Bound p.toPoint r) :
    let s : ℋ ℂ := incoming p.k.p p.k.u p.k.v p.k.w p.x
    K.Bd r s ∧ K.Bd (r - 0.8*T.e) (p.k.p.L^2 •
      (p.k.p.strip (newForce (T.out p.k)) p.x - s • p.k.p.strip p.k.u.force p.x)) := by
  have k : Bound p.toPoint (min r 4) := min_rec' _ h p.four
  have hr := min_le_right r 4
  refine ⟨(p.incoming_val.bd (p.toll k hr p.toPoint rfl)).mono (min_le_left ..), ?_⟩
  have e := p.varied_val.sub (p.nominal_val.smul p.incoming_val)
  rw [add_smul, add_sub_add_right_eq_sub] at e
  have v := e.bd (p.estimates k hr).2.2 rfl
  refine (v.mono (sub_le_sub (min_le_left ..) le_rfl)).congr (.all ?_)
  intro
  rw [smul_sub, smul_comm (p.k.p.L^2) (incoming ..)]

end Focus

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre
