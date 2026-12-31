module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix.ProfileAmp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardEngine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll.Ring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardRA
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Amplitude residual

See ADS atube. The **raw residual** is an amplitude in the residual
bundle, obtained by expanding the equation to *all* polynomial
orders. We organize it as

* the linearization, including the contribution of the phase
  gradients;
* the derivative of the quadratic kinetic form;
* the forcing by the quadratic current;
* a more regular remainder `eddy`.

This is before past-region subtraction, and still independent
of the choice of phase correction. Here we give its basic
identities and coarse estimates; in particular the algebra
of `Weight` controls the entire remainder, soft and hard.

In the second part we include the phase correction and past-region
subtraction; and reduce to negligible residual tests on amplitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Toll.Tactic DecArith FilterAll RealArith

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

section
open scoped PolyFamily
open Broadcast Function

/-! ## Fiber operations -/

def trim (v : Split) : Split :=
  (v.I, v.U, 0, 0)

def mute (v : Split) : Split :=
  (v.I, v.U, v.b, 0)

def tile (u : Split) (z : Split × Two HP × Current) : Res :=
  linger u z.1 z.2.1 z.2.2

def bridge (u v : Split) : Res :=
  linger u v 0 0 + linger v u 0 0

def flare (u : Split) (l : Two HP) : Res :=
  (0, Fℓ u.I l, Gℓ u.U l, Hℓ u.U l)

def drip (u : Split) (j : Current) : Res :=
  (0, 0, GJ u.I j, HJ u.I j)

def link (a : Pot) (l : Two HP) : Current :=
  (2:ℝ)⁻¹ • pair12 a l

def curl (d : Frm (Two HP)) : Res :=
  (0, 0, 0, d₂ d)

open Rules

@[toll_rule] lemma trim_lin : IsLinearMap ℝ trim := by unfold trim; poly_fam
@[toll_rule] lemma mute_lin : IsLinearMap ℝ mute := by unfold mute; poly_fam
@[toll_rule] lemma tile_bi : IsBilinearMap ℝ tile := bi.linger
@[toll_rule] lemma bridge_bi : IsBilinearMap ℝ bridge := by unfold bridge; poly_fam
@[toll_rule] lemma flare_bi : IsBilinearMap ℝ flare := by unfold flare; poly_fam

abbrev Jets := Frm Tcr × Frm (Frm TAlg) × Frm (Two LorAlg) × Frm (Two HP)

def strikeD (p : Jets) : Res :=
  (p.1, d₁ p.2.1, d₂ p.2.2.1, d₂ p.2.2.2)

@[toll_rule]
lemma strikeD_lin : IsLinearMap ℝ strikeD := by unfold strikeD; poly_fam

lemma dHigh_strike (u : Fld Split) (k : Fld (Two HP)) (x : V 4) :
    dHigh u k x = strikeD (parts (Split.I ∘ u) x, parts (Split.U ∘ u) x,
      parts (Split.b ∘ u) x, parts k x) :=
  rfl

@[toll_rule] lemma drip_bi : IsBilinearMap ℝ drip := by unfold drip; poly_fam
@[toll_rule] lemma link_bi : IsBilinearMap ℝ link := by unfold link; poly_fam
@[toll_rule] lemma curl_lin : IsLinearMap ℝ curl := by unfold curl; poly_fam

/-! ## The raw residual -/

abbrev State := Amp Split
abbrev Force := Amp Res

/-- Sum; named wrapper to help avoid unwanted reductions. -/
def stack {E : Type} [Add E] (x y : E) : E := x+y
local infixl:65 " ⊹ " => stack

section
variable [Load]

def leg : Fld (Frm (V 4)) := Split.e ∘ refSol

def lab (v : State) : Amp (Two HP) :=
  serve kinetic leg (mapA Split.a v)

/-- Residual of the linearization (the background is potential-free
on the slab). Here n has the full phase gradient at each charge. -/
def spine (n : Pitch) (v : State) : Force :=
  mapA strikeD (zip (slope n (mapA Split.I v)) (zip (slope n (mapA Split.U v))
    (zip (slope n (mapA Split.b v)) (slope n (lab v))))) ⊹
  serve bridge refSol (mapA mute v) ⊹ serve flare refSol (lab v)

variable [Setup] [UIdx]

def knot (v : State) : Amp (Two HP) :=
  mix kinetic (mapA Split.e v) (mapA Split.a v)

def rush (v : State) : Amp Current :=
  mix link (mapA Split.a v) (lab v)

def flood (v : State) : Amp Current :=
  mix link (mapA Split.a v) (knot v)

def eddy (v : State) : Force :=
  mix tile (mapA trim v)
    (zip v (zip (lab v ⊹ knot v) (rush v ⊹ flood v))) ⊹
  serve flare refSol (knot v) ⊹ serve drip refSol (flood v)

def gyre (n : Pitch) (v : State) : Force :=
  mapA curl (slope n (knot v)) ⊹ serve drip refSol (rush v) ⊹ eddy v

def raw (n : Pitch) (v : State) : Force :=
  spine n v ⊹ gyre n v

end

/-! ## Field expressions -/

/-- Linearization with zero phase, on a real field. We set the
background potential identically to zero (it already is on the
slab) and use the extended derivatives. -/
def bone [Load] (f : Fld Split) : Fld Res :=
  let l y := kinetic (leg y) (f y).a
  fun x =>
    strikeD (grad (Split.I ∘ f) x, grad (Split.U ∘ f) x,
      grad (Split.b ∘ f) x, grad l x) ⊹
    bridge (refSol x) (mute (f x)) ⊹ flare (refSol x) (l x)

lemma spine_soft [Load] (n : Pitch) (v : State) : (spine n v).1 = bone v.1 :=
  by
    funext x
    simp only [Pi.add_apply, spine, stack, Prod.fst_add, lab, serve, mapA, slope, zip, bone, Function.comp_def]

def eddyAt (u v : Split) : Res :=
  let l := kinetic u.e v.a
  let j := link v.a l
  tile (trim v) (v, l⊹v.ell, j⊹v.J) ⊹ flare u v.ell ⊹ drip u v.J

def gyreAt [Load] (f : Fld Split) (x : V 4) : Res :=
  curl (parts (Split.ell ∘ f) x) ⊹
    drip (refSol x) (link (f x).a (kinetic (leg x) (f x).a)) ⊹
    eddyAt (refSol x) (f x)

/-! ## Splitting the equation -/

lemma tile_add (u v w : Split) (k l : Two HP) (i j : Current) :
    linger u (v+w) (k+l) (i+j) = linger u v k i + linger u w l j :=
  by
  simpa only [Prod.fst_add, Prod.snd_add] using bi.linger.add_right u (v, k, i) (w, l, j)

lemma tile_tail (u : Split) (l : Two HP) (j : Current) :
    linger u 0 l j = flare u l + drip u j := by
  have hi : (0:Split).I = 0 := rfl
  have hu : (0:Split).U = 0 := rfl
  have hb : (0:Split).b = 0 := rfl
  simp [linger, flare, drip, hi, hu, hb, (linearRight bi.tAct _).map_zero,
    (linearRight bi.Fc _).map_zero, (linearRight bi.Fb _).map_zero,
    (linearRight bi.Gb _).map_zero, (linearRight bi.Hb _).map_zero]
  exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)

lemma tile_trim (u v : Split) (k : Two HP) (j : Current) :
    tile (trim u) (v, k, j) = linger u v k j := by
  rw [tile]
  simp only [linger]
  rw [show (trim u).I = u.I from rfl, show (trim u).U = u.U from rfl]

lemma bridge_mute (u v : Split) : bridge u (mute v) = bridge u v := by
  unfold bridge linger
  rw [show (mute v).I = v.I from rfl, show (mute v).U = v.U from rfl,
    show (mute v).b = v.b from rfl]

section
variable {u : Split}

lemma blank_ell (h : u.a = 0) : u.ell = 0 := by
  rw [Split.ell, h]
  exact (linearRight bi.kinetic _).map_zero

lemma blank_J (h : u.a = 0) : u.J = 0 := by
  change link u.a u.ell = 0
  rw [blank_ell h]
  exact (linearRight link_bi _).map_zero

lemma blank_ell₁ (h : u.a = 0) (v : Split) : ell₁ u v = kinetic u.e v.a := by
  rw [ell₁, h, (linearRight bi.kinetic _).map_zero, add_zero]

lemma blank_J₁ (h : u.a = 0) (v : Split) : J₁ u v = 0 := by
  change JC u.e u.a v.a + link u.a (kinetic v.e u.a) = 0
  rw [h, (linearLeft (bi.JC _) _).map_zero, (linearLeft link_bi _).map_zero, add_zero]

lemma blank_J₂ (h : u.a = 0) (v : Split) : J₂ u v = link v.a (kinetic u.e v.a) := by
  rw [J₂, h, (linearLeft (bi.JC _) _).map_zero, add_zero]
  rfl

lemma blank_low₁ (h : u.a = 0) (v : Split) :
    low₁ u v = bridge u (mute v) + flare u (kinetic u.e v.a) := by
  have t := tile_add u v 0 0 (kinetic u.e v.a) 0 0
  rw [add_zero, zero_add, add_zero, tile_tail, (linearRight drip_bi _).map_zero, add_zero] at t
  rw [low₁, blank_ell h, blank_J h, blank_ell₁ h, blank_J₁ h, t, bridge_mute, bridge]
  abel

lemma blank_higher (h : u.a = 0) (v : Split) :
    low₂ u v + low₃ u v + low₄ v =
      drip u (link v.a (kinetic u.e v.a)) + eddyAt u v := by
  simp only [low₂, low₃, low₄, eddyAt, stack]
  rw [blank_ell₁ h, blank_J₁ h, blank_J₂ h, tile_trim, tile_tail u, tile_tail u,
    (linearRight flare_bi u).map_zero]
  have t := tile_add v 0 0 v.ell 0 (link v.a (kinetic u.e v.a)) v.J
  have s := tile_add v v 0 (kinetic u.e v.a) v.ell 0 (link v.a (kinetic u.e v.a)+v.J)
  rw [add_zero, add_zero] at t
  rw [add_zero, zero_add, t] at s
  rw [s]
  abel

end

attribute [irreducible] flare drip link bridge tile

lemma dHigh_curl (k : Fld (Two HP)) (x : V 4) :
    dHigh 0 k x = curl (parts k x) := by
  have h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
      parts (0 : Fld E) x = 0 :=
    funext fun _ => pd_zero
  have i : Split.I ∘ (0 : Fld Split) = 0 := rfl
  have u : Split.U ∘ (0 : Fld Split) = 0 := rfl
  have b : Split.b ∘ (0 : Fld Split) = 0 := rfl
  rw [dHigh, curl, i, u, b, h, h, h, linear.d₁.map_zero, linear.d₂.map_zero]

variable [Setup]

section
variable [UIdx] [Load] {f : Fld Split}

lemma bone_eq (L : Loaded) (hf : Fine f) :
    slab.EqOn (linT refSol f) (bone f) := by
  have e : slab.EqOn (fun y => ell₁ (refSol y) (f y))
      (fun y => kinetic (leg y) (f y).a) :=
    fun _ h => blank_ell₁ (L.low _ h) _
  have k : Fine (fun y => kinetic (leg y) (f y).a) :=
    Fine.bi bi.kinetic (L.refFine.map (L := Split.e) linear.Split.e) (hf.map linear.Split.a)
  intro x hx
  simp only [linT, dHigh_strike, bone, stack, Function.comp_def]
  rw [L.toSpan.start.eq_parts (Fine.bi bi.ell₁ L.refFine hf) k e hx,
    blank_low₁ (L.low x hx), grad_eq k,
    grad_eq (hf.map linear.Split.I), grad_eq (hf.map linear.Split.U), grad_eq (hf.map linear.Split.b),
    add_assoc]
  rfl

lemma shift_T [EngineAPI] (L : Loaded) (hf : Fine f) :
    slab.EqOn (T (refSol + f) - T refSol) (bone f + gyreAt f) := by
  intro x hx
  have h := EngineAPI.T_poly (L.refFine.diff x) (hf.diff x) 1
  simp only [one_smul, one_pow, bone_eq L hf hx, dHigh_curl] at h
  rw [Pi.sub_apply, h, Pi.add_apply, gyreAt, stack, stack, leg, Function.comp_apply,
    add_assoc (curl _), ← blank_higher (L.low x hx)]
  abel

end

omit [Setup] in
lemma Plot.join {E : Type} [AddCommGroup E] [Module ℝ E] {x y : Hy (ℝ → E)}
    (h : Plot x) (i : Plot y) : Plot (fun s => x s ⊹ y s) :=
  h.add i

/-! ## Polynomial dependence -/

section
variable [Pick] {n : Hy (ℝ → Pitch)} {y : Hy (ℝ → State)}

protected lemma Plot.lab (h : Plot y) : Plot (fun s => lab (y s)) :=
  (Plot.const leg).serve bi.kinetic (h.map linear.Split.a)

protected lemma Plot.spine (h : Plot y) (hn : Plot n) :
    Plot (fun s => spine (n s) (y s)) := by
  have i := hn.slope (h.map linear.Split.I)
  have u := hn.slope (h.map linear.Split.U)
  have b := hn.slope (h.map linear.Split.b)
  have k := hn.slope h.lab
  have f := Plot.const refSol
  exact (((i.zip (u.zip (b.zip k))).map strikeD_lin).join
    (f.serve bridge_bi (h.map mute_lin))).join (f.serve flare_bi h.lab)

protected lemma Plot.gyre (h : Plot y) (hn : Plot n) :
    Plot (fun s => gyre (n s) (y s)) := by
  have f := Plot.const refSol
  have a := h.map linear.Split.a
  have k : Plot (fun s => knot (y s)) := (h.map linear.Split.e).mix bi.kinetic a
  have j : Plot (fun s => rush (y s)) := a.mix link_bi h.lab
  have l : Plot (fun s => flood (y s)) := a.mix link_bi k
  have t := (h.map trim_lin).mix tile_bi (h.zip ((h.lab.join k).zip (j.join l)))
  have e := (t.join (f.serve flare_bi k)).join (f.serve drip_bi l)
  exact (((hn.slope k).map curl_lin).join (f.serve drip_bi j)).join e

protected lemma Plot.raw (h : Plot y) (hn : Plot n) :
    Plot (fun s => raw (n s) (y s)) :=
  (h.spine hn).join (h.gyre hn)

end

variable [Ready]

/-! ## Synthesis -/

section
variable [Pick]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Hy Chord}
  {v v' : Hy (Amp E)} {g g' : HF E} {n : Hy Pitch}
  {f : HF Split} {u : Hy State}

omit [Ready] in
lemma Voice.join (h : Voice c v g) (i : Voice c v' g') :
    Voice c (v ⊹ v') (fun x => g x ⊹ g' x) :=
  h.add i

structure Sounds (c : Hy Chord) (n : Hy Pitch) : Prop where
  tune : Tune c
  tone : Ev (n = Tube.tone c)

lemma Voice.rise [FiniteDimensional ℝ E] (h : Voice c v g) (m : Sounds c n) :
    Voice c (slope n v) (grad g) :=
  (h.slope m.tone m.tune.clear).congr (.of_forall rfl)
    ((h.fine m.tune.clear).mono fun h => (grad_eq h).symm)

lemma ref_fine : Ev (Fine refSol) := loaded.mono fun L => L.refFine

protected lemma Voice.lab (h : Voice c u f) :
    Voice c (lab u) (fun x => kinetic (leg x) (f x).a) :=
  (h.map linear.Split.a).serve bi.kinetic (f := leg)
    (ref_fine.mono fun i => i.map (L := Split.e) linear.Split.e)

omit [Ready] in
protected lemma Voice.knot (h : Voice c u f) : Voice c (knot u) (Split.ell ∘ f) :=
  (h.map linear.Split.e).mix bi.kinetic (h.map linear.Split.a)

protected lemma Voice.spine (h : Voice c u f) (m : Sounds c n) :
    Voice c (spine n u) (bone f) := by
  have i := (h.map linear.Split.I).rise m
  have u := (h.map linear.Split.U).rise m
  have b := (h.map linear.Split.b).rise m
  have d := (i.zip (u.zip (b.zip (h.lab.rise m)))).map strikeD_lin
  exact (d.join ((h.map mute_lin).serve bridge_bi ref_fine)).join (h.lab.serve flare_bi ref_fine)

protected lemma Voice.gyre (h : Voice c u f) (m : Sounds c n) :
    Voice c (gyre n u) (gyreAt f) := by
  have a := h.map linear.Split.a
  have j := a.mix link_bi h.lab
  have l : Voice c (flood u) (Split.J ∘ f) :=
    (a.mix link_bi h.knot).congr (.of_forall rfl)
      (.of_forall (by intro _; unfold link; rfl))
  have t := (h.map trim_lin).mix tile_bi (h.zip ((h.lab.join h.knot).zip (j.join l)))
  have e := (t.join (h.knot.serve flare_bi ref_fine)).join (l.serve drip_bi ref_fine)
  exact (((h.knot.slope m.tone m.tune.clear).map curl_lin).join (j.serve drip_bi ref_fine)).join e

protected lemma Voice.raw (h : Voice c u f) (m : Sounds c n) :
    Voice c (raw n u) (bone f + gyreAt f) := by
  unfold raw stack
  exact (h.spine m).add (h.gyre m)

lemma Voice.raw_eq [EngineAPI] (h : Voice c u f) (m : Sounds c n) :
    Ev (slab.EqOn (T (refSol + f) - T refSol)
      ((raw n u).1 + perform c (raw n u).2)) :=
  filter_all _ => (¡(h.raw m).sing).symm ▸ shift_T ¡loaded ¡(h.fine m.tune.clear)

end

/-! ## Agreement -/

section
variable [Pick]
variable {E : Type} [NormedAddCommGroup E] {v v' z z' : Hy (Amp E)}
  {c c' : Hy Chord} {n n' : Hy Pitch} {f f' : HF Split} {x x' : Hy State}

section
omit [Ready]

lemma MatchPast.join (h : MatchPast v v') (i : MatchPast z z') :
    MatchPast (v ⊹ z) (v' ⊹ z') :=
  h.add i

omit [NormedAddCommGroup E] in
private lemma MatchPast.atRef {F : Type} {B : Split → E → F} (h : MatchPast v v') :
    MatchPast (serve B refSol v) (serve B refSol v') :=
  h.serve (filter_all _ => fun _ _ => rfl)

protected lemma MatchPast.lab (h : MatchPast x x') : MatchPast (lab x) (lab x') :=
  (h.map (L := Split.a)).serve (f := leg) (f' := leg)
    (filter_all _ => fun _ _ => rfl)

protected lemma MatchPast.knot (h : MatchPast x x') : MatchPast (knot x) (knot x') :=
  (h.map (L := Split.e)).mix (B := kinetic) (h.map (L := Split.a))

end

variable (h : MatchPast x x') (g : Ev (∀ k, past.EqOn (n k) (n' k)))
  (l : Voice c x f) (l' : Voice c' x' f')
include h g l l'

protected lemma MatchPast.spine : MatchPast (spine n x) (spine n' x') := by
  have i := h.map.slope g (l.map linear.Split.I) (l'.map linear.Split.I)
  have u := h.map.slope g (l.map linear.Split.U) (l'.map linear.Split.U)
  have b := h.map.slope g (l.map linear.Split.b) (l'.map linear.Split.b)
  have d := (i.zip (u.zip (b.zip (h.lab.slope g l.lab l'.lab)))).map (L := strikeD)
  exact (d.join ((h.map (L := mute)).atRef (B := bridge))).join (h.lab.atRef (B := flare))

protected lemma MatchPast.gyre : MatchPast (gyre n x) (gyre n' x') := by
  have a := h.map (L := Split.a)
  have j := a.mix (B := link) h.lab
  have k := a.mix (B := link) h.knot
  have t := (h.map (L := trim)).mix (B := tile) (h.zip ((h.lab.join h.knot).zip (j.join k)))
  have e := (t.join (h.knot.atRef (B := flare))).join (k.atRef (B := drip))
  exact (((h.knot.slope g l.knot l'.knot).map (L := curl)).join (j.atRef (B := drip))).join e

protected lemma MatchPast.raw : MatchPast (raw n x) (raw n' x') :=
  (h.spine g l l').join (h.gyre g l l')

end

/-! ## Parameter families -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Ready] in
lemma Flock.join {p p' : Hy (Par → Amp E)} (h : Flock p) (i : Flock p') :
    Flock (fun x => p x ⊹ p' x) :=
  h.add i

lemma ref_family : Ev (Family (fun x => letI := data x; refSol)) := rack.mono fun r => r.refFamily

variable {n : Hy (Par → Pitch)} {p : Hy (Par → State)} (h : Flock p)
include h

protected lemma Flock.lab : Flock (fun x => letI := data x; lab (p x)) :=
  (h.map linear.Split.a).serve bi.kinetic (n := fun x => letI := data x; leg)
    (ref_family.mono fun f => f.map (L := Split.e) linear.Split.e)

variable (g : Ev (∀ k, Family (fun x => n x k)))
include g

protected lemma Flock.spine : Flock (fun x => letI := data x; spine (n x) (p x)) := by
  have i := (h.map linear.Split.I).slope g
  have u := (h.map linear.Split.U).slope g
  have b := (h.map linear.Split.b).slope g
  have d := (i.zip (u.zip (b.zip (h.lab.slope g)))).map strikeD_lin
  exact (d.join ((h.map mute_lin).serve bridge_bi ref_family)).join (h.lab.serve flare_bi ref_family)

protected lemma Flock.gyre : Flock (fun x => letI := data x; gyre (n x) (p x)) := by
  have a := h.map linear.Split.a
  have k := (h.map linear.Split.e).mix bi.kinetic a
  have j := a.mix link_bi h.lab
  have l := a.mix link_bi k
  have t := (h.map trim_lin).mix tile_bi (h.zip ((h.lab.join k).zip (j.join l)))
  have e := (t.join (k.serve flare_bi ref_family)).join (l.serve drip_bi ref_family)
  exact (((k.slope g).map curl_lin).join (j.serve drip_bi ref_family)).join e

protected lemma Flock.raw : Flock (fun x => letI := data x; raw (n x) (p x)) :=
  (h.spine g).join (h.gyre g)

end

/-! ## Estimates

Start on a somewhat loose table, leaving room for strict improvements
in most entries. We get, in particular:

* `knot` (the quadratic kinetic form) has weight (1, 1.9), i.e.
  soft Fog of depth 1 and strength **2.9**, hard Specks of strength 1.9.
* The same for `eddy` (nonlinear lower-order terms less the forcing
  from the quadratic current); this uses that the *first* argument
  of `linger` doesn't reach into the fastest slots.
* The quadratic current itself has weight (2, 0).
* The whole residual has weight (0, −2), despite the phase gradients.
-/

variable [Pick]

abbrev Loose (u : Hy State) := Table 1.99 1.93 0 u.1 u.2

lemma refSpot : Spot slab q 0 refSol := spotRef.rate q0

lemma legSpot : Spot slab q 0 leg := refSpot.map (L := Split.e) linear.Split.e

lemma Weight.join {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ} {d : ℕ}
    {x y : Hy (Amp E)} (h : Weight d v x) (i : Weight d v y) : Weight d v (x ⊹ y) :=
  h.add i

namespace Loose

variable {x : Hy State}

lemma weight (h : Loose x) : Weight 1 0 x :=
  ⟨(h.soft.all (q₀_pos.le.trans q0)).mono (by push_cast; darith) (by push_cast; darith),
    h.chime (by darith) le_rfl⟩

lemma trim_weight (h : Loose x) : Weight 0 1.9 (mapA trim x) := by
  have hf := h.soft.iFog.pair (h.soft.uFog.pair (Fog.pair (E := Two LorAlg) (F := Pot)
    .zero .zero))
  have hk := h.chimeI.pair (h.chimeU.pair (Chime.pair (E := Two LorAlg) (F := Pot)
    .zero .zero))
  exact ⟨hf.mono (by push_cast; darith) (by push_cast; darith), hk.mono (by darith)⟩

lemma e_weight (h : Loose x) : Weight 0 1.9 (mapA Split.e x) :=
  h.trim_weight.map (u := mapA trim x) linear.Split.e

lemma lab_weight (h : Loose x) : Weight 1 0 (lab x) :=
  (h.weight.map linear.Split.a).serve_const bi.kinetic legSpot

lemma knot_weight (h : Loose x) : Weight 1 1.9 (knot x) :=
  (h.e_weight.mix bi.kinetic (h.weight.map linear.Split.a)).mono (by darith)

lemma rush_weight (h : Loose x) : Weight 2 0 (rush x) :=
  ((h.weight.map linear.Split.a).mix link_bi h.lab_weight).mono (by darith)

lemma flood_weight (h : Loose x) : Weight 2 1.9 (flood x) :=
  ((h.weight.map linear.Split.a).mix link_bi h.knot_weight).mono (by darith)

lemma eddy_weight (h : Loose x) : Weight 1 1.9 (eddy x) := by
  have p : (0:ℝ) ≤ 1.9 := by darith
  have l := h.lab_weight.join (h.knot_weight.mono p)
  have j := (h.rush_weight.join (h.flood_weight.mono p)).shallow
  have t := (h.trim_weight.mix tile_bi (h.weight.zip (l.zip j))).mono
    (show 1.9 ≤ _ by darith)
  exact (t.join (h.knot_weight.serve_const flare_bi refSpot)).join
    (h.flood_weight.shallow.serve_const drip_bi refSpot)

lemma envelope (h : Loose x) : Envelope 0 x.1 x.2 :=
  h.weight.shallow.envelope h.toFair

variable {n : Hy Pitch} {c : Hy Chord}

lemma voice (h : Loose x) (c : Hy Chord) : Voice c x (x.1 + perform c x.2) :=
  ⟨h.envelope.soft.fine, h.toFair, .of_forall rfl⟩

private lemma cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : Hy (Amp E)} {g : HF E} (m : Sounds c n) (h : Voice c y g) (i : Weight 1 0 y) :
    Weight 0 (-2) (slope n y) :=
  (i.shallow.slope m.tone m.tune h.hard).mono (by darith)

lemma spine_weight (h : Loose x) (m : Sounds c n) : Weight 0 (-2) (spine n x) := by
  have y := h.voice c
  have i := cost m (y.map linear.Split.I) (h.weight.map linear.Split.I)
  have u := cost m (y.map linear.Split.U) (h.weight.map linear.Split.U)
  have b := cost m (y.map linear.Split.b) (h.weight.map linear.Split.b)
  have d := (i.zip (u.zip (b.zip (cost m y.lab h.lab_weight)))).map strikeD_lin
  have p : (-2:ℝ) ≤ 0 := by darith
  exact (d.join ((h.weight.shallow.mono p).map mute_lin |>.serve_const bridge_bi refSpot)).join
    ((h.lab_weight.shallow.mono p).serve_const flare_bi refSpot)

lemma gyre_weight (h : Loose x) (m : Sounds c n) : Weight 0 (-2) (gyre n x) := by
  have d := (cost m (h.voice c).knot (h.knot_weight.mono (by darith))).map curl_lin
  have p := h.rush_weight.shallow.shallow.serve_const drip_bi refSpot
  exact (d.join (p.mono (by darith))).join (h.eddy_weight.shallow.mono (by darith))

lemma raw_weight (h : Loose x) (m : Sounds c n) : Weight 0 (-2) (raw n x) :=
  (h.spine_weight m).join (h.gyre_weight m)

lemma raw_envelope (h : Loose x) (m : Sounds c n) :
    Envelope (-2) (raw n x).1 (raw n x).2 :=
  (h.raw_weight m).envelope ((h.voice c).raw m).hard

end Loose

/-! ## Finer soft-part estimates -/

section
omit [Setup] [Ready] [Pick]

lemma bone_add [Load] (f g : Fld Split) : bone (f+g) = bone f + bone g := by
  have k : (fun y => kinetic (leg y) ((f+g) y).a) =
      (fun y => kinetic (leg y) (f y).a) + (fun y => kinetic (leg y) (g y).a) :=
    funext fun _ => bi.kinetic.add_right ..
  have i : Split.I ∘ (f+g) = Split.I ∘ f + Split.I ∘ g := rfl
  have u : Split.U ∘ (f+g) = Split.U ∘ f + Split.U ∘ g := rfl
  have b : Split.b ∘ (f+g) = Split.b ∘ f + Split.b ∘ g := rfl
  have z (p q r s p' q' r' s') :
      strikeD (p+p', q+q', r+r', s+s') =
      strikeD (p, q, r, s)+strikeD (p', q', r', s') :=
    strikeD_lin.map_add (p, q, r, s) (p', q', r', s')

  funext x
  rw [bone, k, i, u, b]
  simp only [bone, stack, grad_lin.map_add, Pi.add_apply, mute_lin.map_add, z,
    bridge_bi.add_right, flare_bi.add_right]
  abel

lemma bone_sub [Load] (f g : Fld Split) : bone (f-g) = bone f - bone g :=
  eq_sub_iff_add_eq.mpr (by rw [← bone_add, sub_add_cancel])

end

omit [Setup] [Ready] [Pick] in
lemma qpos : 0 ≤ q := q₀_pos.le.trans q0

lemma weakSource {v c : ℝ} {g : HF Res} (h : Fog q 1 v c g) :
    FogSource q v c g :=
  ⟨h.map linear.Res.E, h.map linear.Res.F,
    (h.raiseDepth qpos (by decide)).map linear.Res.G,
    (h.raiseDepth qpos (by decide)).map linear.Res.H⟩

lemma strikeSource {v c : ℝ} {f : HF (Frm Tcr)} {g : HF (Frm (Frm TAlg))}
    {x : HF (Frm (Two LorAlg))} {y : HF (Frm (Two HP))}
    (hf : Fog q 1 v c f) (hg : Fog q 1 v c g) (hx : Fog q 2 v c x) (hy : Fog q 2 v c y) :
    FogSource q v c (fun z => strikeD (f z, g z, x z, y z)) :=
  ⟨hf, hg.map (L := d₁) linear.d₁, hx.map (L := d₂) linear.d₂, hy.map (L := d₂) linear.d₂⟩

variable {r t : ℝ}

lemma bone_source {f : HF Split} (h : FogVector q r t f) :
    FogSource q r (t-q) (bone f) := by
  have k : Fog q 1 r t (fun x => kinetic (leg x) (f x).a) := by
    simpa only [add_zero, comp_apply] using h.aFog.bi_spot (reverse_bi bi.kinetic) legSpot q0
  have p := strikeSource (grad_fog h.iFog) (grad_fog h.uFog) (grad_fog h.bFog) (grad_fog k)
  have u := (h.all qpos).map mute_lin
  have b := u.bi_spot (reverse_bi bridge_bi) refSpot q0
  have l := k.bi_spot (reverse_bi flare_bi) refSpot q0
  have d : t - q ≤ t+0 := by rarith [qpos]
  exact (p.add (weakSource (b.mono (le_add_of_nonneg_right le_rfl) d))).add
    (weakSource (l.mono (le_add_of_nonneg_right le_rfl) d))

omit [Ready] in
lemma weakVector {f : HF Split} (h : Spot slab q t f) : FogVector q r t f :=
  ⟨(h.map linear.Split.I).fog, (h.map linear.Split.U).fog,
   (h.map linear.Split.b).fog, (h.map linear.Split.a).fog⟩

lemma bone_ghost {f : HF Split} (h : Ghost (Spot slab 1) f) :
    Ghost (Spot slab 1) (bone f) :=
  fun v =>
    let a := weakVector (r := v+2) (h.rate q (v+q))
    ((bone_source a).all qpos).spot q0 q1 (by push_cast; darith) (by darith)

/-! Tapering -/

section
omit [Setup] [Ready] [Pick]

def Taper (t : ℝ) {E : Type} [Zero E] (f : Fld E) : Prop :=
  ∀ x, t ≤ x 0 → f x = 0

open Set

protected lemma Taper.grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fld E} (h : Taper t f) (hf : Fine f) :
    Taper t (grad f) := by
  rw [grad_eq hf]
  intro x hx
  funext i
  let e : V 4 := Pi.single i 1
  have curve : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have der : HasDerivAt (fun s : ℝ => f (x+s•e)) (pd i f x) 0 := by
    simpa [pd] using! (((hf.diff (x+(0:ℝ)•e)).hasFDerivAt).comp_hasDerivAt (0:ℝ) curve)

  have e0 : 0 ≤ e 0 := by simp [e, Pi.single_apply]; split <;> simp
  have d : HasDerivWithinAt (fun s : ℝ => f (x+s•e)) 0 (Ici 0) 0 :=
    (hasDerivAt_const _ (0:E)).hasDerivWithinAt.congr
      (fun s hs => h _ (hx.trans (le_add_of_nonneg_right (mul_nonneg hs e0))))
      (by simp [h _ hx])
  have u := uniqueDiffOn_Ici 0 0 (by simp)
  exact (der.hasDerivWithinAt.derivWithin u).symm.trans (d.derivWithin u)

protected lemma Taper.bone [Load] (L : Fine refSol) {f : Fld Split}
    (h : Taper t f) (hf : Fine f) :
    Taper t (bone f) := by
  have k : Fine (fun y => kinetic (leg y) (f y).a) :=
    Fine.bi bi.kinetic (L.map (L := Split.e) linear.Split.e) (hf.map linear.Split.a)
  have hk : Taper t (fun y => kinetic (leg y) (f y).a) := by
    intro x hx
    beta_reduce
    rw [h x hx, linear.Split.a.map_zero, (linearRight bi.kinetic _).map_zero]
  intro x hx
  have g {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {D : Split → E} (d : IsLinearMap ℝ D) :
      grad (D ∘ f) x = 0 :=
    Taper.grad (f := D ∘ f) (fun y hy => by rw [comp_apply, h y hy, d.map_zero])
      (hf.map (L := D) d) x hx
  simp only [Parametrix.bone, stack]
  rw [g linear.Split.I, g linear.Split.U, g linear.Split.b, hk.grad k x hx,
    (show kinetic (leg x) (f x).a = 0 from hk x hx), h x hx,
    mute_lin.map_zero, (linearRight bridge_bi _).map_zero, (linearRight flare_bi _).map_zero,
    add_zero, add_zero]
  exact strikeD_lin.map_zero

end

end

/-!
# Corrected phases and the residual map

To account for a slowly moving principal speed, we integrate its
soft correction *on the central ray*. We need this particular
choice to keep the phase slow even through high transverse
derivatives. Here we establish basic properties: polynomial
dependence of the pitch, the exact ray identity, bounds on the
phase correction, agreement in the past, parameter dependence.

We then define our final residual map `err`, including the past
subtraction, and the field candidate `dressed`, agreeing exactly with
history in the past. We prove a synthesis identity up to negligible
errors and, via separation (SepAPI), that on all hard modes the
subtraction is negligible.

Thus, for our parametrix, it suffices to build a family of states
satisfying certain residual tests and refined estimates (see
`Box.pad`, using RA).
-/

open SmoothBranching.Extensions
open Broadcast Function

/-! ## An antiderivative in chart coordinates -/

private def intSpace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := Continuous.add
  smul_mem' a _ h := Continuous.const_smul h a

private lemma intEx (a b : ℝ) : ∃ g : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ f, Continuous f →
    g f = ∫ t in a..b, f t := by
  let l : intSpace →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t in a..b, f.val t
      map_add' := fun f g =>
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable f.property ..)
          (Continuous.intervalIntegrable g.property ..)
      map_smul' := fun a f => intervalIntegral.integral_smul a f.val }
  obtain ⟨g, hg⟩ := l.exists_extend
  exact ⟨g, fun f h => DFunLike.congr_fun hg ⟨f, h⟩⟩

def slide (x : V 4) (t : ℝ) : V 4 := tx t (sp x)

@[no_expose] def prim (a : ℝ) (f : Fld ℝ) (x : V 4) : ℝ :=
  (intEx a (x 0)).choose (f ∘ slide x)

lemma prim_lin (a : ℝ) : IsLinearMap ℝ (prim a) :=
  ⟨fun f g => funext fun x => (intEx _ _).choose.map_add (f ∘ slide x) (g ∘ slide x),
   fun b f => funext fun x => (intEx _ _).choose.map_smul b (f ∘ slide x)⟩

lemma slide_self (x : V 4) : slide x (x 0) = x := tx_sp x

lemma slide_diff (x : V 4) (t : ℝ) : HasDerivAt (slide x) (Pi.single 0 1) t :=
  ((hasDerivAt_id' t).tx (hasDerivAt_const t (sp x))).congr_deriv
    (by funext i; fin_cases i <;> rfl)

lemma diff_down {f : Fld ℝ} {x : V 4} {t : ℝ} (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (f ∘ slide x) (pd 0 f (slide x t)) t :=
  (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ (slide_diff x t)

lemma slide_cont (x : V 4) : Continuous (slide x) := continuous_id.tx continuous_const

lemma slide_cd : ContDiff ℝ ∞ (fun z : V 4 × ℝ => slide z.1 z.2) :=
  contDiff_snd.tx contDiff_fst.sp

section
variable {f : Fld ℝ} (a : ℝ)

private lemma prim_eq (hf : Continuous f) :
    prim a f = fun x => ∫ t in a..x 0, f (slide x t) :=
  funext fun x => (intEx a (x 0)).choose_spec _ (hf.comp (slide_cont x))

lemma prim_cd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (prim a f) := by
  rw [prim_eq a hf.continuous]
  exact contDiff_iff_contDiffAt.mpr fun _ =>
    ContDiffAt.integral contDiffAt_const (contDiff_apply ℝ ℝ 0).contDiffAt
      (fun _ _ => (hf.comp slide_cd).contDiffAt) (by decide)

lemma prim_cts [Setup] {f : Par → Fld ℝ} (hf : Cts f) :
    Cts (fun p => prim a (f p)) := by
  rw [funext fun p => prim_eq a (hf.cd p).continuous]
  exact fun p x =>
    TendsCAt.integral contDiffAt_const.tendsCAt (contDiff_apply ℝ ℝ 0).contDiffAt.tendsCAt
      (fun _ _ => slide_cd.contDiffAt.tendsCAt.andThen (hf p _)) (by decide)

lemma prim_pd (hf : ContDiff ℝ ∞ f) : pd 0 (prim a f) = f := by
  funext x
  have h := diff_down (x := x) (t := x 0) (prim_cd a hf)
  rw [slide_self] at h
  apply h.unique
  have c := hf.continuous.comp (slide_cont x)
  simpa only [prim_eq a hf.continuous, comp_def, slide, tx_zero, sp_tx, tx_sp] using
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable a (x 0))
      (c.stronglyMeasurableAtFilter ..) c.continuousAt

lemma prim_per (hf : RayPer f) : RayPer (prim a f) := by
  intro x k
  simp only [prim, Pi.add_apply, deckTime, add_zero]
  congr 1
  funext t
  rw [comp_apply, comp_apply, ← hf (slide x t) k]
  rw [← tx_sp (deck k)]
  simp only [slide, sp_add, sp_tx, deckTime, ← tx_add, add_zero]

end

variable [Setup]

section
variable [UIdx] {f : Fld ℝ} (hf : ContDiff ℝ ∞ f) (h : (slabTo mark).EqOn f 0)
include hf h

lemma prim_mark : (slabTo mark).EqOn (prim firstTime f) 0 := by
  rw [prim_eq _ hf.continuous]
  intro x hx
  beta_reduce
  rw [intervalIntegral.integral_congr (f := fun t => f (slide x t)) (g := fun _ => (0:ℝ)) ?_,
    intervalIntegral.integral_zero, Pi.zero_apply]
  rw [Set.uIcc_of_le hx.1]
  exact fun _ ht => h ⟨ht.1, ht.2.trans hx.2⟩

lemma prim_bound (L : Span) (l : Word) (x : V 4) (hx : x ∈ slab) :
    ∃ y ∈ slab, ‖pds l (prim firstTime f) x‖ ≤ ‖pds l f y‖ := by
  have cg := prim_cd firstTime hf
  have d : ∀ t, HasDerivAt ((pds l (prim firstTime f)) ∘ slide x)
      (pds l f (slide x t)) t :=
    fun t => (diff_down (cg.pds l
      (by exact_mod_cast (le_top : (⊤:ℕ∞)+l.length ≤ ⊤)))).congr_deriv
      (by rw [← pds_pd_comm (cg.contDiffAt.of_le
                  (by exact_mod_cast (le_top : (l.length:ℕ∞)+1 ≤ ⊤))),
              prim_pd _ hf])
  have start : slide x firstTime ∈ slabTo mark := ⟨le_rfl, first_mark.le⟩
  have z := (prim_mark hf h).pdsWithin l start
  rw [pdsWithin_eq_pds (start_mark L).unique start (cg.contDiffAt.of_le
      (by exact_mod_cast (le_top : (l.length:ℕ∞) ≤ ⊤))),
    pdsWithin_eq_pds (start_mark L).unique start Fine.zero.low, pds_zero] at z

  rcases hx.1.eq_or_lt with e | e
  · rw [e, slide_self] at z  -- e also rewrites firstTime in prim!
    exact ⟨x, hx, by rw [e, z, norm_zero]; exact norm_nonneg _⟩
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ e
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  rw [comp_apply, comp_apply, slide_self, z, sub_zero, eq_div_iff (sub_pos.mpr e).ne'] at he
  refine ⟨slide x t, ⟨ht.1.le, ht.2.le.trans hx.2⟩, ?_⟩
  rw [← he, norm_mul, Real.norm_of_nonneg (sub_pos.mpr e).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    have hx' : x 0 ≤ 0.25 := hx.2
    darith [hx', L.after])

end

def Silver (f : HF ℝ) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ slab) → TiltAt loss (w ^ (1.93:ℝ)) (fun _ => w ^ (-q)) f x

lemma prim_silver [Ready] {f : HF ℝ} (hf : Ev (ContDiff ℝ ∞ f))
    (h : Ev ((slabTo mark).EqOn f 0)) (s : Silver f) :
    Silver (prim firstTime f) := by
  intro x hx
  refine ⟨(s x hx).nz, fun k => ?_, fun l => ?_⟩
  · exact hf.mono fun hf => (prim_cd _ hf).contDiffAt.of_le
      (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))
  · obtain ⟨y, hy⟩ := ev_exists.mp (filter_all _ => prim_bound ¡hf ¡h ¡span l x ¡hx)
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (ev_and.mp hy).2) ((s y (ev_and.mp hy).1).bound l)

/-! ## Pitch of a state -/

section
variable [Load]

/-- Optical speed due to a field. -/
def drift (s : Bool) (f : Fld Split) : Fld ℝ :=
  fun x => Lines.speed s x (f x).e

def heart (s : Bool) (f : Fld Split) : Fld ℝ :=
  drift s f ∘ chart s ∘ middleRay

variable [UIdx]

def tonearm (f : Fld Split) : Chord :=
  fun s => prim firstTime (heart s f)

def chord (v : State) : Chord :=
  tonearm (v.1 - base)

def tongues (c : Chord) (k : Charge) : Fld (V 4) :=
  ∑ s, (winding s (k s) : ℝ) • grad (viaCollar s (c s))

def pitch (v : State) : Pitch :=
  fun k => (w^2)⁻¹ • moment k + tongues (chord v) k

def seed : State := (base, tones)

end

open Rules

section
variable [Load]

lemma drift_lin (s : Bool) : IsLinearMap ℝ (drift s) :=
  ⟨fun _ _ => funext fun x => by simp [drift, linear.Split.e.map_add],
   fun _ _ => funext fun x => by simp [drift, linear.Split.e.map_smul]⟩

lemma heart_lin (s : Bool) : IsLinearMap ℝ (heart s) := by
  constructor
  · intro f g; rw [heart, (drift_lin s).map_add]; rfl
  · intro a f; rw [heart, (drift_lin s).map_smul]; rfl

lemma collar_lin (s : Bool) : IsLinearMap ℝ (viaCollar (E := ℝ) s) := by
  constructor
  · intro f g; funext x; simp only [viaCollar, viaRay, Pi.add_apply]; split <;> simp [mul_add]
  · intro a f; funext x; simp only [viaCollar, viaRay, Pi.smul_apply]; split <;> simp [mul_left_comm]

variable [UIdx]

lemma tonearm_lin : IsLinearMap ℝ tonearm :=
  ⟨fun _ _ => funext fun s => by simp [tonearm, (heart_lin s).map_add, (prim_lin _).map_add],
   fun _ _ => funext fun s => by simp [tonearm, (heart_lin s).map_smul, (prim_lin _).map_smul]⟩

lemma tongues_lin : IsLinearMap ℝ tongues := by
  constructor
  · intro c d; funext k
    simp only [tongues, Pi.add_apply, (collar_lin _).map_add, grad_lin.map_add, smul_add, Finset.sum_add_distrib]
  · intro a c; funext k
    simp only [tongues, Pi.smul_apply, (collar_lin _).map_smul, grad_lin.map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma chord_seed : chord seed = 0 := by
  simp only [chord, seed, sub_self, tonearm_lin.map_zero]

end

protected lemma Plot.pitch [Pick] {x : Hy (ℝ → State)} (h : Plot x) :
    Plot (fun t => pitch (x t)) :=
  (Plot.const (fun k => (w^2)⁻¹ • moment k)).add
    (((h.fst.sub (Plot.const base)).linear (.of_forall tonearm_lin)).linear (.of_forall tongues_lin))

omit [Setup] in
lemma deck_middle (z : V 4) (k : ℤ) :
    middleRay (z + deck k) = middleRay z + deck k := by
  funext i; fin_cases i <;> simp [middleRay, deck] <;> rfl

omit [Setup] in
lemma middle_cd : ContDiff ℝ ∞ middleRay :=
  (contDiff_apply ℝ ℝ 0).tx ((contDiff_apply ℝ ℝ 1).tx contDiff_const)

section
omit [Setup]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def run (L : E →L[ℝ] F) (x : E) : F := L x

@[toll_rule]
lemma run_bi : IsBilinearMap ℝ (run (E := E) (F := F)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun L _ _ => L.map_add .., fun _ L _ => L.map_smul ..⟩

end

section
variable [UIdx] [Load] {c : Chord}

lemma tonearm_per (L : Loaded) (s : Bool) (f : Fld Split) :
    RayPer (tonearm f s) := by
  refine prim_per _ fun z k => ?_
  simp only [heart, comp_apply, deck_middle, L.chart_per s _ _]

lemma tongues_eq (L : Loaded) (h : ClearChord c) : tongues c = kick c := by
  funext k
  exact Finset.sum_congr rfl fun s _ =>
    congrArg _ (grad_eq (L.collar_fine s (h.deck s) (fun _ _ => (h.cd s).contDiffAt)))

lemma pitch_eq (L : Loaded) (x : State) (h : ClearChord (chord x)) :
    pitch x = tone (chord x) := by
  funext k; simp only [pitch, tone, tongues_eq L h]

end

/-! ## Parameter dependence -/

section
variable [Ready] [SymAPI] {u : Hy (Par → State)} (h : Flock u)
include h

lemma Flock.chorus : Ev (Chorus (fun p => letI := data p; chord (u p))) := by
  have g : Ev (∀ s, Family (vary (Lines.speed s))) :=
    Filter.eventually_all.mpr fun s => (SymAPI.speed s).family
  filter_upwards [g, rack, h.soft] with i hs R hx
  have d (s) := Family.bi run_bi (hs s) ((hx.sub R.base_family).map linear.Split.e)
  have ct (s) := prim_cts firstTime ((d s).cts.comp ((R.chartCts s).comp (.fixed middle_cd)))
  constructor
  · intro p
    let := data p
    exact ⟨fun s => (ct s).cd p, fun s => tonearm_per (R.loaded p) s _⟩
  · exact ct

protected lemma Flock.pitch :
    Ev (∀ k, Family (fun p => letI := data p; pitch (u p) k)) := by
  filter_upwards [rack, h.chorus] with i R c
  have e (k) (p) :
      (letI := data p; Parametrix.pitch (u p) k) = (letI := data p; tone (chord (u p)) k) :=
    letI := data p
    congrFun (pitch_eq (R.loaded p) _ (c.clear p)) k
  exact fun k => (funext (e k)).symm ▸ R.tone_family c k

end

/-! ## The iteration ball -/

structure Box [Pick] (x : Hy State) : Prop where
  loose : Loose x
  old : MatchPast x seed

lemma seed_box [Pick] [Ready] : Box seed :=
  ⟨initial_table.mono (by darith) (by darith) le_rfl,
   ⟨.of_forall (fun _ => rfl), .of_forall (fun _ _ _ => rfl)⟩⟩

lemma seed_flock [Ready] : Flock (vary seed) :=
  ⟨rack.mono fun R => R.base_family, rack.mono fun R => R.tonesFamily⟩

/-! ## Speed along the central ray -/

section
variable [Pick]
omit [Pick] in
lemma middle_core {z : Hy (V 4)} (hz : Ev (z ∈ slab)) : RayCore (middleRay z) := by
  have h : Size 1 (transverse (middleRay z)) := by simp only [transverse_middle]; exact .zero
  exact ⟨ev_and.mpr ⟨hz, core_disc h _ Setup.r_pos⟩, h⟩

omit [Pick] in
lemma middle_tilt (z : Hy (V 4)) (i) :
    TiltAt loss ((cost q (middleRay z) i)⁻¹) (fun _ => w^(-q))
      (fun y => middleRay y i - middleRay z i) z := by
  have h : Ev (∀ _ : Fin 4, w ^ (-q) ≠ 0) := .of_forall fun _ => (wppos _).ne'
  fin_cases i
  · exact .coord (x := z) h 0
  · exact .coord (x := z) h 1
  · change TiltAt _ _ _ (fun _ => 0-(0:ℝ)) _; simp only [sub_self]; exact .zero h
  · change TiltAt _ _ _ (fun _ => 0-(0:ℝ)) _; simp only [sub_self]; exact .zero h

variable [Ready] [SymAPI]

lemma drift_fog {f : HF Split} {r t : ℝ} (h : FogVector q r t f) (s : Bool) :
    Fog q 0 r t (drift s f) := by
  have g := (h.uFog.map linear.legs).bi_spot (reverse_bi run_bi)
    ((SymAPI.speed s).spot.rate q0) q0
  rw [add_zero, add_zero] at g
  exact g

namespace Box
variable {x : Hy State} (b : Box x)
include b

omit [SymAPI] in
lemma stepFog : FogVector q 1.99 1.93 (x.1 - base) := by
  simp only [sub_eq_add_neg]
  exact b.loose.soft.add seed_box.loose.soft.neg

lemma heart_silver (s : Bool) : Silver (heart s (x.1-base)) := by
  intro z hz
  exact ((drift_fog b.stepFog s).core_tilt q0 q1 (by push_cast; darith)
    le_rfl s (middle_core hz)).comp_coord (rate_nz q) (middle_tilt z)

lemma heart_cd (s : Bool) : Ev (ContDiff ℝ ∞ (heart s (x.1-base))) :=
  filter_all _ => (¡(drift_fog b.stepFog s).fine).cd.comp ((¡loaded).chartCd s |>.comp middle_cd)

omit [SymAPI] in
lemma heart_mark (s : Bool) : Ev ((slabTo mark).EqOn (heart s (x.1-base)) 0) := by
  filter_upwards [loaded, b.old.soft] with i L h
  intro z hz
  have ha : chart s (middleRay z) ∈ past :=
    mark_past L.toSpan (by rw [slabTo]; simp only [Set.mem_ofPred, (L.ray s).time]; exact hz)
  change past.EqOn x.1 base at h
  simp only [heart, comp_apply, drift, Pi.sub_apply, h ha, sub_self, linear.Split.e.map_zero, map_zero]
  rfl

lemma clear : Ev (ClearChord (chord x)) := by
  have h : Ev (∀ s, ContDiff ℝ ∞ (chord x s)) :=
    Filter.eventually_all.mpr fun s => (b.heart_cd s).mono fun h => prim_cd _ h
  exact filter_all _ => ⟨¡h, fun s => tonearm_per ¡loaded s _⟩

lemma clear_mark : Ev (∀ s, (slabTo mark).EqOn (chord x s) 0) :=
  Filter.eventually_all.mpr fun s =>
    filter_all _ => prim_mark ¡(b.heart_cd s) ¡(b.heart_mark s)

lemma chord_pd : Ev (∀ s, pd 0 (chord x s) = heart s (x.1-base)) :=
  Filter.eventually_all.mpr fun s =>
    filter_all _ => prim_pd _ ¡(b.heart_cd s)

lemma chord_spot (s : Bool) : Spot slab q 1.93 (viaCollar s (chord x s)) :=
  let g := prim_silver (b.heart_cd s) (b.heart_mark s) (b.heart_silver s)
  spot_collar s q0 (b.clear.mono fun c => c.deck s)
    (b.clear.mono fun c _ _ => (c.cd s).contDiffAt) fun z hz => g z (ev_and.mp hz).1

lemma sounds : Sounds (chord x) (pitch x) := by
  refine ⟨⟨b.clear, fun k hk => ?_⟩, filter_all _ => pitch_eq ¡loaded x ¡b.clear⟩
  simp only [kick, Fintype.sum_bool]
  have h (s) := Spot.bi biSMul (Spot.const (turn_cost hk s)) (b.chord_spot s).parts
  exact ((h true).add (h false)).mono (by unfold q; darith)

end Box
end

/-! ## Past agreement -/

section
variable [UIdx] [Load] {c : Chord} (L : Sound)
  (h : ∀ s, (slabTo mark).EqOn (c s) 0)
include L h

lemma pastBack {x : V 4} (hx : x ∈ past) {s} (ht : x ∈ tube s r) : c s (back s x) = 0 := by
  have a := L.toLoaded.sideTube hx.1 ht
  have b := hx.2.resolve_left (by darith [a])
  apply h
  simp only [slabTo, Set.mem_ofPred, ← (onRay_back ht).time L.toLoaded]
  exact ⟨hx.1.1, b⟩

lemma pastVia (s) : past.EqOn (viaCollar s (c s)) 0 := by
  intro x hx
  simp only [viaCollar, viaRay]
  split
  · rename_i ht
    rw [pastBack L h hx ht, smul_zero]
    rfl
  · rfl

lemma past_kick (hc : ClearChord c) (k) : past.EqOn (kick c k) 0 := by
  intro x hx
  rw [kick, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro s _
  rw [Pi.smul_apply, L.startPast.eq_parts
    (L.toLoaded.collar_fine s (hc.deck s) (fun _ _ => (hc.cd s).contDiffAt))
    Fine.zero (pastVia L h s) hx]
  rw [show parts (0 : Fld ℝ) x = 0 from funext fun _ => pd_zero, smul_zero]

lemma past_angle {k} {x : V 4} (hx : x ∈ past) (hj : x ∈ joint k) :
    angle c k x = angle 0 k x := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases e : k s = 0
  · simp [e]
  · rw [pastBack L h hx (L.toLoaded.closure_tube (by rarith [Setup.r_pos]) (hj s e))]
    rfl

end

section
variable [Ready] [SymAPI] [Pick] {x : Hy State}

lemma Box.pitch_past (b : Box x) : Ev (∀ k, past.EqOn (pitch x k) (pitch seed k)) := by
  filter_upwards [b.clear_mark, sound, b.clear] with i h L c
  rw [pitch_eq L.toLoaded _ c, pitch_eq L.toLoaded _ (by rw [chord_seed]; exact .zero), chord_seed]
  intro k y hy
  simp only [tone, kick_zero, Pi.add_apply, past_kick L h c k hy]

lemma Box.perform_past (b : Box x) :
    Ev (past.EqOn (perform (chord x) x.2) (perform 0 seed.2)) := by
  filter_upwards [b.clear_mark, sound, b.loose.legal, b.old.hard] with i h L g e
  intro y hy
  apply finsum_congr
  intro k
  rw [← e k hy]
  by_cases j : y ∈ joint k
  · rw [past_angle L h hy j]
  · rw [g.carried k y j]
    simp [realMod]

end

/-! ## Ray identity -/

omit [Setup] in
lemma dot_eq (v w : V 4) : dot4 v w = v ⬝ᵥ w := by
  rw [dot4, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_three]; rfl

open _root_.Filter Topology

lemma kick_ray [UIdx] [Load] (L : Loaded) {c : Chord} (h : ClearChord c)
    {s : Bool} {k} (hs : Single s k) {z : V 4} (hz : z ∈ disc (0.9*r)) :
    dot4 (kick c k (chart s z)) (beam s (chart s z)) =
      winding s (k s) * pd 0 (c s) z := by
  let g := viaCollar s (c s)
  have dg : Fine g := L.collar_fine s (h.deck s) (fun _ _ => (h.cd s).contDiffAt)
  have pt (y) (hy : y ∈ disc (0.9*r)) := onRay_chart s (disc_mono collar_inner.le hy)
  have eq : g ∘ chart s =ᶠ[𝓝 z] c s :=
    ((disc_open _).eventually_mem hz).mono fun y hy => (pt y hy).collar_eq L (le_of_lt hy) (h.deck s)
  rw [kick, Fintype.sum_eq_single s, Pi.smul_apply, dot_eq,
    smul_dotProduct, smul_eq_mul, ← eq.pd_eq,
    pd_comp (dg.diff _) ((L.chartCd s).differentiable (by decide) z),
    (pt z hz).beam_eq L (le_of_lt hz), dotProduct_comm, fderiv_apply_eq_sum_pd]
  · rfl
  · intro t n
    rw [hs.2 t (Ne.symm n), map_zero, Int.cast_zero, zero_smul]

lemma Box.kick_ray [Ready] [SymAPI] [Pick] {x : Hy State} (b : Box x)
    {s : Bool} {k : Hy Charge} (hs : Ev (Single s k)) {z : Hy (V 4)} (hz : RayCore z) :
    Ev (dot4 (kick (chord x) k (chart s z)) (beam s (chart s z)) =
      winding s (k s) * (heart s x.1 z - heart s base z)) := by
  have d := core_disc hz.2 (0.9*r) (by darith [Setup.r_pos])
  filter_upwards [loaded, b.clear, b.chord_pd, hs, d] with i L c p hk hd
  rw [Parametrix.kick_ray L c hk hd, p, (heart_lin s).map_sub, Pi.sub_apply]

/-! ## Residual and past subtraction -/

section
variable [UIdx] [Load]

/-- Synthesis of an amplitude. -/
def out {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Chord) (x : Amp E) : Fld E :=
  x.1 + perform c x.2

/-- Raw residual using phases computed from the same state. -/
def full (x : State) : Force := raw (pitch x) x

/-- The subtraction. -/
def scrap : Force :=
  serve (· • ·) (-badge) (full seed)

/-- Residual of a state, in amplitudes. -/
def err (x : State) : Force :=
  stack (full x) scrap

/-- Field produced from a state by synthesis. -/
def play (x : State) : Fld Split :=
  refSol + out (chord x) x

def topcoat : Fld Split :=
  fun y => badge y • (history - opening) y

/-- Field after a negligible modification for exact past agreement. -/
def dressed (x : State) : Fld Split :=
  play x + topcoat

lemma play_seed : play seed = opening := by
  rw [play, out, chord_seed, opening, ← add_assoc]; rfl

end

protected lemma Plot.err [Pick] {x : Hy (ℝ → State)} (h : Plot x) :
    Plot (fun s => err (x s)) :=
  (h.raw h.pitch).join (Plot.const scrap)

section
variable [Ready] [SymAPI] {u : Hy (Par → State)}

protected lemma Flock.full (h : Flock u) :
    Flock (fun p => letI := data p; full (u p)) :=
  h.raw h.pitch

lemma flock_scrap : Flock (vary scrap) :=
  seed_flock.full.serve biSMul (rack.mono fun R => R.badgeFamily.neg)

protected lemma Flock.err (h : Flock u) :
    Flock (fun p => letI := data p; err (u p)) :=
  h.full.join flock_scrap

omit [SymAPI] in
lemma topcoat_family : Ev (Family (vary topcoat)) :=
  filter_all _ => Family.bi (L := (· • ·)) biSMul (¡rack).badgeFamily ((¡rack).historyFamily.sub ¡opening_family)

protected lemma Flock.dressed (h : Flock u) (b : ∀ [Pick], Box (u param)) :
    Ev (Family (fun p => letI := data p; dressed (u p))) := by
  have z := perform_family (a := fun p => (u p).2) h.chorus h.hard b.loose.toFair
  exact filter_all _ => ((¡rack).refFamily.add ((¡h.soft).add ¡z)).add ¡topcoat_family

end

/-! ## Basic estimates and past identities -/

variable [Ready] [Pick]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Hy (Amp E)}

structure Song (u : Hy (Amp E)) : Prop where
  weight : Weight 0 (-2) u
  fair : Fair u.2

lemma Song.env (h : Song u) : Envelope (-2) u.1 u.2 :=
  h.weight.envelope h.fair

lemma Song.voice (h : Song u) (c : Hy Chord) : Voice c u (out c u) :=
  ⟨h.env.soft.fine, h.fair, .of_forall rfl⟩

lemma Song.join (h : Song u) (i : Song v) : Song (stack u v) :=
  ⟨h.weight.join i.weight, h.fair.add i.fair⟩

variable [FiniteDimensional ℝ E]

lemma Song.wrap (h : Song u) {φ : HF ℝ} (g : Spot slab q 0 φ) :
    Song (serve (· • ·) φ u) :=
  ⟨h.weight.serve_const biSMul g, ((h.voice 0).serve biSMul g.fine).hard⟩

lemma Song.wrap_out (h : Song u) {φ : HF ℝ} (g : Spot slab q 0 φ) (c : Hy Chord) :
    Ev (out c (serve (· • ·) φ u) = fun x => φ x • out c u x) :=
  ((h.voice c).serve biSMul g.fine).sing

end

lemma outer : Spot slab q 0 (-badge) := (spotBadge.rate q0).neg

section
variable [SymAPI] {x : Hy State}

protected lemma Box.full (b : Box x) : Song (full x) :=
  ⟨b.loose.raw_weight b.sounds, (b.loose.raw_envelope b.sounds).toFair⟩

lemma scrap_song : Song scrap := seed_box.full.wrap outer

protected lemma Box.err (b : Box x) : Song (err x) :=
  b.full.join scrap_song

lemma Box.err_out (b : Box x) (c : Hy Chord) :
    Ev (out c (err x) = out c (full x) + out c scrap) :=
  ((b.full.voice c).add (scrap_song.voice c)).sing

variable (b : Box x)
include b

lemma Box.full_past : MatchPast (full x) (full seed) :=
  b.old.raw b.pitch_past (b.loose.voice 0) (seed_box.loose.voice 0)

lemma Box.err_past : MatchPast (err x) 0 := by
  constructor
  · filter_upwards [b.full_past.soft] with i h
    intro y hy
    simp [Parametrix.err, stack, scrap, serve, h hy, badge_one hy]
  · filter_upwards [b.full_past.hard] with i h
    intro k y hy
    simp [Parametrix.err, stack, scrap, serve, h k hy, badge_one hy, leftC]
    exact add_neg_cancel _

lemma Box.matches : Ev (past.EqOn (dressed x) history) := by
  filter_upwards [b.perform_past, b.old.soft] with i p h
  intro y hy
  simp only [dressed, play, out, topcoat, Pi.add_apply, Pi.sub_apply, h hy, p hy, badge_one hy,
    one_smul, opening, seed]
  rw [← add_assoc, add_sub_cancel]

lemma Box.full_eq [EngineAPI] :
    Ev (slab.EqOn (T (play x) - T refSol) (out (chord x) (full x))) :=
  by
    simp only [play, out, Parametrix.full]
    exact (b.loose.voice _).raw_eq b.sounds

end

/-! ## Negligible fields -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Dim (s : Zone) (f : HF E) : Prop := Ghost (Spot s 2) f

section
omit [Ready] [Pick]

namespace Dim
variable {s : Zone} {f g : HF E}

lemma add (h : Dim s f) (j : Dim s g) : Dim s (f+g) := fun _ => (h _).add (j _)
lemma sub (h : Dim s f) (j : Dim s g) : Dim s (f-g) := fun _ => (h _).sub (j _)
lemma neg (h : Dim s f) : Dim s (-f) := fun _ => (h _).neg
lemma fine (h : Dim s f) : Ev (Fine f) := (h 0).fine
lemma zero : Dim (E := E) s 0 := fun _ => .zero
lemma congr (h : Dim s f) (e : Ev (f = g)) : Dim s g := fun _ => (h _).congr e

end Dim

/-- Equal up to negligible fields. Both fields are moderate; this
makes the relation stable under products. -/
structure Duplex (s : Zone) (f g : HF E) : Prop where
  right : Mild (Spot s 2) g
  diff : Dim s (f-g)

namespace Duplex
variable {s : Zone} {f f' g g' : HF E} {u v : HF F}

lemma left (h : Duplex s f g) : Mild (Spot s 2) f :=
  h.right.imp fun a ha => ((h.diff a).add ha).congr (.of_forall (sub_add_cancel ..))

lemma congr (h : Duplex s f g) (e : Ev (f = f')) (d : Ev (g = g')) : Duplex s f' g' :=
  ⟨h.right.imp fun _ i => i.congr d,
    h.diff.congr (filter_all _ => congrArg₂ _ ¡e ¡d)⟩

lemma add (h : Duplex s f g) (i : Duplex s f' g') : Duplex s (f+f') (g+g') := by
  obtain ⟨a, ha⟩ := h.right
  obtain ⟨b, hb⟩ := i.right
  exact ⟨⟨min a b, (ha.mono (min_le_left ..)).add (hb.mono (min_le_right ..))⟩,
    (h.diff.add i.diff).congr (.of_forall (sub_add_sub_comm ..))⟩

protected lemma parts (h : Duplex s f g) : Duplex s (parts f) (parts g) := by
  obtain ⟨a, ha⟩ := h.right
  obtain ⟨b, hb⟩ := h.left
  refine ⟨⟨_, ha.parts⟩, fun v => (((h.diff (v+2)).parts).mono (by rarith)).congr ?_⟩
  exact filter_all _ => funext fun y => funext fun _ => pd_sub ((¡hb.fine).diff y) ((¡ha.fine).diff y)

variable [FiniteDimensional ℝ E]

lemma map {L : E → F} (l : IsLinearMap ℝ L) (h : Duplex s f g) : Duplex s (L ∘ f) (L ∘ g) :=
  ⟨h.right.imp fun _ i => i.map l,
   fun _ => ((h.diff _).map l).congr (.of_forall (funext fun _ => l.map_sub ..))⟩

variable [FiniteDimensional ℝ F]

lemma pair (h : Duplex s f g) (i : Duplex s u v) :
    Duplex s (fun x => (f x, u x)) (fun x => (g x, v x)) := by
  exact ((h.map (LinearMap.inl ℝ E F).isLinear).add (i.map (LinearMap.inr ℝ E F).isLinear)).congr
    (.of_forall (funext fun _ => Prod.ext (add_zero _) (zero_add _)))
    (.of_forall (funext fun _ => Prod.ext (add_zero _) (zero_add _)))

lemma bi {B : E → F → G} (l : IsBilinearMap ℝ B) (h : Duplex s f g) (i : Duplex s u v) :
    Duplex s (fun x => B (f x) (u x)) (fun x => B (g x) (v x)) := by
  obtain ⟨a, ha⟩ := h.right
  obtain ⟨b, hb⟩ := i.left
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨_, hv⟩ := i.right; exact ⟨_, ha.bi l hv⟩
  · have m := ((h.diff (t-b)).bi l hb).mono (show t ≤ _ by rarith)
    apply (m.add ((ha.bi l (i.diff (t-a))).mono (by rarith))).congr
    apply Ev.of_forall; intro
    funext y
    simp only [Pi.sub_apply, Pi.add_apply,
      (linearLeft l _).map_sub, (linearRight l _).map_sub]
    abel

protected lemma T [EngineAPI] {f g : HF Split} (h : Duplex s f g) : Duplex s (T f) (T g) := by
  have a := h.map linear.Split.a
  have k : Duplex s (Split.ell ∘ f) (Split.ell ∘ g) :=
    (h.map linear.Split.e).bi (B := kinetic) bi.kinetic a
  have j : Duplex s (Split.J ∘ f) (Split.J ∘ g) :=
    (a.bi link_bi k).congr (.of_forall (by intro; unfold link; rfl))
      (.of_forall (by intro; unfold link; rfl))
  have lo : Duplex s (low₀ ∘ f) (low₀ ∘ g) :=
    (h.bi tile_bi (h.pair (k.pair j))).congr
      (.of_forall (by intro; unfold tile; rfl)) (.of_forall (by intro; unfold tile; rfl))
  have d := ((h.map linear.Split.I).parts.pair ((h.map linear.Split.U).parts.pair
    ((h.map linear.Split.b).parts.pair k.parts))).map strikeD_lin
  obtain ⟨_, hf⟩ := h.left
  obtain ⟨_, hg⟩ := h.right
  exact (d.add lo).congr
    (hf.fine.mono fun hf => funext fun y => by rw [EngineAPI.form (hf.diff y), dHigh_strike]; rfl)
    (hg.fine.mono fun hg => funext fun y => by rw [EngineAPI.form (hg.diff y), dHigh_strike]; rfl)

end Duplex

def wrap (φ : Fld ℝ) (f : Fld E) : Fld E :=
  fun y => φ y • f y

omit [Setup] in
lemma wrap_fine [FiniteDimensional ℝ E] {φ : HF ℝ} {f : HF E}
    (hp : Ev (Fine φ)) (hf : Ev (Fine f)) : Ev (Fine (wrap φ f)) :=
  filter_all _ => Fine.bi (L := (· • ·)) biSMul ¡hp ¡hf

protected lemma Dim.wrap [FiniteDimensional ℝ E] {s : Zone} {f : HF E} {φ : HF ℝ}
    (h : Dim s f) (hp : Spot slab 2 0 φ)
    (loc : Ev (∀ x ∈ slab, x ∉ s → φ =ᶠ[𝓝 x] 0))
    (hs : Ev (s ⊆ slab)) :
    Dim slab (wrap φ f) := by
  intro v
  have i : Spot s 2 v (Parametrix.wrap φ f) :=
    ((hp.shrink hs).bi biSMul (h v)).mono (zero_add _).ge
  refine ⟨i.fine, fun l x hx => ?_⟩
  by_cases hz : Ev (x ∈ s)
  · exact i.est l x hz
  · refine Size.zero.congr ?_
    filter_upwards [loc, hx, ev_not.mpr hz] with _ ht hx hz
    have e : Parametrix.wrap φ f =ᶠ[𝓝 x] 0 :=
      (ht x hx hz).mono fun y (hy : φ y = 0) => by simp [Parametrix.wrap, hy]
    rw [(e.pds l).eq_of_nhds, pds_zero]

end

omit [Pick] in
lemma Dim.eq {f g : HF E} (h : Dim slab f) (hg : Ev (Fine g)) (e : Ev (slab.EqOn f g)) :
    Dim slab g :=
  fun v => ⟨hg, fun l x hx => ((h v).est l x hx).congr
    (filter_all _ => (¡span).start.eq_pds ¡h.fine ¡hg ¡e l ¡hx)⟩

end

/-! ## Accuracy of the subtraction -/

lemma history_duplex : Duplex buffered history opening :=
  ⟨⟨_, opening_spot.shrink (.of_forall (fun h => h.1))⟩,
   given.agrees.ghost (filter_all _ => (¡loaded).historyFine.sub ¡opening_spot.fine) 2⟩

lemma spot_badge₂ : Spot slab 2 0 badge := spotBadge.rate (by unfold q₀; darith)

lemma Dim.closePast {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : HF E} (h : Dim buffered f) : Dim slab (wrap badge f) :=
  h.wrap spot_badge₂ (loaded.mono fun L _ hx => L.badge_zero hx)
    (.of_forall (fun h => h.1))

lemma dim_topcoat : Dim slab topcoat := history_duplex.diff.closePast

lemma fine_target : Ev (Fine target) := loaded.mono fun L => L.targetFine

section
variable [EngineAPI]

lemma dim_opening : Dim buffered (T opening - target) := by
  have h := history_duplex.T
  obtain ⟨_, g⟩ := h.left
  have i : Dim buffered (T history - target) :=
    given.full.ghost (filter_all _ => (¡g.fine).sub ¡fine_target) 2
  exact (i.sub h.diff).congr (.of_forall (by intro; abel))

lemma fine_Tref : Ev (Fine (T refSol)) := by
  have h : Duplex slab refSol refSol :=
    ⟨⟨_, spotRef.rate (by unfold q₀; darith)⟩, by simp only [sub_self]; exact .zero⟩
  obtain ⟨_, g⟩ := h.T.right
  exact g.fine

lemma dim_ref_target {φ : HF ℝ} (hp : Spot slab 2 0 φ)
    (off : Ev (∀ x, side x ≤ 0 → φ x = 0)) :
    Dim slab (wrap φ (T refSol - target)) := by
  have loc : Ev (∀ x ∈ slab, x ∉ active → φ =ᶠ[𝓝 x] 0) := by
    filter_upwards [loaded, off] with _ L h
    intro x hx n
    have hn : side x < 0 := lt_of_not_ge fun p => n ⟨hx, p⟩
    exact (L.sideFine.cd.continuous.continuousAt.eventually (gt_mem_nhds hn)).mono
      fun y hy => h y hy.le
  have a : Dim active target := given.targetTiny.ghost fine_target 2
  refine (a.neg.wrap hp loc (.of_forall (fun h => h.1))).eq
    (wrap_fine hp.fine (filter_all _ => (¡fine_Tref).sub ¡fine_target)) ?_
  filter_upwards [loaded, loc] with _ L h
  intro x hx
  by_cases he : x ∈ active
  · rw [wrap, wrap, Pi.neg_apply, Pi.sub_apply, L.reference x he, zero_sub]
  · simp [wrap, (h x hx he).eq_of_nhds]

variable [SymAPI]

lemma scrap_dim : Dim slab (T refSol - target - out 0 scrap) := by
  have sp : Spot slab 2 0 (1 - badge) :=
    Spot.sub (Spot.const (Size.const 1)) spot_badge₂
  have off : Ev (∀ x, side x ≤ 0 → (1 - badge) x = 0) := by
    apply Ev.of_forall; intro _ x hx
    simp [badge, Real.smoothTransition.zero_of_nonpos (show side x - 4 ≤ 0 by darith [hx])]
  have f := (scrap_song.voice 0).fine Tune.zero.clear
  refine ((dim_ref_target sp off).add dim_opening.closePast).eq
    (filter_all _ => ((¡fine_Tref).sub ¡fine_target).sub ¡f) ?_
  filter_upwards [seed_box.full_eq, seed_box.full.wrap_out outer 0] with _ e h
  rw [chord_seed, play_seed] at e
  intro x hx
  simp only [scrap, h, wrap, Pi.add_apply, Pi.one_apply, Pi.sub_apply, Pi.neg_apply,
    ← e hx, sub_smul, one_smul, neg_smul, smul_sub]
  abel

end

/-! ## Negligibility of the hard part of the subtraction

The synthesized field with initial phases is negligible in an active
region, thanks to our history assumptions (not required outside this
region). Hence after cutoff we can use separation. The cutoff is
one on all hard supports.
-/

def shutter [Load] : Fld ℝ :=
  Real.smoothTransition ∘ side

lemma spot_shutter : Spot slab q 0 shutter :=
  spotSide.transition.rate q0

variable [SymAPI] [EngineAPI]

lemma shutter_dim : Dim slab (out 0 (serve (· • ·) shutter scrap)) := by
  have s := spot_shutter.rate (show q ≤ 2 by unfold q; darith)
  have off : Ev (∀ x, side x ≤ 0 → shutter x = 0) :=
    .of_forall fun _ hx => Real.smoothTransition.zero_of_nonpos hx
  refine ((dim_ref_target s off).sub (scrap_dim.wrap s ?_ (.of_forall fun h => h))).congr ?_
  · exact .of_forall fun _ h n => (n h).elim
  · filter_upwards [scrap_song.wrap_out spot_shutter 0] with _ e
    rw [e]; funext x
    rw [Pi.sub_apply, wrap, wrap, ← smul_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, sub_sub_cancel]

variable [SepAPI]

lemma scrap_hard (k : Hy Charge) : Dim slab (scrap.2 k) := by
  have p := scrap_song.wrap spot_shutter
  have g := SepAPI.ghost Tune.zero p.env shutter_dim
  have h := (g.2 k).rate 2
  refine Dim.eq h (scrap_song.fair.fine k) ?_
  filter_upwards [loaded, scrap_song.fair.legal] with _ L f
  intro x hx
  change shutter x • scrap.2 k x = _
  by_cases z : scrap.2 k x = 0
  · rw [z, smul_zero]
  have n : k ≠ 0 := by rintro e; apply z; rw [e, f.mean]; rfl
  have m : x ∈ joint k := by_contra fun h => z (f.carried k x h)
  obtain ⟨s, hs⟩ := active_sheet n
  have a : 1 ≤ side x := (by darith : (1:ℝ) ≤ 6).trans
    (L.sideTube hx (L.closure_tube (by rarith [Setup.r_pos]) (m s hs)))
  rw [shutter, comp_apply, Real.smoothTransition.one_of_one_le a, one_smul]

lemma scrap_play {c : Hy Chord} (h : Tune c) : Dim slab (perform c scrap.2) :=
  fun v => scrap_song.fair.perform_spot h (.of_forall (fun hx => hx))
    (fun k _ => Ghost.rate (scrap_hard k) 1 v)

lemma scrap_work {c : Hy Chord} (h : Tune c) :
    Dim slab (T refSol - target - out c scrap) :=
  (scrap_dim.add ((scrap_play Tune.zero).sub (scrap_play h))).congr
    (.of_forall (by intro; unfold out; abel))

namespace Box

variable {x : Hy State} (b : Box x)

omit [EngineAPI] [SepAPI] in
lemma play_spot (b : Box x) : Spot slab 2 0 (play x) :=
  (spotRef.rate (by unfold q₀; darith)).add (b.loose.envelope.spot b.sounds.tune)

omit [EngineAPI] [SepAPI] in
lemma dress (b : Box x) : Duplex slab (dressed x) (play x) :=
  ⟨⟨_, b.play_spot⟩, dim_topcoat.congr (.of_forall (by intro; rw [dressed, add_sub_cancel_left]))⟩

lemma representation (b : Box x) :
    Dim slab (T (dressed x) - target - out (chord x) (Parametrix.err x)) := by
  obtain ⟨_, g⟩ := b.dress.T.left
  have f := (b.err.voice _).fine b.clear
  refine (b.dress.T.diff.add (scrap_work b.sounds.tune)).eq
    (filter_all _ => ((¡g.fine).sub ¡fine_target).sub ¡f) ?_
  filter_upwards [b.full_eq, b.err_out (chord x)] with _ e h
  intro y hy
  rw [h]
  simp only [Pi.add_apply, ← e hy, Pi.sub_apply]
  abel

end Box

/-! ## Reduction to amplitude tests -/

def Valid (k : Hy Charge) : Prop := Ev (k ≠ 0 ∧ Band k)

def test_cmp [UIdx] [Load] (x : State) (k : Charge) : Fld (CX Split) :=
  fun y => playC (Lines.cmp k y) ((err x).2 k y)

def test_cok [UIdx] [Load] (x : State) (k : Charge) :=
  fun y => playC (Lines.cok k y) (mapC Res.H ((err x).2 k y))

structure Tests (x : Hy State) : Prop where
  soft : Dim slab (project frame (err x).1)
  cmp (k : Hy Charge) : Valid k → Dim slab (test_cmp x k)
  cok (k : Hy Charge) : Valid k → Dim slab (test_cok x k)

omit [EngineAPI] [SepAPI] [SymAPI] in
lemma quiet_past {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HF E}
    (hf : Ev (Fine f)) (h : Ev (past.EqOn f 0)) : Ev (Quiet f) := by
  filter_upwards [span, hf, h] with _ L hf h
  have j : rest ≤ mark := by unfold rest mark; darith [τpos]
  exact ⟨hf, fun _ hx => h (mark_past L ⟨hx.1, hx.2.trans j⟩)⟩

lemma Box.pad [RA] {x : Hy State} (b : Box x) (l : Layers x.1 x.2) (t : Tests x) :
    Pad (dressed x) := by
  have g : ThroughBounds (dressed x - refSol) :=
    l.toTable.bounds b.sounds.tune (Dim.congr b.dress.diff
      (.of_forall (by intro; rw [play, out, ← sub_sub])))
  have h := b.matches
  refine ⟨h, ?_, g, chord x, x.1, x.2, b.sounds.tune, l, ?_⟩
  · exact RA.recover g (h.mono fun h => h.mono known_past) b.sounds.tune b.err.env b.representation
      (quiet_past b.err.env.soft.fine b.err_past.soft) t.soft t.cmp t.cok
  · exact b.dress.diff.congr (.of_forall (by intro; rw [play, out, add_assoc]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix
