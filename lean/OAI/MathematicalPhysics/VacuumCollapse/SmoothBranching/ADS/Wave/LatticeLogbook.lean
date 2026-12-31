module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMaintain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Variables for solving the leading packet equations

Reflecting proof (`ADS`, station synthesis, `isynth`).

For the flat-picture equations at a cell we work with
`Mem.Stem.Row`s. Their outputs:

* packet: gradient equation with the active columns added in
* mass and radiation variations
* stress variation
* due: the compensating level change we would need in an array

We can build up a row at the most generous width. Its packet
equation and simpler components then control its actual width by
the KT isomorphism.

Also a cell differential estimate in tilt prices.

**Pivot.** Prescribe a tilt-compatible packet forcing and stress,
field, occupation. Apply a KT inverse, then correct the second
inclination-column coefficient and stress with the cell corners;
the result is a row. Finally we construct infinitesimal directions by
differentiating along plausible paths and dilating back to fixed gauge
(to control the stress variation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc

namespace Mem.Stem

variable [Request] [Design] [Block] [Loom]

/-! ## Rows -/

/-- Allows both tilt columns. -/
structure Entry (s : Stem) (h : K) (wind : Word) (p : ℝ) (a : Aux) : Prop where
  ready : ∃ pr, s.Ready pr auxTop
  fits : a.Fits s.can false auxTop
  price : Price p a
  tilt : a.Tilt p h wind
  w : a.y.w = 0
  phase (i) : ¬s.Active i → a.phase i = 0
  geo (i k) : i ≠ 1 ∨ k = 1 → a.geo i k = 0

/-- A row, with only time, one inclination, and phase columns active. -/
structure Row (s : Stem) (h : K) (wind : Word) (p : ℝ) (a : Aux) : Prop
    extends s.Entry h wind p a where
  thin : a.geo 1 3 = 0

variable {h : K} {wind : Word} {p q : ℝ}
variable {s : Stem} {pr : Bool} {a b : Aux}

theorem Entry.mono (ha : s.Entry h wind p a) (hle : q ≤ p) :
    s.Entry h wind q a :=
  { ha with price := ha.price.mono hle, tilt := ha.tilt.mono hle }

theorem Row.mono (ha : s.Row h wind p a) (hle : q ≤ p) :
    s.Row h wind q a :=
  ⟨ha.toEntry.mono hle, ha.thin⟩

section
variable [FitTheory]

theorem Row.zero (hs : s.Ready pr auxTop) : s.Row h wind p 0 :=
  ⟨⟨⟨_, hs⟩, .zero, .zero, .zero, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, rfl⟩

theorem Entry.add (ha : s.Entry h wind p a) (hb : s.Entry h wind p b) :
    s.Entry h wind p (a + b) where
  ready := ha.ready
  fits := ha.fits.add hb.fits
  price := ha.price.add hb.price
  tilt := ha.tilt.add hb.tilt
  w := by simp [ha.w, hb.w]
  phase i hi := by simp [ha.phase i hi, hb.phase i hi]
  geo i k hi := by simp [ha.geo i k hi, hb.geo i k hi]

theorem Entry.smul (ha : s.Entry h wind p a) {r : K} (hr : Price q r) :
    s.Entry h wind (q+p) (r • a) where
  ready := ha.ready
  fits := ha.fits.smul r
  price := hr.smul ha.price
  tilt := ha.tilt.smul hr
  w := by simp [ha.w]
  phase i hi := by simp [ha.phase i hi]
  geo i k hi := by simp [ha.geo i k hi]

theorem Row.add (ha : s.Row h wind p a) (hb : s.Row h wind p b) :
    s.Row h wind p (a + b) :=
  ⟨ha.toEntry.add hb.toEntry, by simp [ha.thin, hb.thin]⟩

theorem Row.smul (ha : s.Row h wind p a) {r : K} (hr : Price q r) :
    s.Row h wind (q+p) (r • a) :=
  ⟨ha.toEntry.smul hr, by simp [ha.thin]⟩

end

/-! ## Outputs -/

def dMass (s : Stem) (a : Aux) : K := s.dσ a.y

def dRad (s : Stem) (a : Aux) : KS2 → K := s.dρ a.y

/-- Needed differential of global level minus potential change.
The parameter is the local scalar factor (`gasH` at the site's unit). -/
def due (s : Stem) (β : K) (a : Aux) : K := a.y.b + s.dMass a * β

theorem dMass_zero : s.dMass 0 = 0 := difZ_dir_zero Bud.σ _
theorem dRad_zero : s.dRad 0 = 0 := difZ_dir_zero Bud.ρ _
theorem due_zero (β) : s.due β 0 = 0 := by simp [due, dMass_zero]

variable [Through]

def pkt (s : Stem) (a : Aux) : Sheaf := s.dG a.y + s.cols a

def dLoad (s : Stem) (a : Aux) : K := s.dStress a.y

/-- Retrieve a width by KT isomorphism. -/
theorem Entry.narrow (ha : s.Entry h wind p a) {u} (hs : s.Perfect pr u)
    (hw : EvenZ u a.y.W) (hl : s.can.Mobile u a.y.lam)
    (hp : Sheaf.Fits s.can false u (s.pkt a)) :
    a.Fits s.can false u := by
  have k : (s.out false a).Fits s.can false u := ⟨hl, hw, hp⟩
  rw [← (hs.kit (Bool.false_le _) (Bool.false_le _) hs.top le_rfl).back_out ha.fits]
  exact (hs.atKit (Bool.false_le _) (Bool.false_le _)).back k

theorem dLoad_zero : s.dLoad 0 = 0 := difZ_dir_zero Bud.stress _

theorem pkt_zero : s.pkt 0 = 0 := by simp [pkt, dG, cols]

namespace Entry

variable (ha : s.Entry h wind p a)
include ha

section
variable [CellarTheory]

theorem exam : s.Exam false auxTop :=
  let ⟨_, g⟩ := ha.ready; CellarTheory.exam g (Bool.false_le _)

theorem pkt_add (hb : s.Entry h wind q b) :
    s.pkt (a + b) = s.pkt a + s.pkt b :=
  congrArg (fun t => t.y.X) (ha.exam.out_add false ha.fits hb.fits)

theorem pkt_smul (r : K) : s.pkt (r • a) = r • s.pkt a :=
  congrArg (fun t => t.y.X) (ha.exam.out_smul false ha.fits _)

theorem pkt_turn (θ) :
    (s.turn wind θ).pkt (a.turn wind θ) = Sheaf.turn wind θ (s.pkt a) :=
  congrArg (fun t => t.y.X) (ha.exam.out_act false ha.fits _ _)

end

section
variable [PressTheory]

theorem press : s.Press false auxTop :=
  let ⟨_, g⟩ := ha.ready; PressTheory.variations g (Bool.false_le _)

theorem dLoad_add (hb : s.Entry h wind q b) :
    s.dLoad (a + b) = s.dLoad a + s.dLoad b := ha.press.dStress_add ha.fits hb.fits

theorem dLoad_smul (r : K) :
    s.dLoad (r • a) = r • s.dLoad a := ha.press.dStress_smul ha.fits _

theorem dLoad_turn (θ) :
    (s.turn wind θ).dLoad (a.turn wind θ) = s.dLoad a :=
  ha.press.dStress_turn ha.fits wind θ

end

variable [HighCellarTheory]

theorem changes : s.Variations false auxTop :=
  let ⟨_, g⟩ := ha.ready; HighCellarTheory.variations g (Bool.false_le _)

theorem dMass_add (hb : s.Entry h wind q b) :
    s.dMass (a + b) = s.dMass a + s.dMass b := ha.changes.dσ_add ha.fits hb.fits

theorem dMass_smul (r : K) :
    s.dMass (r • a) = r • s.dMass a := ha.changes.dσ_smul ha.fits _

theorem dRad_add (hb : s.Entry h wind q b) :
    s.dRad (a + b) = s.dRad a + s.dRad b := ha.changes.dρ_add ha.fits hb.fits

theorem dRad_smul (r : K) :
    s.dRad (r • a) = r • s.dRad a := ha.changes.dρ_smul ha.fits _

theorem due_add (hb : s.Entry h wind q b) (β) :
    s.due β (a + b) = s.due β a + s.due β b := by
  simp only [due, ha.dMass_add hb, Aux.add_y, Bud.add_b, add_mul]
  exact add_add_add_comm ..

theorem due_smul (β r : K) : s.due β (r • a) = r • s.due β a := by
  simp [due, ha.dMass_smul, mul_assoc, mul_add]

theorem dMass_turn (θ) :
    (s.turn wind θ).dMass (a.turn wind θ) = s.dMass a :=
  ha.changes.dσ_act ha.fits _ _

theorem due_turn (β θ) :
    (s.turn wind θ).due β (a.turn wind θ) = s.due β a := by
  rw [due, due, ha.dMass_turn]
  rfl

theorem dRad_turn (θ n) :
    (s.turn wind θ).dRad (a.turn wind θ) (KS2.rotate (KS3.az θ) n) = s.dRad a n :=
  ha.changes.dρ_act ha.fits _ _ n

theorem price_dRad : Price (p - c 27) (s.dRad a) :=
  (ha.changes.price ha.fits ha.price.1).2.1

theorem price_dMass : Price (p - c 27) (s.dMass a) :=
  (ha.changes.price ha.fits ha.price.1).2.2

end Entry

theorem Row.turn [FitTheory] [CellarTheory] (ha : s.Row h wind p a) (θ : K)
    (hs : (s.turn wind θ).Ready pr auxTop) :
    (s.turn wind θ).Row h wind p (a.turn wind θ) where
  ready := ⟨_, hs⟩
  fits :=
    let ⟨_, g⟩ := ha.ready
    (CellarTheory.sky g.deck (Bool.false_le _)).act ha.fits _ _
  price := Aux.price_act ha.price _ _
  tilt := ha.tilt.turn _
  w := by simp only [Aux.turn, Aux.act, Bud.act, ha.w, Matrix.mulVec_zero]
  phase := ha.phase
  geo := ha.geo
  thin := ha.thin

/-! ## Differentiating the tilt -/

section
variable [FitTheory] [CellarTheory] [ArcTheory] {r : ℝ} {lock : Bool} {y : Bud}
variable (hs : s.Ready pr r) (sharp : s.Sharp pr false lock r h wind)
include hs sharp

private theorem tilt_line (hf : y.Fits s.can false r)
    (hy : Price 0 y) (ht : y.Tilt 0 h wind) :
    Sheaf.Tilt (-c 35) h wind (s.dG y) ∧ PriceTilt (-c 35) (h^2) (s.dStress y) := by
  let f (t : K) := s.toBud + t • y
  have fit t : (f t).Fits s.can false r := hs.fits.add (hf.smul _)
  have ps : Price (-c 24) s.toBud := hs.price.1
  have p (t) (hz : t ∈ delta) : Price (-c 34) (f t) :=
    (ps.mono (by price [])).add (((mem_delta.mp hz).price.smul hy).mono (by price []))
  have k := CellarTheory.sky hs.deck (Bool.false_le _)
  obtain ⟨ag, -, al⟩ := k.arc (fun _ _ => fit _) (.gline ..) p
  have tilt t (hz : t ∈ delta) :=
    k.tilt (by price []) (fit t) (p t hz)
      (sharp.tip.add ((ht.smul (mem_delta.mp hz).price).mono (by price [])))
      (fun g => sharp.turn_fit g le_rfl hs.deck.tier (fit t))
  have hd := (Sheaf.solid_fits (hs.deck.buffered (Bool.false_le _))).hasDifZ
    ag (fun _ _ => k.G (fit _)) zero_mem_delta
  rw [dG, dStress, ← difZ_line, ← difZ_line (f := Bud.stress)]
  exact ⟨(Sheaf.Tilt.dif ag (fun t hz => (tilt t hz).1) zero_mem_delta hd).mono (by price []),
    (tilt_dif al (fun t hz => (tilt t hz).2.1) zero_mem_delta
      (al.hasDifZ zero_mem_delta 1)).mono (by price [])⟩

theorem tilt_differential [HighCellarTheory] [PressTheory]
    (hf : y.Fits s.can false r)
    (hy : Price p y) (ht : y.Tilt p h wind) :
    Sheaf.Tilt (p - c 35) h wind (s.dG y) ∧ PriceTilt (p - c 35) (h^2) (s.dStress y) := by
  obtain ⟨g, t⟩ := tilt_line hs sharp (hf.smul (mon (-p)))
    (((Price.mon _).smul hy).mono (by linarith))
    ((ht.smul (.mon _)).mono (by linarith))
  rw [← smul_inv_smul₀ (mon_pos p).ne' y, ← mon_neg,
    (HighCellarTheory.variations hs (Bool.false_le _)).dG_smul (hf.smul _),
    (PressTheory.variations hs (Bool.false_le _)).dStress_smul (hf.smul _)]
  exact ⟨g.smul (.mon p), PriceTilt.smul (.mon p) t⟩

end

end Mem.Stem

/-! ## Applications at zero spin -/

open Mem WGeo
variable [Request] [Design] [Block] [Loom] [Palette]

namespace Blend

abbrev d (z : Blend) : Dye := z.draw 0

abbrev stem (z : Blend) : Stem := z.d.stem

abbrev Row (z : Blend) : ℝ → Aux → Prop := z.stem.Row z.s z.d.wind

abbrev due (z : Blend) : Aux → K := z.stem.due (gasH z.d.beta)

/-- Input for pivoting, in packet, occupation and field slots. Also target a stress. -/
structure Cue (z : Blend) (b : Aux) (k : K) : Prop where
  good : z.Good
  fits : b.Fits z.stem.can false auxTop
  price : Price (-c 35) b
  tilt : b.Tilt (-c 35) z.s z.d.wind
  stress : PriceTilt (-c 35) (z.s ^ 2) k
  w : b.y.w = 0
  level : b.y.b = 0
  nu : b.y.nu = 0
  geo : b.geo = 0
  phase : b.phase = 0

variable [Through]

structure Reply (z : Blend) (b : Aux) (k : K) (a : Aux) : Prop where
  row : z.Row (-c 39) a
  W : a.y.W = b.y.W
  lam : a.y.lam = b.y.lam
  pkt : z.stem.pkt a = b.y.X
  dMass : z.stem.dMass a = b.y.lam
  dLoad : z.stem.dLoad a = k

section
variable (z : Blend) (b : Aux)

def launch : Aux := z.stem.back false true b

def adjust (u v : K) : Aux := z.launch b + u • z.d.corner 0 + v • z.d.corner 1

def yaw : K := -(z.launch b).geo 1 3

def push (k : K) : K := k - z.stem.dLoad (z.launch b)

/-- The pivot at nonzero tilt. -/
def pivot (k : K) : Aux := z.adjust b (z.yaw b / z.s) (z.push b k / z.s^2)

end

variable {z : Blend} [Book] [Prime] [paint : PaletteOK]
include paint

namespace Good
variable (hz : z.Good)
include hz

theorem exact_top : z.stem.Perfect false auxTop :=
  hz.perfect 0 top_mem_acres

theorem ready : z.stem.Ready false auxTop := hz.exact_top.toReady

/-- All pinning is on color one. -/
theorem pin_unique {i} (hi : z.stem.Pin i) : i = 1 := by
  have h := hi.2.symm.trans ((hz.run 0).flag hi.1)
  have h1 := hz.ready.pin_one
  have g := h1.2.symm.trans ((hz.run 0).flag h1.1)
  apply Fin.ext
  exact_mod_cast (h.trans g.symm)

end Good

theorem Good.corner_entry (hz : z.Good) (j) :
    z.stem.Entry z.s z.d.wind (-c 32) (z.d.corner j) := by
  have h := (hz.run 0).corners j
  refine ⟨⟨_, hz.ready⟩, (hz.run 0).corner_fit j ?_ le_rfl, ?_, h.tilt, h.w, ?_, ?_⟩
  · exact (Anchor.port_width hz.admits).mono top_mem_acres.1
  · exact (Dye.price_iff.mp (hz.run 0).price).2.2.2.2.2 j
  · rw [h.phase]; exact fun _ _ => rfl
  · rw [h.geo]
    intro i k g
    by_cases hi : i = 1
    · simp [hi, g.resolve_left (not_not.mpr hi)]
    · rw [Pi.single_eq_of_ne hi]; rfl

theorem launch_fits (hz : z.Good) {b : Aux} (hf : b.Fits z.stem.can false auxTop) :
    (z.launch b).Fits z.stem.can false auxTop :=
  (hz.exact_top.atKit le_rfl le_rfl).back hf

theorem launch_price (hz : z.Good) {b : Aux} (hf : b.Fits z.stem.can false auxTop)
    (hp : Price (-c 35) b) :
    Price (-c 36) (z.launch b) :=
  ((hz.exact_top.atKit le_rfl le_rfl).price hf hp).mono (by price [])

/-! ## The pivot -/

namespace Cue
open Classical

variable {b : Aux} {k : K} (h : z.Cue b k)
include h

private theorem out : z.stem.out true (z.launch b) = b :=
  (h.good.exact_top.atKit le_rfl le_rfl).out_back h.fits

private theorem lam : (z.launch b).y.lam = b.y.lam :=
  (congrArg (fun t : Aux => t.y.lam) h.out).trans rfl

variable [CellarTheory]

private theorem mass : z.stem.dMass (z.launch b) = b.y.lam := by
  rw [Stem.dMass, Stem.dσ, (CellarTheory.exam h.good.ready le_rfl).mass
    (launch_fits h.good h.fits), h.lam]
  have e : (z.stem.ktMap (z.launch b)).y.nu = 0 :=
    (congrArg (fun t : Aux => t.y.nu) h.out).trans h.nu
  rw [Finset.sum_eq_zero, zero_add]
  · by_cases hl : b.y.lam = 0
    · rw [hl, zero_mul]
    · have sat := (h.good.run 0).sat.mp (h.fits.lam hl).1
      rw [(h.good.run 0).ears_sat sat, mul_one]
  intro i _
  by_cases hi : z.stem.Active i
  · simpa only [Pi.zero_apply, Stem.ktMap, ite_eq_left hi] using congrFun e i
  · rw [ite_eq_right hi]

private theorem entry : z.stem.Entry z.s z.d.wind (-c 36) (z.launch b) where
  ready := ⟨_, h.good.ready⟩
  fits := launch_fits h.good h.fits
  price := launch_price h.good h.fits h.price
  tilt := ((h.good.sharp 0 true top_mem_acres).back h.fits h.price h.tilt).mono (by price [])
  w := (congrArg (fun t : Aux => t.y.w) h.out).trans h.w
  phase i hi := by
    have e : (z.stem.ktMap (z.launch b)).phase = 0 :=
      (congrArg Aux.phase h.out).trans h.phase
    simpa only [Pi.zero_apply, Stem.ktMap, ite_eq_right hi] using congrFun e i
  geo i j q := by
    by_cases hi : z.stem.Pin i
    · obtain rfl := h.good.pin_unique hi
      obtain rfl := q.resolve_left (not_not.mpr rfl)
      exact (congrArg (fun t : Aux => t.y.b) h.out).trans h.level
    · have e : (z.stem.ktMap (z.launch b)).geo = 0 :=
        (congrArg Aux.geo h.out).trans h.geo
      simpa only [Pi.zero_apply, Stem.ktMap, ite_eq_right hi] using congrFun (congrFun e i) j

theorem yaw_tilt : PriceTilt (-c 37) z.s (z.yaw b) :=
  (h.entry.tilt.geo3 1).neg.mono (by price [])

variable [FitTheory] [HighCellarTheory] [PressTheory]

theorem push_tilt [ArcTheory] : PriceTilt (-c 37) (z.s^2) (z.push b k) :=
  (h.stress.mono (by price [])).sub
    ((Stem.tilt_differential h.good.ready (h.good.sharp 0 true top_mem_acres)
      h.entry.fits h.entry.price.1 h.entry.tilt.y).2.mono (by price []))

theorem adjust {u v : K}
    (pu : Price (-c 38) u) (eu : z.yaw b = z.s * u)
    (pv : Price (-c 38) v) (ev : z.push b k = z.s ^ 2 * v) :
    z.Reply b k (z.adjust b u v) := by
  have c0 := h.good.corner_entry 0
  have c1 := h.good.corner_entry 1
  have e := h.entry.mono (show (-c 39 : ℝ) ≤ _ by price [])
  have f := (c0.smul pu).mono (show (-c 39 : ℝ) ≤ _ by price [])
  have g := (c1.smul pv).mono (show (-c 39 : ℝ) ≤ _ by price [])
  have co (j) : z.d.Corner j (z.d.corner j) := (h.good.run 0).corners j
  unfold Blend.adjust
  refine ⟨⟨(e.add f).add g, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [(co _).geo]
    rw [mul_comm, ← eu]
    exact add_neg_cancel _
  · simp [(co _).W]; exact (congrArg (fun t : Aux => t.y.W) h.out).trans rfl
  · simp [(co _).lam, h.lam]
  · have ep (j) : z.stem.pkt (z.d.corner j) = 0 := (co j).G
    rw [(e.add f).pkt_add g, e.pkt_add f, c0.pkt_smul, c1.pkt_smul,
      ep, ep, smul_zero, smul_zero, add_zero, add_zero]
    exact (congrArg (fun t : Aux => t.y.X) h.out).trans rfl
  · have em (j) : z.stem.dMass (z.d.corner j) = 0 := (co j).mass
    rw [(e.add f).dMass_add g, e.dMass_add f, c0.dMass_smul, c1.dMass_smul,
      em, em, smul_zero, smul_zero, add_zero, add_zero, h.mass]
  · have el (j) : z.stem.dLoad (z.d.corner j) = if j = 0 then 0 else z.s ^ 2 := (co j).stress
    rw [(e.add f).dLoad_add g, e.dLoad_add f, c0.dLoad_smul, c1.dLoad_smul,
      el, el, ite_eq_left rfl, ite_eq_right (by decide), smul_zero, add_zero,
      smul_eq_mul, mul_comm, ← ev, push, add_sub_cancel]

theorem reply [ArcTheory] (hs : z.s ≠ 0) : z.Reply b k (z.pivot b k) := by
  obtain ⟨u, pu, eu⟩ := h.yaw_tilt
  obtain ⟨v, pv, ev⟩ := h.push_tilt
  rw [pivot, eu, ev, smul_eq_mul, smul_eq_mul, mul_div_cancel_left₀ _ hs,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  exact h.adjust (pu.mono (by price [])) eu (pv.mono (by price [])) ev

end Cue

namespace Path
variable {w : K → Blend} (hw : Path w)
include hw

theorem d : Arc (fun x => (w x).d) := hw.draw_arc 0

theorem ready {x} (hx : x ∈ delta) : (w x).stem.Ready false auxTop :=
  (hw.good _ hx).ready

theorem stem : Arc (fun x => (w x).stem) :=
  (Dye.arc_iff.mp hw.d).2.2.1

theorem stem_near {x} (hx : x ∈ delta) :
    Price (c 30) ((w x).stem.chart - (w 0).stem.chart) :=
  (hw.draw_step 0 hx).mono (by price [])

theorem matched {x} (hx : x ∈ delta) : (w x).stem.can.Matched (w 0).stem.can :=
  (hw.ready hx).matched hw.zero.ready ((hw.stem_near hx).mono (by price []))

theorem tilt_inv [ArcTheory] : Arc (fun x => (w x).s⁻¹) := by
  have a : Arc (fun x => (w x).s) := (Dye.arc_iff.mp hw.d).1
  by_cases hs : (w 0).s = 0
  · refine (Arc.const 0).congr fun x hx => ?_
    obtain ⟨_, _, e⟩ := hw.tilt hx
    rw [e, hs, zero_mul, inv_zero]
  obtain ⟨_, hp⟩ := exists_exact hs
  refine a.inv (fun x hx => ?_) hp.low
  obtain ⟨_, hu, e⟩ := hw.tilt hx
  rw [e]
  simpa using hp.price.mul hu.price

theorem pivot_arc [ArcTheory] [CellarTheory] [PressTheory]
    {b : K → Aux} {k : K → K} (ab : Arc b) (ak : Arc k)
    (fb : ∀ x ∈ delta, (b x).Fits (w x).stem.can false auxTop)
    (pb : ∀ x ∈ delta, Price (-c 35) (b x)) :
    Arc (fun x => (w x).pivot (b x) (k x)) := by
  have a : Arc (fun x => (w x).launch (b x)) :=
    (CellarTheory.travels le_rfl (fun _ => hw.ready) hw.stem (fun _ => hw.stem_near)).back le_rfl
      (fun x hx => (hw.good x hx).exact_top) fb ab pb
  have y : Arc (fun x => (w x).yaw (b x)) :=
    ((Aux.arc_iff.mp a).2.1 1 3).neg
  have g : Arc (fun x => (w x).push (b x) (k x)) :=
    ak.sub (PressTheory.travel le_rfl (fun _ => hw.ready) hw.stem (fun _ => hw.stem_near)
      (fun x hx => launch_fits (hw.good x hx) (fb x hx)) (Aux.arc_iff.mp a).1
      (fun x hx => (launch_price (hw.good x hx) (fb x hx) (pb x hx)).1))
  have c := (Dye.arc_iff.mp hw.d).2.2.2.2.2
  simp only [Blend.pivot, div_eq_mul_inv, ← inv_pow]
  exact (a.gadd ((y.mul hw.tilt_inv).gsmul (c 0))).gadd
    ((g.mul (hw.tilt_inv.pow _)).gsmul (c 1))

end Path

namespace Cue

variable [PressTheory]
variable {X R : Type} [Reps X R] {U : Set X} {z : X → Blend} {b : X → Aux} {k : X → K}
variable (h : ∀ x ∈ U, (z x).Cue (b x) (k x))
variable (lz : LiftsOn z U) (lb : Aux.Joint b U) (lk : LiftsOn k U)
include h lz lb lk

private theorem lifts :
    LiftsOn (fun x => (z x).s) U ∧
    LiftsOn (fun x => (z x).yaw (b x)) U ∧
    LiftsOn (fun x => (z x).push (b x) (k x)) U ∧
    ∀ {u v}, LiftsOn u U → LiftsOn v U →
      Aux.Joint (fun x => (z x).adjust (b x) (u x) (v x)) U := by
  have ld := joint lz (.const 0) (fun x hx => (h x hx).good)
  have launch : Aux.Joint (fun x => (z x).launch (b x)) U :=
    PaletteOK.back_joint (fun x hx =>
      let g := (h x hx).good; ⟨g.admits, g.road, g.mass⟩)
      (lifts_p lz) (lifts_t lz) (lifts_m lz) (.const 0) lb
      (fun x hx => (h x hx).price) (fun x hx => (h x hx).fits) _
  refine ⟨ld.s, ((launch.geo.apply _).apply _).neg, lk.sub ?_, ?_⟩
  · exact PressTheory.joint (fun x hx =>
      let c := h x hx; ⟨_, _, c.good.ready, launch_fits c.good c.fits⟩)
      ld.stem launch.y
      (fun x hx => let c := h x hx; (launch_price c.good c.fits c.price).1)
  · exact fun lu lv =>
      (launch.add ((ld.corner 0).smul lu)).add ((ld.corner 1).smul lv)

theorem pivot_joint (hs : ∀ x ∈ U, (z x).s ≠ 0) :
    Aux.Joint (fun x => (z x).pivot (b x) (k x)) U := by
  obtain ⟨s, y, g, a⟩ := lifts h lz lb lk
  exact a (y.div s hs) (g.div (s.pow 2) fun x hx => pow_ne_zero _ (hs x hx))

end Cue

end Blend

/-! ## Dividing through exact verticality at the sites

The pivot quotients are bounded and lift on the set where
`s ≠ 0`. We can prolong them liftably, keeping a bound;
on the axis **any** such value does for the pivot correction.
-/

section
omit [Palette]
open Ultra

private theorem prolong {U : Set Site} {f : Site → K} {p : ℝ} (hf : LiftsOn f U)
    (hp : ∀ i ∈ U, High p (f i)) :
    ∃ g, Lifts g ∧ Set.EqOn f g U ∧ ∀ i, Price p (g i) := by
  obtain ⟨F, hF⟩ := hf
  let G : Hy (ℝ → ℝ) := fun x => max (-stepR p) (min (F (round x)) (stepR p))
  have b (x : Hy ℝ) : Ev (|G x| ≤ stepR p) :=
    .of_forall (abs_le.mpr ⟨le_max_left .., max_le (neg_le_self (stepR_pos _).le) (min_le_right ..)⟩)
  let g (i : Site) := K.of (G (rep i))
  have h (i) : Reads (g i) (G (rep i)) :=
    (moderate_iff.mpr ⟨_, b (rep i)⟩).reads
  refine ⟨g, ⟨G, ?_⟩, ?_, fun i => Price.of_mon ((h i).abs.le (.mon p) (b (rep i)))⟩
  · intro i hi x hx
    exact (h i).congr (((Site.eq_ev (.rep i) hx).mp rfl).mono (by intro _ e; dsimp [G]; rw [e]))
  · intro i hi
    obtain ⟨hl, hu⟩ := abs_le.mp (hp i hi).abs_lt_mon.le
    have rr : Reads i (Int.cast (R := ℝ) (round (rep i))) :=
      round_reads i.int (.rep i)
    have t : Reads (f i) (F (round (rep i))) := hF hi rr
    have t' := (Reads.mon p).neg.max (t.min (.mon p))
    rw [min_eq_left hu, max_eq_right hl] at t'
    exact t'.uniq (h i)

private theorem site_quotient {U : Set Site} {f s : Site → K} {p q : ℝ}
    (lf : LiftsOn f U) (ls : LiftsOn s U)
    (hf : ∀ i ∈ U, PriceTilt p (s i) (f i)) (hle : q < p) :
    ∃ u, LiftsOn u U ∧ ∀ i ∈ U, Price q (u i) ∧ f i = s i * u i := by
  have h : LiftsOn (fun i => f i / s i) {i | i ∈ U ∧ s i ≠ 0} :=
    (lf.mono fun _ hi => hi.1).div (ls.mono fun _ hi => hi.1) (fun _ hi => hi.2)
  obtain ⟨u, lu, eu, pu⟩ := prolong (p := q) h (fun i hi => by
    obtain ⟨_, price, e⟩ := hf i hi.1
    rw [e, smul_eq_mul, mul_div_cancel_left₀ _ hi.2]
    exact price.high hle)
  refine ⟨u, lu.restrict _, fun i hi => ⟨pu i, ?_⟩⟩
  by_cases g : s i = 0
  · obtain ⟨_, _, e⟩ := hf i hi
    rw [e, g, zero_mul, zero_smul]
  rw [← eu ⟨hi, g⟩]
  exact (mul_div_cancel₀ _ g).symm

end

theorem Blend.Cue.select [Book] [Prime] [Through] [paint : PaletteOK]
    [FitTheory] [CellarTheory] [HighCellarTheory] [PressTheory] [ArcTheory]
    {U : Set Site} {z : Site → Blend} {b : Site → Aux} {k : Site → K}
    (h : ∀ i ∈ U, (z i).Cue (b i) (k i))
    (lz : LiftsOn z U) (lb : Aux.Joint b U) (lk : LiftsOn k U) :
    ∃ a, Aux.Joint a U ∧
      (∀ i ∈ U, (z i).Reply (b i) (k i) (a i)) ∧
      ∀ i ∈ U, (z i).s ≠ 0 → a i = (z i).pivot (b i) (k i) := by
  obtain ⟨s, y, g, a⟩ := Cue.lifts h lz lb lk
  obtain ⟨u, lu, eu⟩ := site_quotient (q := -c 38) y s
    (fun i hi => (h i hi).yaw_tilt) (by price [])
  obtain ⟨v, lv, ev⟩ := site_quotient (q := -c 38) g (s.pow 2)
    (fun i hi => (h i hi).push_tilt) (by price [])
  refine ⟨_, a lu lv, fun i hi =>
    (h i hi).adjust (eu i hi).1 (eu i hi).2 (ev i hi).1 (ev i hi).2, ?_⟩
  intro i hi hs
  rw [pivot, (eu i hi).2, (ev i hi).2, mul_div_cancel_left₀ _ hs,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]

end

/-!
# Local rows from paths

Reflecting proof (`isynth` station synthesis).

For paths through a dye, dilate back to the reference unit and obtain
a tangent vector. This gives directions of both response (to mass change)
and transmission (excursion retiming). We work throughout at generous
width; can narrow the result in applications.
-/

open ZoomCalc

open Mem Lock WGeo

section
variable [Zoom]

theorem path_near : ∀ᶠ x in nhdsZ (0 : K), x ∈ delta :=
  mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [PriceGroup Y]

theorem path_stop {f : K → Y} {y} (hd : HasDifZ f 0 1 y) {a} (e : ∀ x ∈ delta, f x = a) :
    y = 0 :=
  (hd.congr (g := fun _ => a) (path_near.mono e)).uniq (.const _)

end

private theorem joint_limit [Request] [Design] [Block] [Loom]
    {A R : Type} [Reps A R] {U : Set A} {f : A → Bud}
    (h : ∀ p, ∃ g : A → Bud, Bud.Joint g U ∧ ∀ x ∈ U, Price p (g x - f x)) :
    Bud.Joint f U := by
  choose g j k using h
  exact {
    lam := LiftsOn.limit fun p => ⟨_, (j p).lam, fun x hx => (k p x hx).1⟩
    b := LiftsOn.limit fun p => ⟨_, (j p).b, fun x hx => (k p x hx).2.1⟩
    w := LiftsOn.limit fun p => ⟨_, (j p).w, fun x hx => (k p x hx).2.2.1⟩
    W := LiftsOn.limit fun p => ⟨_, (j p).W, fun x hx => (k p x.1 hx).2.2.2.1 _⟩
    nu := LiftsOn.limit fun p => ⟨_, (j p).nu, fun x hx => (k p x hx).2.2.2.2.1⟩
    X := LiftsOn.limit fun p => ⟨_, (j p).X, fun x hx => (k p x.1 hx.1).2.2.2.2.2 _ _⟩
  }

namespace Blend

variable [Request] [Design] [Block] [Loom] [Palette]

def bill (z : Blend) : K := level z.p z.t z.m

/-- Back to the layout's unit. -/
def normed (z z₀ : Blend) : Bud := z.stem.toBud.dil (z.d.beta / z₀.d.beta)

def trail (w : K → Blend) (x : K) : Bud := (w x).normed (w 0)

/-- Sketch the infinitesimal path. -/
def sketch (w : K → Blend) : Aux := ⟨difZ (trail w) 0 1, 0, 0⟩

section
variable [Through]

structure Quiet (z : Blend) (p : ℝ) (a : Aux) : Prop where
  row : z.Row p a
  W : a.y.W = 0
  pkt : z.stem.pkt a = 0
  load : z.stem.dLoad a = 0

namespace Quiet
variable {z : Blend} {a b : Aux} {p q : ℝ}

theorem mono (h : z.Quiet p a) (hp : q ≤ p) : z.Quiet q a :=
  { h with row := h.row.mono hp }

variable [FitTheory] [CellarTheory] [PressTheory]

theorem smul (h : z.Quiet p a) {r : K} (hr : Price q r) : z.Quiet (q+p) (r • a) :=
  ⟨h.row.smul hr, by simp [h.W],
    by rw [h.row.pkt_smul, h.pkt, smul_zero],
    by rw [h.row.dLoad_smul, h.load, smul_zero]⟩

theorem add (h : z.Quiet p a) (g : z.Quiet p b) : z.Quiet p (a+b) :=
  ⟨h.row.add g.row, by simp [h.W, g.W],
    by rw [h.row.pkt_add g.row.toEntry, h.pkt, g.pkt, add_zero],
    by rw [h.row.dLoad_add g.row.toEntry, h.load, g.load, add_zero]⟩

end Quiet
end

variable [Through] [Book] [Prime] [paint : PaletteOK]
include paint

namespace Good

variable {z : Blend} (h : z.Good)
include h

theorem air : z.stem.toBud.Air :=
  ⟨_, _, _, _, h.ready.deck, le_rfl, h.ready.fits⟩

theorem buffered : z.stem.can.Buffered false auxTop := h.ready.deck.buffered le_rfl

theorem plain [FitTheory] : z.stem.X.Plain := h.ready.fits.X.plain h.buffered

theorem cash : Price (-c 34) z.stem.toBud :=
  h.ready.price.1.mono (by price [])

theorem ne : z.d.beta ≠ 0 := (h.run 0).beta_pos.ne'

theorem sky [CellarTheory] : Bud.Sky z.stem.can false auxTop :=
  CellarTheory.sky h.ready.deck le_rfl

end Good

namespace Path

variable {w : K → Blend} (h : Path w) {x : K}
include h

theorem beta : Arc (fun x => (w x).d.beta) :=
  (Dye.arc_iff.mp h.d).2.2.2.2.1

theorem beta_step (hx : x ∈ delta) :
    Price 2000 ((w x).d.beta - (w 0).d.beta) :=
  let d := (h.good _ hx).lip h.zero (h.port _ hx) (h.step _ hx) 0
  d.2.2.2.2.1.mono (by price [])

theorem mild (hx : x ∈ delta) : Bud.Mild ((w x).d.beta / (w 0).d.beta) := by
  rw [Bud.Mild, div_sub_one h.zero.ne, div_eq_mul_inv]
  exact ((h.beta_step hx).mul (h.zero.run 0).beta_inv).mono (by norm_num)

theorem beta_inv [ArcTheory] : Arc (fun x => (w x).d.beta⁻¹) := by
  refine h.beta.inv_of_price_sub (fun _ => h.beta_step) ?_
  have l := (h.zero.run 0).beta_inv.inv (inv_ne_zero h.zero.ne)
  rw [inv_inv] at l
  exact l.mono (by norm_num)

theorem flat [FitTheory] (hx : x ∈ delta) :
    (w x).stem.toBud.Fits (w 0).stem.can false auxTop :=
  (h.ready hx).fits.transport (h.good _ hx).buffered h.zero.buffered (h.matched hx)

section
variable [CellarTheory]

theorem normed_arc [FitTheory] {a : K → K} (ha : Arc a)
    (m : ∀ x ∈ delta, Bud.Mild (a x)) :
    Arc (fun x => (w x).stem.toBud.dil (a x)) :=
  h.zero.sky.arc_dil (fun _ => h.flat) h.stem.1 (fun _ hx => (h.good _ hx).cash) ha m

private theorem ball [FitTheory] :
    Engine.ArcBall (Wallet.mk _ h.zero.sky.cash) (-c 35) (trail w) := by
  constructor
  · apply h.normed_arc _ (fun _ => h.mild)
    simp only [div_eq_mul_inv]
    exact h.beta.mul (.const _)
  intro x hx
  exact ⟨h.zero.sky.dil (h.flat hx) (h.mild hx),
    ((CellarTheory.solo (h.good _ hx).air).dil_price
      (h.good _ hx).cash (by price []) (h.mild hx)).mono (by price [])⟩

theorem trail_tip (hx : x ∈ delta) :
    (trail w x).Tilt (-c 35) (w 0).s (w 0).d.wind := by
  have hz := h.good x hx
  have sharp := hz.sharp 0 false top_mem_acres
  have r := hz.sky.tilt (by price []) hz.ready.fits hz.cash sharp.tip
    (fun ht => sharp.turn_fit ht le_rfl hz.ready.deck.tier hz.ready.fits)
  have t := r.2.2 (h.mild hx)
  rw [← hz.wind h.zero (h.port _ hx) 0 0]
  obtain ⟨a, ha, e⟩ := h.tilt hx
  intro θ
  obtain ⟨v, hv, f⟩ := t θ
  refine ⟨_, (ha.price.smul hv).mono (by price []), f.trans ?_⟩
  rw [e, mul_smul]

end

/-! ## Equations along the trail -/

theorem w_eq (hx : x ∈ delta) : (trail w x).w = (w 0).stem.w := by
  have hz := h.good _ hx
  simp only [trail, normed, Bud.dil]
  rw [(hz.run 0).w, (h.zero.run 0).w, ← mul_smul, inv_div, div_mul_cancel₀ _ hz.ne]

theorem bill_eq (hx : x ∈ delta) :
    (trail w x).b + (w x).m * gasH (w 0).d.beta = (w x).bill := by
  have hz := h.good _ hx
  change (w x).stem.b - (w x).stem.σ * K.log ((w x).d.beta / (w 0).d.beta) + _ =
    (w x).stem.b + (w x).m * gasH (w x).d.beta
  have m := (mon_pos Vv).ne'
  have gas (a : K) (ha : a ≠ 0) :
      gasH a = K.log 2 - (K.log (mon Vv) + K.log a) - const0 := by
    rw [gasH, K.log_div (by norm_num) (mul_ne_zero m ha), K.log_mul m ha]
  rw [(hz.run 0).mass, K.log_div hz.ne h.zero.ne, gas _ hz.ne, gas _ h.zero.ne]
  ring

theorem trail_zero [SingleTheory] : trail w 0 = (w 0).stem.toBud := by
  simp [trail, normed, h.zero.ne, Bud.dil, SingleTheory.moves.dil_one, K.log_one]

theorem mild' (hx : x ∈ delta) :
    Price 100 ((w x).d.beta / (w 0).d.beta - 1) :=
  Price.mono (h.mild hx) (by norm_num)

theorem stress_eq [CellarTheory] (hx : x ∈ delta) :
    (trail w x).stress = 0 := by
  rw [trail, normed, (CellarTheory.solo (h.good _ hx).air).stress_dil (h.mild hx),
    ((h.good _ hx).run 0).stress, mul_zero]

section
variable [SingleTheory] [FitTheory]

theorem G_eq [CellarTheory] (hx : x ∈ delta) :
    (trail w x).G = 0 := by
  have hz := h.good x hx
  have e := (SingleTheory.moves.dil (h.mild' hx)).smul 0 hz.plain
  simp only [zero_smul] at e
  rw [trail, normed, (CellarTheory.solo hz.air).G_dil (h.mild hx),
    hz.exact_top.solved, e, smul_zero]

theorem σ_eq (hx : x ∈ delta) : (trail w x).σ = (w x).m :=
  (SingleTheory.moments.mass_dil (h.mild' hx) _ (h.good _ hx).plain).trans
    ((h.good _ hx).run 0).mass

theorem ρ_eq (hx : x ∈ delta) : (trail w x).ρ = (w x).stem.ρ :=
  congrArg Trio.first (SingleTheory.moments.dil (h.mild' hx) _ (h.good _ hx).plain)

end

/-! ## Differentiation -/

variable [CellarTheory] [ArcTheory] [FitTheory]

theorem gradient : HasDifZ (trail w) 0 1 (sketch w).y :=
  h.ball.hasDifZ zero_mem_delta

theorem sketch_row : (w 0).Row (-c 35) (sketch w) where
  ready := ⟨_, h.zero.ready⟩
  fits := (h.ball.deriv.bound 0 zero_mem_delta).1
  price := Aux.price_iff.mpr ⟨(h.ball.deriv.bound 0 zero_mem_delta).2, .zero, .zero⟩
  tilt := ⟨Bud.Tilt.dif h.ball.arc (fun _ => h.trail_tip) zero_mem_delta h.gradient,
    fun _ => .zero, fun _ => .zero⟩
  w := path_stop (Bud.eye_w.hasDifZ h.gradient) (fun _ => h.w_eq)
  phase _ _ := rfl
  geo _ _ _ := rfl
  thin := rfl

theorem lam : (sketch w).y.lam = 0 :=
  path_stop (Bud.eye_lam.hasDifZ h.gradient) (fun _ hx => (h.ready hx).lam)

section
variable [HighCellarTheory] [SingleTheory]

private theorem chain :
    HasDifZ (Bud.G ∘ trail w) 0 1 ((w 0).stem.dG (sketch w).y) ∧
    HasDifZ (Bud.stress ∘ trail w) 0 1 ((w 0).stem.dLoad (sketch w)) ∧
    HasDifZ (Bud.σ ∘ trail w) 0 1 ((w 0).stem.dMass (sketch w)) ∧
    HasDifZ (Bud.ρ ∘ trail w) 0 1 ((w 0).stem.dRad (sketch w)) := by
  have q := HighCellarTheory.chain h.zero.ready.deck le_rfl
    (fun x hx => (h.ball.bound x hx).1)
    h.ball.arc (fun x hx => (h.ball.bound x hx).2)
    h.gradient
  rcases q with ⟨G, ρ, σ, stress, _⟩
  rw [h.trail_zero] at G ρ σ stress
  exact ⟨G, stress, σ, ρ⟩

theorem quiet : (w 0).Quiet (-c 35) (sketch w) where
  row := h.sketch_row
  W := path_stop (Bud.eye_W.hasDifZ h.gradient)
    (fun _ hx => ((h.good _ hx).run 0).field)
  pkt := by
    have e := path_stop h.chain.1 (fun _ => h.G_eq)
    rw [Stem.pkt, e]
    simp [Stem.cols, sketch]
  load := path_stop h.chain.2.1 (fun _ => h.stress_eq)

theorem mass : HasDifZ (fun x => (w x).m) 0 1 ((w 0).stem.dMass (sketch w)) :=
  h.chain.2.2.1.congr (path_near.mono fun _ => h.σ_eq)

theorem rad : HasDifZ (fun x => (w x).stem.ρ) 0 1 ((w 0).stem.dRad (sketch w)) :=
  h.chain.2.2.2.congr (path_near.mono fun _ => h.ρ_eq)

theorem due : HasDifZ (fun x => (w x).bill) 0 1 ((w 0).due (sketch w)) := by
  have m := h.mass.mul (.const (gasH (w 0).d.beta))
  rw [mul_zero, add_zero] at m
  exact ((Bud.eye_b.hasDifZ h.gradient).add m).congr (path_near.mono fun _ => h.bill_eq)

end

/-! ## Dependence on parameters -/

omit h

theorem sketch_arc {Z : K → K → Blend} (hz : ∀ x ∈ delta, Path (Z x))
    (hv : ∀ y ∈ delta, Path (fun x => Z x y)) :
    Arc (fun x => sketch (Z x)) := by
  have a (y) (hy : y ∈ delta) : Arc (fun x => trail (Z x) y) := by
    apply (hv y hy).normed_arc _ (fun x hx => (hz x hx).mild hy)
    simp only [div_eq_mul_inv]
    exact (hv y hy).beta.mul (hv 0 zero_mem_delta).beta_inv
  refine Aux.arc_iff.mpr ⟨Gauze.arc fun e => ?_, .const _, .const _⟩
  refine arc_of_hasDifZ (fun x hx => e.hasDifZ (hz x hx).gradient) ?_
  simpa using path_near.mono (fun y hy => e.arc (a y hy))

theorem sketch_joint {X R : Type} [Reps X R] {U : Set X} {Z : X → K → Blend}
    (hz : ∀ x ∈ U, Path (Z x))
    (l : ∀ y ∈ delta, LiftsOn (fun x => Z x y) U) :
    Aux.Joint (fun x => sketch (Z x)) U := by
  have d y hy := Blend.joint (l y hy) (.const 0)
    (fun x hx => (hz x hx).good y hy)
  have j (y) (hy : y ∈ delta) : Bud.Joint (fun x => trail (Z x) y) U :=
    (CellarTheory.joint (fun x hx => ((hz x hx).good y hy).air) (d y hy).stem.bud
      (fun x hx => ((hz x hx).good y hy).cash)).2.2.2
      ((d y hy).beta.div (d 0 zero_mem_delta).beta (fun x hx => (hz x hx).zero.ne))
      (fun x hx => (hz x hx).mild hy)
  refine ⟨joint_limit fun p => ?_, .const _, .const _⟩
  obtain ⟨q, hq⟩ := exists_gt (max 0 (p + c 35))
  obtain ⟨hq, hqp⟩ := max_lt_iff.mp hq
  have hm := ExactPrice.mon q
  refine ⟨_, ((j _ (hm.price.high hq)).sub (j 0 zero_mem_delta)).smul (.const (mon q)⁻¹), ?_⟩
  intro x hx
  have e := hm.low.inv.smul ((hz x hx).ball.second hq hm.price).2
  rw [smul_sub, inv_smul_smul₀ (mon_pos _).ne'] at e
  exact e.mono (by linarith only [hqp])

end Path
end Blend

namespace Blend

/-! ## Moving in mass -/

open Vapor (light)
variable [Request] [Design] [Block]

def Stay (m : K) : Prop := ∀ y, High 0 (y - m) → |y - 1| ≤ light / 2

namespace Stay
variable {x y : K}

theorem bound (h : Stay x) : |x - 1| ≤ light / 2 :=
  h _ (by rw [sub_self]; exact .zero)

theorem also (h : Stay x) (d : High 0 (y - x)) : Stay y :=
  fun z e => h z (sub_add_sub_cancel z y x ▸ e.add d)

theorem at_quarter (g : |x - 1| ≤ light / 4) : Stay x :=
  fun y d => (abs_sub_le y x 1).trans
    ((add_le_add (Anchor.tenth d) g).trans (by linarith only [Vapor.light_pos]))

theorem at_tenth (g : |x - 1| ≤ light / 10) : Stay x :=
  at_quarter (g.trans (by linarith only [Vapor.light_pos]))

theorem pond_mem (h : Stay x) : x ∈ pond := Anchor.pond_of h.bound

end Stay

/-- Differentiation step. -/
abbrev nib := mon (c 38)

theorem nib_ne : nib ≠ 0 := (mon_pos _).ne'

theorem nib_step {x} (hx : x ∈ delta) : Price (c 38) (x • nib) := by
  simpa only [zero_add] using (High.price hx).smul (ExactPrice.mon (c 38)).price

structure Safe (z : Blend) : Prop extends Good z where
  stay : Stay z.m

def shift (z : Blend) (x : K) : Blend := mk z.p z.t (z.m + x • nib)

theorem shift_zero (z) : shift z 0 = z := by rw [shift, zero_smul, add_zero]; rfl

variable {z : Blend}

theorem Safe.shift_good (h : Safe z) {x} (hx : x ∈ delta) : (z.shift x).Good := by
  refine ⟨h.admits, h.edge, h.time, (h.stay.also ?_).pond_mem⟩
  change High 0 (z.m + x • nib - z.m)
  rw [add_sub_cancel_left]
  exact (nib_step hx).high (by price [])

theorem Safe.shift_path (h : Safe z) : Path (shift z) where
  good _ := h.shift_good
  port _ _ := rfl
  arc := (Arc.const z.t).pair ((Arc.const _).add (.smul .id (.const _)))
  step x hx := by
    rw [shift_zero]
    change Price _ (z.t-z.t) ∧ Price _ (z.m + x • nib - z.m)
    rw [sub_self, add_sub_cancel_left]
    exact ⟨.zero, (nib_step hx).mono (by price [])⟩
  ratio _ _ := ⟨1, .one, (mul_one z.t).symm⟩

variable {w : K → Blend}

theorem Path.safe (h : Path w) (hz : Stay (w 0).m) {x} (hx : x ∈ delta) :
    Safe (w x) :=
  ⟨h.good _ hx, hz.also ((h.step _ hx).2.high (by price []))⟩

theorem Path.shift_family (h : Path w) (hz : Stay (w 0).m) {y} (hy : y ∈ delta) :
    Path (fun x => (w x).shift y) where
  good _ hx := (h.safe hz hx).shift_good hy
  port := h.port
  arc := h.arc.fst.pair (h.arc.snd.add (.const _))
  step x hx :=
    let d := h.step x hx
    ⟨d.1, by
      change Price _ ((w x).m + y • nib - ((w 0).m + y • nib))
      rw [add_sub_add_right_eq_sub]
      exact d.2⟩
  ratio := h.ratio

variable [Loom] [Palette]

def mover (z : Blend) : Aux := nib⁻¹ • sketch z.shift

variable [Through] [Book] [Prime] [paint : PaletteOK]
  [CellarTheory] [ArcTheory] [FitTheory]
include paint

theorem Path.mover_arc (h : Path w) (hz : Stay (w 0).m) :
    Arc (fun x => (w x).mover) :=
  (Arc.const _).gsmul (Path.sketch_arc (fun _ hx => (h.safe hz hx).shift_path)
    (fun _ => h.shift_family hz))

theorem mover_joint {X R : Type} [Reps X R] {U : Set X} {Z : X → Blend}
    (hz : ∀ x ∈ U, Safe (Z x)) (l : LiftsOn Z U) :
    Aux.Joint (fun x => (Z x).mover) U :=
  (Path.sketch_joint (fun x hx => (hz x hx).shift_path)
    fun _ _ => lifts_mk (lifts_p l) (lifts_t l) ((lifts_m l).add (.const _))).smul (.const _)

namespace Safe

variable (h : Safe z)
include h

theorem lam : z.mover.y.lam = 0 := by simp [mover, h.shift_path.lam]

variable [HighCellarTheory] [SingleTheory]

theorem shift_quiet : z.Quiet (-c 35) (sketch z.shift) := by
  simpa only [shift_zero] using h.shift_path.quiet

theorem quiet [PressTheory] : z.Quiet (-c 39) z.mover :=
  (h.shift_quiet.smul (ExactPrice.mon _).low.inv).mono (by price [])

theorem unit : z.stem.dMass z.mover = 1 := by
  have g := h.shift_path.mass
  rw [shift_zero] at g
  have j : HasDifZ (fun x : K => z.m + x • nib) 0 1 nib :=
    (hasDifZ_line_iff (f := fun x => x)).mpr .id
  exact (h.shift_quiet.row.dMass_smul nib⁻¹).trans
    ((congrArg (nib⁻¹ • ·) (g.uniq j)).trans (inv_mul_cancel₀ nib_ne))

theorem pay : z.due z.mover = difZ (level z.p z.t) z.m 1 := by
  have g := h.shift_path.due
  rw [shift_zero] at g
  have e : HasDifZ (level z.p z.t) z.m nib (z.due (sketch z.shift)) :=
    hasDifZ_line_iff.mp g
  have u := e.dir_smul nib⁻¹
  rw [smul_eq_mul, inv_mul_cancel₀ nib_ne] at u
  rw [due, mover, h.shift_quiet.row.due_smul, u.difZ]

end Safe

end Blend

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
