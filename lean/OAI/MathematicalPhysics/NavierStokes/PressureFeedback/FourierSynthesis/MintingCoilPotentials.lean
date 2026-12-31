module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FourierSynthesis.FourierIssueMechanism
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.PhaseRuleAndSignalFeed
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# Minting coil potentials (Paper III)

* `Land`, `cell`: placement on split coils, and onto the angles-space torus
* `unfurl`: corresponding potential at true phase
* `excursion`: persistence and disc regularity giving sharp spectral cutoffs
* `family_cell`: searching for a valid period lift by real representatives
* `registerStep`: final issue and reading of K scripts
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Rolling the coils onto the minting torus

Place the potential on the product of split-space with angles.
Use one true longitude period and further periodize in the
horizontal directions; the horizontal period exceeds in norm
the entire image of the disk. Thus placement is unambiguous,
and in the rooms equals placement with vertical period only.

Two reliefs both use this torus function; the second just samples
at angle zero. This allows using two different parts of the palette
in launch, for the two room regions (angle-dependent only in room A).
-/

namespace PressureFeedback.FourierSynthesis.Roll

open Hyperfinite hiding Ang
open Set LayerGeneration LaunchLabels FinalInsertion FinalInsertion.Gallery NonlinearStack Cadence
open Real (exp)
open Ticket (Seat L hat w Same per off)
open scoped FastCol Matrix.Norms.Elementwise Matrix

-- In each part use standing hypotheses; many of these helpers
-- don't need the full context. Only the final Step goes on export.

variable [p : Params] [Scale]

variable {x x' y z d : AsymptoticVector3} {θ : Ang} {ψ : Shape} {b : Bool}

lemma freq_norm [Master.Law] : ‖Master.freq‖ ≤ exp (p.B 836) :=
  (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr Master.Law.order.hi

section
wvariable Ticket Address Stage

def Alias (y z : AsymptoticVector3) : Prop :=
  ∀ j, ∃ k ∈ cInt, z j = y j + k * period j

def Land (y x : AsymptoticVector3) : Prop :=
  x ∈ disk ∧ Alias y (Ticket.hat x)

def bias (z : 𝓡) : Ang :=
  Stage.reed.phase (mk3 0 z) - Ticket.c z 0 • Master.freq

open Classical in
def cell (ψ : Shape) (y : AsymptoticVector3) (θ : Ang) : 𝓡 :=
  if h : ∃ x, Land y x then ψ (h.choose, θ + bias (h.choose 2)) else 0

def point (q : Tor) : AsymptoticVector3 := fun j => q (.inl j) * period j

def angles (q : Tor) : Ang := fun j => q (.inr j)

def draw (b : Bool) (ψ : Shape) (q : Tor) : 𝓒 :=
  cell ψ (point q) (if b then 0 else angles q)

/-- Actual split potential. We restrict horizontally to keep only
longitude aliases, and read with the true split carriers. -/
def unfurl (ψ : Shape) (y : AsymptoticVector3) :=
  if ‖hor y‖ ≤ ‖Ticket.w‖ then cell ψ y (y 0 • Master.freq) else 0

lemma draw_linear (b : Bool) (ψ φ : Shape) (c d : 𝓡) :
    draw b (c • ψ + d • φ) = c • draw b ψ + d • draw b φ := by
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, draw, cell]
  split <;> simp [Algebra.smul_def]

omit [Address] [Stage] in
lemma point_angle (q : Tor) (j : Plane) (t : 𝓡) :
    point (q + (Pi.single (.inr j) t : Tor)) = point q := by
  funext k
  simp [point]

omit p [Ticket] [Address] [Stage] in
lemma angles_angle (q : Tor) (j : Plane) (t : 𝓡) :
    angles (q + (Pi.single (.inr j) t : Tor)) =
      angles q + (Pi.single j t : Plane → 𝓡) := by
  funext k
  simp [angles, Pi.single_apply]

omit [Address] [Stage] in
lemma point_space (q : Tor) (j : Fin 3) (t : 𝓡) :
    point (q + (Pi.single (.inl j) t : Tor)) =
      point q + (Pi.single j (t * period j) : AsymptoticVector3) := by
  funext k
  by_cases e : k = j <;> simp [point, e, add_mul]

omit p [Ticket] [Address] [Stage] in
lemma angles_space (q : Tor) (j : Fin 3) (t : 𝓡) :
    angles (q + (Pi.single (.inl j) t : Tor)) = angles q := by
  funext k
  simp [angles]

lemma draw_quiet (q : Tor) (j : Plane) (t : 𝓡) :
    draw true ψ (q + (Pi.single (.inr j) t : Tor)) = draw true ψ q := by
  rw [draw, draw, point_angle, ite_eq_left rfl, ite_eq_left rfl]

section

omit [Address] [Stage]

lemma Alias.shift (h : Alias y z) (d : AsymptoticVector3) :
    Alias (y + d) (z + d) := by
  intro j
  obtain ⟨k, hk, e⟩ := h j
  exact ⟨_, hk, by rw [Pi.add_apply, e, add_right_comm, Pi.add_apply]⟩

lemma Alias.symm (h : Alias y z) : Alias z y := by
  intro j
  obtain ⟨k, hk, e⟩ := h j
  exact ⟨_, cInt.neg_mem hk, by rw [e]; ring⟩

lemma Alias.trans (h : Alias x y) (g : Alias y z) : Alias x z := by
  intro j
  obtain ⟨k, hk, e⟩ := h j
  obtain ⟨l, hl, f⟩ := g j
  exact ⟨_, cInt.add_mem hk hl, by rw [f, e]; ring⟩

lemma alias_same (h : Ticket.Same x y) : Alias x y := by
  intro j
  fin_cases j
  · exact ⟨_, cInt.zero_mem, by rw [zero_mul, add_zero]; exact congrFun h.1.symm 0⟩
  · exact ⟨_, cInt.zero_mem, by rw [zero_mul, add_zero]; exact congrFun h.1.symm 1⟩
  · exact h.2

end

omit p [Address] [Stage] in
lemma in_band {c} (a : Window y b c) (ne : c ≠ 0) : ‖hor y‖ ≤ ‖Ticket.w‖ := by
  have m (z : 𝓡) (h : |z| ≤ Ticket.w) : ‖z‖ ≤ ‖Ticket.w‖ :=
    (norm_abs_eq_norm _).symm.trans_le (norm_mono (abs_nonneg _) h)
  obtain ⟨l, r⟩ := a.room ne
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j; fin_cases j
  · change ‖y 0‖ ≤ _
    rw [← sub_add_cancel (y 0) (center Ticket.w b)]
    have e : ‖center Ticket.w b‖ ≤ ‖Ticket.w‖ := by cases b <;> simp [center]
    trop [m _ l, e]
  · exact m _ r

/-! ### Placement on coils -/

variable [Separated p]
wvariable Ticket.Seat AddressOK

omit [Stage] in
lemma norm_hat (hx : x ∈ disk) : ‖Ticket.hat x‖ ≤ ‖Ticket.w‖ := by
  have m := norm_mulVec_le (Ticket.L (x 2)) (hor x)
  unfold Ticket.hat
  rw [norm_mk3, max_le_iff]
  constructor
  · trop [m, (Seat.L_jet (x 2)).norm, (Seat.c_jet (AddressOK.axis hx)).norm,
      Seat.w_norm, AddressOK.narrow hx]
  · trop [norm_mono Seat.off_mem.1 Seat.off_mem.2,
      Seat.per_norm, Seat.w_norm,
      norm_le_pi_norm x 2, AddressOK.bound hx]

omit [Stage] in
lemma hor_hat (hx : x ∈ disk) : ‖hor (Ticket.hat x)‖ ≤ ‖Ticket.w‖ :=
  (norm_hor_le _).trans (norm_hat hx)

omit [Stage] [HarmonicTransfer.BufferedCylinder.Hall] [AddressOK] in
lemma Alias.same (h : Alias y z) (hy : ‖hor y‖ ≤ ‖Ticket.w‖) (hz : ‖hor z‖ ≤ ‖Ticket.w‖) :
    Ticket.Same y z := by
  refine ⟨?_, h 2⟩
  funext j
  obtain ⟨k, hk, e⟩ := h j.castSucc
  rw [period, ite_eq_right (by fin_cases j <;> decide)] at e
  have t : y j.castSucc = z j.castSucc := by
    by_contra ne
    have nk : k ≠ 0 := by rintro rfl; simp at e; exact ne e.symm
    have m (x : AsymptoticVector3) : ‖x j.castSucc‖ ≤ ‖hor x‖ := by
      fin_cases j
      · exact norm_le_pi_norm (hor x) 0
      · exact norm_le_pi_norm (hor x) 1
    have small : ‖z j.castSucc - y j.castSucc‖ ≤ ‖Ticket.w‖ := by trop [m z, m y, hy, hz]
    rw [e, add_sub_cancel_left] at small
    trop [Seat.w_norm, small, one_le_norm_int hk nk]
  fin_cases j <;> exact t

omit [Stage] in
lemma Land.eq (hx : Land y x) (hx' : Land y x') : x = x' :=
  Seat.inj hx.1 hx'.1 ((hx.2.symm.trans hx'.2).same (hor_hat hx.1) (hor_hat hx'.1))

lemma cell_eq (hx : Land y x) :
    cell ψ y θ = ψ (x, θ + bias (x 2)) := by
  have h : ∃ x, Land y x := ⟨_, hx⟩
  rw [cell, dite_eq_left h, h.choose_spec.eq hx]

lemma cell_periodic (h : Alias y z) : cell ψ y θ = cell ψ z θ := by
  by_cases p : ∃ x, Land y x
  · obtain ⟨x, hx⟩ := p
    have hz : Land z x := ⟨hx.1, h.symm.trans hx.2⟩
    rw [cell_eq hx, cell_eq hz]
  · have n : ¬ ∃ x, Land z x := by
      rintro ⟨x, hx⟩
      exact p ⟨x, hx.1, h.trans hx.2⟩
    rw [cell, dite_eq_right p, cell, dite_eq_right n]

section
wvariable Ticket.Align Issued

omit [Separated p] [Premiere] [Ticket.Seat] [HarmonicTransfer.BufferedCylinder.Hall] [AddressOK] in
/-- Pull the master phase on the disk back to its split carrier,
up to a bias depending only on longitude. -/
lemma formula (x : AsymptoticVector3) :
    Ticket.hat x 0 • Master.freq + bias (x 2) = Stage.reed.phase x := by
  have h : Stage.reed.axis (x 2) = longitude (x 2) := by rw [Issued.reed]; rfl
  have e : Stage.reed.axis (x 2) ⬝ᵥ hor x = (Ticket.L (x 2) *ᵥ hor x) 0 := by
    rw [h, Ticket.Align.theta]
    unfold longitude O2.rotate2
    rw [O2.proper_neg, O2.act2_dotProduct, inv_inv]
    simp [dotProduct, Fin.sum_univ_two]
  funext i
  rw [Ticket.hat, bias, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply]
  dsimp only [Master.Reed.phase, smul_eq_mul]
  rw [mk3_zero, Pi.add_apply, mk3_two, hor_mk3, dotProduct_zero, e]
  ring

lemma unfurl_eq (hx : x ∈ disk) (h : Ticket.Same (Ticket.hat x) y) :
    unfurl ψ y = atPhase ψ 0 x := by
  have n : ‖hor y‖ ≤ ‖Ticket.w‖ := h.1 ▸ hor_hat hx
  rw [unfurl, ite_eq_left n, cell_eq ⟨hx, (alias_same h).symm⟩,
    show y 0 = Ticket.hat x 0 from congrFun h.1.symm 0, formula, atPhase, add_zero]

end

/-! ### Room windows and probe price -/

section
wvariable Gates Zoned Room

/-- The two torus reads, windowed, recover the placed potential.
In room B the active script is angle-independent, so the second
torus function suffices there despite ignoring the carrier. -/
lemma window_print (p : Script ψ)
    {α β : 𝓡} (ha : Window y false α) (hb : Window y true β) :
    α * cre (draw false ψ (label y)) + β * cre (draw true ψ (label y)) = unfurl ψ y := by
  have hp : point (label y) = y := by
    funext j
    exact div_mul_cancel₀ _ (period_pos j).ne'
  simp only [draw, hp, Bool.false_eq_true, ↓reduceIte,
    show angles (label y) = y 0 • Master.freq from rfl, unfurl]
  split
  swap
  · rename_i n
    have a : α = 0 := not_not.mp (fun v => n (in_band ha v))
    have b : β = 0 := not_not.mp (fun v => n (in_band hb v))
    rw [a, b, zero_mul, zero_mul, zero_add]
  rename_i n
  by_cases h : ∃ x, Land y x
  swap; · simp [cell, h]
  obtain ⟨x, hx⟩ := h
  simp only [cell_eq hx]
  have g := (hx.2.same n (hor_hat hx.1)).1
  have e₀ : y 0 = Ticket.hat x 0 := congrFun g 0
  have e₁ : y 1 = Ticket.hat x 1 := congrFun g 1
  have low : 0.41 * Ticket.w ≤ 0.8 * w := by linarith only [Seat.w_pos]
  have disj (a : α ≠ 0) (b : β ≠ 0) : False := by
    have x := (abs_le.mp (ha.room a).1).2
    have z := (abs_le.mp (hb.room b).1).1
    simp [center] at x z
    linarith only [x, z, Seat.w_pos]
  by_cases a : x ∈ Azone
  · obtain ⟨l, r⟩ := Seat.A_pos hx.1 (Zoned.a_inner a).2
    rw [← e₀] at l; rw [← e₁] at r
    have v := ha.plateau (by simpa [center] using l.trans low) (r.trans low)
    have z : β = 0 := not_not.mp (disj (by simp [v]))
    simp [v, z]
  have q := p.quiet (x := x) (fun h => a h.2)
  rw [q _ (0 + bias (x 2))]
  by_cases t : ψ (x, 0 + bias (x 2)) = 0
  · rw [t]; simp
  obtain ⟨l, r⟩ := Seat.B_pos hx.1
    (Zoned.b_eq.subset (Or.resolve_left (p.shelf t).2 a)).2
  rw [← e₀] at l; rw [← e₁] at r
  have v := hb.plateau (l.trans low) (r.trans low)
  have z : α = 0 := not_not.mp (fun a => disj a (by simp [v]))
  simp [v, z]

variable (hp : Script ψ)
include hp

omit [Premiere] [Ticket.Seat] [HarmonicTransfer.BufferedCylinder.Hall] [AddressOK] [Zoned] in
lemma draw_bound (q : Tor) : ‖draw b ψ q‖ ≤ exp (p.B 855) := by
  simp only [draw]
  unfold cell
  split
  · simp
    exact (hp.jet _).norm.trans (by trop [])
  · simp [Real.exp_nonneg]

omit [Zoned] in
lemma draw_periodic (j) :
    Function.Periodic (draw b ψ) (Pi.single j 1) := by
  intro q
  cases j with
  | inr j =>
    simp only [draw, point_angle, angles_angle]
    unfold cell
    split_ifs <;> try rfl
    rw [add_right_comm, hp.period]
  | inl j =>
    rw [draw, point_space, angles_space, ← cell_periodic (y := point q)]
    · rfl
    · intro k
      by_cases e : k = j
      · exact ⟨_, cInt.one_mem, by simp [e]⟩
      · exact ⟨_, cInt.zero_mem, by simp [e]⟩

omit [Zoned] in
lemma draw_probe (q : Tor) {k : 𝓡} (hk : k ∈ cInt) (ne : k ≠ 0) :
    let a := pcf 1 (fun t => draw b ψ (q + (Pi.single (.inr 18) t : Tor))) k
    (1 < |k| → a = 0) ∧ ‖a‖ ≤ exp (p.B 855 - p.B 900 / 2) := by
  cases b
  swap
  · simp only [draw_quiet, pcf_const one_ne_zero _ hk, ite_eq_right ne]
    simp [Real.exp_nonneg]
  simp only [draw, point_angle, angles_angle, Bool.false_eq_true, ↓reduceIte]
  by_cases e : ∃ x, Land (point q) x
  · obtain ⟨x, hx⟩ := e
    simp only [cell_eq hx, add_right_comm (angles q) _ (bias (x 2))]
    obtain ⟨m, b⟩ := hp.probe (x, angles q + bias (x 2)) trivial
    exact ⟨m.high hk, (m.nonzero b hk ne).trans (by trop [])⟩
  · simp only [cell, dite_eq_right e, map_zero, pcf_const one_ne_zero 0 hk]
    simp [Real.exp_nonneg]

end

/-!
## Excursions on a coil

Pull a short line in split coordinates back through a coil.
The whole open unit disc stays on this same coil when
* moving horizontally at the larger spectral width (then the pullback
  line and offset are affine), or
* moving with longitude but at a tiny width. Then every component
  is disc-analytic and moves very little even against the fastest
  payload observer.

Here stays means on its natural longitude and horizontal aliases.
We allow an angular line to be added as well. We record persistence
and analyticity of the payload in these moves. The persistence implies
a corresponding persistence of the region off all coils.
-/

open Metric

/-- Inverse of a single coil (given the period representative). -/
def back (z : AsymptoticVector3) : AsymptoticVector3 :=
  let t := z 2 - Ticket.off
  mk3 ((Ticket.L t)ᵀ *ᵥ (hor z - Ticket.c t)) t

omit [Stage] [Separated p] [HarmonicTransfer.BufferedCylinder.Hall] [AddressOK] in
lemma back_hat (x) : back (Ticket.hat x) = x := by
  simp only [back, Ticket.hat, mk3_two, add_sub_cancel_right,
    hor_mk3, Matrix.mulVec_mulVec, Seat.ortho, Matrix.one_mulVec, mk3_hor]

omit [Stage] [Separated p] [HarmonicTransfer.BufferedCylinder.Hall] [AddressOK] in
lemma hat_back (z) : Ticket.hat (back z) = z := by
  simp only [back, Ticket.hat, mk3_two, sub_add_cancel, hor_mk3, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (Seat.ortho _), Matrix.one_mulVec, mk3_hor]

abbrev wide := exp (-(0.980 * p.B 800))
abbrev tiny := exp (-p.B 855)
abbrev slim := exp (-p.B 855.1)

variable {u : Ang}

wvariable GridOK Zoned Issued Location Gates Master.Law

omit [Ticket] [Premiere] [Ticket.Seat] [AddressOK] [Marker]
  [Zoned] [LaunchDepth.Cabinet] [Issued] [Master.Law] in
lemma cap_dirs (h : ‖hor d‖ ≤ wide) (v : ‖d 2‖ ≤ tiny)
    (a : ∀ j, ‖u j‖ ≤ exp (-capLog (.inr j))) : (d, u) ∈ (flag false).dirs := by
  refine flag_cap ⟨h.trans (by unfold FinalInsertion.width; trop []), v.trans (by trop [])⟩
    (da_cap fun i => (a i).trans ?_)
  rw [Location.norm_da, capLog]
  unfold FinalInsertion.width
  split
  · subst i
    rw [ite_eq_left le_rfl]
    trop []
  split <;> split <;> trop []

omit [Ticket] [Premiere] [Ticket.Seat] [AddressOK] [Marker]
  [Zoned] [LaunchDepth.Cabinet] [Issued] [Master.Law] in
lemma tiny_dirs : Metric.closedBall 0 tiny ⊆ (flag false).dirs := by
  rintro ⟨d, u⟩ h
  rw [mem_closedBall_zero_iff, Prod.norm_def] at h
  obtain ⟨hd, hu⟩ := max_le_iff.mp h
  refine cap_dirs ((norm_hor_le _).trans (hd.trans (by trop [])))
    ((norm_le_pi_norm _ _).trans hd) fun j => (norm_le_pi_norm _ _).trans (hu.trans ?_)
  rw [capLog]; split_ifs <;> trop []

def Moves (d : AsymptoticVector3) (u : Ang) : Prop :=
  (‖d‖ ≤ wide ∧ d 2 = 0 ∧ ∀ j, ‖u j‖ ≤ exp (-capLog (.inr j))) ∨
    (‖d‖ ≤ slim ∧ ‖u‖ ≤ slim)

def Excursion (ψ : Shape) (x d : AsymptoticVector3) (u : Ang) : Prop :=
  ∃ X : 𝓡 → AsymptoticVector3,
    (∀ t, ‖t‖ < 1 → X t ∈ disk ∧ Ticket.hat (X t) = Ticket.hat x + t • d) ∧
    ∀ θ : Ang, Disc (fun t => ψ (X t, θ + t • u + bias (X t 2)))

def route (y : AsymptoticVector3) := (back y, bias (back y 2))

omit [Encore] [GridOK] [HarmonicTransfer.Material.Farm] [Zoned] [Room] [Location] [Gates] in
/-- Uniform width on lines toward a tiny route change. -/
lemma route_disc (hx : x ∈ disk) (v : AsymptoticVector3) (hv : ‖v‖ ≤ tiny) :
    WDisc (route (Ticket.hat x)) (exp (p.B 855)) (fun t => route (Ticket.hat x + t • v)) := by
  have hz : ‖v 2‖ ≤ ‖Ticket.per‖ :=
    (norm_le_pi_norm v 2).trans (hv.trans (by trop [Seat.per_norm]))
  have axis (t : 𝓡) (ht : ‖t‖ < 1) : x 2 + t • v 2 ∈ Address.axial :=
    AddressOK.axial_margin (AddressOK.axis hx)
      (by rw [add_sub_cancel_left]; trop [Seat.per_norm, hz, ht])
  have op : IsOpen Address.axial :=
    Metric.isOpen_iff.mpr fun _ hx => ⟨_, zero_lt_one,
      fun _ h => AddressOK.axial_margin hx (mem_ball_iff_norm.mp h)⟩
  have dl := BDisc.of_cjet_line isOpen_univ Seat.L_regular (fun z _ => Seat.L_jet z)
    hz (x := x 2) (v := v 2) (fun _ _ => trivial)
  have dc := BDisc.of_cjet_line op Seat.c_reg (fun _ => Seat.c_jet) hz axis
  let Z := pair3.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝓡 AsymptoticVector2 𝓡)
  have rn : RegularOn (fun z => Stage.reed.phase (mk3 0 z)) Address.axial :=
    (Master.Law.works _ Issued.ready).reg.comp (RegularOn.id.clm Z) (fun _ _ => trivial)
  have dp := BDisc.of_cjet_line op rn
    (fun _ ht => axial_jet ((AddressOK.bound ht).trans (by trop [])))
    ((norm_le_pi_norm v 2).trans (hv.trans (by trop []))) axis
  let Y (t : 𝓡) := Ticket.hat x + t • v
  have dt : Disc (fun t => x 2 + t • v 2) := Disc.line _ _
  have dy : Disc Y := Disc.line _ _
  have e (t : 𝓡) : Y t 2 - Ticket.off = x 2 + t • v 2 := by
    simp [Y, Ticket.hat]; abel
  refine WDisc.of_bdisc (Disc.bdisc ?_ ?_) (by simp)
  · change Disc (fun t => route (Y t))
    simp only [route, back, mk3_two, e, bias]
    have dh := dl.disc.transpose.mulVec ((dy.map hor).sub dc.disc)
    exact ((dh.prodMk dt).map pair3.toContinuousLinearMap).prodMk
      (dp.disc.sub ((dc.disc.map (ContinuousLinearMap.proj 0)).smul (.const _)))
  · intro t ht
    change ‖route (Y t)‖ ≤ _
    have h : ‖Y t‖ ≤ ‖Ticket.w‖ := by unfold Y; trop [norm_hat hx, ht, hv, Seat.w_norm]
    have c := dc.norm_le ht
    simp only [route, back, mk3_two, e, bias, Prod.norm_def, norm_mk3, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply (norm_mulVec_le ..).trans
      rw [Matrix.norm_transpose]
      trop [dl.norm_le ht, h, c, norm_hor_le (Y t), Seat.w_norm]
    · have m := AddressOK.bound (axis t ht)
      simpa using m.trans (by trop [] : _ ≤ exp (p.B 855))
    · trop [dp.norm_le ht, c, Seat.w_norm,
        norm_le_pi_norm (Ticket.c (x 2 + t • v 2)) 0, freq_norm]

variable (hp : Script ψ)
include hp

open Matrix in
section

omit [Zoned]

lemma excursion (hx : x ∈ disk) (h : Moves d u) : Excursion ψ x d u := by
  rcases h with (⟨hn, he, hu⟩ | ⟨hn, hu⟩)
  · let v := (Ticket.L (x 2))ᵀ *ᵥ hor d
    let f := mk3 v 0
    have hv : ‖v‖ ≤ wide := by
      apply (norm_mulVec_le ..).trans
      rw [Matrix.norm_transpose]
      trop [(Seat.L_jet (x 2)).norm, norm_hor_le d, hn]
    have hf : ‖f‖ ≤ wide := by simpa [f] using hv
    have z (t : 𝓡) : (x + t • f) 2 = x 2 := by simp [f]
    refine ⟨fun t => x + t • f, fun t ht => ⟨AddressOK.margin hx ?_, ?_⟩, fun θ => ?_⟩
    · rw [add_sub_cancel_left]
      unfold wide at hf
      trop [hf, ht]
    · dsimp only
      rw [Ticket.hat, Ticket.hat, z, map_add, map_smul]
      have : Ticket.L (x 2) *ᵥ hor f = hor d := by
        simp only [f, v, hor_mk3, mulVec_mulVec, mul_eq_one_comm.mp (Seat.ortho _),
          one_mulVec]
      rw [mulVec_add, mulVec_smul, this]
      conv_rhs => rw [← mk3_hor d, he, ← mk3_smul, ← mk3_add, mul_zero, add_zero]
      rw [add_right_comm]
    · have fu : (f, u) ∈ (flag false).dirs := cap_dirs (by simpa [f] using hv)
        (by simp [f]; exact Real.exp_nonneg _) hu
      apply (BDisc.of_cjet_line isOpen_univ hp.reg (fun _ _ => hp.jet _) fu
        (x := (x, θ + bias (x 2))) (fun _ _ => trivial)).disc.congr
      intro t _
      dsimp only
      rw [z, add_right_comm θ (t • u)]
      rfl
  -- Tiny, all directions. The inverse lines now need not be straight,
  -- but even the full route (location and phase bias) stays tiny.
  let y (t : 𝓡) := Ticket.hat x + t • d
  have a : WDisc (route (Ticket.hat x)) tiny (fun t => route (y t)) := by
    have big := route_disc hx d (hn.trans (by trop []))
    refine ⟨big.center, big.disc, fun t ht => ?_⟩
    apply (WDisc.norm_sub_of_line (route_disc hx) (y := y t) ?_).trans
    · unfold y; rw [add_sub_cancel_left]; trop [hn, ht]
    · unfold y; rw [add_sub_cancel_left]; trop [hn, ht]
  rw [route, back_hat] at a
  refine ⟨fun t => back (y t), fun t ht =>
    ⟨AddressOK.margin hx ((a.fst.width ht).trans (by trop [])), hat_back _⟩, fun θ => ?_⟩
  have path := a.fst.prodMk ((WDisc.line θ (hu.trans (by trop [] : _ ≤ tiny))).add a.snd)
  exact (path.of_cjet (Real.exp_pos _) (hp.reg.mono (subset_univ _))
    (fun _ _ => (hp.jet _).mono_set tiny_dirs)).disc

lemma cell_disc (h : Moves d u) (θ : Ang) :
    Disc (fun t => cell ψ (y + t • d) (θ + t • u)) ∧
    ((¬ ∃ x, Land y x) →
      ∀ t : 𝓡, ‖t‖ < 1 → cell ψ (y + t • d) (θ + t • u) = 0) := by
  by_cases e : ∃ x, Land y x
  · refine ⟨?_, fun n => (n e).elim⟩
    obtain ⟨x, hx⟩ := e
    obtain ⟨X, hX, hD⟩ := excursion hp hx.1 h
    refine (hD θ).congr fun t ht => (cell_eq ⟨(hX t ht).1, ?_⟩).symm
    rw [(hX t ht).2]
    exact hx.2.shift _
  have off (t : 𝓡) (ht : ‖t‖ < 1) : cell ψ (y + t • d) (θ + t • u) = 0 := by
    rw [cell, dite_eq_right]
    rintro ⟨x, hx⟩
    obtain ⟨X, hX, _⟩ := excursion hp hx.1 h
    have ht' : ‖-t‖ < 1 := by simpa
    refine e ⟨X (-t), (hX _ ht').1, ?_⟩
    rw [(hX _ ht').2]
    simpa using hx.2.shift ((-t) • d)
  exact ⟨(Disc.const 0).congr fun t ht => (off t ht).symm, fun _ => off⟩

/-- Even the true carrier phase fits the slim angular budget on a
slightly narrower isotropic disc. Thus we can pass from torus
regularity to regularity of the actual placed potential. -/
lemma unfurl_disc (y d : AsymptoticVector3) (hd : ‖d‖ ≤ exp (-p.B 855.2)) :
    Disc (fun t => unfurl ψ (y + t • d)) ∧
    ((¬ ∃ x ∈ disk, Ticket.Same (Ticket.hat x) y) →
      ∀ t : 𝓡, ‖t‖ < 1 → unfurl ψ (y + t • d) = 0) := by
  have le (t : 𝓡) (ht : ‖t‖ < 1) : ‖hor (y + t • d)‖ ≤ ‖Ticket.w‖ ↔ ‖hor y‖ ≤ ‖Ticket.w‖ := by
    rw [map_add]
    have m : ‖hor (t • d)‖ ≤ ‖Ticket.w‖ := (norm_hor_le _).trans
      (by trop [Seat.w_norm, hd, ht])
    exact ⟨fun h => by simpa using um_sub h m, fun h => um_add h m⟩
  by_cases band : ‖hor y‖ ≤ ‖Ticket.w‖
  swap
  · have h t ht : unfurl ψ (y + t • d) = 0 := ite_eq_right ((le t ht).not.mpr band)
    exact ⟨(Disc.const 0).congr fun t ht => (h t ht).symm, fun _ => h⟩
  have m : Moves d (d 0 • Master.freq) :=
    .inr ⟨by trop [hd], by trop [norm_le_pi_norm d 0, hd, freq_norm]⟩
  obtain ⟨dsc, off⟩ := cell_disc hp (y := y) m (y 0 • Master.freq)
  have e (t : 𝓡) (ht : ‖t‖ < 1) : unfurl ψ (y + t • d) =
      cell ψ (y + t • d) (y 0 • Master.freq + t • d 0 • Master.freq) := by
    rw [unfurl, ite_eq_left ((le t ht).mpr band), Pi.add_apply, Pi.smul_apply, add_smul,
      smul_eq_mul, mul_smul]
  refine ⟨dsc.congr fun t ht => (e t ht).symm, fun out t ht => (e t ht).trans (off ?_ t ht)⟩
  rintro ⟨x, hx⟩
  exact out ⟨x, hx.1, hx.2.symm.same (hor_hat hx.1) band⟩

lemma unfurl_regular (ni : NearlyInternal (unfurl ψ)) : Regular (unfurl ψ) :=
  regular_of_line_disc (Real.exp_pos _) ni fun _ _ hd => (unfurl_disc hp _ _ hd).1

lemma unfurl_away (out : ¬ ∃ x ∈ disk, Ticket.Same (Ticket.hat x) y) :
    unfurl ψ =ᶠ[nhds y] 0 := by
  let t := cpowN (-1)
  filter_upwards [ball_mem_nhds y (Real.exp_pos (-p.B 856))] with z hz
  rw [show z = y + t • t⁻¹ • (z - y) by rw [smul_inv_smul₀ (cpowN_pos _).ne']; abel]
  exact (unfurl_disc hp y _ (by unfold t; trop [mem_ball_iff_norm.mp hz])).2 out t
    (by unfold t; trop [])

lemma draw_disc (q : Tor) (j : Ax) {v : 𝓡} (hv : ‖v‖ = exp (-capLog j)) :
    Disc (fun t => draw b ψ (q + (Pi.single j (t * v) : Tor))) := by
  let L := Algebra.linearMap 𝓡 𝓒
  cases j with
  | inr j =>
    cases b
    swap; · simp only [draw_quiet]; exact Disc.const _
    have hm : Moves 0 (Pi.single j v) := by
      left
      refine ⟨by simp [wide, Real.exp_nonneg], rfl, fun k => ?_⟩
      by_cases e : k = j
      · subst k; simpa using hv.le
      · simp [e, Real.exp_nonneg]
    apply Disc.map _ L.toContinuousLinearMap
    refine (cell_disc hp (y := point q) hm (angles q)).1.congr fun t _ => ?_
    rw [point_angle, angles_angle, smul_zero, add_zero, ← Pi.single_smul]
    rfl
  | inl j =>
    let d := (Pi.single j (v * period j) : AsymptoticVector3)
    have hm : Moves d 0 := by
      by_cases e : j = 2
      · right
        dsimp only [d]
        rw [capLog, ite_eq_left e] at hv
        rw [period, ite_eq_left e, Pi.norm_single]
        exact ⟨by trop [hv, Seat.per_norm], by simp [slim, Real.exp_nonneg]⟩
      · left
        refine ⟨?_, by simp [d, Ne.symm e], by simp [Real.exp_nonneg]⟩
        rw [capLog, ite_eq_right e] at hv
        dsimp only [d]
        rw [Pi.norm_single, period, ite_eq_right e]
        trop [hv]
    apply Disc.map _ L.toContinuousLinearMap
    refine (cell_disc hp (y := point q) hm (if b then 0 else angles q)).1.congr fun t _ => ?_
    dsimp only [d]
    rw [point_space, angles_space, smul_zero, add_zero, ← Pi.single_smul, mul_assoc]
    rfl

lemma relief_of_ni (b : Bool) (ni : NearlyInternal (draw b ψ)) : Relief b (draw b ψ) where
  ni := ni
  bound := draw_bound hp
  periodic := draw_periodic hp
  tail q _ hk hi := (draw_probe hp q hk (by rintro rfl; norm_num at hi)).1 hi
  probe q _ hk ne := (draw_probe hp q hk ne).2
  quiet := by rintro rfl; exact draw_quiet
  cutoff q j k hk hi := by
    refine pcf_cutoff_disc ?_ ?_ (v := cpowN (-capLog j)) (A := Real.exp (p.B 855)) ?_ hk ?_
    · apply ni.after
      refine (NearlyInternalOn.const _).add (NearlyInternalOn.pi fun l => ?_)
      by_cases e : l = j
      · simp only [e, Pi.single_eq_same]
        exact .id
      · simp only [Pi.single_eq_of_ne e]
        exact .const _
    · intro t
      dsimp only
      rw [Pi.single_add, ← add_assoc, draw_periodic hp j _]
    · intro x
      simp only [Pi.single_add, ← add_assoc]
      exact (draw_disc hp _ _ (norm_cpowN _)).bdisc fun _ _ => draw_bound hp _
    · trop [hi]

end

end

/-!
## Surveying viable landings. Final issue of the mint

We prove near-internality of the placed potential by a candidate search.
Try period aliases; run the explicit inverse on representatives;
reject if the estimated preimage is too large. Survey the script values
on surviving candidates (angle correction by true phase minus carrier).
Any actual landing has a viable representative. Conversely **any**
viable candidate with nonrapid value certifies itself: its proposed
preimage lies in the disk by support, hence its height is on the axial
set. Thus the inverse routine is correct there. It now suffices to
register a value near maximum in magnitude (or any value big enough).
-/

open Filter

section
omit p

omit [Scale] in
/-- Pick among a set of candidate values (allowing no selection). -/
private lemma exists_choice (s : Set ℝ) (B : ℝ) :
    ∃ v, (v = 0 ∨ v ∈ s) ∧ (|v| ≤ B → ∀ t ∈ s, |t| ≤ 2 * |v|) := by
  by_cases g : ∃ t ∈ s, B < |t|
  · obtain ⟨t, ht, h⟩ := g
    exact ⟨_, .inr ht, fun le => (h.not_ge le).elim⟩
  push Not at g
  let S := abs '' s
  have b : BddAbove S := ⟨B, by rintro _ ⟨_, h, rfl⟩; exact g _ h⟩
  by_cases p : ∃ t ∈ s, 0 < |t|
  · obtain ⟨t, h, hp⟩ := p
    have hs : |t| ∈ S := ⟨_, h, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hi⟩ := exists_lt_of_lt_csSup ⟨_, hs⟩
      (half_lt_self (hp.trans_le (le_csSup b hs)))
    exact ⟨_, .inr hv, fun _ _ hk => (le_csSup b ⟨_, hk, rfl⟩).trans (by linarith)⟩
  · push Not at p
    exact ⟨0, .inl rfl, fun _ t ht => by simpa using p t ht⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

private lemma ni_of_survey (F : X → 𝓡) (J : ∀ i, X₀ i → Set ℝ)
    (safe : ∀ {x Z v}, x ∈ S → Represents Z x → (Ev i, v i ∈ J i (Z i)) →
      Represents v (F x) ∨ Represents v (0 : 𝓡))
    (found : ∀ {x Z}, x ∈ S → Represents Z x → F x ≠ 0 →
      ∃ v, Represents v (F x) ∧ (Ev i, v i ∈ J i (Z i))) :
    NearlyInternalOn F S := by
  choose T hT using fun i x => exists_choice (J i x) 1
  refine ⟨T, ?_⟩
  intro Z x hx hZ
  let v i := T i (Z i)
  have cases' : Represents v (F x) ∨ Represents v (0 : 𝓡) := by
    have hor : Ev i, v i = 0 ∨ v i ∈ J i (Z i) :=
      Eventually.of_forall fun i => (hT _ _).1
    rcases holds_or.mp hor with z | m
    · exact .inr (Represents.zero.congr (z.mono fun _ => Eq.symm))
    · exact safe hx hZ m
  rcases cases' with h | h
  · exact h
  · rcases eq_or_ne (F x) 0 with e | ne
    · rw [e]; exact h
    · obtain ⟨u, hu, hm⟩ := found hx hZ ne
      have le : |F x| ≤ (fixed 2) * |(0 : 𝓡)| := by
        apply hu.abs.le ((represents_fixed _).mul h.abs)
        filter_upwards [h.abs.lt Represents.one (by simp), hm] with i hi hm
        exact (hT _ _).2 hi.le _ hm
      exact (ne (by simpa using le)).elim

end

variable [Separated p]
wvariable Ticket.Seat AddressOK Stage

abbrev R := Fin 3 → ℝ

/-- Inverse on representatives with extra guarantee: height is
always correct. -/
def Trace (f : ℕ → R → R) : Prop :=
  RepOn f back {z | z 2 - Ticket.off ∈ Address.axial} ∧
  ∀ {z : AsymptoticVector3} {Z : RepresentativeSequence R}, Represents Z z →
    Represents (fun i => f i (Z i) 2) (z 2 - Ticket.off)

omit [Separated p] [HarmonicTransfer.BufferedCylinder.Hall] [AddressOK] [Stage] in
lemma recorder : ∃ f, Trace f := by
  let t (z : AsymptoticVector3) := z 2 - Ticket.off
  have ht : NearlyInternal t := (NearlyInternalOn.id.apply _).sub (.const _)
  let s := {z | t z ∈ Address.axial}
  have u : NearlyInternalOn t s := ht.mono (subset_univ _)
  obtain ⟨g, hg⟩ : NearlyInternalOn (fun z => (Ticket.L (t z))ᵀ *ᵥ (hor z - Ticket.c (t z))) s :=
    (Seat.L_regular.ni.after u).transpose.mulVec
      ((NearlyInternalOn.id.clm hor).sub (Seat.c_reg.ni.comp u (fun _ h => h)))
  obtain ⟨l, hl⟩ := ht
  refine ⟨fun i z => ![g i z 0, g i z 1, l i z], ?_, fun h => hl trivial h⟩
  intro Z z hz hZ j
  fin_cases j
  · exact hg hz hZ 0
  · exact hg hz hZ 1
  · exact hl trivial hZ

structure Viable (f : ℕ → R → R) (i : ℕ) (y z : R) : Prop where
  bound : ‖z‖ ≤ fee 855 i
  guess : ‖f i z‖ ≤ fee 855 i
  shift (j) : ∃ k : ℤ, z j = y j + k * length i j

omit [Stage] in
/-- A genuine landing gives a viable candidate. -/
lemma finds {f} (hf : Trace f) {Y} (hY : Represents Y y) (hx : Land y x) :
    ∃ Z, Represents Z (Ticket.hat x) ∧ Represents (fun i => f i (Z i)) x ∧
      Ev i, Viable f i (Y i) (Z i) := by
  choose k hk eq using hx.2
  choose l hl using fun j => mem_cInt_iff.mp (hk j)
  let Z : RepresentativeSequence R := fun i j => Y i j + l j i * length i j
  have hz : Represents Z (Ticket.hat x) := by
    intro j; rw [eq]; exact (hY j).add (Represents.mul (hl j) (period_represents j))
  have h : Represents (fun i => f i (Z i)) x := by
    rw [← back_hat x]; apply hf.1 _ hz
    simpa [Ticket.hat] using AddressOK.axis hx.1
  refine ⟨_, hz, h, ?_⟩
  filter_upwards [hz.eventually_lt (r := p.B 855) (by trop [norm_hat hx.1, Seat.w_norm]),
    h.eventually_lt (r := p.B 855) (by trop [AddressOK.bound hx.1])] with i m n
  exact ⟨m.le, n.le, fun j => ⟨_, rfl⟩⟩

omit [Separated p] [Stage] in
/-- Viable candidates have Col preimages (outputs of the trace).
If these lie in the disk then it's an actual landing. -/
lemma found {f} (hf : Trace f) {Y Z} (hY : Represents Y y)
    (h : Ev i, Viable f i (Y i) (Z i)) :
    ∃ x z : AsymptoticVector3, Represents (fun i => f i (Z i)) x ∧ Represents Z z ∧
      (x ∈ disk → z = Ticket.hat x ∧ Land y x) := by
  obtain ⟨z, hz⟩ := (poly_iff_represents (X := AsymptoticVector3)).mp
    (Growth.of_le_scalePower (h.mono fun _ hi => hi.bound)).polyGrowth
  obtain ⟨x, hx⟩ := (poly_iff_represents (X := AsymptoticVector3)).mp
    (Growth.of_le_scalePower (h.mono fun _ hi => hi.guess)).polyGrowth
  refine ⟨_, _, hx, hz, fun hd => ?_⟩
  have a : z 2 - Ticket.off ∈ Address.axial :=
    (hx 2).eq (hf.2 hz) ▸ AddressOK.axis hd
  have e : Ticket.hat x = z := by rw [hx.eq (hf.1 a hz), hat_back]
  refine ⟨e.symm, hd, ?_⟩
  rw [e]
  intro j
  obtain ⟨k, hk⟩ := holds_exists.mp (h.mono fun _ hi => hi.shift j)
  refine ⟨(z j - y j) / period j, ⟨k, ?_⟩, ?_⟩
  · apply (((hz j).sub (hY j)).div (period_represents j) (period_pos j).ne').congr
    filter_upwards [hk, Represents.zero.lt (period_represents j) (period_pos j)] with i hi hp
    rw [hi, add_sub_cancel_left, mul_div_cancel_right₀ _ hp.ne']
  · rw [div_mul_cancel₀ _ (period_pos j).ne']
    abel

wvariable Issued Ticket.Align Master.Law Gates Zoned Room

def score (ψ : Shape) (θ : Ang) (x z : AsymptoticVector3) :=
  ψ (x, θ + (Stage.reed.phase x - z 0 • Master.freq))

omit [Master.Law] [Gates] [HarmonicTransfer.Material.Farm] [Zoned] [Room] in
lemma score_eq (hx : Land y x) : score ψ θ x (Ticket.hat x) = cell ψ y θ := by
  rw [cell_eq hx, score, ← formula, add_sub_cancel_left]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

omit [Zoned] in
lemma family_cell {ψ : X → Shape}
    (hp : ∀ x ∈ S, Script (ψ x))
    (ni : NearlyInternalOn (Function.uncurry ψ) (S ×ˢ univ)) :
    NearlyInternalOn (fun q : X × AsymptoticVector3 × Ang =>
      cell (ψ q.1) q.2.1 q.2.2) (S ×ˢ univ) := by
  obtain ⟨f, hf⟩ := recorder
  have phase := (Master.Law.works _ Issued.ready).reg.ni
  obtain ⟨F, hF⟩ : NearlyInternalOn (fun q : X × Ang × AsymptoticVector3 × AsymptoticVector3 =>
      score (ψ q.1) q.2.1 q.2.2.1 q.2.2.2) (S ×ˢ univ) := by
    have z : NearlyInternal (fun q : Ang × AsymptoticVector3 ×
      AsymptoticVector3 => q.2.2) := NearlyInternalOn.id.snd.snd
    exact ni.compRight (NearlyInternalOn.id.snd.fst.prod (NearlyInternalOn.id.fst.add
      ((phase.after NearlyInternalOn.id.snd.fst).sub ((z.apply 0).smul (.const _)))))
        (fun _ _ => trivial)
  apply ni_of_survey _ (fun i q => {v | ∃ z, Viable f i q.2.1 z ∧
    F i (q.1, q.2.2, f i z, z) = v})
  · intro q Q v hq hQ hv
    obtain ⟨Z, hZ⟩ := holds_exists.mp hv
    obtain ⟨vie, eq⟩ := holds_and.mp hZ
    obtain ⟨x, z, hx, hz, whereFrom⟩ := found hf hQ.snd.fst vie
    have val : Represents v (score (ψ q.1) q.2.2 x z) :=
      (@hF _ (q.1, q.2.2, x, z) ⟨hq.1, trivial⟩
        (hQ.fst.prod (hQ.snd.snd.prod (hx.prod hz)))).congr eq
    rcases eq_or_ne (score (ψ q.1) q.2.2 x z) 0 with e | ne
    · right; rwa [e] at val
    · left
      obtain ⟨rfl, l⟩ := whereFrom ((hp _ hq.1).shelf ne).1
      rwa [score_eq l] at val
  · intro q Q hq hQ ne
    by_cases hit : ∃ x, Land q.2.1 x
    · obtain ⟨x, land⟩ := hit
      obtain ⟨Z, hz, hx, vie⟩ := finds hf hQ.snd.fst land
      rw [← score_eq land]
      exact ⟨_, @hF _ (q.1, q.2.2, x, Ticket.hat x) ⟨hq.1, trivial⟩
        (hQ.fst.prod (hQ.snd.snd.prod (hx.prod hz))),
        vie.mono fun i vi => ⟨_, vi, rfl⟩⟩
    · simp [cell, hit] at ne

omit [Zoned] in
lemma family_draw {ψ : X → Shape}
    (hp : ∀ x ∈ S, Script (ψ x))
    (ni : NearlyInternalOn (Function.uncurry ψ) (S ×ˢ univ)) (b : Bool) :
    NearlyInternalOn (fun q : X × Tor => draw b (ψ q.1) q.2) (S ×ˢ univ) := by
  have i : NearlyInternal (fun q : Tor => q) := NearlyInternalOn.id
  have y : NearlyInternal point :=
    NearlyInternalOn.pi fun j => (i.apply (.inl j)).mul (.const _)
  have t : NearlyInternal (fun q => if b then 0 else angles q) := by
    cases b
    · exact NearlyInternalOn.pi fun j => i.apply (.inr j)
    · exact NearlyInternalOn.const 0
  exact ((family_cell hp ni).compRight (y.prod t) (fun _ _ => trivial)).ofReal

wvariable GridOK Location

omit [Zoned] in
lemma relief (hp : Script ψ) (b : Bool) : Relief b (draw b ψ) := by
  have f := family_draw (S := (univ : Set Tor)) (ψ := fun _ => ψ)
    (fun _ _ => hp) hp.reg.ni.liftRight b
  exact relief_of_ni hp b (f.holdLeft (mem_univ 0))

/-!
## Reading scripts

Issue by `block` on each of the two torus draws. The same real launch
panel as in the early cube (chosen **before** seeing the coil
potentials) now reads both blocks, giving `unfurl`.
-/

wvariable Seats Cache.Pins Built

def press (ψ : Shape) :=
  block false (draw false ψ) + block true (draw true ψ)

lemma trace_profile (hp : Script ψ) {Z} (hZ : Represents Z (press ψ)) {Y}
    (hy : VRep Y y) :
    Represents (fun i => VortexLayer.profile (Machine.spectrum i) (Machine.target i (Z i)) (Y i))
      (unfurl ψ y) := by
  obtain ⟨R, hR⟩ := lift_read Y
  obtain ⟨α, hα, ha⟩ := window hy false
  obtain ⟨β, hβ, hb⟩ := window hy true
  rw [Built.spectrum_eq, Built.target_eq, ← window_print hp ha hb,
    ← read_block (relief hp _) hy hR hα, ← read_block (relief hp _) hy hR hβ, ← map_add]
  exact hR trivial hZ

end PressureFeedback.FourierSynthesis.Roll

namespace PressureFeedback.FourierSynthesis

open Analysis.AsymptoticField LayerGeneration LaunchLabels FinalInsertion FinalInsertion.Gallery
open Roll NonlinearStack Cadence
open scoped FastCol

/-- The scripts (not just the plots producing them) can now go through Mint. -/
public theorem registerStep :
    WStep (GridOK Master.Law Location Zoned Issued Gates Ticket.Seat Ticket.Align
        AddressOK Seats Cache.Pins Built)
      (Register Issuable : Readable) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  let r : Register := ⟨press, unfurl⟩
  refine ⟨r, ⟨?_, ?_, ?_⟩, ⟨?_⟩⟩
  · intro ψ h
    rw [VR.bill, ← Real.exp_neg]
    exact um_add (norm_block (relief h _)) (norm_block (relief h _))
  · intro ψ φ h k c d _
    change press _ = _ • press _ + _ • press _
    unfold press
    rw [draw_linear, draw_linear,
      block_linear _ (relief h _).ni (relief k _).ni,
      block_linear _ (relief h _).ni (relief k _).ni,
      smul_add, smul_add]
    exact add_add_add_comm ..
  · intro _ _ _ _ _ h n
    exact (family_block false (family_draw h n false)).add
      (family_block true (family_draw h n true))
  · intro ψ h
    obtain ⟨Z, hZ⟩ := exists_represents (press ψ)
    have n : NearlyInternal (unfurl ψ) := ⟨fun i y =>
      VortexLayer.profile (Machine.spectrum i) (Machine.target i (Z i)) (WithLp.toLp 2 y),
      fun {Y} _ _ hy => trace_profile h hZ (Y := fun i => WithLp.toLp 2 (Y i)) hy⟩
    exact ⟨unfurl_regular h n, unfurl_eq, unfurl_away h,
      fun hz _ _ hy => trace_profile h hz hy⟩

end PressureFeedback.FourierSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
