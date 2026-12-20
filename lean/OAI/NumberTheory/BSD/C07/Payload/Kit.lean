module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coupled
public import OAI.NumberTheory.BSD.C07.Profile.Masks
public import OAI.NumberTheory.BSD.C07.Payload.Settings
import OAI.NumberTheory.BSD.C07.Profile.Rename
import OAI.NumberTheory.BSD.Prob.Label.Map

/-!
# Marked and masked systems in phase calibration

`Kit`, packet system with axis actions and phase labeling. These are the
building blocks of `Payload`. Also combine with `Studio`, `Portrait`.

We work in axial mode throughout; the widths that count are the positive
diagonal widths. We still ask compatibility on all widths to simplify
statements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]

/-- Vertical marked system with phase masks, in arity `κ`.
Calibration tests each index `i : κ` with the *same* label.
-/
structure Kit (S : ArithSys) (E : Geo) (G : PhaseGroup)
    (κ : Type) [Finite κ] where
  pkt : PacketSys S E κ
  act : Marks pkt E .E
  mask (A) : Masks (pkt.R A) G

variable {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ : Type} [Finite κ]

namespace Kit

variable (D : Kit S E G κ)

/-- The reference layer law; for valid systems it is the law for all
positive diagonal widths (we will deduce this, not assume it). -/
def law : LayerLaw G := (D.mask 1).law

/-- Validity includes compatibility between the masks and the vertical
system at generic fiber: preserving packets, wall and marker action, in
addition to base masks conditions (slot restrictions, radix, mass).
Local specialization properties and calibration are separate.
-/
structure Valid (K : ℝ) : Prop where
  pkt : D.pkt.Valid .axial 1 K
  act : D.act.Valid
  mask (A) : (D.mask A).Base (S.goodEnv E)
  mask_pkt (A B w v g d) :
    ((D.mask A).label B w).Preserves (ofDual (D.pkt.Y A B w v g d))
  mask_wall (p A C) :
    (D.mask A).Respects (D.mask C) ((D.pkt.D p).run A C).rf
  mask_act (i b A C) :
    (D.mask A).Respects (D.mask C) ((D.act i b).run A C).rf

namespace Valid

variable {D} {K : ℝ} (h : D.Valid K)

include h

theorem mono {K' : ℝ} (hle : K ≤ K') : D.Valid K' :=
  { h with pkt := h.pkt.mono hle }

theorem rho_one : (D.pkt.R 1).rho = 1 := by
  rw [h.pkt.rho, one_mul, (PktMode.width_one _).delta, Herm.delta_one, Rat.cast_one]

theorem rho_diag {a : κ → ℚ} (ha : ∀ i, 0 < a i) :
    (D.pkt.R (.diag a)).rho = widthProd a := by
  rw [h.pkt.rho, one_mul, (PktMode.width_diag _ a).delta,
    (Herm.pd_diag_iff.mpr ha).delta, cast_det_diag]

theorem rho_zero {A} (hA : ¬PktMode.axial.PD A) :
    (D.pkt.R A).rho = 0 := by
  rw [h.pkt.rho, one_mul, PktMode.delta_non_pd hA, Rat.cast_zero]

theorem all_of_diag {p : Herm κ ℚ → Prop}
    (ok : ∀ (a) (_ : ∀ i, 0 < a i), p (.diag a))
    (null : ∀ A, (D.pkt.R A).rho = 0 → p A) (A) : p A := by
  by_cases hA : PktMode.axial.PD A
  · have he := (PktMode.width_axial.mp hA.width).diag
    rw [← he]
    exact ok _ (Herm.pd_diag_iff.mp (by rw [he]; exact hA.pd))
  · exact null A (h.rho_zero hA)

end Valid

variable {H : PhaseGroup}

/-- Change the phase labeling by a measurable map, retaining the marked
system. -/
def map (f : G → H) (hf : Measurable f) : Kit S E H κ where
  pkt := D.pkt
  act := D.act
  mask A := (D.mask A).map f hf

theorem map_mask (f : G → H) (hf : Measurable f) (A) :
    (D.map f hf).mask A = (D.mask A).map f hf := rfl

theorem law_map (f : G → H) (hf : Measurable f) :
    (D.map f hf).law = D.law.map f hf := rfl

theorem Valid.map {D : Kit S E G κ} {K} (h : D.Valid K)
    (f : G → H) (hf : Measurable f) : (D.map f hf).Valid K where
  pkt := h.pkt
  act := h.act
  mask A := (h.mask A).map f hf
  mask_pkt A B w v g d := (h.mask_pkt A B w v g d).map (Z.measurable_remap hf)
  mask_wall p A C := (h.mask_wall p A C).map f hf
  mask_act i b A C := (h.mask_act i b A C).map f hf

end Kit

variable {D : Kit S E G κ} {K : ℝ}

namespace Studio

variable {η : Type} [Finite η] {Y Z J : Scope}

/-- The ambient paired module for a kit, at studio settings. -/
def pair (W : Studio κ η Y Z J) (D : Kit S E G κ) :
    Coupled S E E .E .E κ η Y Z J where
  pkt := D.pkt
  marks := D.act
  B := W.B
  w := W.w
  view := W.view
  z := W.z

theorem Valid.pair {W : Studio κ η Y Z J} (h : W.Valid) (hD : D.Valid K) :
    (W.pair D).Valid where
  packet := ⟨_, _, _, hD.pkt⟩
  marker := hD.act
  view := h.view
  geo := rfl
  uni := h.uni
  parts := h.parts

end Studio

namespace Portrait

/-- Ambient paired module in standard calibration settings. -/
abbrev pair (T : Portrait κ) (D : Kit S E G κ) := T.studio.pair D

theorem Valid.pair {T : Portrait κ} (h : T.Valid) (hD : D.Valid K) :
    (T.pair D).Valid :=
  h.studio.pair hD

variable (T : Portrait κ) (D : Kit S E G κ)

theorem pair_wt (a : κ → ℚ) (c : Unit → ℚ) :
    (T.pair D).wt a c = wt (a T.i) (c ()) := by
  rw [Coupled.wt, diagW_singleton]
  exact congrArg (· + (hAxis .E).w (c ())) (View.wt_one ..)

theorem pair_wt_fill (d c : ℚ) :
    (T.pair D).wt (T.fill d) (fun _ => c) = wt d c := by
  rw [pair_wt, fill_i]

theorem Valid.fit_fill {T : Portrait κ} (h : T.Valid) {d c : ℚ}
    (hd : 0 < d) (hc : 0 < c) : (T.pair D).Fit (T.fill d) (fun _ => c) :=
  ⟨h.studio.view.fit_fill (fun _ => hd), fun _ => hc⟩

end Portrait
end OAI.NumberTheory.BSD.C07
