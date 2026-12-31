module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Digit
public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.IceCover

/-! # Digit matches the room window -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Studio Scale Amp
open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
variable (U : Zoom T.target) (W : D.Swivel dye) (R : Rates K)
variable (I : Batch)
variable (d : ℕ → (ℕ →₀ Pole K)) (w : HD I K)

namespace Braid

local notation "Z" => TanShift.zoom T U
local notation "A" => Cadre.Swivel.aura W (TanShift.zoom T U)
local notation "temp" => Zoom.ice U (troupe B T I d)
local notation "playdigit" => digit B T U W R I d w

variable {T U W R I d w}
variable (via : Digit.Viaduct)
variable (h : (W.aura (T.zoom U)).Shines R) (t : Backdrop T U W I d w)

local notation "qI" => Batch.troupeBatch I

include h t

lemma backdrop_high : ∀ᶠ n in uf.f, BoxHigh D.b (d n) :=
  (h.sheet qI t).quarto.mono fun n g => (g (I.first n)).high

lemma bass_qp : QP' (fun n => (B.bass (d n)).v) := by
  refine QP.mono ((qp_std B.C).mul (h.sheet qI t).qp) ?_ ?_
  · ultra; exact Eventually.of_forall fun _ => (B.bass _).v_nn
  ultra with n
  unfold sheetMass
  rw [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← boxVol_eq rfl,mul_left_comm]
  change _ ≤ _ * ((B.C:ℝ) * boxVol D.b (d n))
  rw [← B.bass_v]
  exact le_mul_of_one_le_left (B.bass _).v_nn (by exact_mod_cast Fintype.card_pos (α := I n))

lemma smudge_etch {r} (hr : 1 ≤ r) (v) :
    v ∈ ((h.gauge_etch (h.sheet qI t)).ball (A).T).b r ↔
    (A).T.Smudge (fun n s => {x | ∀ i,
      x i ∈ dye.onBox (mg n) (d n) s}) r v :=
  (h.gauge_etch (h.sheet qI t)).mem_b hr

include via in
lemma playing :
    Digit.OnPitch (h.rubbing qI t) temp (B.seatMap T U I d) (ticket T U I d) (U.hz _) :=
  via T U I _ _ _ _ (fun n => B.bass_ok (d n)) (fun n => B.bass_C (d n))
    (B.bass_qp h t) rfl (fun hr => smudge_etch h t hr)

lemma digit_eq {x} (hx : x ∈ temp room) :
    playdigit x =
    Digit.send (h.rubbing qI t) temp (B.seatMap T U I d) (ticket T U I d) (U.hz _) ⟨x,hx⟩ := by
  rw [digit,dite_eq_left (And.intro h (And.intro t hx))]

omit h t [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma ticket_rep (p : seats T U I d) : ∀ᶠ ω in (Z).env, ∀ i,
    (Z).rep (ticket T U I d p) ω i =
      (D.tower _).proj (mg _) ((Z).rep p ω i) :=
  ((Z).rep_lin (fun n => LinearMap.piMap fun _ : I n => (D.tower (d n)).proj (mg n)) p).mono
    fun _ g i => congrFun g i

include via

lemma ticket_match {z x p} (hz : Den z) (hx : x ∈ temp room)
    (hy : B.seatMap T U I d p - U.hz _ (z * drone) x ∈ temp z.intReal) :
    (h.rubbing qI t).Rep z (ticket T U I d p) (playdigit x) := by
  rw [B.digit_eq h t hx]
  exact (B.playing via h t).send_rep hz hy

lemma ticket_one {x p} (hx : x ∈ temp room)
    (hy : B.seatMap T U I d p - U.hz _ drone x ∈ temp 1) :
    (h.rubbing qI t).Rep 1 (ticket T U I d p) (playdigit x) :=
  B.ticket_match via h t Den.one hx (by rwa [intReal_one,one_mul])

lemma sparse_rep {x} (hx : x ∈ temp room)
    (hs : ∀ᶠ ω in U.env, ∀ i, i ≠ I.first _ → U.rep x ω i = 0) :
    ∃ v, (h.rubbing qI t).Rep 1 v (playdigit x) ∧
      ∀ᶠ ω in (A).T.env, ∀ i, i ≠ I.first _ → (A).T.rep v ω i = 0 := by
  have hx' : ∀ᶠ ω in U.env, ∀ i, i ≠ I.first _ → U.rep (U.hz _ drone x) ω i = 0 := by
    filter_upwards [hs,U.rep_hz drone.cls_rep x] with ω g e i hi
    rw [e,Pi.smul_apply,g i hi,smul_zero]
  obtain ⟨p,g,j⟩ := T.spread_round_sparse U I (fun n => B.bass (d n)) (fun _ => B.bass_C _)
    (B.bass_qp h t) (fun n i => i ≠ I.first n) _ hx'
  refine ⟨_,B.ticket_one via h t hx g,?_⟩
  change ∀ᶠ ω in (Z).env, ∀ i, i ≠ I.first _ → (Z).rep (ticket T U I d p) ω i = 0
  filter_upwards [j,ticket_rep p] with ω k e i hi
  rw [e,k i hi,map_zero]

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
