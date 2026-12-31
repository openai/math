module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ascent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.DoseError

/-! # Digit laws, via general viaduct -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

private structure Regular {R X Y : Type} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f : X → Y) (s : Submodule R X) : Prop where
  zero : f 0 = 0
  add {x y} : x ∈ s → y ∈ s → f (x+y) = f x + f y
  sub {x y} : x ∈ s → y ∈ s → f (x-y) = f x - f y
  smul (a : R) {x} : x ∈ s → f (a • x) = a • f x

private lemma regular_of {R X Y : Type} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] {f : X → Y} {s : Submodule R X}
    {g : s →ₗ[R] Y} (h : ∀ {x} (hx : x ∈ s), f x = g ⟨x,hx⟩) :
    Regular f s where
  zero := (h s.zero_mem).trans (map_zero g)
  add hx hy := by rw [h (s.add_mem hx hy),h hx,h hy]; exact map_add g ⟨_,hx⟩ ⟨_,hy⟩
  sub hx hy := by rw [h (s.sub_mem hx hy),h hx,h hy]; exact map_sub g ⟨_,hx⟩ ⟨_,hy⟩
  smul a _ hx := by rw [h (s.smul_mem a hx),h hx]; exact map_smul g a ⟨_,hx⟩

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

include h t in
private lemma regular : Regular (R := (A).Z.R) playdigit (temp room) :=
  regular_of (B.digit_eq h t)

include via

lemma dose_rep {a : HR} {z : HZ} (ha : QP a) (hz : QP (z.intReal - Q.intReal * a))
    {x v} (hx : x ∈ temp room) (hv : (h.rubbing qI t).Rep 1 v (playdigit x)) :
    (h.rubbing qI t).Rep Q ((A).T.hz _ z v)
      (playdigit (U.dose (B.troupe T I d) a x)) := by
  obtain ⟨p,g⟩ := (B.playing via h t).round (U.hz _ drone x)
  have r := B.ticket_one via h t hx g
  refine Window.dose_change ha hz r hv ?_
  have e : ticket T U I d ((Z).hz _ z p) = (A).T.hz _ z (ticket T U I d p) :=
    (Z).lin_hz (fun n => LinearMap.piMap fun _ : I n => (D.tower (d n)).proj (mg n)) z p
  have g' : B.seatMap T U I d ((Z).hz _ z p) -
      U.hz _ (Q * drone) (U.dose (B.troupe T I d) a x) ∈ temp Q.intReal := by
    rw [seatMap,T.spread_hz]
    exact U.dose_error _ ha hz hx g
  have m := B.ticket_match via h t den_Q (U.qp_dose_ice _ ha hx) g'
  rw [e] at m
  exact m

theorem digital : B.Digital T U W R I d w h t where
  surj y := by
    obtain ⟨x,g⟩ := (B.playing via h t).send_surj y
    exact ⟨x,x.property,(B.digit_eq h t x.property).trans g⟩
  ker hx := by
    rw [B.digit_eq h t hx]
    exact (B.playing via h t).send_ker
  zero := (regular B h t).zero
  add := (regular B h t).add
  sub := (regular B h t).sub
  smul := (regular B h t).smul
  rise t' l := B.digit_ascent via h t t' l
  rise_ice t' l := B.ascent_ice h t t' l
  round := (B.playing via h t).round
  rep := B.ticket_match via h t
  dose ha hz := B.dose_rep via h t ha hz
  sparse := B.sparse_rep via h t
  spread hr := T.spread_ice U I _ (fun _ => B.bass_C _) hr
  smudge hr := smudge_etch h t hr

theorem performing : B.Performing T U W R h := fun u => B.digital via h u

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
