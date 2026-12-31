module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.TorqueAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.KindleAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marker
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Turn the finite marker

Apply Torque on the decks from Kindle.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Marker

open ArithmeticIntersections FundamentalCurve Join Twist Filter

section shutter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

def shutter (a : Shutters K) : Profile K :=
  (Pole.anchor (Shutters.depth a)).depth

lemma mass_shutter (a : Shutters K) : (shutter a).mass = -(Shutters K).width a := by
  simpa [shutter] using Pole.width_add_mass_depth (p := Pole.anchor (Shutters.depth a))
    ((Pole.anchor_nonneg _).mpr (Shutters.nonneg a))

lemma shutter_level (a : Shutters K) :
    ∀ᶠ F in atTop, OnLevel (LieQuotient.artin K F) (shutter a) := by
  filter_upwards [Shutters.levels a] with F h
  exact ((Pole.fits_anchor _).mpr h).depth

lemma shutter_top : shutter (⊤ : Shutters K) = 0 := by
  rw [shutter, Shutters.depth_top, map_zero]
  simpa using Pole.depth_pin (K := K) 0

lemma shutter_inf (a b : Shutters K) : shutter (a ⊓ b) = shutter a ⊔ shutter b := by
  rw [shutter,shutter,shutter,Shutters.depth_inf,← Pole.depth_sup]
  congr 1
  exact Prod.ext (sup_idem _).symm rfl

end shutter

section breadth

variable (μ : Type)

lemma breadth_high (N) : breadth 0 (high μ N) = bandVol (total μ N) := by
  simp only [breadth,bandVol,high,total,Pi.zero_apply,sup_idem,sub_zero,add_zero]
end breadth

variable {B : Base} {T : Tower B} [B.Valid] {d : Desire T} {μ : Type}

/-- A deck with markers. -/
structure Truck (d : Desire T) (μ : Type) where
  x : Deck d.markerLevel
  width : x.w = Pin.width d.pin
  c : Cartridge μ x.source.Cut
  tells : c.Tells UFrame.omega.ultra (Pin.width d.pin)
    (high μ d.N) (bandVol (total μ d.N))⁻¹
  tellsAt (f : Profile d.markerLevel.G) :
    c.TellsAt UFrame.omega.ultra (Pin.width d.pin)
      (high μ d.N) (bandVol (total μ d.N))⁻¹ (x.label.kernel x.w f) f.mass
  pin (p : Pin) : 0 < p → p.Through d.F →
    (c.pin p).ge 1 = kPin d.markerLevel x.label x.w p

theorem truck [KindleAPI] [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K]
    [Finite μ] [Nonempty μ] : Nonempty (Truck d μ) := by
  have pos : ∀ i, 0 < high μ d.N i := fun _ => span_pos d.pos
  have rat : ∀ i, ∃ x : ℚ, (x : ℝ) = high μ d.N i :=
    fun _ => ⟨_, by rw [high,span]; norm_cast⟩
  obtain ⟨t,l,c,h,hp⟩ := KindleAPI.exists_kindle T d.F d.pin_width_pos pos rat
  let x : Deck d.markerLevel := ⟨_,t,l,Pin.width d.pin,h.isTape,h.mult,h.uses⟩
  exact ⟨x,rfl,c,breadth_high .. ▸ h.tells,breadth_high .. ▸ h.tellsAt, hp⟩

namespace Truck

variable (t : Truck d μ)

def K (a : Shutters T.K) : t.x.source.Cut := t.x.ker (shutter a)

lemma pos : 0 ≤ t.x.w := t.width.symm ▸ d.pin_width_pos.le

lemma top : t.K ⊤ = ⊤ := by
  rw [K,shutter_top,Deck.ker,drop_zero]
  exact (t.x.valid.label.kernel_laws t.x.valid.tape t.pos).zero

variable [SecondCountableTopology T.K]

lemma meet {a b} (ha : OnLevel d.markerLevel (shutter a))
    (hb : OnLevel d.markerLevel (shutter b)) :
    t.K (a ⊓ b) = t.K a ⊓ t.K b := by
  rw [K,shutter_inf,Deck.ker,ha.drop_sup hb]
  exact (t.x.valid.label.kernel_laws t.x.valid.tape t.pos).sup ..

lemma tellsAtK {a} (ha : OnLevel d.markerLevel (shutter a)) :
    t.c.TellsAt UFrame.omega.ultra (Pin.width d.pin)
      (high μ d.N) (bandVol (total μ d.N))⁻¹ (t.K a) (-(Shutters T.K).width a) := by
  rw [← mass_shutter, ← ha.mass_drop]
  exact t.tellsAt _

omit [SecondCountableTopology T.K] in
lemma wire (p : WPin (Shutters T.K)) (hp : p.1 < d.pin) (hf : p.1.Through d.F) :
    (d.rawMarker t.x).w p = (t.c.pin (d.pin - p.1)).ge 1 ⊓ t.K p.2 := by
  rw [t.pin _ (sub_pos.mpr hp) (d.through.sub hf)]
  rfl

end Truck

variable {I : Type} {U : Filter I} {d : I → Desire T}

theorem strokes [SecondCountableTopology T.K]
    (h : Desire.Rises U d) (t : ∀ i, Truck (d i) μ) :
    Strokes U (fun i => (d i).N) (fun i => (d i).pin)
      (Shutters T.K) (fun i => ((d i).rawMarker (t i).x).w)
      (fun _ => UFrame.omega.ultra) (fun i => (t i).c) (fun i => (t i).K) where
  marker := h.N
  pin := tendsto_atTop.2 h.above_pin
  free := Eventually.of_forall fun _ => UFrame.omega_le_atTop
  tells := Eventually.of_forall fun i => (t i).tells
  tellsAt a := by
    filter_upwards [h.F.eventually (shutter_level a)] with i ha
    exact (t i).tellsAtK ha
  top := Eventually.of_forall fun i => (t i).top
  meet a b := by
    filter_upwards [h.F.eventually (shutter_level a), h.F.eventually (shutter_level b)]
      with i ha hb
    exact (t i).meet ha hb
  wire p := by
    filter_upwards [h.above_pin p.1, h.pin_width.eventually (eventually_gt_atTop (Pin.width p.1)),
      h.F.eventually p.1.eventually_galois] with i hi hw hf
    exact (t i).wire _ (hi.lt_of_ne (fun e => hw.ne (congrArg _ e))) hf

end Marker

open Marker

public theorem marker_of [KindleAPI] [TorqueAPI] : MarkerTorque := by
  intro B _ _ T _ _ I U d h μ _ _
  let t (i) : Truck (d i) μ := Classical.choice truck
  exact ⟨fun i => (t i).x, fun i => (t i).width, TorqueAPI.stage (strokes h t)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
