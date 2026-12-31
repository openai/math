module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Epoch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Sound
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Palette

/-!
# Pulse slots as submodules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]

variable {B : Budget R U}

section

variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable (G : Type) [AddCommGroup G]

/-- Slot as submodule. Under soundness, no span needed. -/
def Shape.slot (X : Shape B S) (a : U) (s : S) : Submodule E.R (Pulse B G) :=
  Submodule.span E.R (X.pulse G a s : Set (Pulse B G))

end

/-- Plain pulse slot. -/
abbrev Budget.slot (B : Budget R U) (E : Point) [Module E.R R]
    [B.toSpectrum.Resonates E] [B.FiniteLength E] (G : Type) [AddCommGroup G] (a : U) :
    Submodule E.R (Pulse B G) :=
  (Shape.flat B ℝ).slot E G a 0

variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable {G : Type} [AddCommGroup G]

namespace Shape

variable {X : Shape B S} {a b : U} {s t : S}

theorem slot_le {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T]
    {Y : Shape B T} {t : T}
    (h : X.pulse G a s ≤ Y.pulse G b t) : X.slot E G a s ≤ Y.slot E G b t :=
  Submodule.span_mono h

theorem map_mem_slot {H : Type} [AddCommGroup H] (f : G →+ H) {x : Pulse B G}
    (hx : x ∈ X.slot E G a s) :
    Color.mapLinear E B.quiet f x ∈ X.slot E H a s := by
  let g := Color.mapLinear E B.quiet f
  have h : X.slot E G a s ≤ (X.slot E H a s).comap g := by
    refine Submodule.span_le.mpr fun x hx => ?_
    change Color.map B.quiet f x ∈ X.slot E H a s
    exact Submodule.subset_span (Color.map_mem_part f hx)
  exact h hx

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

theorem Regular.slot_mono (h : X.Regular) (ha : a ≤ b) (hs : t ≤ s) :
    X.slot E G a s ≤ X.slot E G b t :=
  slot_le (h.pulse_mono ha hs)

theorem Regular.slot_le_budget (h : X.Regular) (a : U) (s : S) :
    X.slot E G a s ≤ B.slot E G a :=
  slot_le (h.pulse_le_budget G ..)

theorem Regular.slot_of_stable (h : X.Regular)
    (hc : E.Stable (X.cone .unit a s : Set R)) :
    (X.slot E G a s).toAddSubgroup = X.pulse G a s := by
  have ht : E.Stable (X.sensor a s : Set B.Trunc) := by
    intro m x hx
    rw [SetLike.mem_coe, h.mem_sensor, Spectrum.val_smul]
    exact hc m (h.mem_sensor.mp hx)
  let A := X.pulse G a s
  have hs : E.Stable (A : Set (Pulse B G)) := Color.part_stable E ht
  let L := hs.submodule A.zero_mem (fun {_} a {_} b => A.sub_mem a b)
  change (Submodule.span E.R (L : Set (Pulse B G))).toAddSubgroup = _
  rw [Submodule.span_eq]
  exact SetLike.coe_injective rfl

namespace Sound

variable (h : X.Sound E)
include h

theorem slot_add (a : U) (s : S) :
    (X.slot E G a s).toAddSubgroup = X.pulse G a s :=
  h.slot_of_stable (h.compact_family ..).stable

theorem mem_slot {x : Pulse B G} :
    x ∈ X.slot E G a s ↔ x ∈ X.pulse G a s := by rw [← h.slot_add]; rfl

theorem of_mem_slot {x : Label B.Trunc G} :
    Color.of B.quiet x ∈ X.slot E G a s ↔ X.Fits a s x :=
  h.mem_slot.trans h.of_mem_pulse

theorem sensor_compact (a : U) (s : S) :
    E.Compact (X.sensor a s : Set B.Trunc) := by
  have he : (X.sensor a s : Set B.Trunc) =
      Spectrum.Trunc.val ⁻¹' (X.cone .unit a s : Set R) :=
    Set.ext fun _ => h.mem_sensor
  rw [he]
  exact (B.toSpectrum.stone_trunc E (B.stone E)).preimage (B.stone E) (B.equiv_val E)
    (h.compact_family ..)

theorem pulse_compact [Finite G] (a : U) (s : S) :
    E.Compact (X.pulse G a s : Set (Pulse B G)) :=
  Color.compact_part G (B.toSpectrum.stone_trunc E (B.stone E)) (h.sensor_compact ..)

theorem slot_compact [Finite G] (a : U) (s : S) :
    E.Compact (X.slot E G a s : Set (Pulse B G)) := by
  have hs := h.pulse_compact (G := G) a s
  rw [← h.slot_add] at hs
  exact hs

theorem slot_length (a : U) (s : S) :
    E.length (X.slot E G a s) = E.size (X.pulse G a s) := by
  rw [E.length_submodule, ← h.slot_add]
  rfl

theorem lift_slot {H K : Type} [AddCommGroup H] [AddCommGroup K]
    (f : G →+ H) (g : H →+ K) (he : ∀ y, g y = 0 → y ∈ Set.range f)
    {y : Pulse B H} (hy : y ∈ X.slot E H a s)
    (hg : Color.mapLinear E B.quiet g y = 0) :
    ∃ x ∈ X.slot E G a s, Color.mapLinear E B.quiet f x = y := by
  obtain ⟨x,hx,hf⟩ := Color.lift_part f g he (h.mem_slot.mp hy) hg
  exact ⟨x,h.mem_slot.mpr hx,hf⟩

theorem slot_closed {d : U} {e : S} (hd : 0 ≤ d) (he : 0 ≤ e)
    {x : Pulse B G} (hx : ∀ ε : ℝ, 0 < ε → x ∈ X.slot E G (a + ε • d) (s - ε • e)) :
    x ∈ X.slot E G a s :=
  h.mem_slot.mpr <| h.pulse_closed hd he (fun ε hε => h.mem_slot.mp (hx ε hε))

end Sound
end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
