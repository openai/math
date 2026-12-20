module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Tape

/-!
# Gates and reception

Through a duration at the distinguished prime, a gate is a deletion kernel
within a specialized strip; its tape image we call arrival. A generic tape
cut receives the gate when the arrival is contained in its specialization.

Service `Reception` supplies a least free tape cut receiving all gates at
the given score and width; with a rank upper bound for a coherent thread.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

namespace Drum
variable {W : Coh} [W.Here] (D : Drum W)

def gate (d : ℝ) (B : Box) (U : Strip W) (w s : ℝ) : W.C.Back.Cut :=
  D.bar D.p d B w (U w) ⊓ D.ker D.p d B w s

def arrival (d : ℝ) (B : Box) (U : Strip W) (w s : ℝ) : W.C.Back.Cut :=
  (D.v.bredArr d (D.bev B w)).map (D.gate d B U w s)

def Receives (B : Box) (U : Strip W) (w s : ℝ) (X : W.G.Back.Cut) : Prop :=
  ∀ d, 0 ≤ d → D.arrival d B U w s ≤ D.v.bar d (D.T w) X

/-- Receives gates on all slots. -/
structure Receiver (V : Thread W) (w s : ℝ) (X : W.G.Back.Cut) : Prop where
  free : W.Free (D.T w) X
  receives (B) : D.Receives B (V B) w s X

end Drum

class Reception : Prop where
  least {W : Coh} [W.Here] {D : Drum W} (h : D.Good) (V w s) :
    ∃ X, IsLeast {X | D.Receiver V w s X} X
  upper {W : Coh} [W.Here] {D : Drum W} (h : D.Good)
    {V a} (v : D.Coherent V a) {s} (hs : 0 < s) :
    ∃ X, D.Receiver V s s X ∧ len X ≤ D.ρ * s * a

namespace Drum
variable {W : Coh} [W.Here] {D : Drum W} (h : D.Good)
variable {d s u w : ℝ} {B : Box} {U V : Strip W}

theorem gate_le_bar (D : Drum W) (d B U w s) :
    D.gate d B U w s ≤ D.bar D.p d B w (U w) := inf_le_left

theorem gate_le_ker (D : Drum W) (d B U w s) :
    D.gate d B U w s ≤ D.ker D.p d B w s := inf_le_right

variable [BackAPI]
include h

omit h in
@[wt] theorem gate_le (D : Drum W) (d B U w s) :
    D.gate d B U w s ≤ (D.v.bred d (D.S B w)).full :=
  (D.gate_le_bar ..).trans (by wt)

namespace Good

@[wt] theorem arrival_le (d B U w s) :
    D.arrival d B U w s ≤ (D.v.bred d (D.T w)).full := by
  unfold arrival; wt

theorem gate_zero (d B U w) : D.gate d B U w 0 = ⊥ := by
  rw [gate, h.ker_zero h.p_mem, inf_bot_eq]

theorem gate_bot (hd : 0 ≤ d) (B w s) : D.gate d B ⊥ w s = ⊥ := by
  simp [gate, h.bar_bot _ hd]

theorem gate_mono (hd : 0 ≤ d)
    (y : V w ≤ (W.H (D.S B w)).full) (l : U w ≤ V w)
    (hs : 0 ≤ s) {t} (ht : s ≤ t) :
    D.gate d B U w s ≤ D.gate d B V w t :=
  inf_le_inf (h.bar_mono _ hd y l) (h.ker_mono _ _ _ _ hs ht)

theorem inf_gate (hd : 0 ≤ d)
    (y : V w ≤ (W.H (D.S B w)).full) (l : U w ≤ V w) (s) :
    D.bar D.p d B w (U w) ⊓ D.gate d B V w s = D.gate d B U w s := by
  rw [gate, ← inf_assoc, inf_eq_left.mpr (h.bar_mono _ hd y l), gate]

theorem arrival_zero (d B U w) : D.arrival d B U w 0 = ⊥ := by
  simp [arrival, h.gate_zero]

theorem arrival_bot (hd : 0 ≤ d) (B w s) : D.arrival d B ⊥ w s = ⊥ := by
  simp [arrival, h.gate_bot hd]

theorem arrival_mono (hd : 0 ≤ d)
    (y : V w ≤ (W.H (D.S B w)).full) (l : U w ≤ V w)
    (hs : 0 ≤ s) {t} (ht : s ≤ t) :
    D.arrival d B U w s ≤ D.arrival d B V w t :=
  Arr.map_mono _ (h.gate_mono hd y l hs ht)

end Good

namespace Stable
variable (x : D.Stable B U)
include x

theorem gate_p (hd : 0 ≤ d) (hu : u ≤ w)
    {t} (ht : 0 ≤ t) (hs : 0 ≤ s) (l : s ≤ w-u+t) :
    (D.v.bredArr d (D.bdel D.p B w u)).map (D.gate d B U w s) ≤
      D.gate d B U u t := by
  refine le_inf ((Arr.map_mono _ (D.gate_le_bar ..)).trans ?_) ?_
  · exact (W.extended D.p).map_bar hd (x.regular _).toBHost (x.regular _).toBHost
      (h.bdel_on ..) (x.p hu).le
  · exact (Arr.map_le_iff_le_comap (by wt)).mpr ((D.gate_le_ker ..).trans (by
      rw [D.v_eq, h.comap_ker _ _ _ hu ht]
      exact h.ker_mono _ _ _ _ hs l))

theorem arrival_p (hd : 0 ≤ d) (hu : u ≤ w)
    {t} (ht : 0 ≤ t) (hs : 0 ≤ s) (l : s ≤ w-u+t) :
    (D.v.bredArr d (D.btrim D.p w u)).map (D.arrival d B U w s) ≤
      D.arrival d B U u t := by
  rwₒ [arrival, ← Arr.map_comp, ← Place.bredArr_comp, h.btrim_bev, Place.bredArr_comp,
    Arr.map_comp]
  exact Arr.map_mono _ (x.gate_p h hd hu ht hs l)

variable [BackLocal]

theorem gate_q (hd : 0 ≤ d) (hu : u ≤ w) (s) :
    (D.v.bredArr d (D.bdel D.q B w u)).map (D.gate d B U w s) =
      D.gate d B U u s := by
  rwₒ [gate, ← h.comap_q_ker hd B hu, Arr.map_inf_comap,
    h.map_q_bar hd hu (x.regular _).toBHost, x.q hu, gate]

theorem arrival_q (hd : 0 ≤ d) (hu : u ≤ w) (s) :
    (D.v.bredArr d (D.btrim D.q w u)).map (D.arrival d B U w s) =
      D.arrival d B U u s := by
  rwₒ [arrival, ← Arr.map_comp, ← Place.bredArr_comp, h.btrim_bev, Place.bredArr_comp,
    Arr.map_comp, x.gate_q h hd hu, arrival]

theorem arrival_padding (hd : 0 ≤ d) (hs : 0 ≤ s) (hsu : s ≤ u) (huw : u ≤ w) :
    (D.v.bredArr d (D.btape.rev.put u w)).map (D.arrival d B U u s) =
      D.arrival d B U w s := by
  rw [← x.arrival_q h hd huw]
  have hu := hs.trans hsu
  refine h.map_padded _ _ hu huw (by wt) (le_bot_iff.mp ?_)
  rw [← h.arrival_zero d B U (w-u)]
  exact x.arrival_p h hd (sub_le_self w hu) le_rfl hs (by simpa using hsu)

theorem gate_slice (hd : 0 ≤ d) {a} (ha : 0 ≤ a) (hw : a+u ≤ w)
    {t} (ht : 0 ≤ t) (hs : 0 ≤ s) (l : s ≤ a+t) :
    (D.v.bredArr d (D.bslice B w a u)).map (D.gate d B U w s) ≤ D.gate d B U u t := by
  rwₒ [bslice, Place.bredArr_comp, Arr.map_comp, x.gate_q h hd hw]
  exact x.gate_p h hd (le_add_of_nonneg_left ha) ht hs (by simpa using l)

theorem mass_gate [DrumAPI] (w) (hs : 0 ≤ s) (hd : B.highDepth D.p s ≤ d) :
    W.bmass (D.gate d B U w s) = s * D.rate B U :=
  x.kernel h w hs hd

end Stable
end Drum
end OAI.NumberTheory.BSD.RADCOM.C14
