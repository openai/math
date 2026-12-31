module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Deep
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Wage
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Reserve
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Nation
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Bead

/-!
# Pulling with reserve

At the basin depths (and those pulled back by wage), use IPC
through `Sticker.small` at width product infinitesimal. Thus
singleton summand classes come from the twist with reserve.
Combine with wage epicity.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

open Fabric HB _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

abbrev reward (x : ℕ) : HD I G := mark x Regen.wage

section
omit [Stabilizers G] [SecondCountableTopology G] [HasContact G]

theorem reward_waged (x : ℕ) : Waged x (reward x : HD I G) :=
  ⟨_,rfl,(map_zero _).ge.trans (HP.width_mono Regen.wage_nonneg), Regen.wage_pico.le⟩

theorem reward_laid (x : ℕ) : Laid I.all (reward x : HD I G) :=
  (Regen.wage_laid _).mark _

end

variable {p : Panel G} {E : Point} {X : Hull E I G}
variable {x z : ℕ} {d : HD I G} {S : Finset (Place ℚ)}

theorem Sounding.bank [ForestTheorem] (h : Sounding p x d)
    (ok : p.OK) (u : p.Use X.F) (ipc : Sticker p.P p.b X)
    (ne : x ≠ z) :
    Thick X.bead ∅ d1 (d - purse S z) d := by
  have width : 0 ≤ (dust S : HP I G).width :=
    (map_zero _).ge.trans (HP.width_mono dust_nn)
  apply reserve u.loom u.loom.bounds rfl (X.split ∅ 0) ne dust_nn h.unary h.cold
  · rw [h.off ne.symm]
    exact dust_le ok z
  · intro i hx
    rw [h.off hx]
    exact bed_nn ok i
  intro e rect ex ez es v lock
  have sing := (X.lock_iff v).mp lock
  suffices zero : X.dot ∅ e 0 = ⊥ by rw [zero] at sing; exact sing
  have off {i} (hx : i ≠ x) (hz : i ≠ z) :=
    (es i hx hz).trans (h.off hx)
  apply ipc.small ok rect _ ne
  · rw [ex,ez]
    exact dust_thin.mono_left (mul_le_mul_of_nonneg_right
      (neg_le.mp h.floor) width)
  · intro i hx hz
    rw [off hx hz]
    exact bed_small p i
  · intro i
    by_cases hx : i = x
    · rw [hx,ex]; exact neg_nonneg.mpr h.cold
    by_cases hz : i = z
    · rw [hz,ez]; exact width
    rw [off hx hz]
    exact bed_nn ok i

theorem bank_reward [ForestTheorem]
    (ok : p.OK) (u : p.Use X.F) (ipc : Sticker p.P p.b X)
    (ne : x ≠ z) (nonempty : S.Nonempty)
    {m : X.F.Op X.F ∅ (reward x)} (h : Regen.Epic p X.spin x m) :
    OnLocks (X.clip ∅ d1) (X.clip ∅ d1) (wire m ∅ d1)
      (basin S x - reward x - purse S z) (basin S x) := by
  have deep := (reward_waged (G := G) (I := I) x).deep ok nonempty
  rw [← unit_seq (wire ..)]
  apply (deep.bank ok u ipc ne).seq
  refine ⟨(sub_add_cancel ..).le, ?_⟩
  intro y lock
  obtain ⟨v,lv,eq⟩ := h (sub_add_cancel ..) deep.unary deep.floor
    (sounding_basin ok nonempty x).cold
    (fun i hx => (deep.off hx).symm ▸ bed_nn ok i)
    (fun i hx => (deep.off hx).symm ▸ bed_small p i)
    y ((X.lock_iff y).mp lock)
  refine ⟨v,(X.lock_iff v).mpr lv,?_⟩
  unfold wire Op.cut
  rw [Op.restrict_refl]
  exact ⟨_,op_runs ..,eq⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
