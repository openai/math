module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.RedVocal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Backdrop
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pitch
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Yard.Caroller
import OAI.NumberTheory.Langlands.BlochKato.TP.MixOps

/-!
# Sequences of carols
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED

section
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem whisper_up (e : m ∣ n) (u : V) : whisper m u = (n/m) • whisper n u := by
  conv_lhs => rw [whisper, ← whisper_cancel (NeZero.pos n) u]
  conv_lhs => arg 2; lhs; rw [← Nat.mul_div_cancel' e]
  rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast NeZero.ne m),one_smul]

theorem tone_up (e : m ∣ n) (u : V) (a) : tone m u a = (n/m) • tone n u a := by
  rw [tone,tone,whisper_up e,smul_comm a]

end

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {m n : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

variable [ActorLaws]

variable (W) in
structure Carillon (z : ℕ) where
  car {m : ℕ} [NeZero m] (hm : 2 ≤ m) : Carol W m z
  chime {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) (e : m ∣ n) :
    (car hm).p = (n/m) • (car hn).p

section
omit [TopologicalSpace K] [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
  [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]

theorem big_whisper (sp : χ.Spare) : ∃ p, χ.weight p = 1 := by
  obtain ⟨p,hp⟩ := paint_exists sp 2 le_rfl
  refine ⟨2 • p, ?_⟩
  rw [χ.weight_nsmul,hp.norm]
  norm_num

end

namespace Scene
variable (h : Scene R W) [RadAPI]
include h

theorem carillon [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]
    (hz : w.b z = 1) : Nonempty (Carillon W z) := by
  obtain ⟨p,hp⟩ := big_whisper h.spare
  choose car ch using fun m [NeZero m] (hm : 2 ≤ m) =>
    h.yard.carol_aux hz (whispered hm p hp) (whispered hm)
  refine ⟨⟨fun hm => car _ hm, fun hm hn e => ?_⟩⟩
  rw [ch,ch]
  exact whisper_up e p

variable (over : Overtone W) (C : Carillon W z) [NeZero m] [NeZero n]
include over

theorem base_up (hm : 2 ≤ m) (hn : 2 ≤ n) (e : m ∣ n) (l) :
    spill W e ((C.car hn).base l) = (C.car hm).base (dripDial W e l) :=
  h.yard.red_stem over e (C.car hn).spare (C.car hn).paint
    (by rw [← C.chime hm hn e]; exact (C.car hm).floor) (C.car hn).floor l

theorem Z_up (hm : 2 ≤ m) (hn : 2 ≤ n) (e : m ∣ n)
    {x} (hx : Singing w z x) {u} (hu : χ.weight u = 1) (a v) {b} (hb : 1 ≤ b) (l) :
    spill W e ((C.car hn).Z x u a v b l) =
      (C.car hm).Z x u a v b (dripDial W e l) := by
  have stem := (C.car hm).correction hx hu
  rw [whisper_up e] at stem
  have bar := h.yard.red_stem over e hx.2 (whispered hn u hu) stem
    ((C.car hn).correction hx hu) l
  have voc : Vocal W z ((n/m) • (C.car hn).p) x ((n/m) • tone n u a) v b
      ((C.car hm).verse x (tone m u a) v b) := by
    rw [← C.chime hm hn e, ← tone_up e]
    exact (C.car hm).vocal hx _ _ hb
  have verse := h.yard.red_vocal over e hx.2 (C.car hn).spare hx.1 (C.car hn).paint
    voc ((C.car hn).vocal hx _ _ hb) l
  simp only [Carol.Z,Carol.aria,Carol.echo,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_nsmul,bar,verse,h.base_up over C hm hn e]

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
