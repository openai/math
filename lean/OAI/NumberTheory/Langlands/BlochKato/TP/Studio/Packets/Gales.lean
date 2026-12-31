module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.SwitchScale

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]

namespace Packets

variable {P : Packets K}
variable {x y : HS I K} {q : Bool → Bool → HS I K}

lemma hturn (h : x ∈ P.hnull I) : turn x ∈ P.hnull I := by
  ultra [h] with n hn i
  exact P.flip (hn i)

lemma hswitch_zero (P : Packets K) : P.HSwitch (I := I) 0 (fun _ _ => 0) := by
  ultra with n i; exact P.switch_zero

lemma HSwitch.nonneg (h : P.HSwitch x q) (j s : Bool) : 0 ≤ q j s := by
  ultra [h] with n hn i; exact (hn i).nonneg j s

lemma HSwitch.plus (h : P.HSwitch x q) (j) : q j true - x ∈ P.hnull I := by
  ultra [h] with n hn i; exact (hn i).plus j

lemma HSwitch.arm_nonneg (h : P.HSwitch x q) (j) : 0 ≤ harm q j := by
  ultra [h] with n hn i; exact (hn i).arm_nonneg j

lemma HSwitch.arm_mem (h : P.HSwitch x q) (j) : harm q j ∈ P.hnull I := by
  ultra [h] with n hn i; exact (hn i).arm_mem j

lemma HSwitch.apart (h : P.HSwitch x q) : (harm q false).Apart (harm q true) := by
  ultra [h] with n hn i; exact (hn i).apart

lemma HSwitch.change (h : P.HSwitch x q) (hy : y - x ∈ P.hnull I) : P.HSwitch y q := by
  ultra [h,hy] with n h hy i; exact (h i).change (hy i)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma HSwitch.allows (h : P.HSwitch x q) :
    P.HAllows x (hboth q).mass (turn (hboth q)).mass := ⟨q,h,le_rfl,le_rfl⟩

variable {a b c d : HB I}

lemma HAllows.mono (h : P.HAllows x a b) (ac : a ≤ c) (bd : b ≤ d) :
    P.HAllows x c d := by
  obtain ⟨q,h,ha,hb⟩ := h
  exact ⟨q,h,ha.trans ac,hb.trans bd⟩

lemma HAllows.change (h : P.HAllows x a b) (hy : y - x ∈ P.hnull I) : P.HAllows y a b := by
  obtain ⟨q,h,hc⟩ := h; exact ⟨q,h.change hy,hc⟩

lemma h_allows_zero (P : Packets K) : P.HAllows (I := I) 0 0 0 := by
  simpa [hboth,harm] using P.hswitch_zero.allows (I := I)

lemma h_allows_of_null (h : x ∈ P.hnull I) : P.HAllows x 0 0 :=
  P.h_allows_zero.change (by simpa)

lemma HAllows.nonneg (h : P.HAllows x a b) : 0 ≤ a := by
  obtain ⟨q,h,ha,-⟩ := h
  have e : 0 ≤ hboth q := add_nonneg (h.arm_nonneg _) (h.arm_nonneg _)
  exact le_trans (by simpa using HS.mass_mono e) ha

lemma HAllows.flip (h : P.HAllows x a b) : P.HAllows (turn x) b a := by
  obtain ⟨q,h,ha,hb⟩ := h
  have e : hboth (fun j s => turn (q j s)) = turn (hboth q) := by simp [hboth,harm]
  refine ⟨fun j s => turn (q j s), ?_, by rw [e, turn_turn]; exact ⟨hb,ha⟩⟩
  ultra [h] with n hn i
  exact (hn i).flip

lemma HAllows.neg (h : P.HAllows x a b) : P.HAllows (-x) a b := by
  obtain ⟨q,h,hc⟩ := h
  have e : hboth (fun j s => q j (!s)) = hboth q := by simp [hboth,harm,add_comm]
  refine ⟨fun j s => q j (!s), ?_, by rw [e]; exact hc⟩
  ultra [h] with n hn i
  exact (hn i).neg

lemma HAllows.smul (h : P.HAllows x a b) (hc : 0 ≤ c) :
    P.HAllows (c • x) (c * a) (c * b) := by
  obtain ⟨q,h,ha,hb⟩ := h
  have e : hboth (fun j s => c • q j s) = c • hboth q := by simp [hboth,harm,smul_add]
  have e' : Studio.turn (c • hboth q) = c • Studio.turn (hboth q) := by
    ultra with n i; exact map_smul Seam.flip ..
  refine ⟨fun j s => c • q j s, ?_, ?_⟩
  · ultra [h,hc] with n h hc i
    exact (h i).smul (hc i)
  · rw [e,e',map_smul,map_smul]
    exact ⟨mul_le_mul_of_nonneg_left ha hc, mul_le_mul_of_nonneg_left hb hc⟩

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
