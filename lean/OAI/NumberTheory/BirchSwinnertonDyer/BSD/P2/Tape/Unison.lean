module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Silence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Tuning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable (T : Tape A)

/-- Candidate pin. -/
def mute (v : Place F) (s a : ℝ) := T.cut a (s • (Cell.place F v).pole)

variable {s a b : ℝ}

private lemma cell (v : Place F) (hs : 0 ≤ s) :
    0 ≤ s • (Cell.place F v).pole :=
  smul_nonneg hs (Cell.pole_nonneg _)

section
variable [T.Base]

lemma clear_mute (v : Place F) (hs : 0 ≤ s) (a) : Clear (T.mute v s a) :=
  T.clear_cut_pin a (cell v hs) ((Cell.isPin_place F v).smul _)

lemma size_mute [Shifts A] (v : Place F) (hs : 0 ≤ s) (a) :
    size (T.mute v s a) = (a-(A.shiftAt F v s).cost)⁺ := by
  rw [mute, T.size_cut a (cell v hs), ← A.depth_place F v hs,
    A.depth_cost (cell v hs) ((Cell.isPin_place F v).smul _)]

end

variable [Shifts A] [H.Good A] [T.Good] [T.Detection]

omit [H.Good A] in
private lemma det (v : Place F) (hs : 0 < s) (ha : 0 < a) {δ : ℝ}
    (hd : 0 < δ ∨ δ = 0 ∧ ∃ z, v = Place.finite z) :
    T.Silent F (A.shiftAt F v s)
      (T.cut a (s • (Cell.place F v).pole + δ • Pole.H)) := by
  have hδ := hd.elim le_of_lt (fun h ↦ h.1.ge)
  refine ⟨T.clear_cut_pin _ (add_nonneg (cell _ hs.le) (smul_nonneg hδ Pole.H_nonneg))
    (((Cell.isPin_place F v).smul _).add (Pole.isPin_H.smul _)), fun J ε hε ↦ ?_⟩
  simpa [noise, Concert.m, Concert.beat] using T.sense_le v 1 hs ha hd J.thin hε

variable {T} {v : Place F} {l : Cut (T.obj a ⊗ T.obj 1)}

private lemma identified (hs : 0 < s) (ha : 0 < a)
    (h : Anchored F (A.shiftAt F v s) l) :
    cylL (T.mute v s a) (T.obj 1) = l := by
  apply eq_of_le_of_size_eq
  · cases v with
    | finite z =>
      have k := T.det (.finite z) hs ha (.inr ⟨rfl,z,rfl⟩)
      rw [zero_smul, add_zero] at k
      exact (h.greatest hs ha).2 (k.cyl (T.obj 1))
    | infinite z =>
      rw [← dirDist_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun δ hd ↦ ?_) (dirDist_nonneg ..)
      rw [zero_add]
      have k := (h.greatest hs ha).2
        ((T.det (.infinite z) hs ha (.inl hd)).cyl (T.obj 1))
      apply (dirDist_mono le_rfl k).trans
      have u := cell (F := F) (.infinite z) hs.le
      have n := smul_nonneg hd.le Pole.H_nonneg
      rw [mute, cylL, cylL, dirDist,
        inf_of_le_right (tensorCut_mono
          (T.cut_antitone a u (le_add_of_nonneg_right n)) le_rfl),
        size_tensorCut, size_tensorCut, size_cut_top, mass_obj, posPart_of_nonneg zero_le_one,
        mul_one, mul_one,
        T.size_cut _ u, T.size_cut _ (add_nonneg u n), Pole.width_add,
        Pole.width_smul _ Pole.H, Pole.width_H, mul_one]
      rw [sub_le_iff_le_add]
      change max _ 0 ≤ δ + max _ 0
      rw [add_max]
      exact max_le_max (by linarith) (by linarith)
  · rw [cylL, size_tensorCut, size_cut_top, mass_obj, posPart_of_nonneg zero_le_one, mul_one,
      size_mute T v hs.le]
    symm
    simpa [wall_zero] using h.rank (show Safe F a 0 from ⟨.zero, by simpa⟩)

variable (T)

lemma amplified_anchor (v : Place F) (hs : 0 < s) (ha : 0 < a) :
    Anchored F (A.shiftAt F v s) (cylL (T.mute v s a) (T.obj 1)) := by
  obtain ⟨l,h⟩ := T.exists_anchor v hs a
  rwa [identified hs ha h]

lemma noise_uniform (v : Place F) (hs : 0 ≤ s) (J : Concert F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, J.m n < a →
      T.noise (A.shiftAt F v s) (T.mute v s a) (J.beat n) ≤ ε * J.m n := by
  rcases hs.eq_or_lt with e|g
  · exact Eventually.of_forall fun n a _ ↦ by
      rw [Shift.of_nonpos _ e.ge, noise, Depth.zero_down, dgap_zero le_top]
      exact (mul_pos hε (J.pos n)).le
  filter_upwards [stage_uniform (T := T) (v := v) g J hε] with n hn a ha
  specialize hn a ha _ (T.amplified_anchor v g ((J.pos n).trans ha))
  rw [bleed_cyl_iff (T.clear_mute _ hs _)] at hn
  simpa using hn

lemma silent_mute (v : Place F) (hs : 0 ≤ s) (a) :
    T.Silent F (A.shiftAt F v s) (T.mute v s a) := by
  refine ⟨T.clear_mute _ hs _, fun J ε hε ↦ ?_⟩
  rcases le_or_gt a 0 with ha|ha
  · have : T.mute v s a = ⊥ :=
      size_eq_zero.mp ((T.size_mute _ hs _).trans (posPart_of_nonpos
        (sub_nonpos.mpr (ha.trans (Depth.cost_nonneg _)))))
    rw [this]
    exact Eventually.of_forall fun n ↦ by
      rw [noise, sat_bot, Subobject.push_bot, dgap_zero bot_le]
      exact (mul_pos hε (J.pos n)).le
  filter_upwards [T.noise_uniform v hs J hε, J.tendsto.eventually (gt_mem_nhds ha)] with n h k
  exact h a k

/-- The candidate is exactly the pin: largest clear cut passing the test. -/
theorem pin_greatest (v : Place F) (hs : 0 ≤ s) (a) :
    IsGreatest {U | T.Silent F (A.shiftAt F v s) U} (T.mute v s a) := by
  have h := T.silent_mute v hs a
  refine ⟨h, fun U (k : T.Silent F _ _) ↦ ?_⟩
  obtain ⟨r,hr⟩ := (off_place_eventually v).exists
  have max := (h.cyl (T.obj 1)).ceiling_greatest r (off_place A hr s) (by
    rw [cylL, size_tensorCut, size_cut_top, T.size_mute _ hs])
  have p := max.2 (k.cyl (T.obj 1))
  rw [cylL, cylL, ← dirDist_eq_zero, dirDist_tensorCut_right, size_cut_top] at p
  simpa using p

omit [H.Good A] [T.Detection] in
private lemma silent_of_reads {d : Depth A} {U : Cut (T.obj a)} (c : Clear U)
    (h : T.Reads F (cylL U (T.obj 1)) (d.down _)) : T.Silent F d U := by
  refine ⟨c, fun J ε hε ↦ ?_⟩
  filter_upwards [h.leak J ε hε] with n k
  rw [bleed_cyl_iff c] at k
  simpa using k

theorem pull_mute (hab : a ≤ b) (hs : 0 ≤ s)
    {r : Nat.Primes} (hr : v.below ℚ ≠ .finite r) :
    pullCut (T.radix r a b) (T.mute v s b) = T.mute v s a := by
  apply le_antisymm
  · have k := T.silent_mute v hs b
    apply (T.pin_greatest v hs a).2
    apply T.silent_of_reads (k.clear.pull _)
    rw [cylL, ← pullCut_whiskerRight]
    exact (k.cyl _).pull_radix _ hab (off_place A hr s) le_rfl
  · rw [← pushCut_le_iff]
    have k := T.silent_mute v hs a
    apply (T.pin_greatest v hs b).2
    apply T.silent_of_reads (k.clear.push _)
    rw [cylL, ← pushCut_whiskerRight]
    exact (k.cyl _).push_radix _ hab

lemma mute_antitone (v : Place F) (a) {t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    T.mute v t a ≤ T.mute v s a := by
  have k := T.silent_mute v (hs.trans h) a
  apply (T.pin_greatest v hs a).2
  exact T.silent_of_reads k.clear ((k.cyl _).mono (k.cyl _).clear le_rfl
    (Depth.down_mono ((A.shiftAt F v).monotone h) _))

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
