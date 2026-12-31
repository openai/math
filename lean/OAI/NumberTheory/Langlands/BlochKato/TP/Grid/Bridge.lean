module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Model.Mist

/-!
# Jaw substitution: stage leak bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

variable {x y : ℕ} {m : P} {d e : Twist P S} {f : Twist P S}
variable [PartialOrder S] [Turn S] {s : Space P S}

namespace Space

/-- Same effective widths for horizontal viewing. -/
structure EchoShape (s : Space P S) (x : ℕ) (d e : Twist P S) : Prop where
  width (i : ℕ) : i ≠ x → s.bed.w d i = s.bed.w e i
  null : s.Null d ↔ s.Null e

namespace EchoShape

theorem par (h : Parallel x d e) : s.EchoShape x d e :=
  ⟨fun _ hi ↦ h.width hi, ⟨fun hd ↦ hd.parallel h.symm, fun he ↦ he.parallel h⟩⟩

theorem symm (h : s.EchoShape x d e) : s.EchoShape x e d :=
  ⟨fun i hi ↦ (h.width i hi).symm, h.null.symm⟩

theorem trans (h : s.EchoShape x d e) (h' : s.EchoShape x e f) : s.EchoShape x d f :=
  ⟨fun i hi ↦ (h.width i hi).trans (h'.width i hi), h.null.trans h'.null⟩

theorem broad (h : s.EchoShape x d e) (hd : s.Broad x d) : s.Broad x e :=
  ⟨h.null.mp hd.1, fun i hi ↦ (h.width i hi) ▸ hd.2 i hi⟩

theorem frame (h : s.EchoShape x d e) {U : Finset ℕ} (hx : x ∈ U) :
    s.frame d U = s.frame e U :=
  frame_eq fun i hi ↦ h.width i (by rintro rfl; contradiction)

end EchoShape

variable {q : S} {a : P}

omit [PartialOrder S] [Turn S] in
theorem null_sub (he : s.Null e) : s.Null (d - e) ↔ s.Null d :=
  ⟨fun h ↦ by simpa using h.add he, fun h ↦ h.sub he⟩

omit [PartialOrder S] [Turn S] in
theorem null_stitch {r : Pair} (hq : q ∈ s.null) : s.Null (stitch r q) := by
  intro v
  by_cases h : r = v
  · simpa [h]
  simp [h]

variable [Lattice P]

theorem OK.null_seam (ok : s.OK) (hq : q ∈ s.null) : s.Null (seam x y q) := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [seam_of_lt h]
    exact null_stitch hq
  · simpa using null_zero (s := s)
  · rw [seam_of_gt h]
    exact null_stitch (ok.turn_mem hq)

theorem OK.jaw_shape (ok : s.OK) (h : x ≠ y) (hq : q ∈ s.null)
    (ha : s.bed.pole a = s.bed.mass (turn q)) :
    s.EchoShape x (d - seam x y q) (d - mark y a) := by
  refine ⟨fun i hi ↦ ?_, by rw [null_sub (ok.null_seam hq), null_sub null_mark]⟩
  simp [Bed.w_sub, s.bed.shift_seam h, Ne.symm hi, ha]

end Space

namespace Model

variable [Lattice P] {E : Point} {M : Model s E}
variable {ε ε' : ℝ}

def rate (M : Model s E) (x y : ℕ) (d : Twist P S) : ℝ :=
  M.c * s.frame d {x,y}

omit [Lattice P] in
theorem rate_eq (h : s.EchoShape x d e) : M.rate x y d = M.rate x y e := by
  rw [rate, rate, h.frame (by simp)]

structure Bridge (M : Model s E) (x y : ℕ) (m : P) (d e : Twist P S) (ε : ℝ) : Prop where
  shape : s.EchoShape x d e
  near (hd : s.Broad x d) :
    Near (M.mist x m d) (M.mist x m e) (s.bed.pole m * M.rate x y d * ε)

namespace Bridge

theorem symm (h : M.Bridge x y m d e ε) : M.Bridge x y m e d ε := by
  refine ⟨h.shape.symm, fun he ↦ ?_⟩
  rw [← rate_eq h.shape]
  exact (h.near (h.shape.symm.broad he)).symm

theorem trans (h : M.Bridge x y m d e ε) (h' : M.Bridge x y m e f ε') :
    M.Bridge x y m d f (ε + ε') := by
  refine ⟨h.shape.trans h'.shape, fun hd ↦ ?_⟩
  rw [mul_add]
  refine (h.near hd).trans ?_
  rw [rate_eq h.shape]
  exact h'.near (h.shape.broad hd)

theorem par (h : Parallel x d e) : M.Bridge x y m d e 0 := by
  refine ⟨.par h, fun _ ↦ ?_⟩
  rw [mist_eq h, mul_zero]
  exact Near.refl le_rfl

theorem right (h : M.Bridge x y m d e ε) (p : Parallel x f e) :
    M.Bridge x y m d f ε := by simpa using h.trans (.par p.symm)

theorem left (h : M.Bridge x y m d e ε) (p : Parallel x f d) :
    M.Bridge x y m f e ε := (h.symm.right p).symm

end Bridge

namespace OK

variable (ok : M.OK)
include ok

theorem rate_nonneg : 0 ≤ M.rate x y d :=
  mul_nonneg ok.nonneg (ok.space.frame_nonneg ..)

theorem bridge_mono (hm : 0 ≤ m) (h : M.Bridge x y m d e ε) (hle : ε ≤ ε') :
    M.Bridge x y m d e ε' :=
  ⟨h.shape, fun hd ↦ (h.near hd).mono (mul_le_mul_of_nonneg_left hle
    (mul_nonneg (ok.space.pole_nonneg hm) ok.rate_nonneg))⟩

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {a b : P} {q : S}

/-- Test on a slim source. -/
theorem mist_test (h : x ≠ y) (hm : 0 ≤ m)
    (hq : s.Effective q) (hb : 0 ≤ b) (ht : s.test q m b) (hh : s.Broad x (d - mark y b)) :
    M.mist x m (d - seam x y q) ≤ M.mist x m (d - mark y b) := by
  have hd := (Space.null_sub Space.null_mark).mp hh.1
  refine sup_le ker_le_mist ?_
  have hf := ok.space.slim_fresh (x := x) (d := d - seam x y q) hm
  rw [Space.slim, sub_right_comm] at hf ⊢
  generalize (d - seam x y q).1 x - _ = p at hf
  refine (ok.test h hd.sub_mark hq hm hb ht).trans (sup_le ?_ ?_)
  · exact (le_ker_of hd.sub_mark (by simpa [Agree] using hf)).trans ker_le_mist
  rw [sub_right_comm]
  have hf' : Agree x m (d - mark y b - mark x p) 0 := by
    simpa [Agree, Ne.symm h] using hf
  exact (ok.le_mist (hh.parallel .cut) hf').trans (mist_eq .cut).le

theorem mist_compare (h : x ≠ y) (hd : s.Null d) (hle : b ≤ a) :
    M.mist x m (d - mark y a) ≤ M.mist x m (d - mark y b) := by
  rw [mist, mist, Space.slim_cut h, Space.slim_cut h]
  exact sup_le_sup le_rfl (ok.cut_compare (hd.parallel Space.slim_par) hle)

theorem length_rate (h : x ≠ y) (hm : 0 ≤ m) (hd : s.Broad x d) :
    leak (M.mist x m d) (M.ker x m 0) =
      ENNReal.ofReal (s.bed.pole m * M.rate x y d * s.bed.w d y) := by
  rw [ok.length_mist hd hm, ok.space.peel (hd.2 y (Ne.symm h)) (by simp [Ne.symm h]),
    Finset.pair_comm, rate]
  congr 1
  ac_rfl

omit ok [Lattice P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
theorem rate_cut : M.rate x y (d - mark y a) = M.rate x y d := by
  unfold rate
  congr 1
  refine Space.frame_eq fun i hi ↦ Space.w_cut_ne ?_
  rintro rfl
  simp at hi

theorem bridge_jaw (h : x ≠ y) (hm : 0 ≤ m) (he : 0 ≤ ε)
    (hq : s.Effective q) (ha : s.Jaw q ε m a) :
    M.Bridge x y m (d - seam x y q) (d - mark y a) ε := by
  have hs := ok.space.jaw_shape (d := d) h hq.2 ha.mass
  refine ⟨hs, fun hq' ↦ ?_⟩
  have ha' := hs.broad hq'
  have hd := (Space.null_sub Space.null_mark).mp ha'.1
  obtain ⟨b, hb, hba, hε, ht⟩ := ha.test
  have hb' : s.Broad x (d - mark y b) :=
    ok.space.broad_mono ha' hd.sub_mark
      (sub_le_sub_left (mark_le_mark.mpr hba) d)
  have hp : 0 ≤ s.bed.pole m * M.rate x y (d - mark y a) :=
    mul_nonneg (ok.space.pole_nonneg hm) ok.rate_nonneg
  rw [rate_eq hs]
  refine Near.excess ker_le_mist ker_le_mist
    (ok.mist_test h hm hq hb ht hb') (ok.mist_compare h hd hba)
    ?_ (ok.length_rate h hm ha') ?_ (mul_nonneg hp he)
  · rw [ok.length_rate h hm hq', rate_eq hs, hs.width y (Ne.symm h)]
  · rw [ok.length_rate h hm hb', ← mul_add]
    rw [rate_cut] at hp
    rw [rate_cut, rate_cut]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hp
    rw [Space.w_cut, Space.w_cut, add_comm, sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
    exact sub_le_sub_left (sub_le_iff_le_add.mpr hε) _

end OK
end Model

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
