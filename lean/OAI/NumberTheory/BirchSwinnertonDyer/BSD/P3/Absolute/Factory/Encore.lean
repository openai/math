module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Setlist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Travel

/-!
# Sheets realizing cofinal delays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {M : FAb}

open scoped FastRoll

variable {m : Mode} {a a' : Wheel C (m.node p)}

variable {n k : ℕ}

/-- Local and auxiliary-archimedean uniform increase. -/
def rush (p : Nat.Primes) (n : ℕ) : Pole :=
  (n : ℝ) • Pole.atBase (v p) + (n : ℝ) • Pole.H

lemma rush_emb (p : Nat.Primes) (n : ℕ) :
    ordinary (RefinedPole p) (rush p n) =
      RefinedPole.ofDuration (dawn p n).1 + westPole (dawn p n).2 := by
  rw [rush,map_add,RefinedPole.ordinary_uniform]
  congr 1
  let z : RefinedPole p := westPole n
  change ordinary _ z.away = z
  refine RefinedPole.ext (RefinedPole.awayPart_away z) ?_
  rw [RefinedPole.here_ordinary, ← RefinedPole.awayPart_away z,RefinedPole.duration_awayPart]
  rfl

lemma rush_le : (n : ℝ) • Pole.atBase (v p) ≤ rush p n :=
  le_add_of_nonneg_right (smul_nonneg (Nat.cast_nonneg _) Pole.H_nonneg)

lemma rush_nn : 0 ≤ rush p n :=
  le_trans (smul_nonneg (Nat.cast_nonneg _) (Pole.atBase_nonneg _)) rush_le

lemma rush_mono : Monotone (rush p) :=
  fun _ _ h => add_le_add
    (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr h) (Pole.atBase_nonneg _))
    (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr h) Pole.H_nonneg)

lemma rush_pin : (rush p n).IsPin :=
  ((Pole.isPin_atBase _).smul _).add (Pole.isPin_H.smul _)

section
variable (D : Sheet C) (a : Wheel C (m.node p)) (n : ℕ)

def surge (i : ℝ) : Pole :=
  D i + if m.switch ∧ i ∈ a.val.face then rush p n else 0

lemma surge_off {i} (hi : i ∉ a.val.face) : surge D a n i = D i := by simp [surge,hi]

lemma surge_live : {i | surge D a n i ≠ C.R.ref} ⊆ a.val.face ∪ D.box.live := by
  intro i e
  by_cases hi : i ∈ a.val.face
  · exact .inl hi
  · exact .inr (fun h => e ((surge_off D a n hi).trans h))

lemma surge_le (i) : D i ≤ surge D a n i := by
  unfold surge
  refine le_add_of_nonneg_right ?_
  split
  · exact rush_nn
  · exact le_rfl

def grown : Sheet C where
  box := ⟨surge D a n, (a.val.face.finite_toSet.union D.box.finite_live).subset (surge_live ..)⟩
  live := (surge_live ..).trans (union_subset a.valid.live D.live)
  pos i := (D.pos i).trans_le (Pole.strictMono_width.monotone (surge_le D a n i))

lemma le_grown : D ≤ grown D a n := surge_le D a n

lemma grown_inflate : Inflate D (grown D a n) a.val := by
  refine ⟨le_grown D a n,fun i => ?_, fun i hi => (surge_off D a n hi).symm⟩
  change (surge D a n i - D i).IsPin
  rw [surge,add_sub_cancel_left]
  split
  · exact rush_pin
  · exact .zero
end

lemma grown_covers (h : b.Covers D a.val) (n) : b.Covers (grown D a n) a.val :=
  ⟨(surge_live ..).trans (union_subset h.face h.room),h.face,h.valid⟩

lemma grown_mono (D : Sheet C) (r : a ≤ a') (e : n ≤ k) :
    grown D a n ≤ grown D a' k := by
  intro i
  change surge D a n i ≤ surge D a' k i
  by_cases h : m.switch ∧ i ∈ a.val.face
  · rw [surge,surge, ite_eq_left h,ite_eq_left ⟨h.1,r.1 h.2⟩]
    exact add_le_add le_rfl (rush_mono e)
  · rw [surge, ite_eq_right h, add_zero]
    exact surge_le D a' k i

lemma grown_disc (D : Sheet C) (a : Wheel C (Mode.disc.node p)) (n) : grown D a n = D := by
  refine Sheet.ext fun i => ?_
  change surge D a n i = _
  simp [surge,Mode.switch]

lemma grown_iso (D : Sheet C) (a : Wheel C (m.node p)) (n) (M : FAb) :
    IsIso (ride (le_grown D a n) (le_refl a) M) := by
  cases m
  · generalize (le_grown D a n) = d
    revert d; rw [grown_disc]; intro d
    rw [ride_id]; infer_instance
  · exact (grown_inflate D a n).isIso_move M

lemma grown_tick (h : b.Covers D a.val) (n) :
    Day m.switch (floor b p a.val) (tick b p D) n = tick b p (grown D a n) := by
  apply Twist.ext
  · funext i
    have mem : i ∈ (floor b p a.val).active ↔ b.k i ∈ a.val.face := by
      refine mem_board.trans ⟨?_, fun hi => ⟨_,hi,b.axis_k _⟩⟩
      rintro ⟨j,hj,rfl⟩
      rwa [b.k_axis (h.face hj)]
    change _ + (fee _).pole i = ordinary _ (surge D a n _)
    rw [fee_pole,tick_pole,surge,map_add]
    congr 1
    simp only [delay,mem]
    split
    · exact (rush_emb ..).symm
    · simp
  · exact zero_add _

abbrev encore (h : b.Covers D a.val) (n) :
    Rise b D a (Day m.switch (floor b p a.val) (tick b p D) n) :=
  ⟨_,le_grown D a n,grown_iso D a n,grown_covers h _,grown_tick h _⟩

open Subobject

lemma grown_depth (D : Sheet C) (a : Wheel C (Mode.laur.node p)) (n : ℕ) (M : FAb) :
    D.depth a M (-n : ℝ) ≤
      ((grown D a n).depth a M 0).pull (ride (le_grown D a n) (le_refl a) M) := by
  apply depth_move
  rw [← neg_add_cancel (n : ℝ)]
  apply allows_of_pin (le_grown D a n) a.valid
  change _ ≤ surge D a n _
  rw [surge, ite_eq_left ⟨trivial,a.val.root_mem⟩]
  exact add_le_add le_rfl rush_le

lemma Band.includes (S : Band b p M) {a : Wheel C (Mode.laur.node p)}
    (h : b.Covers D a.val) (d : ℝ) :
    ∃ n, D.depth a M d ≤ imageSubobject (S.sing (encore h n)) := by
  obtain ⟨n,e⟩ := exists_nat_ge (-d)
  refine ⟨n, ((tune p D a.val M).depth_anti (neg_le.mp e)).trans ?_⟩
  rw [← pull_push_of_mono ((encore h n).go M) (imageSubobject _),S.sing_image]
  exact grown_depth D a n M

lemma Band.encore_span (S : Band b p M) (h : b.Covers D a.val) :
    ⨆ n, imageSubobject (S.sing (encore h n)) = ⊤ := by
  rw [← top_le_iff]
  cases m
  · refine le_iSup_of_le 0 ?_
    rw [← pull_push_of_mono ((encore h 0).go M) (imageSubobject _),S.sing_image]
    rw [image_eq_top_iff.mpr (by simp only [grab]; infer_instance),pull_top]
  · refine le_trans (tune p D a.val M).iSup_depth.ge (iSup_le (fun d => ?_))
    obtain ⟨n,le⟩ := S.includes h d
    exact le_iSup_of_le n le

end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
