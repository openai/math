module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

/-!
# Stabilized space and representative calculus
-/

theorem has_pod (S : World) (A : Slot) [Live A] : Nonempty (Pod S A) := by
  exact has_pod_aux S A

def pod (S : World) (A : Slot) [Live A] := (has_pod S A).some

/-- Stabilized space. It is often convenient to use unrestricted points
here, and promote to bounded component (`Neb`) for CAT, W operations. -/
def Space (S : World) (A : Slot) [Live A] : Type 1 := (S.pod A).X

namespace Space

instance : EMetricSpace (S.Space A) := (S.pod A).space
instance : CompleteSpace (S.Space A) := (S.pod A).complete

/-- Same component. -/
def Same (x y : S.Space A) : Prop := edist x y ≠ ⊤

@[simp] theorem same_self (x : S.Space A) : x.Same x := by simp [Same]

variable {x y z : S.Space A}

@[symm] theorem Same.symm (h : x.Same y) : y.Same x := by
  rwa [Same, edist_comm]

theorem Same.trans (h : x.Same y) (k : y.Same z) : x.Same z :=
  ((edist_triangle _ y _).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨h,k⟩))).ne

/-- x is represented on layout w by assignment a. -/
def Rep (x : S.Space A) (w : S.Layout) (a : w.Shot A) : Prop :=
  (S.pod A).R x w a

theorem represented (x : S.Space A) : ∃ w a, x.Rep w a :=
  (S.pod A).represented x

variable {w v : S.Layout} {a : w.Shot A}

theorem exists_rep_iff : (∃ x : S.Space A, x.Rep w a) ↔ w.Calm a :=
  (S.pod A).funded _ _

namespace Rep

theorem calm (ha : x.Rep w a) : w.Calm a := exists_rep_iff.mp ⟨x,ha⟩

theorem pad (ha : x.Rep w a) (v) : x.Rep (w.pair v) (w.pad v a) :=
  (S.pod A).pad v ha

theorem pad' (ha : x.Rep w a) (v : S.Layout) : x.Rep (v.pair w) (v.pad' w a) :=
  (S.pod A).pad' v ha

theorem reindex (ha : x.Rep w a) (v : S.Layout)
    (r : (n : ℕ) → Reindex (w.slot n) (v.slot n)) (h : ∀ n, r n ◂ₛ w.seat n = v.seat n) :
    x.Rep v (fun n => (Reindex.refl A).mul (r n) ◂ₛ a n) :=
  (S.pod A).reindex v ha r h

theorem edist_lim (ha : x.Rep w a) {b} (hb : y.Rep w b) :
    Tendsto (fun n => ENNReal.ofReal (S.μ * dist (a n) (b n))) deep (𝓝 (edist x y)) :=
  (S.pod A).edist_lim ha hb

theorem edist_cross (ha : x.Rep w a) {b} (hb : y.Rep v b) :
    Tendsto (fun n => ENNReal.ofReal (S.μ * w.cross v a b n)) deep (𝓝 (edist x y)) :=
  (ha.pad v).edist_lim (hb.pad' w)

theorem toReal_lim (ha : x.Rep w a) {b} (hb : y.Rep w b) (h : x.Same y) :
    Tendsto (fun n => S.μ * dist (a n) (b n)) deep (𝓝 (edist x y).toReal) := by
  apply ((ENNReal.tendsto_toReal h).comp (ha.edist_lim hb)).congr'
  exact Eventually.of_forall fun _ =>
    ENNReal.toReal_ofReal (mul_nonneg S.μ_pos.le dist_nonneg)

theorem same_of_bound (ha : x.Rep w a) {b} (hb : y.Rep w b)
    (c : ℝ) (h : ∀ᶠ n in deep, dist (a n) (b n) ≤ c) : x.Same y := by
  have : edist x y ≤ ENNReal.ofReal (S.μ * c) :=
    le_of_tendsto (ha.edist_lim hb) <| h.mono fun _ h' =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h' S.μ_pos.le)
  exact (this.trans_lt ENNReal.ofReal_lt_top).ne

theorem uniq (ha : x.Rep w a) (hb : y.Rep w a) : x = y := by
  have h := ha.edist_lim hb
  simp only [dist_self, mul_zero, ENNReal.ofReal_zero] at h
  exact edist_eq_zero.mp (tendsto_nhds_unique h tendsto_const_nhds)

theorem close_iff (ha : x.Rep w a) (b) :
    Tendsto (fun n => dist (a n) (b n)) deep (𝓝 0) ↔ x.Rep w b := by
  refine ⟨(S.pod A).absorb_same ha, fun hb => ?_⟩
  have h := (ha.toReal_lim hb (same_self _)).const_mul S.μ⁻¹
  simpa [S.μ_pos.ne'] using h

theorem cross_iff (ha : x.Rep w a) (v : S.Layout) (b) :
    Tendsto (w.cross v a b) deep (𝓝 0) ↔ x.Rep v b :=
  ⟨(S.pod A).absorb v b ha, fun hb => ((ha.pad v).close_iff _).mpr (hb.pad' w)⟩

theorem congr (ha : x.Rep w a) {b} (h : ∀ᶠ n in deep, a n = b n) : x.Rep w b := by
  apply (ha.close_iff _).mp
  apply tendsto_const_nhds.congr'
  exact h.mono fun _ hn => (dist_eq_zero.mpr hn).symm

end Rep

theorem common₂ (x : S.Space A) (y : S.Space B) :
    ∃ w a b, x.Rep w a ∧ y.Rep w b := by
  obtain ⟨w,a,ha⟩ := x.represented
  obtain ⟨v,b,hb⟩ := y.represented
  exact ⟨w.pair v, _, _, ha.pad v, hb.pad' w⟩

theorem common₃ (x : S.Space A) (y : S.Space B) (z : S.Space C) :
    ∃ w a b c, x.Rep w a ∧ y.Rep w b ∧ z.Rep w c := by
  obtain ⟨w,a,b,ha,hb⟩ := x.common₂ y
  obtain ⟨v,c,hc⟩ := z.represented
  exact ⟨w.pair v, _, _, _, ha.pad v, hb.pad v, hc.pad' w⟩

theorem common_pi {ι : Type*} [Finite ι] {α : ι → Slot} [∀ i, Live (α i)]
    (p : (i : ι) → S.Space (α i)) :
    ∃ w : S.Layout, ∃ a : (i : ι) → w.Shot (α i), ∀ i, (p i).Rep w (a i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ w : S.Layout, ∀ i ∈ s, ∃ a, (p i).Rep w a by
    obtain ⟨w,hw⟩ := this Finset.univ
    exact ⟨w, Classical.skolem.mp (fun i => hw i (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨default, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,a,ha⟩ := (p j).represented
    refine ⟨w.pair v, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨_,ha.pad' w⟩
    · obtain ⟨b,hb⟩ := hw i hi
      exact ⟨_,hb.pad v⟩

theorem common {ι : Type*} [Finite ι] (p : ι → S.Space A) :
    ∃ w : S.Layout, ∃ a : ι → w.Shot A, ∀ i, (p i).Rep w (a i) :=
  common_pi (α:=fun _ => A) p

end Space

/-- Bounded component, for CAT and W. -/
@[ext] structure Neb (S : World) {A : Slot} [Live A] (p : S.Space A) where
  val : S.Space A
  same : val.Same p

def Space.center (p : S.Space A) : S.Neb p := ⟨p, p.same_self⟩

namespace Neb

variable {p q : S.Space A}

@[simp] theorem val_center : p.center.val = p := rfl

instance : Inhabited (S.Neb p) := ⟨p.center⟩

instance : MetricSpace (S.Neb p) :=
  letI : EMetricSpace (S.Neb p) := .induced val (fun _ _ => Neb.ext) inferInstance
  EMetricSpace.toMetricSpace (fun x y => x.same.trans y.same.symm)

theorem isometry_val : Isometry (val (p:=p)) := fun _ _ => rfl

theorem edist_val (x y : S.Neb p) : edist x.val y.val = edist x y := rfl

theorem dist_def (x y : S.Neb p) : dist x y = (edist x.val y.val).toReal := rfl

instance : CompleteSpace (S.Neb p) := by
  refine (completeSpace_iff_isComplete_range isometry_val.isUniformInducing).mpr
    (IsClosed.isComplete (isClosed_iff_frequently.mpr (fun x hx => ?_)))
  have h : ∀ᶠ y in 𝓝 x, edist y x < ⊤ := Metric.eball_mem_nhds x ENNReal.zero_lt_top
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := (hx.and_eventually h).exists
  have : y.val.Same x := hy.ne
  exact ⟨⟨x,this.symm.trans y.same⟩,rfl⟩

/-- Change basepoint. -/
def rebase (h : p.Same q) (x : S.Neb p) : S.Neb q :=
  ⟨x.val,x.same.trans h⟩

@[simp] theorem val_rebase (h : p.Same q) (x : S.Neb p) : (x.rebase h).val = x.val := rfl

@[simp] theorem dist_rebase (h : p.Same q) (x y : S.Neb p) :
    dist (x.rebase h) (y.rebase h) = dist x y := rfl

theorem isometry_rebase (h : p.Same q) : Isometry (rebase h) := fun _ _ => rfl

end Neb

theorem Space.Rep.dist_lim {p : S.Space A} {x y : S.Neb p} {w a b}
    (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    Tendsto (fun n => S.μ * dist (a n) (b n)) deep (𝓝 (dist x y)) :=
  ha.toReal_lim hb (x.same.trans y.same.symm)

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
