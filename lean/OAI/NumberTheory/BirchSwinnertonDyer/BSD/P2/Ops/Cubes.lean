module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Split
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-!
# Cubes, trims, separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open NonemptyInterval Classical

variable {d : Type}

/-- Cube on the coordinates `D`, zero elsewhere. -/
def patch (D : Finset d) (s : ℝ) : Box d := Box.mix D (Box.cube s) 0

variable {D : Finset d} {s t : ℝ}

@[simp] lemma patch_at {i} (h : i ∈ D) : patch D s i = seg 0 s := Box.mix_mem h

@[simp] lemma patch_off {i} (h : i ∉ D) : patch D s i = 0 := Box.mix_notMem h

lemma patch_vol (hs : 0 ≤ s) : (patch D s).volOn D = s ^ D.card := by
  simp [patch,Box.cube_volOn,hs]

@[simp] lemma patch_zero : patch D 0 = 0 := by
  funext i; by_cases h : i ∈ D <;> simp [h]

lemma patch_nonneg : 0 ≤ patch D s := by
  intro i; by_cases h : i ∈ D <;> simp [h,le_def]

lemma patch_mono (h : s ≤ t) : patch D s ≤ patch D t :=
  Box.mix_mono (fun _ => ⟨le_rfl,max_le_max_right _ h⟩) le_rfl

lemma patch_add_patch (hs : 0 ≤ s) (ht : 0 ≤ t) :
    patch D s + patch D t = patch D (s+t) := by
  funext i; by_cases h : i ∈ D <;> simp [h,seg_add_seg hs ht]

variable {n : ℕ}

def corner (s : ℝ) (v : D → Fin n) : d → ℝ :=
  fun i => if h : i ∈ D then (v ⟨i,h⟩).val * s else 0

lemma tile_le (hs : 0 ≤ s) (v : D → Fin n) :
    patch D s + pointBox (corner s v) ≤ patch D (n*s) := by
  intro i
  by_cases h : i ∈ D
  · simp [h,corner,le_def,hs,mul_nonneg (Nat.cast_nonneg n) hs]
    have hn : ((v ⟨i,h⟩).val:ℝ) + 1 ≤ n := by exact_mod_cast (v ⟨i,h⟩).isLt
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) hs
    · linarith only [mul_le_mul_of_nonneg_right hn hs]
  · simp [h,corner]

open Filter Topology

lemma padded_vol (C : Box d) (D : Finset d) {α : Type*} {l : Filter α}
    {f : α → ℝ} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun a => (C + patch D (f a)).volOn D) l (𝓝 (C.volOn D)) := by
  refine tendsto_finsetProd D (fun i hi => ?_)
  simpa [hi] using (hf.max (tendsto_const_nhds (x:=(0:ℝ)))).const_add (C i).length

lemma tile_width {e r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∃ s, 0 < s ∧ s ≤ e ∧ ∃ n : ℕ, n*s = r := by
  have ht : Tendsto (fun n : ℕ => r / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop r
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const he)).exists
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨_,div_pos hr hn0,hn',n,mul_div_cancel₀ _ hn0.ne'⟩

variable {B C : Box d}

/-- Disjoint active interiors via separation in some slot. -/
def Apart (D : Finset d) (B C : Box d) : Prop :=
  ∃ i ∈ D, (B i).snd ≤ (C i).fst ∨ (C i).snd ≤ (B i).fst

lemma Apart.mono {B' C' : Box d} (h : Apart D B C) (hb : B' ≤ B) (hc : C' ≤ C) :
    Apart D B' C' :=
  let ⟨i,hi,h'⟩ := h
  ⟨i,hi,h'.imp (fun e => (hb i).2.trans (e.trans (hc i).1))
                (fun e => (hc i).2.trans (e.trans (hb i).1))⟩

lemma Apart.symm (h : Apart D B C) : Apart D C B :=
  let ⟨i,hi,h'⟩ := h
  ⟨i,hi,h'.symm⟩

lemma Apart.irrefl (h : 0 < B.volOn D) : ¬ Apart D B B := by
  rintro ⟨i,hi,hbc⟩
  exact (sub_pos.mp (Box.volOn_pos.mp h i hi)).not_ge (or_self_iff.mp hbc)

lemma Apart.ne (ha : Apart D B C) (h : 0 < B.volOn D) : B ≠ C := by
  rintro rfl
  exact Apart.irrefl h ha

namespace Board

variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (b : Board D A L)

def cell (D : Finset d) (s : ℝ) (x : d → ℝ) := patch D s + pointBox x

variable {x : d → ℝ}

@[simp] lemma cell_zero : cell D s 0 = patch D s := by simp [cell]

lemma cell_vol (hs : 0 ≤ s) : (cell D s x).volOn D = s ^ D.card := by
  simp [cell, patch_vol hs]

lemma cell_add (hs : 0 ≤ s) (ht : 0 ≤ t) (y) :
    cell D s x + cell D t y = cell D (s+t) (x+y) := by
  rw [cell, cell, add_add_add_comm, patch_add_patch hs ht, pointBox_add_pointBox, cell]

lemma step_le (hs : 0 ≤ s) (v : D → Fin n) :
    cell D s (corner s v + x) ≤ cell D (n*s) x := by
  rw [cell, ← pointBox_add_pointBox, ← add_assoc]
  exact add_le_add_left (tile_le hs v) _

lemma W_apart (h : Apart D B C) : b.W B ⊓ b.W C = ⊥ := by
  rcases h with ⟨i,hi,h|h⟩
  · exact b.W_separate hi h
  · exact (inf_comm ..).trans (b.W_separate hi h)

lemma separated (hs : 0 ≤ s) {v w : D → Fin n} (h : v ≠ w) :
    Apart D (cell D s (corner s v + x)) (cell D s (corner s w + x)) := by
  obtain ⟨⟨i,hi⟩,hi'⟩ : ∃ i, v i ≠ w i := not_forall.mp (mt funext h)
  wlog hh : v ⟨i,hi⟩ < w ⟨i,hi⟩ generalizing v w
  · apply Apart.symm
    exact this h.symm hi'.symm (lt_of_le_of_ne (le_of_not_gt hh) hi'.symm)
  refine ⟨i, hi, Or.inl ?_⟩
  simp [cell,hi,corner,hs]
  have hn : ((v ⟨i,hi⟩).val:ℝ) + 1 ≤ (w ⟨i,hi⟩).val := by exact_mod_cast (Fin.lt_def.mp hh)
  linarith only [mul_le_mul_of_nonneg_right hn hs]

lemma W_children (n : ℕ) (hs : 0 ≤ s) :
    b.W (cell D (n*s) x) = Finset.univ.sup (fun v : D → Fin n =>
      b.W (cell D s (corner s v + x))) := by
  refine b.W_cover_volume _ (fun v => cell D s (corner s v + x))
    (fun _ _ => b.W_mono (step_le hs _)) (fun _ _ _ _ h => b.W_apart (separated hs h)) ?_
  simp [cell_vol hs, cell_vol (mul_nonneg (Nat.cast_nonneg n) hs), mul_pow]

lemma W_tiled (n : ℕ) (hs : 0 ≤ s) :
    b.W (patch D (n*s)) = Finset.univ.sup (fun v : D → Fin n =>
      b.W (patch D s + pointBox (corner s v))) := by
  simpa only [cell, add_zero, pointBox_zero] using b.W_children (x:=0) n hs

end Board

variable {z : d → ℝ}

def trimBox (D : Finset d) (η : ℝ) (B : Box d) :=
  Box.mix D (fun i => seg ((B i).fst + η) ((B i).snd - η)) B

structure Inside (D : Finset d) (η : ℝ) (B C : Box d) : Prop where
  sub : B ≤ C
  ends : ∀ i ∈ D, (C i).fst + η ≤ (B i).fst ∧ (B i).snd ≤ (C i).snd - η

lemma inside_trimBox (h : 0 < B.volOn D) :
    ∀ᶠ η in 𝓝[>] 0, Inside D η (trimBox D η B) B := by
  have : ∀ᶠ η in 𝓝[>] 0, ∀ i ∈ D, η ≤ ((B i).snd - (B i).fst) / 2 :=
    (Filter.eventually_all_finset D).mpr fun i hi =>
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const
        (half_pos (Box.volOn_pos.mp h i hi))
  refine (this.and eventually_mem_nhdsWithin).mono ?_
  rintro η ⟨hh,hη : 0 < η⟩
  have ends : ∀ i ∈ D, (trimBox D η B i).fst = (B i).fst + η ∧
      (trimBox D η B i).snd = (B i).snd - η := by
    intro i hi
    simp [trimBox,hi]
    linarith only [hh i hi]
  refine ⟨fun i => ?_,fun i hi => ⟨(ends i hi).1.ge,(ends i hi).2.le⟩⟩
  by_cases hi : i ∈ D
  · rw [NonemptyInterval.le_def,(ends i hi).1,(ends i hi).2]
    simp [hη.le]
  · simp [trimBox,hi]

lemma tends_trimBox (D : Finset d) (B : Box d) :
    Tendsto (fun η => (trimBox D η B).volOn D) (𝓝[>] 0) (𝓝 (B.volOn D)) := by
  refine tendsto_finsetProd D fun i hi => ?_
  have hz : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have le : 0 ≤ (B i).snd - (B i).fst := (B i).length_nonneg
  change Tendsto _ _ (𝓝 ((B i).snd - (B i).fst))
  simpa only [trimBox,Box.mix_mem hi,seg_length,sub_zero,add_zero,max_eq_left le] using
    (((tendsto_const_nhds (x := (B i).snd)).sub hz).sub (hz.const_add (B i).fst)).max
      (tendsto_const_nhds (x:=(0:ℝ)))

lemma Inside.apart {η : ℝ} (hη : 0 ≤ η) {B'} (h : Inside D η B' B)
    (ha : Apart D B C) : Apart D B' (C + patch D η) := by
  obtain ⟨i,hi,hbc⟩ := ha
  refine ⟨i,hi,?_⟩
  simp [hi,hη]
  obtain ⟨h1,h2⟩ := h.ends i hi
  exact hbc.imp (fun e => by linarith only [e,hη,h2]) (fun e => by linarith only [e,h1])

lemma Inside.interior {η : ℝ} (hη : 0 < η) (h : Inside D η B C)
    (hn : ¬ Apart D B (pointBox z + patch D η)) (i) (hi : i ∈ D) :
    (C i).fst < z i ∧ z i < (C i).snd := by
  contrapose! hn
  refine ⟨i,hi,?_⟩
  simp [hi,hη.le]
  obtain ⟨h1,h2⟩ := h.ends i hi
  contrapose! hn
  constructor <;> linarith only [h1,h2,hη,hn]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
