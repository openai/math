module
public import OAI.NumberTheory.BSD.C04.Panel.Stable
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Panel

open HeckeWeil.AR

variable {L G ι : Type*} [RankLat L]

section

variable (P : ι → Panel L G)

/-- Packet rectangle on the given axes. -/
def fRect (s : Finset ι) (g : ι → G) (d : ι → ℝ) : L :=
  s.inf fun i => (P i).pkt (g i) (d i)

/-- Packet rectangle on all axes. -/
def rect (g : ι → G) (d : ι → ℝ) : L :=
  ⨅ i, (P i).pkt (g i) (d i)

@[simp] lemma fRect_univ [Fintype ι] (g : ι → G) (d : ι → ℝ) :
    fRect P Finset.univ g d = rect P g d := by
  simp [fRect, Finset.inf_eq_iInf, rect]

@[simp] lemma fRect_empty (g : ι → G) (d : ι → ℝ) :
    fRect P ∅ g d = ⊤ := by
  simp [fRect]

@[simp] lemma fRect_insert [DecidableEq ι] (i : ι) (s : Finset ι) (g : ι → G)
    (d : ι → ℝ) :
    fRect P (insert i s) g d = (P i).pkt (g i) (d i) ⊓ fRect P s g d :=
  Finset.inf_insert

lemma rect_le (g : ι → G) (d : ι → ℝ) (i : ι) :
    rect P g d ≤ (P i).pkt (g i) (d i) :=
  iInf_le _ _

lemma fRect_le {s : Finset ι} (g : ι → G) (d : ι → ℝ) {i : ι} (hi : i ∈ s) :
    fRect P s g d ≤ (P i).pkt (g i) (d i) :=
  Finset.inf_le hi

variable {P}

lemma rect_mono (g : ι → G) : Monotone (rect P g) :=
  fun _ _ h => iInf_mono fun i => (P i).mono _ (h i)

lemma le_rect_iff {x : L} {g : ι → G} {d : ι → ℝ} :
    x ≤ rect P g d ↔ ∀ i, x ≤ (P i).pkt (g i) (d i) :=
  le_iInf_iff

lemma le_fRect_iff {x : L} {g : ι → G} {d : ι → ℝ} {s : Finset ι} :
    x ≤ fRect P s g d ↔ ∀ i ∈ s, x ≤ (P i).pkt (g i) (d i) :=
  Finset.le_inf_iff

end

variable {P : ι → Panel L G} {x y : L}

lemma stable_fRect {H : Type*} {Q : Panel L H} {s : Finset ι}
    (h : ∀ i ∈ s, Q.Comm (P i)) (g : ι → G) (d : ι → ℝ) :
    Q.Stable (fRect P s g d) :=
  Stable.finset_inf fun i hi => h i hi _ _

lemma stable_rect {H : Type*} {Q : Panel L H}
    (h : ∀ i, Q.Comm (P i)) (g : ι → G) (d : ι → ℝ) :
    Q.Stable (rect P g d) :=
  Stable.iInf fun i => h i _ _

variable [Infinite G]

lemma len_inf_fRect {s : Finset ι} (h : (s : Set ι).Pairwise fun i j => (P i).Comm (P j))
    (hx : ∀ i ∈ s, (P i).Stable x) (g : ι → G) (d : ι → ℝ) :
    len (x ⊓ fRect P s g d) =
      len x * ∏ i ∈ s, min 1 (max (d i) 0 / (P i).width) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at h
    have c (j) (hj : j ∈ s) : (P i).Comm (P j) :=
      (h.2 _ hj (fun e => hi (e ▸ hj))).1
    have st := (hx i (Finset.mem_insert_self ..)).inf (stable_fRect c g d)
    rw [fRect_insert, inf_comm _ (fRect _ _ _ _), ← inf_assoc, st.len_inf_pkt,
      ih h.1 (fun _ hj => hx _ (Finset.mem_insert_of_mem hj)),
      Finset.prod_insert hi, mul_assoc, mul_comm (∏ j ∈ s, _)]

lemma len_fRect {s : Finset ι} (h : (s : Set ι).Pairwise fun i j => (P i).Comm (P j))
    (g : ι → G) (d : ι → ℝ) :
    len (fRect P s g d) = total L * ∏ i ∈ s, min 1 (max (d i) 0 / (P i).width) := by
  simpa using len_inf_fRect h (fun i _ => (P i).stable_top) g d

lemma len_inf_rect [Fintype ι] (h : Pairwise fun i j => (P i).Comm (P j))
    (hx : ∀ i, (P i).Stable x) (g : ι → G) (d : ι → ℝ) :
    len (x ⊓ rect P g d) = len x * ∏ i, min 1 (max (d i) 0 / (P i).width) := by
  rw [← fRect_univ]
  exact len_inf_fRect (h.set_pairwise _) (fun i _ => hx i) g d

lemma len_rect [Fintype ι] (h : Pairwise fun i j => (P i).Comm (P j))
    (g : ι → G) (d : ι → ℝ) :
    len (rect P g d) = total L * ∏ i, min 1 (max (d i) 0 / (P i).width) := by
  simpa using len_inf_rect h (fun i => (P i).stable_top) g d

lemma fRect_inf_iSup {α : Sort*} {s : Finset ι}
    (h : (s : Set ι).Pairwise fun i j => (P i).Comm (P j))
    {z : α → L} (hz : ∀ i ∈ s, ∀ a, (P i).Stable (z a)) (g : ι → G) (d : ι → ℝ) :
    fRect P s g d ⊓ (⨆ a, z a) = ⨆ a, fRect P s g d ⊓ z a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at h
    have c j (hj : j ∈ s) : (P i).Comm (P j) :=
      (h.2 _ hj (fun e => hi (e ▸ hj))).1
    simp only [fRect_insert, inf_assoc]
    rw [ih h.1 (fun _ hj => hz _ (Finset.mem_insert_of_mem hj))]
    exact Stable.pkt_inf_iSup
      (fun a => (stable_fRect c g d).inf (hz _ (Finset.mem_insert_self ..) a)) _ _

lemma rect_inf_iSup [Finite ι] (h : Pairwise fun i j => (P i).Comm (P j))
    {α : Sort*} {z : α → L} (hz : ∀ i a, (P i).Stable (z a)) (g : ι → G) (d : ι → ℝ) :
    rect P g d ⊓ (⨆ a, z a) = ⨆ a, rect P g d ⊓ z a := by
  let := Fintype.ofFinite ι
  rw [← fRect_univ]
  exact fRect_inf_iSup (h.set_pairwise _) (fun i _ => hz i) g d

/-! ### Multi-axis spans -/

lemma Stable.inf_span_embedding [Finite ι] {Q : Panel L G} (hx : Q.Stable x)
    (g : ι ↪ G) (d : ι → ℝ) :
    x ⊓ (⨆ i, Q.pkt (g i) (d i)) = ⨆ i, x ⊓ Q.pkt (g i) (d i) := by
  classical
  let := Fintype.ofFinite ι
  have h := hx.inf_span (Finset.univ.image g) (Function.extend g d (fun _ => 0))
  rw [Finset.sup_image, Finset.sup_image] at h
  simpa [Finset.sup_eq_iSup, g.injective.extend_apply] using h

variable {κ : ι → Type*}

section
variable [∀ i, Finite (κ i)]

lemma fRect_span_le [∀ i, Nonempty (κ i)] {s : Finset ι}
    (h : (s : Set ι).Pairwise fun i j => (P i).Comm (P j))
    (hx : ∀ i ∈ s, (P i).Stable x)
    (g : ∀ i, κ i ↪ G) (d : ∀ i, κ i → ℝ)
    (hb : ∀ f : (∀ i, κ i),
      x ⊓ fRect P s (fun i => g i (f i)) (fun i => d i (f i)) ≤ y) :
    x ⊓ (s.inf fun i => ⨆ k, (P i).pkt (g i k) (d i k)) ≤ y := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    inhabit ∀ i, κ i
    simpa using hb default
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at h
    have ne {j} (hj : j ∈ s) : j ≠ i := fun e => hi (e ▸ hj)
    rw [Finset.inf_insert, ← inf_assoc]
    refine ih h.1 (fun j hj => (hx _ (Finset.mem_insert_of_mem hj)).inf ?_) ?_
    · exact Stable.iSup fun k => (h.2 _ hj (ne hj).symm).2 _ _
    intro f
    have st := (hx i (Finset.mem_insert_self ..)).inf (stable_fRect
      (fun j hj => (h.2 _ hj (ne hj).symm).1)
      (fun j => g j (f j)) (fun j => d j (f j)))
    rw [inf_right_comm, st.inf_span_embedding]
    refine iSup_le fun k => le_trans ?_ (hb (Function.update f i k))
    refine le_inf (inf_le_left.trans inf_le_left) (le_fRect_iff.mpr ?_)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]; exact inf_le_right
    · rw [Function.update_of_ne (ne hj)]
      exact inf_le_left.trans (inf_le_right.trans (fRect_le _ _ _ hj))

/-- Multi-axis packets from per-axis spans are jointly generated by rectangles.
No fullness or independence required of the spans. -/
lemma inf_rect_span [Finite ι] (h : Pairwise fun i j => (P i).Comm (P j))
    (hx : ∀ i, (P i).Stable x)
    (g : ∀ i, κ i ↪ G) (d : ∀ i, κ i → ℝ) :
    x ⊓ (⨅ i, ⨆ k, (P i).pkt (g i k) (d i k)) =
      ⨆ f : (∀ i, κ i), x ⊓ rect P (fun i => g i (f i)) (fun i => d i (f i)) := by
  refine le_antisymm ?_ (iSup_le fun f =>
    inf_le_inf le_rfl (iInf_mono fun i => le_iSup (fun k => (P i).pkt (g i k) (d i k)) (f i)))
  by_cases hn : ∀ i, Nonempty (κ i)
  · let := Fintype.ofFinite ι
    refine inf_le_inf le_rfl ?_ |>.trans <|
      fRect_span_le (s := Finset.univ) (h.set_pairwise _) (fun i _ => hx i) g d ?_
    · exact Finset.le_inf fun i _ => iInf_le _ i
    · intro f
      rw [fRect_univ]
      exact le_iSup_of_le f le_rfl
  · push Not at hn
    obtain ⟨i, _⟩ := hn
    exact inf_le_right.trans (iInf_le_of_le i (by simp))

lemma rect_span [Finite ι] (h : Pairwise fun i j => (P i).Comm (P j))
    (g : ∀ i, κ i ↪ G) (d : ∀ i, κ i → ℝ) :
    (⨅ i, ⨆ k, (P i).pkt (g i k) (d i k)) =
      ⨆ f : (∀ i, κ i), rect P (fun i => g i (f i)) (fun i => d i (f i)) := by
  simpa using inf_rect_span h (fun i => (P i).stable_top) g d

end

/-! ### Product grid -/

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]

/-- The direct product partition of a finite family of packet partitions.
For lengths see `len_rect`. -/
def blocksRect (h : Pairwise fun i j => (P i).Comm (P j))
    (g : ∀ i, κ i ↪ G) (d : ∀ i, κ i → ℝ)
    (full : ∀ i, (∑ k, max (d i k) 0) = (P i).width) : ShaFiniteness.Blocks L (∀ i, κ i) where
  block f := rect P (fun i => g i (f i)) (fun i => d i (f i))
  cover := by
    rw [← rect_span h]
    exact iInf_eq_top.mpr fun i => ((P i).blocks (g i) (d i) (full i)).cover
  mass := by
    have h1 i : (∑ k, min 1 (max (d i k) 0 / (P i).width)) = 1 := by
      simpa [full i, div_self (P i).pos.ne'] using
        sum_fractions (P i).pos 1 Finset.univ (d i) (full i).le
    simp_rw [len_rect h]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i k => min 1 (max (d i k) 0 / (P i).width))]
    simp [h1]

variable (h : Pairwise fun i j => (P i).Comm (P j))
    (g : ∀ i, κ i ↪ G) (d : ∀ i, κ i → ℝ)
    (full : ∀ i, (∑ k, max (d i k) 0) = (P i).width)

@[simp] lemma blocksRect_block (f : ∀ i, κ i) :
    (blocksRect h g d full).block f = rect P (fun i => g i (f i)) (fun i => d i (f i)) :=
  rfl

lemma split_blocksRect (hx : ∀ i, (P i).Stable x) : (blocksRect h g d full).Split x := by
  have ht : (⨅ i, ⨆ k, (P i).pkt (g i k) (d i k)) = ⊤ :=
    iInf_eq_top.mpr fun i => ((P i).blocks (g i) (d i) (full i)).cover
  simp_rw [ShaFiniteness.Blocks.Split, ShaFiniteness.Blocks.glue, inf_comm _ x, blocksRect_block]
  rw [← inf_rect_span h hx, ht, inf_top_eq]

end OAI.NumberTheory.BSD.Panel
