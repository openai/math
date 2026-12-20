module

public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Clear
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Cost
import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Recolor
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Formula
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Classical

variable {ι : Type} {G : QGroup} {W : Coh} [W.Core] (L : Weaver W G)
variable {κ : Type}

section Definitions
variable [Finite ι]

/-- One choice of tagged product. -/
def fabric (w : ι → ℝ) : L.Cloth ι :=
  ⟨palette ι, w⟩

/-- Volume in actual widths. -/
def raw (E : Edges ι (Profile G)) (w : ι → ℝ) : ℝ :=
  len ((fabric L w).sec E)

/-- Volume in effective widths. -/
def vol (E : Edges ι (Profile G)) (k : ι → ℝ) : ℝ :=
  raw L E (k + E.cost)

lemma raw_nonneg (E : Edges ι (Profile G)) (w) : 0 ≤ raw L E w :=
  Cut.len_nonneg _

lemma vol_nonneg (E : Edges ι (Profile G)) (k) : 0 ≤ vol L E k :=
  raw_nonneg ..

end Definitions

variable [L.Ready]

section Algebra

/-- Color choice doesn't matter. -/
lemma len_sec [Finite ι] {L : Weaver W G} [L.Ready] (c : L.Cloth ι) (E) :
    len (c.sec E) = raw L E c.width :=
  c.len_sec_eq (e := fabric L c.width) rfl E

lemma raw_bound [Fintype ι] (E : Edges ι (Profile G)) (w) :
    raw L E w ≤ ∏ i, max (w i) 0 := by
  have h := len_mono ((fabric L w).sec_le E)
  rw [Cloth.len_full, Cloth.r_obj_univ] at h
  exact h

lemma raw_zero [Fintype ι] (w : ι → ℝ) :
    raw L 0 w = ∏ i, max (w i) 0 := by
  rw [raw, Cloth.sec_zero, Cloth.len_full, Cloth.r_obj_univ]
  rfl

lemma vol_zero [Fintype ι] (k : ι → ℝ) :
    vol L 0 k = ∏ i, max (k i) 0 := by
  rw [vol, Edges.cost_zero, add_zero, raw_zero]

variable [Finite ι]

lemma raw_vanish (E : Edges ι (Profile G)) {w : ι → ℝ} {i : ι} (h : w i ≤ 0) :
    raw L E w = 0 := by
  let := Fintype.ofFinite ι
  refine le_antisymm ((raw_bound ..).trans_eq ?_) (raw_nonneg ..)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right h)

omit [L.Ready] in
lemma raw_anti {E F : Edges ι (Profile G)} (h : ∀ i j, E i j ≤ F i j) (w) :
    raw L F w ≤ raw L E w :=
  len_mono ((fabric L w).sec_anti h)

variable [Finite κ]

lemma raw_reindex (E : Edges ι (Profile G)) (f : κ ≃ ι) (w) :
    raw L (E.submatrix f) (w ∘ f) = raw L E w := by
  symm
  rw [raw, (fabric L w).sec_reindex (f := f.toEmbedding) f.surjective, len_sec]
  rfl

lemma vol_reindex (E : Edges ι (Profile G)) (f : κ ≃ ι) (k) :
    vol L (E.submatrix f) (k ∘ f) = vol L E k := by
  rw [vol, Edges.cost_reindex]
  exact raw_reindex L E f (k + E.cost)

lemma raw_block (E : Edges ι (Profile G)) (F : Edges κ (Profile G)) (w v) :
    raw L (E.block F 0) (Sum.elim w v) = raw L E w * raw L F v := by
  let f : ι ↪ ι ⊕ κ := ⟨Sum.inl, Sum.inl_injective⟩
  let g : κ ↪ ι ⊕ κ := ⟨Sum.inr, Sum.inr_injective⟩
  have hd : Divides f g := ⟨fun _ _ e => (by cases e), by
    rintro (i | j)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩⟩
  rw [raw, Cloth.sec_split _ hd (fun _ _ => rfl),
    Cut.len_mul (Cloth.sec_le ..) (Cloth.sec_le ..), len_sec, len_sec]
  rfl

lemma vol_block (E : Edges ι (Profile G)) (F : Edges κ (Profile G)) (k l) :
    vol L (E.block F 0) (Sum.elim k l) = vol L E k * vol L F l := by
  have h : Sum.elim k l + Sum.elim E.cost F.cost = Sum.elim (k + E.cost) (l + F.cost) := by
    funext i
    cases i <;> rfl
  rw [vol, Edges.cost_block_zero, h, raw_block]
  rfl

end Algebra

/-! ### Integration -/

variable [Finite ι]

/-- Product for the remaining section, using the same colors as `fabric`. -/
def leaves (i : ι) (v : {j // j ≠ i} → ℝ) : L.Cloth {j // j ≠ i} :=
  ⟨(Function.Embedding.subtype _).trans (palette ι), v⟩

def opp (E : Edges ι (Profile G)) (i : ι) (v : {j // j ≠ i} → ℝ) (z : Z G) : W.G.Cut :=
  (leaves L i v).sec (E.erase i) ⊓ (leaves L i v).kernels fun j => (E i j).rt z

private lemma capAt_clip {A} (hA : W.Neutral A) (X : W.G.Cut) {q : ℝ} (hq : 0 < q) (w : ℝ) :
    W.capAt q A X w = W.capAt q A X (max w 0) := by
  rcases le_total w 0 with h|h
  · rw [max_eq_right h, Coh.capAt, Coh.capAt, mul_zero, hA.cap_zero,
      hA.cap_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hq.le h)]
  · rw [max_eq_left h]

variable {L} [W.Scaled] {R : Rotor W G} [R.Law] [R.HasTapes] [C08.StarTheory.{0}]
variable {E : Edges ι (Profile G)}

lemma integrate (h : L.Normal R) (hE : E.Lsc) (i : ι) (w) (z : Z G) :
    raw L E w =
      W.capAt z.R (leaves L i (verase w i)).obj (opp L E i (verase w i) z) (w i) := by
  let c := leaves L i (verase w i)
  have hm := c.clear_sec (E.erase i)
  have eq := ((fabric L w).normal h i).star_spec.clear
    (c.input_net h hm.reg) (c.clear_net hm)
    (P := fun j => E i j) (fun j => hE i j) z
  rw [c.net_kernel hm.le] at eq
  rw [raw, Cloth.sec_peel _ (removesSubtype i), capAt_clip c.neutral _ z.R_pos]
  exact eq.symm

lemma integrate_one (h : L.Normal R) (hE : E.Lsc) (i : ι) (w) :
    raw L E w =
      W.cap (leaves L i (verase w i)).obj (opp L E i (verase w i) 1) (w i) := by
  rw [integrate h hE i w 1, Z.R_one, Coh.capAt_one]

private lemma raw_atOne (h : L.Normal R) (hE : E.Lsc) (i : ι) (w) (s : ℝ) :
    raw L E (w + atOne i s) =
      W.cap (leaves L i (verase w i)).obj (opp L E i (verase w i) 1) (w i + s) := by
  rw [integrate_one h hE i, verase_add, verase_atOne, add_zero, Pi.add_apply, atOne_self]

lemma raw_convex (h : L.Normal R) (hE : E.Lsc) (w) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => raw L E (w + atOne i s)) := by
  simp_rw [raw_atOne h hE]
  have hc := (leaves L i (verase w i)).bundle.convexOn_cap (opp L E i (verase w i) 1)
  refine ⟨convex_univ, fun {x} _ {y} _ {a b} ha hb hab => ?_⟩
  have he : w i + (a • x + b • y) = a • (w i + x) + b • (w i + y) := by
    rw [smul_add, smul_add, add_add_add_comm (a • (w i)), ← add_smul, hab, one_smul]
  dsimp only
  rw [he]
  exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma vol_convex (h : L.Normal R) (hE : E.Lsc) (k) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => vol L E (k + atOne i s)) := by
  unfold vol
  simp_rw [add_right_comm k (atOne i _) E.cost]
  exact raw_convex h hE _ i

/-- Secants bounded by opposite rank. -/
lemma raw_secant (h : L.Normal R) (hE : E.Lsc) (w) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    raw L E (w + atOne i s) - raw L E w ∈
      Set.Icc 0 (s * len (opp L E i (verase w i) 1)) := by
  rw [raw_atOne h hE, integrate_one h hE i w]
  have hl : w i ≤ w i + s := le_add_of_nonneg_right hs
  have hb := (leaves L i (verase w i)).bundle
  refine ⟨sub_nonneg.mpr (hb.monotone_cap _ hl), ?_⟩
  linarith only [hb.antitone_sub_cap (opp L E i (verase w i) 1) hl]

/-! ### Continuity -/

lemma raw_widthFn (h : L.Normal R) (hE : E.Lsc) : WidthFn (raw L E) where
  vanish := raw_vanish L E
  secant w i _ hs := by
    have hl := raw_secant h hE w i hs
    refine ⟨hl.1, hl.2.trans (mul_le_mul_of_nonneg_left ?_ hs)⟩
    let := Fintype.ofFinite {j // j ≠ i}
    refine (len_mono (inf_le_left.trans (Cloth.sec_le ..))).trans ?_
    rw [Cloth.len_full, Cloth.r_obj_univ]
    exact le_budget _

lemma tendsto_raw (h : L.Normal R) {E : ℕ → Edges ι (Profile G)}
    {F : Edges ι (Profile G)} (he : ∀ n, (E n).Lsc)
    (hm : ∀ i j, Monotone (fun n => E n i j))
    (hl : ∀ i j z, Tendsto (fun n => E n i j z) atTop (𝓝 (F i j z)))
    {w : ℕ → ι → ℝ} {v : ι → ℝ} (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => raw L (E n) (w n)) atTop (𝓝 (raw L F v)) := by
  have hfix : Tendsto (fun n => raw L (E n) v) atTop (𝓝 (raw L F v)) :=
    continuous_len.continuousAt.tendsto.comp ((fabric L v).tendsto_sec he hm hl)
  have hsub := WidthFn.sub_tendsto (fun n => raw_widthFn h (he n)) hw tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hsub.add hfix

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Formula
