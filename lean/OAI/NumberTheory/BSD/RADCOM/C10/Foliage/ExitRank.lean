module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Flatten
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.ExitSlot
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Hut
open OAI.NumberTheory.HeckeWeil.AR Sheet C09 Weaver
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {I : Type} [Fintype I] (h : Hut W G a) (x : NW) (t : I ↪ ℕ) (A : Atom I)

lemma transfer_len (P : A.Leaf x.n → Portion)
    (hp : ∀ i, (P i).seg ⊆ (front x A i).seg) :
    len ((h.kit x).atom t A ⊓
      ((h.c x t A).transfer (front x A) P (h.c x t A).color).ker) =
      (h.c x t A).loss P (A.leafEdges x) := by
  let c := h.c x t A
  let g := c.transfer (front x A) P c.color
  have k : g.ker ≤ ((h.kit x).board t A).full := by
    rw [← h.canopy, ← (c.transfer_on ..).src]
    exact g.ker_le_full
  have l := h.atom_le x t A
  rw [← W.νη.len_cut (W.νη.dom_all _) (inf_le_left.trans l), W.νη.cut_infT l k, h.atom,
    W.νη.cut_kerT, h.q_map, ← Arr.dropLen, Cloth.loss, ← c.transfer_out_same _ _ hp,
    ← h.asked_zero, Arr.dropLen_comp, h.loss_asked, zero_add]
  · rw [(c.out_on ..).src]; exact c.field_le ..
  · exact (c.out_on ..).tgt.trans (W.νη.arr_on (c.transfer_on ..)).src.symm

private def windows (a' : ℕ) (r : A.spr.J → ℝ) (l u : A.K → ℝ) : A.Leaf x.n → Portion
  | .inl (.inl _, _) => initial 1
  | .inl (.inr j, i) => Foliage.slice a' (r j) i
  | .inr k => ⟨l k, u k⟩

private lemma windows_len (r : A.spr.J → ℝ) (l u : A.K → ℝ)
    (hr : ∀ j, r j ∈ Set.Ioc (0 : ℝ) 1)
    (hk : ∀ k, Set.Ico (l k) (u k) ⊆ Set.Ico 0 (A.ind k).h) :
    len ((h.kit x).atom t A ⊓ (((h.kit x).anc t).id *
      ((h.kit x).pinProject A.spr A.tint r * (h.kit x).trayProject A l u)).ker) =
      (h.c x t A).loss (windows x A a r l u) (A.leafEdges x) := by
  rw [← h.transfer_len]
  · congr 3
    symm
    rw [Cloth.transfer, flatten_all ((h.c x t A).commute_shift ..), Kit.anc, Ob.id_ten]
    refine congrArg₂ _ (Finset.ten_congr rfl fun i _ => ?_)
      (congrArg₂ _ (Finset.ten_congr rfl fun j _ => ?_) (Finset.ten_congr rfl fun k _ => ?_))
    · rw [← (h.kit x).exit_self]
      change _ = Foliage.go h.L a x _ _ .anc .anc
      rw [Foliage.go, ite_eq_left (Plug.To.refl _)]
      rfl
    · change _ = Foliage.go h.L a x _ _ (.spr _ 1) (.spr _ (r j))
      rw [Foliage.go, ite_eq_left (Plug.To.spr (hr j).1 (hr j).2 le_rfl)]
      refine Finset.ten_congr rfl fun k _ => ?_
      rw [Foliage.shape, Foliage.slice_one]
      rfl
    · rw [h.project x _ _ (hk k)]
      rfl
  · rintro (⟨(_|j),k⟩|i)
    · exact le_rfl
    · exact Set.Ico_subset_Ico_right (Sweep.length_le_one a (min_le_right (r j) 1) k)
    · exact hk i

lemma ker_volume (k : A.K) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ (A.ind k).h) :
    len ((h.kit x).atom t A ⊓ ((h.kit x).exitInd t A k l u).ker) =
      h.S.v (A.leafEdges x) (A.leafWidths x 0 - atOne (.inr k) (u-l)) := by
  let b := fun i => if i = k then l else 0
  let d := fun i => if i = k then u else (A.ind i).h
  let P := windows x A a (fun _ => 1) b d
  have e : len ((h.kit x).atom t A ⊓ ((h.kit x).exitInd t A k l u).ker) =
      (h.c x t A).loss P (A.leafEdges x) := by
    rw [← show b k = l by simp [b], ← show d k = u by simp [d],
      (h.kit x).exitInd_trayProject t A k b d (fun i ne => by simp [b,d,ne]),
      ← (h.kit x).pinProject_self]
    exact h.windows_len x t A 1 b d (fun _ => ⟨zero_lt_one, le_rfl⟩) (by
      intro i; by_cases a : i = k
      · subst i; simpa [b,d] using Set.Ico_subset_Ico hl hu
      · simp [b,d,a])
  let z : A.Leaf x.n := .inr k
  let f := Function.Embedding.subtype (· ≠ z)
  let w := (stem x A).codRestrict (· ≠ z) (fun _ => Sum.inl_ne_inr)
  have eq : P ∘ f = front x A ∘ f := by
    ext1 y
    change P y.val = front x A y.val
    rcases y with ⟨(⟨(_|_), _⟩|i), ne⟩
    · rfl
    · exact Foliage.slice_one ..
    · have : i ≠ k := fun e => ne (congrArg _ e)
      simp [P, windows, front, b, d, this, initial]
  have c := (h.c x t A).loss_peel P (A.leafEdges x) h.short (removesSubtype z)
  have v := (h.c x t A |>.pull f).loss_zero _ _ h.short
    ((h.covers x t A).pull f w (fun _ => rfl))
  dsimp only at c
  rw [eq, v, mul_zero, add_zero, h.width_net,
    show (P z).size = u-l by simp [P,z,windows,b,d,Portion.size,hlu]] at c
  exact e.trans (le_antisymm c.2 c.1)

variable (q : A.spr.J)

private def stay (m : ℕ) : A.remain x.n q m ↪ A.Leaf x.n := .subtype _

private lemma stay_width (m) :
    ((h.c x t A).pull (stay x A q m)).width -
        ((A.leafEdges x).submatrix (stay x A q m)).fee ≤
      A.leafCap x.n ∘ Subtype.val := by
  let B := A.leafEdges x
  let S := A.remain x.n q m
  let f := stay x A q m
  have e (i : S) (z : ∀ k, B (.inl (.inr q, k)) i = 0) :
      (h.c x t A).width i - (B.submatrix f).fee i = A.leafWidths x 0 i := by
    rw [← h.width_net x t, Pi.sub_apply]
    congr 1
    rw [Edges.fee_eq, Edges.fee_eq]
    have v : ∑ j : {z // z ∉ S}, (B j i).mass = 0 := by
      refine Finset.sum_eq_zero ?_
      rintro ⟨j, hj⟩ _
      have : ¬ ∀ k, j = .inl (.inr q, k) → k.val < m := hj
      push Not at this
      obtain ⟨k, rfl, _⟩ := this
      simp [z]
    have w := Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun j => (B j i).mass)
    rw [v, add_zero] at w
    exact w
  intro i
  change (h.c x t A).width i - (B.submatrix f).fee i ≤ A.leafCap x.n i
  rcases i with ⟨(⟨(_|_),_⟩|_),_⟩
  · exact sub_le_self 1 ((B.submatrix f).fee_nonneg _)
  · rw [e]; exact le_rfl
    simp [B, Atom.leafEdges, Atom.waves]
  · rw [e]; exact le_rfl
    simp [B, Atom.leafEdges, Atom.waves]

omit [Fintype I] in
private lemma removes_stay (i : Fin x.n) :
    ∃ f : A.remain x.n q i.val ↪ A.remain x.n q (i.val+1),
      Removes (A.lastLeaf q i) f ∧
      f.trans (stay x A q (i.val+1)) = stay x A q i.val := by
  refine ⟨⟨fun z => ⟨z.val, fun j e => Nat.lt_succ_of_lt (z.property j e)⟩, ?_⟩, ?_, rfl⟩
  · intro x y e; have v := congrArg Subtype.val e; exact Subtype.ext v
  · constructor
    · intro z e
      exact lt_irrefl _ (z.property i (congrArg Subtype.val e))
    · intro z ne
      refine ⟨⟨z.val, fun j e => ?_⟩, rfl⟩
      have le := Nat.le_of_lt_succ (z.property j e)
      refine lt_of_le_of_ne le fun v => ne ?_
      have : j = i := Fin.ext v
      subst j
      exact Subtype.ext e

private def lost (P : A.Leaf x.n → Portion) (m : ℕ) : ℝ :=
  ((h.c x t A).pull (stay x A q m)).loss (P ∘ stay x A q m)
    ((A.leafEdges x).submatrix (stay x A q m))

private lemma step (P) (i : Fin x.n)
    (hp : (P (.inl (.inr q, i))).size ≤ 1) :
    lost h x t A q P (i.val+1) - lost h x t A q P i.val ≤
      h.S.v ((A.leafEdges x).submatrix Subtype.val)
        (A.leafCap x.n ∘ Subtype.val - atOne (A.lastLeaf q i) (P (.inl (.inr q, i))).size) := by
  let f₁ := stay x A q (i.val+1)
  let c := (h.c x t A).pull f₁
  let B := (A.leafEdges x).submatrix f₁
  obtain ⟨f, rm, e⟩ := removes_stay x A q i
  refine sub_le_iff_le_add.mpr ((c.loss_peel (P ∘ f₁) B h.short rm).2.trans (add_le_add ?_ ?_))
  · exact h.S.v_mono B (sub_le_sub (h.stay_width x t A q _) le_rfl)
  · rw [lost, ← e]
    have r : (c.paneAt (P ∘ f₁) (A.lastLeaf q i)).rk ≤ 1 :=
      (h.L.pane_rank_le ..).trans hp
    exact mul_le_of_le_one_left (Arr.dropLen_nonneg ..) r

lemma ker_sweep {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    len ((h.kit x).atom t A ⊓ ((h.kit x).exitSpr t A q u).ker) ≤
      ∑ i : Fin x.n, h.S.v ((A.leafEdges x).submatrix Subtype.val)
        (A.leafCap x.n ∘ Subtype.val - atOne (A.lastLeaf q i) (Sweep.length a u i)) := by
  let r := fun j => if j = q then u else 1
  let P := windows x A a r 0 (fun k => (A.ind k).h)
  let g := h.lost x t A q P
  have g₀ : g 0 = 0 := by
    let f := stay x A q 0
    let w := (stem x A).codRestrict (A.remain x.n q 0)
      (by intro _ _ e; cases e)
    have e : P ∘ f = front x A ∘ f := by
      ext1 z
      change P z.val = front x A z.val
      rcases z with ⟨(⟨(_|j),i⟩|_),s⟩
      · rfl
      · have : j ≠ q := by rintro rfl; exact (Nat.not_lt_zero _ (s i rfl))
        simp [P, windows, r, this, front]
      · rfl
    unfold g lost
    rw [e]
    exact ((h.c x t A).pull f).loss_zero _ _ h.short
      ((h.covers x t A).pull f w (fun _ => rfl))
  calc
    _ = (h.c x t A).loss P (A.leafEdges x) := by
      rw [← show r q = u by simp [r], (h.kit x).exitSpr_pinProject t A q r
        (by simp [r]; grind), ← (h.kit x).trayProject_self]
      apply h.windows_len
      · intro j; unfold r; split
        · exact hu
        · exact ⟨zero_lt_one, le_rfl⟩
      · exact fun _ => le_rfl
    _ = g x.n := (h.c x t A).loss_reindex P _ (f := stay x A q x.n)
      (fun z => ⟨⟨z, fun i _ => i.isLt⟩, rfl⟩)
    _ = ∑ i : Fin x.n, (g (i.val+1) - g i.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i), Finset.sum_range_sub, g₀,
        sub_zero]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have size : (P (.inl (.inr q, i))).size = Sweep.length a u i := by
        simp [P, windows, r, Foliage.slice, min_eq_left hu.2,
          size_initial (Sweep.length_pos a u i).le]
      rw [← size]
      exact step h x t A q P i (size.trans_le (Sweep.length_le_one a hu.2 i))

end OAI.NumberTheory.BSD.RADCOM.C10.Hut
