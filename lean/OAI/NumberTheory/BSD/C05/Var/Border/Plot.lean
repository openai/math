module
public import OAI.NumberTheory.BSD.C05.Var.Border.Cell
public import OAI.NumberTheory.BSD.C05.Var.Site
public import Mathlib.Data.Finsupp.Basic
import Mathlib.SetTheory.Cardinal.Finsupp

/-! # Exhaustive system of spectators
For bordered data at a finite scope, provide directed stages of stabilizations.
The spectator payload at an axis determines
1. the multiplier increment (>0)
2. a finite column on lower levels
3. a probe column

Larger stages are obtained by adding any single spectator backed by the old stage,
repeatedly. Every compatible payload at a given stage can be realized.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open Term

/-- Initial spectator data. -/
structure Plot (κ : Bool → Type) [∀ b, Finite (κ b)] where
  base : Scope
  B₀ : Border (idx base) κ
  μ₀ : ℝ
  μ₀_pos : 0 < μ₀

namespace Plot

variable {κ : Bool → Type} [∀ b, Finite (κ b)]

section
variable (κ)

abbrev Payload (b : Bool) := ℝ × (Ax b →₀ ℝ) × (κ b → ℝ)

open Cardinal

private theorem canCode (b : Bool) :
    ∃ f : ℝ → Payload κ b, Function.Surjective f := by
  have h : #(Payload κ b) ≤ #ℝ := by
    let := Fintype.ofFinite (κ b)
    have h := aleph0_le_mk ℝ
    simp only [Payload, Ax, mk_prod, lift_id, mk_finsupp_of_infinite, mk_nat,
      mk_arrow, mk_fintype (κ b), power_natCast]
    exact mul_le_of_le h le_rfl (mul_le_of_le h (max_le (mul_le_of_le h h le_rfl) le_rfl)
      (power_nat_le h))
  obtain ⟨e⟩ := (le_def ..).mp h
  exact ⟨_, (Function.leftInverse_invFun e.injective).surjective⟩

open Classical in
def load (b : Bool) (a : Ax b) : Payload κ b :=
  let t := (canCode κ b).choose a.2
  if 0 < t.1 ∧ ∀ x ∈ t.2.1.support, x.1 < a.1 then t else (1,0,0)

/-- Multiplier increment. -/
@[expose] def factor (b : Bool) (a : Ax b) := (load κ b a).1

/-- Column on lower levels. -/
@[expose] def predCol (b : Bool) (a : Ax b) := (load κ b a).2.1

/-- Column on probes. -/
@[expose] def probeCol (b : Bool) (a : Ax b) := (load κ b a).2.2

theorem factor_pos (b : Bool) (a : Ax b) : 0 < factor κ b a := by
  simp only [factor, load]
  split
  · exact ‹_ ∧ _›.1
  · exact zero_lt_one

theorem predCol_level (b : Bool) (a : Ax b) :
    ∀ x ∈ (predCol κ b a).support, x.1 < a.1 := by
  simp only [predCol, load]
  split
  · exact ‹_ ∧ _›.2
  · simp

theorem exists_spectator (b : Bool) {m : ℝ} (hm : 0 < m) (p : Ax b →₀ ℝ) (u : κ b → ℝ)
    (s : Finset (Ax b)) :
    ∃ a ∉ s, factor κ b a = m ∧ predCol κ b a = p ∧ probeCol κ b a = u := by
  obtain ⟨r, hr⟩ := (canCode κ b).choose_spec (m, p, u)
  let t := s ∪ p.support
  let a : Ax b := (t.sup Prod.fst + 1, r)
  have h x (hx : x ∈ t) : x.1 < a.1 := Nat.lt_succ_of_le (Finset.le_sup hx)
  refine ⟨a, fun ha => lt_irrefl _ (h a (Finset.mem_union_left _ ha)), ?_⟩
  have hl : load κ b a = (m, p, u) := by
    simp only [load, show a.2 = r from rfl, hr]
    exact ite_eq_left ⟨hm, fun x hx => h x (Finset.mem_union_right _ hx)⟩
  simp [factor, predCol, probeCol, hl]

end

/-- Directed stages of stabilizations. Each nonbase axis supports a spectator. -/
@[ext]
structure Lot (P : Plot κ) where
  scope : Scope
  base_le : P.base ≤ scope
  closed (b : Bool) (a : Ax b) : a ∈ scope b \ P.base b →
    (predCol κ b a).support ⊆ scope b

namespace Lot

variable {P : Plot κ} {s t : P.Lot}

abbrev ax (s : P.Lot) := idx s.scope

instance : PartialOrder P.Lot := .lift scope (fun _ _ => Lot.ext)

theorem le_iff : s ≤ t ↔ s.scope ≤ t.scope := .rfl

theorem mono : Monotone (scope (P := P)) := fun _ _ h => h

instance : OrderBot P.Lot where
  bot := ⟨P.base, le_rfl, by simp⟩
  bot_le := base_le

theorem bot_scope : (⊥ : P.Lot).scope = P.base := rfl

instance : SemilatticeSup P.Lot where
  sup s t := ⟨s.scope ⊔ t.scope, s.base_le.trans le_sup_left, by
    intro b a ha
    obtain ⟨ha, ha'⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp ha with h|h
    · exact (s.closed b a (Finset.mem_sdiff.mpr ⟨h, ha'⟩)).trans Finset.subset_union_left
    · exact (t.closed b a (Finset.mem_sdiff.mpr ⟨h, ha'⟩)).trans Finset.subset_union_right⟩
  le_sup_left _ _ := le_iff.mpr le_sup_left
  le_sup_right _ _ := le_iff.mpr le_sup_right
  sup_le _ _ _ h k := le_iff.mpr (sup_le (mono h) (mono k))

theorem sup_scope : (s ⊔ t).scope = s.scope ⊔ t.scope := rfl

/-- One-axis step. -/
structure Grow (s t : P.Lot) (b : Bool) (a : Ax b) : Prop where
  fresh : a ∉ s.scope b
  old : (predCol κ b a).support ⊆ s.scope b
  more : t.scope b = insert a (s.scope b)
  same (i : Bool) (h : i ≠ b) : t.scope i = s.scope i

variable {b : Bool} {a : Ax b}

theorem Grow.le (h : s.Grow t b a) : s ≤ t := by
  apply le_iff.mpr
  intro i
  by_cases hi : i = b
  · subst i; rw [h.more]; exact Finset.subset_insert _ _
  · rw [h.same i hi]

theorem Grow.mem (h : s.Grow t b a) : a ∈ t.scope b := by rw [h.more]; simp

theorem grow (fresh : a ∉ s.scope b) (old : (predCol κ b a).support ⊆ s.scope b) :
    ∃ t : P.Lot, s.Grow t b a := by
  let u : Scope := Function.update s.scope b (insert a (s.scope b))
  have more : u b = _ := Function.update_self ..
  have same i (hi : i ≠ b) : u i = s.scope i := Function.update_of_ne hi ..
  have h : s.scope ≤ u := by
    intro i
    by_cases hi : i = b
    · subst i; rw [more]; exact Finset.subset_insert _ _
    · rw [same i hi]
  refine ⟨⟨u, s.base_le.trans h, ?_⟩, ⟨fresh, old, more, same⟩⟩
  intro i x hx
  apply Finset.Subset.trans _ (h i)
  by_cases hi : i = b
  · subst i
    rw [more, Finset.mem_sdiff, Finset.mem_insert] at hx
    rcases hx with ⟨(rfl|hx), hx'⟩
    · exact old
    · exact s.closed b x (Finset.mem_sdiff.mpr ⟨hx,hx'⟩)
  · rw [same i hi] at hx
    exact s.closed i x hx

theorem next (h : s < t) : ∃ u ≤ t, ∃ b a, s.Grow u b a := by
  obtain ⟨b, hd⟩ : ∃ b, ¬t.scope b ⊆ s.scope b := not_forall.mp h.not_ge
  obtain ⟨a, ha, ha'⟩ := Finset.exists_min_image _ Prod.fst (Finset.sdiff_nonempty.mpr hd)
  obtain ⟨ht, hs⟩ := Finset.mem_sdiff.mp ha
  have hat : a ∈ t.scope b \ P.base b :=
    Finset.mem_sdiff.mpr ⟨ht, fun he => hs (s.base_le b he)⟩
  have old : (predCol κ b a).support ⊆ s.scope b := by
    intro x hx
    by_contra he
    exact (predCol_level κ b a x hx).not_ge
      (ha' x (Finset.mem_sdiff.mpr ⟨t.closed b a hat hx, he⟩))
  obtain ⟨u, hu⟩ := grow hs old
  refine ⟨u, le_iff.mpr ?_, b, a, hu⟩
  intro i
  by_cases hi : i = b
  · subst i; rw [hu.more]; exact Finset.insert_subset ht (mono h.le b)
  · rw [hu.same i hi]; exact mono h.le i

private def size (s : P.Lot) := ∑ b, (s.scope b).card
private theorem size_mono : Monotone (size (P := P)) :=
  fun _ _ h => Finset.sum_le_sum fun i _ => Finset.card_le_card (mono h i)
private theorem size_grow (h : s.Grow t b a) : s.size < t.size := by
  apply Finset.sum_lt_sum (fun i _ => Finset.card_le_card (mono h.le i))
  refine ⟨b, Finset.mem_univ _, ?_⟩
  rw [h.more, Finset.card_insert_of_notMem h.fresh]
  omega

/-- Lot inclusions are generated by single-axis steps. -/
theorem induction_le {q : P.Lot → Prop} (h : s ≤ t) (base : q s)
    (step : ∀ {u v b a}, s ≤ u → v ≤ t → Grow u v b a → q u → q v) : q t := by
  suffices ∀ x, s ≤ x → x ≤ t → q x → q t from this _ le_rfl h base
  intro x
  induction x using (measure (fun x : P.Lot => t.size - x.size)).wf.induction with
  | h x ih =>
    intro hs ht hx
    rcases ht.eq_or_lt with rfl | ht
    · exact hx
    · obtain ⟨u, hu, b, a, hg⟩ := next ht
      exact ih u (Nat.sub_lt_sub_left (lt_of_lt_of_le (size_grow hg) (size_mono hu)) (size_grow hg))
        (hs.trans hg.le) hu (step hs hu hg hx)

end Lot

variable (P : Plot κ)

theorem lot_axis (b : Bool) (x : Ax b) : ∃ s : P.Lot, x ∈ s.scope b := by
  induction x using (measure (Prod.fst : Ax b → ℕ)).wf.induction with
  | h x ih =>
    let pred := (predCol κ b x).support
    have hex (i : ↥pred) := ih i (predCol_level κ b x i i.property)
    choose prev hprev using hex
    let s := Finset.univ.sup prev
    by_cases hx : x ∈ s.scope b
    · exact ⟨_, hx⟩
    obtain ⟨t, ht⟩ := Lot.grow hx (by
      intro i hi
      have hle : prev ⟨i,hi⟩ ≤ s := Finset.le_sup (Finset.mem_univ _)
      exact Lot.mono hle b (hprev _))
    exact ⟨_, ht.mem⟩

/-- Every scope can be covered by a spectator stage. -/
theorem lot_exists (u : Scope) : ∃ s : P.Lot, u ≤ s.scope := by
  have hex (i : (b : Bool) × idx u b) := P.lot_axis i.1 i.2
  choose s hs using hex
  refine ⟨Finset.univ.sup s, fun b x hx => ?_⟩
  exact Lot.mono (Finset.le_sup (Finset.mem_univ _)) b (hs ⟨b,x,hx⟩)

end Plot

namespace Cell
variable {ι κ ν : Type}

@[expose]
def RowZero (B : Cell ι κ) (i : ι) : Prop :=
  (∀ j, B.A i j = 0) ∧ B.C i = 0

variable {B B' : Cell ι κ} {i : ι}

theorem RowZero.right (h : B.RowZero i) (j : ι) : B.A j i = 0 := (B.A.symm j i).trans (h.1 j)

theorem RowZero.zero : (0 : Cell ι κ).RowZero i := ⟨fun _ => rfl, rfl⟩

theorem RowZero.add (h : B.RowZero i) (h' : B'.RowZero i) :
    (B+B').RowZero i := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [add_A, Herm.add_apply, h.1, h'.1, add_zero]
  · change B.C i + B'.C i = 0
    rw [h.2, h'.2, add_zero]

theorem RowZero.smul (h : B.RowZero i) (r : ℝ) :
    (r • B).RowZero i := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [smul_A, Herm.smul_apply, h.1, smul_zero]
  · change r • B.C i = 0
    rw [h.2, smul_zero]

theorem RowZero.outer {p : ι → ℝ} (hp : p i = 0) (u : κ → ℝ) :
    (outer p u).RowZero i :=
  ⟨fun j => by simp [outer_A, Matrix.vecMulVec_apply, hp],
    funext fun j => by simp [outer_C, Matrix.vecMulVec_apply, hp]⟩

theorem RowZero.res {f : ν → ι} {x : ν} (h : B.RowZero (f x)) :
    (B.res f).RowZero x := ⟨fun _ => h.1 _, h.2⟩

theorem pad_rowZero (B : Cell ι κ) (e : ι ↪ ν) {x : ν} (hx : x ∉ Set.range e) :
    (B.pad e).RowZero x :=
  ⟨fun y => B.A.pad_out_left e hx y, B.pad_C_out e hx⟩

theorem pad_res (B : Cell ι κ) (e : ι ↪ ν) : (B.pad e).res e = B := by
  apply Cell.ext
  · exact Herm.ext fun i j => B.A.pad_in e i j
  · exact Matrix.ext fun i j => congrFun (B.pad_C_in e i) j
  · rfl

theorem eq_pad {B : Cell ι κ} {e : ι ↪ ν} {Z : Cell ν κ}
    (h : Z.res e = B) (h' : ∀ x ∉ Set.range e, Z.RowZero x) : Z = B.pad e := by
  subst B
  apply Cell.ext
  · apply Herm.ext
    intro x y
    by_cases hx : x ∈ Set.range e
    · by_cases hy : y ∈ Set.range e
      · obtain ⟨_,rfl⟩ := hx; obtain ⟨_,rfl⟩ := hy; rw [pad_A, Herm.pad_in]; rfl
      · rw [(h' _ hy).right, (pad_rowZero _ _ hy).right]
    · rw [(h' _ hx).1, (pad_rowZero _ _ hx).1]

  · apply Matrix.ext
    intro x j
    by_cases hx : x ∈ Set.range e
    · obtain ⟨_,rfl⟩ := hx; rw [pad_C_in]; rfl
    · rw [(h' _ hx).2, (pad_rowZero _ _ hx).2]
  · rfl

end Cell

/-- One axis in a specified block. -/
structure DOne (b i : Bool) : Type where
  down : i = b

@[expose] def DOne.star (b : Bool) : DOne b b := ⟨rfl⟩

instance (b i) : Subsingleton (DOne b i) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
instance (b) : Unique (DOne b b) := ⟨⟨.star b⟩, fun _ => Subsingleton.elim ..⟩
instance (b i) : Fintype (DOne b i) := Fintype.ofFinite _

theorem DOne.isEmpty {b i} (h : i ≠ b) : IsEmpty (DOne b i) :=
  ⟨fun x => h x.down⟩

/-- Axes extended by one slot in one block; defeq DSum. -/
abbrev DPlus (ι : Bool → Type) (b : Bool) := fun i => ι i ⊕ DOne b i

/-- Additional slot. -/
@[expose] def DPlus.tip (ι : Bool → Type) (b : Bool) : DPlus ι b b := .inr (.star b)

/-- Add final 1 to a column. -/
@[expose] def plusCol {ι κ : Type} (p : ι → ℝ) : (ι ⊕ κ) → ℝ :=
  Sum.elim p (fun _ => 1)

@[simp] theorem plusCol_inl {ι κ : Type} (p : ι → ℝ) (x : ι) :
    plusCol (κ := κ) p (.inl x) = p x := rfl

@[simp] theorem plusCol_inr {ι κ : Type} (p : ι → ℝ) (x : κ) :
    plusCol p (.inr x) = 1 := rfl

namespace Border

variable {ι κ : Bool → Type}
variable (B : Border ι κ) (b : Bool) (p : ι b → ℝ) (u : κ b → ℝ) (m : ℝ)

/-- Spectator stabilization. Also multiply the multiplier by m. -/
@[expose] def advance : Border (DPlus ι b) κ :=
  (fun i => (B i).pad .inl) + Pi.single b (m⁻¹ • Cell.outer (plusCol p) u)

theorem advance_self :
    B.advance b p u m b = (B b).pad .inl + m⁻¹ • Cell.outer (plusCol p) u := by
  simp [advance]

theorem advance_of_ne {i} (hi : i ≠ b) :
    B.advance b p u m i = (B i).pad .inl := by
  simp [advance, hi]

end Border

namespace Plot.Lot

variable {κ : Bool → Type} [∀ b, Finite (κ b)] {P : Plot κ}

private def extra (s : P.Lot) (b : Bool) := s.scope b \ P.base b

section
variable (κ)

/-- Column contribution in global axes. -/
private def wave (b : Bool) (a : Ax b) : Ax b → ℝ :=
  fun x => if x = a then 1 else predCol κ b a x

private def update (b : Bool) (a : Ax b) : Cell (Ax b) (κ b) :=
  (factor κ b a)⁻¹ • Cell.outer (wave κ b a) (probeCol κ b a)

end

private def total (s : P.Lot) : Border Ax κ :=
  fun b => (P.B₀ b).pad (Function.Embedding.subtype _) + ∑ a ∈ s.extra b, update κ b a

/-- Border at a spectator stage. -/
def B (s : P.Lot) : Border s.ax κ :=
  fun b => (s.total b).res Subtype.val

/-- Multiplier at a spectator stage. -/
def μ (s : P.Lot) :=
  P.μ₀ * ∏ b, ∏ a ∈ s.extra b, factor κ b a

private theorem extra_bot (b : Bool) :
    (⊥ : P.Lot).extra b = ∅ := by simp [extra, bot_scope]

theorem μ_pos (s : P.Lot) : 0 < s.μ :=
  mul_pos P.μ₀_pos <| Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => factor_pos ..

theorem bot_μ : (⊥ : P.Lot).μ = P.μ₀ := by
  simp [μ, extra_bot]

theorem bot_B : (⊥ : P.Lot).B = P.B₀ := by
  funext b
  simp only [B, total, extra_bot, Finset.sum_empty, add_zero]
  exact Cell.pad_res _ _

/-- One spectator step, with the resulting reindexing. -/
structure Step (s t : P.Lot) (b : Bool) (p : s.ax b → ℝ) (u : κ b → ℝ) (m : ℝ) where
  pos : 0 < m
  le : s ≤ t
  iso (i : Bool) : DPlus s.ax b i ≃ t.ax i
  old (i : Bool) (x : s.ax i) : iso i (.inl x) = inc (mono le) i x
  border : (fun i => (t.B i).res (iso i)) = s.B.advance b p u m
  mult : t.μ = s.μ * m

variable {s t : P.Lot} {b : Bool} {a : Ax b}

private theorem total_zero (ha : a ∉ s.scope b) : (s.total b).RowZero a := by
  apply Cell.RowZero.add
  · exact Cell.pad_rowZero _ _ (by rintro ⟨x, rfl⟩; exact ha (s.base_le b x.2))
  apply Finset.sum_induction _ (Cell.RowZero · a) (fun _ _ => Cell.RowZero.add) Cell.RowZero.zero
  intro x hx
  apply Cell.RowZero.smul
  apply Cell.RowZero.outer
  rw [wave, ite_eq_right (ne_of_mem_of_not_mem (Finset.mem_sdiff.mp hx).1 ha).symm]
  by_contra h
  exact ha (s.closed b x hx (Finsupp.mem_support_iff.mpr h))

namespace Grow

variable (h : s.Grow t b a)

include h

private theorem not_extra : a ∉ s.extra b :=
  fun ha => h.fresh (Finset.mem_sdiff.mp ha).1

private theorem extra_self : t.extra b = insert a (s.extra b) := by
  have he : a ∉ P.base b := fun ha => h.fresh (s.base_le b ha)
  simp only [extra, h.more, Finset.insert_sdiff_of_notMem _ he]

private theorem extra_ne {i} (hi : i ≠ b) : t.extra i = s.extra i := by
  rw [extra, extra, h.same i hi]

private theorem mult : t.μ = s.μ * factor κ b a := by
  rw [μ, μ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    h.extra_self, Finset.prod_insert h.not_extra]
  conv => rhs; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
  have hh : (∏ i ∈ Finset.univ.erase b, ∏ x ∈ t.extra i, factor κ i x) =
      (∏ i ∈ Finset.univ.erase b, ∏ x ∈ s.extra i, factor κ i x) :=
    Finset.prod_congr rfl fun i hi => by rw [h.extra_ne (Finset.mem_erase.mp hi).1]
  rw [hh]
  ac_rfl

private theorem total_self : t.total b = s.total b + update κ b a := by
  rw [total, h.extra_self, Finset.sum_insert h.not_extra, total]
  ac_rfl

private theorem total_ne {i} (hi : i ≠ b) : t.total i = s.total i := by
  rw [total, h.extra_ne hi, total]

private def put (i) : DPlus s.ax b i → t.ax i
 | .inl x => inc (mono h.le) i x
 | .inr z => ⟨a, by rcases z with ⟨rfl⟩; exact h.mem⟩

private def iso (i) : DPlus s.ax b i ≃ t.ax i :=
  Equiv.ofBijective (h.put i) (by
    constructor
    · rintro (x|⟨⟨hi⟩⟩) (y|⟨⟨hi⟩⟩) e
      · exact congrArg Sum.inl ((inc (mono h.le) i).injective e)
      · subst i
        have : x.val = a := congrArg Subtype.val e
        exact (h.fresh (this ▸ x.property)).elim
      · subst i
        have : y.val = a := congrArg Subtype.val e.symm
        exact (h.fresh (this ▸ y.property)).elim
      · rfl
    · rintro ⟨x,hx⟩
      by_cases hi : i = b
      · subst i
        have : x = a ∨ x ∈ s.scope b := by rwa [← Finset.mem_insert, ← h.more]
        rcases this with rfl|hs
        · exact ⟨.inr (.star b), rfl⟩
        · exact ⟨.inl ⟨x,hs⟩, rfl⟩
      · exact ⟨.inl ⟨x, by rwa [← h.same i hi]⟩, rfl⟩)

private theorem pad (i) :
    (s.total i).res (Subtype.val ∘ h.iso i) = (s.B i).pad .inl := by
  apply Cell.eq_pad
  · rfl
  rintro (x|⟨⟨rfl⟩⟩) hx
  · exact (hx ⟨_,rfl⟩).elim
  · exact Cell.RowZero.res (total_zero h.fresh)

private theorem wave_eq :
    wave κ b a ∘ (Subtype.val ∘ h.iso b) =
      plusCol (fun x => predCol κ b a x.val) := by
  funext x
  rcases x with x|x
  · exact ite_eq_right (ne_of_mem_of_not_mem x.property h.fresh)
  · exact ite_eq_left rfl

private def step : Step s t b (fun x => predCol κ b a x.val) (probeCol κ b a) (factor κ b a) where
  pos := factor_pos ..
  le := h.le
  mult := h.mult
  iso := h.iso
  old _ _ := rfl
  border := by
    funext i
    rw [B, Cell.res_res]
    by_cases hi : i = b
    · subst i
      rw [h.total_self, Cell.add_res, h.pad, Border.advance_self, update,
        Cell.smul_res, Cell.outer_res, h.wave_eq]
    · rw [h.total_ne hi, h.pad, Border.advance_of_ne _ _ _ _ _ hi]

end Grow

/-- Append one spectator with prescribed data. -/
theorem exists_step (s : P.Lot) (b : Bool) (p : s.ax b → ℝ) (u : κ b → ℝ)
    {m : ℝ} (hm : 0 < m) : ∃ t, Nonempty (Step s t b p u m) := by
  let pe := Finsupp.onFinset (s.scope b)
    (fun x => if h : x ∈ s.scope b then p ⟨x,h⟩ else 0)
    (by intro x; split <;> simp_all)
  obtain ⟨a,ha,hf,hp,hu⟩ := exists_spectator κ b hm pe u (s.scope b)
  obtain ⟨t,h⟩ := grow ha (hp.symm ▸ Finsupp.support_onFinset_subset)
  have hp' : (fun x : s.ax b => predCol κ b a x.val) = p := by
    funext x
    simp [hp, pe, x.property]
  rw [← hp', ← hf, ← hu]
  exact ⟨_, ⟨h.step⟩⟩

/-- Every extension is generated by single spectator steps. -/
theorem step_induction {q : P.Lot → Prop} (h : s ≤ t) (base : q s)
    (step : ∀ {v w b p u m}, s ≤ v → w ≤ t → Step v w b p u m → q v → q w) : q t :=
  induction_le h base (fun h₁ h₂ g => step h₁ h₂ g.step)

/-- Normalize multiplier to 1 by extending. -/
theorem normalize (s : P.Lot) : ∃ t ≥ s, t.μ = 1 := by
  obtain ⟨t, ⟨h⟩⟩ := s.exists_step false 0 0 (inv_pos.mpr s.μ_pos)
  exact ⟨_, h.le, h.mult.trans (mul_inv_cancel₀ s.μ_pos.ne')⟩

end Plot.Lot
end OAI.NumberTheory.BSD.C05
