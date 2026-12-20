module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.RawLaws
public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Weaver Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

namespace Sky
variable (S) [S.Basic]

theorem iris_reindex (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    (e : J ≃ ι) (w t) :
    S.iris (E.submatrix e) (q ∘ e) (w ∘ e) t = S.iris E q w t := by
  let e' := e.sumCongr (Equiv.refl Unit)
  have he : (E.aug (fun i => (q i).rev)).submatrix e' =
      (E.submatrix e).aug (fun i => (q (e i)).rev) := by
    apply Edges.ext; rintro (_|_) (_|_) <;> rfl
  have hw : vaug w t ∘ e' = vaug (w ∘ e) t := by funext i; cases i <;> rfl
  unfold iris
  simp only [Function.comp_apply]
  rw [← he, ← hw]
  exact S.raw_reindex (hE.aug fun i => (hq i).rev) _ _

theorem raw_as_iris (hE : E.Lsc) (w) (i : ι) :
    S.raw E w = S.iris (E.erase i) (E.out i) (verase w i) (w i) := by
  have rev : (fun j => ((E.out i) j).rev) = fun j => E j.val i :=
    funext fun j => E.flip i j
  rw [iris, rev, ← Edges.submatrix_eraseEquiv, ← comp_eraseEquiv, S.raw_reindex hE]

theorem raw_as_iris_add (hE : E.Lsc) (w) (i : ι) (x) :
    S.raw E (w + atOne i x) = S.iris (E.erase i) (E.out i) (verase w i) (w i + x) := by
  rw [S.raw_as_iris hE _ i, verase_add, verase_atOne, add_zero, Pi.add_apply, atOne_self]

theorem raw_aug_as_iris (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    (w s) (i : ι) :
    S.raw (E.aug q) (vaug w s) =
      S.iris ((E.erase i).aug (verase q i)) (vaug (E.out i) (q i))
        (vaug (verase w i) s) (w i) := by
  have eq : (E.aug q).out (.inl i) ∘ eraseInl i Unit = vaug (E.out i) (q i) := by
    funext j; cases j <;> rfl
  rw [S.raw_as_iris (hE.aug hq) _ (.inl i),
    ← S.iris_reindex ((hE.aug hq).erase _) _ (eraseInl i Unit),
    eq, Edges.submatrix_eraseInl, comp_eraseInl, vaug_inl]
  exact fun _ => hE.aug hq _ _

end Sky

/-! ### Sum indices -/

abbrev embedLeft (ι J : Type) : ι ↪ ι ⊕ J :=
  ⟨Sum.inl, Sum.inl_injective⟩

abbrev embedRight (ι J : Type) : J ↪ ι ⊕ J :=
  ⟨Sum.inr, Sum.inr_injective⟩

theorem dividesSum (ι J : Type) : Divides (embedLeft ι J) (embedRight ι J) where
  disj _ _ := Sum.inl_ne_inr
  cover
    | .inl i => .inl ⟨i,rfl⟩
    | .inr j => .inr ⟨j,rfl⟩

abbrev rootSlot (ι : Type) : ι ⊕ Unit := .inr ()
abbrev bud (ι : Type) : ι ↪ ι ⊕ Unit := embedLeft ι Unit

theorem removesRoot (ι : Type) : Removes (rootSlot ι) (bud ι) where
  ne _ := Sum.inl_ne_inr
  cover
    | .inl i, _ => ⟨i,rfl⟩
    | .inr _, h => (h rfl).elim

@[simp] theorem comp_bud_vaug {ι α : Type} (w : ι → α) (s : α) :
    vaug w s ∘ bud ι = w := rfl

@[simp] theorem vaug_root {ι α : Type} (w : ι → α) (s : α) :
    vaug w s (rootSlot ι) = s := rfl

omit [Finite ι] in
@[simp] theorem Edges.submatrix_bud (E : Edges ι (Profile G)) (p) :
    (E.aug p).submatrix (bud ι) = E := rfl

omit [Finite ι] in
@[simp] theorem Edges.aug_root (E : Edges ι (Profile G)) (p) (i) :
    E.aug p (rootSlot ι) (bud ι i) = (p i).rev := rfl

namespace Weaver.Cloth
variable (c : L.Cloth ι)

/-- The opposite cut seen by a probe. -/
def fieldCut (E : Edges ι (Profile G)) (q : ι → Profile G) : W.G.Cut :=
  c.sec E ⊓ c.kernels q

theorem field_le_sec (E q) : c.fieldCut E q ≤ c.sec E := inf_le_left
theorem field_le_kernels (E q) : c.fieldCut E q ≤ c.kernels q := inf_le_right
theorem field_le (E q) : c.fieldCut E q ≤ c.full := (c.field_le_sec ..).trans (c.sec_le _)

theorem reg_field (h : L.Link R S) (E) (hq : ∀ i, S.regular (q i)) :
    W.Reg c.obj (c.fieldCut E q) := by
  have := h.ready
  exact (c.reg_sec E).inf (c.reg_kernels h hq)

section
variable [L.Ready]

@[simp] theorem field_zero (E) : c.fieldCut E 0 = c.sec E := by
  rw [fieldCut, c.kernels_zero, inf_eq_left.mpr (c.sec_le _)]

@[simp] theorem zero_field (q) : c.fieldCut 0 q = c.kernels q := by
  rw [fieldCut, c.sec_zero, inf_eq_right.mpr (c.kernels_le _)]

theorem field_sup (E q r) : c.fieldCut E (q ⊔ r) = c.fieldCut E q ⊓ c.fieldCut E r := by
  unfold fieldCut
  rw [c.kernels_sup, inf_inf_inf_comm, inf_idem]

theorem field_anti (E) : Antitone (c.fieldCut E) :=
  fun _ _ h => inf_le_inf le_rfl (c.kernels_anti h)

theorem field_le_split (d : Divides f g) (E q) :
    c.fieldCut E q ≤
      (c.pull f).fieldCut (E.submatrix f) (q ∘ f) *
      (c.pull g).fieldCut (E.submatrix g) (q ∘ g) := by
  unfold fieldCut
  rw [← Cut.mul_inf_mul_cut ((c.pull f).sec_le _) ((c.pull f).kernels_le _)
    ((c.pull g).sec_le _) ((c.pull g).kernels_le _), c.kernels_split d]
  exact inf_le_inf (c.sec_le_split d E) le_rfl

theorem field_peel {i} (d : Removes i f) (E q) :
    c.fieldCut E q =
      (c.pull f).incident (c.slot i) (fun j => E i (f j)) ⊓
        (c.slot i).ker (q i) * (c.pull f).fieldCut (E.submatrix f) (q ∘ f) := by
  rw [fieldCut, c.sec_kernels_peel d, (c.pull f).net_diag ((c.basic i).ker_le _)
    (inf_le_left.trans ((c.pull f).sec_le _))]
  rfl

theorem field_le_peel {i} (d : Removes i f) (E q) :
    c.fieldCut E q ≤
      (c.slot i).ker (q i) * (c.pull f).fieldCut (E.submatrix f) (q ∘ f) := by
  rw [c.field_peel d]; exact inf_le_right

theorem field_eq_peel {i} (d : Removes i f) (h : ∀ j, E i (f j) = 0) (q) :
    c.fieldCut E q =
      (c.slot i).ker (q i) * (c.pull f).fieldCut (E.submatrix f) (q ∘ f) := by
  apply le_antisymm (c.field_le_peel d E q)
  have sec : c.sec E = (c.fiber i).full * (c.pull f).sec (E.submatrix f) := by
    rw [c.sec_split d.divides.symm (fun _ j => h j),
      (c.pull (spot i)).sec_single, (c.pull (spot i)).full_single ()]; rfl
  conv_rhs => rw [fieldCut, sec, c.kernels_peel d]
  exact le_inf (mul_le_mul' ((c.basic i).ker_le _) ((c.pull f).field_le_sec ..))
    (mul_le_mul' le_rfl ((c.pull f).field_le_kernels ..))

end

/-- Extend with a probe at a fresh color. -/
def grow {z : ℝ} (hz : z ∉ Set.range c.color) (t : ℝ) : L.Cloth (ι ⊕ Unit) where
  color := ⟨vaug (c.color) z, by
    rintro (i|_) (j|_) h
    · exact congrArg _ (c.color.injective h)
    · exact (hz ⟨i,h⟩).elim
    · exact (hz ⟨j,h.symm⟩).elim
    · rfl⟩
  width := vaug c.width t

omit [W.Core] [Finite ι] in
@[simp] theorem grow_pull {z : ℝ} (hz : z ∉ Set.range c.color) (t) :
    (c.grow hz t).pull (bud ι) = c := rfl

omit [Finite ι] in
@[simp] theorem grow_slot {z : ℝ} (hz : z ∉ Set.range c.color) (t) :
    (c.grow hz t).slot (rootSlot ι) = L.tape z t := rfl

omit [W.Core] in
theorem fresh : ∃ z, z ∉ Set.range c.color :=
  (Set.finite_range c.color).exists_notMem

/-- Deletion read off by lengths of a diagonal with opposite masks. -/
theorem len_probe (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    {z} (hz : z ∉ Set.range c.color) (t) (F H : ι → Profile G) :
    len ((c.net (c.fieldCut E F ⊓ c.shades H)).diag
      (L.tape z t) (W.η.ob (L.tape z t).obj).full q) =
      S.iris E q (fun i => c.width i - (F i).mass - (H i).mass) t := by
  have := h.ready
  have := h.shaded
  let b := c.grow hz t
  let i := rootSlot ι
  let A := E.aug (fun j => (q j).rev)
  have hy : b.kernels (vaug F 0) ⊓ b.shades (vaug H 0) =
      (b.fiber i).full * (c.kernels F ⊓ c.shades H) := by
    rw [← b.kAll_false, ← b.kAll_true, b.kAll_peel false (removesRoot ι),
      b.kAll_peel true (removesRoot ι), vaug_root, vaug_root, b.needle_zero, b.needle_zero]
    exact (Cut.mul_inf_cut (le_refl (b.fiber i).full) (c.kernels_le F) (c.shades_le H)).symm
  have hA : A.Lsc := hE.aug fun j => (hq j).rev
  have row : (fun j => A i (bud ι j)) = q := funext fun j => (q j).rev_rev
  have hw : (fun j => b.width j - (vaug F 0 j).mass - (vaug H 0 j).mass) =
      vaug (fun j => c.width j - (F j).mass - (H j).mass) t := by
    funext j
    cases j with
    | inl _ => rfl
    | inr u => simp [b, grow]
  have eq := h.deletion b hA (vaug F 0) (vaug H 0)
  rw [hw, inf_assoc, hy, b.sec_inf_peel (removesRoot ι) A le_rfl
    (inf_le_left.trans (c.kernels_le F)), row] at eq
  rw [fieldCut, inf_assoc]
  exact eq

theorem len_field_shades (h : L.Link R S) (hE : E.Lsc) (p H) :
    len (c.fieldCut E p ⊓ c.shades H) =
      S.irisLen E p (fun i => c.width i - (H i).mass) := by
  rw [fieldCut, h.deletion c hE, Sky.irisLen]
  exact congrArg _ (funext fun _ => sub_right_comm ..)

theorem len_field (h : L.Link R S) (hE : E.Lsc) (p) :
    len (c.fieldCut E p) = S.irisLen E p c.width := by
  have := h.ready
  have := h.shaded
  simpa [inf_eq_left.mpr (c.field_le E p)] using c.len_field_shades h hE p 0

theorem len_probe_field (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    {z} (hz : z ∉ Set.range c.color) (t) (F) :
    len ((c.net (c.fieldCut E F)).diag (L.tape z t) (W.η.ob (L.tape z t).obj).full q) =
      S.iris E q (fun i => c.width i - (F i).mass) t := by
  have := h.ready
  have := h.shaded
  simpa [inf_eq_left.mpr (c.field_le E F)] using c.len_probe h hE hq hz t F 0

variable [C08.StarTheory.{0}] [W.Scaled] [R.Law] [R.HasTapes]

theorem cap_field_shades (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc) (H t) :
    W.cap c.obj (c.fieldCut E q ⊓ c.shades H) t =
      S.iris E q (fun i => c.width i - (H i).mass) t := by
  have := h.ready
  have := h.shaded
  obtain ⟨z,hz⟩ := c.fresh
  let M := c.fieldCut E 0 ⊓ c.shades H
  have hm : W.Clear c.obj M := by
    unfold M; rw [field_zero]; exact (c.clear_sec E).inf (c.clear_shades H)
  have ker : (c.net M).kernel q 1 = c.fieldCut E q ⊓ c.shades H := by
    rw [c.net_kernel hm.le]
    simp [M, inf_right_comm (c.sec E) (c.shades H)]
    rfl
  calc
    _ = W.cap c.obj _ (max t 0) := by
      rcases le_total t 0 with ht|ht
      · rw [max_eq_right ht, c.neutral.cap_zero, c.neutral.cap_nonpos _ ht]
      · rw [max_eq_left ht]
    _ = len ((c.net M).diag (L.tape z t) (W.η.ob (L.tape z t).obj).full q) := by
      have eq := (h.normal z t).star_spec.clear
        (c.input_net h.toNormal hm.reg) (c.clear_net hm) hq 1
      rw [Z.R_one, Coh.capAt_one, ker] at eq
      exact eq
    _ = _ := by simpa only [Pi.zero_apply, Profile.mass_zero, sub_zero]
      using c.len_probe h hE hq hz t 0 H

theorem cap_field (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc) (t) :
    W.cap c.obj (c.fieldCut E q) t = S.iris E q c.width t := by
  have := h.ready
  have := h.shaded
  simpa [inf_eq_left.mpr (c.field_le E q)] using c.cap_field_shades h hE hq 0 t

end Weaver.Cloth
end OAI.NumberTheory.BSD.RADCOM.C09
