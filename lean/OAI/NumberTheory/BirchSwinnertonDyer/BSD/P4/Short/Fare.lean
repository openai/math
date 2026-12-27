module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist

/-!
### Cheap allowance calculus; reindexing short edges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {α β : Type} {u : α → ℝ} {v : β → ℝ}

abbrev sub (r : β → α) {J : Type*} [AddCommGroup J] [Controls J] (x : Ctrl u J) :
    Ctrl (fun j => u (r j)) J :=
  Ctrl.reindex r (Lin.refl _) x

lemma rev_smul (w : Ctrl u ℝ) (s : Ctrl u Seam) :
    rev (w • s) = w • rev s :=
  Ctrl.ext (funext fun i => SMulFlip.rev_smul (w i) (s i))

namespace Fare
variable {s t : Ctrl u Seam} {a b a' b' : Ctrl u ℝ}

lemma cheap (s : Ctrl u Seam) {ε : Ctrl u ℝ} (he : UnitScale u ε) :
    ∃ y, Fare s ε y := by
  obtain ⟨_,_,h,h'⟩ := s.exists_allowance_le he.pos he.inv
  exact ⟨_,_,_,h,h',le_rfl⟩

lemma reindex (h : Fare s a b) (r : β → α) (hr : Lin v (u ∘ r)) :
    Fare (Ctrl.reindex r hr s) (Ctrl.reindex r hr a) (Ctrl.reindex r hr b) := by
  obtain ⟨x,y,h,hx,hy⟩ := h
  exact ⟨Ctrl.reindex r hr x, Ctrl.reindex r hr y, h.map (GeoMap.reindex Seam Seam r hr),
    fun _ => hx _, fun _ => hy _⟩

lemma comp (h : Fare s a b) (r : β → α) :
    Fare (sub r s) (sub r a) (sub r b) :=
  h.reindex r (Lin.refl _)

lemma smul {w : Ctrl u ℝ} (h : Fare s a b)
    (hw : 0 ≤ w) (ha : w * a ≤ a') (hb : w * b ≤ b') :
    Fare (w • s) a' b' := by
  let f : Ctrl u Seam →+o Ctrl u Seam :=
    { toFun := (w • ·)
      map_zero' := smul_zero _
      map_add' := smul_add _
      monotone' := fun _ _ h i => smul_le_smul_of_nonneg_left (h i) (hw i) }
  have hf (s : Ctrl u Seam) : mass (f s) = w * mass s := by
    ext i
    exact Seam.mass_smul (s i) (w i)
  let g : GeoMap (Ctrl u Seam) (Ctrl u Seam) (Ctrl u Seam) (Ctrl u Seam) :=
    { pole := f
      seam := f
      scale :=
        { toFun := (w * ·)
          map_zero' := mul_zero _
          map_add' := mul_add _
          monotone' := fun _ _ h => mul_le_mul_of_nonneg_left h hw }
      mass_pole := hf
      mass_seam := hf
      rev_seam := fun s => (rev_smul _ s).symm
      null_seam := fun _ h i => Seam.smul_mem_nulls (w i) (h i)
      apart_seam := fun _ _ h i z =>
        (h i z).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _) }
  obtain ⟨x,y,h,hx,hy⟩ := h
  exact ⟨w * x,w * y,h.map g,(mul_le_mul_of_nonneg_left hx hw).trans ha,
    (mul_le_mul_of_nonneg_left hy hw).trans hb⟩

theorem of_null (hs : s ∈ nulls _) : Fare s 0 0 :=
  ⟨0,0,Allowance.of_null hs,le_rfl,le_rfl⟩

theorem zero : Fare (0 : Ctrl u Seam) 0 0 := of_null (nulls _).zero_mem

theorem left_nonneg (h : Fare s a b) : 0 ≤ a := by
  obtain ⟨_,_,h,e,_⟩ := h
  exact h.nonneg_left.trans e

theorem rev (h : Fare s a b) : Fare (SeamFlip.rev s) b a := by
  obtain ⟨x,y,h,e,f⟩ := h
  exact ⟨y,x,h.rev,f,e⟩

theorem right_nonneg (h : Fare s a b) : 0 ≤ b :=
  h.rev.left_nonneg

theorem neg (h : Fare s a b) : Fare (-s) a b := by
  obtain ⟨x,y,h,e,f⟩ := h
  exact ⟨x,y,h.neg,e,f⟩

theorem mono (h : Fare s a b) (ha : a ≤ a') (hb : b ≤ b') : Fare s a' b' := by
  obtain ⟨x,y,h,e,f⟩ := h
  exact ⟨x,y,h,e.trans ha,f.trans hb⟩

theorem congr (h : Fare s a b) (ht : t-s ∈ nulls _) : Fare t a b := by
  obtain ⟨x,y,h,e,f⟩ := h
  exact ⟨x,y,h.congr ht,e,f⟩

variable {I : Type*} [DecidableEq I]

/-- Extra charges on two axes. -/
def surcharge (x y : I) (a b : Ctrl u ℝ) : I → Ctrl u ℝ :=
  fun i => if i=x then a else if i=y then b else 0

@[simp] theorem surcharge_left (x y : I) :
    surcharge x y a b x = a := _root_.ite_eq_left rfl

@[simp] theorem surcharge_right {x y : I} (ne : x ≠ y) :
    surcharge x y a b y = b := by simp [surcharge, ne.symm]

@[simp] theorem surcharge_out {x y i : I} (hx : i ≠ x) (hy : i ≠ y) :
    surcharge x y a b i = 0 := by simp [surcharge, hx, hy]

variable [Finite I]

/-- Change one seam in a bill, adding the new fare as a surcharge.
This version makes no use of the old cost on that pair. -/
theorem replace {S T : SeamTuple I (Ctrl u Seam)} {x y : I} (ne : x ≠ y)
    (h : Fare (T x y) a b) {v : I → Ctrl u ℝ}
    (hs : S.Fits Set.univ v)
    (ht : ∀ i j, (i,j) ≠ (x,y) → (i,j) ≠ (y,x) → T i j = S i j) :
    T.Fits Set.univ (v + surcharge x y a b) := by
  obtain ⟨c,hc,hb⟩ := SeamTuple.fits_def.mp hs
  let d (i j : I) :=
    c i j +
    if i = x ∧ j = y then a else if i = y ∧ j = x then b else 0
  apply SeamTuple.Fits.of_bounds (c:=d)
  · exact fun _ _ => Set.toFinite _
  · intro i _ j _
    change Fare _ _ _
    have xy : Fare (T x y) (d x y) (d y x) := by

      have nn i j : 0 ≤ c i j := hc.nonneg trivial trivial
      exact h.mono (by simp [d, nn]) (by simp [d, ne.symm, nn])
    by_cases hxy : i = x ∧ j = y
    · rwa [hxy.1,hxy.2]
    by_cases hyx : i = y ∧ j = x
    · rw [hyx.1,hyx.2]
      simpa using xy.rev
    rw [ht i j (by simpa using hxy) (by simpa using hyx)]
    exact ⟨_,_,hc.applies i trivial j trivial,
      by simp [d, hxy, hyx], by simp [d, mt And.symm hxy, mt And.symm hyx]⟩
  · intro i _
    refine le_trans ?_ (add_le_add (hb i trivial) le_rfl)
    let := Fintype.ofFinite I
    simp only [SeamTuple.due_univ_eq_sum, d, Finset.sum_add_distrib, add_le_add_iff_left]
    by_cases hx : i = x
    · subst i
      simp [ne]
    by_cases hy : i = y
    · subst i
      simp [hx, ne]
    · simp [hx, hy]

variable {S : SeamTuple I (Ctrl u Seam)} {x y : I} {v : I → Ctrl u ℝ}

theorem add_pair (h : Fare s a b) (ne : x ≠ y) (hs : S.Fits Set.univ v)
    (h0 : S x y ∈ nulls _) :
    (S + SeamTuple.pair x y s).Fits Set.univ (v + surcharge x y a b) := by
  refine replace ne (h.congr ?_) hs ?_
  · simpa [ne]
  intro i j h₁ h₂
  simp only [ne_eq, Prod.mk.injEq] at h₁ h₂
  simp [SeamTuple.pair_apply,h₁,mt And.symm h₂]

theorem sub_pair (h : Fare s a b) (ne : x ≠ y) (hs : S.Fits Set.univ v)
    (h0 : S x y ∈ nulls _) :
    (S - SeamTuple.pair x y s).Fits Set.univ (v + surcharge x y a b) := by
  simpa [sub_eq_add_neg] using h.neg.add_pair ne hs h0

theorem pair (h : Fare s a b) (ne : x ≠ y) :
    (SeamTuple.pair x y s).Fits Set.univ (surcharge x y a b) := by
  simpa using h.add_pair ne .zero (by simp)

end Fare

namespace Edge

theorem end_comp {s : Ctrl u Seam} {w ε : Ctrl u ℝ} (h : EndGood s w ε)
    (r : β → α) : EndGood (sub r s) (sub r w) (sub r ε) where
  radius _ := h.radius _
  norm _ := h.norm _
  thin _ := h.thin _
  gap _ := h.gap _
  fare := h.fare.comp r

def comp (E : Edge u) (r : β → α) : Edge (fun j => u (r j)) where
  toShares := E.toShares.comp r
  ε := sub r E.ε
  ε_unit := E.ε_unit.comp r
  ε_small _ := E.ε_small _
  w_small _ := E.w_small _
  s := sub r E.s
  nonneg _ := E.nonneg _
  left := end_comp E.left r
  right := end_comp E.right r
  energy _ := E.energy _

@[simp] theorem shares_comp (E : Edge u) (r : β → α) :
    (E.comp r).toShares = E.toShares.comp r := rfl

@[simp] theorem s_comp (E : Edge u) (r : β → α) :
    (E.comp r).s = sub r E.s := rfl

@[simp] theorem ε_comp (E : Edge u) (r : β → α) :
    (E.comp r).ε = sub r E.ε := rfl

def Pad.comp {E : Edge u} {δ} (Z : E.Pad δ) (r : β → α) :
    (E.comp r).Pad (sub r δ) where
  z := sub r Z.z
  nonneg _ := Z.nonneg _
  short := Z.short.reindex r (Lin.refl _)
  apart _ := Z.apart _
  left _ := Z.left _
  right _ := Z.right _
  energy _ := Z.energy _
  fare := Z.fare.comp r
  residual := Z.residual.comp r

theorem Faces.comp {E : Edge u} {F dual} (h : E.Faces F dual) (r : β → α) :
    (E.comp r).Faces F (fun j => dual (r j)) := fun _ => h _

def flip (E : Edge u) : Edge u :=
  { E with
    s := rev E.s
    nonneg := rev_nonneg.mpr E.nonneg
    left := E.right
    right := (SeamFlip.rev_rev E.s).symm ▸ E.left
    energy := fun i =>
      show (E.s i).toProfile.transpose.energy ≤ _ from by simpa using E.energy i }

@[simp] theorem shares_flip (E : Edge u) : E.flip.toShares = E.toShares := rfl

@[simp] theorem s_flip (E : Edge u) : E.flip.s = rev E.s := rfl

@[simp] theorem ε_flip (E : Edge u) : E.flip.ε = E.ε := rfl

end Edge

@[simp] theorem sub_apply {J : Type*} [AddCommGroup J] [Controls J]
    (r : β → α) (x : Ctrl u J) (j) : sub r x j = x (r j) := rfl

@[simp] theorem Shares.n_comp (s : Shares u) (r : β → α) (j) :
    (s.comp r).n j = s.n (r j) := rfl

@[simp] theorem Shares.w_comp (s : Shares u) (r : β → α) :
    (s.comp r).w = sub r s.w := rfl

theorem Shares.Multiplies.comp {s : Shares u} {b} (h : s.Multiplies b) (r : β → α) :
    (s.comp r).Multiplies b := fun _ => h _

/-- Uniformly scaling one fixed seam: allowance costs scale with it. -/
theorem scale_allowance {s : Seam} {a b : ℝ} (h : Allowance s a b)
    (c : Ctrl u ℝ) (hc : 0 ≤ c) :
    Fare (c • Ctrl.const u s) (c * Ctrl.const u a) (c * Ctrl.const u b) := by
  have h₁ : Allowance (Ctrl.const u s) (Ctrl.const u a) (Ctrl.const u b) :=
    h.map (GeoMap.const Seam Seam u)
  exact Fare.smul ⟨_,_,h₁,le_rfl,le_rfl⟩ hc le_rfl le_rfl

theorem cheap_scale (s : Seam) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 ≤ b ∧
    ∀ {α : Type} {u : α → ℝ} (c : Ctrl u ℝ), 0 ≤ c →
      Fare (c • Ctrl.const u s) (c * Ctrl.const u a) (c * Ctrl.const u b) := by
  have h := s.allow_allowance a
  refine ⟨_, h.nonneg_right, fun {_ _} c hc => (scale_allowance h c hc).mono ?_ le_rfl⟩
  exact mul_le_mul_of_nonneg_left (fun _ => s.allow_mu ha) hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
