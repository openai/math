module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Glass

/-!
# Normalized coefficient window lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff

open Section
open scoped ENNReal

variable {L M : Type} [CompleteLattice L] [CompleteLattice M] {a b : L}

@[ext] structure Pane (h : a ≤ b) where
  val : L
  lo : a ≤ val
  hi : val ≤ b

namespace Pane
variable (h : a ≤ b)

instance : Lattice (Pane h) where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := Pane.ext (le_antisymm h k)
  sup x y := ⟨x.val ⊔ y.val, le_sup_of_le_left x.lo, sup_le x.hi y.hi⟩
  inf x y := ⟨x.val ⊓ y.val, le_inf x.lo y.lo, inf_le_of_left_le x.hi⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

instance : CompleteLattice (Pane h) where
  bot := ⟨a, le_rfl, h⟩
  top := ⟨b, h, le_rfl⟩
  bot_le x := x.lo
  le_top x := x.hi
  sSup s := ⟨a ⊔ ⨆ x ∈ s, x.val, le_sup_left,
    sup_le h (iSup₂_le fun x _ => x.hi)⟩
  sInf s := ⟨b ⊓ ⨅ x ∈ s, x.val, le_inf h (le_iInf₂ fun x _ => x.lo), inf_le_left⟩
  isLUB_sSup _ := ⟨fun x hx => le_sup_of_le_right <| le_iSup₂_of_le x hx le_rfl, fun y hy =>
    sup_le y.lo <| iSup₂_le fun _ hx => hy hx⟩
  isGLB_sInf _ := ⟨fun x hx => inf_le_of_right_le <| iInf₂_le_of_le x hx le_rfl, fun y hy =>
    le_inf y.hi <| le_iInf₂ fun _ hx => hy hx⟩

variable {h} (x y : Pane h)

@[simp] lemma le_val : x.val ≤ y.val ↔ x ≤ y := Iff.rfl
@[simp] lemma val_sup : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_inf : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_bot : (⊥ : Pane h).val = a := rfl
@[simp] lemma val_top : (⊤ : Pane h).val = b := rfl

variable {ι : Sort*} (f : ι → Pane h)
lemma val_iSup : (⨆ i, f i).val = a ⊔ ⨆ i, (f i).val := by
  change a ⊔ (⨆ x ∈ Set.range f, x.val) = _
  rw [iSup_range]
lemma val_iInf : (⨅ i, f i).val = b ⊓ ⨅ i, (f i).val := by
  change b ⊓ (⨅ x ∈ Set.range f, x.val) = _
  rw [iInf_range]


lemma val_sup' [Nonempty ι] : (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [val_iSup, sup_eq_right]
  apply le_iSup_of_le (Classical.arbitrary ι); exact lo _
lemma val_inf' [Nonempty ι] : (⨅ i, f i).val = ⨅ i, (f i).val := by
  rw [val_iInf, inf_eq_right]
  apply iInf_le_of_le (Classical.arbitrary ι); exact hi _

instance [IsModularLattice L] : IsModularLattice (Pane h) where
  sup_inf_le_assoc_of_le {x} y {z} e := IsModularLattice.sup_inf_le_assoc_of_le y.val
    (show x.val ≤ z.val from e)
instance [MeetCont L] : MeetCont (Pane h) where
  inf_iSup_dir {ι f} hf x := by
    rcases isEmpty_or_nonempty ι with _|_
    · rw [iSup_of_empty, iSup_of_empty, inf_bot_eq]
    apply Pane.ext
    rw [val_inf, val_sup', val_sup']
    exact MeetCont.inf_iSup_dir (α := L) hf x.val

variable (h)
def clip (x : L) : Pane h :=
  ⟨x ⊓ b ⊔ a, le_sup_right, sup_le inf_le_right h⟩
@[simp] lemma val_clip (x : L) : (clip h x).val = x ⊓ b ⊔ a := rfl
lemma clip_mono : Monotone (clip h) := fun _ _ e => sup_le_sup (inf_le_inf e le_rfl) le_rfl

/-- Integral lift to the interval below x. -/
lemma unclip [IsModularLattice L] {z} {x : Pane h} (le : x ≤ clip h z) :
    (x.val ⊓ z) ⊔ a = x.val := by
  rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le _ x.lo, inf_eq_right]
  exact (show x.val ≤ _ from le).trans <| sup_le (le_sup_of_le_right inf_le_left) le_sup_left

variable {c d : M}
def map (k : c ≤ d) (φ : CompleteLatticeHom L M) (l : φ a = c) (u : φ b = d) :
    CompleteLatticeHom (Pane h) (Pane k) where
  toFun x := ⟨φ x.val, l ▸ OrderHomClass.mono φ x.lo, u ▸ OrderHomClass.mono φ x.hi⟩
  map_sSup' s := by
    rw [sSup_image, sSup_eq_iSup]
    apply Pane.ext
    simp only [val_iSup]
    simp only [map_sup, map_iSup,l]
  map_sInf' s := by
    rw [sInf_image, sInf_eq_iInf]
    apply Pane.ext
    simp only [val_iInf]
    simp only [map_inf, map_iInf,u]

instance [Ranked L] : Ranked (Pane h) where
  rk x := (rk x.val - rk a)/(rk b - rk a)
  rk_strictMono := by
    intro x y e
    have l := rk_strictMono (show x.val < y.val from lt_of_le_not_ge e.le e.not_ge)
    exact div_lt_div_of_pos_right (sub_lt_sub_right l _) (sub_pos.mpr <|
      (rk_mono x.lo).trans_lt <| l.trans_le (rk_mono y.hi))
  rk_sup_add_rk_inf x y := by
    rw [val_sup,val_inf,← add_div,← add_div]
    congr 1; linarith [rk_sup_add_rk_inf x.val y.val]

lemma rk_eq [Ranked L] (x : Pane h) : rk x = (rk x.val - rk a)/(rk b - rk a) := rfl

def scaled (d : ℝ≥0∞) (g : Gap L) : Gap (Pane h) where
  run x y := d * g x.val y.val
  zero e := by rw [g.zero e,mul_zero]
  add e f := by rw [← mul_add,g.add e f]
  sup _ _ := by rw [val_sup,g.sup]
  inf _ _ := by rw [val_inf,g.inf]

lemma lower {g : Gap L} (lg : g.Lower) (d) : (scaled h d g).Lower := by
  intro ι f hf x
  change d * g _ _ = ⨆ i, d * g (f i).val _
  rw [val_iSup, sup_comm, g.trim_sup _ x.lo, lg hf, ENNReal.mul_iSup]

lemma upper {g : Gap L} (ug : g.Upper) (d) : (scaled h d g).Upper := by
  intro ι f hf x
  change d * g _ _ = ⨆ i, d * g _ (f i).val
  rw [val_iInf, inf_comm, g.trim_inf x.hi, ug hf, ENNReal.mul_iSup]

end Pane

end OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff
