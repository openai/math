module

public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
public import OAI.NumberTheory.BSD.RADCOM.MatrixUnits
import Mathlib.GroupTheory.Exponent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC

variable {C : Sheet} [C.Linear KB] {V : C.Ob} {Λ α β : Type}

namespace Grid

/-- Which coordinates we retain, and how to lift shifts. -/
structure Selection (α β : Type) where
  keep : α → β
  pad : (α → Γ) →+ (β → Γ)
  pad_keep (x i) : pad x (keep i) = x i

namespace Selection

variable (p : Selection α β)

/-- Restrict the joint space. -/
def loc (w : GridBase β Λ) : GridBase α Λ :=
  (w.1, fun i => w.2 (p.keep i))

def word (I : Type) : Selection (I × α) (I × β) where
  keep x := (x.1, p.keep x.2)
  pad := {
    toFun x i := p.pad (fun j => x (i.1, j)) i.2
    map_zero' := funext fun i => congrFun (map_zero p.pad) i.2
    map_add' _ _ := funext fun i => congrFun (map_add p.pad _ _) i.2
  }
  pad_keep _ _ := p.pad_keep _ _

/-- Keep left summand. -/
def inl : Selection α (α ⊕ β) where
  keep := Sum.inl
  pad := {
    toFun x := Sum.elim x 0
    map_zero' := funext (by rintro (_|_) <;> rfl)
    map_add' _ _ := funext (by
      rintro (_|_)
      · rfl
      · exact (zero_add (0 : Γ)).symm)
  }
  pad_keep _ _ := rfl

structure Spare (t : β) : Prop where
  unused (i) : p.keep i ≠ t
  pad (x) : p.pad x t = 0

lemma spare_inr (j : β) : (inl (α := α)).Spare (.inr j) where
  unused _ := Sum.inl_ne_inr
  pad _ := rfl

lemma Spare.word {p : Selection α β} {t} (ht : p.Spare t)
    {I : Type} (i : I) : (p.word I).Spare (i,t) where
  unused j e := ht.unused j.2 (congrArg Prod.snd e)
  pad _ := ht.pad _

end Selection

variable (g : Grid V β Λ) (p : Selection α β)

def select : Grid V α Λ where
  B := g.B.comp (AlgHom.pi fun w => Pi.evalAlgHom _ _ (p.loc w))
  σ a := g.σ (p.pad a)
  σ_zero := by rw [map_zero, σ_zero]
  σ_add _ _ := by rw [map_add, σ_add]
  σ_mul_B a f := by
    change _ * g.B (fun w => f (p.loc w)) =
      g.B (fun w => f ((p.loc w).1, (p.loc w).2 - a)) * _
    rw [g.σ_mul_B]
    refine congrArg (· * _) (congrArg g.B (funext fun w => congrArg f (Prod.ext rfl ?_)))
    funext i
    change _ - p.pad a (p.keep i) = _ - _
    rw [p.pad_keep]
    rfl

lemma select_B (f) : (g.select p).B f = g.B (fun w => f (p.loc w)) := rfl
lemma select_σ (a) : (g.select p).σ a = g.σ (p.pad a) := rfl

lemma Integral.select {g : Grid V β Λ} {d} (h : g.Integral d)
    (p : Selection α β) : (g.select p).Integral d where
  B _ := h.B _
  σ _ := h.σ _

end Grid

namespace WordGrid

variable [C.Tensor] (g : WordGrid V β Λ)

def select (p : Grid.Selection α β) : WordGrid V α Λ where
  letter := g.letter.select p
  word I _ _ _ := (g.word I).select (p.word I)

variable {g}

lemma Valid.select (h : g.Valid) (p : Grid.Selection α β) :
    (g.select p).Valid where
  unary := {
    on := h.unary.on
    iso := h.unary.iso
    σ a := h.unary.σ ((p.word Unit).pad a)
    B f := h.unary.B (f ∘ p.loc)
  }
  rename {I J} _ _ _ _ _ _ e := {
    on := (h.rename e).on
    iso := (h.rename e).iso
    σ a := (h.rename e).σ ((p.word I).pad a)
    B f := (h.rename e).B (f ∘ (p.word J).loc)
  }
  split {I J K} _ _ _ _ _ _ _ _ _ e := {
    on := (h.split e).on
    iso := (h.split e).iso
    σ a := (h.split e).σ ((p.word I).pad a)
    B f g := (h.split e).B (f ∘ (p.word J).loc) (g ∘ (p.word K).loc)
  }

lemma Integral.select {U : Type} {d : Words V U} (h : g.Integral d)
    (p : Grid.Selection α β) : (g.select p).Integral d where
  letter x := (h.letter x).select p
  word x := (h.word x).select _

end WordGrid

namespace Grid

/-- Row labels and row moves. -/
structure Slots (ι : Type*) where
  tag : Γ → ι
  shift : ι → Γ
  tag_shift {x j} : tag x = j → ∀ i, tag (x + (shift i - shift j)) = i

variable {ι : Type*}

lemma Slots.tag_iff (s : Slots ι) (x i j) :
    s.tag (x + (s.shift i - s.shift j)) = i ↔ s.tag x = j := by
  refine ⟨fun h => ?_, fun h => s.tag_shift h _⟩
  simpa [add_assoc] using s.tag_shift h j

private lemma exists_subgroup (n : ℕ) (hn : 0 < n) :
    ∃ H : AddSubgroup Γ, Nat.card H = n := by
  have : NeZero n := ⟨hn.ne'⟩
  have kill (x : Γ.grid n) : n • x = 0 :=
    Subtype.ext (Γ.mem_grid.mp x.property)
  let d := AddMonoid.exponent (Γ.grid n)
  have hd : d ∣ n := AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr kill
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd hn).ne'⟩
  have hnd : Γ.grid n ≤ Γ.grid d := by
    intro x hx
    have e : d • (⟨x, hx⟩ : Γ.grid n) = 0 :=
      AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp dvd_rfl _
    exact Γ.mem_grid.mpr (congrArg Subtype.val e)
  have he : d = n := by
    refine (Nat.le_of_dvd hn hd).antisymm ?_
    rw [← sq_le_sq₀ (Nat.zero_le n) (Nat.zero_le d),
      ← Γ.nat_card_grid, ← Γ.nat_card_grid]
    exact AddSubgroup.card_le_of_le hnd
  obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent ⟨n, hn, kill⟩
  exact ⟨AddSubgroup.zmultiples (x : Γ), by
    rw [Nat.card_zmultiples, AddSubgroup.addOrderOf_coe, hx]
    exact he⟩

theorem nonempty_slots (ι : Type*) [Nonempty ι] [Finite ι] : Nonempty (Slots ι) := by
  obtain ⟨H, hH⟩ := exists_subgroup (Nat.card ι) Nat.card_pos
  have : Finite H := (Nat.card_pos_iff.mp (hH.symm ▸ Nat.card_pos)).2
  obtain ⟨e⟩ := Finite.card_eq.mp hH
  let off (x : Γ) : H :=
    ⟨x - (x : Γ ⧸ H).out, QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _).symm⟩
  have translate (x : Γ) (y : H) : off (x + y) = off x + y := by
    have hx : ((x + (y : Γ) : Γ) : Γ ⧸ H) = (x : Γ ⧸ H) :=
      QuotientAddGroup.eq_iff_sub_mem.mpr (by rw [add_sub_cancel_left]; exact y.property)
    apply Subtype.ext
    simp only [off, AddSubgroup.coe_add, hx]
    abel
  refine ⟨⟨fun x => e (off x), fun i => e.symm i, ?_⟩⟩
  intro x j h i
  change e (off (x + ((e.symm i - e.symm j : H) : Γ))) = i
  rw [translate, ← h, e.symm_apply_apply, add_sub_cancel, e.apply_symm_apply]

variable (g : Grid V β Λ) (t : β)

-- Actors involving only coordinate t.
def touch (f : Γ → KB) : V.End := g.zone (fun x => f (x t))

variable [DecidableEq β]

def move (x : Γ) : V.End := g.σ (Pi.single t x)

omit [DecidableEq β] in
lemma commutes_touch {p : Selection α β} {t} (h : p.Spare t) (f) :
    (g.select p).Commutes (g.touch t f) where
  B _ := g.commute_B _ _
  σ a := by
    rw [Commute, SemiconjBy, touch, zone_apply, select_σ, g.B_mul_σ]
    simp [h.pad]

lemma commutes_move {p : Selection α β} {t} (h : p.Spare t) (x) :
    (g.select p).Commutes (g.move t x) where
  σ _ := g.commute_σ _ _
  B f := by
    rw [Commute, SemiconjBy, move, select_B, g.σ_mul_B]
    refine congrArg (· * _) (congrArg g.B (funext fun w => congrArg f (Prod.ext rfl ?_)))
    funext i
    simp [Selection.loc, h.unused i]

variable (s : Slots ι)

/-- Row projector. -/
def rowMask (i : ι) : V.End :=
  g.mask {w | s.tag (w.2 t) = i}

private lemma mask_move (i j : ι) :
    g.rowMask t s i * g.move t (s.shift i - s.shift j) =
      g.move t (s.shift i - s.shift j) * g.rowMask t s j := by
  classical
  simp only [rowMask, mask_apply, move]
  rw [g.B_mul_σ]
  refine congrArg (_ * ·) (congrArg g.B (funext fun w => ?_))
  simp [Set.indicator, s.tag_iff _ i j]

lemma move_zero : g.move t 0 = 1 := by simp [move]

lemma move_add (x y) : g.move t (x + y) = g.move t x * g.move t y := by
  rw [move, Pi.single_add, σ_add]
  rfl

variable [Fintype ι]

/-- Matrix units using the spare coordinate. -/
def dummy : MatrixUnits ι V.End where
  e i j := g.move t (s.shift i - s.shift j) * g.rowMask t s j
  mul_same i j k := by
    rw [mul_assoc, ← mul_assoc (g.rowMask t s j), mask_move, mul_assoc]
    rw [show g.rowMask t s k * g.rowMask t s k = g.rowMask t s k from g.mask.mul_self _]
    rw [← mul_assoc, ← move_add, sub_add_sub_cancel]
  mul_ne i j k l h := by
    rw [← mask_move g t s k l]
    rw [mul_assoc, ← mul_assoc (g.rowMask t s j)]
    have zero : g.rowMask t s j * g.rowMask t s k = 0 :=
      g.mask.mul_of_disjoint (Set.disjoint_left.mpr fun _ hj hk =>
        h ((show _ = j from hj).symm.trans hk))
    rw [zero, zero_mul, mul_zero]
  sum := by
    simp only [sub_self, move_zero, one_mul]
    exact (g.mask.map fun w => s.tag (w.2 t)).sum_event

lemma dummy_diag (i) :
    (g.dummy t s).e i i = g.mask {w | s.tag (w.2 t) = i} := by
  simp [dummy, move_zero, rowMask]

lemma dummy_e (i j) :
    (g.dummy t s).e i j =
      g.move t (s.shift i - s.shift j) * g.touch t ({x | s.tag x = j}.indicator 1) := rfl

lemma commutes_dummy {p : Selection α β} {t} (h : p.Spare t) (i j) :
    (g.select p).Commutes ((g.dummy t s).e i j) := by
  rw [dummy_e]
  exact {
    B := fun f => ((g.commutes_move h _).B f).mul_left ((g.commutes_touch h _).B f)
    σ := fun a => ((g.commutes_move h _).σ a).mul_left ((g.commutes_touch h _).σ a)
  }

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
