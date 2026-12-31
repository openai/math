module

public import OAI.NumberTheory.Langlands.RawPP.Ops
public import OAI.NumberTheory.Langlands.RawPP.Model.RelModel
public import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
Functional relations: element semantics at a model `M` via `h.act M`,
and basic calculus of relations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X Y Z : C}

namespace RawPP.Model

variable {S : RawPP C} (M : S.Model) (R : S.pred (bip X Y))

theorem pair_mem_fat (p : S.pred Y) (x y) :
    M.mem (S.fat R p) (M.pair x y) ↔
      ∃ y₁ y₂, M.mem R (M.pair x y₁) ∧ M.mem p y₂ ∧ y₁ + y₂ = y := by
  simp [fat, pp_chase]

@[pp_chase] theorem mem_fat (p : S.pred Y) (v) :
    M.mem (S.fat R p) v ↔
      ∃ y₁ y₂, M.mem R (M.pair (M.act bip.fst v) y₁) ∧
        M.mem p y₂ ∧ y₁ + y₂ = M.act bip.snd v := by
  rw [← pair_mem_fat, M.pair_eta]

@[pp_chase] theorem mem_feed {W} (f : Mor (bip X Y) Z) (T : S.pred (bip Z W)) (v) :
    M.mem (S.feed R f T) v ↔
      M.mem R (M.act bip.fst v) ∧ M.mem T
        (M.pair (M.act f (M.act bip.fst v)) (M.act bip.snd v)) := by
  simp [feed, pp_chase]

theorem pair_mem_plus (T : S.pred (bip X Y)) (x y) :
    M.mem (S.plus R T) (M.pair x y) ↔
      ∃ y₁ y₂, M.mem R (M.pair x y₁) ∧ M.mem T (M.pair x y₂) ∧ y₁ + y₂ = y := by
  simp [plus, pp_chase, and_assoc]

@[pp_chase] theorem mem_plus (T : S.pred (bip X Y)) (v) :
    M.mem (S.plus R T) v ↔
      ∃ y₁ y₂, M.mem R (M.pair (M.act bip.fst v) y₁) ∧
        M.mem T (M.pair (M.act bip.fst v) y₂) ∧ y₁ + y₂ = M.act bip.snd v := by
  rw [← pair_mem_plus, M.pair_eta]

theorem isFn_iff :
    S.IsFn R ↔ ∀ x, ∃! y, M.mem R (M.pair x y) := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := (M.mem_dom R x).mp (by rw [h.1]; exact M.mem_top x)
    refine ⟨y, hy, fun y' hy' => sub_eq_zero.mp ?_⟩
    have hm : M.mem (S.mulVal R) (y' - y) := by
      rw [M.mem_mulVal, ← sub_self x, ← M.pair_sub_pair]
      exact M.sub_mem hy' hy
    simpa [h.2] using hm
  · intro h
    constructor
    · apply top_unique
      exact (M.le_iff ..).mpr fun x _ => (M.mem_dom ..).mpr (h x).exists
    · apply bot_unique
      exact (M.le_iff ..).mpr fun _ hy =>
        (M.mem_bot _).mpr ((h 0).unique ((M.mem_mulVal ..).mp hy) (by simp))

theorem isFn_of_mem (f : M.El X → M.El Y)
    (h : ∀ x y, M.mem R (M.pair x y) ↔ f x = y) : S.IsFn R := by
  simp [M.isFn_iff R, h]

end RawPP.Model

namespace RawPP.IsFn

section

variable {S : RawPP C} {R : S.pred (bip X Y)} (h : S.IsFn R) (M : S.Model)

/-- Action of a functional relation at the model `M`. -/
def act : M.El X →+ M.El Y := by
  let e := (M.isFn_iff R).mp h
  let w (x) := (e x).exists
  exact {
    toFun x := (w x).choose
    map_zero' := (e 0).unique (w 0).choose_spec (by simp)
    map_add' x y := (e _).unique (w _).choose_spec (by
      rw [← M.pair_add_pair]
      exact M.add_mem (w x).choose_spec (w y).choose_spec) }

theorem mem (x y) :
    M.mem R (M.pair x y) ↔ h.act M x = y := by
  let e := (M.isFn_iff R).mp h x
  have w : M.mem R (M.pair x (h.act M x)) := e.exists.choose_spec
  exact ⟨fun h => e.unique w h, fun h => h ▸ w⟩

theorem mem_fat (p) (x y) :
    M.mem (S.fat R p) (M.pair x y) ↔ M.mem p (y - h.act M x) := by
  simp [M.pair_mem_fat, h.mem, ← eq_sub_iff_add_eq']

theorem mem_image (p) (y) :
    M.mem (S.image R p) y ↔ ∃ x, M.mem p x ∧ h.act M x = y := by
  simp [M.mem_image, h.mem]

end

variable {S : PP C} {R : S.pred (bip X Y)} (h : S.IsFn R)

include h

theorem seq {T : S.pred (bip Y Z)} (k : S.IsFn T) : S.IsFn (S.seq R T) :=
  S.model.isFn_of_mem _ (fun x => k.act S.model (h.act S.model x)) (by
    simp [S.model.pair_mem_seq, h.mem, k.mem])

theorem plus {T : S.pred (bip X Y)} (k : S.IsFn T) : S.IsFn (S.plus R T) :=
  S.model.isFn_of_mem _ (fun x => h.act S.model x + k.act S.model x) (by
    simp [S.model.pair_mem_plus, h.mem, k.mem])

theorem act_seq {T : S.pred (bip Y Z)} (k : S.IsFn T) (M : S.Model) (x) :
    (h.seq k).act M x = k.act M (h.act M x) := by
  rw [← (h.seq k).mem]
  simp [M.pair_mem_seq, h.mem, k.mem]

theorem act_plus {T : S.pred (bip X Y)} (k : S.IsFn T) (M : S.Model) (x) :
    (h.plus k).act M x = h.act M x + k.act M x := by
  rw [← (h.plus k).mem]
  simp [M.pair_mem_plus, h.mem, k.mem]

end RawPP.IsFn

namespace PP

variable (S : PP C)

theorem isFn_graph (f : Mor X Y) : S.IsFn (S.graph f) :=
  S.model.isFn_of_mem _ _ (S.model.pair_mem_graph f)

theorem act_graph (f : Mor X Y) (M : S.Model) (x) :
    (S.isFn_graph f).act M x = M.act f x := by
  rw [← (S.isFn_graph f).mem]
  simp

variable (R : S.pred (bip X Y))

theorem mulVal_le_ran : S.mulVal R ≤ S.ran R := by
  simp [pp_chase]
  exact fun _ h => ⟨0, h⟩

theorem rev_rev : S.rev (S.rev R) = R := by simp [pp_chase]
theorem dom_rev : S.dom (S.rev R) = S.ran R := by simp [pp_chase]
theorem ran_rev : S.ran (S.rev R) = S.dom R := by simp [pp_chase]
theorem mulVal_rev : S.mulVal (S.rev R) = S.ker R := by simp [pp_chase]
theorem ker_rev : S.ker (S.rev R) = S.mulVal R := by simp [pp_chase]

theorem image_top : S.image R ⊤ = S.ran R := by simp [pp_chase]
theorem image_bot : S.image R ⊥ = S.mulVal R := by simp [pp_chase]
theorem image_seq (T : S.pred (bip Y Z)) (p) :
    S.image (S.seq R T) p = S.image T (S.image R p) := by
  simp only [pp_chase]
  intro z
  exact ⟨fun ⟨x, hx, y, h, k⟩ => ⟨y, ⟨x, hx, h⟩, k⟩,
    fun ⟨y, ⟨x, hx, h⟩, k⟩ => ⟨x, hx, y, h, k⟩⟩

theorem image_graph (f : Mor X Y) (p) : S.image (S.graph f) p = S.map f p := by simp [pp_chase]

theorem le_fat (p : S.pred Y) : R ≤ S.fat R p := le_sup_left
theorem mulVal_fat (p) : S.mulVal (S.fat R p) = S.mulVal R ⊔ p := by simp [pp_chase]

theorem dom_fat (p) : S.dom (S.fat R p) = S.dom R := by
  unfold RawPP.fat RawPP.dom
  rw [S.map_sup, ← S.map_seq]
  simp

theorem ran_fat (p) : S.ran (S.fat R p) = S.ran R ⊔ p := by
  unfold RawPP.fat RawPP.ran
  rw [S.map_sup, ← S.map_seq]
  simp

theorem fat_bot : S.fat R ⊥ = R := by simp [RawPP.fat]
theorem fat_fat (p q) : S.fat (S.fat R p) q = S.fat R (p ⊔ q) := by
  simp [RawPP.fat, S.map_sup, sup_assoc]

theorem dom_mono : Monotone (S.dom (X := X) (Y := Y)) := S.map_mono _
theorem ran_mono : Monotone (S.ran (X := X) (Y := Y)) := S.map_mono _
theorem ker_mono : Monotone (S.ker (X := X) (Y := Y)) := S.pre_mono _
theorem mulVal_mono : Monotone (S.mulVal (X := X) (Y := Y)) := S.pre_mono _
theorem rev_mono : Monotone (S.rev (X := X) (Y := Y)) := S.pre_mono _

theorem image_mono : Monotone (S.image R) :=
  fun _ _ h => S.map_mono _ (inf_le_inf_left _ (S.pre_mono _ h))

end PP

end OAI.NumberTheory.Langlands
