module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Hot

/-!
# Widths around a short edge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 SharedCat

variable {α I : Type} {u v : α → ℝ}

structure Ends (I : Type) where
  x : I
  y : I
  ne : x ≠ y

namespace Ends
variable (o : Ends I)

def set : Set I := {o.x,o.y}

@[simp] theorem x_mem : o.x ∈ o.set := Set.mem_insert ..

@[simp] theorem y_mem : o.y ∈ o.set := .inr rfl

def flip : Ends I := ⟨o.y,o.x,o.ne.symm⟩

@[simp] theorem x_flip : o.flip.x = o.y := rfl
@[simp] theorem y_flip : o.flip.y = o.x := rfl
@[simp] theorem set_flip : o.flip.set = o.set := Set.pair_comm ..

def seam (s : Cut (Ctrl u Seam)) : Cut (Tw u I) := seamCut o.x o.y s

def cut (E : Edge u) : Cut (Tw u I) := o.seam ⟨E.s,E.nonneg⟩

def pad {E : Edge u} {δ} (Z : E.Pad δ) : Cut (Tw u I) := o.seam ⟨Z.z,Z.nonneg⟩

theorem cut_val (E : Edge u) : (o.cut E).val = Twist.pair o.x o.y E.s := rfl

@[simp] theorem cut_flip (E : Edge u) : o.flip.cut E.flip = o.cut E := by
  apply Subtype.ext
  simp [cut_val]

end Ends


namespace Edge
variable (E : Edge u)

theorem ε_mild (v : α → ℝ) : Small v E.ε :=
  (Small.const (1/100)).le E.ε_nonneg E.ε_small

theorem w_mild (v : α → ℝ) : Small v E.w :=
  (E.ε_mild v).le E.w_nonneg E.w_small

theorem fee_mild (v : α → ℝ) : Small v (E.ε*E.w) :=
  (E.ε_mild v).mul (E.w_mild v)

theorem left_le : mass E.s ≤ E.w := E.left.mass_le E.w_nonneg E.ε_nonneg
theorem right_le : mass (rev E.s) ≤ E.w := E.right.mass_le E.w_nonneg E.ε_nonneg

theorem ticket (v : α → ℝ) : Ticket v E.s (E.ε*E.w) E.ε :=
  ⟨E.left.fare, E.fee_mild _, E.ε_mild _,
    (E.w_mild v).le (map_nonneg _ E.nonneg) E.left_le,
    (E.w_mild v).le (map_nonneg _ (rev_nonneg.mpr E.nonneg)) E.right_le⟩

namespace Pad
variable {E} {δ} (Z : E.Pad δ)

theorem ticket (v : α → ℝ) : Ticket v Z.z E.ε E.ε :=
  ⟨Z.fare, E.ε_mild _, E.ε_mild _,
    (E.ε_mild v).le (map_nonneg _ Z.nonneg) Z.left,
    (E.ε_mild v).le (map_nonneg _ (rev_nonneg.mpr Z.nonneg)) Z.right⟩

theorem residual_ticket (hd : Small v δ) : Ticket v (E.s+Z.z) δ δ :=
  ⟨Z.residual,hd,hd,
    by simpa using (E.ticket v).left.add (Z.ticket v).left,
    by simpa using (E.ticket v).right.add (Z.ticket v).right⟩

end Pad
end Edge

variable {D D' : Tw u I} {m n c : Profile u I} {o : Ends I} {E : Edge u}

variable [Finite I]

/-- Conditions for movement. -/
structure Coast (v : α → ℝ) (o : Ends I) (E : Edge u) (D : Tw u I)
    (m : Profile u I) : Prop where
  hot : Hot v o.set D m [o.cut E]

namespace Coast

theorem mono (h : Coast v o E D m) (hn : ∀ i ∉ o.set, n i ≤ m i) : Coast v o E D n :=
  ⟨h.hot.mono hn⟩


theorem heft (h : Coast v o E D m)
    {i} (hi : i ∈ o.set) {x : Ctrl u ℝ} (hx : Small v x) :
    Coast v o E (D+heft u i x) m :=
  ⟨h.hot.heft hi hx⟩

theorem mark (h : Coast v o E D m)
    {i} (hi : i ∈ o.set) {d : Span u} (hd : Small v d.val) :
    Coast v o E (D-(archMark i d).val) m := by
  simpa [sub_eq_add_neg] using h.heft hi hd.neg

theorem mk₀ (h : Room v o.set D m)
    (hn : D.seam o.x o.y = 0) : Coast v o E D m :=
  ⟨by
    simpa [Ends.cut_val,h,sub_eq_add_neg] using
      h.edge o.ne o.x_mem o.y_mem (E.ticket v).neg hn⟩

theorem sub_pad (h : Coast v o E D m)
    (hn : D.seam o.x o.y = 0)
    {δ} (Z : E.Pad δ) (hd : Small v δ) :
    Coast v o E (D-(o.pad Z).val) m := by
  have h₁ := h.hot.room.edge o.ne o.x_mem o.y_mem (Z.ticket v).neg hn
  have h₂ := h.hot.room.edge o.ne o.x_mem o.y_mem (Z.residual_ticket hd).neg hn
  constructor
  change Hot _ _ (_ - Twist.pair _ _ _) _ _
  rw [Hot.cons, Hot.nil, Hot.nil, sub_sub, Ends.cut_val, add_comm]
  exact ⟨by simpa [sub_eq_add_neg] using h₁, by simpa [sub_eq_add_neg] using h₂⟩

end Coast


/-- Conditions for restriction. The empty end is x. -/
structure Vacant (v : α → ℝ) (o : Ends I) (E : Edge u) (D : Tw u I)
    (m : Profile u I) : Prop where
  hot : Hot v ∅ D m [o.cut E]
  width : D.width o.x = E.w

namespace Vacant

theorem coast (h : Vacant v o E D m) : Coast v o E D m :=
  ⟨h.hot.enlarge (Set.empty_subset _)⟩

/-- Pay for a seam when the empty end has almost all its width spare. -/
theorem mk₀ (h : Air v D c)
    (hn : D.seam o.x o.y = 0) (hw : D.width o.x = E.w)
    (hx : m o.x + (E.w-E.ε*E.w) ≤ c o.x)
    (hy : m o.y + E.ε + E.ε ≤ c o.y)
    (hf : ∀ i ∉ o.set, m i ≤ c i) :
    Vacant v o E D m := by
  classical
  have t := (E.ticket v).neg
  have p : m ≤ c + (Twist.pair o.x o.y (-E.s) : Tw u I).width -
      Fare.surcharge o.x o.y (E.ε*E.w) E.ε := by
    intro i
    by_cases h₁ : i=o.x
    · subst i
      rw [Pi.sub_apply, Pi.add_apply, Twist.width_pair o.ne, _root_.ite_eq_left rfl,
        Fare.surcharge_left, map_neg]
      rw [le_sub_iff_add_le, ← sub_eq_add_neg, le_sub_iff_add_le]
      refine le_trans ?_ hx
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      refine (add_le_add le_rfl E.left.gap).trans ?_
      apply le_of_eq
      ring
    by_cases h₂ : i=o.y
    · subst i
      rw [Pi.sub_apply, Pi.add_apply, Twist.width_pair o.ne, _root_.ite_eq_right h₁, _root_.ite_eq_left rfl,
        Fare.surcharge_right o.ne,map_neg,map_neg,le_sub_iff_add_le, ← sub_eq_add_neg,
        le_sub_iff_add_le]
      exact (add_le_add le_rfl (E.right_le.trans E.w_small)).trans hy
    · simpa [h₁,h₂] using hf _ (by simp [Ends.set,h₁,h₂])
  have q : m ≤ c := by
    apply p.trans
    apply sub_le_iff_le_add.mpr
    apply add_le_add le_rfl
    intro i
    rw [Twist.width_pair o.ne]
    unfold Fare.surcharge
    split_ifs
    · exact (map_nonpos _ (neg_nonpos.mpr E.nonneg)).trans t.fare.left_nonneg
    · exact (map_nonpos _ (map_nonpos _ (neg_nonpos.mpr E.nonneg))).trans E.ε_nonneg
    · exact le_rfl
  refine ⟨?_,hw⟩
  rw [Hot.cons, Hot.nil, Hot.nil]
  refine ⟨h.room_of_le fun i _ => q i, ?_⟩
  simpa [sub_eq_add_neg, Ends.cut_val] using
    (h.edge o.ne t hn).room_of_le (m := m) (V := ∅) fun i _ => p i

end Vacant

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
