module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.Real.Basic

/-!
# The leg group

Frequencies and band endpoints are given in **logarithmic coordinates**.
A (unary) leg is an integer-valued step function on log frequencies, compactly
supported. We store the signed jumps at its breaks (value at a point equals its
right limit). Thus concatenation of band legs `[a,b)+[b,c)=[a,c)` is an equality,
and that band's twist is read off as a pair of Tate insertions at a and b.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

def Leg.total : (ℝ →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id _

/-- Signed unary legs. -/
structure Leg where
  jump : ℝ →₀ ℤ
  total_zero : Leg.total jump = 0

namespace Leg

variable {x y z : Leg} {a b c d : ℝ}

theorem jump_injective : Function.Injective jump := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : Zero Leg := ⟨⟨0, map_zero _⟩⟩
instance : Add Leg := ⟨fun x y => ⟨x.jump + y.jump, by simp [total_zero]⟩⟩
instance : Sub Leg := ⟨fun x y => ⟨x.jump - y.jump, by simp [total_zero]⟩⟩
instance : Neg Leg := ⟨fun x => ⟨-x.jump, by simp [total_zero]⟩⟩
instance : SMul ℕ Leg := ⟨fun n x => ⟨n • x.jump, by rw [map_nsmul, total_zero, smul_zero]⟩⟩
instance : SMul ℤ Leg := ⟨fun n x => ⟨n • x.jump, by rw [map_zsmul, total_zero, smul_zero]⟩⟩
instance : AddCommGroup Leg :=
  jump_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def jumpHom : Leg →+ (ℝ →₀ ℤ) := ⟨⟨jump, rfl⟩, fun _ _ => rfl⟩
@[simp] theorem jumpHom_apply (x : Leg) : jumpHom x = x.jump := rfl

@[simp] theorem jump_zero : (0 : Leg).jump = 0 := rfl
@[simp] theorem jump_add (x y : Leg) : (x+y).jump = x.jump + y.jump := rfl
@[simp] theorem jump_sub (x y : Leg) : (x-y).jump = x.jump - y.jump := rfl
@[simp] theorem jump_neg (x : Leg) : (-x).jump = -x.jump := rfl
@[simp] theorem jump_nsmul (x : Leg) (n : ℕ) : (n • x).jump = n • x.jump := rfl
@[simp] theorem jump_zsmul (x : Leg) (n : ℤ) : (n • x).jump = n • x.jump := rfl

theorem sum_jump (x : Leg) : ∑ a ∈ x.jump.support, x.jump a = 0 := x.total_zero

def eval (r : ℝ) : Leg →+ ℤ :=
  (Finsupp.liftAddHom (fun a => if a ≤ r then AddMonoidHom.id ℤ else 0)).comp jumpHom

@[coe] def app (x : Leg) (r : ℝ) : ℤ := eval r x
instance : CoeFun Leg (fun _ => ℝ → ℤ) := ⟨app⟩

theorem apply_eq_sum (x : Leg) (r : ℝ) :
    x r = ∑ a ∈ x.jump.support, if a ≤ r then x.jump a else 0 := by
  change eval r x = _
  rw [eval, AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply, jumpHom_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  split <;> rfl

@[simp] theorem eval_apply (x : Leg) (r : ℝ) : eval r x = x r := rfl

variable (r : ℝ) (x y : Leg) in
@[simp] theorem add_apply : (x+y) r = x r + y r := (eval r).map_add _ _
@[simp] theorem zero_apply (r : ℝ) : (0 : Leg) r = 0 := (eval r).map_zero
@[simp] theorem neg_apply (x : Leg) (r : ℝ) : (-x) r = -x r := (eval r).map_neg _
@[simp] theorem sub_apply (x y : Leg) (r : ℝ) : (x-y) r = x r - y r := (eval r).map_sub _ _
@[simp] theorem nsmul_apply (n : ℕ) (x : Leg) (r : ℝ) : (n • x) r = n • x r := map_nsmul (eval r) _ _
@[simp] theorem zsmul_apply (n : ℤ) (x : Leg) (r : ℝ) : (n • x) r = n • x r := map_zsmul (eval r) _ _

theorem first_jump (h : x ≠ 0) :
    ∃ a, x.jump a ≠ 0 ∧ x a = x.jump a ∧ ∀ b, x.jump b ≠ 0 → a ≤ b := by
  have ne : x.jump.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun e => h (jump_injective e))
  refine ⟨_, Finsupp.mem_support_iff.mp (Finset.min'_mem _ ne), ?_,
    fun b hb => Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hb)⟩
  rw [apply_eq_sum, Finset.sum_eq_single_of_mem _ (Finset.min'_mem _ ne)]
  · exact _root_.ite_eq_left le_rfl
  · intro b hb hne
    exact _root_.ite_eq_right (fun hle => hne (hle.antisymm (Finset.min'_le _ _ hb)))

@[ext] theorem ext (h : ∀ r, x r = y r) : x = y := by
  by_contra hne
  obtain ⟨a, ha, he, -⟩ := first_jump (sub_ne_zero.mpr hne)
  rw [sub_apply, h a, sub_self] at he
  exact ha he.symm

instance : PartialOrder Leg := PartialOrder.lift app fun _ _ h => ext (congrFun h)

theorem le_def : x ≤ y ↔ ∀ r, x r ≤ y r := .rfl
theorem nonneg_def : 0 ≤ x ↔ ∀ r, 0 ≤ x r := by simp [le_def]

instance : IsOrderedAddMonoid Leg where
  add_le_add_left x y h z r := by simp only [add_apply]; exact add_le_add_left (h r) _

/-- A signed band (endpoints in log coordinates). -/
def band (a b : ℝ) : Leg where
  jump := Finsupp.single a 1 - Finsupp.single b 1
  total_zero := by rw [map_sub, total, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
      sub_self]

theorem jump_band (a b : ℝ) :
    (band a b).jump = Finsupp.single a 1 - Finsupp.single b 1 := rfl
@[simp] theorem band_self (a : ℝ) : band a a = 0 := jump_injective (sub_self _)
theorem band_apply (a b r : ℝ) :
    band a b r = (if a ≤ r then 1 else 0) - (if b ≤ r then 1 else 0) := by
  rw [app, eval, AddMonoidHom.comp_apply, jumpHom_apply, jump_band, map_sub,
    Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

theorem band_apply_of_le (h : a ≤ b) (r : ℝ) :
    band a b r = if a ≤ r ∧ r < b then 1 else 0 := by rw [band_apply]; grind

@[simp] theorem band_add_band (a b c : ℝ) : band a b + band b c = band a c :=
  jump_injective (sub_add_sub_cancel _ _ _)
@[simp] theorem neg_band (a b : ℝ) : -band a b = band b a := jump_injective (neg_sub _ _)

@[simp] theorem band_nonneg : 0 ≤ band a b ↔ a ≤ b := by
  rw [nonneg_def]
  refine ⟨fun h => ?_, fun h r => ?_⟩
  · by_contra hn; simpa [band_apply, hn] using h b
  · rw [band_apply_of_le h]; split <;> decide
@[simp] theorem band_nonpos : band a b ≤ 0 ↔ b ≤ a := by rw [← neg_nonneg, neg_band, band_nonneg]
@[simp] theorem band_eq_zero : band a b = 0 ↔ a = b := by simp [le_antisymm_iff]; exact and_comm
@[simp] theorem band_pos : 0 < band a b ↔ a < b := by
  simp only [lt_iff_le_not_ge, band_nonneg, band_nonpos]
theorem band_mono (h : a ≤ b) (k : c ≤ d) : band b c ≤ band a d := by
  rw [← band_add_band a b d, ← band_add_band b c d]
  exact le_add_of_nonneg_of_le (band_nonneg.mpr h) (le_add_of_nonneg_right (band_nonneg.mpr k))
instance : Nontrivial Leg := ⟨band 0 1, 0, by simp⟩

/-- Universal additive mass: specify a potential on the line and take potential
differences for bands. For log length use `mass id`. -/
def mass {G : Type*} [AddCommGroup G] (g : ℝ → G) : Leg →+ G :=
  (Finsupp.liftAddHom (fun a => zmultiplesHom G (-g a))).comp jumpHom

theorem mass_eq {G : Type*} [AddCommGroup G] (g : ℝ → G) (x : Leg) :
    mass g x = ∑ a ∈ x.jump.support, x.jump a • -g a := rfl

@[simp] theorem mass_band {G : Type*} [AddCommGroup G] (g : ℝ → G) (a b : ℝ) :
    mass g (band a b) = g b - g a := by
  rw [mass, AddMonoidHom.comp_apply, jumpHom_apply, jump_band, map_sub,
    Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
  simp [sub_eq_add_neg, add_comm]

/-- Complexity (number of bands required). -/
def budget (x : Leg) : ℕ := ∑ a ∈ x.jump.support, (x.jump a).toNat

@[simp] theorem budget_zero : (0 : Leg).budget = 0 := by simp [budget]
theorem budget_eq (s : Finset ℝ) (h : x.jump.support ⊆ s) :
    x.budget = ∑ a ∈ s, (x.jump a).toNat :=
  Finset.sum_subset h (by simp +contextual)

@[simp] theorem budget_neg (x : Leg) : (-x).budget = x.budget := by
  suffices (x.budget : ℤ) - (-x).budget = 0 by omega
  simp only [budget, jump_neg, Finsupp.support_neg, Finsupp.neg_apply,
    Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl ?_).trans x.sum_jump
  intros; omega

theorem budget_add (x y : Leg) : (x+y).budget ≤ x.budget + y.budget := by
  rw [budget_eq _ Finsupp.support_add, budget_eq _ Finset.subset_union_left,
    budget_eq _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [jump_add, Finsupp.add_apply]; omega

theorem support_band (a b : ℝ) : (band a b).jump.support ⊆ {a,b} := by
  simp [jump_band]
  exact Finsupp.support_sub.trans (by simp)

theorem budget_band (a b : ℝ) : (band a b).budget = if a = b then 0 else 1 := by
  split
  · subst b; simp
  · rename_i h
    rw [budget_eq _ (support_band a b), jump_band]
    simp [h, Ne.symm h]

private theorem first_neg (h : x ≠ 0) :
    ∃ b, x.jump b < 0 ∧ ∀ r, r < b → 0 ≤ x.jump r := by
  let s := x.jump.support.filter (fun r => x.jump r < 0)
  have hs (r) : r ∈ s ↔ x.jump r < 0 := (Finset.mem_filter).trans <|
    and_iff_right_of_imp (fun h => Finsupp.mem_support_iff.mpr h.ne)
  have hn : s.Nonempty := by
    by_contra he
    obtain ⟨a, ha, -⟩ := first_jump h
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => le_of_not_gt (fun k => he ⟨r, (hs r).mpr k⟩))).mp x.sum_jump
    exact ha (this a (Finsupp.mem_support_iff.mpr ha))
  exact ⟨_, (hs _).mp (Finset.min'_mem s hn), fun r hr =>
    le_of_not_gt (fun k => hr.not_ge (Finset.min'_le s _ ((hs r).mpr k)))⟩

private theorem pick (h : x ≠ 0) :
    ∃ a b, 0 < x.jump a ∧ x.jump b < 0 ∧
      (0 ≤ x → a < b ∧ 0 ≤ x - band a b) := by
  obtain ⟨b, hb, hmin⟩ := first_neg h
  by_cases h0 : 0 ≤ x
  · obtain ⟨a, ha, hev, hfirst⟩ := first_jump h
    have hpos : 0 < x.jump a := lt_of_le_of_ne (hev ▸ nonneg_def.mp h0 a) ha.symm
    have hab := hfirst b hb.ne
    refine ⟨a,b,hpos,hb,fun _ => ⟨hab.lt_of_ne ?_, nonneg_def.mpr ?_⟩⟩
    · rintro rfl; exact hb.not_ge hpos.le
    · intro r
      rw [sub_apply, band_apply_of_le hab, sub_nonneg]
      split
      · rename_i hr
        suffices 0 < x r by omega
        rw [apply_eq_sum]
        refine Finset.sum_pos' ?_ ⟨a, Finsupp.mem_support_iff.mpr ha, by simpa [hr.1]⟩
        intro t _
        split
        · rename_i ht
          exact hmin t (ht.trans_lt hr.2)
        · exact le_rfl
      · exact nonneg_def.mp h0 r
  · obtain ⟨a,ha,-⟩ := first_neg (neg_ne_zero.mpr h)
    simp at ha
    exact ⟨a,b,ha,hb,fun h => (h0 h).elim⟩

private theorem budget_step (ha : 0 < x.jump a) (hb : x.jump b < 0) :
    (x - band a b).jump.support ⊆ x.jump.support ∧ (x - band a b).budget + 1 = x.budget := by
  have hne : a ≠ b := by rintro rfl; exact hb.not_ge ha.le
  have hm := Finsupp.mem_support_iff.mpr ha.ne'
  have hs : (x - band a b).jump.support ⊆ x.jump.support := by
    refine Finsupp.support_sub.trans (Finset.union_subset (by rfl)
      ((support_band a b).trans ?_))
    exact Finset.insert_subset hm (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hb.ne))
  refine ⟨hs, ?_⟩
  have eq : (1 : ℕ) = ∑ r ∈ x.jump.support, if a = r then 1 else 0 := by simp [hm]
  rw [budget_eq _ hs, eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [jump_sub, jump_band, Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

/-- Every leg factors into signed bands; effective legs require only positive bands.
The endpoints come from its breaks, and the number of bands is exactly its budget. -/
theorem decomposition (x : Leg) :
    ∃ l : List (ℝ × ℝ), l.length = x.budget ∧
      (l.map (fun p => band p.1 p.2)).sum = x ∧
      ∀ p ∈ l, p.1 ∈ x.jump.support ∧ p.2 ∈ x.jump.support ∧
        p.1 ≠ p.2 ∧ (0 ≤ x → p.1 < p.2) := by
  induction hn : x.budget using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : x = 0
    · subst x n; exact ⟨[], by simp⟩
    obtain ⟨a,b,ha,hb,hpos⟩ := pick h
    obtain ⟨hs,he⟩ := budget_step ha hb
    obtain ⟨l,hl,eq,hw⟩ := ih (x - band a b).budget (by omega) (x - band a b) rfl
    refine ⟨(a,b) :: l, by simp [hl, he, hn], by simp [eq], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨Finsupp.mem_support_iff.mpr ha.ne', Finsupp.mem_support_iff.mpr hb.ne,
        (show a ≠ b from by rintro rfl; exact hb.not_ge ha.le), fun h => (hpos h).1⟩
    obtain ⟨ha',hb',ne,lt⟩ := hw p hp
    exact ⟨hs ha',hs hb',ne,fun h => lt (hpos h).2⟩

@[simp] theorem budget_eq_zero : x.budget = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  obtain ⟨l,hl,he,-⟩ := decomposition x
  simp [h] at hl
  simpa [hl] using he.symm

@[elab_as_elim]
theorem induction (x : Leg) {motive : Leg → Prop} (zero : motive 0)
    (add : ∀ a b y, motive y → motive (band a b + y)) : motive x := by
  obtain ⟨l,-,rfl,-⟩ := decomposition x
  induction l with
  | nil => simpa
  | cons _ _ ih => rw [List.map_cons, List.sum_cons]; exact add _ _ _ ih

@[elab_as_elim]
theorem induction_nonneg {motive : Leg → Prop} (hx : 0 ≤ x) (zero : motive 0)
    (add : ∀ a b y, a < b → 0 ≤ y → motive y → motive (band a b + y)) :
    motive x := by
  induction hn : x.budget using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : x = 0
    · subst x; exact zero
    obtain ⟨a,b,ha,hb,hpos⟩ := pick h
    obtain ⟨_,he⟩ := budget_step ha hb
    obtain ⟨hab,hy⟩ := hpos hx
    simpa using add a b _ hab hy (ih _ (by omega) hy rfl)

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] {g : ℝ → G}

theorem mass_nonneg (hg : Monotone g) (hx : 0 ≤ x) : 0 ≤ mass g x := by
  refine induction_nonneg hx ?_ ?_
  · simp
  · intro a b y hab _ ih
    rw [map_add, mass_band]
    exact add_nonneg (sub_nonneg.mpr (hg hab.le)) ih

theorem mass_pos (hg : StrictMono g) (hx : 0 < x) : 0 < mass g x := by
  obtain ⟨a,b,_,_,h⟩ := pick hx.ne'
  obtain ⟨hab,h0⟩ := h hx.le
  have := mass_nonneg hg.monotone h0
  rw [map_sub, mass_band, sub_nonneg] at this
  exact (sub_pos.mpr (hg hab)).trans_le this

theorem mass_mono (hg : Monotone g) : Monotone (mass g) := fun _ _ h => by
  rw [← sub_nonneg, ← map_sub]; exact mass_nonneg hg (sub_nonneg.mpr h)

theorem mass_strictMono (hg : StrictMono g) : StrictMono (mass g) := fun _ _ h => by
  rw [← sub_pos, ← map_sub]; exact mass_pos hg (sub_pos.mpr h)

end Leg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
