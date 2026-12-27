module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Wrd (ins)
open scoped Classical

variable {I J L : Type}

namespace WW

variable (k : Letter → ℝ) (s : Shape) (x y : Wrd I)
variable (f : I → J) (a : Letter) (i j : I) (t : I × ℝ) (c : ℝ)

/-- Allowance for coefficient occurrences on this axis, computed with weights `k`.
Also useful for signed charges (e.g. mean-weight shifts). -/
def margin (k : Letter → ℝ) (x : Wrd I) (i : I) : ℝ :=
  ind (motive := fun _ => _) (fun _ => 0)
    (fun a t => if t.1 = i then k a * Real.exp t.2 else 0)
    (fun _ _ => (· + ·)) x

@[simp] theorem margin_base : (base s).margin k i = 0 := rfl
@[simp] theorem margin_atom :
    (atom a t).margin k i = if t.1 = i then k a * Real.exp t.2 else 0 := rfl
@[simp] theorem margin_ins :
    (ins a j c).margin k i = if j = i then k a * Real.exp c else 0 := rfl
@[simp] theorem margin_one : (1 : Wrd I).margin k i = 0 := rfl
@[simp] theorem margin_mul : (x * y).margin k i = x.margin k i + y.margin k i := rfl

theorem margin_dual : x.dual.margin k i = x.margin (fun a => k a.dual) i := by
  induction x <;> simp_all

theorem margin_reaxis {f : I → J} (hf : Function.Injective f) :
    (x.reaxis f).margin k (f i) = x.margin k i := by
  induction x <;> simp_all [hf.eq_iff]

theorem margin_of_notMem (h : i ∉ x.axes) : x.margin k i = 0 := by
  induction x with
  | ins a j c =>
    simp at h
    simp [Ne.symm h]
  | _ => simp_all

@[simp] theorem margin_zero : x.margin (fun _ => 0) i = 0 := by
  induction x <;> simp_all

theorem margin_add (k' : Letter → ℝ) :
    x.margin (fun a => k a + k' a) i = x.margin k i + x.margin k' i := by
  induction x with
  | ins =>
    simp only [margin_ins]
    split <;> simp [add_mul]
  | _ => simp_all [add_add_add_comm]

theorem margin_neg : x.margin (fun a => -k a) i = -(x.margin k i) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← margin_add]
  simp

theorem margin_mono {k k' : Letter → ℝ}
    (h : x.All (fun a _ => k a ≤ k' a)) :
    x.margin k i ≤ x.margin k' i := by
  induction x with
  | base => simp
  | ins =>
    simp at h
    rw [margin_ins, margin_ins]
    split <;> gcongr
  | mul x y hx hy =>
    rw [all_mul] at h
    exact add_le_add (hx h.1) (hy h.2)

theorem margin_nonneg {k : Letter → ℝ} (h : ∀ a, 0 ≤ k a) : 0 ≤ x.margin k i :=
  (margin_zero ..).symm.le.trans (margin_mono x i fun _ _ _ => h _)

/-- Maximum absolute log-cutoff, or zero if the word is empty. -/
def radius (x : Wrd I) : ℝ :=
  ind (motive := fun _ => _) (fun _ => 0) (fun _ t => |t.2|) (fun _ _ => max) x

@[simp] theorem radius_base : (base s : Wrd I).radius = 0 := rfl
@[simp] theorem radius_atom : (atom a t).radius = |t.2| := rfl
@[simp] theorem radius_ins : (ins a i c).radius = |c| := rfl
@[simp] theorem radius_mul : (x * y).radius = max x.radius y.radius := rfl
@[simp] theorem radius_one : (1 : Wrd I).radius = 0 := rfl

@[simp] theorem radius_dual : x.dual.radius = x.radius := by induction x <;> simp_all
@[simp] theorem radius_reaxis : (x.reaxis f).radius = x.radius := by induction x <;> simp_all

theorem radius_le (r : ℝ) :
    x.radius ≤ r ↔ 0 ≤ r ∧ x.All (fun _ t => |t.2| ≤ r) := by
  induction x with
  | ins =>
    rw [radius_ins, all_ins]
    exact (and_iff_right_of_imp ((abs_nonneg _).trans ·)).symm
  | _ => simp_all <;> tauto

theorem radius_nonneg : 0 ≤ x.radius := ((radius_le ..).mp le_rfl).1

theorem radius_focus_le (u : WW L) : (u.focus i c).radius ≤ |c| := by
  rw [radius_le, all_focus]
  exact ⟨abs_nonneg _, fun _ _ _ => le_rfl⟩

theorem margin_bound_raw (hk : x.All (fun a _ => |k a| ≤ c)) :
    |x.margin k i| ≤ (x.length : ℝ) * |c| * Real.exp x.radius := by
  induction x with
  | base => simp
  | ins =>
    rw [all_ins] at hk
    rw [length_ins, Nat.cast_one, one_mul, radius_ins, margin_ins]
    split
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hk.trans (le_abs_self _))
        (Real.exp_le_exp.mpr (le_abs_self _)) (Real.exp_pos _).le (abs_nonneg _)
    rw [abs_zero]
    positivity
  | mul x y hx hy =>
    rw [all_mul] at hk
    rw [length_mul, margin_mul, radius_mul, Nat.cast_add, add_mul, add_mul]
    refine (abs_add_le ..).trans (add_le_add ((hx hk.1).trans ?_) ((hy hk.2).trans ?_))
    · gcongr
      exact le_max_left ..
    · gcongr
      exact le_max_right ..

end WW

structure WrdCtrl {α : Type*} (u : α → ℝ) (w : α → Wrd I) : Prop where
  bare : (Set.range (fun a => (w a).bare)).Finite
  radius : Lin u (fun a => (w a).radius)

namespace WrdCtrl

variable {α β : Type*} {u v : α → ℝ} {x y : α → Wrd I}

theorem const (u : α → ℝ) (x : Wrd I) : WrdCtrl u (fun _ => x) :=
  ⟨Set.finite_range_const, Lin.const ..⟩

theorem mono (h : WrdCtrl u x) (k : Lin v u) : WrdCtrl v x := ⟨h.bare, h.radius.mono k⟩

theorem comp (h : WrdCtrl u x) (r : β → α) :
    WrdCtrl (fun b => u (r b)) (fun b => x (r b)) :=
  ⟨h.bare.subset (Set.range_comp_subset_range r (fun a => (x a).bare)), h.radius.comp r⟩

theorem congr (h : WrdCtrl u x) (e : ∀ a, x a = y a) : WrdCtrl u y := funext e ▸ h

theorem mul (h : WrdCtrl u x) (k : WrdCtrl u y) :
    WrdCtrl u (fun a => x a * y a) :=
  ⟨(h.bare.image2 (· * ·) k.bare).subset (by
    rintro _ ⟨a,rfl⟩; exact ⟨_, ⟨a,rfl⟩, _, ⟨a,rfl⟩, rfl⟩),
   h.radius.max k.radius⟩

theorem dual (h : WrdCtrl u x) :
    WrdCtrl u (fun a => (x a).dual) :=
  ⟨(h.bare.image WW.dual).subset (by
    rintro _ ⟨a,rfl⟩; exact ⟨_, ⟨a,rfl⟩, (WW.bare_dual _).symm⟩),
   h.radius.congr fun a => (WW.radius_dual _).symm⟩

theorem reaxis (h : WrdCtrl u x) (f : α → I → J) :
    WrdCtrl u (fun a => (x a).reaxis (f a)) := by
  constructor
  · simpa using h.bare
  · simpa using h.radius

theorem ite (p : α → Prop) [DecidablePred p] (h : WrdCtrl u x) (k : WrdCtrl u y) :
    WrdCtrl u (fun a => if p a then x a else y a) := by
  constructor
  · refine (h.bare.union k.bare).subset ?_
    rintro _ ⟨a,rfl⟩
    by_cases hp : p a
    · left; exact ⟨a, by simp [hp]⟩
    · right; exact ⟨a, by simp [hp]⟩
  · exact (h.radius.ite p k.radius).congr fun _ => by split <;> rfl

theorem ins (a : Letter) (i : α → I) {c : α → ℝ} (hc : Lin u c) :
    WrdCtrl u (fun t => Wrd.ins a (i t) (c t)) := by
  constructor
  · simp only [WW.bare_ins]; exact Set.finite_range_const
  · exact hc.abs

theorem focus (x : WW L) (i : α → I) {c : α → ℝ} (hc : Lin u c) :
    WrdCtrl u (fun t => x.focus (i t) (c t)) := by
  constructor
  · simp only [WW.bare_focus]; exact Set.finite_range_const
  · refine hc.of_le fun _ => ?_
    exact (abs_of_nonneg (WW.radius_nonneg _)).le.trans (WW.radius_focus_le ..)

theorem shapes (h : WrdCtrl u x) : (Set.range (fun t => (x t).ι)).Finite :=
  (h.bare.image WW.ι).subset (by
    rintro _ ⟨a,rfl⟩; exact ⟨_, ⟨a,rfl⟩, rfl⟩)

theorem length_le (h : WrdCtrl u x) : ∃ n, ∀ t, (x t).length ≤ n := by
  obtain ⟨n,hn⟩ := (h.bare.image WW.length).bddAbove
  exact ⟨n, fun t => hn ⟨_, ⟨t,rfl⟩, WW.length_bare _⟩⟩

theorem letters (h : WrdCtrl u x) :
    ∃ s : Finset Letter, ∀ t, (x t).All (fun a _ => a ∈ s) := by
  have he := h.bare.biUnion (t := fun w => {a | (a, ()) ∈ w.atoms}) (by
    intro w _
    exact ((List.finite_toSet w.atoms).image Prod.fst).subset fun a ha => ⟨(a,()), ha, rfl⟩)
  refine ⟨he.toFinset, fun t a l h => he.mem_toFinset.mpr (Set.mem_biUnion ⟨t,rfl⟩ ?_)⟩
  change (a, ()) ∈ (x t).bare.atoms
  rw [WW.bare, WW.atoms_map]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem margin (h : WrdCtrl u x) (k : Letter → ℝ) (i : α → I) :
    ExpLin u (fun t => (x t).margin k (i t)) := by
  obtain ⟨s,hs⟩ := h.letters
  obtain ⟨c,hc⟩ := (s.finite_toSet.image fun a => |k a|).bddAbove
  obtain ⟨n,hn⟩ := h.length_le
  refine ((ExpLin.const u ((n:ℝ) * |c|)).mul h.radius.exp).of_le' fun t => ?_
  refine le_trans (WW.margin_bound_raw k _ _ c ?_) ?_
  · exact (hs t).imp fun a _ ha => hc ⟨a,ha,rfl⟩
  · gcongr
    exact hn t

end WrdCtrl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
