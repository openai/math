module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System

/-!
Trimming spokes by colour.

This is used in insertion tests on sectors. A star's selected part has
one or more of its leaves trimmed to a specified set of colours. By binary
subdivision (separating colours), this is an orthogonal summand. We prove
the consequence we need: restriction to the selected part is a split epi;
any label action supported there factors through restriction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open CategoryTheory Limits Stars

variable {n : Node} {live : Set ℝ}

/-- Admissible set of colours. -/
structure ShardTint (n : Node) where
  ok : G → Prop
  hue : n.Hue ok

namespace ShardTint

variable (t : ShardTint n)

open Classical in
def trim (w : G → Window) (g : G) : Window := if t.ok g then w g else 0

lemma trim_pos {g} (h : t.ok g) (w) : t.trim w g = w g := _root_.ite_eq_left h
lemma trim_neg {g} (h : ¬t.ok g) (w) : t.trim w g = 0 := _root_.ite_eq_right h

lemma trim_le (w) : t.trim w ≤ w := by
  intro g
  unfold trim
  split
  · exact le_rfl
  · exact Window.zero_le _

open Classical in
lemma hue_trim {w} (h : n.Hue w) : n.Hue (t.trim w) :=
  t.hue.zip h (fun b f => if b then f else 0)

def all (n : Node) : ShardTint n := ⟨fun _ => True, .const _⟩

@[simp] lemma all_trim (w) : (all n).trim w = w := funext fun _ => trim_pos _ trivial w

def other : ShardTint n := ⟨fun g => ¬t.ok g, t.hue.map Not⟩

section Cut

variable {a : n.Site live} {i} (hi : a.val.Leaf i)

lemma trim_cases (g : G) (w) :
    t.trim w g = w g ∧ t.other.trim w g = 0 ∨
      t.trim w g = 0 ∧ t.other.trim w g = w g := by
  by_cases h : t.ok g
  · exact .inl ⟨t.trim_pos h w, t.other.trim_neg (fun k => k h) w⟩
  · exact .inr ⟨t.trim_neg h w, t.other.trim_pos h w⟩

abbrev cut : BinaryCut ℝ G where
  parent := a.val
  i := i
  leaf := hi
  u := t.trim (a.val.wind i)
  v := t.other.trim (a.val.wind i)
  both := fun _ => 0
  hi g x := by
    rcases t.trim_cases g (a.val.wind i) with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
    · exact (max_eq_left (Window.zero_le _ x)).symm
    · exact (max_eq_right (Window.zero_le _ x)).symm
  lo g x := by
    rcases t.trim_cases g (a.val.wind i) with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
    · exact (min_eq_right (Window.zero_le _ x)).symm
    · exact (min_eq_left (Window.zero_le _ x)).symm
  sep := by
    refine ⟨1, zero_lt_one, fun g x y => ?_⟩
    rcases t.trim_cases g (a.val.wind i) with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
    · exact fun h => False.elim ((Window.zero_le _ x).not_gt h)
    · exact fun _ k => False.elim ((Window.zero_le _ y).not_gt k)

private lemma set_ok {w} (h : n.Hue w) (k : w ≤ a.val.wind i)
    (hi : a.val.Leaf i) :
    n.Ok live (a.val.setWind i w) := by
  cases n with
  | laur => exact a.property.valid.setWind i h
  | _ => exact Base.Short.setWind a.property i h ((a.property.2 i hi).of_le k)

lemma within : (t.cut hi).Within (n.Ok live) where
  parent := a.property
  left := set_ok (t.hue_trim (a.property.hue i)) (t.trim_le _) hi
  right := set_ok (t.other.hue_trim (a.property.hue i)) (t.other.trim_le _) hi
  meet := set_ok (.const 0) (fun _ => Window.zero_le _) hi

lemma empty : (t.cut hi).meet.mask = ∅ := by
  refine Set.eq_empty_of_forall_notMem (fun x hx => Good.of_mask hx i hi ?_)
  rw [BinaryCut.meet, Aster.setWind_wind_self]

lemma good_left {x} (h : Good (t.cut hi).left x) :
    t.ok (x i * (x a.val.root)⁻¹) := by
  by_contra k
  apply h i hi
  rw [BinaryCut.left, Aster.setWind_wind_self]
  exact t.trim_neg k _

lemma good_right {x} (h : Good (t.cut hi).right x) :
    ¬t.ok (x i * (x a.val.root)⁻¹) :=
  t.other.good_left hi h

end Cut
end ShardTint

/-- Result of trimming a set of spokes. -/
structure Trim (t : ℝ → ShardTint n) (s : Finset ℝ) (a b : Spokes) : Prop where
  face : b.face = a.face
  root : b.root = a.root
  leaf : ∀ i ∈ s, a.Leaf i
  yes : ∀ i ∈ s, b.wind i = (t i).trim (a.wind i)
  no : ∀ i ∉ s, b.wind i = a.wind i

namespace Trim

variable {t : ℝ → ShardTint n} {s : Finset ℝ} {a b : Spokes}
  (h : Trim t s a b)

include h

lemma wind_le (i) : b.wind i ≤ a.wind i := by
  by_cases hi : i ∈ s
  · rw [h.yes i hi]; exact (t i).trim_le _
  · rw [h.no i hi]

lemma le : a ≤ b :=
  Aster.le_root h.face.ge h.root.symm (fun i _ => h.wind_le i)

lemma ok (ha : n.Ok live a) : n.Ok live b := by
  have e : (n.base live).Valid b := by
    refine ⟨by rw [h.face]; exact ha.valid.1, fun i => ?_⟩
    by_cases hi : i ∈ s
    · rw [h.yes i hi]; exact (t i).hue_trim (ha.hue i)
    · rw [h.no i hi]; exact ha.hue i
  have leaf : ∀ i, b.Leaf i → a.Leaf i := by
    simp only [Aster.Leaf, h.face, h.root, imp_self, implies_true]
  cases n with
  | laur => exact e
  | _ => exact ⟨e, fun i hi => (ha.2 i (leaf i hi)).of_le (h.wind_le i)⟩

lemma kept {x} (hx : Good b x) : ∀ i ∈ s, (t i).ok (x i * (x a.root)⁻¹) := by
  intro i hi
  by_contra k
  apply hx i (by rw [Aster.Leaf, h.face, h.root]; exact h.leaf i hi)
  rw [h.yes i hi, h.root, (t i).trim_neg k]

end Trim

namespace Venue

variable {C : Type*} [Category* C] [Preadditive C]
  (P : Venue live C n)
  {t : ℝ → ShardTint n} {s : Finset ℝ} {a b : n.Site live}

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Trim.leSite (h : Trim t s a.val b.val) : a ≤ b := h.le

lemma trim (h : Trim t s a.val b.val) (M) (hp : Subdivision (P.plain M)) :
    ∃ j : (P.V b).obj M ⟶ (P.V a).obj M, j ≫ P.res h.leSite M = 𝟙 _ ∧
      ∀ d : Paint → (M ⟶ M), n.Label a.val.face d →
        (∀ x, Good a.val x → d x ≠ 0 → ∀ i ∈ s, (t i).ok (x i * (x a.val.root)⁻¹)) →
        P.res h.leSite M ≫ P.act b d ≫ j = P.act a d := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    obtain rfl : b = a := Subtype.ext
      (Aster.ext h.face h.root (funext fun i => h.no i (Finset.notMem_empty _)))
    exact ⟨𝟙 _, by simp, fun _ _ _ => by simp⟩
  | @insert i s hi ih =>
    have leaf := h.leaf i (Finset.mem_insert_self ..)
    let c := (t i).cut leaf
    have w : c.Within (n.Ok live) := (t i).within leaf
    let l : n.Site live := ⟨_,w.left⟩
    let r : n.Site live := ⟨_,w.right⟩
    let m : n.Site live := ⟨_,w.meet⟩
    have al : a ≤ l := c.toLeft
    have ar : a ≤ r := c.toRight
    have pb : IsPullback (P.res al M) (P.res ar M)
        (P.res (show l ≤ m from c.leftMeet) M)
        (P.res (show r ≤ m from c.rightMeet) M) :=
      hp.pullback c w
    have z := hp.empty m ((t i).empty leaf)
    have diff (j) (e : j ≠ i) : l.val.wind j = a.val.wind j :=
      a.val.setWind_wind_of_ne e _
    have h' : Trim t s l.val b.val := {
      face := h.face, root := h.root
      leaf := fun j hj => h.leaf j (Finset.mem_insert_of_mem hj)
      yes := fun j hj => by
        rw [diff j (ne_of_mem_of_not_mem hj hi), h.yes j (Finset.mem_insert_of_mem hj)]
      no := fun j hj => by
        obtain rfl|e := eq_or_ne j i
        · rw [h.yes j (Finset.mem_insert_self ..)]
          exact (a.val.setWind_wind_self j _).symm
        rw [diff j e, h.no j (by simp [e,hj])]
    }
    obtain ⟨k,hk,hd⟩ := ih h'
    obtain ⟨j,jl,jr⟩ := pb.exists_lift k 0 (z.eq_of_tgt ..)
    rw [← P.res_comp al h'.leSite]
    refine ⟨j, by rw [← Category.assoc, jl, hk], fun d valid supp => pb.hom_ext ?_ ?_⟩
    · simp only [Category.assoc, jl]
      rw [hd d valid (fun x hx e p hp => supp x (hx.of_le al) e p
        (Finset.mem_insert_of_mem hp)), P.act_res al valid]
    · have eqn : P.act r d = 0 := by
        rw [← P.act_zero r]
        refine P.act_ext _ valid (.const _) fun x hx => ?_
        exact not_ne_iff.mp fun e => (t i).good_right leaf hx
          (supp x (hx.of_le ar) e i (Finset.mem_insert_self ..))
      simp only [Category.assoc, jr, comp_zero, P.act_res ar valid, eqn]

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
