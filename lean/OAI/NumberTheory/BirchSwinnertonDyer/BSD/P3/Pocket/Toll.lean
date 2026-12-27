module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Solver.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialCell
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Pocket: steps and routes

In the setting of the Euler game, we conclude the one-state
transition lemma. Then carry out the MS deletion argument
and bound the truncated characteristic of the base stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket.Game

open Solver

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {V : Finset ℝ}

variable [PartialLength C]
  {I P : Type*} [Fintype I] [Preorder P] {k : Kit I P}
  {E : Faces V ⥤ C} {price : Finset ℝ → P → I → ℝ} {g : k.Legal}
  (G : Game E k price g) {budget : ℝ} (course : k.Course V price budget)

variable {m : Finset ℝ} {p q : k.Stage m} {a : I}

lemma cost_L (p : k.Stage m) (a : I) :
    Charge (k.paid m p) (G.L p a) (price m p a) :=
  charge (G.bill_L p a)

lemma cost_easy (le : p ≤ q) (step : k.easy a p q) :
    Charge (k.paid m p ∧ k.paid m q) (kernel (G.drop le)) (price m p a + price m q a) := by
  obtain ⟨-,f,e,t⟩ := G.easy le step
  exact .of_kernel t ((G.cost_L p a).paid And.left) ((G.cost_L q a).paid And.right)

/-- First and third cases of the one-state transition. -/
lemma easy_low (B : Block V) (i : ℤ) (hi : i ≤ B.val.card - 3)
    (le : p ≤ q) (step : k.easy a p q) :
    Mono ((co B i).map (G.drop le)) ∧
      (i ≤ B.val.card - 4 → IsIso ((co B i).map (G.drop le))) := by
  have := (G.easy le step).1
  let les := ((IsSES.kernel (G.drop le)).map (block B)).les
  have low := (G.cost_easy le step).low B
  exact ⟨les.mono_g i (low i (by omega)),
    fun _ => les.isIso_g i (low i (by omega)) (low _ (by omega))⟩

/-- Second case of the one-state transition. -/
lemma hard_low (B : Block V) (i : ℤ) (hi : i ≤ B.val.card - 3)
    (le : p ≤ q) (step : k.hard a p q) :
    IsIso ((co B i).map (G.drop le)) := by
  obtain ⟨m,f,e,t⟩ := G.hard le step
  have low := (Charge.of_kernel t
    ((charge (G.bill_Y p a)).paid And.left) ((charge (G.bill_Y q a)).paid And.right)).low B
  exact ((IsSES.cokernel (G.drop le)).map (block B)).les.isIso_f i
    (low _ (by omega)) (low i (by omega))

lemma iso_route (B : Block V) (i : ℤ) (hi : i ≤ B.val.card - 4) {p q : k.Stage ∅}
    (le : p ≤ q) (route : k.Route p q) : IsIso ((co B i).map (G.drop le)) := by
  suffices ∀ z, k.Route p z → ∀ hz : k.ok ∅ z, ∃ l : p ≤ ⟨z,hz⟩,
      IsIso ((co B i).map (G.drop l)) by
    obtain ⟨_,iso⟩ := this q route q.prop
    exact iso
  intro z r
  induction r with
  | refl =>
    intro _
    refine ⟨le_refl p,?_⟩
    rw [G.drop_self,(co B i).map_id]
    infer_instance
  | @tail y z _ step ih =>
    intro hz
    obtain ⟨hy,-,yz,a,step⟩ := step
    obtain ⟨l,iso⟩ := ih hy
    have yz' : (⟨y,hy⟩ : k.Stage ∅) ≤ ⟨z,hz⟩ := yz
    have : IsIso ((co B i).map (G.drop yz')) :=
      step.elim (fun e => (G.easy_low B i (by omega) yz' e).2 hi)
        (G.hard_low B i (by omega) yz')
    refine ⟨l.trans yz',?_⟩
    rw [G.drop_trans l yz',(co B i).map_comp]
    infer_instance

private lemma collect {p q : P} {x : ℝ} (tr : k.Travel m (price m) p q x) :
    ∃ (hp : k.ok m p) (hq : k.ok m q),
      ∀ y, Charge True (G.D ⟨p,hp⟩) y → Charge True (G.D ⟨q,hq⟩) (x+y) := by
  induction tr with
  | nil ok _ => exact ⟨ok,ok,fun _ h => by rwa [zero_add]⟩
  | @step p q a hp hq pp pq l e =>
    have l : (⟨p,hp⟩ : k.Stage m) ≤ ⟨q,hq⟩ := l
    have := (G.easy l e).1
    exact ⟨hp,hq,fun _ => Charge.extension (IsSES.kernel (G.drop l))
      ((G.cost_easy l e).paid fun _ => ⟨pp,pq⟩)⟩
  | trans _ _ ih ih' =>
    obtain ⟨hp,hq,h⟩ := ih
    obtain ⟨_,hr,h'⟩ := ih'
    exact ⟨hp,hr,fun _ p => by rw [add_assoc,add_left_comm]; exact h' _ (h _ p)⟩
  | mono _ l ih =>
    obtain ⟨hp,hq,h⟩ := ih
    exact ⟨hp,hq,fun _ p => (h _ p).mono fun _ => by gcongr⟩

include course in
/-- The marked piece upon deletion, for any subblock. -/
theorem delete (B : Block V) (z : ℝ) (hz : z ∈ B.val) :
    ∃ F, Charge True F (budget + budget) ∧
      ∃ (i : (block B).obj F ⟶ (block B).obj (G.D (g.depth 0)))
        (p : (block B).obj (G.D (g.depth 0)) ⟶ (block (B.erase z)).obj (G.D (g.depth 0))),
        IsSES i p := by
  obtain ⟨p,sl,tr⟩ := course.deletion z (B.prop hz)
  obtain ⟨hp,hq,h⟩ := collect G tr
  let q : k.Stage {z} := ⟨_,hq⟩
  obtain ⟨off,f,hf⟩ := G.marker q (g.depth_ok 0)
  have small := h 0 (.zero (G.asleep ⟨_,hp⟩ sl))
  rw [add_zero] at small
  simp only [Finset.singleton_subset_iff] at off hf
  exact ⟨G.D q,small,Slice.marked B hz off f hf⟩

end BSD.P3.Pocket.Game

/-!
## Pocket: the truncated Euler sum
-/

namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {V : Finset ℝ}

variable [PartialLength C]

namespace Solver

/-- Alternating sum over an index set, on the full block. -/
def chi (F : Faces V ⥤ C) (I : Finset ℕ) :=
  ∑ i ∈ I, (-1)^i * flen ((co (full V) i).obj F)

private lemma abs_chi (F : Faces V ⥤ C) (I : Finset ℕ) :
    |chi F I| ≤ ∑ i ∈ I, flen ((co (full V) i).obj F) :=
  (Finset.abs_sum_le_sum_abs ..).trans_eq (by
    simp [abs_mul,abs_pow,abs_of_nonneg (flen_nonneg _)])

private lemma chi_eq [Fintype (Faces V)] {F : Faces V ⥤ C} (fin : Cheap F) :
    chi F (Finset.range (V.card+1)) =
      ∑ s : Faces V, (-1)^(s.val.card-1) * flen (F.obj s) := by
  refine (flen_euler _ (fin.term (full V)) ?_ V.card ?_).trans ?_
  · apply gap
    intro s _ _
    have := Finset.card_pos.mpr s.prop.2
    omega
  · apply gap
    intro s _ _
    have := Finset.card_le_card s.prop.1
    omega
  · refine (shape V).flen_euler F fin V.card (fun s => s.val.card-1) ?_ ?_
    · intro s
      change (s.val.card : ℤ) + -1 = _
      have := Finset.card_pos.mpr s.prop.2
      omega
    · exact fun s => le_trans (Nat.sub_le ..) (Finset.card_le_card s.prop.1)

lemma Charge.abs_chi_le {P : Prop} {F : Faces V ⥤ C} {x : ℝ} (h : Charge P F x)
    (p : P) (I : Finset ℕ) : |chi F I| ≤ 2*x :=
  (abs_chi F I).trans (h.total (full V) p (Nat.le_add_right ..) I)

end Solver

namespace Game

open Solver

variable {I P : Type*} [Fintype I] [Preorder P] {k : Kit I P}
  {E : Faces V ⥤ C} {price : Finset ℝ → P → I → ℝ} {g : k.Legal}
  (G : Game E k price g) {budget : ℝ} (course : k.Course V price budget)

variable {m : Finset ℝ}

lemma cheap (p : k.Stage m) (pay : k.paid m p) : Cheap (G.D p) :=
  fun s => (G.account p s (fun a => (G.cost_L p a).cheap pay s)).1

theorem euler (p : k.Stage m) (pay : k.paid m p) :
    |chi (G.D p) (Finset.range (V.card+1))| ≤ 2 * ∑ a, price m p a := by
  let := Fintype.ofFinite (Faces V)
  have fin a := (G.cost_L p a).cheap pay
  have split : chi (G.D p) (Finset.range (V.card+1)) =
      ∑ a, chi (G.L p a) (Finset.range (V.card+1)) := by
    simp_rw [chi_eq (G.cheap p pay), chi_eq (fin _),
      (fun s => (G.account p s (fun a => fin a s)).2),Finset.mul_sum]
    exact Finset.sum_comm
  rw [split,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun a _ => (G.cost_L p a).abs_chi_le pay _)

include course

/-- Successively delete three vertices. -/
theorem omitted (S : Finset ℕ) (tail : ∀ i ∈ S, V.card - 4 < i) :
    ∑ i ∈ S, flen ((co (full V) i).obj (G.D (g.depth 0))) ≤ 12 * budget := by
  let H := G.D (g.depth 0)
  have cheap := G.cheap (g.depth 0) course.base
  have many := course.many
  suffices ∀ (j : ℕ) (B : Block V), B.val.card + 3 = V.card + j →
      ∑ i ∈ S, flen ((co B i).obj H) ≤ j * (2 * (budget + budget)) by
    convert this 3 (full V) rfl using 1
    push_cast
    ring
  intro j
  induction j with
  | zero =>
    intro B hb
    rw [Nat.cast_zero,zero_mul]
    exact (Finset.sum_eq_zero fun i hi =>
      flen_of_isZero (high B H (by have := tail i hi; omega))).le
  | succ j ih =>
    intro B hb
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < B.val.card)
    obtain ⟨F,fee,i,p,e⟩ := G.delete course B z hz
    have d (n : ℕ) : flen ((co B n).obj H) ≤
        flen ((co B n).obj F) + flen ((co (B.erase z) n).obj H) :=
      triangle (e.les.exact₂ n) ((fee.cheap trivial).fin B n)
        (cheap.fin B n) (cheap.fin (B.erase z) n)
    refine (Finset.sum_le_sum fun n _ => d n).trans ?_
    rw [Finset.sum_add_distrib,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine add_le_add (ih _ ?_) (fee.total B trivial (by omega) S)
    rw [Block.erase]
    dsimp
    rw [Finset.card_erase_of_mem hz]
    omega

/-- Truncated characteristic, before recovery. -/
theorem estimate : |chi (G.D (g.depth 0)) (Finset.range (V.card - 3))| ≤ 14 * budget := by
  let R := Finset.range (V.card - 3)
  let T := Finset.range (V.card + 1)
  let H := G.D (g.depth 0)
  have total : |chi H T| ≤ 2 * budget :=
    (G.euler (g.depth 0) course.base).trans
      (mul_le_mul_of_nonneg_left course.price_sum (by norm_num))
  have tail : |chi H (T \ R)| ≤ 12 * budget :=
    (abs_chi H _).trans (G.omitted course _ (fun i hi => by
      have := course.many
      have h : V.card - 3 ≤ i := not_lt.mp (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hi).2)
      omega))
  have eq : chi H R = chi H T - chi H (T \ R) := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact Finset.sum_sdiff (Finset.range_mono (by omega))
  change |chi H R| ≤ _
  rw [eq]
  exact (abs_sub ..).trans ((add_le_add total tail).trans_eq (by ring))

end Game
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
