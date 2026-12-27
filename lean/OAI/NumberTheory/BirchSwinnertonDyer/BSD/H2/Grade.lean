module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Separation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Increment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Convex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry

/-!
# The grade inequality

Pass from the behaviour of **demand** near a grading ray to an inequality
for **price**. The passage uses the monoidal iid trick of
[Budget](Budgeting/Budget.lean).
It only needs a two-child recurrence for demand, provided we can pad by
a common tensor *before* taking demand.

Requirement in the argument: the extra "toll" term in demand sees
neither that auxiliary tensor nor the tests chosen. This is what the
increment calculation gives.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory _root_.Filter Filter Topology
open scoped NNReal

namespace BSD.H2
open Raw CAT

variable {P : Places} {G : Rig} {A B C D : G}

namespace System

variable (S : System P G) (s : SumFrame A B C)

/-- The limit of the defect at the grading ray, when bounded. -/
def Toll (x : S.gen.pt C) (c : P → ℝ) : Prop :=
  ∀ v, Tendsto (fun t => (S.solar C v).defect x s⟬0, shift t 0⟭)
    atTop (𝓝 (c v))

variable {S s} {x : S.gen.pt C} {c : P → ℝ}

theorem Toll.nonneg (H : S.Toll s x c) (v : P) : 0 ≤ c v :=
  ge_of_tendsto (H v) (Eventually.of_forall fun _ => (S.solar C v).defect_nonneg ..)

private theorem Toll.bound (H : S.Toll s x c) (v : P) :
    ∀ᶠ t in atTop, (S.solar C v).defect x s⟬0, shift t 0⟭ ≤ c v + 1 :=
  ((tendsto_order.mp (H v)).2 _ (lt_add_one _)).mono fun _ h => h.le

private theorem render_free (s : SumFrame A B C) (x : S.gen.pt C) (v : P) (t : ℝ) :
    (S.solar C v).defect (render s x) s⟬0, shift t 0⟭ = 0 := by
  simp [render,S.defect_blk]

/-- The toll is unchanged under tensor extension of the graded object and
point. -/
theorem Toll.right (H : S.Toll s x c) (y : S.gen.pt D) :
    S.Toll (s.right D) (x ⊗ₛ y) c := by
  intro v
  apply (H v).congr
  intro t
  have e : s⟬0, shift t 0⟭ ⊗ₛ (0 : S.gen.pt D) = (s.right D)⟬0, shift t 0⟭ := by
    rw [Raw.blk_ten,Raw.shift_ten,Raw.ten_zero_zero,Raw.ten_zero_zero]
  rw [← e,S.defect_ten,Solar.defect_zero_right,add_zero]

theorem Toll.limit (H : S.Toll s x c) (v : P)
    (u : S.gen.pt A) (w : S.gen.pt B) :
    Tendsto (fun t => (S.solar C v).defect x s⟬u, shift t w⟭)
      atTop (𝓝 (share A B * (S.solar A v).defect (prj s x) u +
        share B A * (S.solar B v).defect (rst s x) w + c v)) := by
  have h := (S.solar C v).defect_increment (separation s x) (H.bound v)
    (C₂:=0) (Eventually.of_forall fun t => (render_free s x v t).le)
    (Eventually.of_forall fun t => (flag_dist s u w t).le)
  rw [← zero_add (c v), ← add_assoc]
  apply ((h.const_add _).add (H v)).congr
  intro t
  rw [render_free,render,S.defect_blk,Solar.defect_shift_right]
  ring

/-- The toll pays for any split local reference, not necessarily in the
image of the generic space. -/
theorem Toll.J_le (H : S.Toll s x c) (v : P)
    (u : (S.loc v).pt A) (w : (S.loc v).pt B) :
    (S.solar C v).J x s⟬u,w⟭ ≤
      share A B * (S.solar A v).J (prj s x) u +
      share B A * (S.solar B v).J (rst s x) w + c v := by
  have r (t : ℝ) : S.solar C v s⟬0, shift t 0⟭ = s⟬0, shift t 0⟭ := by simp
  have h := (S.solar C v).increment (separation s x) (H.bound v)
    (C₂:=0) (Eventually.of_forall fun t => (render_free s x v t).le)
    (p:=fun t => s⟬u,shift t w⟭)
    (r:=dist s⟬u,w⟭ 0)
    (Eventually.of_forall fun t => by rw [r,flag_dist])
  rw [← zero_add (c v), ← add_assoc]
  apply ge_of_tendsto ((h.const_add _).add (H v))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have lo := (S.solar C v).J_along (flag_ray s u w)
    (d:=s⟬0, shift 1 0⟭) (r:=dist s⟬u,w⟭ 0) (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      rw [scale_flag _ _ ha,r,flag_dist]) x ht
  rw [shift_zero, ← pair_scale_right ht,scale_flag _ _ ht] at lo
  simp only [Solar.defect,r,render,J_blk,Solar.J_shift_right,Solar.J_zero]
  linarith only [lo]

theorem Toll.Q_limit (H : S.Toll s x c) (T : Finset P)
    (u : S.gen.pt A) (w : S.gen.pt B) :
    Tendsto (fun t => S.Q T x s⟬u, shift t w⟭)
      atTop (𝓝 (share A B * S.Q T (prj s x) u +
        share B A * S.Q T (rst s x) w + ∑ v ∈ T, P.weight v * c v)) := by
  simp only [Q,Finset.mul_sum,← Finset.sum_add_distrib]
  apply tendsto_finsetSum
  intro v _
  convert (H.limit v u w).const_mul (P.weight v) using 2
  ring

theorem Toll.Jsum_le (H : S.Toll s x c) (T : Finset P)
    (u : ∀ v, (S.loc v).pt A) (w : ∀ v, (S.loc v).pt B) :
    Jsum P.weight (S.solar C) T (fun v => s⟬u v,w v⟭) x ≤
      share A B * Jsum P.weight (S.solar A) T u (prj s x) +
      share B A * Jsum P.weight (S.solar B) T w (rst s x) +
      ∑ v ∈ T, P.weight v * c v := by
  simp only [Jsum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  apply (mul_le_mul_of_nonneg_left (H.J_le ..) (P.pos v).le).trans
  exact le_of_eq (by ring)

/-- Binary recurrence for demand at the graded point, including tolls from
any finite set of places. -/
theorem Toll.cost_grade (H : S.Toll s x c) (T : Finset P) :
    shareN A B • S.cost (prj s x) + shareN B A • S.cost (rst s x) +
      ↑(∑ v ∈ T, P.weight v * c v) ≤ S.cost x := by
  let fee := ∑ v ∈ T, P.weight v * c v
  refine Cost.upper fun d hd => ?_
  suffices shareN A B • S.cost (prj s x) + shareN B A • S.cost (rst s x) ≤
      ↑(d - fee) by
    apply (add_le_add this le_rfl).trans
    rw [← WithTop.coe_add,sub_add_cancel]
  refine Cost.lower_lin fun a b ha hb => ?_
  obtain ⟨U,hU,m,n,hm,hn⟩ := S.cost_pair ha hb T
  have hh := le_of_tendsto (H.Q_limit U (m.eval S.gen) (n.eval S.gen)) (b:=d)
    (Eventually.of_forall fun t => by
      have h := S.le_cost U x (.blk s m (.shift t n))
      rw [hd] at h
      exact WithTop.coe_le_coe.mp h)
  rw [WithTop.coe_le_coe, le_sub_iff_add_le,coe_shareN,coe_shareN]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hm (share_pos ..).le)
    (mul_le_mul_of_nonneg_left hn (share_pos ..).le)) ?_).trans hh
  exact Finset.sum_le_sum_of_subset_of_nonneg hU
    fun v _ _ => mul_nonneg (P.pos v).le (H.nonneg v)

end System

namespace HSystem

variable (S : HSystem P G) (s : SumFrame A B C)

theorem exists_toll (x : S.gen.pt C) (hx : S.h x ≠ ⊤) :
    ∃ c, S.Toll s x c := by
  obtain ⟨a,ha⟩ := Cost.get hx
  have lim (v : P) : ∃ c, Tendsto (fun t => (S.solar C v).defect x s⟬0, shift t 0⟭)
      atTop (𝓝 c) := by
    obtain ⟨c,hc⟩ := (S.solar C v).defect_scale_limit
      (x:=x) (d:=s⟬0,shift 1 0⟭) (C:=a/P.weight v) (fun t ht => by
        rw [scale_flag _ _ ht]
        exact S.defect_test_le v ha.le (.blk s (.zero _) (.shift t (.zero _))))
    refine ⟨c,hc.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [scale_flag _ _ ht]
  choose c hc using lim
  exact ⟨c,hc⟩

theorem grade_with_toll {x : S.gen.pt C} {c : P → ℝ} (H : S.Toll s x c)
    (T : Finset P) :
    shareN A B • S.h (prj s x) + shareN B A • S.h (rst s x) +
      ↑(∑ v ∈ T, P.weight v * c v) ≤ S.h x := by
  rw [← S.orbHeight_orb, ← S.orbHeight_orb, ← S.orbHeight_orb]
  apply S.price.grade S.toSystem.demand (add_shareN ..) (cnt_pos A) (cnt_pos B)
  · rw [← Nat.cast_add,← s.cnt_eq, s.cnt_shareN]
  · refine Orbit.induction fun D y => ?_
    simp only [← orb_ten,System.floorCost_orb]
    simpa using (H.right y).cost_grade T

theorem h_grade (x : S.gen.pt C) :
    shareN A B • S.h (prj s x) + shareN B A • S.h (rst s x) ≤ S.h x := by
  by_cases hx : S.h x = ⊤
  · simp [hx]
  obtain ⟨_,H⟩ := S.exists_toll s x hx
  simpa using S.grade_with_toll s H ∅

theorem aug_grade (T : Finset P) (u : ∀ v, (S.loc v).pt A)
    (w : ∀ v, (S.loc v).pt B) (x : S.gen.pt C) :
    shareN A B • aug P.weight (S.solar A) S.h T u (prj s x) +
      shareN B A • aug P.weight (S.solar B) S.h T w (rst s x) ≤
      aug P.weight (S.solar C) S.h T (fun v => s⟬u v, w v⟭) x := by
  unfold aug
  by_cases hx : S.h x = ⊤
  · simp [hx]
  obtain ⟨_,H⟩ := S.exists_toll s x hx
  apply le_trans _ (add_le_add (S.grade_with_toll s H T) le_rfl)
  rw [smul_add,smul_add,add_add_add_comm,
    add_assoc _ (↑(∑ v ∈ T, P.weight v * _) : WithTop ℝ)]
  apply add_le_add le_rfl
  rw [Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add, ← WithTop.coe_add,WithTop.coe_le_coe,
    coe_shareN,coe_shareN]
  linarith only [H.Jsum_le T u w]

private theorem share_le_total (s : SumFrame A B C) {x y z : WithTop ℝ} :
    z ≤ shareN A B • x + shareN B A • y ↔
      (cnt C : ℝ≥0) • z ≤ (cnt A : ℝ≥0) • x + (cnt B : ℝ≥0) • y := by
  have hn : (cnt C : ℝ≥0) ≠ 0 := (Nat.cast_pos.mpr (cnt_pos C)).ne'
  rw [← Cost.smul_le_iff hn,smul_add,← mul_smul,← mul_smul,s.cnt_shareN,s.swap.cnt_shareN]

theorem h_blk (x : S.gen.pt A) (y : S.gen.pt B) :
    S.h s⟬x,y⟭ = shareN A B • S.h x + shareN B A • S.h y := by
  refine le_antisymm ?_ (by simpa using S.h_grade s s⟬x,y⟭)
  rw [share_le_total s]
  refine Raw.padding (fun {A} z a => (cnt A : ℝ≥0) • S.h z ≤ a)
    ?_ ?_ ?_ ?_ s le_rfl le_rfl
  · intro; simp
  · intro A B e x a h
    rwa [h_act,← cnt_iso e]
  · intro A B D t y a h
    have k := Cost.smul_le (S.h_grade t t⟬0,y⟭) (cnt D : ℝ≥0)
    rw [Raw.proj_blk,Raw.restr_blk,h_zero,smul_zero,zero_add,← mul_smul,t.swap.cnt_shareN] at k
    exact k.trans h
  · intro A D t x y a b h k
    exact ((share_le_total t).mp (S.h_double_le ..)).trans (add_le_add h k)

theorem aug_blk (T : Finset P) (u : ∀ v, (S.loc v).pt A)
    (w : ∀ v, (S.loc v).pt B) (x : S.gen.pt A) (y : S.gen.pt B) :
    aug P.weight (S.solar C) S.h T (fun v => s⟬u v, w v⟭) s⟬x,y⟭ =
      shareN A B • aug P.weight (S.solar A) S.h T u x +
      shareN B A • aug P.weight (S.solar B) S.h T w y := by
  unfold aug
  rw [h_blk,System.Jsum_blk,smul_add,smul_add]
  symm
  rw [add_add_add_comm,Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,coe_shareN,coe_shareN,
    mul_neg,mul_neg,neg_add]

theorem aug_act (T : Finset P) (e : A ≅ B) (u : ∀ v, (S.loc v).pt A)
    (x : S.gen.pt A) :
    aug P.weight (S.solar B) S.h T (fun v => e ◃ u v) (e ◃ x) =
      aug P.weight (S.solar A) S.h T u x := by
  rw [aug,aug,h_act,System.Jsum_act]

theorem aug_submod (T : Finset P) (u : ∀ v, (S.loc v).pt A)
    (x y : S.gen.pt A) :
    aug P.weight (S.solar A) S.h T u (x ⊓ y) +
      aug P.weight (S.solar A) S.h T u (x ⊔ y) ≤
      aug P.weight (S.solar A) S.h T u x +
      aug P.weight (S.solar A) S.h T u y := by
  obtain ⟨_,⟨s⟩⟩ := (Gd.refl A).sum
  obtain ⟨r,p⟩ := shear_id_grade s x y
  have f : (fun v => s.swap⟬u v,u v⟭) =
      fun v => s.shearIso (𝟙 A) ◃ s⟬u v,u v⟭ := by
    funext v
    rw [blk_swap,Raw.shear_id _ _ le_rfl]
  have h := S.aug_grade s.swap T u u (s.shearIso (𝟙 A) ◃ s⟬x,y⟭)
  rw [r,p,f,aug_act,aug_blk,← smul_add,← smul_add, Cost.smul_le_iff (shareN_ne A A)] at h
  rwa [add_comm]

theorem h_submod (x y : S.gen.pt A) :
    S.h (x ⊓ y) + S.h (x ⊔ y) ≤ S.h x + S.h y := by
  simpa using S.aug_submod ∅ 0 x y

/-- Homogeneity. Convexity first gives a one-sided inequality in the unit
interval. Then radial scaling of all generic points gives a candidate
to which we can apply minimality. (The comparison is against *all* tests,
without having to change the test.) -/
private theorem h_scale_small {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (x : S.gen.pt A) :
    S.h (scale t x) = t.toNNReal • S.h x := by
  refine S.minimal_scaled t.toNNReal (Real.toNNReal_pos.mpr ht).ne'
    (fun y => S.h (scale t y)) ?_ ?_ ?_ x
  · intro B y
    have seg : t ∈ Set.Icc 0 1 := ⟨ht.le,ht'⟩
    have h := mix_convex_cost S.h 0 (S.lsc_h _) S.h_submod
      (by simp) (near 0 y) seg
    simpa [mix_zero_eq_scale seg] using h
  · intro B C y z
    rw [← Raw.ten_scale,h_ten]
  · intro T B y m
    rw [Cost.nn_smul_coe ht.le, ← S.toSystem.Q_scale _ ht.le]
    exact S.maximal.bound ..

theorem h_scale {t : ℝ} (ht : 0 ≤ t) (x : S.gen.pt A) :
    S.h (scale t x) = t.toNNReal • S.h x := by
  rcases ht.eq_or_lt with rfl|hp
  · simp
  rcases le_total t 1 with h | h
  · exact S.h_scale_small hp h x
  have e := S.h_scale_small (inv_pos.mpr hp) (inv_le_one_of_one_le₀ h) (scale t x)
  rw [scale_scale (inv_nonneg.mpr ht) ht, inv_mul_cancel₀ hp.ne', scale_one] at e
  rw [e,← mul_smul, ← Real.toNNReal_mul ht,mul_inv_cancel₀ hp.ne',Real.toNNReal_one,one_smul]

/-- All of the single-array AR theory now applies. -/
theorem isAR (A : G) : IsAR P.weight (S.solar A) S.h where
  wt_pos := P.pos
  zero := S.h_zero _
  nonneg := S.h_nonneg
  lsc := S.lsc_h _
  map_scale := S.h_scale
  map_shift := S.h_shift
  aug_submod := S.aug_submod

theorem h_mix {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x y : S.gen.pt A) :
    S.h (mix t x y) ≤ (1-t).toNNReal • S.h x + t.toNNReal • S.h y :=
  mix_convex_cost S.h 0 (S.lsc_h _) S.h_submod (by simp) (near x y) ht

theorem h_plus (x y : S.gen.pt A) : S.h (plus x y) ≤ S.h x + S.h y := by
  rw [plus,h_scale _ (by norm_num),mid]
  apply (Cost.smul_le (S.h_mix in_half x y) _).trans
  rw [smul_add,← mul_smul,← mul_smul,
    ← Real.toNNReal_mul (by norm_num),← Real.toNNReal_mul (by norm_num)]
  norm_num

theorem finite_grade {x : S.gen.pt C} (hx : S.h x ≠ ⊤) :
    S.h (prj s x) ≠ ⊤ ∧ S.h (rst s x) ≠ ⊤ := by
  rw [← not_or,← Cost.shareN_top A B]
  exact ne_top_of_le_ne_top hx (S.h_grade s x)

theorem finite_blk {x : S.gen.pt A} {y : S.gen.pt B} :
    S.h s⟬x,y⟭ ≠ ⊤ ↔ S.h x ≠ ⊤ ∧ S.h y ≠ ⊤ := by
  rw [h_blk,Ne,Cost.shareN_top,not_or]

theorem finite_lattice {x y : S.gen.pt A} (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    S.h (x ⊓ y) ≠ ⊤ ∧ S.h (x ⊔ y) ≠ ⊤ := by
  have h : S.h x + S.h y ≠ ⊤ := by simp [hx,hy]
  simpa using ne_top_of_le_ne_top h (S.h_submod x y)

theorem finite_scale {x : S.gen.pt A} (hx : S.h x ≠ ⊤) (t : ℝ) :
    S.h (scale t x) ≠ ⊤ := by
  have h := S.h_scale (le_max_right t 0) x
  simpa [Cost.smul_eq_top,hx] using mt (congrArg (· = ⊤) h).mp (by simp [Cost.smul_eq_top,hx])

theorem finite_plus {x y : S.gen.pt A} (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    S.h (plus x y) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [hx,hy]) (S.h_plus ..)

end HSystem

namespace System.Admissible

variable {S : System P G} {L : ∀ {A}, S.gen.pt A → ℝ → Prop}
  (H : S.Admissible L)

/-- A chosen system extending the given bounds. -/
@[expose] def extend : HSystem P G where
  toSystem := S
  h := H.exists_maximal.choose
  maximal := H.exists_maximal.choose_spec.1

theorem extend_le {x : S.gen.pt A} {a} (h : L x a) :
    H.extend.h x ≤ ↑a :=
  H.exists_maximal.choose_spec.2 h

end System.Admissible
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
