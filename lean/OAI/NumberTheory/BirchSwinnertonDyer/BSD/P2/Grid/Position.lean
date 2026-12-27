module

public import Mathlib.Order.PiLex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Spot


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

noncomputable section

open Filter Real

structure Position (K : Type) where
  depth : ℝ
  index : K → ℕ

namespace Position

variable {K : Type} [Fintype K]

def value (p : Position K) (β : K → ℝ) := p.depth + ∑ i, β i * p.index i

def Apart (step : ℝ) (p q : Position K) : Prop :=
  (p.index ≠ q.index ∧ p.depth = q.depth) ∨ p.depth + step ≤ q.depth ∨ q.depth + step ≤ p.depth

end Position

variable {F : Level} {S : Spot F}

def Spot.depth (S : Spot F) (a : Qbar) : ℝ := -log (S.abs a)

lemma Spot.abs_eq (S : Spot F) {a : Qbar} (h : a ≠ 0) : S.abs a = exp (-(S.depth a)) := by
  rw [depth,neg_neg,exp_log (S.abs.pos h)]

namespace Digits

variable (D : Digits S) {a b : Qbar}

include D in
lemma depth_jump (ha : a ∈ F.toIntermediateField) (hb : b ∈ F.toIntermediateField)
    (hna : a ≠ 0) (hnb : b ≠ 0) (h : S.depth a < S.depth b) :
    S.depth a + S.step ≤ S.depth b := by
  have eq : S.abs (b/a) = exp (S.depth a - S.depth b) := by
    rw [map_div₀,S.abs_eq hnb,S.abs_eq hna,← exp_sub]
    congr 1; ring
  have := D.jump (F.toIntermediateField.div_mem hb ha)
    (by rw [eq,exp_lt_one_iff]; linarith)
  rw [eq,exp_le_exp] at this
  linarith

/-- A digit at a scale separates any pair whose difference has exactly that scale. -/
lemma separator (ha : a ∈ F.toIntermediateField) (hna : a ≠ 0) :
    ∃ color : Qbar → D.k,
      ∀ x ∈ F.toIntermediateField, ∀ y ∈ F.toIntermediateField,
        S.abs (x-y) = S.abs a → color x ≠ color y := by
  classical
  let ball (x : Qbar) := {z | z ∈ F.toIntermediateField ∧ S.abs (x-z) ≤ S.abs a}
  let pick (b : Set Qbar) := if h : b.Nonempty then h.choose else 0
  have pos := S.abs.pos hna
  let c (x : Qbar) := (x - pick (ball x)) / a
  have ok (x) (hx : x ∈ F.toIntermediateField) : S.OK (c x) := by
    have ne : (ball x).Nonempty := ⟨x,hx,by simp⟩
    have mem : pick (ball x) ∈ ball x := by unfold pick; rw [_root_.dite_eq_left ne]; exact ne.choose_spec
    exact ⟨F.toIntermediateField.div_mem (sub_mem hx mem.1) ha, by
      unfold c; rw [map_div₀,div_le_one pos]; exact mem.2⟩
  refine ⟨fun x ↦ D.red (c x), fun x hx y hy eq ↦ ?_⟩
  have sub (x y : Qbar) (h : S.abs (y-x) = S.abs a) : ball x ⊆ ball y := by
    intro z hz; refine ⟨hz.1, ?_⟩
    rw [show y-z = y-x+(x-z) by ring]
    exact (S.ultra _ _).trans (max_le h.le hz.2)
  have same := Set.Subset.antisymm (sub y x eq)
    (sub x y (by rw [← neg_sub,AbsoluteValue.map_neg,eq]))
  have unit : S.abs (c x - c y) = 1 := by
    unfold c
    rw [← sub_div,same,sub_sub_sub_cancel_right,map_div₀,eq,div_self pos.ne']
  have ne := (D.unit_iff ((ok x hx).sub (ok y hy))).mpr unit
  rw [D.sub (ok x hx) (ok y hy)] at ne
  exact sub_ne_zero.mp ne

end Digits


namespace Position

variable {K : Type}

theorem harvest {I A : Type*} [Finite A] (D : Digits S)
    {J : I → K → ℕ} (inj : Function.Injective J)
    (x : A → I → Qbar) (fx : ∀ a i, x a i ∈ F.toIntermediateField)
    (R : A → A → Position K → Prop)
    (has : ∀ a b, a ≠ b → ∃ i, x a i - x b i ≠ 0 ∧
      R a b ⟨S.depth (x a i - x b i), J i⟩) :
    ∃ T : Finset (Position K),
      (∀ p ∈ T, ∃ a b, R a b p) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → Apart S.step p q) ∧
      Nat.card A ≤ S.v.q ^ T.card := by
  classical
  let B := {r : A × A // r.1 ≠ r.2}
  have := Fintype.ofFinite B
  choose i ne h using fun r : B ↦ has _ _ r.prop
  let y (r : B) := x r.val.1 (i r) - x r.val.2 (i r)
  have field (r) : y r ∈ F.toIntermediateField := sub_mem (fx _ _) (fx _ _)
  let t r : Position K := ⟨S.depth (y r), J (i r)⟩
  let T := Finset.univ.image t
  refine ⟨T,?_,?_,?_⟩
  · intro p hp
    obtain ⟨r,-,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨_,_,h r⟩
  · intro p hp q hq neq
    obtain ⟨r,-,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s,-,rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy (S.depth (y r)) (S.depth (y s)) with lt|eq|gt
    · exact .inr (.inl (D.depth_jump (field r) (field s) (ne r) (ne s) lt))
    · exact .inl ⟨fun e ↦ neq (congrArg₂ Position.mk eq e),eq⟩
    · exact .inr (.inr (D.depth_jump (field s) (field r) (ne s) (ne r) gt))
  choose r _ e using fun p : T ↦ Finset.mem_image.mp p.prop
  choose c hc using fun p : T ↦ D.separator (field (r p)) (ne _)
  have g : Function.Injective (fun a ↦ fun p : T ↦ c p (x a (i (r p)))) := by
    intro a b eq
    by_contra neq
    let s : B := ⟨(a,b),neq⟩
    let p : T := ⟨t s, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    refine hc p _ (fx _ _) _ (fx _ _) ?_ (congrFun eq p)
    rw [show i (r p) = i s from inj (congrArg index (e p))]
    have val (z) : S.abs (y z) = _ := S.abs_eq (ne z)
    exact (val s).trans (((congrArg (fun q ↦ exp (-q.depth)) (e p)).symm).trans
      (val (r p)).symm)
  simpa only [Nat.card_fun,D.card,Nat.card_eq_fintype_card (α := ↥T),Fintype.card_coe] using
    Nat.card_le_card_of_injective _ g

open Topology

section Lex
variable [LinearOrder K]

def key (p : Position K) := toLex (p.depth,toLex p.index)

omit [LinearOrder K] in
lemma key_inj : Function.Injective (key (K := K)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  simpa [key] using e

private lemma weight {B : Type*} [Finite B] (x y : B → K → ℕ) (s : Finset K) :
    ∃ β : K → ℝ, (∀ k, 0 < β k) ∧
      ∀ b k, k ∈ s → (∀ i < k, x b i = y b i) → x b k < y b k →
        ∑ i ∈ s, β i * x b i < ∑ i ∈ s, β i * y b i := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ ↦ 1,by simp⟩
  | insert j s hi ih =>
    have hj : j ∉ s := fun h ↦ (hi _ h).false
    obtain ⟨β,pos,h⟩ := ih
    let v (z : K → ℕ) := ∑ i ∈ s, β i * z i
    have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ b, v (x b) < v (y b) →
        t*x b j + v (x b) < t*y b j + v (y b) := by
      refine eventually_all.mpr fun b ↦ eventually_all.mpr fun h ↦ ?_
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
    obtain ⟨t,g,ht⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
    change 0 < t at ht
    refine ⟨Function.update β j t,fun k ↦ ?_,fun b k hk off lt ↦ ?_⟩
    · by_cases e : k = j <;> simp [e,ht,pos]
    have sum (z : K → ℕ) :
        ∑ i ∈ s, Function.update β j t i * z i = v z :=
      Finset.sum_congr rfl fun i h ↦ by rw [Function.update_of_ne (hi i h).ne]
    rw [Finset.sum_insert hj,Finset.sum_insert hj,Function.update_self,sum,sum]
    rcases Finset.mem_insert.mp hk with e|mem
    · subst k
      have same : v (x b) = v (y b) :=
        Finset.sum_congr rfl fun i h ↦ by rw [off i (hi i h)]
      rw [same]
      gcongr
    · exact g b (h b k mem off lt)

end Lex

/-- An open set of weights, arbitrarily close to zero. -/
structure Vista (K : Type) where
  window : Set (K → ℝ)
  isOpen : IsOpen window
  often : ∃ᶠ β in 𝓝 0, β ∈ window
  pos {β} : β ∈ window → ∀ k, 0 < β k
  small {β} : β ∈ window → ∀ k, β k < 1

variable [Fintype K]

lemma continuous (p : Position K) : Continuous p.value := by unfold value; fun_prop

/-- Simultaneously separate finitely many comparisons. -/
theorem view [LinearOrder K] {B : Type*} [Finite B] (p q : B → Position K)
    (h : ∀ b, (p b).key < (q b).key) :
    ∃ V : Vista K, ∀ β ∈ V.window, ∀ b, (p b).value β < (q b).value β := by
  let w := {β : K → ℝ | (∀ k, 0 < β k ∧ β k < 1) ∧
    ∀ b, (p b).value β < (q b).value β}
  refine ⟨⟨w,?_,?_,fun h k ↦ (h.1 k).1,fun h k ↦ (h.1 k).2⟩, fun _ g ↦ g.2⟩
  · unfold w
    simp only [_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun k ↦
      (isOpen_lt continuous_const (continuous_apply k)).inter
        (isOpen_lt (continuous_apply k) continuous_const)).inter
      (isOpen_iInter_of_finite fun b ↦ isOpen_lt (continuous _) (continuous _))
  · obtain ⟨β,pos,order⟩ := weight (fun b ↦ (p b).index) (fun b ↦ (q b).index) Finset.univ
    have t : Tendsto (fun r : ℝ ↦ r • β) (𝓝[>] 0) (𝓝 0) := by
      simpa [id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_id (x := 𝓝 (0:ℝ))).smul (tendsto_const_nhds (x := β)))
        (s := Set.Ioi 0))
    refine t.frequently (Eventually.frequently (Eventually.and ?_ ?_))
    · refine eventually_all.mpr fun k ↦ Eventually.and ?_ (t.eventually (p := fun x ↦ x k < 1) ?_)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hr (pos k)
      · exact ContinuousAt.eventually_lt (continuous_apply _).continuousAt
          continuousAt_const zero_lt_one
    · refine eventually_all.mpr fun b ↦ ?_
      rcases Prod.Lex.toLex_lt_toLex.mp (h b) with lt|⟨eq,k,off,lt⟩
      · exact t.eventually ((continuous _).continuousAt.eventually_lt
          (continuous _).continuousAt (by simpa [value]))
      filter_upwards [self_mem_nhdsWithin] with r hr
      change (p b).depth = (q b).depth at eq
      simp only [value,eq,add_lt_add_iff_left,Pi.smul_apply,smul_eq_mul,mul_assoc,
        ← Finset.mul_sum]
      exact mul_lt_mul_of_pos_left (order b k (Finset.mem_univ _) off lt) hr

/-- Input-score variation control. -/
structure Error (step a : ℝ) (f : (K → ℝ) → ℝ) : Prop where
  bound : f 0 ∈ Set.Icc 0 (a*step)
  slope ⦃β γ⦄ : β ≤ γ →
    f γ - f β ∈ Set.Icc 0 (∑ k, (γ k - β k)*a)

namespace Error

variable {step a : ℝ} {f g : (K → ℝ) → ℝ}

lemma mono (h : Error step a f) : Monotone f :=
  fun _ _ le ↦ sub_nonneg.mp (h.slope le).1

lemma bound_diff (h : Error step a f) (β γ : K → ℝ) :
    f γ ≤ f β + ∑ k, ((γ ⊔ β) k - β k)*a :=
  (h.mono le_sup_left).trans (by rw [← sub_le_iff_le_add']; exact (h.slope le_sup_right).2)

lemma continuous (h : Error step a f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun β ↦ ?_
  let l γ := f β - ∑ k, ((β ⊔ γ) k - γ k) * a
  let u γ := f β + ∑ k, ((γ ⊔ β) k - β k) * a
  have cl : Continuous l := by unfold l; simp only [Pi.sup_apply]; fun_prop
  have cu : Continuous u := by unfold u; simp only [Pi.sup_apply]; fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := l) (h := u)
    ?_ ?_ (fun γ ↦ sub_le_iff_le_add.mpr (h.bound_diff γ β)) (h.bound_diff β)
  · rw [show f β = l β by simp [l]]; exact cl.continuousAt
  · rw [show f β = u β by simp [u]]; exact cu.continuousAt

end Error

variable {step a r : ℝ} {p q : Position K} {f g : (K → ℝ) → ℝ}

private lemma poke (hr : 0 < r) (ha : a < r)
    (hf : Error step a f) (hg : Error step a g) (k : K) (h : p.index k < q.index k)
    {U : Set (K → ℝ)} (ho : IsOpen U) (ne : U.Nonempty) :
    ∃ β ∈ U, f β + r*p.value β ≠ g β + r*q.value β := by
  classical
  by_contra! e
  obtain ⟨β,hb⟩ := ne
  let d (t : ℝ) := β + Pi.single k t
  have ev : ∀ᶠ t in 𝓝 0, d t ∈ U :=
    ((continuous_const.add (continuous_single k)).continuousAt).eventually
      (ho.eventually_mem (by simpa))
  obtain ⟨t,he,ht⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  change 0 < t at ht
  have step (i) : d t i - β i = if i = k then t else 0 := by
    by_cases h : i = k <;> simp [d,h]
  have mono : β ≤ d t := fun i ↦ sub_nonneg.mp (by rw [step]; split <;> positivity)
  have v (p : Position K) : p.value (d t) - p.value β = t*p.index k := by
    rw [value,value,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    simp [← sub_mul,step,ite_mul]
  have fup := (hf.slope mono).2
  simp [step,ite_mul] at fup
  have le := mul_le_mul_of_nonneg_left
    (show (p.index k : ℝ) + 1 ≤ q.index k by exact_mod_cast h) (mul_pos hr ht).le
  apply (mul_lt_mul_of_pos_left ha ht).not_ge
  linear_combination fup + hg.mono mono + le + e _ hb - e _ he + r * v p - r * v q

/-- Separating scores of outputs simultaneously. -/
theorem separate {I : Type*} [Finite I] (V : Vista K) (hs : 0 < step) (hr : 0 < r) (ha : a < r)
    (p : I → Position K) (apart : ∀ i j, i ≠ j → Apart step (p i) (p j))
    (f : I → (K → ℝ) → ℝ) (hf : ∀ i, Error step a (f i)) :
    ∃ β ∈ V.window, Function.Injective (fun i ↦ f i β + r*(p i).value β) := by
  let g i β := f i β + r*(p i).value β
  have c (i) : Continuous (g i) :=
    (hf i).continuous.add (continuous_const.mul (continuous _))
  have start : ∀ᶠ β in 𝓝 0, ∀ i j, (p i).depth + step ≤ (p j).depth → g i β < g j β := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr fun le ↦
      (c i).continuousAt.eventually_lt (c j).continuousAt ?_
    simp [g,value]
    linarith only [(hf i).bound.2, (hf j).bound.1, mul_lt_mul_of_pos_right ha hs,
      mul_le_mul_of_nonneg_left le hr.le]
  obtain ⟨U,sub,op,h₀⟩ := mem_nhds_iff.mp start
  let B := {b : I × I // ∃ k, (p b.1).index k < (p b.2).index k}
  have avoid (s : Finset B) :
      ∃ β ∈ V.window ∩ U, ∀ b ∈ s, g b.val.1 β ≠ g b.val.2 β := by
    classical induction s using Finset.induction_on with
    | empty =>
      obtain ⟨β,h⟩ := (V.often.and_eventually (op.eventually_mem h₀)).exists
      exact ⟨β,h,by simp⟩
    | @insert b s _ ih =>
      have open' : IsOpen ((V.window ∩ U) ∩ {β | ∀ b ∈ s, g b.val.1 β ≠ g b.val.2 β}) := by
        refine (V.isOpen.inter op).inter ?_
        simp only [_root_.Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
          isOpen_ne_fun (c _) (c _)
      obtain ⟨k,h⟩ := b.prop
      obtain ⟨β,⟨hb,n⟩,neq⟩ := poke hr ha (hf b.val.1) (hf b.val.2) k h open' ih
      refine ⟨β,hb,fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact neq
      · exact n z h
  have := Fintype.ofFinite B
  obtain ⟨β,⟨mem,u⟩,h⟩ := avoid Finset.univ
  refine ⟨β,mem,fun i j eq ↦ ?_⟩
  by_contra ne
  rcases apart i j ne with ⟨diff,-⟩|le|le
  · apply diff
    funext k
    refine le_antisymm (le_of_not_gt fun lt ↦ ?_) (le_of_not_gt fun lt ↦ ?_)
    · exact h ⟨(j,i),k,lt⟩ (Finset.mem_univ _) eq.symm
    · exact h ⟨(i,j),k,lt⟩ (Finset.mem_univ _) eq
  · exact (sub u i j le).ne eq
  · exact (sub u j i le).ne eq.symm

end Position
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
