module

public import OAI.NumberTheory.Beal.Degree.Determinant
public import OAI.NumberTheory.Beal.Cone.Batch
import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.Beal.Gauss.Diagonal
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

structure Stage (L : PriceModel) (X J : Type) where
  c : Fam L.K X
  h : J → Plane

variable {L : PriceModel} {X J : Type} {D E : J → Type}

abbrev Lines (L : PriceModel) (X : Type) {J : Type} (D : J → Type) :=
  ∀ j, X → D j → L.K

def Lines.act [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (f : Lines L X D) (A : ∀ j, GL (D j) L.K) :
    Lines L X D := fun j x => (A j).val *ᵥ f j x

section
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (f : Lines L X D)

@[simp] theorem Lines.act_one : f.act 1 = f := by funext j x; simp [act]

theorem Lines.act_mul (A B : ∀ j, GL (D j) L.K) : f.act (A*B) = (f.act B).act A := by
  funext j x
  simp [act]

theorem Lines.act_dia (r : ∀ j, D j → L.Kˣ) (j : J) (x : X) (k : D j) :
    f.act (fun j => dia (r j)) j x k = r j k * f j x k := by
  simp [act, dia, mulVec_diagonal]

end

namespace Stage

variable [Fintype J] (S : Stage L X J)

section basic
variable [∀ j, Finite (D j)]

abbrev fam (f : Lines L X D) : Fam L.K X :=
  S.c.tmul (Fam.tpi (fun j => Fam.atom (S.h j) (fun k x => f j x k)))

def val (f : Lines L X D) : WithBot ℝ :=
  L.price.val (S.fam f).lay (S.fam f).total

theorem total_apply [Fintype X] (f : Lines L X D) (p : S.c.idx × (∀ j, D j)) :
    (S.fam f).total p = ∑ x, S.c.coeff x p.1 * ∏ j, f j x (p.2 j) :=
  Fam.total_apply _ _

variable [Finite X] {f : Lines L X D}

theorem val_scale (f g : Lines L X D) (a : J → L.K) (ha : ∀ j, a j ≠ 0)
    (he : ∀ j x k, g j x k = a j * f j x k) :
    S.val g = S.val f + ↑(∑ j, log (L.av (a j))) := by
  let := Fintype.ofFinite X
  have e : (S.fam g).total = (∏ j, a j) • (S.fam f).total := by
    funext p
    simp [total_apply, he, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]
  rw [val, e, FlexPrice.val_smul, add_comm]
  congr 1
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun j _ => logBot_of_ne_zero (L.av.pos (ha j)).ne'

theorem val_eq_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j, (M j).Gen (fun k x => f j x k)) :
    S.val f = ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  have g := hc.add (Body.gen_sum (fun j => (hf j).atSite (S.h j)))
  exact Proof.val_ord g (hb.add_right _)

-- Adapts (modified) `Leg.Gen.sim` to legs without unit.
theorem val_mono [∀ j, Finite (E j)] {g : Lines L X E}
    (h : ∀ j k, (fun x => f j x k) ∈
      Submodule.span L.int (Set.range (fun i x => g j x i))) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim ((Fam.sim_refl S.c).tmul (Fam.Sim.tpi fun j => ?_))
  let := Fintype.ofFinite (E j)
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun _).mp (h j k)
  refine Fam.sim_iff.mpr ⟨(fun p => a p.2 p.1), Layout.At.pure (s := S.h j) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x k
    refine (congrFun (ha k).symm x).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem val_le_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j k, (fun x => f j x k) ∈ (M j).space) :
    S.val f ≤ ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  choose n g hg using fun j => (M j).exists_gen
  rw [← S.val_eq_ord (f := fun j x k => g j k x) M hc hb hg]
  exact S.val_mono (fun j k => (hg j).symm.le (hf j k))

theorem val_le_reindex {g : Lines L X D}
    (e : Equiv.Perm X)
    (hc : (S.c.comap e).Sim L.int S.c)
    (hf : ∀ j x, f j x = g j (e x)) :
    S.val f ≤ S.val g := by
  have hs : ((S.fam g).comap e).Sim L.int (S.fam f) := by
    rw [show f = fun j x => g j (e x) from funext fun j => funext (hf j)]
    exact hc.tmul (Fam.sim_refl (Fam.tpi (fun j => Fam.atom (S.h j)
      (fun k x => g j (e x) k))))
  have ht : ((S.fam g).comap e).total = (S.fam g).total := by
    let := Fintype.ofFinite X
    funext p
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [val, val, ← ht]
  exact Proof.val_le_of_sim hs

end basic

section proj

variable [Finite X] [∀ j, Finite (D j)]
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Find a high-priced block among those indexed by the per-line labels. -/
theorem proj {s : Finset Plane}
    (hs : s.Nonempty)
    (hc : S.c.lay.supp ⊆ s)
    (hh : ∀ j, S.h j ∈ s)
    (label : ∀ j, D j → A) (f : Lines L X D) :
    ∃ d : J → A, S.val f ≤
      S.val (fun j x k => if label j k = d j then f j x k else 0) +
      ↑(Flat.width s * log (Nat.card (J → A))) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s := by
    refine (Layout.supp_prod ..).trans (Set.union_subset hc ?_)
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun j => ?_)
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (hh j))
  let F (d : J → A) : Lines L X D := fun j x k =>
    if label j k = d j then f j x k else 0
  have hsum : ∑ d, (S.fam (F d)).total = (S.fam f).total := by
    let := Fintype.ofFinite X
    funext p
    refine (Finset.sum_apply p _ (fun d => (S.fam (F d)).total)).trans ?_
    rw [Finset.sum_eq_single (fun j => label j (p.2 j))]
    · simp [total_apply, F]
    · intro d _ hd
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hd.symm
      rw [total_apply]
      exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))
    · simp
  rw [Nat.card_eq_fintype_card, val, ← hsum]
  exact L.price.exists_term hs hL _

end proj

variable [Finite X] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem val_act_le (f : Lines L X D) (A : ∀ j, GL (D j) L.K) (b : J → ℝ)
    (hb : ∀ j, Size L.av (A j) (exp (b j))) :
    S.val (f.act A) ≤ S.val f + ↑(∑ j, b j) := by
  choose a ha using fun j => L.onto _ (exp_pos (b j))
  have n (j) : a j ≠ 0 := L.av.pos_iff.mp (by rw [ha]; exact exp_pos _)
  let g : Lines L X D := fun j x k => a j * f j x k
  have e := S.val_scale f g a n (fun _ _ _ => rfl)
  simp_rw [ha, log_exp] at e
  rw [← e]
  refine S.val_mono fun j k => ?_
  have hi (i) : A j k i / a j ∈ L.int := by
    rw [L.mem_int, map_div₀, ha, div_le_one (exp_pos _)]
    exact hb j k i
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i => ⟨_,hi i⟩, ?_⟩
  funext x
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A j k i / a j) * (a j * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (n j)]

private theorem val_half {Y : Type} [Finite Y] (M : Layout Plane Y)
    (T d₀ d₁ : Y → L.K)
    (h₀ : M.Pure d₀) (h₁ : M.Pure d₁)
    (n₀ : ∀ y, d₀ y ≠ 0) (n₁ : ∀ y, d₁ y ≠ 0)
    (hn : ∀ y, log (L.av (d₀ y)) + log (L.av (d₁ y)) = 0) :
    L.price.val M T ≤ max (L.price.val M (T*d₀)) (L.price.val M (T*d₁)) := by
  by_cases h : T = 0
  · simp [h]
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₀ y)⟩),
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₁ y)⟩),
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have k := L.core.diag (M.map (fun a => (a,a))) T d₀ d₁
    (t := 1/2) (by constructor <;> norm_num) (h₀.map _) (h₁.map _) n₀ n₁
    (fun y => by linear_combination hn y / 2)
  simp only [← Layout.map_comp, Function.comp_def, ← add_smul,
    sub_add_cancel, one_smul, show M.map (fun x => x) = M from M.map_id] at k
  apply k.trans
  generalize L.price.real M (T * d₀) = x, L.price.real M (T * d₁) = z
  linarith only [le_max_left x z, le_max_right x z]

theorem val_mid_aux (f : Lines L X D)
    (r s : ∀ j, D j → L.Kˣ)
    (hn : ∀ j i, sp L.av (r j i) + sp L.av (s j i) = 0) :
    S.val f ≤ max (S.val (f.act (fun j => dia (r j)))) (S.val (f.act (fun j => dia (s j)))) := by
  let d (t : ∀ j, D j → L.Kˣ) (p : (S.fam f).idx) := ∏ j, (t j (p.2 j) : L.K)
  have pure (t) : (S.fam f).lay.Pure (d t) :=
    Layout.pure_prod fun j _ => Layout.At.pure (s := S.h j) fun p q h =>
      congrArg (fun k => (t j k : L.K)) (h.2 j rfl)
  have ne (t) (p) : d t p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Units.ne_zero _)
  have e (t) : (S.fam (f.act (fun j => dia (t j)))).total = (S.fam f).total * d t := by
    let := Fintype.ofFinite X
    funext p
    rw [Pi.mul_apply, total_apply, total_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [d, Lines.act_dia, Finset.prod_mul_distrib]
    ac_rfl
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ (pure r) (pure s) (ne r) (ne s)
  intro p
  unfold d
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_eq_zero fun j _ => hn j _
  all_goals exact fun _ _ => L.av.eq_zero.not.mpr (Units.ne_zero _)

theorem val_mid (f : Lines L X D)
    (r m : ∀ j, D j → L.Kˣ)
    (hm : ∀ j i, sp L.av (m j i) = sp L.av (r j i) / 2) :
    S.val (f.act (fun j => dia (m j))) ≤
      max (S.val f) (S.val (f.act (fun j => dia (r j)))) := by
  have h := S.val_mid_aux (f.act (fun j => dia (m j))) m⁻¹ (r*m⁻¹) (by
    intro j i
    simp only [Pi.inv_apply, Pi.mul_apply, sp_inv, sp_mul, hm]
    ring)
  rw [← Lines.act_mul, ← Lines.act_mul] at h
  rw [show (fun j => dia (m⁻¹ j)) * (fun j => dia (m j)) = 1 by
        funext; simp,
      show (fun j => dia ((r*m⁻¹) j)) * (fun j => dia (m j)) = fun j => dia (r j) by
        funext; simp,
      Lines.act_one] at h
  exact h

variable {W : Type} (f : W → Lines L X D)

private theorem compare (A B : ∀ j, GL (D j) L.K) : ∃ t : ℝ, ∀ w,
    S.val ((f w).act A) ≤ S.val ((f w).act B) + ↑t := by
  have size (j) : ∃ t : ℝ, Size L.av ((A * B⁻¹) j) (exp t) := by
    obtain ⟨t,ht⟩ := (Set.finite_range (fun p : D j × D j =>
      L.av ((A * B⁻¹) j p.1 p.2))).bddAbove
    exact ⟨t, fun k i => (ht ⟨(k,i),rfl⟩).trans (add_one_le_exp t |>.trans' (by linarith))⟩
  choose b hb using size
  refine ⟨∑ j, b j, fun w => ?_⟩
  rw [← inv_mul_cancel_right A B, Lines.act_mul]
  exact S.val_act_le _ _ b hb

private theorem sup_real {w₀ : W} {A : ∀ j, GL (D j) L.K} {m : ℝ}
    (hn : S.val (f w₀) ≠ ⊥) (hm : ∀ w, S.val ((f w).act A) ≤ ↑m)
    (B : ∀ j, GL (D j) L.K) :
    ∃ t : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑t) ∧
      ∀ x : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑x) → t ≤ x := by
  have : Nonempty W := ⟨w₀⟩
  have hb : BddAbove (Set.range (fun w => S.val ((f w).act B))) := by
    obtain ⟨t, ht⟩ := S.compare f B A
    exact ⟨↑m + ↑t, Set.forall_mem_range.mpr (fun w =>
      (ht w).trans (add_le_add (hm w) le_rfl))⟩
  have h := isLUB_ciSup hb
  have hn' : (⨆ w, S.val ((f w).act B)) ≠ ⊥ := by
    obtain ⟨t,ht⟩ := S.compare f 1 B
    intro he
    have h0 := (ht w₀).trans (add_le_add (h.1 (Set.mem_range_self w₀)) le_rfl)
    exact hn (by simpa [he] using h0)
  obtain ⟨t,e⟩ := WithBot.ne_bot_iff_exists.mp hn'
  rw [← e] at h
  exact ⟨t, fun w => h.1 ⟨w,rfl⟩, fun x hx =>
    WithBot.coe_le_coe.mp (h.2 (Set.forall_mem_range.mpr hx))⟩

/--
Determinant price inequality with exact equivariance of a *set*
of tensors, using the envelope matrix price.
-/
theorem det [∀ j, Nonempty (D j)]
    {Γ : Type} (U : Γ → ∀ j, GL (D j) L.K)
    (hu : ∀ g j, Iso L.av (U g j))
    (hsymm : ∀ w g, ∃ w' : W, ∃ e : Equiv.Perm X,
      (S.c.comap e).Sim L.int S.c ∧ ∀ j x, (f w).act (U g) j x = f w' j (e x))
    (loss : J → ℝ) (hs : ∀ j, SpanTest L.av (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) L.K) (w₀ : W)
    {r t : ℝ}
    (lo : ↑r ≤ S.val (f w₀))
    (hi : ∀ w, S.val ((f w).act A) ≤ ↑t) :
    r + ∑ j, (lcd L.av (A j) / Fintype.card (D j) - loss j) ≤ t := by
  choose P leP Ple using S.sup_real f ((WithBot.bot_lt_coe r).trans_le lo).ne' hi
  have hP : MatrixPrice L.av P := by
    constructor
    · intro A B b hb
      refine Ple _ _ (fun w => ?_)
      rw [Lines.act_mul, WithBot.coe_add]
      exact (S.val_act_le _ A b hb).trans (add_le_add (leP B w) le_rfl)
    · intro B r m hm
      refine Ple _ _ (fun w => ?_)
      change S.val ((f w).act ((fun j => dia (m j)) * B)) ≤ _
      rw [Lines.act_mul, WithBot.coe_max]
      refine (S.val_mid _ r m hm).trans (max_le_max (leP B w) ?_)
      rw [← Lines.act_mul]
      exact leP _ w
  have rP : r ≤ P 1 :=
    WithBot.coe_le_coe.mp (lo.trans (by simpa using leP 1 w₀))
  have symm B g : P (B * U g) ≤ P B := by
    refine Ple _ _ (fun w => ?_)
    obtain ⟨w', e, he, hf⟩ := hsymm w g
    rw [Lines.act_mul]
    refine le_trans (S.val_le_reindex e he ?_) (leP B w')
    intro j x
    exact congrArg ((B j).val.mulVec ·) (hf j x)
  have ho := sp_surjective L.av L.onto
  exact (add_le_add rP le_rfl).trans ((det_bound L.ultra ho hP U hu symm loss hs A).trans
    (Ple A t hi))

end Stage
end OAI.NumberTheory.Beal.Degree
