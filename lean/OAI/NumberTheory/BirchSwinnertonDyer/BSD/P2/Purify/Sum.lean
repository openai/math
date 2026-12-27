module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Extremal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt.Bundle

/-!
Direct sums and finite symmetrization of models. Also trace additivity
for score expressions on sums (for the graded entropy argument).
Also tests setting up the lexicographic splitting criterion.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Limits Subobject SharedCat

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K : Type} [Fintype K] {X : K → C}

section
open Score Tilt
variable [Length C] [Length.Complete C]

abbrev Summands (X : K → C) := Bundle (fun k => LL.of (Subobject (X k)))

def direct (S : Summands X) := directSum (fun k => S k)

lemma direct_inf (S T : Summands X) :
    direct (S ⊓ T) = direct S ⊓ direct T := directSum_inf _ _

lemma direct_sup (S T : Summands X) :
    direct (S ⊔ T) = direct S ⊔ direct T := directSum_sup _ _

lemma size_direct (S : Summands X) : size (direct S) = size S := size_directSum _

lemma isMap_direct : IsMap (direct (X:=X)) := by
  refine .of_continuous (fun _ _ h => directSum_mono h) ?_ directSum_bot directSum_top
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro S T
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← direct_sup, ← direct_inf,
    size_direct, size_direct]


def Blends (F : Score (Subobject (⨁ X))) (f : ∀ k, Score (Subobject (X k))) :=
  ∀ t, F.level t = directSum (fun k => (f k).level t)

lemma Blends.eval {α : Type*} {v : α → Score (Subobject (⨁ X))}
    {w : ∀ k, α → Score (Subobject (X k))}
    (h : ∀ i, Blends (v i) (fun k => w k i)) (e : Term α) :
    Blends (e.eval v) (fun k => e.eval (w k)) := by
  let f (i) : Score (Summands X) := Bundle.sum (fun k => w k i)
  have eq : v = fun i => (f i).map _ isMap_direct :=
    funext fun i => Score.ext fun t => h i t
  intro t
  rw [eq, ← e.map_eval f _ _ direct_inf direct_sup, level_map, direct]
  congr 1
  funext k
  change (Bundle.part k (e.eval f)).level t = _
  rw [Bundle.part_term]
  simp only [f, Bundle.part_sum]

open MeasureTheory in
lemma Blends.trace {F : Score (Subobject (⨁ X))} {f : ∀ k, Score (Subobject (X k))}
    (h : Blends F f) (b : F.Bounded) (bk : ∀ k, (f k).Bounded) :
    F.trace = ∑ k, (f k).trace := by
  rw [trace_layer b.l1]
  simp_rw [trace_layer (bk _).l1]
  rw [← integral_finsetSum _ (fun k _ => (bk k).l1.integrable_layer)]
  congr 1
  funext t
  rw [h, size_directSum, Finset.sum_sub_distrib, size_top, len_biproduct]
  by_cases e : t ≤ 0 <;> simp only [e, ↓reduceIte, size_top, Finset.sum_const_zero]

end


variable {P : Blueprint} {A : Type}

namespace Model
open PCut

def sum (M : ∀ k, Model P A (X k)) : Model P A (⨁ X) :=
  ⟨fun l => directSum (fun k => M k l)⟩

variable (M : ∀ k, Model P A (X k))

lemma sum_val (l) : sum M l = directSum (fun k => M k l) := rfl

lemma sum_rename {A' : Type} (f : A' → A) :
    (sum M).rename f = sum (fun k => (M k).rename f) := rfl

variable {I : Type} [Finite I]

lemma eval_sum (a : Fml (P.Label A) I) :
    a.eval (sum M) = stack (fun k => a.eval (M k)) :=
  eval_directSum ..

variable [Length C]

lemma size_eval_sum (a : Fml (P.Label A) I) :
    size (a.eval (sum M)) = ∑ k, size (a.eval (M k)) := by
  rw [eval_sum, size_stack]

variable {M}

lemma sum_valid (h : ∀ k, (M k).Valid) : (sum M).Valid where
  lengths l := by
    rw [sum_val, size_directSum, len_biproduct, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => (h k).lengths l)
  anti i x _ _ le := directSum_mono (fun k => (h k).anti i x le)
  square f _ _ _ _ sq := by
    unfold Square
    simp only [sum_val, ← directSum_inf, ← directSum_sup]
    exact ⟨congrArg _ (funext fun k => ((h k).square f sq).1),
      congrArg _ (funext fun k => ((h k).square f sq).2)⟩
  spectator l _ _ a d := by
    rw [eval_sum, sum_val, ← stack_copies, ← stack_inf, size_stack, size_stack, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => (h k).spectator l a d)
  free r := Free.biproduct (fun k => (h k).free r)

lemma sum_exchange (h : ∀ k, (M k).Exchange) : (sum M).Exchange := by
  intro I _ a σ
  rw [sum_rename, size_eval_sum, size_eval_sum]
  exact Finset.sum_congr rfl fun k _ => h k a σ

variable [Length.Complete C]

lemma sum_ev (h : ∀ k, (M k).Valid) (e : Term (A × P.F)) :
    Blends (e.eval (sum M).flags) (fun k => e.eval (M k).flags) := by
  apply Blends.eval
  intro i t
  rw [(sum_valid h).hasFlags.level, sum_val]
  exact congrArg _ (funext fun k => ((h k).hasFlags.level i t).symm)

lemma sum_trace (h : ∀ k, (M k).Valid) (e : Term (A × P.F)) :
    (e.eval (sum M).flags).trace = ∑ k, (e.eval (M k).flags).trace :=
  (sum_ev h e).trace (e.bounded_eval (sum_valid h).hasFlags.bounded)
    (fun k => e.bounded_eval (h k).hasFlags.bounded)

lemma sum_legal (h : ∀ k, (M k).Legal) : (sum M).Legal := by
  have hv := fun k => (h k).toValid
  refine ⟨sum_valid hv, EntropyLaw.of_terms ?_⟩

  have eq (B : Finset (Term (A × P.F))) :
      B.inf (fun e => (e.eval (sum M).flags).level 0) =
      directSum (fun k => B.inf fun e => (e.eval (M k).flags).level 0) := by
    classical
    induction B using Finset.induction with
    | empty => simpa only [Finset.inf_empty] using (directSum_top (X:=X)).symm
    | insert e B _ ih =>
      simp only [Finset.inf_insert]
      rw [sum_ev hv e 0, ih, ← directSum_inf]
  simp_rw [eq, size_directSum]
  exact EntropyIneq.sum (fun k => (h k).entropy.terms)

lemma sum_balanced (h : ∀ k, (M k).Balanced) : (sum M).Balanced :=
  ⟨sum_legal (fun k => (h k).toLegal),sum_exchange (fun k => (h k).exchange)⟩


end Model

lemma balanced_finite {P : Blueprint.{0}} (h : FiniteModels P) (n : ℕ) (hn : 3 ≤ n) :
    ∃ m : Pack.{0} P (Fin n), m.M.Balanced ∧ 0 < len m.X := by
  obtain ⟨m,hm,pos⟩ := h n hn
  refine ⟨⟨m.C, _, Model.sum (fun σ : Equiv.Perm (Fin n) => m.M.rename σ)⟩,
    ⟨Model.sum_legal (fun σ => hm.rename σ.injective), ?_⟩, ?_⟩
  · intro I _ a τ
    dsimp only
    rw [Model.sum_rename, Model.size_eval_sum, Model.size_eval_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => ?_)
    have eq : ((m.M.rename σ).rename τ).val = (m.M.rename (σ * τ)).val :=
      funext fun l => congrArg _ (Lab.rename_rename ..)
    rw [eq]; rfl
  · dsimp only
    rw [len_biproduct]
    exact Finset.sum_pos (fun _ _ => pos) Finset.univ_nonempty

open PCut

variable {Y : C}

structure Test (P : Blueprint) where
  I : Type
  [fin : Finite I]
  a : Fml (P.Label ℕ) I

attribute [instance] Test.fin

abbrev Test.Kernel {P : Blueprint.{0}} (i : Test P) := i.a.Kernel

def Represents [Length C] (M : Model P ℕ Y) (x : Test P → ℝ) :=
  ∀ i, size (i.a.eval M) = len Y * x i

def tables (P : Blueprint.{0}) : Set (Test P → ℝ) :=
  {x | ∃ m : Pack.{1} P ℕ, m.M.Balanced ∧ 0 < len m.X ∧ Represents m.M x}


lemma len_power [Length C] (Y : C) (I : Type) [Finite I] :
    len (Power Y I) = Nat.card I * len Y := by
  let := Fintype.ofFinite I
  simp [Power, len_biproduct, Nat.card_eq_fintype_card]

lemma exists_represents [Length C] (M : Model P ℕ Y) (h : 0 < len Y) :
    ∃ x, Represents M x :=
  ⟨fun i => size (i.a.eval M) / len Y,
    fun _ => (mul_div_cancel₀ _ h.ne').symm⟩

lemma represents_zero [Length C] (M : Model P ℕ Y) (h : len Y = 0) (x) :
    Represents M x := by
  intro i
  have hi := size_le_len (i.a.eval M)
  rw [len_power, h, mul_zero] at hi
  rw [hi.antisymm (size_nonneg _), h, zero_mul]

lemma represents_via_kernel {P : Blueprint.{0}} {x : Test P → ℝ}
    (hx : x ∈ tables P) {D : Type 1} [Category.{1} D] [Abelian D] [Length D]
    {V : D} {M : Model P ℕ V}
    (h : ∀ i : Test P, i.Kernel → size (i.a.eval M) = len V * x i) :
    Represents M x := by
  obtain ⟨m,_,pos,r⟩ := hx
  intro i
  obtain ⟨J,_,k,l,hk,hl,d⟩ := i.a.difference
  have eq : x i = x ⟨_,k⟩ - x ⟨_,l⟩ := by
    apply mul_left_cancel₀ pos.ne'
    rw [mul_sub, ← r, ← r, ← r]
    exact d _
  rw [eq,mul_sub,← h _ hk,← h _ hl]
  exact d _

structure Optimal {P : Blueprint.{0}} (x : Test P → ℝ) : Prop where
  mem : x ∈ tables P
  best : LexMax Test.Kernel (tables P) x

namespace Optimal

variable {P : Blueprint.{0}} {x : Test P → ℝ}

lemma side (opt : Optimal x) (m : Pack.{1} P ℕ) (b : m.M.Balanced) :
    ∃ y ∈ tables P, Represents m.M y ∧ (len m.X = 0 → y = x) := by
  rcases (len_nonneg m.X).eq_or_lt with h|h
  · exact ⟨x,opt.mem,represents_zero m.M h.symm _,fun _ => rfl⟩
  · obtain ⟨y,hy⟩ := exists_represents m.M h
    exact ⟨y,⟨m,b,h,hy⟩,hy,fun e => (h.ne' e).elim⟩

end Optimal

namespace Represents

variable [Length C] {x : Test P → ℝ}

lemma sum {M : ∀ k, Model P ℕ (X k)} (h : ∀ k, Represents (M k) x) :
    Represents (Model.sum M) x := by
  intro i
  rw [Model.size_eval_sum, len_biproduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => h k i

lemma rename {M : Model P ℕ Y} (h : Represents M x) (e : M.Exchange)
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    Represents (M.rename f) x := by
  have em : (M.rename id).val = M.val :=
    funext fun l => congrArg _ (congrFun Lab.rename_id l)
  intro i
  rw [e.size_rename i.a f id hf.injOn (Set.injOn_id _), em, h]

end Represents

/-- Optimization stage output. -/
structure Master (P : Blueprint.{0}) where
  m : Pack.{1} P ℕ
  balanced : m.M.Balanced
  one : len m.X = 1
  x : Test P → ℝ
  rep : Represents m.M x
  opt : Optimal x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
