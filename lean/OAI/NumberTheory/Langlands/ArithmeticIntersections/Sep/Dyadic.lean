module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Layout

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CardProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Displays
public import OAI.NumberTheory.Langlands.PolarBasic

/-!
# Dyadic shuffle powers are copies
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}



namespace Tri

variable {R T C R' T' C' L : Type}

/-- Block copies, presented by row and column permutations and
per-copy tape permutations. -/
structure Replica (X : Tri F R T C) (Y : Tri F R' T' C')
    (r : L × R ≃ R') (t : L → T ≃ T') (c : L × C ≃ C') : Prop where
  mat (a i j b k) :
    Y.mat (r (a,i), t a j) (c (b,k)) = if a = b then X.mat (i,j) k else 0
  score (b k) : Y.score (c (b,k)) = X.score k

namespace Replica

variable {X : Tri F R T C} {Y : Tri F R' T' C'}
  {r : L × R ≃ R'} {t : L → T ≃ T'} {c : L × C ≃ C'}

lemma bump (h : X.Replica Y r t c) {f g} (hg : ∀ a k, g (c (a,k)) = f k) :
    (X.bump f).Replica (Y.bump g) r t c :=
  ⟨h.mat, fun a k => congrArg₂ (· + ·) (h.score a k) (hg a k)⟩
lemma cat {D D' : Type} {X' : Tri F R T D} {Y' : Tri F R' T' D'} {c'}
    (h : X.Replica Y r t c) (k : X'.Replica Y' r t c') :
    (X.cat X').Replica (Y.cat Y') r t
      ((Equiv.prodSumDistrib ..).trans (c.sumCongr c')) := by
  constructor
  · rintro a i j b (l|l)
    · exact h.mat ..
    · exact k.mat ..
  · rintro b (l|l)
    · exact h.score ..
    · exact k.score ..

lemma bound [Fintype L] [Nonempty L]
    [Fintype R] [Fintype T] [Fintype C] [Fintype R'] [Fintype T'] [Fintype C']
    {site : Type} {u : RawX F site} {τ} (law : u.Law τ) (h : X.Replica Y r t c) (hx : X.Sound)
    {A : Tensor.Format site T} {D : Tensor.Format site T'}
    (fit : ∀ i, FitTape A D (t i)) :
    u.val A X ≤ u.val D Y := by
  have d : (X.copies t).Displays Y r (.refl _) c := by
    refine ⟨?_, fun j => h.score ..⟩
    rintro ⟨a,i⟩ j ⟨b,l⟩
    obtain ⟨j,rfl⟩ := (t a).surjective j
    simp [h.mat,Tri.copies]
  rw [d.eq,law.reindex D (hx.copies t) _ _ _ _ (.refl _)]
  exact law.copies A hx t D fit

end Replica
end Tri

namespace Assay.Page

/-- Dyadic shuffle power. -/
@[instance_reducible]
def sq (x : s.Page p A) : ∀ k : ℕ, s.Page p (A.sq k)
  | 0 => x
  | k+1 => (x.sq k).mul (x.sq k)

/-- Add a column observable across shuffle powers. -/
def tally (x : s.Page p A) {K} (f : x.Col K → ℝ) :
    ∀ k, (x.sq k).Col K → ℝ
  | 0 => f
  | k+1 => fun i => x.tally f k i.2.1 + x.tally f k i.2.2

lemma sq_zero (x : s.Page p A) : x.sq 0 = x := rfl

lemma sq_succ (x : s.Page p A) (k) :
    x.sq (k+1) = (x.sq k).mul (x.sq k) := rfl

lemma charts_sq (x : s.Page p A) (k) :
    (s.charts p).sq x k = x.sq k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Charts.sq,ih]
    rfl

namespace Half

abbrev N (k : ℕ) := Fin (2^k)

local instance : Unique (N 0) := inferInstanceAs (Unique (Fin 1))

def both (k : ℕ) : N k ⊕ N k ≃ N (k+1) :=
  Fintype.equivOfCardEq (by simp [N,pow_succ,mul_two])

lemma sum_both {k} (g : N (k+1) → ℝ) :
    ∑ i, g i = (∑ i, g (both k (.inl i))) + ∑ i, g (both k (.inr i)) := by
  rw [← (both k).sum_comp, Fintype.sum_sum_type]

def cut (k) (R : Type) :
    (N (k+1) → R) ≃ (N k → R) × (N k → R) :=
  ((both k).symm.arrowCongr (.refl R)).trans (.sumArrowEquivProdArrow ..)

lemma cut_fit (k : ℕ) {site T : Type} (D : Tensor.Format site T) :
    FitTape (.pi fun _ => D) (.prod (.pi fun _ => D) (.pi fun _ => D)) (cut k T) := by
  intro x i j
  simp only [Tensor.Format.prod_eqAt,Tensor.Format.pi_eqAt]
  rw [← (both k).forall_congr_right, Sum.forall]
  rfl

lemma twin {R T C : Type} (X : Tri F R T C) (k) :
    (X.pow (N (k+1))).Displays ((X.pow (N k)).prod (X.pow (N k)))
      (cut k R) (cut k T) (cut k C) := by
  constructor
  · intro i j l
    change _ = ∏ a, X.mat (i a,j a) (l a)
    rw [← (both k).prod_comp, Fintype.prod_sum_type]
    rfl
  · intro i; exact (sum_both (fun a => X.score (i a))).symm

def apportion {R R' L : Type} {k} (r : L × (N k → R) ≃ R') (M : Type) :
    (M × L × L) × (N (k+1) → R) ≃ M × R' × R' :=
  ((Equiv.refl _).prodCongr (cut k R)).trans <|
  (Equiv.prodAssoc ..).trans <|
  (Equiv.refl _).prodCongr ((Equiv.prodProdProdComm ..).trans (r.prodCongr r))

lemma replica {site : Type} (l : Layout site p) (A : Row s.C) (K : ℕ+) (k : ℕ) :
    ∃ (L : Type) (_ : Fintype L) (_ : Nonempty L)
      (r : L × (N k → s.I A.obj K) ≃ s.I (A.sq k).obj K)
      (t : L → (N k → s.Tape p A.grade) ≃ s.Tape p (A.sq k).grade),
      (∀ i, FitTape (.pi fun _ => l.fmt s A.grade) (l.fmt s (A.sq k).grade) (t i)) ∧
      ∀ x : s.Page p A, ∃ c,
        ((x.tri K).pow (N k)).Replica ((x.sq k).tri K) r t c ∧
        ∀ f i l, x.tally f k (c (i,l)) = ∑ j, f (l j) := by
  induction k with
  | zero =>
    let e (R : Type) : Unit × (N 0 → R) ≃ R :=
      (Equiv.punitProd _).trans (.funUnique ..)
    refine ⟨Unit,inferInstance,inferInstance,e _,fun _ => .funUnique ..,?_,fun x =>
      ⟨e _, ⟨?_,?_⟩, ?_⟩⟩
    · intro _ x i j
      simp [Row.sq]
      exact ⟨fun h t => Unique.eq_default t ▸ h,fun h => h default⟩
    all_goals (simp [Tri.pow]; intros; rfl)
  | succ k ih =>
    obtain ⟨L,_,_,r,t,f,h⟩ := ih
    let M := s.Mix (A.sq k).grade (A.sq k).grade
    refine ⟨M × L × L,inferInstance,inferInstance,
      (apportion r M).trans (s.mulI ..),
      fun m => (cut k _).trans <|
        ((t m.2.1).prodCongr (t m.2.2)).trans (s.mulTape p m.1),
      fun _ => (cut_fit _ _).trans (((f _).prod (f _)).trans (l.mul s _)),fun x => ?_⟩
    obtain ⟨c,hc,q⟩ := h x
    refine ⟨apportion c M,⟨?_,?_⟩,?_⟩
    · rintro ⟨m,a,b⟩ i j ⟨n,d,e⟩ l
      rw [← (twin (x.tri K) k).mat]
      let u := cut k _ i
      let v := cut k _ j
      let w := cut k _ l
      let y := x.sq k
      refine (mat_mul_apply y y K m (r (a,u.1),t a v.1) (r (b,u.2),t b v.2)
        n (c (d,w.1)) (c (e,w.2))).trans ?_
      simp [y,mat,hc.mat,ite_and]
      split_ifs <;> rfl
    · rintro ⟨m,a,b⟩ l
      rw [← (twin (x.tri K) k).score]
      exact congrArg₂ (· + ·) (hc.score a (cut k _ l).1) (hc.score b (cut k _ l).2)
    · rintro f ⟨m,a,b⟩ l
      rw [sum_both]
      exact congrArg₂ (· + ·) (q f a (cut k _ l).1) (q f b (cut k _ l).2)

end Half
end Assay.Page
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
