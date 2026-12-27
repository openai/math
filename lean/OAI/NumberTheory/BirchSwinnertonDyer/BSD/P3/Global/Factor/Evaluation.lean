module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Filtration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Stem

/-!
# The evaluation period of a factorization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}
variable {S : Series σ} {a b : Block I} {t : Stats C}
variable {ι : Type} [Fintype ι]
variable {m i j k : ℤ}

namespace Factor

open Matrix
variable {κ μ : Type} [Fintype κ] [Fintype μ]
variable (W : RObj R C)

lemma pr_pow (A : Act σ X) (r : R) (x : El (arr X ι)) (i : ι) :
    pr i (ap ((A.pow ι) r) x) = ap (A r) (pr i x) := pr_amap ..

lemma pr_d (A : Act σ X) (i j) (x : El (S.term b X i)) (t) :
    pr t (ap (S.d b A i j) x) = ∑ l, ap (A (S.md b i j t l)) (pr l x) :=
  pr_matrix _ x t

def eval (F : Matrix ι κ R) : arr W.X κ ⟶ arr W.X ι :=
  biproduct.matrix fun k i => W.act (F i k)

lemma pr_eval (F : Matrix ι κ R) (x : El (arr W.X κ)) (i) :
    pr i (ap (eval W F) x) = ∑ k, ap (W.act (F i k)) (pr k x) :=
  pr_matrix _ x i

lemma eval_mul (F : Matrix ι κ R) (G : Matrix κ μ R) (x : El (arr W.X μ)) :
    ap (eval W (F * G)) x = ap (eval W F) (ap (eval W G) x) := by
  refine pr_ext fun i => ?_
  simp only [pr_eval, Matrix.mul_apply, RObj.act_sum, RObj.act_mul, ap_sum, ap_comp, map_sum]
  exact Finset.sum_comm

/-- Transfer along a rectangle. -/
def run (F : Matrix ι κ R) : El (arr W.X ι) →+ El (arr W.X κ) :=
  (ap (eval W Fᵀ)).toAddMonoidHom

lemma pr_run (F : Matrix ι κ R) (x : El (arr W.X ι)) (k) :
    pr k (run W F x) = ∑ i, ap (W.act (F i k)) (pr i x) :=
  pr_eval W _ x k

lemma run_add (F G : Matrix ι κ R) (x : El (arr W.X ι)) :
    run W (F+G) x = run W F x + run W G x := by
  refine pr_ext fun k => ?_
  simp [pr_run, Finset.sum_add_distrib]

lemma run_pre (F : Matrix ι κ R) (G : Matrix ι μ R) (x : El (arr W.X μ)) :
    run W (pre G F) x = run W F (ap (eval W G) x) :=
  eval_mul W Fᵀ G x

lemma run_post (F : Matrix ι κ R) (G : Matrix μ κ R) (x : El (arr W.X ι)) :
    run W (post G F) x = ap (eval W G) (run W F x) :=
  eval_mul W G Fᵀ x

def pair (F : Matrix ι κ R) : arr (arr W.X ι) κ ⟶ W.X :=
  ∑ k, ∑ i, biproduct.π _ k ≫ biproduct.π _ i ≫ W.act (F i k)

lemma ap_pair (F : Matrix ι κ R) (x : El (arr (arr W.X ι) κ)) :
    ap (pair W F) x = ∑ k, ∑ i, ap (W.act (F i k)) (pr i (pr k x)) := by
  simp only [pair, ap_sum, ap_comp]
  rfl

lemma pair_pre (F : Matrix ι κ R) (G : Matrix ι μ R) (x : El (arr (arr W.X μ) κ)) :
    ap (pair W (pre G F)) x = ap (pair W F) (ap (amap κ (eval W G)) x) := by
  simp only [ap_pair, pre_apply, RObj.act_sum, RObj.act_mul, ap_sum, ap_comp,
    pr_amap, pr_eval, map_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma pair_mul (F : Matrix ι κ R) (G : Matrix κ μ R)
    (x : El (arr (arr W.X ι) μ)) (y : El (arr (arr W.X ι) κ))
    (h : ∀ k i, pr i (pr k y) = ∑ m, ap (W.act (G k m)) (pr i (pr m x))) :
    ap (pair W (F * G)) x = ap (pair W F) y := by
  simp only [ap_pair, Matrix.mul_apply, RObj.act_sum, RObj.act_mul, ap_sum, ap_comp,
    h, map_sum]
  -- m i k = k i m
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma run_mul (F : Matrix ι κ R) (G : Matrix κ μ R) (x : El (arr W.X ι)) (l)
    (y : El (arr (arr W.X ι) κ)) (h : ∀ k i, pr i (pr k y) = ap (W.act (G k l)) (pr i x)) :
    pr l (run W (F * G) x) = ap (pair W F) y := by
  simp only [pr_run, Matrix.mul_apply, RObj.act_sum, RObj.act_mul, ap_sum, ap_comp,
    ap_pair, h]
  exact Finset.sum_comm

lemma eqv_pair {F : Matrix ι κ R} {s t : Set I} (hs : s.Countable)
    (hd : Disjoint s t) (h : Supp σ s F) :
    (((Act.full σ W).pow ι).pow κ).Eqv (Act.full σ W) t (pair W F) := by
  refine eqv_sum _ _ fun k => eqv_sum _ _ fun i => ?_
  exact (Act.align_pow _ _ _ |>.π k).comp ((Act.align_pow _ _ _ |>.π i).comp
    ((Act.valid_full _ _ _).scalar hs hd (h i k)))

variable {p : Set I}
local notation "A₀" => Act.full σ W
local notation "V" => S.term a W.X
local notation "α" => S.step a A₀
local notation "∂" => S.d a A₀

namespace Frame

variable {T : S.Move a b} (F : Frame m p T)

def dop : Mat.of F.L ⟶ (Mat.of F.L : Mat (σ.R p)) :=
  ⟨Matrix.of fun l t => ⟨_, F.suppD l t⟩⟩

lemma dop_dop : F.dop ≫ F.dop = 0 := by
  apply Mat.hom_ext
  rw [Mat.comp_mat, Mat.zero_mat]
  ext i j
  simpa [dop, Matrix.mul_apply] using congrArg (fun D => D i j) F.sq

def op (A : Act σ X) : arr X F.L ⟶ arr X F.L := A.eval F.dop

lemma pr_op (A : Act σ X) (x : El (arr X F.L)) (l) :
    pr l (ap (F.op A) x) = ∑ t, ap (A (F.D l t)) (pr t x) :=
  pr_matrix _ x l

def E (i) : arr (V i) F.L ⟶ W.X := pair W (F.e i)

lemma pair_chain (hi : i+1=j) (x : El (arr (V i) F.L)) :
    ap (F.E W j) (ap (amap _ (∂ i j)) x) =
      ap (F.E W i) (ap (F.op (α i)) x) := by
  refine (pair_pre W (F.e j) (S.md a i j) x).symm.trans ?_
  rw [F.evaluation i j hi]
  refine pair_mul (ι := S.index a i) W _ _ _ _ fun l t => ?_
  rw [pr_op, map_sum]
  exact Finset.sum_congr rfl fun _ _ => pr_pow A₀ ..

include F in
lemma vertical (i j) : (α i).Eqv (α j) (p ∪ b.s) (∂ i j) :=
  S.eqv_d (Act.valid_full ..) F.disj i j

/-- D along the finite shape and d along the source complex. -/
@[instance_reducible] def reel : Reel σ C b m where
  X i := arr (V i) F.L
  A i := (α i).pow _
  valid i := (S.valid_step (Act.valid_full ..) a i).pow _
  d i j := amap _ (∂ i j)
  D i := F.op (α i)
  dv i j := ((F.vertical W i j).mono Set.subset_union_right).pow _
  Dv i := (S.valid_step (Act.valid_full ..) a i).eval
    F.countable F.past F.dop
  dd i j k x := pr_ext fun _ => by
    rw [pr_amap, pr_amap, square (Act.valid_full ..), map_zero]
  DD i x := by
    have h := S.valid_step (Act.valid_full σ W p) a i
    rw [Frame.op, ← ap_comp, ← h.eval_comp, F.dop_dop, h.eval_zero, ap_zero]
  dD i j x := by
    rw [← ap_comp, ← ap_comp]
    exact ap_congr (((F.vertical W i j).mono Set.subset_union_left).natural
      F.dop) _
  low h x := pr_ext fun _ => by rw [map_zero]; exact low (lt_of_lt_of_le h (F.positive _)) _
  pos := F.pos

local notation "G" => F.reel W
local notation "P" => Reel.period G
abbrev ev := (G).pair (F.E W)

lemma evv : (P).A.Eqv A₀ b.s (F.ev W) :=
  (G).pairv _ fun i =>
    eqv_pair W (a.countable.union F.countable)
      (Disjoint.union_left (F.disj.mono_right Set.subset_union_right) F.past)
      (F.suppE i)

lemma boundary (z) : ap (F.ev W) (ap (P).q z) = 0 :=
  (G).pair_q _ (fun _ _ h x => F.pair_chain W h x) z

lemma into_array {T : Subobject X} {f : Y ⟶ arr X ι}
    (h : ∀ y l, pr l (ap f y) ∈ T) :
    ∃ p, p ≫ amap _ T.arrow = f := by
  choose p hp using fun l => through_image T (f ≫ biproduct.π _ l) (by
    intro y; rw [ap_comp]; exact h _ _)
  refine ⟨biproduct.lift p, biproduct.hom_ext _ _ fun l => ?_⟩
  change (_ ≫ biproduct.map (fun _ => T.arrow)) ≫ _ = _
  rw [Category.assoc, biproduct.map_π, biproduct.lift_π_assoc, hp]

lemma fine [Uncountable I] [S.Bond C] {μ : Mass C} (ex : S.Exact μ (S.co a A₀ i)) :
    (G).Fine S μ i := by
  intro Y B f hf cyc
  let u := S.inv_cyc₀ (Act.valid_full σ W a.s) i
  let d := S.inv_bd₀ (Act.valid_full σ W a.s) i
  obtain ⟨q,rfl⟩ := into_array (T := S.cyc a A₀ i) (f := f) (by
    intro y l
    have e := cyc y
    change ap (amap _ _) _ = _ at e
    exact (mem_kernelSubobject ..).mpr (by erw [← pr_amap, e, map_zero]))
  refine ⟨_,_,_, ((u.arrow.pow _).cancel_right hf).comp ((d.gradeπ u).pow _),
    ex.pow _, fun y hy => ?_⟩
  rw [ap_comp] at hy ⊢
  refine turn _ (fun l => (mem_imageSubobject ..).mp ?_)
  erw [pr_amap]
  exact (grade_zero (S.bd a A₀ i) (S.cyc a A₀ i) _).mp (by erw [← pr_amap, hy, map_zero])

end Frame

end Factor

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
