module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Ch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CupWeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Rail

/-!
# Reading off M values, degrees, and edges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter _root_.Topology Topology

namespace Waterline
open M

variable {X Y Z : QP ℚ} {d w i : ℤ}

def part (w : ℤ) : VB.K X d →ₗ[ℚ] M (Dia.of X) point :=
  wtL w ∘ₗ VB.ch

theorem part_eq (w : ℤ) (z : VB.K X d) : part w z = (VB.ch z).wt w := rfl

theorem pure_part (w : ℤ) (z : VB.K X d) :
    (part w z).Pure (2*w-d) w := (VB.ch_kDeg z).wt_pure w

theorem part_pull (u : X ⟶ Y) (w) (z : VB.K Y d) :
    part w (VB.K.pull u z) = M.of u ≫ᵐ part w z := by
  rw [part_eq,VB.ch_pull, (pure_of u).weight.wt_comp₀,part_eq]

def value : VB.K X d →ₗ[ℚ] X.BQ := evalL _ ∘ₗ VB.ch

theorem val_eq (z : VB.K X d) : value z = (VB.ch z).eval := rfl

theorem eval_part (w : ℤ) (z : VB.K X d) :
    (part w z).eval = X.BQ.part (2*w-d) (value z) := (VB.ch_kDeg z).eval_wt w

theorem value_pull (u : X ⟶ Y) (z : VB.K Y d) :
    value (VB.K.pull u z) = u.BQ (value z) := by
  rw [val_eq,VB.ch_pull,eval_comp,pull_of,val_eq]

theorem value_mul {e k : ℤ} (h : d+e=k) (x : VB.K X d) (y) :
    value (VB.K.mul h x y) = X.bqCup (value x) (value y) := by
  rw [val_eq,VB.ch_mul,eval_cup,val_eq,val_eq]

/-- Only small weights possible. -/
theorem band (dim : X.BQ.LE i) (z : VB.K X d)
    (h : part w z ≠ 0) : 0 ≤ 2*w-d ∧ 2*w-d ≤ i+1 :=
  ⟨le_of_not_gt fun k => h ((pure_part w z).co.zero_of_neg k),
    le_of_not_gt fun k => h ((pure_part w z).co.zero_of_pos dim k)⟩

theorem gm (dim : X.BQ.LE 1) (z : VB.K X 1) :
    VB.ch z = part 1 z := by
  rw [←(VB.ch z).sum_wt {1}]
  · rw [Finset.sum_singleton]; rfl
  · intro j ne
    have := band (w := j) dim z ne
    rw [Finset.mem_singleton]; omega

/-- Assign an edge of the indicated degree throughout K. -/
def Thin (X : QP ℚ) (d w : ℤ) : Prop :=
  X.BQ.LE (2*w-d-1)

lemma thin_of (dim : X.BQ.LE i) (h : i = 2*w-d-1) : Thin X d w := by subst i; exact dim

abbrev Hull (X : QP ℚ) (w : ℤ) := (Dia.of X).cordQ.twist w
abbrev Hold (A : Cord meshQ) := (Cord.unit meshQ).Ext A

variable {A B : Cord meshQ}

lemma ghost (thin : Thin X d w) (z : VB.K X d) :
    (part w z).Ghost :=
  (pure_part w z).ghost (thin (by omega))

lemma over (thin : Thin X d w) (z : VB.K X d)
    {w' : ℤ} (high : w < w') : part w' z = 0 :=
  (pure_part w' z).co.zero_of_pos thin (by omega)

def rail (w : ℤ) : VB.K X d →ₗ[ℚ] Hold (Hull X w) :=
  railL _ w ∘ₗ part w

theorem rail_eq (z : VB.K X d) :
    rail w z = (part w z).rail w := rfl

theorem rail_pull (thin : Thin Y d w) (u : X ⟶ Y) (z : VB.K Y d) :
    rail w (VB.K.pull u z) =
      ((Dia.ofHom u).cordBQL.twist w).push (rail w z) := by
  rw [rail_eq,rail_eq,part_pull]
  exact (pure_part w z).rail_m (ghost thin z) _

theorem rail_part (thin : Thin X d w) (z : VB.K X d) (h : i = 2*w-d-1) :
    (((Dia.of X).partQ i).twist w).push (rail w z) = rail w z := by
  have e := (pure_part w z).incl_spark (ghost thin z) i h.symm
  rw [spark_eq,Cord.Hom.push_push] at e
  exact e

theorem rail_congr (thin : Thin X d w) (z : VB.K X d)
    {f g} (hf : (Hull X w).Hom A f) (hg : (Hull X w).Hom A g)
    (h : ∀ (y : X.BQ), X.BQ.Deg (2*w-d-1) y → f () y = g () y) :
    hf.push (rail w z) = hg.push (rail w z) := by
  rw [←rail_part thin z rfl, Cord.Hom.push_push,Cord.Hom.push_push]
  refine LinearMap.congr_fun (Cord.Hom.push_congr _ _ (fun _ => LinearMap.ext fun y => ?_)) _
  exact h _ (X.BQ.deg_part _ y)

def out (d : ℤ) {f} (hf : (Hull X w).Hom A f) : VB.K X d →ₗ[ℚ] Hold A :=
  hf.push ∘ₗ rail w

theorem out_eq {f} (hf : (Hull X w).Hom A f) (z : VB.K X d) :
    out d hf z = hf.push (rail w z) := rfl

theorem invariant (thin : Thin X d w) {f} (hf : (Hull X w).Hom A f)
    (j : X ⟶ X)
    (hinv : ∀ y, X.BQ.Deg (2*w-d-1) y → f () (j.BQ y) = f () y)
    (z : VB.K X d) :
    out d hf (VB.K.pull j z) = out d hf z := by
  rw [out_eq,out_eq,rail_pull thin j,Cord.Hom.push_push]
  exact rail_congr thin z _ _ hinv

/-- Testing K-transfer via finite pulls. We can compare extension edges on
a tester where they become sums; no degree bound needed on that tester. -/
theorem transfer_test (tx : Thin X d w) (ty : Thin Y d w)
    {f g k} (hf : (Hull X w).Hom A f) (hg : (Hull Y w).Hom A g)
    (hk : A.Hom (Hull Z w) k)
    (inj : Function.Injective (fun a : Hold A => hk.push a))
    {I : Type} [Fintype I]
    (x : VB.K X d) (y : VB.K Y d) (u : I → (Z ⟶ X)) (v : Z ⟶ Y)
    (hx : ∀ z, X.BQ.Deg (2*w-d-1) z → k () (f () z) = ∑ i, (u i).BQ z)
    (hy : ∀ z, Y.BQ.Deg (2*w-d-1) z → k () (g () z) = v.BQ z)
    (k_eq : VB.K.pull v y = ∑ i, VB.K.pull (u i) x) :
    out d hf x = out d hg y := by
  apply inj
  dsimp only
  rw [out_eq,out_eq,Cord.Hom.push_push,Cord.Hom.push_push,
    rail_congr ty y (hk.comp hg) ((Dia.ofHom v).cordBQL.twist w) hy,
    ←rail_pull ty, k_eq, map_sum]
  simp_rw [rail_pull tx]
  rw [←Cord.Hom.push_sum_apply]
  refine rail_congr tx x _ _ (fun z hz => ?_)
  erw [LinearMap.sum_apply]
  exact hx z hz

/-! ### Projective step -/

variable {w' : ℤ}

/-- Precomposition operator: pull and multiply on the left. -/
def op (q : X ⟶ Y) (u : VB.K X 0) : M (Dia.of X) (Dia.of Y) :=
  (part 1 u).mult ≫ᵐ M.of q

theorem pure_op (q : X ⟶ Y) (u : VB.K X 0) :
    (op q u).Pure 2 1 :=
  (pure_part 1 u).mult.comp (M.pure_of q)

theorem part_step (q : X ⟶ Y) (ℓ : X ⟶ Z) (u : VB.K Z 0) (y : VB.K Y d)
    (ty : Thin Y d w) (low : Z.BQ.LE 2) (hw : 1+w=w') :
    part w' (VB.K.mul (zero_add d) (VB.K.pull ℓ u) (VB.K.pull q y)) =
      op q (VB.K.pull ℓ u) ≫ᵐ part w y := by
  rw [part_eq,VB.ch_mul,M.wt_cup _ _ {0,1}]
  · rw [Finset.sum_insert (by simp),Finset.sum_singleton,sub_zero,
      show w'-1=w by omega,
      ←part_eq w',←part_eq w,part_pull,part_pull,
      over ty y (w' := w') (by omega), comp_zero,cup_zero,zero_add, op, assoc]
    rfl
  intro b ne
  rw [←part_eq,part_pull] at ne
  have : part b u ≠ 0 := fun h => ne (by rw [h,comp_zero])
  have := band low u this
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem out_over (q : X ⟶ Y) (ty : Thin Y d w)
    {f} (hf : (Hull X w').Hom A f) (high : w < w') (y : VB.K Y d) :
    out d hf (VB.K.pull q y) = 0 := by
  rw [out_eq,rail_eq,part_pull,over ty y high,comp_zero,rail_zero,map_zero]

theorem out_step (q : X ⟶ Y) (ℓ : X ⟶ Z) (ty : Thin Y d w)
    (low : Z.BQ.LE 2) (hw : 1+w=w')
    {f g} (hf : (Hull X w').Hom A f) (hg : (Hull Y w).Hom A g)
    (u : VB.K Z 0) (r : ℚ)
    (dis : ∀ b, Y.BQ.Deg (2*w-d-1) b →
      f () (X.bqCup (ℓ.BQ (part 1 u).eval) (q.BQ b)) = r • g () b)
    (y : VB.K Y d) :
    out d hf (VB.K.mul (zero_add d) (VB.K.pull ℓ u) (VB.K.pull q y)) =
      r • out d hg y := by
  rw [out_eq,out_eq,rail_eq,part_step q ℓ u y ty low hw,
    (pure_op _ _).rail_right (pure_part w y) (ghost ty y) w' hw,
    tw_even _ (by decide), ←rail_eq,
    Cord.Hom.push_push, ←Cord.Hom.push_smul]
  refine rail_congr ty y _ _ (fun b hb => ?_)
  erw [LinearMap.comp_apply,op,part_pull,pull_comp,pull_of,pull_mult,eval_comp,pull_of]
  exact dis b hb

/-! ### Landing slant classes -/

theorem slant (u : Dia.of X ⟶ᵈ Dia.of Y) (hu : u.BQ = 0)
    {I : Type} [Fintype I] (a : I → ℤ) (v : I → (X ⟶ Y))
    (eqn : u = ∑ i, a i • Dia.ofHom (v i))
    (z : VB.K Y d)
    (c : Y.BQ) (deg : Y.BQ.Deg (2*w-d) c)
    (ha : (Cord.unit meshQ).HomQ (Hull Y w) (LinearMap.toSpanSingleton _ _ c))
    {f} (hf : (Hull X w).Hom A f) (hc : value z = c) :
    out d hf (∑ i, a i • VB.K.pull (v i) z) =
      hf.push (ha.pull ((u.coneSeq hu).twist w).cls) := by
  have h : part w (∑ i, a i • VB.K.pull (v i) z) = u.m ≫ᵐ part w z := by
    simp only [eqn,map_sum,map_zsmul,part_pull,Dia.Hom.m_sum,sum_comp,
      Dia.Hom.m_zsmul,zsmul_comp]
    rfl
  rw [out_eq, rail_eq,h,(pure_part w z).rail_after_cone u hu]
  congr 1
  refine LinearMap.congr_fun (Cord.Hom.pull_congr _ _ (fun _ => ?_)) _
  subst c
  exact congrArg _ ((eval_part w z).trans deg.eq)

end Waterline


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
