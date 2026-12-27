module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Foundry

/-!
# Power trick for the Arch price

A gadget polynomial has half-degree i on a term, emitting hot
degree 2i. We allow many terms; Frobenius cost uses all of them,
but the ordinary Arch sum overhead counts only distinct degrees
(and slice degrees). Double repeatedly to remove this overhead.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open H Flat Real
open scoped Kronecker _root_.Matrix

namespace Gadget
abbrev swap {X Y A B : Type} := Equiv.prodProdProdComm X Y A B

def doubled {K U V X Y : Type} [CommSemiring K]
    (A B : Matrix (U × V) (X × Y) K) : Matrix ((U × U) × V × V) ((X × X) × Y × Y) K :=
  (A ⊗ₖ B).submatrix swap swap

end Gadget

@[instance_reducible] def Frame.double (f : Frame) : Frame where
  X := f.X × f.X
  O := f.O × f.O
  I := f.I × f.I

structure Gadget (W : Foundry) where
  f : Frame
  s : f.Spark
  J : Type
  [terms : Fintype J]
  [nonempty : Nonempty J]
  i : J → ℕ
  le (j) : i j ≤ s.F.n
  Y : J → f.mat ℚ
  emit (j) : s.Emits (Y j) (2*i j)
  D : Matrix f.outs f.outs ℚ
  ω : ℝ
  cheap (j) : fro (D*Y j) ≤ exp (ω + W.t*i j)

attribute [instance] Gadget.terms Gadget.nonempty

namespace Gadget

variable {W : Foundry} {f : Frame} (g : Gadget W)

def value : g.f.mat ℂ := ∑ j, shade (g.D*g.Y j) W.t (g.i j)
def price := W.P ((W.hub g.f).tensor (Function.uncurry g.value))
def allowance := W.charge g.s + W.lam*(g.ω + logsize g.J)

def zip (f : Frame) : f.double.labels ≃ f.labels × f.labels :=
  (swap.prodCongr swap).trans swap

theorem doubled_mul (D : Matrix f.outs f.outs ℚ) (A B : f.mat ℚ) :
    doubled D D * doubled A B = doubled (D*A) (D*B) := by
  rw [doubled,doubled,doubled,Matrix.submatrix_mul_equiv,Matrix.mul_kronecker_mul]

theorem fro_doubled (A B : f.mat ℚ) :
    fro (doubled A B) = fro A * fro B := by
  unfold fro
  rw [← l2_prod, ← l2_equiv (zip f)]
  congr 1; funext z
  exact map_mul cplx _ _

@[instance_reducible] def double : Gadget W where
  f := g.f.double
  s := ⟨g.s.F.pair g.s.F, g.s.full.pair g.s.full, add_pos g.s.pos g.s.pos,
    g.s.matchHot.prodCongr g.s.matchHot⟩
  J := g.J × g.J
  i j := g.i j.1 + g.i j.2
  le j := add_le_add (g.le _) (g.le _)
  Y j := doubled (g.Y j.1) (g.Y j.2)
  emit j o a := by
    rw [mul_add]
    exact (g.emit _ o.1 a.1).kron (g.emit _ o.2 a.2)
  D := doubled g.D g.D
  ω := g.ω + g.ω
  cheap j := by
    rw [doubled_mul,fro_doubled]
    exact (mul_le_mul (g.cheap _) (g.cheap _) (l2_nonneg _) (exp_pos _).le).trans_eq
      (by rw [← exp_add,Nat.cast_add]; congr 1; ring)

theorem allowance_double : g.double.allowance = g.allowance + g.allowance := by
  simp only [allowance,Foundry.charge,double,Frame.double,logsize_prod,Fock.pair_n,Nat.cast_add]
  ring

theorem value_double : g.double.value = doubled g.value g.value := by
  change (∑ z : g.J × g.J, shade (doubled g.D g.D * doubled (g.Y z.1) (g.Y z.2))
    W.t (g.i z.1+g.i z.2)) = doubled g.value g.value
  ext x y
  rw [Fintype.sum_prod_type,Matrix.sum_apply]
  conv_rhs => rw [doubled, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, value, Matrix.sum_apply,Matrix.sum_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [doubled_mul]
  simp only [shade,doubled,Matrix.smul_apply,Matrix.map_apply,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,map_mul,smul_eq_mul,Nat.cast_add,mul_add,exp_add,
    Complex.ofReal_mul]
  ring

theorem price_double : g.double.price = g.price + g.price := by
  rw [price,price,← W.P.mul,g.value_double]
  apply W.P.iso
  refine ⟨⟨zip g.f,?_⟩,fun _ => rfl⟩
  intro p x y
  constructor
  · rintro ⟨⟨a,b,c⟩,a',b',c'⟩
    exact ⟨fun h => swap.injective (Prod.ext (a h) (a' h)),
      fun h => Prod.ext (b h) (b' h),fun h => Prod.ext (c h) (c' h)⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨fun h => (congrArg Prod.fst (congrArg swap (a h)) :),
      fun h => (congrArg Prod.fst (b h) :),fun h => (congrArg Prod.fst (c h) :)⟩,
      fun h => (congrArg Prod.snd (congrArg swap (a h)) :),
      fun h => (congrArg Prod.snd (b h) :),fun h => (congrArg Prod.snd (c h) :)⟩

section
variable {X Y L : Type}

theorem shade_sum (s : Finset L) (v : L → Matrix X Y ℚ) (t : ℝ) (i) :
    shade (∑ j ∈ s, v j) t i = ∑ j ∈ s, shade (v j) t i := by
  ext; simp [shade,Matrix.sum_apply,Finset.mul_sum]

theorem fro_sum [Finite X] [Finite Y] (s : Finset L) (v : L → Matrix X Y ℚ) :
    fro (∑ j ∈ s, v j) ≤ ∑ j ∈ s, fro (v j) := by
  unfold fro
  refine le_trans ?_ (l2_sum_le s (fun j => Function.uncurry ((v j).map cplx)))
  apply le_of_eq
  congr 1
  funext ⟨x,y⟩
  simp [Matrix.sum_apply]

end

/-- Group rational terms by degree. -/
abbrev Range := Fin (g.s.F.n+1)

def label (j : g.J) : g.Range := ⟨g.i j, Nat.lt_succ_of_le (g.le j)⟩

def group (i : g.Range) : g.f.mat ℚ := ∑ j ∈ Finset.univ.filter (fun j => g.label j = i), g.Y j

theorem group_emits (i) : g.s.Emits (g.group i) (2*i) := by
  intro o a
  unfold group
  change g.s.block _ _ _ ∈ g.s.F.space _
  convert (g.s.F.space (2*i)).sum_mem (t := Finset.univ.filter (fun j => g.label j = i))
    (f := fun j => g.s.block (g.Y j) o a) (by
      intro j hj
      rw [← (Finset.mem_filter.mp hj).2]
      exact g.emit j o a) using 1
  ext; simp [Frame.Spark.block,Matrix.sum_apply]

theorem group_cheap (i : g.Range) :
    fro (g.D*g.group i) ≤ exp (g.ω + logsize g.J + W.t*i) := by
  rw [group,Matrix.mul_sum]
  apply (fro_sum ..).trans
  have c : exp (logsize g.J) = (Fintype.card g.J : ℝ) := by
    rw [logsize,Nat.card_eq_fintype_card, exp_log (by positivity)]
  rw [add_comm g.ω,add_assoc,exp_add,c]
  apply Finset.sum_le_card_nsmul _ _ (exp (g.ω+W.t*i)) _ |>.trans ?_
  · intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact g.cheap j
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (exp_pos _).le

def slice (z : g.Range × g.Range) :=
  shade (g.D * g.s.strip z.2 (g.group z.1)) W.t z.1

theorem slice_total : ∑ z, g.slice z = g.value := by
  rw [Fintype.sum_prod_type]
  simp only [slice, ← shade_sum,← Matrix.mul_sum,g.s.strip_all]
  simp only [group, Matrix.mul_sum, shade_sum]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  rw [value]; refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (g.label j)]
  · rw [_root_.ite_eq_left rfl]; rfl
  · intro i _ h; rw [_root_.ite_eq_right (Ne.symm h)]
  · simp

open Classical in
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Foundry.sites (W : Foundry) := ({W.q,W.b,0} : Finset Base)

private theorem hub_on (W : Foundry) (f : Frame) : (W.hub f).On W.sites := by
  classical
  intro p hp x y
  exact ⟨fun e => (hp (by subst_vars; simp [Foundry.sites])).elim,
    fun e => (hp (by subst_vars; simp [Foundry.sites])).elim,
    fun e => (hp (by subst_vars; simp [Foundry.sites])).elim⟩

def overhead :=
  W.P.slope W.sites * (4 + 2 * log ((g.s.F.n : ℝ)+1))

theorem price_bound : g.price ≤ ↑(g.allowance + g.overhead : ℝ) := by
  have b := W.P.finsum_le (hub_on W g.f) (fun z => Function.uncurry (g.slice z))
    (fun z => W.strip_cost (g.group_emits _) (g.group_cheap _) _)
  have e : ∑ᶠ z, Function.uncurry (g.slice z) = Function.uncurry g.value := by
    rw [finsum_eq_sum_of_fintype, ← slice_total]
    funext ⟨x,y⟩; simp [Matrix.sum_apply]
  rw [e, ← WithBot.coe_add] at b
  apply b.trans (WithBot.coe_le_coe.mpr _)
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (W.P.slope_pos _).le)
  rw [Nat.card_prod, ← pow_two, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.cast_pow,log_pow, Nat.cast_add,Nat.cast_one]
  norm_num

theorem overhead_double : g.double.overhead ≤ 3/2 * g.overhead := by
  have c : (g.double.s.F.n : ℝ) = g.s.F.n + g.s.F.n := Nat.cast_add ..
  have a : log ((g.double.s.F.n : ℝ)+1) ≤ log 2 + log ((g.s.F.n : ℝ)+1) := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have b := log_nonneg (show 1 ≤ (g.s.F.n : ℝ)+1 by simp)
  rw [overhead,overhead,mul_left_comm (3/2)]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    (W.P.slope_pos _).le

open _root_.Filter Filter Topology

theorem price_le : g.price ≤ ↑g.allowance := by
  have b (n : ℕ) : g.price ≤ ↑(g.allowance + (3/4)^n * g.overhead : ℝ) := by
    induction n generalizing g with
    | zero => simpa using g.price_bound
    | succ n ih =>
      have h := ih g.double
      rw [price_double, allowance_double] at h
      cases e : g.price
      · exact bot_le
      rw [e,← WithBot.coe_add,WithBot.coe_le_coe] at h
      rw [WithBot.coe_le_coe,pow_succ]
      linarith [mul_le_mul_of_nonneg_left g.overhead_double
        (show 0 ≤ (3/4 : ℝ)^n by positivity)]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤3/4) (by norm_num)).mul_const g.overhead |>.const_add g.allowance
  rw [zero_mul,add_zero] at t
  exact ge_of_tendsto (WithBot.continuous_coe.tendsto _ |>.comp t) (Eventually.of_forall b)

end Gadget
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
