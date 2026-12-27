module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
public import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Volume ratios from (relative) indices

Includes the Jacobian formula for additive volume on a local vector space,
and a formula (`content` and `content_log`) to compute the total mass of a
compact group by using a local logarithm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale

open AddSubgroup Function

section ratio
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {X Y W Z : AddSubgroup A}

/-- Relative volume when X, Y commensurable. -/
def ratio (X Y : AddSubgroup A) : ℝ := Y.relIndex X / (X.relIndex Y : ℝ)

lemma ratio_of_le (h : X ≤ Y) : ratio Y X = X.relIndex Y := by
  rw [ratio, relIndex_eq_one.mpr h, Nat.cast_one, div_one]

lemma ratio_self (X : AddSubgroup A) : ratio X X = 1 := by simp [ratio]

lemma ratio_swap (X Y : AddSubgroup A) : ratio Y X = (ratio X Y)⁻¹ := by
  rw [ratio, ratio, inv_div]

lemma ratio_map (X Y : AddSubgroup A) {f : A →+ B} (hf : Injective f) :
    ratio (X.map f) (Y.map f) = ratio X Y := by
  rw [ratio, ratio, relIndex_map_map_of_injective X Y hf, relIndex_map_map_of_injective Y X hf]

lemma ratio_common (hx : W ≤ X) (hy : W ≤ Y) (hn : W.relIndex X ≠ 0) :
    ratio X Y = W.relIndex X / (W.relIndex Y : ℝ) := by
  rw [← relIndex_mul_relIndex W (X ⊓ Y) X (le_inf hx hy) inf_le_left] at hn ⊢
  rw [← relIndex_mul_relIndex W (X ⊓ Y) Y (le_inf hx hy) inf_le_right, Nat.cast_mul,
    Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (left_ne_zero_of_mul hn)),
    inf_relIndex_left, inf_relIndex_right]
  rfl

variable [TopologicalSpace A] [TopologicalSpace B]
/-- Compact-open. -/
def CO (X : AddSubgroup A) : Prop := IsCompact (X : Set A) ∧ IsOpen (X : Set A)

lemma CO.map (h : CO X) (f : A →+ B) (hc : Continuous f) (ho : IsOpenMap f) : CO (X.map f) :=
  ⟨h.1.image hc, ho _ h.2⟩

variable [IsTopologicalAddGroup A]

lemma rel_ne (h : IsOpen (X : Set A)) (j : CO Y) : X.relIndex Y ≠ 0 := by
  have : CompactSpace Y := isCompact_iff_compactSpace.mp j.1
  have := (X.addSubgroupOf Y).quotient_finite_of_isOpen (h.preimage continuous_subtype_val)
  unfold relIndex index
  exact Nat.card_pos.ne'

lemma ratio_pos (hx : CO X) (hy : CO Y) : 0 < ratio X Y := by
  have := Nat.pos_of_ne_zero (rel_ne hx.2 hy)
  have := Nat.pos_of_ne_zero (rel_ne hy.2 hx)
  unfold ratio; positivity

lemma ratio_mul (hx : CO X) (hy : CO Y) (hz : CO Z) :
    ratio X Y * ratio Y Z = ratio X Z := by
  let W := (X ⊓ Y) ⊓ Z
  have hw : IsOpen (W : Set A) := (hx.2.inter hy.2).inter hz.2
  have wx : W ≤ X := inf_le_left.trans inf_le_left
  have wy : W ≤ Y := inf_le_left.trans inf_le_right
  have wz : W ≤ Z := inf_le_right
  rw [ratio_common wx wy (rel_ne hw hx), ratio_common wy wz (rel_ne hw hy),
    ratio_common wx wz (rel_ne hw hx), div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (rel_ne hw hy))]

end ratio

section pi
variable {ι : Type} {A B : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  (X Y : ∀ i, AddSubgroup (A i))

lemma map_pi (f : ∀ i, A i →+ B i) :
    (pi Set.univ X).map (AddMonoidHom.piMap f) = pi Set.univ (fun i => (X i).map (f i)) := by
  ext y
  simp only [mem_map, mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨x, h, rfl⟩ i
    exact ⟨_, h i, rfl⟩
  · intro h
    choose x hx he using h
    exact ⟨x, hx, funext he⟩

variable [Fintype ι]

lemma card_pi : Nat.card (pi Set.univ X) = ∏ i, Nat.card (X i) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr
    { toFun := fun x i => ⟨_, (mem_pi _).mp x.2 i trivial⟩
      invFun := fun x => ⟨_, (mem_pi _).mpr (fun i _ => (x i).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma rel_pi : (pi Set.univ X).relIndex (pi Set.univ Y) = ∏ i, (X i).relIndex (Y i) := by
  let f i := QuotientAddGroup.mk' (X i)
  have : pi Set.univ X = (AddMonoidHom.piMap f).ker := by
    ext; simp [mem_pi, funext_iff, f, QuotientAddGroup.eq_zero_iff]
  rw [this, relIndex_ker, map_pi, card_pi]
  simp only [← relIndex_ker, f, QuotientAddGroup.ker_mk']

lemma ratio_pi : ratio (pi Set.univ X) (pi Set.univ Y) = ∏ i, ratio (X i) (Y i) := by
  simp [ratio, rel_pi, Finset.prod_div_distrib]

end pi

section scalar
open LocalFld IsLocalRing

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

variable (F) in
def integers : AddSubgroup F where
  carrier := {x | ‖x‖ ≤ 1}
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := (norm_zero.trans_le zero_le_one)
  neg_mem' {x} hx := (norm_neg x).trans_le hx

def scale (x : F) := (integers F).map (AddMonoidHom.mulLeft x)

variable (p : Nat.Primes) [NormedAlgebra ℚ_[p] F]

lemma ratio_scale_integral (x : Fˣ) (hx : ‖(x : F)‖ ≤ 1) :
    ratio (scale (x : F)) (integers F) = ‖(x : F)‖ ^ Module.finrank ℚ_[p] F := by
  have le : scale (x : F) ≤ integers F := by
    rintro _ ⟨y, hy, rfl⟩
    change ‖↑x * y‖ ≤ 1
    rw [norm_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) hy
  have : 0 ≤ (ord F x).toAdd := by
    change 1 ≤ ord F x
    rwa [← map_one (ord F), ord_le, Units.val_one, norm_one]
  lift (ord F x).toAdd to ℕ using this with n hn
  let J := maximalIdeal (LocalInt F)
  let I := (scale (x : F)).comap ((algebraMap (LocalInt F) F).toAddMonoidHom)
  have id : I =
      ((J ^ n : Ideal (LocalInt F))).toAddSubgroup := by
    ext y
    change (∃ z : F, ‖z‖ ≤ 1 ∧ ↑x * z = y.val) ↔ (y : LocalInt F) ∈ J ^ n
    rw [mem_pow_iff, hn, ← val_eq_exp_neg_ord, val_le_val]
    constructor
    · rintro ⟨z, h, e⟩; rw [← e, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h
    · intro h; exact ⟨_/x, (norm_div ..).trans_le ((div_le_one (norm_pos_iff.mpr x.ne_zero)).mpr h),
        mul_div_cancel₀ _ x.ne_zero⟩
  have card : (J ^ n : Ideal (LocalInt F)).toAddSubgroup.index = Nat.card (LocalRes F)^n :=
    cardQuot_pow_of_prime (prime F).ne_bot
  rw [ratio_swap, ratio_of_le le, relIndex]
  change (I.index : ℝ)⁻¹ = _
  rw [id, card, norm_pow_finrank, ← hn]
  simp

lemma ratio_scale {x : F} (hx : x ≠ 0) :
    ratio (scale x) (integers F) = ‖x‖ ^ Module.finrank ℚ_[p] F := by
  rcases le_total ‖x‖ 1 with h|h
  · exact ratio_scale_integral p (Units.mk0 _ hx) h
  have k : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h
  have t : ratio (scale x⁻¹) (integers F) = _ :=
    ratio_scale_integral p (Units.mk0 _ (inv_ne_zero hx)) k
  change _ = ‖x⁻¹‖ ^ _ at t
  have inj : Injective (AddMonoidHom.mulLeft x) := fun _ _ e => mul_left_cancel₀ hx e
  have id : (scale x⁻¹).map (AddMonoidHom.mulLeft x) = integers F := by
    rw [scale, map_map]
    convert! map_id _ using 2
    ext z
    exact mul_inv_cancel_left₀ hx z
  rw [← ratio_map _ _ inj, id, norm_inv, inv_pow] at t
  rw [ratio_swap, scale, t, inv_inv]

end scalar

section matrix

variable {ι F : Type} [Fintype ι] [NontriviallyNormedField F] [LocalFld F]

variable (ι F) in
def cube := pi Set.univ (fun _ : ι => integers F)

lemma mem_cube (x : ι → F) : x ∈ cube ι F ↔ ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one, cube, mem_pi]
  simp only [Set.mem_univ, forall_true_left]; rfl

variable (ι F) in
lemma co_cube : CO (cube ι F) := by
  change IsCompact (Set.univ.pi (fun _ : ι => (localSubring F : Set F))) ∧
    IsOpen (Set.univ.pi (fun _ : ι => (localSubring F : Set F)))
  exact ⟨isCompact_univ_pi (fun _ => isCompact_iff_compactSpace.mpr
      (inferInstanceAs (CompactSpace (LocalInt F)))),
    isOpen_set_pi (Set.toFinite _) (fun _ _ => LocalInt.isOpen F)⟩

section
open Matrix

variable [DecidableEq ι] {M N : Matrix ι ι F}

omit [LocalFld F] in
private lemma bij (h : M.det ≠ 0) : Bijective M.toLin'.toAddMonoidHom :=
  (M.toLin'.equivOfDetNeZero (by simpa)).bijective

private lemma co_map (h : M.det ≠ 0) : CO ((cube ι F).map M.toLin'.toAddMonoidHom) :=
  (co_cube ..).map _ M.toLin'.continuous_of_finiteDimensional
    (M.toLin'.isOpenMap_of_finiteDimensional (bij h).surjective)

private def jac (M : Matrix ι ι F) := ratio ((cube ι F).map M.toLin'.toAddMonoidHom) (cube ι F)

private lemma jac_mul (h : M.det ≠ 0) (k : N.det ≠ 0) :
    jac (M * N) = jac M * jac N := by
  have h' : (M*N).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero h k
  rw [jac, ← ratio_mul (co_map h') (co_map h) (co_cube ..), toLin'_mul,
    show (M.toLin' ∘ₗ N.toLin').toAddMonoidHom =
      M.toLin'.toAddMonoidHom.comp N.toLin'.toAddMonoidHom from rfl,
    ← AddSubgroup.map_map, ratio_map _ _ (bij h).injective]
  exact mul_comm ..

private lemma jac_ne (h : M.det ≠ 0) : jac M ≠ 0 :=
  (ratio_pos (co_map h) (co_cube ..)).ne'

private lemma jac_tr {i j : ι} (h : i ≠ j) (c : F) : jac (transvection i j c) = 1 := by
  let T := transvection i j c
  let d (k : ι) : F := if k = i then 2 else 1
  let D := diagonal d
  have hT : T.det ≠ 0 := by simp [T, h]
  have hD : D.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by dsimp [d]; split <;> simp
  have id : D * T = T * T * D := by
    unfold T
    rw [transvection_mul_transvection_same i j h, transvection, transvection,
      mul_add, mul_one, add_mul, one_mul]
    congr 1
    ext k l
    rw [diagonal_mul, mul_diagonal, single, single, of_apply, of_apply]
    split
    · next e => rcases e with ⟨rfl, rfl⟩; simp [d, Ne.symm h, two_mul]
    · simp
  apply_fun jac at id
  have hTT : (T*T).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hT hT
  rw [jac_mul hD hT, mul_comm, jac_mul hTT hD, jac_mul hT hT] at id
  exact mul_right_eq_self₀.mp ((mul_right_cancel₀ (jac_ne hD) id).symm) |>.resolve_right (jac_ne hT)

private lemma jac_det (p : Nat.Primes) [NormedAlgebra ℚ_[p] F] (h : M.det ≠ 0) :
    jac M = ‖M.det‖ ^ Module.finrank ℚ_[p] F := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun M => jac M = ‖M.det‖ ^ Module.finrank ℚ_[p] F) M h ?_ ?_ ?_
  · intro d hd
    have : (diagonal d).toLin'.toAddMonoidHom =
        AddMonoidHom.piMap (fun i => AddMonoidHom.mulLeft (d i)) :=
      AddMonoidHom.ext fun x => funext fun i => mulVec_diagonal ..
    rw [det_diagonal] at hd ⊢
    rw [jac, this, cube, map_pi, ratio_pi, norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i hi => ratio_scale p (Finset.prod_ne_zero_iff.mp hd i hi))
  · intro t
    rw [TransvectionStruct.toMatrix, jac_tr t.hij, det_transvection_of_ne _ _ t.hij,
      norm_one, one_pow]
  · intro M N h k u v
    rw [jac_mul h k, u, v, det_mul, norm_mul, mul_pow]

end

lemma jacobian (p : Nat.Primes) [NormedAlgebra ℚ_[p] F]
    (e : (ι → F) ≃ₗ[F] (ι → F)) :
    ratio ((cube ι F).map e.toLinearMap.toAddMonoidHom) (cube ι F) =
      ‖e.toLinearMap.det‖ ^ Module.finrank ℚ_[p] F := by
  classical
  have := jac_det (M := LinearMap.toMatrix' e.toLinearMap) p
    (by simpa using e.isUnit_det'.ne_zero)
  simpa [jac] using this

end matrix

section content
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Overall mass in log coordinates with unit lattice U. In our applications,
the kernel is finite, the range compact-open, and f injective on an open
subgroup of finite index. Each coset of an open subgroup has of course
mass overall divided by the index. -/
def content (f : A →+ B) (U : AddSubgroup B) : ℝ :=
  Nat.card f.ker * ratio f.range U

lemma content_log (f : A →+ B) (U : AddSubgroup B) (X : AddSubgroup A)
    [TopologicalSpace B] [IsTopologicalAddGroup B]
    (hu : CO U) (hr : CO f.range) (hx : CO (X.map f)) (hi : X ⊓ f.ker = ⊥) :
    content f U = X.index * ratio (X.map f) U := by
  rw [content, ← ratio_mul hr hx hu, ← mul_assoc, ratio_of_le (map_le_range f X)]
  congr 1
  rw [← index_comap, comap_map_eq, ← relIndex_mul_index (show X ≤ X ⊔ f.ker from le_sup_left),
    relIndex_sup_left, ← inf_relIndex_right X f.ker, hi, relIndex_bot_left, Nat.cast_mul]

lemma content_congr {A' B' : Type} [AddCommGroup A'] [AddCommGroup B']
    {f : A →+ B} {g : A' →+ B'} {U : AddSubgroup B} {V : AddSubgroup B'}
    (a : A ≃+ A') (b : B ≃+ B') (h : ∀ x, g (a x) = b (f x))
    (hu : U.map b.toAddMonoidHom = V) :
    content f U = content g V := by
  have kr : Nat.card f.ker = Nat.card g.ker :=
    Nat.card_congr <| a.toEquiv.subtypeEquiv <| fun x => by
      change f x = 0 ↔ g (a x) = 0
      rw [h, ← map_zero b, b.injective.eq_iff]
  have ran : f.range.map b.toAddMonoidHom = g.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, h x⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := a.surjective x
      exact ⟨_, ⟨x, rfl⟩, (h x).symm⟩
  rw [content, content, kr, ← hu, ← ran, ratio_map _ _ (show Injective _ from b.injective)]

lemma content_pi {ι : Type} [Fintype ι] {P Q : ι → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, AddCommGroup (Q i)]
    (f : ∀ i, P i →+ Q i) (U : ∀ i, AddSubgroup (Q i)) :
    content (AddMonoidHom.piMap f) (pi Set.univ U) = ∏ i, content (f i) (U i) := by
  have ker : (AddMonoidHom.piMap f).ker = pi Set.univ (fun i => (f i).ker) := by
    ext; simp [funext_iff, mem_pi]
  have ran : (AddMonoidHom.piMap f).range = pi Set.univ (fun i => (f i).range) := by
    ext
    simp only [mem_pi, Set.mem_univ, forall_true_left, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩ i; exact ⟨x i, rfl⟩
    · intro h
      choose x hx using h
      exact ⟨x, funext hx⟩
  simp only [content, ker, ran, card_pi, Nat.cast_prod, ratio_pi, Finset.prod_mul_distrib]

end content

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale
