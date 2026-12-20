module
public import OAI.NumberTheory.BSD.AG.Stage.SubBasic
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Coordinates of substitutions on stages

For an admissible matrix the coordinates of the substitution are given by
row evaluation, including on divided axes where one can evaluate at an
arbitrary rational division. We also record compatibility with resizing
and base change.

Some properties (dependence only on entries in scope, additivity on powers)
hold even without admissibility.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

variable {E : Geo} {R : LR} {X : Space}

namespace cell

/-- The fallback in `lift` respects pointwise additivity. -/
theorem lift_add (d : Bool) (f : ℚ → Hom X (Curve E)) (x y z : X R)
    (h : ∀ q, f q z = f q x + f q y) :
    lift d f z = lift d f x + lift d f y := by
  cases d with
  | false => exact h 1
  | true =>
    by_cases hf : ∀ p q, f (p+q) = f p + f q
    · rw [lift, dite_eq_left hf]
      exact DT.ext h
    · rw [lift, dite_eq_right hf]
      simp

theorem evalQ_one_lift {d : Bool} (hd : d = false) (f : ℚ → Hom X (Curve E)) :
    (evalQ E d 1).comp (lift d f) = f 1 := by
  subst d
  exact Hom.ext _ _ fun _ => evalQ_one_false _

end cell

namespace stage

variable {A B : Type} [CommRing A] [CommRing B]
variable {u v : A} {s t : Bool} {I J K : Scope} {M N : Width} {i : Axis} {q : ℚ}

@[simp] theorem base_comp_sub : (base E A t J).comp (sub E u s I t J M) = base E A s I := rfl

@[simp] theorem sub_fst (p : stage E A s I R) : (sub E u s I t J M p).1 = p.1 := rfl

theorem sub_isOver : (sub E u s I t J M).IsOver A := fun _ => rfl

theorem sub_snd (p : stage E A s I R) :
    (sub E u s I t J M p).2 = subPower E u s I t J M p := rfl

private theorem sub_congr_aux
    (h : ∀ i ∈ J, ∀ q : ℚ, row E u s I i.color (q • M.rf i) =
      row E v s I i.color (q • N.rf i)) :
    sub E u s I t J M = sub E v s I t J N := by
  unfold sub subPower
  congr 2
  funext i
  rw [funext (h i.val i.property)]

theorem sub_congr (h : ∀ i ∈ J, ∀ j ∈ I, M i j = N i j) :
    sub E u s I t J M = sub E u s I t J N :=
  sub_congr_aux fun i hi _ => row_congr fun j hj => by simp [h i hi j hj]

theorem rf_qsmul_real (hr : RealMatrix M) (i : Axis) (q : ℚ) (j : Axis) :
    ((q • M.rf i) j).im = 0 := by simp [Rat.smul_def, hr i j]

theorem sub_real (hr : RealMatrix M) :
    sub E u s I t J M = sub E v s I t J M :=
  sub_congr_aux fun i _ q => row_real (rf_qsmul_real hr i q)

theorem subPower_pair_add (p : Spec A R) (x y : power E s I R) :
    subPower E u s I t J M (p,x+y) = subPower E u s I t J M (p,x) +
      subPower E u s I t J M (p,y) := by
  rw [subPower]
  funext i
  exact cell.lift_add _ (fun q => row E u s I i.val.color (q • M.rf i.val))
    (p,x) (p,y) (p,x+y) (fun _ => row_pair_add p x y)

@[simp] theorem subPower_origin (p : Spec A R) :
    subPower E u s I t J M (origin E A s I p) = 0 := by
  rw [origin_apply]
  simpa using (subPower_pair_add (E := E) (u := u) (s := s) (I := I)
    (t := t) (J := J) (M := M) p 0 0).symm

@[simp] theorem sub_origin (p : Spec A R) :
    sub E u s I t J M (origin E A s I p) = origin E A t J p :=
  Prod.ext rfl (subPower_origin p)

@[simp] theorem sub_comp_origin :
    (sub E u s I t J M).comp (origin E A s I) = origin E A t J :=
  Hom.ext _ _ sub_origin

def subAt (E : Geo) (u : A) (s : Bool) (I : Scope) (t : Bool) (J : Scope) (M : Width)
    (p : Spec A R) : power E s I R →+ power E t J R where
  toFun x := subPower E u s I t J M (p,x)
  map_zero' := subPower_origin p
  map_add' := subPower_pair_add p

theorem sub_apply (p : stage E A s I R) :
    sub E u s I t J M p = (p.1, subAt E u s I t J M p.1 p.2) := rfl

theorem sub_apply_mul (n : ℤ) (p : stage E A s I R) :
    sub E u s I t J M (mul E A s I n p) = mul E A t J n (sub E u s I t J M p) :=
  Prod.ext rfl (map_zsmul (subAt E u s I t J M p.1) n p.2)

theorem sub_comp_mul (n : ℤ) :
    (sub E u s I t J M).comp (mul E A s I n) =
      (mul E A t J n).comp (sub E u s I t J M) :=
  Hom.ext _ _ (sub_apply_mul n)

/-! ## Coordinates -/

private theorem coordQ_comp_sub_aux (hi : i ∈ J) :
    (coordQ E A t J i q).comp (sub E u s I t J M) =
      (cell.evalQ (i.color.geo E) (mode t i) q).comp
        (cell.lift (mode t i) (fun r => row E u s I i.color (r • M.rf i))) :=
  Hom.ext _ _ fun p => by
    simp only [Hom.comp_apply, coordQ, power.coordQ, snd_apply, sub_snd, power.get_apply _ hi]
    rw [subPower]
    rfl

theorem coord_comp_sub_ordinary (hi : i ∈ J) (hd : i.isDiv t = false) :
    (coord E A t J i).comp (sub E u s I t J M) = row E u s I i.color (M.rf i) := by
  rw [← coordQ_one, coordQ_comp_sub_aux hi,
    cell.evalQ_one_lift ((mode_eq _ _).trans hd), one_smul]

theorem coord_comp_sub_false (hi : i ∈ J) :
    (coord E A false J i).comp (sub E u s I false J M) = row E u s I i.color (M.rf i) :=
  coord_comp_sub_ordinary hi rfl

theorem Coeff.smul_rf {z : ℂ} (hz : Coeff t i z) (hm : AGSubst s t M)
    (hr : i.color = .E → z.im = 0) :
    AGRow s i.color (z • M.rf i) where
  cross := by
    intro j hj
    simp [hm.cross (Ne.symm hj)]
  real := by
    intro hi j
    simp [Complex.mul_im, hm.real hi, hr hi]
  rat j := QI.mul_mem hz.rat (hm.rat i j)
  int := by
    intro j hj
    change z * M i j ∈ ZI
    cases hi : i.isDiv t
    · exact ZI.mul_mem (hz.int hi) (hm.int hj)
    · rw [hm.lower hi hj, mul_zero]
      exact ZI.zero_mem

theorem Admissible.smul_rf (hq : Admissible t i q) (hm : AGSubst s t M) :
    AGRow s i.color (q • M.rf i) := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  exact hq.coeff.smul_rf hm (by simp)

private theorem ag_rf (hm : AGSubst s t M) (i : Axis) : AGRow s i.color (M.rf i) := by
  simpa using (Admissible.one (i := i)).smul_rf hm

theorem coordQ_comp_sub (hm : AGSubst s t M) (hi : i ∈ J) (hq : Admissible t i q) :
    (coordQ E A t J i q).comp (sub E u s I t J M) =
      row E u s I i.color (q • M.rf i) := by
  cases hd : i.isDiv t
  · obtain ⟨n, rfl⟩ := hq hd
    rw [coordQ_intCast, Hom.zsmul_comp, coord_comp_sub_ordinary hi hd,
      Int.cast_smul_eq_zsmul, row_zsmul (ag_rf hm i)]
  · rw [coordQ_comp_sub_aux hi, mode_eq, hd]
    apply cell.evalQ_lift_true
    intro p r
    rw [add_smul, row_add ((Admissible.of_div hd p).smul_rf hm)
      ((Admissible.of_div hd r).smul_rf hm)]

theorem coord_comp_sub (hm : AGSubst s t M) (hi : i ∈ J) :
    (coord E A t J i).comp (sub E u s I t J M) = row E u s I i.color (M.rf i) := by
  rw [← coordQ_one, coordQ_comp_sub hm hi Admissible.one, one_smul]

theorem coordQ_sub (hm : AGSubst s t M) (hi : i ∈ J) (hq : Admissible t i q)
    (p : stage E A s I R) :
    coordQ E A t J i q (sub E u s I t J M p) = row E u s I i.color (q • M.rf i) p :=
  congrArg (fun k => k p) (coordQ_comp_sub (u := u) (E := E) (I := I) hm hi hq)

theorem coord_sub (hm : AGSubst s t M) (hi : i ∈ J) (p : stage E A s I R) :
    coord E A t J i (sub E u s I t J M p) = row E u s I i.color (M.rf i) p :=
  congrArg (fun k => k p) (coord_comp_sub (u := u) (E := E) (I := I) hm hi)

theorem coord_sub_false (hi : i ∈ J) (p : stage E A s I R) :
    coord E A false J i (sub E u s I false J M p) = row E u s I i.color (M.rf i) p :=
  congrArg (fun k => k p) (coord_comp_sub_false (u := u) (E := E) (I := I)
    (s := s) (M := M) hi)

theorem ext_adm {x y : stage E A t J R} (hbase : x.1 = y.1)
    (h : ∀ i ∈ J, ∀ q, Admissible t i q →
      coordQ E A t J i q x = coordQ E A t J i q y) : x = y := by
  refine ext hbase fun i hi q => ?_
  cases hd : i.isDiv t
  · rw [coordQ_ordinary hd, ← coordQ_intCast]
    exact h i hi _ (Admissible.intCast _)
  · exact h i hi q (.of_div hd _)

theorem hom_ext_adm {f g : Hom X (stage E A t J)}
    (hbase : (base E A t J).comp f = (base E A t J).comp g)
    (h : ∀ i ∈ J, ∀ q, Admissible t i q →
      (coordQ E A t J i q).comp f = (coordQ E A t J i q).comp g) : f = g :=
  Hom.ext _ _ fun p => ext_adm (congrArg (fun k => k p) hbase)
    fun i hi q hq => congrArg (fun k => k p) (h i hi q hq)

@[simp] theorem sub_zero_matrix :
    sub E u s I t J 0 = (origin E A t J).comp (base E A s I) := by
  refine hom_ext_adm rfl fun i hi q hq => ?_
  rw [coordQ_comp_sub AGSubst.zero hi hq,
    ← Hom.comp_assoc, coordQ_comp_origin, Hom.zero_comp]
  exact row_eq_zero fun j _ => by simp

theorem sub_comp_change (φ : A →+* B) {v : B} (hm : AGSubst s t M)
    (h : u^2 = -1 ∧ φ u = v ∨ RealMatrix M) :
    (sub E u s I t J M).comp (stage.change E φ s I) =
      (stage.change E φ t J).comp (sub E v s I t J M) := by
  refine hom_ext_adm rfl fun i hi q hq => ?_
  rw [← Hom.comp_assoc, coordQ_comp_sub hm hi hq,
    ← Hom.comp_assoc, coordQ_comp_change, coordQ_comp_sub hm hi hq]
  exact row_comp_change φ (h.imp_right (fun hr => rf_qsmul_real hr i q))

/-! ## Resize -/

theorem sub_comp_resize_congr (hm : AGSubst s t M) (hn : AGSubst s t N)
    (h : ∀ i ∈ J, ∀ j ∈ I, N i j = if j ∈ K then M i j else 0) :
    (sub E u s K t J M).comp (resize E A s I K) = sub E u s I t J N := by
  refine hom_ext_adm rfl fun i hi q hq => ?_
  rw [← Hom.comp_assoc, coordQ_comp_sub hm hi hq, coordQ_comp_sub hn hi hq]
  apply row_comp_resize_congr
  intro j hj
  simp only [Finsupp.smul_apply, FMat.rf_apply, h i hi j hj]
  split <;> simp

theorem sub_comp_resize (hm : AGSubst s t M) (h : M.Cols K) :
    (sub E u s K t J M).comp (resize E A s I K) = sub E u s I t J M :=
  sub_comp_resize_congr hm hm fun _ _ _ _ => by
    split
    · rfl
    · next hj => exact h hj

theorem sub_comp_resize_of_subset (hm : AGSubst s t M) (h : I ⊆ K) :
    (sub E u s K t J M).comp (resize E A s I K) = sub E u s I t J M :=
  sub_comp_resize_congr hm hm fun _ _ _ hj => (ite_eq_left (h hj)).symm

theorem resize_comp_sub_congr (hm : AGSubst s t M) (hn : AGSubst s t N)
    (h : ∀ i ∈ J, ∀ j ∈ I, N i j = if i ∈ K then M i j else 0) :
    (resize E A t K J).comp (sub E u s I t K M) = sub E u s I t J N := by
  refine hom_ext_adm rfl fun i hi q hq => ?_
  rw [← Hom.comp_assoc, coordQ_comp_resize hi, coordQ_comp_sub hn hi hq]
  by_cases hk : i ∈ K
  · rw [coordQ_comp_sub hm hk hq]
    exact row_congr fun j hj => by simp [h i hi j hj, hk]
  · rw [coordQ_of_notMem hk, Hom.zero_comp]
    exact (row_eq_zero (fun j hj => by simp [h i hi j hj, hk])).symm

theorem resize_comp_sub (hm : AGSubst s t M) (h : M.Rows K) :
    (resize E A t K J).comp (sub E u s I t K M) = sub E u s I t J M :=
  resize_comp_sub_congr hm hm fun _ _ _ _ => by
    split
    · rfl
    · next hi => exact h hi

theorem resize_comp_sub_of_subset (h : J ⊆ K) :
    (resize E A t K J).comp (sub E u s I t K M) = sub E u s I t J M := by
  refine hom_ext rfl fun i hi q => ?_
  rw [← Hom.comp_assoc, coordQ_comp_resize hi, coordQ_comp_sub_aux (h hi),
    coordQ_comp_sub_aux hi]

/-! ## Additivity in the matrix -/

private theorem power_ext_adm {x y : power E t J R}
    (h : ∀ i ∈ J, ∀ q, Admissible t i q →
      power.coordQ E t J i q x = power.coordQ E t J i q y) : x = y := by
  let p : Spec R R := RingHom.id R
  exact congrArg (fun z : stage E R t J R => z.2)
    (ext_adm (x := (p,x)) (y := (p,y)) rfl h)

theorem power_coordQ_subPower (hm : AGSubst s t M) (hi : i ∈ J)
    (hq : Admissible t i q) (p : stage E A s I R) :
    power.coordQ E t J i q (subPower E u s I t J M p) =
      row E u s I i.color (q • M.rf i) p :=
  coordQ_sub hm hi hq p

@[simp] theorem subPower_zero : subPower E u s I t J 0 = 0 := by
  change (snd E A t J).comp (sub E u s I t J 0) = 0
  rw [sub_zero_matrix]; rfl

theorem subPower_add (hm : AGSubst s t M) (hn : AGSubst s t N) :
    subPower E u s I t J (M+N) =
      subPower E u s I t J M + subPower E u s I t J N := by
  refine Hom.ext _ _ fun p => power_ext_adm fun i hi q hq => ?_
  rw [Hom.add_apply, power.coordQ_add,
    power_coordQ_subPower (hm.add hn) hi hq,
    power_coordQ_subPower hm hi hq, power_coordQ_subPower hn hi hq,
    show (M+N).rf i = M.rf i + N.rf i from Finsupp.ext fun _ => rfl,
    smul_add, row_add (hq.smul_rf hm) (hq.smul_rf hn), Hom.add_apply]

private def subPowerAdd (E : Geo) (u : A) (s : Bool) (I : Scope) (t : Bool) (J : Scope) :
    AGSubst.addSubgroup s t →+ Hom (stage E A s I) (power E t J) where
  toFun M := subPower E u s I t J M.val
  map_zero' := subPower_zero
  map_add' M N := subPower_add M.property N.property

theorem subPower_neg (hm : AGSubst s t M) :
    subPower E u s I t J (-M) = -subPower E u s I t J M :=
  map_neg (subPowerAdd E u s I t J) ⟨M,hm⟩

theorem subPower_sub (hm : AGSubst s t M) (hn : AGSubst s t N) :
    subPower E u s I t J (M-N) =
      subPower E u s I t J M - subPower E u s I t J N :=
  map_sub (subPowerAdd E u s I t J) ⟨M,hm⟩ ⟨N,hn⟩

theorem subPower_zsmul (hm : AGSubst s t M) (n : ℤ) :
    subPower E u s I t J (n • M) = n • subPower E u s I t J M :=
  map_zsmul (subPowerAdd E u s I t J) n ⟨M,hm⟩

theorem subPower_nsmul (hm : AGSubst s t M) (n : ℕ) :
    subPower E u s I t J (n • M) = n • subPower E u s I t J M :=
  map_nsmul (subPowerAdd E u s I t J) n ⟨M,hm⟩

theorem sub_zsmul_matrix (hm : AGSubst s t M) (n : ℤ) :
    sub E u s I t J (n • M) = (mul E A t J n).comp (sub E u s I t J M) := by
  rw [sub, subPower_zsmul hm]
  rfl

theorem sub_nsmul_matrix (hm : AGSubst s t M) (n : ℕ) :
    sub E u s I t J (n • M) = (mul E A t J n).comp (sub E u s I t J M) := by
  rw [← sub_zsmul_matrix hm, natCast_zsmul]

end stage
end OAI.NumberTheory.BSD.AG
