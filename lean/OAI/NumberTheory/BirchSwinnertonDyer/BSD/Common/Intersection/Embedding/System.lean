module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen

/-!
Linear systems attached to biextension embeddings.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection

namespace Embedding

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {A : GS K} (e : Embedding A)

section BC

open LineBundle MvPolynomial

variable {L : Type} [Field L]

lemma presents_bc {X : Sch K} {M : LineBundle X} {ι : Type} {s : ι → M.Section}
    {E} (h : Presents s E) (f : K →+* L) :
    Presents (fun i => (s i).bc f) (MvPolynomial.map f '' E) where
  generated := Generated.bc h.generated f
  vanishes u := by
    rintro _ ⟨p,hp,rfl⟩
    rw [eval₂_map]
    exact h.vanishes u p hp
  lift v gen van := by
    apply h.lift v gen
    intro p hp
    rw [← eval₂_map]
    exact van _ (Set.mem_image_of_mem _ hp)

@[instance_reducible]
def bc (f : K →+* L) : Embedding (A.bc f) where
  P := e.P.bc f
  n := e.n
  size := e.size
  s i := (e.s i).bc f
  presents := ⟨_,presents_bc e.presents.choose_spec f⟩

lemma coord_bc (f : K →+* L) {F : Type} [Field F] {g : L →+* F}
    (a : (A.bc f).pt g) (i : Fin e.size) :
    (e.bc f).coord a i = e.coord (f := g.comp f) a i := rfl

end BC

variable {F : Type} [Field F] [Algebra K F]

/-- The point descends to its field of coordinate ratios. -/
lemma descends (a : A.pts F) (L : IntermediateField K F)
    (h : (e.system a).ratios ⊆ L) :
    ∃ b : A.pts L, A.mapPts L.val b = a := by
  obtain ⟨j,hj⟩ := e.exists_unit a
  let t := hj.unit • e.total a
  have ht (i) : t.coord (e.s i) ∈ L := by
    apply h
    refine ⟨_, e.coord_mem a j,hj.ne_zero,?_⟩
    rw [LineBundle.Total.smul_coord]
    change hj.unit.val * ((hj.unit⁻¹).val * e.coord a i) ∈ _
    rw [← mul_assoc, Units.mul_inv,one_mul]
    exact e.coord_mem a i
  let v : Fin e.size → L := fun i => ⟨_,ht i⟩
  have gen : Ideal.span (Set.range v) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    apply Ideal.subset_span
    refine ⟨j,Subtype.ext ?_⟩
    change t.coord _ = 1
    rw [LineBundle.Total.smul_coord]
    exact Units.inv_mul _
  obtain ⟨E,hE⟩ := e.presents
  let f := L.val.toRingHom
  have comm : f.comp (algebraMap K L) = algebraMap K F := rfl
  have van (p) (hp : p ∈ E) : MvPolynomial.eval₂ (algebraMap K L) v p = 0 := by
    apply f.injective
    rw [MvPolynomial.eval₂_comp_left,map_zero]
    exact hE.vanishes _ _ hp
  obtain ⟨w,hw⟩ := (hE.lift v gen van).exists
  let M := e.line ^ e.n
  have eq : M.mapTotal f comm w = t := by
    refine (hE.lift _ (LineBundle.Generated.coords hE.generated t) (hE.vanishes t)).unique ?_ rfl
    funext i
    rw [LineBundle.mapTotal_coord]
    exact congrArg f (congrFun hw i)
  exact ⟨w.point, congrArg LineBundle.TotalRaw.point eq⟩

lemma space_system (a : A.pts F) : (e.system a).space = Submodule.span K (Set.range (e.coord a)) := rfl

lemma system_map {L : Type} [Field L] [Algebra K L] (u : F →ₐ[K] L) (a : A.pts F) :
    ∃ r : Lˣ, e.system (A.mapPts u a) = LinSys.line K r * LinSys.map u (e.system a) := by
  let b := A.mapPts u a
  have comm : u.toRingHom.comp (algebraMap K F) = algebraMap K L :=
    RingHom.ext u.commutes
  have eq : A.map u.toRingHom comm a = b := rfl
  let r := e.scale _ _ eq ^ e.n
  refine ⟨r,LinSys.space_injective ?_⟩
  rw [space_system, LinSys.space_mul, LinSys.space_line, LinSys.space_map, space_system,
    Submodule.span_singleton_mul, Submodule.pointwise_smul_def,
    Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
  congr 2
  exact funext (e.coord_map _ _ eq)

/-- Degree formula under finite extension of function fields. -/
lemma vol_system_map (L : Type) [Field L] [Algebra K L] [Algebra F L]
    [IsScalarTower K F L] [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]
    [Module.Finite F L] (a : A.pts F) :
    (e.system (A.mapPts (IsScalarTower.toAlgHom K F L) a)).vol =
      Module.finrank F L * (e.system a).vol := by
  obtain ⟨_,h⟩ := e.system_map (IsScalarTower.toAlgHom K F L) a
  rw [h,LinSys.vol_line_mul, LinSys.vol_map]

lemma attained (a : A.pts F) (v : Place K F) :
    ∃ i, v.ord (e.coord a i) = (e.system a).values v := by
  obtain ⟨j,_⟩ := e.exists_unit a
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => v.ord (e.coord a i))
    ⟨j,Finset.mem_univ _⟩
  exact ⟨i,(LinSys.value_eq_of_span _ (e.space_system a) _ ⟨i,le_rfl⟩
    (fun k => hi k (Finset.mem_univ k))).symm⟩

lemma cl_of_coord (a b : A.pts F) (r : Fˣ) (n : ℕ)
    (h : ∀ i, e.coord b i = r * e.coord a i ^ n) :
    LinSys.cl (e.system b) = LinSys.cl (e.system a) ^ n := by
  change toCl _ _ _ = toCl _ _ _ ^ n
  rw [← map_pow,toCl_eq]
  refine ⟨r,funext fun v => Units.ext ?_⟩
  change _ = v.ord r * ((e.system a).values v : v.Γ) ^ n
  apply LinSys.value_eq_of_span _ (e.space_system b)
  · obtain ⟨i,hi⟩ := e.attained a v
    exact ⟨i,by rw [h,map_mul,map_pow,hi]⟩
  · intro i
    rw [h,map_mul,map_pow]
    exact mul_le_mul_right (pow_le_pow_left' (LinSys.le_value _ v (e.coord_mem a i)) _) _

variable [IsProper A.scheme.hom]

/-- The bilinear pairing whose diagonal is the class map. -/
def pairing : (A.pts F) →+ (A.pts F) →+ Additive (Cl K F) :=
  AddMonoidHom.mk' (fun a =>
    AddMonoidHom.mk' (fun b => Additive.ofMul (pairClass e.P a b ^ e.n))
      (by intros; rw [pairClass_add',mul_pow]; rfl))
    (fun a a' => AddMonoidHom.ext fun b => by
      change Additive.ofMul (pairClass e.P (a+a') b ^ e.n) = _
      rw [pairClass_add,mul_pow]; rfl)

abbrev cl (a : A.pts F) := Additive.ofMul (LinSys.cl (e.system a))

lemma cl_eq (a : A.pts F) : e.cl a = e.pairing a a :=
  congrArg Additive.ofMul (e.cl_system a)

lemma cl_para (a b : A.pts F) :
    e.cl (a+b) + e.cl (a-b) = 2 • (e.cl a + e.cl b) := by
  simp [cl_eq]
  abel

lemma cl_nsmul (a : A.pts F) (n : ℕ) :
    e.cl (n • a) = (n^2) • e.cl a := by
  rw [sq,mul_smul]
  simp [cl_eq]

variable [Algebra.EssFiniteType K F]

lemma degree_para (U : LinSys K F) (a b : A.pts F) :
    U.degree (e.system (a+b)) + U.degree (e.system (a-b)) =
      2 * (U.degree (e.system a) + U.degree (e.system b)) := by
  rw [← LinSys.degree_mul,← LinSys.degree_mul,← LinSys.degree_pow]
  apply LinSys.degree_eq_of_cl
  rw [map_mul,map_pow,map_mul]
  exact e.cl_para a b

lemma vol_nsmul (a : A.pts F) (n : ℕ) :
    (e.system (n • a)).vol = n ^ (2*trdim K F) * (e.system a).vol := by
  rw [pow_mul,← Nat.cast_pow,← LinSys.vol_pow]
  apply LinSys.vol_eq_of_cl
  rw [map_pow]
  exact e.cl_nsmul a n

lemma vol_neg (a : A.pts F) : (e.system (-a)).vol = (e.system a).vol := by
  apply LinSys.vol_eq_of_cl
  change e.cl (-a) = e.cl a
  simp [cl_eq]

open Polynomial

private def Bound (p : ℚ[X]) (d : ℕ) (x : ℚ) : Prop :=
  p.natDegree ≤ d ∧ p.coeff d = x

private lemma Bound.mul {p q : ℚ[X]} {d e : ℕ} {x y : ℚ}
    (h : Bound p d x) (g : Bound q e y) : Bound (p*q) (d+e) (x*y) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 g.1), by
    rw [coeff_mul_add_eq_of_natDegree_le h.1 g.1,h.2,g.2]⟩

private lemma Bound.prod {ι : Type} {p : ι → ℚ[X]} {d : ι → ℕ} {x : ι → ℚ}
    (h : ∀ i, Bound (p i) (d i) (x i)) (s : Finset ι) :
    Bound (∏ i ∈ s, p i) (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => simp [Bound]
  | cons i s _ ih =>
    rw [Finset.prod_cons,Finset.sum_cons,Finset.prod_cons]
    exact (h i).mul ih

private lemma Bound.factor {p : ℚ[X]} {d : ℕ} {x : ℚ}
    (h : Bound p d x) (n : ℕ) :
    Bound (p^n * C ((n.factorial : ℚ)⁻¹)) (n*d) (x^n / n.factorial) := by
  have hn : Bound (p^n) (n*d) (x^n) :=
    ⟨natDegree_pow_le_of_le _ h.1, by rw [coeff_pow_of_natDegree_le h.1,h.2]⟩
  rw [← Nat.add_zero (n*d), div_eq_mul_inv]
  exact hn.mul (by simp [Bound])


lemma poly_vol (a b : A.pts F) :
    ∃ P : ℚ[X], P.natDegree ≤ 2*trdim K F ∧
      P.coeff (2*trdim K F) = (e.system b).vol ∧
      ∀ t : ℤ, (e.system (a + t • b)).vol = P.eval (t:ℚ) := by
  obtain ⟨I,_,k,tot,v⟩ := LinSys.vol_formula_cl ![e.system a, e.system b, e.system (a+b)]
  let p : Fin 3 → ℚ[X] := ![1-X, X^2-X, X]
  let l : Fin 3 → ℤ := ![0,1,0]
  have hp (i) : Bound (p i) 2 (l i) := by
    fin_cases i <;> constructor
    all_goals norm_num [p,l,coeff_X_pow,coeff_X,coeff_one]
    all_goals compute_degree!
  let g c := ∏ i, p i ^ k c i * C (((k c i).factorial:ℚ)⁻¹)
  have hg (c) : Bound (g c) (2*trdim K F) (∏ i, (l i:ℚ)^k c i / (k c i).factorial) := by
    rw [mul_comm,← tot c,Finset.sum_mul]
    exact Bound.prod (fun i => (hp i).factor (k c i)) _
  refine ⟨∑ c, g c, natDegree_sum_le_of_forall_le _ _ (fun c _ => (hg c).1), ?_,?_⟩
  · rw [v l _ (by simp [l,Fin.prod_univ_three]),finsetSum_coeff]
    exact Finset.sum_congr rfl fun c _ => (hg c).2
  intro t
  let z := ![1-t,t^2-t,t]
  have hz (i) : (p i).eval (t:ℚ) = (z i:ℚ) := by fin_cases i <;> simp [p,z]
  rw [v z]
  · simp only [g,eval_finsetSum,eval_prod,eval_mul,eval_pow,eval_C,hz,div_eq_mul_inv]
  · rw [Fin.prod_univ_three]
    change e.cl (a + t • b) = (1-t) • e.cl a + (t^2-t) • e.cl b + t • e.cl (a+b)
    simp [cl_eq,sq,zsmul_add,sub_smul,mul_smul]
    abel

end Embedding
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection
