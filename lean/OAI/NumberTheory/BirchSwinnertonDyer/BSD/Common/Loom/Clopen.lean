module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Tape
public import Mathlib.Dynamics.Newton
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.LoomSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Idem

/-! Roots of units; idempotents lift near a geometric point. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Ctx Sch

variable {R S k : Type} [CommRing R] [CommRing S] [Field k]
variable {X : Sch R}

lemma span_aff [X.Aff] (f : R →+* k) (x : (X.bc f).Func) :
    ∃ (t : Finset X.Func) (c : t → k), ∑ i : t, c i • X.funcBc f i = x := by
  let := f.toAlgebra
  have h : x ∈ Submodule.span k (Set.range (X.funcBc f)) :=
    (transfer_func (X := X) (S := k)).span.ge Submodule.mem_top
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  exact ⟨c.support,fun i => c i,(Finset.sum_attach ..).trans hc⟩

lemma ribbon [IsNoetherianRing R] (f : R →+* k) {ι : Type} [Finite ι] (c : ι → k) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (b : T →+* k),
      IsNoetherianRing T ∧ IsLocalRing T ∧ IsLocalHom b ∧ Module.Flat R T ∧
      b.comp (algebraMap R T) = f ∧ ∃ d : ι → T, ∀ i, b (d i) = c i := by
  let P := MvPolynomial ι R
  let g : P →+* k := MvPolynomial.eval₂Hom f c
  let I := RingHom.ker g
  have : I.IsPrime := RingHom.ker_isPrime _
  let T := Localization.AtPrime I
  let b : T →+* k := IsLocalization.lift (fun y : I.primeCompl => show IsUnit (g y) from
    isUnit_iff_ne_zero.mpr y.2)
  have : Module.Flat P T := IsLocalization.flat _ I.primeCompl
  refine ⟨T,_,_,b,inferInstance,inferInstance,⟨?_⟩,.trans _ P _,RingHom.ext fun x => ?_,
    (fun i => algebraMap P T (MvPolynomial.X i)),fun i => ?_⟩
  · intro x h
    obtain ⟨⟨y,t⟩,e⟩ := IsLocalization.surj I.primeCompl x
    have j : IsUnit (g y) := by
      rw [← show b (algebraMap P T y) = g y from IsLocalization.lift_eq .., ← e,map_mul]
      exact h.mul ((IsLocalization.map_units T t).map b)
    exact isUnit_of_mul_isUnit_left (e.symm ▸ IsLocalization.map_units T
      (⟨y,j.ne_zero⟩ : I.primeCompl))
  · rw [RingHom.comp_apply,IsScalarTower.algebraMap_apply R P T]
    rw [IsLocalization.lift_eq]
    exact MvPolynomial.eval₂Hom_C ..
  · rw [IsLocalization.lift_eq]
    exact MvPolynomial.eval₂Hom_X' ..


lemma twice (a : R →+* S) (b : S →+* k) (x : X.Func) :
    (X.bc a).funcBc b (X.funcBc a x) = X.funcBc (b.comp a) x :=
  func_ext fun _ => by simp; exact (X.eval_funcBc (b.comp a) _ x).symm

lemma wt_smul (a : R →+* S) (r : R) (x : X.Func) :
    X.funcBc a (r • x) = a r • X.funcBc a x := (liftFunc X a).map_smulₛₗ ..

lemma span_back (G : Gate X) [Algebra R S] [Module.Flat R S] (b : S →+* k)
    (x : (X.bc (algebraMap R S)).Func) :
    (X.bc _).funcBc b x ∈ Submodule.span k (Set.range (X.funcBc (b.comp (algebraMap R S)))) := by
  obtain ⟨x,rfl⟩ := G.flat_func.2 x
  induction x with
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | tmul s y =>
    rw [extend_tmul,wt_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,(twice _ _ y).symm⟩)

lemma span_idem [IsNoetherianRing R] (hf : X.FiniteP) (f : R →+* k)
    (x : (X.bc f).Func) (hx : IsIdempotentElem x) :
    x ∈ Submodule.span k (Set.range (X.funcBc f)) := by
  obtain ⟨u,hu⟩ := hf
  let G := Twist.gate u hu
  choose t c eq using fun i => span_aff (X := (G.arm i).obj) f (((G.arm i).ι.bc f).pullFun x)
  obtain ⟨T,_,_,b,_,_,bl,_,rfl,d,hd⟩ := ribbon f (fun j : Σ i, t i => c j.1 j.2)
  let a := algebraMap R T
  let := b.toAlgebra
  have : IsLocalHom (algebraMap T k) := bl
  let y i := ∑ j : t i, d ⟨i,j⟩ • (G.arm i).obj.funcBc a j
  obtain ⟨z,hz⟩ := tape _ (Twist.shuttle (u.bc a) (prop_bc (@IsFinite) u hu a)) x hx y (fun i => by
    suffices ((G.arm i).obj.bc a).funcBc b (y i) = _ by exact this
    simp only [y,map_sum,wt_smul,hd,twice]
    exact eq i)
  exact hz ▸ span_back G b z


open TensorProduct

def pour (X : Sch R) (S : Type) [CommRing S] [Algebra R S] :
    S ⊗[R] X.Func →ₐ[S] (X.bc (algebraMap R S)).Func := by
  let L := (X.bc (algebraMap R S)).Func
  letI := ((algebraMap S L).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S L := .of_algebraMap_eq' rfl
  exact Algebra.TensorProduct.lift (Algebra.ofId S L)
    { X.funcBc (algebraMap R S) with commutes' := X.funcBc_char _ }
    (fun _ _ => Commute.all ..)

lemma pour_tmul [Algebra R S] (s : S) (x : X.Func) :
    pour X S (s ⊗ₜ x) = s • X.funcBc (algebraMap R S) x := by
  rw [Algebra.smul_def]; rfl

lemma spec_tm [Algebra R S] {f : R →+* k} (b : S →+* k) (h : b.comp (algebraMap R S) = f)
    (s : S) (x : X.Func) :
    X.specializeFunc b h (pour X S (s ⊗ₜ x)) = b s • X.funcBc f x := by
  subst f
  erw [specializeFunc_rfl,pour_tmul,wt_smul,twice]

lemma et [Algebra R S] [Algebra.Etale R S] : Etale (spMap (algebraMap R S)) := by
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

lemma finite_func [IsNoetherianRing R] (h : X.FiniteP) : Module.Finite R X.Func :=
  let ⟨u,hu⟩ := h; (Twist.shuttle u hu).finite_func

lemma clopen [IsNoetherianRing R] [IsAlgClosed k] (hf : X.FiniteP) (f : R →+* k)
    (x : (X.bc f).Func) (hx : IsIdempotentElem x) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k) (h : b.comp a = f),
      Etale (spMap a) ∧
      ∃ y : (X.bc a).Func, IsIdempotentElem y ∧ X.specializeFunc b h y = x := by
  let := f.toAlgebra
  have hp : Submodule.span k (Set.range (X.funcBc f)) ≤ LinearMap.range (pour X k).toLinearMap :=
    Submodule.span_le.mpr (by
      rintro _ ⟨z,rfl⟩
      exact ⟨1 ⊗ₜ z,(pour_tmul _ _).trans (one_smul _ _)⟩)
  obtain ⟨e,he⟩ := hp (span_idem hf f x hx)
  change pour X k e = x at he
  have := finite_func hf
  obtain ⟨T,_,_,_,b,i,hi,see⟩ := Moon.FiberCut.cut_nonzero e
  have h : b.toRingHom.comp (algebraMap R T) = f := RingHom.ext fun _ => b.commutes _
  refine ⟨T,_,_,_,h,et,pour X T i, hi.map _, ?_⟩
  let w := X.specializeFunc b.toRingHom h
  have hy : IsIdempotentElem (w (pour X T i)) := (hi.map _).map _
  have := finite_func (hf.bc f)
  refine eq_of_isNilpotent_sub_of_isIdempotentElem hy hx (Moon.FiberCut.nilpotent_of_zero
    (K := k) _ fun u => ?_)
  let v : X.Func →ₐ[R] k :=
    { u.toRingHom.comp (X.funcBc f) with
      commutes' := fun r =>
        show u (X.funcBc f _) = f r by simp }
  have e1 (z : k ⊗[R] X.Func) :
      Moon.FiberCut.read (AlgHom.id R k) v z = u (pour X k z) := by
    induction z with
    | add z z' hz hz' => rw [map_add,map_add,map_add,hz,hz']
    | tmul => rw [Moon.FiberCut.read_tmul,pour_tmul,map_smul]; rfl
  have e2 (z : T ⊗[R] X.Func) : Moon.FiberCut.read b v z = u (w (pour X T z)) := by
    induction z with
    | add z z' hz hz' => rw [map_add,map_add,map_add,map_add,hz,hz']
    | tmul => rw [Moon.FiberCut.read_tmul,spec_tm,map_smul]; rfl
  specialize see v
  rw [_root_.Set.mem_ofPred_eq,e1,e2,he] at see
  rw [map_sub,sub_eq_zero]
  change u (w _) = _
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hx.map u) with a|a <;>
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hy.map u) with d|d <;>
    simp [a,d] at see ⊢


open Polynomial

lemma power_unit [IsAlgClosed k] [Algebra k R] [Module.Finite k R]
    (m : ℕ) (hm : IsUnit (m : k)) (x : Rˣ) : ∃ y : Rˣ, y ^ m = x := by
  have n : m ≠ 0 := by rintro rfl; simp at hm
  have := IsArtinianRing.of_finite k R
  let q := (IsArtinianRing.quotNilradicalEquivPi R)
  let a := Ideal.Quotient.mk (nilradical R)
  have (I : MaximalSpectrum R) : ∃ y, y ^ m = q (a x) I := by
    obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := k)).2 (q (a x) I)
    obtain ⟨r,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero n)
    exact ⟨_, (map_pow _ _ _).symm.trans hz⟩
  choose y hy using this
  obtain ⟨w,hw⟩ := q.surjective y
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective w
  have s : IsNilpotent (b ^ m - x) := by
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    apply q.injective
    rw [map_pow,map_pow,hw]
    exact funext hy
  have u : IsUnit b := (isUnit_pow_iff n).mp (by
    simpa using s.isUnit_add_left_of_commute x.isUnit (Commute.all ..))
  let p := Polynomial.X ^ m - C (x : R)
  have e : IsNilpotent (aeval b p) := by simpa [p] using s
  have d : IsUnit (aeval b (derivative p)) := by
    simpa [p,derivative_X_pow] using (hm.map (algebraMap k R)).mul (u.pow (m-1))
  obtain ⟨z,⟨-,h⟩,-⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero e d
  have ez : z ^ m = x := by simpa [p,sub_eq_zero] using h
  have : IsUnit z := (isUnit_pow_iff n).mp (by rw [ez]; exact x.isUnit)
  exact ⟨this.unit,Units.ext ez⟩

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
