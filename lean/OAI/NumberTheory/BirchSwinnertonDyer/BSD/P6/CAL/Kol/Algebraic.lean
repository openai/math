module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Star
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AnalyticHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.LieHomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap

/-!
# Descending CM and products to algebraic points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
structure Loom where
  M : Marks Ω
  J : AddMonoid.End (C.pts Ω)
  trace : M.TraceRule J
  plus {g : Γ} (hg : scene.χ g = 1) (P) : g • J P = J (g • P)
  minus : MinusSeven scene

private abbrev Endo (K : Type) [Field K] [Algebra ℚ K] := C.toGS.HomOver C.toGS K

private lemma desc0 (i : Ω →+* ℂ) (j : ℚ →+* ℂ)
    (e : i.comp (algebraMap ℚ Ω) = j)
    (u : (C.toAV.bc j).Hom (C.toAV.bc j)) :
    ∃ J : Endo Ω, J.bcMap i e = u := by
  subst j
  let A := C.bc (algebraMap ℚ Ω)
  exact AV.hom_desc_ac A A i u

variable {K F' : Type} [Field K] [Algebra ℚ K] [Field F'] [Algebra ℚ F']

private abbrev dial (K : Type) [Field K] [Algebra ℚ K] := dtOver (auxCurve ℚ) K

private def coeff (j : Endo K) : K :=
  dial K (j.lie ((dial K).symm 1))

private lemma coeff_lie (j : Endo K) (x) : j.lie x = coeff j • x := by
  apply (dial K).injective
  rw [map_smul, smul_eq_mul, mul_comm]
  have e : dial K x • ((dial K).symm 1) = x :=
    (dial K).injective (by rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one])
  unfold coeff
  rw [← smul_eq_mul, ← map_smul, ← map_smul j.lie, e]

private lemma coeff_map (j : Endo K) (i : K →ₐ[ℚ] F') :
    coeff (j.mapOver i) = i (coeff j) := by
  have h (x) : dial F' (C.lieMapOver i x) = i (dial K x) :=
    dtOver_map _ _ i.comp_algebraMap x
  have e : C.lieMapOver i ((dial K).symm 1) = (dial F').symm 1 :=
    (dial F').injective (by rw [h]; simp)
  unfold coeff
  rw [← e, j.mapOver_lie, h]

private lemma get_J (a : ℂ) (ha : ∀ v, C.expOver ℂ v = 0 → C.expOver ℂ (a • v) = 0) :
    ∃ J : Endo Ω, qbarComplex (coeff J) = a := by
  let X := C.bc (algebraMap ℚ ℂ)
  obtain ⟨j,hj⟩ := X.hom_of_lattice X (a • LinearMap.id) (fun x hx ↦ (X.mem_lattice _).mpr (by
    rw [LinearMap.smul_apply, LinearMap.id_apply]; exact ha x hx))
  obtain ⟨J,rfl⟩ := desc0 _ _ qbarComplex.comp_algebraMap j
  refine ⟨J,?_⟩
  rw [← coeff_map, coeff]
  change (J.mapOver qbarComplex).lie = _ at hj
  rw [hj]
  change dial ℂ (a • (dial ℂ).symm 1) = a
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

private lemma movie (J : Endo Ω) (i : Ω →ₐ[ℚ] ℂ) (v) :
    (J.mapOver i).onBase (C.expOver ℂ v) = C.expOver ℂ (i (coeff J) • v) := by
  rw [← coeff_map, ← coeff_lie]
  exact (J.mapOver i).app_exp v

private lemma arch (J : Endo Ω) (i : Ω →ₐ[ℚ] ℂ)
    {P v} (h : C.mapPts i P = C.expOver ℂ v) :
    C.mapPts i (J.onBase P) = C.expOver ℂ (i (coeff J) • v) := by
  rw [← J.mapOver_naturality, h, movie]

private lemma conjugate (J : Endo Ω) {g : Γ} {P v}
    (h : C.mapPts qbarComplex (g • P) = C.expOver ℂ v) :
    C.mapPts qbarComplex (g • J.onBase P) = C.expOver ℂ (qbarComplex (g (coeff J)) • v) := by
  have e : coeff (J.gal g) = g (coeff J) := coeff_map J g.toAlgHom
  rw [← J.gal_naturality, arch _ _ h, e]

private lemma plus (J : Endo Ω) (hs : coeff J ^ 2 + coeff J + 2 = 0)
    {g : Γ} (hg : scene.χ g = 1) (P) :
    g • J.onBase P = J.onBase (g • P) := by
  apply C.mapPts_injective qbarComplex
  obtain ⟨v,h⟩ := C.surjective_expOver_complex (C.mapPts qbarComplex (g • P))
  rw [conjugate J h.symm, fixed_root hs hg, arch J _ h.symm]

private def minus (J : Endo Ω) (hs : coeff J ^ 2 = -7) : MinusSeven scene where
  δ := coeff J
  sq := hs
  fixed _ := fixed_discr hs
  cm := {
    ne_zero := by decide
    B := J.onBase
    sq P := by
      apply C.mapPts_injective qbarComplex
      obtain ⟨v,h⟩ := C.surjective_expOver_complex (C.mapPts qbarComplex P)
      rw [arch J _ (arch J _ h.symm), ← mul_smul, ← sq, ← map_pow, hs,
        map_neg, map_ofNat, map_zsmul, ← h]
      rw [show (-7 : ℂ) = ((-7 : ℤ) : ℂ) by norm_num, Int.cast_smul_eq_zsmul, map_zsmul]
    anti g hg P := by
      apply C.mapPts_injective qbarComplex
      obtain ⟨v,h⟩ := C.surjective_expOver_complex (C.mapPts qbarComplex (g • P))
      rw [conjugate J h.symm, gal_discr hs, hg, map_neg, arch J _ h.symm]
      simp }

private lemma also (a : ℂ) (hs : a^2+a+2=0)
    (ha : ∀ v, C.expOver ℂ v = 0 → C.expOver ℂ (a • v) = 0) :
    Nonempty (MinusSeven scene) := by
  obtain ⟨J,h⟩ := get_J (2*a+1) fun v hv ↦ by
    rw [add_smul, one_smul, map_add, hv, add_zero, mul_smul, two_smul, map_add, ha v hv, add_zero]
  refine ⟨minus J ((show Function.Injective qbarComplex from qbarComplex.injective) ?_)⟩
  rw [map_pow, h, map_neg, map_ofNat]
  linear_combination 4 * hs

private lemma inj : Function.Injective qbarComplex := qbarComplex.injective

private lemma reflect {a : Ω} {b} (he : qbarComplex a = b) (hb : b^2+b+2=0) :
    a^2+a+2=0 := inj (by rw [map_add,map_add,map_pow,map_ofNat,he,hb,map_zero])

private abbrev π := C.mapPts qbarComplex

private lemma mark {P} {n} [NeZero n] (h : addOrderOf P = n) :
    ∃ p, π p = P ∧ addOrderOf p = n := by
  obtain ⟨p,hp⟩ := (C.bijective_ntors_map _ qbarComplex.comp_algebraMap n).2
    ⟨P, addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)⟩
  have e : π p = P := congrArg Subtype.val hp
  refine ⟨p,e,?_⟩
  rwa [← addOrderOf_injective π (C.mapPts_injective _), e]

private lemma marks (N : Marks ℂ) {a} (ha : qbarComplex a = N.eta) :
    ∃ M : Marks Ω, ∀ P, qbarComplex (M.ratio P) = N.ratio (π P) := by
  obtain ⟨o,eo,ho⟩ := mark N.ord_old
  obtain ⟨f,ef,hf⟩ := mark N.ord_fresh
  obtain ⟨k,ek,hk⟩ := mark N.ord_half
  let u := (x o-1)/2
  have hu : qbarComplex u = N.u := by
    unfold u
    rw [map_div₀,map_sub,← x_mapPts,eo,N.x_old,map_one,map_ofNat]
    ring
  have xo : x o = 2*u+1 := by unfold u; ring
  have xf : x f = -(2*u+1) := inj (by
    rw [← x_mapPts,ef,N.x_fresh,map_neg,map_add,map_mul,map_ofNat,hu,map_one])
  have xk : x k = (2*u+1)*(-(2*u^2)-1) := inj (by
    rw [← x_mapPts,ek,N.x_half,map_mul,map_add,map_mul,map_one,map_sub,map_neg,map_mul,map_pow,
      map_ofNat,hu,map_one])
  refine ⟨⟨u,a,reflect hu N.root, reflect ha N.poly,o,f,k,ho,hf,hk,xo,xf,xk⟩, fun P ↦ ?_⟩
  dsimp only [Marks.ratio]
  simp only [map_div₀,map_sub,← x_mapPts,map_add,eo,ef,ek]

private lemma point {a b : Ω} {P : E4.pts ℂ} (hp : P ≠ 0)
    (ha : x P = qbarComplex a) (hb : y P = qbarComplex b) :
    ∃ p, E4.mapPts qbarComplex p = P ∧ p ≠ 0 ∧ x p = a ∧ y p = b := by
  have h : b^2=a^3+4*a := inj (by rw [map_pow,map_add,map_pow,map_mul,map_ofNat,← hb,← ha,eqnE4])
  refine ⟨pt4 a b h, xy_ext ?_ hp ?_ ?_, pt4_ne _,x_pt4 _,y_pt4 _⟩
  · exact (map_ne_zero_iff _ (E4.mapPts_injective _)).mpr (pt4_ne _)
  · rw [x_mapPts,x_pt4,ha]
  · rw [y_mapPts,y_pt4,hb]

lemma commute_iter {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {J : AddMonoid.End A} {I : AddMonoid.End B} {f : A → B}
    (h : ∀ x, f (J x) = I (f x)) (k : ℕ) (x : A) :
    f ((J^k) x) = (I^k) (f x) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ']
    exact (h _).trans (congrArg I ih)

private lemma bears {M : Marks Ω} {N : Marks ℂ}
    (hr : ∀ P, qbarComplex (M.ratio P) = N.ratio (π P))
    {J : AddMonoid.End (C.pts Ω)} {I : AddMonoid.End (C.pts ℂ)}
    (hc : ∀ x, π (J x) = I (π x))
    {l m : ℕ} [NeZero l] [NeZero m] {D D' P}
    (h : N.Bears I l m (π D) (π D') P) :
    ∃ p, E4.mapPts qbarComplex p = P ∧ M.Bears J l m D D' p := by
  have hs (k) : qbarComplex (M.s J l m D D' k) = N.s I l m (π D) (π D') k := by
    simp_rw [Marks.s,map_neg,map_prod,hr,commute_iter hc,map_add,map_nsmul]
  have ht (k) : qbarComplex (M.t J l m D D' k) = N.t I l m (π D) (π D') k := by
    rw [Marks.t,map_div₀,map_mul,map_add,map_one,map_ofNat,hs,hs]; rfl
  have hx := h.xval
  have hy := h.yval
  rw [← ht, ← map_ofNat qbarComplex 2, ← map_div₀] at hx
  rw [← ht, ← ht, ← map_mul, ← map_ofNat qbarComplex 4, ← map_div₀] at hy
  obtain ⟨p,e,hp,xa,yb⟩ := point h.nonzero hx hy
  exact ⟨p,e,inj (by rw [map_pow,ht,hs,h.sq0]), inj (by rw [map_pow,ht,hs,h.sq1]),hp,xa,yb⟩

lemma loom (H : ProductRule) : Nonempty Loom := by
  obtain ⟨N,h,T⟩ := H
  obtain ⟨J,he⟩ := get_J _ h
  obtain ⟨M,hr⟩ := marks N he
  obtain ⟨D⟩ := also _ N.poly h
  refine ⟨⟨M,J.onBase,?_,plus J (reflect he N.poly),D⟩⟩
  let I : AddMonoid.End (C.pts ℂ) := (J.mapOver qbarComplex).onBase
  have hI := T I fun v ↦ by rw [← he]; exact movie ..
  intro ℓ _ m _ hl hf hm co r hord hd R hR
  have iπ : Function.Injective π := C.mapPts_injective _
  obtain ⟨f,hf,hz⟩ := hI ℓ m hl hf hm co (fun i ↦ π (r i))
    (fun i ↦ (addOrderOf_injective π iπ _).trans (hord i))
    (fun i j k e ↦ hd i j k (iπ ((map_nsmul ..).trans e)))
    (π R) ((addOrderOf_injective π iπ _).trans hR)
  have hc (x) : π (J.onBase x) = I (π x) := (J.mapOver_naturality qbarComplex x).symm
  choose F hF hB using fun i ↦ bears hr (J := J.onBase) hc (hf i)
  refine ⟨F,hB,E4.mapPts_injective qbarComplex ?_⟩
  rw [map_sum,map_zero]
  simp_rw [hF]
  exact hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
