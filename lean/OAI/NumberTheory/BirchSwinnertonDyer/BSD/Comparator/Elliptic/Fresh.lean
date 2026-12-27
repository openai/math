module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.EllipticCounts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.EulerProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AVEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteCalculation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chevalley
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AffineGroupsDecomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Wing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Node

/-!
Agreement of Euler products. The neutral special fiber is isomorphic
to the smooth locus group of any minimal equation. In dimension one,
the Euler polynomial is determined by neutral properness and point count.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common Cubic AlgebraicGeometry CategoryTheory Polynomial

section low
variable {k : Type} [Field k] [Finite k]
variable (ℓ : Nat.Primes) [NeZero (Nat.cast ℓ.val : k)]

omit [Finite k] in
private lemma torus (T : GS k) [T.IsTorus] :
    Module.finrank ℚ_[ℓ] (T.Vp ℓ) = T.dim := by
  obtain ⟨n,⟨b⟩⟩ := GS.TorusBasis.nonempty_some T
  rw [Module.finrank_eq_card_basis (b.basis ℓ),b.dim]

-- Argument from GS.finiteFactor_killed.
omit [Finite k] [NeZero (Nat.cast ℓ.val : k)] in
private lemma killed (U : GS k) {m : ℕ} (hm : m ≠ 0) (hk : m • 𝟙 U = 0) :
    Module.finrank ℚ_[ℓ] (U.Vp ℓ) = 0 := by
  have z := congrArg (fun x => x.onVp ℓ) hk
  rw [GS.onVp_nsmul,GS.onVp_id,GS.onVp_zero, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at z
  have : Subsingleton (U.Vp ℓ) := subsingleton_of_forall_eq 0 (fun x => by
    have e : (m : ℚ_[ℓ]) • x = 0 := DFunLike.congr_fun z x
    exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hm))
  exact Module.finrank_zero_of_subsingleton

variable (G : GS k) [G.IsSmooth] [G.FiniteType] [G.GeomConnected]

private lemma low_affine (ha : IsAffine G.scheme.left) :
    Module.finrank ℚ_[ℓ] (G.Vp ℓ) ≤ G.dim := by
  have pos : 0 < ringChar k := (CharP.char_is_prime k _).pos
  obtain ⟨T,U,_,_,_,_,_,⟨m,s⟩,⟨e⟩⟩ := GS.exists_torus_prod pos G ha
  have v : G.Vp ℓ ≃ₗ[ℚ_[ℓ]] T.Vp ℓ × U.Vp ℓ :=
    (GS.isoVp ℓ e).toLinearEquiv.trans (GS.prodVp ℓ T U).toLinearEquiv
  rw [v.finrank_eq, Module.finrank_prod, torus, killed ℓ U (pow_ne_zero m pos.ne') s,
    GS.dim_iso e,GS.dim_prod]
  omega

private lemma low (np : ¬ IsProper G.scheme.hom) (d : G.dim = 1) :
    Module.finrank ℚ_[ℓ] (G.Vp ℓ) ≤ 1 := by
  obtain ⟨L,A,i,q,_,_,ha,h,_⟩ := G.exists_chevalley
  have := h.isSmooth
  have r : L.dim ≠ 0 := by
    intro k
    have := L.finiteFree_iff_finite.mp (L.dim_zero_iff.mp k)
    exact np (h.fpqc.extension (@IsProper) (by infer_instance) (by infer_instance))
  rw [h.dim] at d
  have a : A.toGS.dim = 0 := by omega
  have : Subsingleton (A.Vp ℓ) := by
    apply (Module.finrank_zero_iff (R := ℚ_[ℓ])).mp
    rw [GS.finrank_Vp,a,mul_zero]
  have v : Function.Surjective (i.onVp ℓ) := fun x =>
    (h.exact_onVp ℓ x).mp (Subsingleton.elim ..)
  exact ((i.onVp ℓ).finrank_le_finrank_of_surjective v).trans
    ((low_affine ℓ L ha).trans (by omega))

private def Shape (G : GS k) (n : ℕ) (P : ℂ[X]) :=
  (IsProper G.scheme.hom → P.natDegree = 2 ∧ P.coeff 0 = (n : ℂ)⁻¹) ∧
  (¬ IsProper G.scheme.hom → P.natDegree ≤ 1)

private lemma shape_ff [Algebra ℚ_[ℓ] ℂ] (d : G.dim = 1) :
    Shape G (Nat.card k) ((G.ffGeo ℓ).charpoly.map (algebraMap ℚ_[ℓ] ℂ)) := by
  unfold Shape
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[ℓ] ℂ).injective,
    LinearMap.charpoly_natDegree]
  refine ⟨fun h => ?_,fun h => low ℓ G h d⟩
  have := G.isAV_of_proper
  obtain ⟨w⟩ := G.nonempty_avWeil
  have r := w.det (w.isRealization_Vp ℓ) (G.ffGeo_mul_arith ℓ)
  rw [d,pow_one] at r
  have b : Module.finrank ℚ_[ℓ] (G.Vp ℓ) = 2 := by rw [GS.finrank_Vp,d,mul_one]
  refine ⟨b,?_⟩
  rw [LinearMap.det_eq_sign_charpoly_coeff,b, neg_one_sq,one_mul] at r
  rw [Polynomial.coeff_map,r,map_inv₀,map_natCast]

end low

section proper
variable {k : Type} [Field k]

private lemma proper_iso {G H : GS k} (e : G ≅ H) (h : IsProper H.scheme.hom) :
    IsProper G.scheme.hom := by
  have := (GS.isIso_scheme_iff e.hom).mpr inferInstance
  rw [← Over.w e.hom.scheme]
  infer_instance

private lemma proper_cubic [Finite k] (W : WeierstrassCurve k) :
    IsProper (sm W).scheme.hom ↔ W.Δ ≠ 0 := by
  constructor
  · intro h bad
    have : IsProper ((incl W).scheme.left ≫ (space W).scheme.hom) := by
      rw [Over.w]
      exact h
    have := IsProper.of_comp (incl W).scheme.left (space W).scheme.hom
    have := space_integral W
    have ne : Nonempty (smSpace W).scheme.left :=
      ⟨(smSpace W).support (0 : (sm W).pt (.id k))⟩
    have cr : IsClopen (Set.range (incl W).scheme.left) :=
      ⟨(incl W).scheme.left.isClosedMap.isClosed_range, (incl W).scheme.left.opensRange.2⟩
    have : Surjective (incl W).scheme.left :=
      ⟨Set.range_eq_univ.mp (cr.eq_univ (Set.range_nonempty _))⟩
    have := (Sch.isIso_scheme_iff _).mp
      ((isIso_iff_isOpenImmersion_and_surjective (incl W).scheme.left).mpr
        ⟨inferInstance,inferInstance⟩)
    have bij := ((Sch.isIso_iff_app (incl W)).mp inferInstance (.id k)).2
    obtain ⟨x,y,d⟩ := Singular.exists_of_bad bad
    obtain ⟨e,u⟩ := Singular.iff_equation.mp d
    obtain ⟨P,hP⟩ := bij (Point.affine _ _ e)
    have r : (Point.affine _ _ e).Regular := hP ▸ P.prop
    exact u ((Point.regular_affine e).mp r)
  · intro h
    let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
    exact proper_iso (upgrade W) inferInstance

end proper

open AV.AVEulerImpl

private lemma shape_place (A : AV ℚ) (d : A.dim = 1) (v : FPlace ℚ) :
    Shape (A.locAV v).special.neutral v.q (A.euler v) := by
  obtain ⟨ℓ,h⟩ := exists_ne v.p
  let := padicComplex ℓ
  have := neZero_aux v ℓ h
  rw [(compatible A).eq_map_frobPoly _ _ h,
    (transfer A v ℓ ((A.locAV v).neutralRealization ℓ)).1,← v.card_localRes]
  exact shape_ff ℓ _ (by rw [AV.dim_special_neutral,dim_loc,d])

open scoped Classical

private lemma small (A : AV ℚ) (d : A.dim = 1) (p : Nat.Primes) :
    Small p (A.euler (ratPlace p)) :=
  ⟨(compatible A).good.monic _, by simpa [d] using degree A (ratPlace p),
   (compatible A).good.root_le _⟩

private lemma apply_place (A : AV ℚ) (d : A.dim = 1) (p : Nat.Primes)
    (W : WeierstrassCurve (LocalRes (ratPlace p).Completion))
    (e : sm W ≅ (A.locAV (ratPlace p)).special.neutral) :
    (BSD.Comparator.Elliptic.count W).map (algebraMap ℤ ℂ) =
      inflate p (A.euler (ratPlace p)) := by
  have s := shape_place A d (ratPlace p)
  apply count_eq_inflate W p (ratPlace p).card_localRes _ (small A d p)
  · rw [AV.AVEulerImpl.count, d, pow_one]
    have ce := Nat.card_congr (((toSm W (.id _)).trans (GS.isoPt e _)).toEquiv)
    exact congrArg (fun n : ℕ => (n : ℂ) / p.val) ce.symm
  · intro h
    exact s.1 (proper_iso e.symm ((proper_cubic W).mpr h))
  · intro h
    exact s.2 fun pr => (proper_cubic W).mp (proper_iso e pr) h

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem count_inflate (A : AV ℚ) (e : grp E ≅ A.toGS) (p : Nat.Primes)
    {P : ℤ[X]} (h : FromReduction ℤ_[p] (E.baseChange ℚ_[p]) P) :
    P.map (algebraMap ℤ ℂ) = inflate p (A.euler (ratPlace p)) := by
  obtain ⟨W,c,h,m,f⟩ := h
  let i := algebraMap ℚ ℚ_[p]
  let W₁ := W.map (algebraMap ℤ_[p] ℚ_[p])
  have t : c • E.map i = W₁ := h.symm
  have : W₁.IsElliptic := by rw [← t]; infer_instance

  let B := A.locAV (ratPlace p)
  let v : grp W₁ ≅ B.toGS := Change.iso c t ≪≫ (GS.baseChange i).mapIso e
  let M : GroupModel ℤ_[p] (A.toGS.bc i) := B.localNeron
  have : M.scheme.FiniteType := inferInstanceAs B.localNeron.scheme.FiniteType
  obtain ⟨u⟩ := reduction_neutral (W := W) (M := M) m B.localNeron_spec v (IsLocalRing.residue _)
  rw [f]
  exact apply_place A ((GS.dim_iso e).symm.trans (Cubic.dim E)) p _ u

theorem comparison (A : AV ℚ) (e : grp E ≅ A.toGS) (s : ℂ) (hs : 3/2 < s.re) :
    LSeriesSummable ((↑) ∘ E.LFunction) s ∧ E.LSeries s = A.L s :=
  euler_product E (fun p => A.euler (ratPlace p)) (small A ((GS.dim_iso e).symm.trans (Cubic.dim E)))
    (fun p => count_inflate E A e p (factor_fromReduction E p)) s hs

theorem invariant (c : WeierstrassCurve.VariableChange ℚ) (s : ℂ) (hs : 3/2 < s.re) :
    E.LSeries s = (c • E).LSeries s :=
  (comparison E (ec E).toAV (Iso.refl _) s hs).2.trans
    (comparison _ (ec E).toAV (Change.iso c rfl) s hs).2.symm

open BSDSpec.Elliptic

lemma point_inflate (A : AV ℚ) (e : grp E ≅ A.toGS) (p : Nat.Primes)
    (W : WeierstrassCurve ℤ) (h : W.baseChange ℚ = E) (m : Minimal E) :
    pointPolynomial W p = inflate p (A.euler (ratPlace p)) := by
  let U := W.baseChange (ZMod p)
  have pc : pointPolynomial W p =
      (BSD.Comparator.Elliptic.count U).map (algebraMap ℤ ℂ) := by
    simp only [pointPolynomial,BSD.Comparator.Elliptic.count,U]
    split <;> simp [Nat.card_eq_fintype_card]
  rw [pc]
  apply count_inflate E A e
  let V := W.baseChange ℤ_[p]
  have g : V.baseChange ℚ_[p] = E.baseChange ℚ_[p] := by
    rw [← h]
    unfold V WeierstrassCurve.baseChange
    rw [W.map_map,W.map_map,Subsingleton.elim ((algebraMap ℤ_[p] _).comp _) ((algebraMap ℚ _).comp _)]
  refine ⟨V, 1, by rw [one_smul,g], g.symm ▸ m p, ?_⟩
  rw [count_map (V.map _) PadicInt.residueField]
  unfold U V WeierstrassCurve.baseChange
  rw [W.map_map,W.map_map]
  congr 2
  exact Subsingleton.elim ..

private lemma int_of_local {x : ℚ}
    (h : ∀ p : Nat.Primes, ∃ y : ℤ_[p], algebraMap ℚ ℚ_[p] x = y) :
    algebraMap ℤ ℚ x.num = x := by
  rw [eq_intCast,← Rat.den_eq_one_iff]
  by_contra ne
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd ne
  have : Fact q.Prime := ⟨hq⟩
  let p : Nat.Primes := ⟨q,hq⟩
  obtain ⟨y,hy⟩ := h p
  rw [eq_ratCast] at hy
  have u := PadicInt.isUnit_den (p := p) x (by rw [hy]; exact y.prop)
  have v := u.map PadicInt.toZMod
  rw [map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr d] at v
  exact v.ne_zero rfl

omit [E.IsElliptic] in
lemma integral_model (m : Minimal E) :
    ∃ W : WeierstrassCurve ℤ, W.baseChange ℚ = E := by
  have lift (p : Nat.Primes) :
      ∃ V : WeierstrassCurve ℤ_[p], E.baseChange ℚ_[p] = V.baseChange ℚ_[p] := by
    have := m p
    rw [← WeierstrassCurve.isIntegral_iff]
    infer_instance
  refine ⟨⟨E.a₁.num,E.a₂.num,E.a₃.num,E.a₄.num,E.a₆.num⟩, ?_⟩
  ext <;> apply int_of_local <;> intro p <;> obtain ⟨V,h⟩ := lift p
  · exact ⟨V.a₁,congrArg WeierstrassCurve.a₁ h⟩
  · exact ⟨V.a₂,congrArg WeierstrassCurve.a₂ h⟩
  · exact ⟨V.a₃,congrArg WeierstrassCurve.a₃ h⟩
  · exact ⟨V.a₄,congrArg WeierstrassCurve.a₄ h⟩
  · exact ⟨V.a₆,congrArg WeierstrassCurve.a₆ h⟩

theorem point_counts : PointCounts := by
  intro E _ m
  refine ⟨integral_model E m,?_⟩
  intro W h s hs
  let A := (ec E).toAV
  have g := (compatible A).good
  have z : -1/2 + 1 < (s - 1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  rw [(comparison E A (Iso.refl _) s hs).2]
  refine ⟨(g.hasProd_L z).congr_fun ?_,g.L_ne_zero z⟩
  intro p
  change _ = (A.euler.D (ratPlace p) (s - 1))⁻¹
  rw [point_inflate E A (Iso.refl _) p W h m,inflate,eval_comp,eval_mul,eval_C,eval_X,Euler.D]
  change _ = ((A.euler (ratPlace p)).reverse.eval ((p.val : ℂ)^(-(s-1))))⁻¹
  rw [show -(s-1) = 1 + -s by ring,
    Complex.cpow_add _ _ (by exact_mod_cast p.prop.ne_zero), Complex.cpow_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
