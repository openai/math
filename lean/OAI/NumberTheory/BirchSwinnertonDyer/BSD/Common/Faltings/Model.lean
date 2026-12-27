module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Estimate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# From finite-free group scheme to weight bound and trace bound

Evaluate a basis of the coordinate ring integral model as a basis of
functions on points, giving a Frame (`frame`). Apply over ℚ via a
model of the p-torsion: at good primes for the inertia result
(`tame_weights`), and with the specified model and p-adic
embedding for the trace result (`norm_sq_trace_le`).
-/


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open Filter Function CategoryTheory
open scoped LocalNorm LocalIntAlgebra
open BSD.Modular

private lemma eval_bijective {k V : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Finite V] (G : GS k) [G.FiniteFree] (x : V ≃ G.pts k) :
    Bijective (AlgHom.pi fun v => G.evalPts (x v)) := by
  let := Fintype.ofFinite V
  let t := AlgHom.pi fun v => G.evalPts (x v)
  let a v := (Pi.evalAlgHom k (fun _ : V => k) v).comp t.range.val
  have inj : Injective a := by
    intro u v h
    exact x.injective (GS.eval_injective (RingHom.ext fun f =>
      DFunLike.congr_fun h (t.rangeRestrict f)))
  have e : Module.finrank k (V → k) = Nat.card V := by
    rw [Module.finrank_pi, Nat.card_eq_fintype_card]
  have h : Surjective t.toLinearMap :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      ((Submodule.finrank_le _).antisymm (e.le.trans
        ((Nat.card_le_card_of_injective _ inj).trans (card_algHom_le_finrank ..)))))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (G.card_pts_charZero.symm.trans ((Nat.card_congr x).symm.trans e.symm))).mpr h, h⟩

private lemma basis_bc {R S ι : Type} [CommRing R] [CommRing S]
    (X : Sch R) [X.Aff] (b : Module.Basis ι R X.Func) (a : R →+* S) :
    ∃ c : Module.Basis ι S (X.bc a).Func, ∀ i, c i = X.funcBc a (b i) := by
  let := a.toAlgebra
  refine ⟨(Algebra.TensorProduct.basis S b).map (X.tensorFuncBc S).toLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact (X.tensorFuncBc_tmul S 1 (b i)).trans (one_smul S _)

private lemma basis_field {R k ι V : Type} [CommRing R] [Field k] [IsAlgClosed k] [CharZero k]
    [Finite V] (G : GS R) [G.FiniteFree] (b : Module.Basis ι R G.Func)
    (a : R →+* k) (x : V ≃ G.pt a) :
    ∃ c : Module.Basis ι k (V → k), ∀ i v, c i v = G.eval (x v) (b i) := by
  obtain ⟨d, hd⟩ := basis_bc G.space b a
  refine ⟨d.map (AlgEquiv.ofBijective _ (eval_bijective (G.bc a) x)).toLinearEquiv,
    fun i v => ?_⟩
  rw [Module.Basis.map_apply, hd]
  exact Sch.eval_funcBc (b := algebraMap k k) (X := G.space) a (x v) (b i)

abbrev Z (p : Nat.Primes) := LocalInt ℚ_[p]
def toK (p : Nat.Primes) : Z p →+* K p :=
  (algebraMap _ (K p)).comp (algebraMap _ ℚ_[p])

lemma comp_toK {p : Nat.Primes} (σ : Iq p) :
    σ.val.toRingHom.comp (toK p) = toK p :=
  RingHom.ext fun _ => σ.val.commutes _

private lemma frame {p : Nat.Primes} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (ρ : Rep p V) (G : GS (Z p)) [G.FiniteFree]
    (x : V ≃+ G.pt (toK p))
    (hx : ∀ σ v, x (ρ σ v) = G.map _ (comp_toK σ) (x v)) :
    let H := G.bc (algebraMap _ (O p))
    ∃ (ι : Type) (_ : Fintype ι) (A : Frame ρ ι), ∀ f : H.Func, ∀ i,
      ‖A.b.repr (fun v => H.eval (f := algebraMap _ (K p)) (x v) f) i‖ ≤ 1 := by
  intro H
  let y : V ≃+ H.pts (K p) := x
  let b := Module.finBasis (Z p) G.Func
  obtain ⟨d, hd⟩ := basis_bc G.space b (algebraMap _ (O p))
  obtain ⟨c, hc⟩ := basis_field H d _ y.toEquiv
  change ∀ i v, c i v = H.eval (y v) (d i) at hc
  have hv (i v) : c i v = G.eval (x v) (b i) := by
    rw [hc, hd]
    exact Sch.eval_funcBc (X := G.space) (b := algebraMap _ (K p)) _ (y v) (b i)
  have integral (f : H.Func) (i) : ‖c.repr (fun v => H.eval (y v) f) i‖ ≤ 1 := by
    have e : (fun v => H.eval (y v) f) =
        ∑ j, algebraMap _ (K p) (d.repr f j) • c j := by
      ext v
      change H.evalPts (y v) f = _
      conv_lhs => rw [← d.sum_repr f, map_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, hc, map_smul]
      exact Finset.sum_congr rfl (fun _ _ => Algebra.smul_def _ _)
    rw [e, c.repr_sum_self]
    exact (d.repr f i).prop
  refine ⟨_, inferInstance, ⟨c, ?_, ?_, ?_⟩, integral⟩
  · intro i v
    rw [hv]
    exact Bore.norm_eval_le_one (b := algebraMap _ (O p)) rfl _ _ _
  · intro i σ v
    rw [hv, hv, hx, GS.eval_map_apply]
    rfl
  · intro v i j
    let e := Bore.intEquiv (a := algebraMap _ (K p)) (b := algebraMap (O p) (O p)) rfl H
    let u := e (y v)
    have he : H.map (algebraMap _ (K p)) rfl u = y v := e.symm_apply_apply _
    have eq : (fun z => c i (z + v)) =
        fun z => H.space.eval (y z) ((H.translate u).pullFun (d i)) := by
      funext z
      erw [Sch.eval_pullFun, H.translate_app, he, hc, map_add]
    rw [eq]
    exact integral ..

section
variable (A : AV ℚ) (p : Nat.Primes)

private def act : Rep p (A.Short p) where
  toFun σ := (A.ρₙ p ((ratPlace p).loc σ.val)).toLinearMap
  map_one' := by simp; rfl
  map_mul' σ τ := by rw [Subgroup.coe_mul, map_mul, map_mul]; rfl

private lemma lc_act : IsLocallyConstant (act A p) :=
  ((A.lc_ρₙ p).comp_continuous ((ratPlace p).loc.continuous.comp
    continuous_subtype_val)).comp LinearEquiv.toLinearMap

private lemma big (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  (Subtype.val_injective.tendsto_cofinite).eventually
    (Nat.cofinite_eq_atTop.symm ▸ eventually_gt_atTop n)

/-- At good primes obtain a frame from the Néron model. -/
private lemma good (h : A.GoodAt (ratPlace p)) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Frame (act A p) ι) := by
  let v := ratPlace p
  let M := (A.locAV v).localNeron
  have : (M.scheme.tors p).FiniteFree := h.good.finiteFree_tors p.prop.pos
  let e := (asIso M.generic).symm
  let y : A.Short p ≃+ (A.locAV v).Short p :=
    AddEquiv.ofBijective (ntors.map p (A.mapPts v.prolong)) (A.bijective_ntors_map _ _ _)
  let x : A.Short p ≃+ (M.scheme.tors p).pt (toK p) :=
    y.trans (GS.shortEquiv p e).toAddEquiv
  obtain ⟨ι, f, B, -⟩ := frame (act A p) (M.scheme.tors p) x (fun σ z => by
    have he : y (act A p σ z) = (A.locAV v).ρₙ p σ.val (y z) :=
      Subtype.ext (A.mapPts_galRestrict v.prolong σ.val z.val)
    change e.hom.short p (y _) = _
    rw [he]
    exact GS.short_ρₙ p e.hom σ.val (y z))
  exact ⟨ι, f, ⟨B⟩⟩

theorem tame_weights :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ τ : GalAbs ℚ_[p], Modular.IsTameGen τ →
      let σ := (ratPlace p).loc τ
      let D := (2 * A.dim).factorial
      let N := p.val ^ D - 1
      ∃ t : AlgebraicClosure (ZMod p), orderOf t = N ∧
        t ^ (N / (p.val - 1)) = algebraMap _ _ (cycMod ℚ p σ).val ∧
        ∀ x, (A.shortPoly p σ).IsRoot x →
          ∃ b : Multiset ℕ, b.card ≤ D ∧ x = (b.map fun i => t ^ (p.val ^ i)).prod := by
  have h : ∀ᶠ p : Nat.Primes in cofinite, A.GoodAt (ratPlace p) := A.eventually_goodAt
  filter_upwards [h, big 2, big (2 * A.dim)] with p hp hp2 hd τ hτ
  obtain ⟨L, hL, e⟩ := Radical.exists_of_gen _ (2 * A.dim).factorial_pos hτ
  obtain ⟨ι, f, ⟨B⟩⟩ := good A p hp
  dsimp only
  rw [← hL, ← e]
  exact ⟨L.ω L.τ, L.primitive.eq_orderOf.symm, by rw [cycMod_loc]; exact L.ω_cyclo _,
    B.roots hp2 L (lc_act A p)
      (by rw [hL, A.finrank_short]; exact fun _ => Nat.dvd_factorial)
      ((A.finrank_short p).symm ▸ hd) L.τ⟩

private lemma trace :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ {ι : Type} [Fintype ι] (B : Frame (act A p) ι)
      (S : Submodule (ZMod p) (A.Short p)) [Fintype S],
      (∀ σ, ∀ ⦃x⦄, x ∈ S → A.ρₙ p σ x ∈ S) →
      ∀ f, (∀ i, ‖B.b.repr f i‖ ≤ 1) →
        ‖∑ x : S, f x‖ ^ 2 ≤ ‖(Fintype.card S : K p)‖ := by
  filter_upwards [balance A, big 2, big (2 * A.dim)] with p hp hp2 hd ι _ B S _ h f hf
  let r := onSub (act A p) S (fun _ => h _)
  obtain ⟨n, hn, det, hb⟩ := B.trace hp2 r (lc_onSub _ _ _ (lc_act A p))
    (S.finrank_le.trans_lt ((A.finrank_short p).trans_lt hd))
    S.subtype Subtype.val_injective (fun _ _ => rfl)
  have d := hp S h n hn (by
    rintro _ ⟨σ, hσ, rfl⟩
    erw [cycMod_loc (ratPlace p) p σ]
    exact det ⟨σ, hσ⟩)
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_zmod, d, Nat.cast_pow, norm_pow, mul_comm 2, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb f hf) _

end

open AlgebraicGeometry

section
variable {R : Type} [CommRing R] (M : GS R)
    [M.IsSmooth] [M.GeomConnected] [IsProper M.scheme.hom]

omit [M.IsSmooth] [M.GeomConnected] in
private lemma proper {S : Type} [CommRing S] (i : R →+* S) : IsProper (M.bc i).scheme.hom :=
  MorphismProperty.of_isPullback (P := @IsProper) (M.space.isPullback_bc i)
    (inferInstance : IsProper M.scheme.hom)

private lemma fiber {k : Type} [Field k] (i : R →+* k) : (M.bc i).IsAV :=
  have := proper M i
  GS.isAV_of_proper _

-- Adapted from `AV.Good.finiteFree_tors`.
private lemma flat {p : Nat.Primes} (ψ : R →+* Z p) :
    ((M.bc ψ).tors p).FiniteFree := by
  let G := M.bc ψ
  have : IsProper G.scheme.hom := proper M ψ
  have hg : (G.bc (algebraMap _ ℚ_[p])).FiniteHeight :=
    have := fiber G (algebraMap _ ℚ_[p])
    GS.finiteHeight _
  have hs : (G.bc (IsLocalRing.residue _)).FiniteHeight :=
    have := fiber G (IsLocalRing.residue _)
    GS.finiteHeight _
  have : IsProper (G.tors p).scheme.hom :=
    have : IsProper ((p.val • 𝟙 G).scheme.left ≫ G.scheme.hom) := by
      rw [Over.w]; infer_instance
    FiniteHeight.tors_prop G p _ (.of_comp _ G.scheme.hom)
  have : Finite (G.tors p).scheme.left :=
    FiniteHeight.finite_tors_space ℚ_[p] G hg hs p.prop.pos
  have : LocallyQuasiFinite (G.tors p).scheme.hom :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr (fun _ => Set.toFinite _)
  change (G.tors p).FiniteFree
  exact Sch.of_finite_flat (.of_isProper_of_locallyQuasiFinite _)
    (FiniteHeight.flat_tors ℚ_[p] G hg hs p.prop.pos)

variable (i : R →+* ℚ) (p : Nat.Primes)

private lemma prolong {b : R →+* K p}
    (h : (ratPlace p).prolong.toRingHom.comp ((algebraMap _ _).comp i) = b) :
    Function.Bijective (ntors.map p (M.map _ h)) := by
  have := fiber M i
  subst b
  exact (M.bc i).bijective_ntors_map _ rfl _

omit [M.IsSmooth] [M.GeomConnected] [IsProper M.scheme.hom] in
private lemma intertwine {ψ₀ : R →+* Z p}
    (h : (ratPlace p).prolong.toRingHom.comp ((algebraMap _ _).comp i) = (toK p).comp ψ₀)
    (σ : Iq p) (x : (M.bc i).pts (AlgebraicClosure ℚ)) :
    M.map _ h ((show Gal(AlgebraicClosure ℚ/ℚ) from (ratPlace p).loc σ.val) • x : (M.bc i).pts (AlgebraicClosure ℚ)) =
      M.map _ (right_whisker ψ₀ (comp_toK σ)) (M.map _ h x) := by
  let τ := (ratPlace p).loc σ.val
  change M.map _ h (M.map τ.toRingHom (right_whisker i (RingHom.ext τ.commutes)) x) = _
  erw [M.map_map, M.map_map]
  exact M.map_congr (RingHom.ext ((Place.finite (ratPlace p)).loc_apply σ.val)) x

end

theorem norm_sq_trace_le {R : Type} [CommRing R] (M : GS R)
    [M.IsSmooth] [M.GeomConnected] [IsProper M.scheme.hom] (i : R →+* ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ψ₀ : R →+* LocalInt ℚ_[p],
    let K := AlgebraicClosure ℚ_[p]
    let O := LocalInt K
    let ψ := (algebraMap _ O).comp ψ₀
    let T := (M.bc ψ).tors p.val
    let κ := algebraMap O K
    T.space.FiniteFree ∧
      ∀ (y : AlgebraicClosure ℚ →ₐ[ℚ] K)
        (e : y.toRingHom.comp ((algebraMap _ _).comp i) = κ.comp ψ)
        (L : AddSubgroup ((M.bc i).pts (AlgebraicClosure ℚ))) [Fintype L],
      (∀ (σ : Gal(AlgebraicClosure ℚ/ℚ)) z, z ∈ L → σ • z ∈ L) →
      ∀ x : L → T.pt κ, (∀ z, (x z).val = M.map _ e z.val) →
      ∀ f : T.space.Func, ‖∑ z, T.space.eval (x z) f‖ ^ 2 ≤ ‖(Fintype.card L : K)‖ := by
  have := fiber M i
  let A : AV ℚ := ⟨M.bc i, fiber M i⟩
  filter_upwards [trace A] with p hp ψ₀ K' O' ψ T κ
  let G := (M.bc ψ₀).tors p
  have : G.FiniteFree := flat M ψ₀
  refine ⟨inferInstanceAs (G.bc (algebraMap _ O')).FiniteFree, ?_⟩
  intro y e L _ hL x hx f
  let v := ratPlace p
  have h : v.prolong.toRingHom.comp ((algebraMap _ _).comp i) = (toK p).comp ψ₀ :=
    (show (v.prolong.toRingHom.comp (algebraMap ℚ _)).comp i =
        (y.toRingHom.comp (algebraMap _ _)).comp i from
      congrArg (fun z => RingHom.comp z i) (Subsingleton.elim ..)).trans e
  let u : A.Short p ≃+ G.pt (toK p) :=
    AddEquiv.ofBijective _ (prolong M i p h)
  obtain ⟨ι, _, B, hB⟩ := frame (act A p) G u
    (fun σ z => Subtype.ext (intertwine M i p h σ z.val))
  let j : A.Short p →+ (M.bc i).pts (AlgebraicClosure ℚ) := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
  let S := AddSubgroup.toZModSubmodule p (L.comap j)
  let := Fintype.ofFinite S
  let g : A.Short p → K' := fun t => T.space.eval (f := κ) (u t) f
  have bound := hp B S (fun σ _ h => hL σ _ h) g (hB f)
  have n (F : Type) [Field F] : Normal F (AlgebraicClosure F) := inferInstance
  have : Normal ℚ (AlgebraicClosure ℚ) := n ℚ
  obtain ⟨τ, hτ⟩ := exists_gal_precomp (show AlgebraicClosure ℚ →ₐ[ℚ] K' from v.prolong) y
  have : M.Separated := ⟨M.model, inferInstanceAs (IsSeparated M.scheme.hom)⟩
  have inj := M.map_injective_sep v.prolong.injective h
  let q (z : L) := u.symm (x z)
  have val (z) : j (q z) = τ • z.val := by
    apply inj
    change (u (u.symm (x z))).val =
      M.map _ h (M.map _ (right_whisker i (RingHom.ext τ.commutes)) z.val)
    erw [u.apply_symm_apply, hx, M.map_map]
    exact M.map_congr (RingHom.ext hτ).symm _
  let E : L ≃ S :=
    { toFun z := ⟨q z, show j (q z) ∈ L from (val z).symm ▸ hL τ _ z.prop⟩
      invFun t := ⟨τ⁻¹ • j t.val, hL _ _ t.prop⟩
      left_inv z := Subtype.ext (show τ⁻¹ • j (q z) = z.val by rw [val, inv_smul_smul])
      right_inv t := Subtype.ext (Subtype.ext ((val _).trans (smul_inv_smul τ (j t.val)))) }
  have eq : ∑ z, T.space.eval (x z) f = ∑ t : S, g t := by
    refine Fintype.sum_equiv E _ _ fun z =>
      congrArg (fun w => T.space.eval (f := κ) w f) (u.apply_symm_apply _).symm
  rwa [eq, Fintype.card_congr E]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
