module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochChar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IsKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BarsottiWeil
import Mathlib.RingTheory.Flat.Localization

/-!
# Cartier extension columns

For a split semiabelian variety we describe the Tate twist of the dual
of its Tate module. First integrally,
then rationally by base change from the integral statement.
We construct lifts of the torus dual basis by
choosing division towers for the classifying points; their Galois
cocycles correspond by the Weil pairing to the Kummer cocycles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct BSD.ModuleTop

namespace BSD.Common

open GS

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace AV

variable (A : AV K) (q : ι → A.dual.pts K) (p : Nat.Primes)

/-- Lift of a torus character to the Tate module. -/
lemma bloch_t_column [NeZero (p.val : K)] (i : ι) :
    ∃ (z : (A.bloch q).Tp p →ₗ[ℤ_[p]] (Gm K).Tp p)
      (τ : GalAbs K → A.dual.Tp p),
      A.dual.IsKummer p (q i) τ ∧
      (∀ t, z ((A.blochIncl q).onTp p t) = (piπ (fun _ : ι => Gm K) i).onTp p t) ∧
      ∀ g x,
        (Gm K).ρT p g (z ((A.bloch q).ρT p g⁻¹ x)) =
          z x + A.weilT p (τ g) ((A.blochProj q).onTp p x) := by
  let m : ι → ℤ := Pi.single i 1
  obtain ⟨y, h0, hstep⟩ := Tate.division_sequence (A.dual.surjective_nsmul_ac p)
    (A.dual.extend K (AlgebraicClosure K) (q i))
  have hy n : DividesPoints q (p.val ^ n) m (y n) := by
    rw [dividesPoints_single]
    induction n with
    | zero => rw [pow_zero, one_smul]; exact h0
    | succ n ih => rw [pow_succ, mul_smul, hstep, ih]
  let τ (g : GalAbs K) : A.dual.Tp p :=
    ⟨fun n => g • y n - y n,
     by rw [h0, smul_extend, sub_self],
     fun n => by rw [smul_sub, smul_comm _ g, hstep]⟩
  let χ := fun n => A.poincare.blochChar q (hy n)
  have hχ n (x : (A.bloch q).Tp p) :
      p.val • χ (n+1) (x.proj (n+1)) = χ n (x.proj n) := by
    unfold χ
    rw [Biext.blochChar_apply, Biext.blochChar_apply, Tate.proj_val, Tate.proj_val,
        ← hstep n, ← x.step n, pow_succ]
    exact (A.poincare.blochPair_level q
      (by rw [← pow_succ]; exact x.pow_smul _)
      (by rw [← pow_succ]; exact hy _)).symm
  let z := Tate.liftChar χ hχ
  have hz x n : z x n = A.poincare.blochPair q (p.val ^ n) (x n) m (y n) := rfl
  refine ⟨z, τ, ⟨y, h0, hstep, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro t
    refine Tate.ext fun n => ?_
    rw [hz, onTp_apply, onTp_apply]
    have h := A.poincare.blochPair_torus q (t n) (hy n)
    simpa [m, Pi.single_apply] using h
  · intro g x
    refine Tate.ext fun n => ?_
    have ht : g • y n = y n + τ g n := (add_sub_cancel _ _).symm
    rw [ρT_apply_apply, Tate.add_apply, hz, hz,
        ← A.poincare.blochPair_gal q g (((A.bloch q).ρT p g⁻¹ x).pow_smul n) (hy n),
        ρT_apply_apply, smul_inv_smul, ht,
        A.poincare.blochPair_translate q (x.pow_smul n) (hy n) ((τ g).pow_smul n)]
    apply congrArg
    apply Gm.unit.injective
    rw [Equiv.apply_symm_apply, unit_weilT, onTp_apply]
    rfl

end AV

namespace Cartier

variable (A : AV K) (p : Nat.Primes) [NeZero (p.val : K)] {Y : GS K}
variable {u : splitTorus K ι ⟶ Y} {v : Y ⟶ A.toGS}

section Integral

variable {L : CRep ℤ_[p] (GalAbs K)} [Module.Finite ℤ_[p] L] [IsModuleTopology ℤ_[p] L]

abbrev targetT (K : Type) [Field K] (ι : Type) (p : Nat.Primes) :=
  CRep.of (Representation.trivial ℤ_[p] (GalAbs K) (ι → ℤ_[p])) continuous_snd

omit [NeZero (p.val : K)] [Fintype ι] [DecidableEq ι] in
private lemma proj_aux
    {X W : CRep ℤ_[p] (GalAbs K)} [Module.Finite ℤ_[p] X] [IsModuleTopology ℤ_[p] X]
    [Module.Free ℤ_[p] X]
    (l : ℤ_[p] ≃ₗ[ℤ_[p]] W) (e : W ≅ L) (a : ι → (W ⟶ X)) :
    ∃ π : X.linHom L ⟶ targetT K ι p,
      ∀ z i r, π z i = r ↔ ∀ t, z (a i t) = r • e.hom t := by
  let b := l.trans (CRep.linearEquiv e)
  let f : (X →ₗ[ℤ_[p]] L) →ₗ[ℤ_[p]] (ι → ℤ_[p]) :=
    LinearMap.pi fun i => b.symm.toLinearMap.comp
      (LinearMap.applyₗ (a i (l 1)))
  have h z i r : f z i = r ↔ ∀ t, z (a i t) = r • e.hom t := by
    change b.symm (z (a i (l 1))) = _ ↔ _
    rw [b.symm_apply_eq]
    have hr : b r = r • e.hom (l 1) := by
      change b r = r • b 1
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hr]
    refine ⟨fun hz t => ?_, fun hz => hz _⟩
    obtain ⟨s, hs⟩ := l.surjective t
    have ht : t = s • l 1 := by rw [← map_smul, smul_eq_mul, mul_one, hs]
    rw [ht, map_smul, map_smul, hz, map_smul, smul_comm]
  refine ⟨CRep.Hom.ofModuleTopology f ?_, h⟩
  intro g z
  funext i
  change f _ i = f z i
  refine (h ..).mpr fun t => ?_
  change L.ρ g (z (X.ρ g⁻¹ (a i t))) = _
  rw [← (a i).comm, (h z i _).mp rfl, map_smul, ← e.hom.comm,
      Representation.self_inv_apply]

private lemma exact_aux {k S T U V M : Type} [CommRing k]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    [AddCommGroup U] [Module k U] [Module.Projective k U] [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M]
    {a : S →ₗ[k] T} {b : T →ₗ[k] U}
    (hex : Function.Exact a b) (hb : Function.Surjective b)
    (d : M ≃ₗ[k] (U →ₗ[k] V))
    (j : M → (T →ₗ[k] V)) (hj : ∀ m t, j m t = d m (b t)) :
    Function.Injective j ∧
    ∀ z : T →ₗ[k] V, (∀ s, z (a s) = 0) ↔ ∃ m, j m = z := by
  constructor
  · intro m m' h
    apply d.injective
    refine LinearMap.ext fun u => ?_
    obtain ⟨t, rfl⟩ := hb u
    rw [← hj, ← hj, h]
  intro z
  constructor
  · intro hz
    obtain ⟨g, hg⟩ := Module.projective_lifting_property b LinearMap.id hb
    refine ⟨d.symm (z.comp g), LinearMap.ext fun t => ?_⟩
    rw [hj, d.apply_symm_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    obtain ⟨s, hs⟩ := (hex (g (b t) - t)).mp
      (by rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self])
    rw [← hs, hz]
  · rintro ⟨m, rfl⟩ s
    rw [hj, hex.apply_apply_eq_zero, map_zero]

variable [Y.IsSemiAV] (e : (Gm K).TpRep p ≅ L)

omit [DecidableEq ι] in
private lemma left (h : SmoothExact u v) :
    ∃ i : A.dual.TpRep p ⟶ (Y.TpRep p).linHom L,
      (∀ m t, i m t = e.hom (A.weilT p m (v.onTp p t))) ∧
      Function.Injective i ∧
      ∀ z, (∀ s, z (u.onTp p s) = 0) ↔ ∃ m, i m = z := by
  let d : A.dual.Tp p ≃ₗ[ℤ_[p]] (A.Tp p →ₗ[ℤ_[p]] L) :=
    (A.weilTEquiv p).trans (CRep.linearEquiv e).congrRight
  let j := ((v.onTp p).lcomp ℤ_[p] L).comp d.toLinearMap
  have hj m t : j m t = e.hom (A.weilT p m (v.onTp p t)) := rfl
  refine ⟨CRep.Hom.ofModuleTopology j ?_, hj,
    exact_aux (h.exact_onTp p) (h.surjective_onTp p) d j (fun _ _ => rfl)⟩
  intro g m
  refine LinearMap.ext fun t => ?_
  change j (A.dual.ρT p g m) t = L.ρ g (j m (Y.ρT p g⁻¹ t))
  rw [hj, hj, ← e.hom.comm]
  change _ = e.hom ((Gm K).ρT p g _)
  rw [← A.weilT_gal, ← onTp_intertwines, Representation.self_inv_apply]

private lemma right (u : splitTorus K ι ⟶ Y) :
    ∃ π : (Y.TpRep p).linHom L ⟶ targetT K ι p,
      (∀ z, π z = 0 ↔ ∀ s, z (u.onTp p s) = 0) ∧
      ∀ z i, (∀ s, z (u.onTp p s) = e.hom ((piπ (fun _ : ι => Gm K) i).onTp p s)) →
        π z = Pi.single i (1 : ℤ_[p]) := by
  let T := fun _ : ι => Gm K
  obtain ⟨w, hw⟩ := Gm.exists_gen K p
  obtain ⟨π, hp⟩ := proj_aux p (Gm.genT hw) e
    (fun i => (piι T i).onTpRep p ≫ u.onTpRep p)
  change ∀ z i r, π z i = r ↔
      ∀ t, z (u.onTp p ((piι T i).onTp p t)) = r • e.hom t at hp
  refine ⟨π, ?_, ?_⟩
  · intro z
    constructor
    · intro hz s
      rw [← (piTp p T).symm_apply_apply s, piTp_symm_apply, map_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [(hp z i 0).mp (congrFun hz i), zero_smul]
    · intro hz
      funext i
      exact (hp z i 0).mpr fun t => by rw [hz, zero_smul]
  · intro z i hz
    funext j
    refine (hp ..).mpr fun t => ?_
    rw [hz, ← LinearMap.comp_apply ((piπ T i).onTp p), ← onTp_comp]
    by_cases h : j = i
    · subst j
      rw [piι_π_same, onTp_id, LinearMap.id_apply, Pi.single_eq_same, one_smul]
    · rw [piι_π_ne _ h, onTp_zero, LinearMap.zero_apply, map_zero,
          Pi.single_eq_of_ne h, zero_smul]

private lemma surj_single {R M : Type} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (f : M →ₗ[R] ι → R)
    (h : ∀ j : ι, ∃ z, f z = Pi.single j (1 : R)) :
    Function.Surjective f := by
  choose z hz using h
  intro v
  refine ⟨∑ j, v j • z j, ?_⟩
  rw [map_sum]
  funext k
  simp [hz, Pi.single_apply]

abbrev twisted (K : Type) [Field K] (p : Nat.Primes) [NeZero (p.val : K)] (Y : GS K) [Y.IsSemiAV] :=
  (Y.TpRep p).linHom ((Gm K).TpRep p)

/-- Split torus characters. -/
theorem torus :
    ∃ π : twisted K p (splitTorus K ι) ⟶ targetT K ι p,
      Function.Bijective π := by
  obtain ⟨π, hker, hπ⟩ := right p (Iso.refl _) (𝟙 (splitTorus K ι))
  refine ⟨π, ?_, surj_single π.hom (fun j =>
    ⟨(piπ (fun _ : ι => Gm K) j).onTp p, hπ _ _ (fun s => by rw [onTp_id]; rfl)⟩)⟩
  show Function.Injective π.hom
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine LinearMap.ext fun s => ?_
  have h := (hker z).mp hz s
  rw [onTp_id] at h
  exact h

/-- Integral Cartier dual statement. Classifying tuple given by q
(via the comparison d). Left inclusion via the Weil pairing, right
projection via restriction to the split torus, and Kummer columns
including lifts of the standard basis by actual division towers. -/
theorem tp (h : SmoothExact u v) (q : ι → A.dual.pts K) (d : Y ≅ A.bloch q)
    (du : u ≫ d.hom = A.blochIncl q)
    (dv : d.hom ≫ A.blochProj q = v) :
    let X := twisted K p Y
    ∃ (i : A.dual.TpRep p ⟶ X)
      (π : X ⟶ targetT K ι p),
      CRep.StrictSES i π ∧
      (∀ m t, i m t = A.weilT p m (v.onTp p t)) ∧
      (∀ z, π z = 0 ↔ ∀ s, z (u.onTp p s) = 0) ∧
      ∀ j : ι, ∃ (τ : GalAbs K → A.dual.Tp p) (z : X),
        A.dual.IsKummer p (q j) τ ∧
        (∀ s, z (u.onTp p s) = (piπ (fun _ : ι => Gm K) j).onTp p s) ∧
        π z = Pi.single j (1 : ℤ_[p]) ∧
        ∀ g, X.ρ g z - z = i (τ g) := by
  obtain ⟨i, hi, hinj, him⟩ := left A p (Iso.refl _) h
  obtain ⟨π, hker, hπ⟩ := right p (Iso.refl _) u
  intro X
  refine ⟨i, π, ?_⟩
  refine (fun hcol => ⟨?_, hi, hker, hcol⟩) ?_
  · intro j
    obtain ⟨z, τ, hk, ht, hg⟩ := A.bloch_t_column q p j
    have hcoord (s) :
        (z.comp (d.hom.onTp p)) (u.onTp p s) = (piπ (fun _ : ι => Gm K) j).onTp p s := by
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := d.hom.onTp p),
        ← onTp_comp, du, ht]
    refine ⟨τ, z.comp (d.hom.onTp p), hk, hcoord, hπ _ _ hcoord, fun g => ?_⟩
    refine LinearMap.ext fun x => ?_
    rw [hi]
    change (Gm K).ρT p g (z (d.hom.onTp p (Y.ρT p g⁻¹ x))) - z (d.hom.onTp p x) =
      A.weilT p (τ g) (v.onTp p x)
    rw [onTp_intertwines, hg, add_sub_cancel_left, ← dv, onTp_comp, LinearMap.comp_apply]
  · refine .of_moduleTopology_projective hinj
      (fun z => (hker z).trans (him z)) (surj_single π.hom ?_)
    intro j
    obtain ⟨τ, z, -, -, hz, -⟩ := hcol j
    exact ⟨z, hz⟩

end Integral

variable {L : CRep ℚ_[p] (GalAbs K)} [Module.Finite ℚ_[p] L] [IsModuleTopology ℚ_[p] L]

abbrev target (K : Type) [Field K] (ι : Type) (p : Nat.Primes) :=
  CRep.of (Representation.trivial ℚ_[p] (GalAbs K) (ι → ℚ_[p])) continuous_snd

omit [NeZero (p.val : K)] in
private lemma dual_extension (X W : CRep ℤ_[p] (GalAbs K))
    [Module.Finite ℤ_[p] X] [IsModuleTopology ℤ_[p] X] [Module.Free ℤ_[p] X]
    [Module.Finite ℤ_[p] W] [IsModuleTopology ℤ_[p] W]
    (e : W.baseChange ℚ_[p] ≅ L) :
    let D := (X.linHom W).baseChange ℚ_[p]
    let E := (X.baseChange ℚ_[p]).linHom L
    ∃ b : D ≃ₗ[ℚ_[p]] E, ∀ g z, b (D.ρ g z) = E.ρ g (b z) := by
  intro D E
  have bc := isBaseChange_linearMap ℤ_[p] ℚ_[p] X W
  let b := bc.equiv.trans (CRep.linearEquiv e).congrRight
  have tb (r : ℚ_[p]) (z : X.linHom W) (s : ℚ_[p]) (x : X) :
      b (r ⊗ₜ[ℤ_[p]] z) (s ⊗ₜ[ℤ_[p]] x) = e.hom ((r * s) ⊗ₜ[ℤ_[p]] z x) := by
    show e.hom (bc.equiv _ (s ⊗ₜ[ℤ_[p]] x)) = _
    rw [bc.equiv_tmul]
    show e.hom (r • z.baseChange ℚ_[p] (s ⊗ₜ[ℤ_[p]] x)) = _
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  refine ⟨b, fun g y => ?_⟩
  suffices b.toLinearMap.comp (D.ρ g) = (E.ρ g).comp b.toLinearMap from
    DFunLike.congr_fun this y
  refine (TensorProduct.isBaseChange ..).algHom_ext _ _ (fun z => ?_)
  refine (TensorProduct.isBaseChange ..).algHom_ext _ _ (fun x => ?_)
  show b ((X.linHom W).ρ.baseChange ℚ_[p] g (1 ⊗ₜ[ℤ_[p]] z)) (1 ⊗ₜ[ℤ_[p]] x) =
    L.ρ g (b (1 ⊗ₜ[ℤ_[p]] z) (X.ρ.baseChange ℚ_[p] g⁻¹ (1 ⊗ₜ[ℤ_[p]] x)))
  rw [Representation.baseChange_tmul, Representation.baseChange_tmul, tb, tb, ← e.hom.comm]
  show _ = e.hom (W.ρ.baseChange ℚ_[p] g _)
  rw [Representation.baseChange_tmul]
  rfl

omit [NeZero (p.val : K)] in
private lemma target_extension :
    let D := (targetT K ι p).baseChange ℚ_[p]
    let E := target K ι p
    ∃ b : D ≃ₗ[ℚ_[p]] E, (∀ g z, b (D.ρ g z) = E.ρ g (b z)) ∧
      ∀ j, b ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] Pi.single j 1) = Pi.single j 1 := by
  intro D E
  let b := (TensorProduct.piRight ℤ_[p] ℚ_[p] ℚ_[p] (fun _ : ι => ℤ_[p])).trans
    (LinearEquiv.piCongrRight (fun _ => TensorProduct.AlgebraTensorModule.rid _ _ _))
  refine ⟨b, fun g z => ?_, fun j => ?_⟩
  · suffices D.ρ g z = z from congrArg b this
    change ℚ_[p] ⊗[ℤ_[p]] (targetT K ι p) at z
    induction z with
    | add _ _ h h' => rw [map_add, h, h']
    | tmul => exact Representation.baseChange_tmul ..
  · funext i
    change (Pi.single j (1 : ℤ_[p]) : ι → ℤ_[p]) i • (1 : ℚ_[p]) =
      (Pi.single j (1 : ℚ_[p]) : ι → ℚ_[p]) i
    simp [Pi.single_apply]

omit [NeZero (p.val : K)] in
private lemma extend
    {U V W : CRep ℤ_[p] (GalAbs K)} {i : U ⟶ V} {π : V ⟶ W} (h : CRep.StrictSES i π)
    [Module.Finite ℤ_[p] U] [IsModuleTopology ℤ_[p] U]
    [Module.Finite ℤ_[p] V] [IsModuleTopology ℤ_[p] V]
    [Module.Finite ℤ_[p] W] [IsModuleTopology ℤ_[p] W]
    {P Q : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] P] [IsModuleTopology ℚ_[p] P]
    [Module.Finite ℚ_[p] Q] [IsModuleTopology ℚ_[p] Q]
    (b : (V.baseChange ℚ_[p]) ≃ₗ[ℚ_[p]] P)
    (c : (W.baseChange ℚ_[p]) ≃ₗ[ℚ_[p]] Q)
    (hb : ∀ g z, b ((V.baseChange ℚ_[p]).ρ g z) = P.ρ g (b z))
    (hc : ∀ g z, c ((W.baseChange ℚ_[p]).ρ g z) = Q.ρ g (c z)) :
    ∃ (j : U.baseChange ℚ_[p] ⟶ P) (q : P ⟶ Q),
      CRep.StrictSES j q ∧
      (∀ x, j ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x) = b ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] i x)) ∧
      ∀ y, q (b ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] y)) = c ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] π y) := by
  let i' := i.baseChange ℚ_[p]
  let π' := π.baseChange ℚ_[p]
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat _ (nonZeroDivisors ℤ_[p])
  have iu : Function.Injective i' :=
    Module.Flat.lTensor_preserves_injective_linearMap i.hom h.injective
  have ex : Function.Exact i' π' :=
    Module.Flat.lTensor_exact _ h.exact
  have su : Function.Surjective π' :=
    LinearMap.lTensor_surjective _ h.surjective
  let j : U.baseChange ℚ_[p] ⟶ P := CRep.Hom.ofModuleTopology
    (b.toLinearMap.comp i'.hom)
    (fun g z => by rw [LinearMap.comp_apply, i'.comm]; exact hb ..)
  let q : P ⟶ Q := CRep.Hom.ofModuleTopology
    (c.toLinearMap.comp (π'.hom.comp b.symm.toLinearMap))
    (fun g z => by
      obtain ⟨x, rfl⟩ := b.surjective z
      show c (π' (b.symm _)) = Q.ρ g (c (π' (b.symm _)))
      rw [← hb, b.symm_apply_apply, b.symm_apply_apply, π'.comm, hc])
  have hq (x) : q (b x) = c (π' x) := by show c (π' (b.symm _)) = _; rw [b.symm_apply_apply]
  refine ⟨j, q, .of_moduleTopology_projective (b.injective.comp iu) (fun y => ?_)
    (c.surjective.comp (su.comp b.symm.surjective)),
    fun _ => congrArg b (LinearMap.baseChange_tmul ..),
    fun _ => (hq _).trans (congrArg c (LinearMap.baseChange_tmul ..))⟩
  obtain ⟨x, rfl⟩ := b.surjective y
  rw [hq, EmbeddingLike.map_eq_zero_iff, ex x]
  exact exists_congr fun _ => b.injective.eq_iff.symm

variable [Y.IsSemiAV]

theorem vp (h : SmoothExact u v) (e : (Gm K).VpRep p ≅ L) :
    let X := (Y.VpRep p).linHom L
    ∃ (i : A.dual.VpRep p ⟶ X)
      (π : X ⟶ target K ι p),
      CRep.StrictSES i π ∧
      ∀ j : ι, ∃ (y : A.dual.pts K) (τ : GalAbs K → A.dual.Tp p) (z : X),
        A.dual.IsKummer p y τ ∧ π z = Pi.single j (1 : ℚ_[p]) ∧
        ∀ g, X.ρ g z - z = i ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] τ g) := by
  obtain ⟨q, d, h₁, h₂⟩ := A.exists_bloch h
  obtain ⟨i, π, H, -, -, col⟩ := tp A p h q d h₁ h₂
  obtain ⟨b, hb⟩ := dual_extension p (Y.TpRep p) ((Gm K).TpRep p) e
  obtain ⟨c, hc, cs⟩ := target_extension (K := K) (ι := ι) p
  obtain ⟨j, u', H', hj, hu⟩ := extend (P := (Y.VpRep p).linHom L) (Q := target K ι p) p H b c hb hc
  intro X
  refine ⟨j, u', H', fun a => ?_⟩
  obtain ⟨τ, z, hk, -, hπ, hz⟩ := col a
  refine ⟨q a, τ, b ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z), hk, by rw [hu, hπ, cs], fun g => ?_⟩
  rw [hj]
  refine ((congrArg (· - _) (hb g _).symm).trans ((b.map_sub _ _).symm)).trans ?_
  refine congrArg b ?_
  show (twisted K p Y).ρ.baseChange ℚ_[p] g _ - _ = _
  rw [Representation.baseChange_tmul, ← TensorProduct.tmul_sub, hz]

end Cartier
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
