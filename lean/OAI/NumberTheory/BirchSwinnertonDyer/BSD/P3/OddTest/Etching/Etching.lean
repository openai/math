module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
# S-unit Kummer marks

At primes in S, finite coefficients of the marked motive descend
to global coefficients for S. Their Tate submodule identifies with
roots of unity. And the Kummer classes of markings die in the extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Etching

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Raw P4 Common _root_.CategoryTheory CategoryTheory Limits Pin GS Gm _root_.Matrix Matrix
open scoped BSD.LocalNorm
variable {S : Finset Nat.Primes} {a : Shape} (p : Nat.Primes) (n : ℕ)
  (M : OneMotive (Gm ℚ) a)

/-- S-unit markings. -/
def Good (S : Finset Nat.Primes) : Prop :=
  ∀ v : FPlace ℚ, v.p ∉ S →
    ∀ i, ‖algebraMap ℚ v.Completion (unit (M.point i)).val‖ = 1

@[instance_reducible]
def mark : Mark :=
  ⟨M.primary,Primary.triv a,M.tateι,M.π,
    ⟨⟨M.tateSplitting⟩,
     .inl (Coeff.DRWeights.trivial _),
     .inl ⟨Coeff.isLow_tate, M.cof_low, Coeff.isLow_triv _⟩⟩⟩

section Ram

lemma norm_point (h : Good M S) (v : FPlace ℚ) (hv : v.p ∉ S) (x : a → ℤ) :
    ‖algebraMap ℚ v.Completion (unit (M.points x)).val‖ = 1 := by
  rw [OneMotive.points_apply, unit_sum, Units.coe_prod, map_prod, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [unit_zsmul, Units.val_zpow_eq_zpow_val, map_zpow₀, norm_zpow, h v hv, one_zpow]

lemma inert_local {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {m : ℕ} [NeZero m] (hm : ‖(m : F)‖ = 1) {x : F} (hx : ‖x‖ = 1)
    {y : AlgebraicClosure F} (hy : y^m = algebraMap F _ x)
    {g : GalAbs F} (hg : g ∈ localInertia F) : g y = y := by
  have h : ‖y‖ = 1 :=
    (pow_left_strictMonoOn₀ (NeZero.ne m)).injOn (norm_nonneg y) zero_le_one (by
      simp [← norm_pow, hy, hx])
  have h0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  rw [← div_eq_one_iff_eq h0]
  refine root_eq_one (n := m) ?_ _ ?_ ?_
  · simpa [hm] using norm_algebraMap (AlgebraicClosure F) (m : F)
  · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h0), ← map_pow, hy, g.commutes]
  rw [div_sub_one h0, norm_div, h, div_one]
  exact hg y h.le

lemma inert (v : FPlace ℚ) {m : ℕ} [NeZero m] (hm : ‖(m : v.Completion)‖ = 1)
    {x : ℚ} (hx : ‖algebraMap ℚ v.Completion x‖ = 1)
    {y : AlgebraicClosure ℚ} (hy : y^m = algebraMap ℚ _ x)
    {g : GalAbs ℚ} (hg : g ∈ v.inertia) : g y = y := by
  obtain ⟨σ,hσ,rfl⟩ := hg
  exact v.prolong.injective ((GalAbs.restrict_apply v.prolong σ y).trans
    (inert_local hm hx (by
      rw [← map_pow, hy, AlgHom.commutes, ← IsScalarTower.algebraMap_apply])
      hσ))

lemma act_one (h : Good M S) (hp : p ∈ S)
    (v : FPlace ℚ) (hv : v.p ∉ S)
    {g : GalAbs ℚ} (hg : g ∈ v.inertia) : M.cof.act p g = 1 := by
  refine OneMotive.mat_ext_red fun k => ?_
  suffices t : M.TransformMat g (p.val^k) 1 by
    rw [OneMotive.act_red t, castInt_one, Matrix.map_one _ (map_zero _) (map_one _)]
  intro x
  rw [one_mulVec]
  refine ⟨rfl, Gm.ext_val ?_⟩
  rw [unit_galois]
  refine (inert (m := p.val^k) v ?_ (norm_point M h v hv (M.proj x)) ?_ hg).symm
  · rw [Nat.cast_pow, norm_pow, norm_prime_one v (fun e => hv (e ▸ hp)), one_pow]
  · rw [← Units.val_pow_eq_pow_val, ← unit_nsmul, M.smul_endpoint (NeZero.ne _)]
    rfl

lemma unram (K : Coeff)
    (h : ∀ v : FPlace ℚ, v.p ∉ S → ∀ g ∈ v.inertia, K.act p g = 1) :
    (K.ice p n).obj.UnramOutside (S : Set _) := by
  intro v hv g hg
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := Frost.onto K p n x
  exact (Frost.spin_vector K p n g x).trans (by rw [h v hv g hg, one_mulVec]; rfl)

end Ram

section Root

/-- Identify Tate coordinates with μ. -/
def root : (Coeff.tate.ice p n).obj ≃+ muRep ℚ (p.val^n) :=
  let e : (Coeff.tate.ice p n).obj ≃+ Zpm p n :=
    { toFun := (Frost.row Coeff.tate p n ()).hom
      invFun := (Frost.column Coeff.tate p n ()).hom
      left_inv x := by
        let : Unique Coeff.tate.ι := inferInstanceAs (Unique Unit)
        have h := Frost.total Coeff.tate p n
        rw [Fintype.sum_unique] at h
        exact DFunLike.congr_fun (congrArg (fun f => f.hom.hom) h) x
      right_inv x := DFunLike.congr_fun (congrArg (fun f => f.hom.hom)
        ((Frost.parts Coeff.tate p n).ι_π ())) x
      map_add' := map_add (Frost.row Coeff.tate p n ()).hom.hom }
  e.trans ((bettiRootIso _).trans (muRep.equiv _ _).symm)

lemma root_vector (x) :
    muRep.val (root p n (Frost.vector Coeff.tate p n x)) =
      (bettiRootIso _ (red p n (x ()))).toMul.val.val := by
  rw [← Frost.row_vector Coeff.tate p n () x]
  rfl

lemma root_comm (g) (x) :
    root p n ((Coeff.tate.ice p n).obj.ρ g x) =
      (muRep ℚ (p.val^n)).ρ g (root p n x) := by
  obtain ⟨x,rfl⟩ := Frost.onto Coeff.tate p n x
  change root p n (entry (Frost.vector Coeff.tate p n x) ((Coeff.tate.ice p n).spin g)) = _
  rw [Frost.spin_vector, Coeff.tate_act, smul_mulVec, one_mulVec]
  apply muRep.ext
  rw [muRep.val_ρ, root_vector, root_vector, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [red, cyc_toZModPow]
  exact bettiRootIso_cyc g (red p n (x ()))

def rootIso : (Coeff.tate.ice p n).obj ≅ muRep ℚ (p.val^n) where
  hom := CRep.Hom.ofAdd (root p n) (root_comm p n) continuous_of_discreteTopology
  inv := CRep.Hom.ofAdd (root p n).symm
    (fun g x => by
      apply (root p n).injective
      change root p n ((root p n).symm _) = root p n ((Coeff.tate.ice p n).obj.ρ g ((root p n).symm x))
      rw [root_comm, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
    continuous_of_discreteTopology
  hom_inv_id := CRep.hom_ext (root p n).symm_apply_apply
  inv_hom_id := CRep.hom_ext (root p n).apply_symm_apply

end Root
section Freeze

variable {X Y Z : Coeff}

abbrev snow (f : X ⟶ Y) : (X.ice p n).obj ⟶ (Y.ice p n).obj :=
  ((f.isEquivariant.matRep p).hom.modPow n).ab

end Freeze

/-- The arrow at finite coefficients on the absolute group. -/
def ink : muRep ℚ (p.val^n) ⟶ (M.cof.ice p n).obj :=
  (rootIso p n).inv ≫ snow p n M.tateι

lemma ink_root (x) :
    ink p n M (root p n (Frost.vector _ p n x)) =
      Frost.vector M.cof p n ((M.tateι.matrix.castInt ℤ_[p]) *ᵥ x) := by
  change (snow p n M.tateι) ((root p n).symm (root p n (Frost.vector Coeff.tate p n x))) = _
  rw [AddEquiv.symm_apply_apply]
  exact Frost.floe_vector _ p n M.tateι x

section Stamp

variable {p}

/-- Global roots of unity. -/
abbrev paper (hp : p ∈ S) : Global S :=
  FRep.of (muS ℚ (p.val^n) ((SupportedOn.prime hp).pow n))

def zoom (hp : p ∈ S) : (paper n hp).ab ≅ Coeff.tate.floe p n where
  hom := ⟨ModuleCat.ofHom (rootIso p n).inv.hom⟩
  inv := ⟨ModuleCat.ofHom (rootIso p n).hom.hom⟩
  hom_inv_id := FAb.hom_ext (root p n).apply_symm_apply
  inv_hom_id := FAb.hom_ext (root p n).symm_apply_apply

lemma up (hp : p ∈ S) (h : Good M S) :
    (M.cof.ice p n).obj.UnramOutside (S : Set _) :=
  unram p n M.cof (fun v hv _ hg => act_one p M h hp v hv hg)

/-- Stamp at every prime in S. -/
def stamp (hp : p ∈ S) (h : Good M S) : (mark M).Stamp p n (paper n hp) where
  mem := hp
  unram := up n M hp h
  zoom := zoom n hp
  i := ⟨(ink p n M).descend (muRep.unram _ _ ((SupportedOn.prime hp).pow n)) (up n M hp h)⟩
  align := rfl

end Stamp

lemma kill (i : a) :
    (ink p n M).H1 (muRep.kummer ℚ (p.val^n) (.ofMul (unit (M.point i)))) = 0 := by
  obtain ⟨z,hz,eqn⟩ := muRep.exists_kummer_mk (.ofMul (unit (M.point i))) _
    (M.markRoot_pow (NeZero.ne (p.val^n)) i)
  rw [hz, CRep.Hom.H1_mk, CRep.H1.mk_eq_zero_iff]
  let x : M.shape → ℤ_[p] := Pi.single (M.right i) 1
  refine ⟨Frost.vector M.cof p n x, CRep.Z1.ext fun g => ?_⟩
  have e : z g = root p n (Frost.vector Coeff.tate p n (fun _ => M.tateDiff p x g)) := by
    apply muRep.ext
    rw [eqn, root_vector]
    exact (M.tateDiff_single p i g n).symm
  rw [CRep.coboundary_apply, CRep.Hom.Z1_apply, e, ink_root, M.tateι_tateDiff, map_sub]
  exact congrArg (· - Frost.vector M.cof p n x) (Frost.spin_vector M.cof p n g x)

section Local
open CRep

variable {K : Type} [Field K] [CharZero K] {ι : Type} {F : Type} [Field F] [CharZero F] [Algebra K F]

/-- Generation criterion in a field extension. -/
def Covers (s : ι → Kˣ) (F : Type) [Field F] [Algebra K F] (m cost : ℕ) : Prop :=
  ∀ D : AddSubgroup (Additive Fˣ),
    (∀ x, m • x ∈ D) →
    (∀ i, .ofMul (Units.map (algebraMap K F).toMonoidHom (s i)) ∈ D) →
    ∀ x, cost • x ∈ D

variable {cost : ℕ}

lemma drown {X : CRep ℤ (GalAbs K)} {m : ℕ} [NeZero m]
    (f : muRep K m ⟶ X) (s : ι → Kˣ)
    (kill : ∀ i, f.H1 (muRep.kummer K m (.ofMul (s i))) = 0)
    (r : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (c : Covers s F m cost) (x : ((muRep K m).res (GalAbs.restrict r)).H1) :
    cost • (f.res (GalAbs.restrict r)).H1 x = 0 := by
  let j := (f.res (GalAbs.restrict r)).H1
  let e := h1Congr (asIso (muRep.along m r))
  obtain ⟨y,hy⟩ := muRep.kummer_surjective F m (e x)
  have t : x = e.symm (muRep.kummer F m y) := by
    rw [hy, e.symm_apply_apply]
  rw [t,← map_nsmul,← map_nsmul,← map_nsmul]
  refine c (((j.comp e.symm.toLinearMap).toAddMonoidHom.comp
    (muRep.kummer F m)).ker) ?_ ?_ y
  · intro z
    change j (e.symm (muRep.kummer F m (m • z))) = 0
    rw [(muRep.kummer_eq_zero_iff _).mpr ⟨z,rfl⟩, map_zero, map_zero]
  · intro i
    let z : Additive Kˣ := .ofMul (s i)
    change j (e.symm (muRep.kummer F m
      ((MonoidHom.toAdditive (Units.map (algebraMap K F).toMonoidHom)) z))) = 0
    rw [← muRep.kummer_along r, mapH1_eq, LinearMap.comp_apply]
    change (f.res _).H1 (e.symm (e _)) = _
    rw [e.symm_apply_apply, ← LinearMap.comp_apply, ← restH1_naturality,
      LinearMap.comp_apply, kill i, map_zero]

lemma h_one_zero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : CRep ℤ G} (f : X ⟶ Y) (h : ∀ x, cost • f.H1 x = 0) : cost • f.H 1 = 0 := by
  refine ConcreteCategory.hom_ext _ _ fun x =>
    show cost • f.H 1 x = 0 from Y.h1Equiv.injective ?_
  rw [map_nsmul,h1Equiv_natural, h, map_zero]

lemma effaces (hp : p ∈ S) (h : Good M S)
    (c : ∀ v : FPlace ℚ, v.p ∈ S →
      Covers (fun i => unit (M.point i)) v.Completion (p.val^n) cost) :
    (stamp n M hp h).Effaces cost := by
  intro r v hv
  exact h_one_zero _ (drown (ink p n M) _ (kill p n M) (F := v.Completion)
    (r (.finite v)) (c v hv))

end Local

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Etching
