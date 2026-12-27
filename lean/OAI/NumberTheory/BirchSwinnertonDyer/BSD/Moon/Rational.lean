module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ExtractGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ColourCompare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NormalRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Slice
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Module.LocalizedModule.Int
import OAI.NumberTheory.BirchSwinnertonDyer.ModuleTop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Lattice

/-!
# Realizing rational ℓ-adic representations

Conversion to and from discrete actions on divisible groups of cofinite
type. Then production of genuine lisse objects on the model (assuming
the Lift unramifiedness test at every closed point); fullness up to
ℓ-adic scalars. Then over ℂ.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon.Vrat

open Common Module Function
open scoped TensorProduct
open Modular.Auto

variable {p : Nat.Primes}
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {G : Type} [Group G]

public theorem map_faithful (h : Cofin p M) (d : Divisible M)
    {f g : M →+ N} (e : map p f = map p g) : f = g :=
  (Tracelet.map_bijective h.primary d).injective
    (LinearMap.ext fun x => incl_injective p (by rw [← map_incl, ← map_incl, e]))

public theorem map_full (h : Cofin p M) (d : Divisible M)
    (u : Vrat p M →ₗ[ℚ_[p]] Vrat p N) :
    ∃ (f : M →+ N) (z : ℚ_[p]), z ≠ 0 ∧ map p f = z • u := by
  have := h.tate_finite
  let b := Module.Free.chooseBasis ℤ_[p] (Tate p M)
  obtain ⟨a, ha⟩ := IsLocalizedModule.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ_[p]) (incl p N) (fun i => u (incl p M (b i)))
  choose c hc using ha
  obtain ⟨f, hf⟩ := (Tracelet.map_bijective h.primary d).surjective (b.constr ℤ_[p] c)
  refine ⟨f, algebraMap ℤ_[p] ℚ_[p] a, (IsLocalization.map_units ℚ_[p] a).ne_zero, ?_⟩
  refine (b.baseChange ℚ_[p]).ext fun i => ?_
  rw [Module.Basis.baseChange_apply, LinearMap.smul_apply, algebraMap_smul]
  change map p f (incl p M _) = _
  rw [map_incl, hf, Basis.constr_basis, hc]
  rfl

private def products (p : Nat.Primes) (I : Type) :
    Tate p (I → M) ≃ₗ[ℤ_[p]] (I → Tate p M) where
  __ := LinearMap.pi (fun i => Tate.map (Pi.evalAddMonoidHom (fun _ : I => M) i))
  invFun x := ⟨fun n i => x i n, funext fun i => (x i).zero', fun n => funext fun i => (x i).step' n⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma discrete_module (T : Type) [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T] :
    ∃ (D : Type) (_ : AddCommGroup D), Cofin p D ∧ Divisible D ∧
      Nonempty (T ≃ₗ[ℤ_[p]] Tate p D) := by
  let I := Module.Free.ChooseBasisIndex ℤ_[p] T
  refine ⟨I → PMod p, inferInstance, Cofin.pi (fun _ => cofin_pmod), ?_, ⟨?_⟩⟩
  · intro n hn x
    choose y hy using fun i => divisible_pmod n hn (x i)
    exact ⟨y, funext hy⟩
  exact (Module.Free.chooseBasis ℤ_[p] T).equivFun.trans
    ((LinearEquiv.piCongrRight (fun _ => Tracelet.line p)).trans (products p I).symm)

variable [TopologicalSpace G]

private lemma discrete_action (T : CRep ℤ_[p] G) [IsModuleTopology ℤ_[p] T]
    (h : Cofin p M) (d : Divisible M) (i : T ≃ₗ[ℤ_[p]] Tate p M) :
    ∃ r : G →* AddMonoid.End M,
      (∀ x, IsLocallyConstant (fun g => r g x)) ∧
      ∀ g y, Tate.map (r g) (i y) = i (T.ρ g y) := by
  have hb := Tracelet.map_bijective (B := M) h.primary d
  choose r hr using fun g => hb.surjective (i.conj (T.ρ g))
  have he g y : Tate.map (r g) (i y) = i (T.ρ g y) := by simp [hr]
  refine ⟨⟨⟨r, hb.injective ?_⟩, fun g g' => hb.injective ?_⟩, ?_, he⟩
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := i.surjective y
    rw [he, map_one]; rfl
  · change Tate.map (r (g*g')) = Tate.map ((r g).comp (r g'))
    rw [Tate.map_comp]
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := i.surjective y
    rw [he, map_mul, LinearMap.comp_apply, he, he]; rfl
  · intro x
    let : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    obtain ⟨y, n, rfl⟩ := Tracelet.exists_eval h.primary d x
    have hc : Continuous (fun g => Tate.map (r g) y) := by
      obtain ⟨z, rfl⟩ := i.surjective y
      simp_rw [he]
      exact (IsModuleTopology.continuous_of_linearMap i.toLinearMap).comp
        (CRep.continuous_ρ continuous_id continuous_const)
    exact fun _ => (isOpen_discrete _).preimage (Tate.continuous_iff.mp hc n)

variable {E : Type} [AddCommGroup E] [Module ℚ_[p] E] [FiniteDimensional ℚ_[p] E]

private lemma joint_cont [TopologicalSpace E] [IsModuleTopology ℚ_[p] E]
    (ρ : Representation ℚ_[p] G E)
    (h : ∀ x (f : E →ₗ[ℚ_[p]] ℚ_[p]), Continuous (fun g => f (ρ g x))) :
    Continuous (fun x : G × E => ρ x.1 x.2) := by
  let b := Module.finBasis ℚ_[p] E
  have := _root_.IsModuleTopology.isTopologicalAddGroup ℚ_[p] E
  exact IsModuleTopology.continuous_family ρ (fun x =>
    (continuous_finsetSum Finset.univ (fun i _ =>
      (h x (b.coord i)).smul (continuous_const (y := b i)))).congr
      (fun g => b.sum_repr (ρ g x)))

public theorem realize [CompactSpace G] (ρ : Representation ℚ_[p] G E)
    (h : ∀ x (f : E →ₗ[ℚ_[p]] ℚ_[p]), Continuous (fun g => f (ρ g x))) :
    ∃ (D : Type) (_ : AddCommGroup D) (r : G →* AddMonoid.End D)
      (j : Vrat p D ≃ₗ[ℚ_[p]] E),
      Cofin p D ∧ Divisible D ∧
      (∀ x, IsLocallyConstant (fun g => r g x)) ∧
      ρ.ker ≤ r.ker ∧
      ∀ g x, j (map p (r g) x) = ρ g (j x) := by
  let := moduleTopology ℚ_[p] E
  have : IsModuleTopology ℚ_[p] E := ⟨rfl⟩
  have := _root_.IsModuleTopology.isTopologicalAddGroup ℚ_[p] E
  let W := CRep.of ρ (joint_cont ρ h)
  have : IsModuleTopology ℚ_[p] W := inferInstanceAs (IsModuleTopology ℚ_[p] E)
  have : Module.Finite ℚ_[p] W := inferInstanceAs (Module.Finite ℚ_[p] E)
  obtain ⟨L⟩ := CRep.exists_zLattice p W
  obtain ⟨D, _, hd, d, ⟨i⟩⟩ := discrete_module L.T (p := p)
  obtain ⟨r, hr, he⟩ := discrete_action L.T hd d i
  let j := (LinearEquiv.baseChange _ _ _ _ i.symm).trans L.invertsP.equiv
  have hj g x : j (map p (r g) x) = W.ρ g (j x) := by
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [h₁,h₂]
    | tmul a t =>
      obtain ⟨y, rfl⟩ := i.surjective t
      simp [j, he, L.inc.comm]
  refine ⟨D, _, r, j, hd, d, hr, ?_, hj⟩
  intro g hg
  change W.ρ g = 1 at hg
  change r g = AddMonoidHom.id _
  refine map_faithful hd d (LinearMap.ext fun x => j.injective ?_)
  rw [map_id, hj, hg]; rfl

end BSD.Moon.Vrat

namespace BSD.Moon.Box

open BSDSpec.Moon Common Plate Function
open Modular.Auto AlgebraicGeometry _root_.CategoryTheory CategoryTheory

variable {X : Land} {p : Nat.Primes} {A : Box X}
    {k : Type} [Field k] [Countable k]
    {η : spec k ⟶ X}

public structure IntegralSystem (p : Nat.Primes) (A : Box X) : Prop where
  lives : Lives A
  single : RawSingle A 0
  cofin (x) : Cofin p (A.stalk x)
  divisible (x) : Divisible (A.stalk x)

public theorem IntegralSystem.adic (h : IntegralSystem p A) : Adic p A :=
  ⟨fun x => (h.cofin x).of_surjective
    ((A.stalk x).bijective_classIso (h.single x).d).surjective, h.lives.lisse.strat⟩

public theorem IntegralSystem.divisible_H (h : IntegralSystem p A) (x) :
    Divisible (A.stalk x).H :=
  (h.divisible x).of_surjective
    ((A.stalk x).bijective_classIso (h.single x).d).surjective

public theorem IntegralSystem.pull {Y : Land} (f : Y ⟶ X) (h : IntegralSystem p A) :
    IntegralSystem p (pull f A) :=
  ⟨h.lives.pull f, fun _ => h.single _, fun _ => h.cofin _, fun _ => h.divisible _⟩

@[expose] public def singleFiber {D : DG} (p : Nat.Primes) (h : D.Single 0) :
    Vrat p D ≃ₗ[ℚ_[p]] (Vdg p D.H).slice 0 :=
  (Vdg.pure p h).trans
    { toFun x := ⟨x, Vdg.single_H p h x⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }

private theorem vgal_single (p) (s : Pin k) {A : Box (spec k)}
    (h : (A.stalk s.pt).Single 0) (σ : Gabs k) (x) :
    vgalN p s A 0 σ (singleFiber p h x) =
      singleFiber p h (Vrat.map p (A.gal s σ).toAddMonoidHom x) :=
  Subtype.ext (Vdg.mh_pure p h h ..)

private def homOfSingle {D : DG} (h : D.Single 0) (u : D →+ D) : D.Hom D :=
  ⟨u, fun i x hx => by
    rcases h.deg_eq_or_zero hx with rfl | rfl
    · exact h _
    rw [map_zero]; simp,
    fun x => by rw [h.d, h.d, map_zero]; simp⟩

/-- Fullness on generic rational representations, up to scalar. -/
public theorem IntegralSystem.full (h : IntegralSystem p A) (s : Pin k)
    (n : NormalGeneric η.scm)
    (u : (vgalN p s (Box.pull η A) 0).IntertwiningMap (vgalN p s (Box.pull η A) 0)) :
    let x := η s.pt
    let e := singleFiber p (h.single x)
    ∃ (f : A.raw A) (z : ℚ_[p]), z ≠ 0 ∧
      ∀ y, e (Vrat.map p (f x) y) = z • u (e y) := by
  intro x e
  obtain ⟨v, z, hz, hv⟩ := Vrat.map_full (h.cofin x) (h.divisible x)
    (e.symm.toLinearMap ∘ₗ u.toLinearMap ∘ₗ e.toLinearMap)
  have he (y) : e (Vrat.map p v y) = z • u (e y) := by
    simp [hv]
    rfl
  let B := Box.pull η A
  have hg (σ) :
      (B.gal s σ).toAddMonoidHom.comp v = v.comp (B.gal s σ).toAddMonoidHom := by
    apply Vrat.map_faithful (h.cofin x) (h.divisible x)
    apply LinearMap.ext; intro y
    have ee b : vgalN p s B 0 σ (e b) =
        e (Vrat.map p (B.gal s σ).toAddMonoidHom b) := vgal_single ..
    apply e.injective
    rw [← Vrat.map_map, ← Vrat.map_map, ← ee]
    refine (congrArg (vgalN p s B 0 σ) (he y)).trans (Eq.trans ?_ (he _).symm)
    rw [map_smul]
    exact congrArg (z • ·) ((u.isIntertwining _ _ σ (e y)).symm.trans (congrArg u (ee y)))
  obtain ⟨f, hf⟩ := normal_full' n (A := A) s h.lives
    (DG.iHom.ofHom (homOfSingle (h.single x) v))
    (fun σ a => DFunLike.congr_fun (hg σ) a)
  refine ⟨f, z, hz, ?_⟩
  change f x = _ at hf
  rw [hf]
  exact he

/-- Realizing an everywhere-unramified continuous rational representation
as the generic fibre of a lisse system. -/
public theorem realize_integral [IsAffine X.scm] (s : Pin k) (n : NormalGeneric η.scm)
    {E : Type} [AddCommGroup E] [Module ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    (ρ : Representation ℚ_[p] (Gabs k) E)
    (h : ∀ x (f : E →ₗ[ℚ_[p]] ℚ_[p]), Continuous (fun g => f (ρ g x)))
    (hu : ∀ (x : CP X.scm) σ, Lift η.scm x 1 σ → σ ∈ ρ.ker) :
    ∃ A : Box X, IntegralSystem p A ∧
      Nonempty ((vgalN p s (Box.pull η A) 0).Equiv ρ) := by
  have : CompactSpace (Gabs k) := compact_galois _ _
  obtain ⟨D, _, r, j, c, d, lc, ker, hj⟩ := Vrat.realize ρ h
  obtain ⟨A, l, single, i, hi⟩ := normal_rep' n s r lc
    (fun x σ hσ m => DFunLike.congr_fun (ker (hu x σ hσ) : r σ = 1) m)
  have all (y) : Cofin p (A.stalk y) ∧ Divisible (A.stalk y) := by
    obtain ⟨t⟩ := normal_focus n s.pt y
    let a := (AddEquiv.ofBijective _ (l t)).trans i
    exact ⟨c.of_surjective a.symm.surjective, d.of_surjective a.symm.surjective⟩
  let e := singleFiber p (single (η s.pt))
  let a := LinearEquiv.ofBijective _ (Vrat.map_bijective (p := p) i.toAddMonoidHom i.bijective)
  refine ⟨A, ⟨l, single, (all · |>.1), (all · |>.2)⟩, ?_⟩
  refine ⟨Representation.Equiv.mk ((e.symm.trans a).trans j) fun σ => ?_⟩
  apply LinearMap.ext; intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change j (a (e.symm (vgalN p s (Box.pull η A) 0 σ (e y)))) = ρ σ (j (a (e.symm (e y))))
  have he : vgalN p s (Box.pull η A) 0 σ (e y) =
      e (Vrat.map p ((Box.pull η A).gal s σ).toAddMonoidHom y) := vgal_single ..
  rw [he, e.symm_apply_apply, e.symm_apply_apply, ← hj]
  change j (Vrat.map p i.toAddMonoidHom _) =
    j (Vrat.map p _ (Vrat.map p i.toAddMonoidHom y))
  erw [Vrat.map_map, Vrat.map_map]
  have hi' : i.toAddMonoidHom.comp ((Box.pull η A).gal s σ).toAddMonoidHom =
      (r σ).comp i.toAddMonoidHom := DFunLike.ext _ _ (hi σ)
  rw [hi']
  rfl

variable [Algebra ℚ_[p] ℂ]

open BSDSpec.Trace
open scoped RepNotation

/-- All self-intertwiners lie in the span of the action by box
endomorphisms. -/
public theorem IntegralSystem.span (h : IntegralSystem p A) (s : Pin k)
    (n : NormalGeneric η.scm) :
    let W := rho s (h.adic.pull η) 0
    ∀ u : W.ρ →ᵣ W.ρ,
      u.toLinearMap ∈ Submodule.span ℂ
        {z | ∃ (f : A ⟶ A) (hf : Deg 0 f), rmap p (η s.pt) 0 hf = z} := by
  let x := η s.pt
  have := (h.adic.cofin x).v_slice_finite 0
  intro W
  apply baseChange_span (vgalN p s (Box.pull η A) 0)
  intro u
  obtain ⟨f, z, hz, he⟩ := h.full s n u
  have hf : f.Closed 0 := h.single.closed_raw h.single f
  suffices (hf.deg_dcl.vm_graded p x).slice 0 = z • u.toLinearMap by
    apply (Submodule.smul_mem_iff _ ((map_ne_zero (algebraMap _ ℂ)).mpr hz)).mp
    rw [algebraMap_smul, ← LinearMap.baseChange_smul, ← this]
    exact Submodule.subset_span ⟨_, hf.deg_dcl, rfl⟩
  apply LinearMap.ext; intro a
  obtain ⟨y, rfl⟩ := (singleFiber p (h.single x)).surjective a
  refine Eq.trans ?_ (he y)
  apply Subtype.ext
  rw [DG.Graded.coe_slice, hf.vm_dcl]
  exact Vdg.mh_pure p (h.single x) (h.single x) (hf.hom x) y

/-- A lisse integral system realizing R as a summand, with control
of eigenvalues by those of R. See `IntegralSystem.span` for the
projector property. -/
public theorem realizer [IsAffine X.scm] (s : Pin k) (n : NormalGeneric η.scm)
    {R : Rho (Gabs k)} (hs : R.Semisimple) (hw : Weak p R.char)
    (hu : ∀ x : CP X.scm, Unram η.scm R x) :
    ∃ (A : Box X) (h : IntegralSystem p A),
      let W := rho s (h.adic.pull η) 0
      Coloured R W ∧ ∃ (u : R.ρ →ᵣ W.ρ) (v : W.ρ →ᵣ R.ρ), ∀ x, v (u x) = x := by
  have : CompactSpace (Gabs k) := compact_galois _ _
  obtain ⟨E, _, _, _, σ, h, ker, c, v, hv⟩ := rational_enlargement hs hw
  obtain ⟨A, h, ⟨e⟩⟩ := realize_integral s n σ h (fun x g hg => ker (hu x g hg))
  refine ⟨A, h, ?_⟩
  intro W
  let i := e.baseChangeEquiv ℂ
  have hi : W.Iso (Rho.of (σ.baseChange ℂ)) := ⟨i⟩
  obtain ⟨u, hu⟩ := Representation.IsSemisimpleRepresentation.rightInverse c.semisimple v hv
  refine ⟨⟨hi.semisimple_iff.mpr c.semisimple, hi.roots_eq.symm ▸ c.roots⟩,
    i.symm.toIntertwiningMap.comp u, v.comp i.toIntertwiningMap, fun x => ?_⟩
  change v (i (i.symm (u x))) = x
  rw [i.apply_symm_apply, hu]

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
