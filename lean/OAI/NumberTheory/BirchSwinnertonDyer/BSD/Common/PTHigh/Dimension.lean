module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Present
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Devissage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerCores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer

/-!
# Dévissage arguments for dimension and finiteness

For a cohomological functor on G-modules we give a criterion for vanishing
in degree >2 on finite discrete modules. Assume these high degrees are
effaceable along injections among modules killed by p (any prime p); also
that for coefficients coinduced from a cyclic module of order p certain
trace maps (from coinductions on arbitrarily small subgroups) are
surjective in degree 2. Then:

1. Verify the right exactness property on modules killed by p: every epi
   ending in M induces a surjection in degree 2. This property is closed
   under extension, and holds for coinduced cyclic modules by the trace
   assumption. This suffices by dévissage.
2. Now by effacement and the long exact sequence, degree 3 vanishes; keep
   going for higher degrees. Then pass to all finite coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.PTHigh

open _root_.CategoryTheory CategoryTheory Function Topology _root_.HomologicalComplex HomologicalComplex CRep

variable {G : Type} [Group G] [TopologicalSpace G]
    {X Y Z : CRep ℤ G} {i : X ⟶ Y} {q : Y ⟶ Z}

section Single

variable (F : CRep ℤ G ⥤ ModuleCat.{0} ℤ)

/-- Half exact functor. -/
def Half : Prop :=
  ∀ ⦃X Y Z : CRep ℤ G⦄ ⦃i : X ⟶ Y⦄ ⦃q : Y ⟶ Z⦄,
    StrictSES i q → ExactPair (F.map i) (F.map q)

/-- Right exactness tested at X, within modules killed by p. -/
def Right (p : Nat.Primes) (X : CRep ℤ G) : Prop :=
  ∀ {Y : CRep ℤ G} [Finite Y] [DiscreteTopology Y], KilledBy p.val Y →
    ∀ (f : Y ⟶ X), Surjective f → Surjective (F.map f)

variable {F} (hF : Half F) {p : Nat.Primes}

include hF in
lemma Half.zero [DiscreteTopology X] (h : Subsingleton X) :
    Subsingleton (F.obj X) := by
  have e : StrictSES (𝟙 X) (𝟙 X) :=
    .of_discrete injective_id
      (fun _ => ⟨fun _ => ⟨_, rfl⟩, fun _ => h.elim ..⟩) surjective_id
  have a := (hF e).ex
  rw [F.map_id] at a
  exact ⟨fun x y =>
    (a.apply_apply_eq_zero x).trans (a.apply_apply_eq_zero y).symm⟩

lemma Right.lift [Finite X] [DiscreteTopology X]
    [Finite Y] [DiscreteTopology Y]
    (h : Right F p X) (kx : KilledBy p.val X) (ky : KilledBy p.val Y)
    (f : Y ⟶ Z) (hf : Surjective f) (a : X ⟶ Z) (x : F.obj X) :
    ∃ y, F.map f y = F.map a x := by
  let d := (snd X Y ≫ f) - (fst X Y ≫ a)
  let i := d.kerι ≫ fst X Y
  let j := d.kerι ≫ snd X Y
  have e : j ≫ f = i ≫ a := hom_ext fun z => sub_eq_zero.mp z.prop
  have hi : Surjective i := by
    intro z
    obtain ⟨y,hy⟩ := hf (a z)
    exact ⟨⟨(z,y), sub_eq_zero.mpr hy⟩, rfl⟩
  have k : KilledBy p.val d.ker := fun z =>
    Subtype.ext (Prod.ext (kx (i z)) (ky (j z)))
  obtain ⟨w,rfl⟩ := h k i hi x
  refine ⟨F.map j w, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, e, F.map_comp,
    ConcreteCategory.comp_apply]

lemma Right.retract [Finite Y] [DiscreteTopology Y]
    (ky : KilledBy p.val Y) (r : Retract X Y)
    (h : Right F p Y) : Right F p X := by
  intro T _ _ k f hf x
  obtain ⟨y,e⟩ := h.lift ky k f hf r.r (F.map r.i x)
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, r.retract, F.map_id] at e
  exact ⟨y,e⟩

lemma Right.iso (e : X ≅ Y)
    (h : Right F p Y) : Right F p X := by
  intro T _ _ k f hf x
  obtain ⟨y,hy⟩ := h k (f ≫ e.hom) (e.hom.bijective.surjective.comp hf)
    (F.map e.hom x)
  rw [F.map_comp, ConcreteCategory.comp_apply] at hy
  exact ⟨y, (ConcreteCategory.bijective_of_isIso (F.map e.hom)).injective hy⟩

include hF in
lemma Half.dev : DevissageP p (Right F p) where
  zero _ _ _ _ h _ _ _ _ _ _ _ := ⟨0,(hF.zero h).elim ..⟩
  ext {X Y Z} _ _ _ _ _ _ {i q} kx _ _ e hx hz := by
    intro T _ _ k f hf y
    obtain ⟨t,ht⟩ := hz k (f ≫ q) (e.surjective.comp hf) (F.map q y)
    rw [F.map_comp, ConcreteCategory.comp_apply] at ht
    obtain ⟨x,hx'⟩ := ((hF e).ex (y - F.map f t)).mp (by rw [map_sub, ht, sub_self])
    obtain ⟨t',ht'⟩ := hx.lift kx k f hf i x
    exact ⟨t' + t, by rw [map_add, ht', hx', sub_add_cancel]⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The coinduction test for a property. -/
def Test (p : Nat.Primes) (P : CRep ℤ G → Prop) : Prop :=
  ∃ (Y : CRep ℤ G) (_ : DiscreteTopology Y), CyclicOf p.val Y ∧
    ∀ U : Subgroup G, IsOpen (U : Set G) → p.val.Coprime U.index →
      ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
        (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ),
        φ.range = U ∧ P ((Y.res φ).coind φ hφ)

include hF in
lemma Half.right_of_test (h : Test p (Right F p))
    (X : CRep ℤ G) [Finite X] [DiscreteTopology X] (k : KilledBy p.val X) :
    Right F p X := by
  obtain ⟨_,_,hy,hc⟩ := h
  exact devissage_coind hF.dev (fun _ => Right.retract) hy hc X k

/-- To verify the test for right exactness, for each coinduced module
it suffices to test surjectivity on the traces using smaller subgroups. -/
lemma right_coind
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ)
    {Y : CRep ℤ H} [DiscreteTopology Y] (h : CyclicOf p.val Y)
    (htr : ∀ U : Subgroup H, IsOpen (U : Set H) →
      ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D)
        (ψ : D →ₜ* H) (hψ : IsOpenEmbedding ψ),
        ψ.range ≤ U ∧ Surjective (F.map ((Y.coindTrace ψ hψ).coind φ hφ))) :
    Right F p (Y.coind φ hφ) := by
  intro M _ _ k f hf x
  obtain ⟨U,hU,h'⟩ := exists_lift_coind φ hφ h k f hf
  obtain ⟨D,_,_,ψ,hψ,hD,hs⟩ := htr U hU
  obtain ⟨g,hg⟩ := h' ψ hψ hD
  rw [← hg, F.map_comp] at hs
  obtain ⟨z,hz⟩ := hs x
  exact ⟨F.map g z, hz⟩

end Single

lemma zero_middle {R : Type} [Ring R] {X Y Z : ModuleCat R} {i : X ⟶ Y} {q : Y ⟶ Z}
    (e : ExactPair i q) (hx : Subsingleton X) (hz : Subsingleton Z) : Subsingleton Y := by
  have (y : Y) : y = 0 := by
    obtain ⟨x,rfl⟩ := (e.ex y).mp (hz.elim ..)
    rw [hx.elim x 0, map_zero]
  exact ⟨fun x y => (this x).trans (this y).symm⟩

namespace Half
variable {F : CRep ℤ G ⥤ ModuleCat.{0} ℤ} (hF : Half F)
    {S : Finset Nat.Primes} [DiscreteTopology X]

include hF

lemma zero_all [Finite X]
    (hp : ∀ (p : Nat.Primes) (X : CRep ℤ G) [Finite X] [DiscreteTopology X],
      KilledBy p.val X → Subsingleton (F.obj X)) :
    Subsingleton (F.obj X) := by
  obtain ⟨_,h⟩ := (eventually_admissible X).exists
  refine devissage (fun Y _ _ _ => Subsingleton (F.obj Y))
    (fun _ _ _ _ => hF.zero) (fun Y _ _ _ p _ => hp p Y) ?_ h
  exact fun e hx hz _ => zero_middle (hF e) hx hz

variable [IsTopologicalGroup G] [CompactSpace G]

lemma finite_adm (h : Admissible S X)
    (ht : ∀ p ∈ S, Test p (fun Y => Finite (F.obj Y))) :
    Finite (F.obj X) := by
  have h0 (Y : CRep ℤ G) [DiscreteTopology Y] (hy : Subsingleton Y) :
      Finite (F.obj Y) :=
    letI := hF.zero hy
    inferInstance
  have := h.finite
  refine devissage (fun Y _ _ _ => Finite (F.obj Y)) (fun Y _ _ _ => h0 Y) ?_ ?_ h
  · intro M _ _ _ p hp k
    obtain ⟨_,_,hy,hc⟩ := ht p hp
    refine devissage_coind ⟨fun Y _ _ _ => h0 Y,
      fun _ _ _ e => finite_of_exactPair (hF e)⟩ ?_ hy hc M k
    intro Y Z _ _ _ _ _ _ r hz
    exact Finite.of_injective _ ((ModuleCat.mono_iff_injective (r.map F).i).mp inferInstance)
  · exact fun e hx hz _ => finite_of_exactPair (hF e) hx hz

lemma finite_all [Finite X]
    (ht : ∀ p, Test p (fun Y => Finite (F.obj Y))) : Finite (F.obj X) := by
  obtain ⟨_,h⟩ := (eventually_admissible X).exists
  exact hF.finite_adm h fun p _ => ht p

end Half

variable (C : CRep ℤ G ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ)

/-- Sends strict SES to SES. -/
def Strict (C : CRep ℤ G ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ) : Prop :=
  ∀ ⦃X Y Z : CRep ℤ G⦄ ⦃i : X ⟶ Y⦄ ⦃q : Y ⟶ Z⦄,
    StrictSES i q → IsSES (C.map i) (C.map q)

abbrev coh (j : ℤ) := C ⋙ homologyFunctor _ _ j

def Efface : Prop :=
  ∀ (p : Nat.Primes) (j : ℤ), 2 < j →
    ∀ (X : CRep ℤ G) [Finite X] [DiscreteTopology X],
      KilledBy p.val X → ∀ (x : (coh C j).obj X),
        ∃ (Y : CRep ℤ G) (_ : Finite Y) (_ : DiscreteTopology Y) (f : X ⟶ Y),
          KilledBy p.val Y ∧ Function.Injective f ∧ (coh C j).map f x = 0

namespace Strict

variable {C} (hC : Strict C)
include hC

lemma half (j : ℤ) : Half (coh C j) := fun _ _ _ _ _ e => (hC e).exact₂ j

variable (he : Efface C) [Finite X] [DiscreteTopology X]
include he

lemma zero_step (p : Nat.Primes) (j : ℤ) (hj : 2 ≤ j)
    (hr : ∀ (Y : CRep ℤ G) [Finite Y] [DiscreteTopology Y], KilledBy p.val Y →
      Right (coh C j) p Y)
    (k : KilledBy p.val X) :
    Subsingleton ((coh C (j+1)).obj X) := by
  suffices ∀ x : (coh C (j+1)).obj X, x = 0 from
    ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨Y,_,_,f,ky,hf,hx⟩ := he p (j+1) (by omega) X k x
  have e := f.strictSES_coker hf
  obtain ⟨y,rfl⟩ := (((hC e).exact₁ j).ex x).mp hx
  have := f.finite_coker
  have := f.discrete_coker
  have kq : KilledBy p.val f.coker := ky.of_surjective _ e.surjective
  exact (((hC e).exact₃ j).ex y).mpr (hr _ kq ky _ e.surjective y)

/-- The dimension criterion. -/
theorem vanish [IsTopologicalGroup G] [CompactSpace G]
    (ht : ∀ p, Test p (Right (coh C 2) p))
    (j : ℤ) (hj : 2 < j) :
    Subsingleton ((coh C j).obj X) := by
  refine (hC.half j).zero_all ?_
  intro p
  have hr (n : ℤ) (hn : 2 ≤ n) :
      ∀ (Y : CRep ℤ G) [Finite Y] [DiscreteTopology Y], KilledBy p.val Y →
        Right (coh C n) p Y := by
    induction n, hn using Int.leInduction with
    | base => exact (hC.half 2).right_of_test (ht p)
    | succ i hi ih =>
      intro Y _ _ k _ _ _ _ _ _ y
      exact ⟨0, (hC.zero_step he p i hi ih k).elim ..⟩
  obtain ⟨n,rfl⟩ : ∃ n, j = n + 1 := ⟨j-1, by omega⟩
  intro Y _ _ k
  exact hC.zero_step he p n (by omega) (hr n (by omega)) k

end Strict

lemma strict_cochains [IsTopologicalGroup G] :
    Strict (cochainsFunctor ℤ G) := fun _ _ _ _ _ e => e.cochains

end BSD.Common.PTHigh

/-!
# Local high degrees

For a local field (nonarchimedean characteristic zero), the absolute
Galois group has cohomological dimension ≤2 on finite coefficients and
the cohomology groups are finite. Use local invariants to obtain
surjectivity on H² of the trace maps, then dimension criterion.
-/

namespace BSD.Common.PTHigh

open _root_.CategoryTheory CategoryTheory CRep Function Topology

section Helpers

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (M : CRep ℤ G)

lemma finite_H_nonpos [Finite M] (j : ℤ) (h : j ≤ 0) : Finite (M.H j) := by
  rcases h.lt_or_eq with h | rfl
  · have := M.subsingleton_H_neg _ h
    infer_instance
  exact Finite.of_injective _ M.h0Equiv.injective

lemma finite_H_coind (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) {X Y : CRep ℤ H}
    (e : X ≅ Y) (j : ℤ) (h : Finite (Y.H j)) : Finite ((X.coind φ hφ).H j) := by
  let i : (X.coind φ hφ).H j ≅ Y.H j := shapiroH φ hφ X j ≪≫ (HFunctor _ _ j).mapIso e
  exact Finite.of_injective _ (ConcreteCategory.bijective_of_isIso i.hom).1

lemma surj_H_coind (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) {X Y : CRep ℤ H}
    (f : X ⟶ Y) (j : ℤ) (h : Surjective (f.H j)) :
    Surjective ((f.coind φ hφ).H j) := by
  intro x
  obtain ⟨y,hy⟩ := h ((shapiroH φ hφ Y j).hom x)
  obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (shapiroH φ hφ X j).hom).2 y
  refine ⟨z, (ConcreteCategory.bijective_of_isIso (shapiroH φ hφ Y j).hom).1 ?_⟩
  rwa [← ConcreteCategory.comp_apply, shapiroH_naturality, ConcreteCategory.comp_apply]

lemma bij_H_iso {X Y : CRep ℤ G} (f : X ⟶ Y) [IsIso f] (j : ℤ) : Bijective (f.H j) :=
  ConcreteCategory.bijective_of_isIso ((HFunctor ℤ G j).map f)

variable [CompactSpace G] [TotallyDisconnectedSpace G]

lemma efface_H [Finite M] [DiscreteTopology M] {n : ℕ} (k : KilledBy n M)
    (j : ℤ) (hj : 0 < j) (x : M.H j) :
    ∃ (Y : CRep ℤ G) (_ : Finite Y) (_ : DiscreteTopology Y) (f : M ⟶ Y),
      KilledBy n Y ∧ Function.Injective f ∧ f.H j x = 0 := by
  obtain ⟨N,hN⟩ := (M.eventually_efface_quotient hj x).exists
  exact ⟨_, inferInstance, inferInstance, M.tableUnit N.quotient,
    M.killedBy_table _ k, (M.tableSES _).injective, hN⟩

lemma efface_cochains : Efface (cochainsFunctor ℤ G) :=
  fun _ _ hj M _ _ k => efface_H M k _ (by omega)

end Helpers

variable (F : Type) [NontriviallyNormedField F] [LocalFld F]

private lemma surj_trace {E : Type} [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] [FiniteDimensional F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    (n : ℕ) [NeZero n] :
    Surjective (((muRep F n).coindTrace _ (GalAbs.restrict_isOpenEmbedding i)).H 2) := by
  intro x
  obtain ⟨y,hy⟩ := (muInv_range E n _).mpr (nsmul_muInv _ _ x)
  have h := muInv_cores_inv i n y
  rw [cores, ConcreteCategory.comp_apply, hy] at h
  exact ⟨_, muInv_injective F n h⟩

private lemma test_local (p : Nat.Primes) :
    Test p (Right (HFunctor ℤ (GalAbs F) 2) p) := by
  refine ⟨muRep F p.val, inferInstance, muRep.isCyclicOf _ _, ?_⟩
  intro U ho _
  obtain ⟨E,_,_,_,_,i,hu,-⟩ := GalAbs.exists_local_extension U ho
  have hi := GalAbs.restrict_isOpenEmbedding i
  refine ⟨_,_,_,inferInstance,_,hi,hu,
    Right.iso ((coindFunctor _ hi).mapIso (muRep.restrictIso _ i)) ?_⟩
  refine right_coind _ hi (muRep.isCyclicOf _ _) fun V ho => ?_
  obtain ⟨L,_,_,_,_,j,hv,-⟩ := GalAbs.exists_local_extension V ho
  exact ⟨_,_,_,_,GalAbs.restrict_isOpenEmbedding j, hv.le,
    surj_H_coind _ hi _ 2 (surj_trace E j _)⟩

variable (M : CRep ℤ (GalAbs F)) [DiscreteTopology M] [Finite M]

theorem vanish_local (j : ℤ) (hj : 2 < j) : Subsingleton (M.H j) :=
  Strict.vanish (X := M) strict_cochains efface_cochains (test_local F) j hj

variable {F M} in
theorem surj_local {X : CRep ℤ (GalAbs F)} [DiscreteTopology X]
    (f : M ⟶ X) (hf : Surjective f) : Surjective (f.H 2) := by
  intro x
  exact (((f.strictSES_ker hf).exact₃ 2).ex x).mp
    ((vanish_local _ f.ker (2+1) (by decide)).elim ..)

lemma finite_H_deg {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : CRep ℤ G) [Finite X]
    (h₁ : Finite (X.H 1)) (h₂ : Finite (X.H 2))
    (hh : ∀ j, 2 < j → Finite (X.H j)) (j : ℤ) : Finite (X.H j) := by
  rcases le_or_gt j 0 with hj|hj
  · exact finite_H_nonpos _ _ hj
  rcases (show j = 1 ∨ j = 2 ∨ 2 < j by omega) with rfl|rfl|h
  · exact h₁
  · exact h₂
  · exact hh _ h

private lemma finite_local_mu (n : ℕ) [NeZero n] : ∀ j, Finite ((muRep F n).H j) := by
  apply finite_H_deg
  · have := muRep.finite_localH1 F n
    exact Finite.of_injective _ (muRep F n).h1Equiv.injective
  · let f := (muInv F n).codRestrict (QModZ.torsion n) (nsmul_muInv F n)
    exact Finite.of_injective f (fun _ _ h => muInv_injective F n (congrArg Subtype.val h))
  · intro j hj
    have := vanish_local F (muRep F n) j hj
    infer_instance

theorem finite_local (j : ℤ) : Finite (M.H j) := by
  refine (strict_cochains.half j).finite_all (X := M) fun p => ?_
  refine ⟨muRep F p.val, inferInstance, muRep.isCyclicOf _ _, ?_⟩
  intro U ho _
  obtain ⟨E,_,_,_,_,i,hu,-⟩ := GalAbs.exists_local_extension U ho
  have hi := GalAbs.restrict_isOpenEmbedding i
  exact ⟨_,_,_,inferInstance,_,hi,hu,
    finite_H_coind _ hi (muRep.restrictIso _ i) j (finite_local_mu E _ j)⟩

end BSD.Common.PTHigh

end OAI.NumberTheory.BirchSwinnertonDyer
