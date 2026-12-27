module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CoindExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import OAI.NumberTheory.BirchSwinnertonDyer.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cartier
import Mathlib.GroupTheory.Sylow

/-!
# Presentations by coinduced cyclic modules

Finite discrete modules (compact group) killed by n>0 can be covered and
embedded using sums of coinductions from an open subgroup, of a restricted
cyclic module of order n.
In the cases of interest, the subgroup will be realized
as an extension of fields and the cyclic module as roots of unity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.GalAbs

open scoped LocalNorm in
lemma exists_local_extension {K : Type} [NontriviallyNormedField K] [LocalFld K]
    (U : Subgroup (GalAbs K)) (h : IsOpen (U : Set (GalAbs K))) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L)
      (_ : NormedAlgebra K L) (_ : FiniteDimensional K L)
      (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L),
      (restrict i).range = U ∧ (U.Normal ↔ IsGalois K L) := by
  obtain ⟨L, hL, e, i, hu, -⟩ := exists_intermediate U h
  exact ⟨L, _, inferInstance, _, hL, i, hu, e⟩

end BSD.GalAbs

namespace BSD.Common
open CategoryTheory Topology Function

section Mu

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

lemma muRep.isCyclicOf (F : Type) [Field F] [CharZero F] [NeZero n] :
    CyclicOf n (muRep F n) := ⟨NeZero.ne _, inferInstance, muRep.card ..⟩

def muRep.restrictIso [CharZero K] [CharZero L] [NeZero n] :
    (muRep K n).res (GalAbs.restrict i) ≅ muRep L n := asIso (muRep.along n i)

variable [NumberField K] [NumberField L] [Places K] [Places L]
    {n} {S : Finset Nat.Primes} (hn : SupportedOn S n)

lemma muS.isCyclicOf (F : Type) [Field F] [NumberField F] [Places F] :
    CyclicOf n (muS F n hn) :=
  letI : NeZero n := ⟨hn.ne_zero⟩
  muRep.isCyclicOf n F

def muS.restrictIso :
    (muS K n hn).res (GalS.restrict S i) ≅ muS L n hn :=
  letI : NeZero n := ⟨hn.ne_zero⟩
  let e := muRep.restrictIso n i
  { hom := CRep.ofRes _ (GalRam.proj_surjective L _) e.hom
    inv := CRep.ofRes _ (GalRam.proj_surjective L _) e.inv
    hom_inv_id := CRep.hom_ext fun x => congrArg (·.hom x) e.hom_inv_id
    inv_hom_id := CRep.hom_ext fun x => congrArg (·.hom x) e.inv_hom_id }

end Mu

variable {n : ℕ}

namespace CyclicOf
variable {Y A B : Type*} [AddCommGroup Y] [AddCommGroup A] [AddCommGroup B]
    (h : CyclicOf n Y)

include h

lemma exists_map_gen (k : KilledBy n A)
    {y : Y} (hy : ∀ z, z ∈ AddSubgroup.zmultiples y) (a : A) :
    ∃ f : Y →+ A, f y = a := by
  have hd : addOrderOf a ∣ addOrderOf y := by
    rw [addOrderOf_eq_card_of_forall_mem_zmultiples hy, h.card,
      addOrderOf_dvd_iff_nsmul_eq_zero]
    exact k _
  exact ⟨_, addMonoidHomOfForallMemZMultiples_apply_gen hy hd⟩

lemma exists_lift (k : KilledBy n A) (f : A →+ B) (hf : Surjective f) (g : Y →+ B) :
    ∃ g' : Y →+ A, f.comp g' = g := by
  have := h.cyclic
  obtain ⟨y,hy⟩ := IsAddCyclic.exists_generator (α := Y)
  obtain ⟨a,ha⟩ := hf (g y)
  obtain ⟨g',he⟩ := h.exists_map_gen k hy a
  exact ⟨g', (AddMonoidHom.eq_iff_eq_on_generator hy _ _).mpr
    ((congrArg f he).trans ha)⟩

end CyclicOf

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup G]

namespace CRep

lemma exists_open_add (M Y : CRep ℤ G) [Finite M] [Finite Y]
    [DiscreteTopology M] [DiscreteTopology Y] :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∀ {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G), φ.range ≤ U →
        ∀ f : M →+ Y, ∃ g : M.res φ ⟶ Y.res φ, ∀ x, g x = f x := by
  refine ⟨M.ρ.ker ⊓ Y.ρ.ker, M.isOpen_ker.inter Y.isOpen_ker, ?_⟩
  intro H _ _ φ h f
  refine ⟨Hom.ofAdd f ?_ continuous_of_discreteTopology, fun _ => rfl⟩
  intro a x
  change f (M.ρ (φ a) x) = Y.ρ (φ a) (f x)
  have e := h (show φ a ∈ φ.range from ⟨_,rfl⟩)
  rw [show M.ρ _ = 1 from e.1, show Y.ρ _ = 1 from e.2]
  rfl

/-- Embed into copies of a coinduction. -/
lemma exists_embedding_coind (M : CRep ℤ G) [Finite M] [DiscreteTopology M]
    (k : KilledBy n M) {Y : CRep ℤ G} [DiscreteTopology Y] (h : CyclicOf n Y) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∀ {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G)
        (hφ : IsOpenEmbedding φ), φ.range ≤ U →
          ∃ (I : Type) (_ : Finite I)
            (f : M ⟶ pi (fun _ : I => (Y.res φ).coind φ hφ)), Injective f := by
  have := h.finite
  obtain ⟨U,o,he⟩ := exists_open_add M Y
  refine ⟨U,o,?_⟩
  intro H _ _ φ hφ hU
  choose g hg using he φ hU
  refine ⟨M →+ Y, Finite.of_injective _ DFunLike.coe_injective,
    pi.lift (fun f => coindLift φ hφ (g f)), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply h.eq_zero k
  intro f
  have : (coindLift φ hφ (g f) x).1 1 = 0 := congrArg (fun a => (a f).1 1) hx
  rwa [coindLift_apply, hg, map_one, Module.End.one_apply] at this

section Pi
variable {R I : Type} [CommRing R] [Fintype I]
    {X : I → CRep R G} {Y : CRep R G}

def pi.desc (f : ∀ i, X i ⟶ Y) : pi X ⟶ Y := ∑ i, pi.π X i ≫ f i

omit [IsTopologicalGroup G] in
@[reassoc]
lemma pi.ι_desc (f : ∀ i, X i ⟶ Y) (i) : pi.ι X i ≫ pi.desc f = f i := by
  rw [desc, Preadditive.comp_sum, Fintype.sum_eq_single i]
  · rw [pi.ι_π_assoc]
  · intro j h
    rw [pi.ι_π_ne_assoc X h.symm, Limits.zero_comp]

end Pi

variable [CompactSpace G]

/-- Present as quotient of copies of a coinduction. -/
lemma exists_cover_coind (M : CRep ℤ G) [Finite M] [DiscreteTopology M]
    (k : KilledBy n M) {Y : CRep ℤ G} [DiscreteTopology Y] (h : CyclicOf n Y) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∀ {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G)
        (hφ : IsOpenEmbedding φ), φ.range ≤ U →
          ∃ (I : Type) (_ : Finite I)
            (f : pi (fun _ : I => (Y.res φ).coind φ hφ) ⟶ M), Surjective f := by
  have := h.finite
  obtain ⟨U,o,he⟩ := exists_open_add Y M
  refine ⟨U,o,?_⟩
  intro H _ _ φ hφ hU
  have := h.cyclic
  obtain ⟨y,hy⟩ := IsAddCyclic.exists_generator (α := Y)
  have (x : M) : ∃ g : Y.res φ ⟶ M.res φ, g y = x := by
    obtain ⟨f,hf⟩ := h.exists_map_gen k hy x
    obtain ⟨g,hg⟩ := he φ hU f
    exact ⟨g,(hg y).trans hf⟩
  choose g hg using this
  let := Fintype.ofFinite M
  let a (x : M) : (Y.res φ).coind φ hφ ⟶ M := coindDesc φ hφ (g x)
  refine ⟨M, inferInstance, pi.desc a, fun x => ?_⟩
  let z := coindUnit φ hφ (Y.res φ) y
  have hx : a x z = x :=
    (congrArg (·.hom y) (coindUnit_desc φ hφ (g x))).trans (hg x)
  exact ⟨_, (congrArg (·.hom z) (pi.ι_desc a x)).trans hx⟩

/-- Given a surjection onto a coinduced cyclic module, a further
coinduction can lift the trace map through it. This is where we need
the source also to be killed by n. -/
lemma exists_lift_coind [IsTopologicalGroup H] [CompactSpace H]
    (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ)
    {Y : CRep ℤ H} [DiscreteTopology Y] (h : CyclicOf n Y)
    {M : CRep ℤ G} [Finite M] [DiscreteTopology M] (k : KilledBy n M)
    (f : M ⟶ Y.coind φ hφ) (hf : Surjective f) :
    ∃ U : Subgroup H, IsOpen (U : Set H) ∧
      ∀ {D : Type} [Group D] [TopologicalSpace D] (ψ : D →ₜ* H)
        (hψ : IsOpenEmbedding ψ), ψ.range ≤ U →
          ∃ g, g ≫ f = (Y.coindTrace ψ hψ).coind φ hφ := by
  have := h.finite
  obtain ⟨U,o,he⟩ := exists_open_add Y (M.res φ)
  refine ⟨U,o,?_⟩
  intro D _ _ ψ hψ hU
  obtain ⟨a,ha⟩ := h.exists_lift k f.hom.toAddMonoidHom hf
    (coindUnit φ hφ Y).hom.toAddMonoidHom
  obtain ⟨g,hg⟩ := he ψ hU a
  have hv (y) : f (g y) = coindUnit φ hφ Y y := by
    rw [hg]
    exact DFunLike.congr_fun ha y
  let u := coindDesc (M := M.res φ) ψ hψ g
  refine ⟨coindDesc φ hφ u, coind_desc_ext _ _ ?_⟩
  rw [coindUnit_naturality]
  refine (coindUnit_desc_assoc φ hφ u (f.res φ)).trans (coind_desc_ext _ _ ?_)
  refine (coindUnit_desc_assoc (M := M.res φ) ψ hψ g ((f.res φ).res ψ)).trans ?_
  refine Eq.trans ?_ (coindUnit_trace_assoc Y ψ hψ ((coindUnit φ hφ Y).res ψ)).symm
  exact hom_ext hv

end CRep

open CRep

variable {R : Type} [CommRing R]

lemma KilledBy.coind (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ)
    {X : CRep R H} (k : KilledBy n X) : KilledBy n (X.coind φ hφ) := by
  intro x
  ext g
  exact k (x.1 g)

lemma Admissible.coind [CompactSpace G] (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ)
    {S : Finset Nat.Primes} {X : CRep R H} (k : Admissible S X) :
    Admissible S (X.coind φ hφ) := by
  have := k.finite
  have := X.finite_coind φ hφ
  exact ((KilledBy.card _).coind φ hφ).admissible k.supported

omit [IsTopologicalGroup G] in
lemma KilledBy.piRep {I : Type} {X : I → CRep R G} (k : ∀ i, KilledBy n (X i)) :
    KilledBy n (pi X) :=
  fun _ => funext fun i => k i _

/-- A module is a retract of its coinduced restriction when the index
is coprime to its exponent. -/
lemma CRep.retract_coind [CompactSpace G] (M : CRep R G)
    (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) (k : KilledBy n M)
    (hc : n.Coprime φ.range.index) :
    Nonempty (Retract M ((M.res φ).coind φ hφ)) := by
  obtain ⟨a,b,h⟩ : IsCoprime (n : ℤ) (φ.range.index : ℤ) := by
    rwa [Int.isCoprime_iff_nat_coprime]
  refine ⟨⟨M.coindDiag φ hφ, b • M.coindTrace φ hφ, hom_ext fun x => ?_⟩⟩
  have he : M.coindTrace φ hφ (M.coindDiag φ hφ x) = φ.range.index • x :=
    congrArg (·.hom x) (M.coindDiag_trace φ hφ)
  change b • (M.coindTrace φ hφ (M.coindDiag φ hφ x)) = x
  rw [he]
  have hx := congrArg (· • x) h
  rwa [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, k, smul_zero,
    zero_add, one_smul] at hx

end BSD.Common

/-!
# Dévissage by coinduced cyclic modules

To check a property closed under extensions and retracts on modules killed
by p, it suffices to check on coinductions of a fixed module of order p from
varying open subgroups (with index prime to p).

The proof restricts to a Sylow subgroup in a finite quotient and constructs
the filtration there, by finding fixed points in Hom modules.
-/

namespace BSD.Common.CRep
open CategoryTheory Topology Function

variable {p : Nat.Primes}
    {G : Type} [Group G] [TopologicalSpace G]

variable {Q : Type} [Group Q] (hp : IsPGroup p.val Q)
    (f : G →* Q) (hf : Surjective f)

include hp hf in
private theorem exists_fixed (M : CRep ℤ G) [Finite M] (hd : p.val ∣ Nat.card M)
    (h : f.ker ≤ M.ρ.ker) :
    ∃ x : M, (∀ g, M.ρ g x = x) ∧ x ≠ 0 := by
  choose s hs using (show Surjective f from hf)
  have e (g : G) : M.ρ (s (f g)) = M.ρ g := by
    have : M.ρ (s (f g) * g⁻¹) = 1 := h (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel])
    rw [← one_mul (M.ρ g), ← this, ← map_mul, inv_mul_cancel_right]
  let : MulAction Q M := {
    smul := fun q => M.ρ (s q)
    one_smul := fun x => by
      change M.ρ (s 1) x = x
      rw [← f.map_one, e, map_one, Module.End.one_apply]
    mul_smul := fun q r x => by
      obtain ⟨a,rfl⟩ := hf q
      obtain ⟨b,rfl⟩ := hf r
      change M.ρ (s _) x = M.ρ (s _) (M.ρ (s _) x)
      rw [← map_mul, e, e, e, map_mul, Module.End.mul_apply]
  }
  obtain ⟨x,hx,hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd
    (a := 0) (fun _ => map_zero _)
  exact ⟨x, fun g => by rw [← e]; exact hx (f g), hne.symm⟩

variable [IsTopologicalGroup G]

include hp hf in
private theorem exists_surj
    {Y : CRep ℤ G} [DiscreteTopology Y] (h : CyclicOf p.val Y) (hy : f.ker ≤ Y.ρ.ker)
    (M : CRep ℤ G) [Finite M] [DiscreteTopology M] [Nontrivial M]
    (k : KilledBy p.val M) (hm : f.ker ≤ M.ρ.ker) :
    ∃ u : M ⟶ Y, Surjective u ∧ ∃ x : M, u x ≠ 0 := by
  have := h.finite
  have hd : p.val ∣ Nat.card (M.cartier Y) := by
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    rw [card_cartier M Y h k, ← addOrderOf_eq_prime (k x) hx]
    exact addOrderOf_dvd_natCard x
  have hk : f.ker ≤ (M.cartier Y).ρ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    ext a x
    have e := cartier_ρ_apply_ρ g a x
    rw [MonoidHom.mem_ker.mp (hm hg), MonoidHom.mem_ker.mp (hy hg)] at e
    exact e
  obtain ⟨a,ha,hne⟩ := exists_fixed hp f hf (M.cartier Y) hd hk
  let u := M.cartierInvariants Y ⟨a,ha⟩
  obtain ⟨x,hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! hh
    exact hne (cartier_ext hh)
  refine ⟨u, fun y => ?_, x, hx⟩
  obtain ⟨m,he⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (mem_zmultiples_of_prime_card (g' := y) h.card hx)
  exact ⟨_, (map_zsmul u.hom m x).trans he⟩

/-- Extension-closed predicate on finite discrete modules of exponent p. -/
structure DevissageP (p : Nat.Primes) (P : CRep ℤ G → Prop) : Prop where
  zero (M : CRep ℤ G) [Finite M] [DiscreteTopology M]
    (k : KilledBy p.val M) : Subsingleton M → P M
  ext {X Y Z : CRep ℤ G}
    [Finite X] [DiscreteTopology X] [Finite Y] [DiscreteTopology Y]
    [Finite Z] [DiscreteTopology Z] {i : X ⟶ Y} {q : Y ⟶ Z}
    (kx : KilledBy p.val X) (ky : KilledBy p.val Y) (kz : KilledBy p.val Z) :
    StrictSES i q → P X → P Z → P Y

variable {P : CRep ℤ G → Prop}

include hp hf in
/-- Dévissage for modules with action through a p-group. -/
theorem DevissageP.of_pGroup
    (hP : DevissageP p P)
    {Y : CRep ℤ G} [DiscreteTopology Y] (h : CyclicOf p.val Y) (hy : f.ker ≤ Y.ρ.ker)
    (py : P Y)
    (M : CRep ℤ G) [Finite M] [DiscreteTopology M]
    (k : KilledBy p.val M) (hm : f.ker ≤ M.ρ.ker) : P M := by
  induction n : Nat.card M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    subst n
    rcases subsingleton_or_nontrivial M with h0|hn
    · exact hP.zero M k h0
    obtain ⟨u,hu,x,hx⟩ := exists_surj hp f hf h hy M k hm
    have := h.finite
    have kk : KilledBy p.val u.ker :=
      k.of_injective u.kerι.hom Subtype.val_injective
    have hk : f.ker ≤ u.ker.ρ.ker := by
      intro g hg
      rw [MonoidHom.mem_ker]
      refine DFunLike.ext _ _ fun z => Subtype.ext ?_
      change M.ρ g z.val = z.val
      rw [MonoidHom.mem_ker.mp (hm hg), Module.End.one_apply]
    have hlt : Nat.card u.ker < Nat.card M := by
      let := Fintype.ofFinite M
      let := Fintype.ofFinite u.ker
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_injective_not_surjective u.kerι Subtype.val_injective fun hs => ?_
      obtain ⟨z,rfl⟩ := hs x
      exact hx z.prop
    exact hP.ext kk k h.killed (u.strictSES_ker hu) (ih _ hlt u.ker kk hk rfl) py

variable [CompactSpace G]

attribute [local instance] finite_coind discrete_coind

theorem DevissageP.coind {H : Type} [Group H] [TopologicalSpace H]
    (hP : DevissageP p P) (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) :
    DevissageP p (fun M => P (M.coind φ hφ)) where
  zero _ _ _ k h := hP.zero _ (k.coind φ hφ) ⟨fun _ _ =>
    Subtype.ext (funext fun _ => h.elim _ _)⟩
  ext kx ky kz e := hP.ext (kx.coind φ hφ) (ky.coind φ hφ)
    (kz.coind φ hφ) (StrictSES.coind φ hφ e)

/-- To prove P for all modules killed by p, check coinductions of Y.
Only subgroups of index coprime to p are needed. They can be realized
as convenient, for instance as Galois groups of field extensions. -/
theorem devissage_coind (hP : DevissageP p P)
    (hr : ∀ {X Y : CRep ℤ G} [Finite X] [DiscreteTopology X] [Finite Y] [DiscreteTopology Y],
      KilledBy p.val X → KilledBy p.val Y → Retract X Y → P Y → P X)
    {Y : CRep ℤ G} [DiscreteTopology Y] (h : CyclicOf p.val Y)
    (hc : ∀ U : Subgroup G, IsOpen (U : Set G) → p.val.Coprime U.index →
      ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
        (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ),
        φ.range = U ∧ P ((Y.res φ).coind φ hφ))
    (M : CRep ℤ G) [Finite M] [DiscreteTopology M] (k : KilledBy p.val M) : P M := by
  have := h.finite
  let N := M.ρ.ker ⊓ Y.ρ.ker
  have ho : IsOpen (N : Set G) := M.isOpen_ker.inter Y.isOpen_ker
  have := N.quotient_finite_of_isOpen ho
  let S : Sylow p.val (G ⧸ N) := Classical.arbitrary _
  let q := QuotientGroup.mk' N
  let U := S.1.comap q
  have hU : IsOpen (U : Set G) := by
    have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology ho
    exact (isOpen_discrete (S.1 : Set (G ⧸ N))).preimage QuotientGroup.continuous_mk
  have hu : p.val.Coprime U.index := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
    exact p.prop.coprime_iff_not_dvd.mpr S.not_dvd_index
  obtain ⟨H,_,_,_,φ,hφ,e,hc'⟩ := hc U hU hu
  obtain ⟨r⟩ := M.retract_coind φ hφ k (e.symm ▸ hu)
  have kk : KilledBy p.val (M.res φ) := k
  have := (M.res φ).finite_coind φ hφ
  have := (M.res φ).discrete_coind φ hφ
  refine hr k (kk.coind φ hφ) r ?_
  let g : H →* S.1 :=
    (q.comp φ.toMonoidHom).codRestrict _ fun a =>
      show φ a ∈ U from e ▸ (show φ a ∈ φ.range from ⟨_, rfl⟩)
  have hg : Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨a,rfl⟩ := show x ∈ φ.range by rw [e]; exact hy
    exact ⟨a,rfl⟩
  have hg' {a : H} (ha : a ∈ g.ker) : φ a ∈ N :=
    (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val ha)
  exact (hP.coind φ hφ).of_pGroup S.2 g hg (Y := Y.res φ) h (fun _ ha => (hg' ha).2)
    hc' (M.res φ) kk (fun _ ha => (hg' ha).1)

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
