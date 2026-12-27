module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Mist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.ArchCosts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Restriction in degree two, then abstract Kato lengths
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Common CRep Patch _root_.CategoryTheory CategoryTheory Function
open Nat (Primes)

variable {R : Type} [CommRing R]
    {p : Primes} {S : Finset Primes} (hp : p ∈ S)
    (M : CRep R (GalS ℚ S))

/-! ## Simultaneous restriction is surjective off one place -/

private theorem tower_surj {X Y : ℕ → Type} {A B : Type}
    {t : ∀ n, X (n+1) → X n} {u : ∀ n, Y (n+1) → Y n}
    {f : ∀ n, A → X n} {g : ∀ n, B → Y n}
    [∀ n, Finite (X n)] (h : IsTowerLimit t f) (k : IsTowerLimit u g)
    (a : ∀ n, X n → Y n) (onto : ∀ n, Surjective (a n))
    (step : ∀ n x, u n (a (n+1) x) = a n (t n x))
    {φ : A → B} (comm : ∀ n x, g n (φ x) = a n (f n x)) :
    Surjective φ := by
  intro y
  let F n := {x // a n x = g n y}
  have nonempty (n) : Nonempty (F n) := (onto n (g n y)).elim fun x e => ⟨⟨x,e⟩⟩
  obtain ⟨b,hb⟩ := exists_thread_finite (X := F) fun n x =>
    ⟨t n x.val,by rw [← step,x.prop,k.comm]⟩
  obtain ⟨x,hx⟩ := h.exists_lift (fun n => (b n).val) fun n => congrArg Subtype.val (hb n)
  exact ⟨x,k.ext fun n => by rw [comm,hx]; exact (b n).prop⟩

private abbrev pier (S : Finset Primes) (q : Primes) :
    GalAbs (ratPlace q).Completion →ₜ* GalS ℚ S :=
  GalS.loc S (.canon ℚ) (.finite (ratPlace q))

private theorem restriction_natural {M N : CRep R (GalS ℚ S)}
    (f : M ⟶ N) (x : M.H 2) (q : Away p S) :
    (f.res (pier S q)).H 2 (restrictionAway p M 2 x q) =
      restrictionAway p N 2 (f.H 2 x) q :=
  ConcreteCategory.congr_hom (restH_naturality f _ _) x

open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

include hp in
theorem restriction_finite [DiscreteTopology M] (h : Admissible S M) :
    Surjective (restrictionAway p M 2) := by
  classical
  intro y
  let a (q : S) : (localAt M q).H 2 :=
    if e : q.val ≠ p then y ⟨q,q.prop,e⟩ else 0
  obtain ⟨d,hd⟩ := M.exists_plus_away h ⟨p,hp⟩ a
  refine ⟨homologyMap (mappingFiber.π M.toLeft) 2 d,funext fun q => ?_⟩
  let q' : S := ⟨q,q.prop.1⟩
  exact (hd q' (fun h => q.prop.2 (congrArg Subtype.val h))).trans
    (_root_.dite_eq_left (show q'.val ≠ p from q.prop.2))

section
variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
    [Module.Finite R M] [IsModuleTopology R M]
include hp

theorem restriction_onto : Surjective (restrictionAway p M 2) := by
  have := Tight.compact_module R M
  let s := M.layerSpool
  have := s.disc
  have := s.finite
  have ha n := adm_tight hp (s.obj n)
  have hf n := (s.obj n).finite_H_global (ha n)
  have h q := local_limit (s.res (pier S (q : Away p S))) 2
  have hl := IsTowerLimit.pi
    (X := fun q : Away p S => fun n => (localAt (s.obj n) q).H 2) (A := fun q => (localAt M q).H 2)
    (t := fun q n => ((s.t n).res (pier S q)).H 2)
    (f := fun q n => ((s.f n).res (pier S q)).H 2) h
  exact tower_surj (s.hLimit 2 fun n => hf n _) hl
    (fun n => restrictionAway p (s.obj n) 2)
    (fun n => restriction_finite hp _ (ha n))
    (fun n x => funext (restriction_natural (s.t n) x))
    (fun n x => funext (restriction_natural (s.f n) x))

end

variable (T : Submonoid R)

section
variable [TopologicalSpace R] [Tight R]
    [Module.Finite R M] [IsModuleTopology R M]

include hp in
theorem cost_sum [Algebra ℤ_[p] R] [Fintype (Away p S)] :
    gauge T (M.H 2) =
      gauge T (minimal p M) + ∑ q : Away p S, gauge T ((localAt M q).H 2) := by
  rw [← gauge_pi]
  exact gauge_exact T (f := (minimal p M).subtype)
    (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.prop⟩)
    (minimal p M).subtype_injective
    (restriction_onto hp M)

end

/-- Length assertion without change of lattice. -/
@[expose] def BaseSettlement (p : Primes) (M : CRep R (GalS ℚ S))
    (z : M.H1) (b : R) {V : Type} (r : V → R) : Prop :=
  ∀ (v : Ideal R) [v.IsPrime], v.height = 1 → (2 : R) ∉ v →
    Settled (R := Localization v.primeCompl) LinearMap.id (shift v.primeCompl z)
      (algebraMap R _ b) (fun x => algebraMap R _ (r x))
      (LocalizedModule v.primeCompl (minimal p M))

theorem toll_prod [IsDomain (Localization T)] [IsDiscreteValuationRing (Localization T)]
    {ι : Type} (s : Finset ι) (b : ι → R) :
    toll T (∏ q ∈ s, b q) = ∑ q ∈ s, toll T (b q) := by
  classical
  simp only [toll_eq]
  induction s using Finset.induction with
  | empty => simp [AddValuation.map_one]
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, map_mul, AddValuation.map_mul, ih]

end BSD.P6.Length

namespace BSD.P6.Length

/-! ## Applying restriction and finishing the abstract matrix calculation -/

open Common Patch Brand PowerSeries
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {S : Finset Primes} (hp : p ∈ S)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : RepMat Γ ι ℤ_[p]} {χ : Γ →* Λ p} (s : Signal χ)
    (r : Primes → Λ p)
    (bc : ∀ q : Away p S, Nonempty (Beacon q ρ χ (r q)))

local notation "R" => Λ p
local notation "Z" => ℤ_[p]

include hp s bc

theorem local_total
    (h : Ready S (ocean ρ χ))
    (v : Ideal R) [v.IsPrime] (hh : v.height = 1) :
    gauge v.primeCompl ((roster h R).H 2) =
      gauge v.primeCompl (minimal p (roster h R)) +
      toll v.primeCompl (∏ q ∈ S.erase p, r q) := by
  have mem (q) : q ∈ S.erase p ↔ q ∈ S ∧ q ≠ p := Finset.mem_erase.trans and_comm
  let : Fintype (Away p S) := Fintype.subtype _ mem
  have := dvr_slot v hh
  rw [cost_sum hp _ v.primeCompl, toll_prod, Finset.sum_subtype _ mem]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun q _ => ?_)
  obtain ⟨B⟩ := bc q
  exact local_token h B v hh s q.prop.2

theorem clearance_lattice (h : Ready S (ocean ρ χ))
    {y : ι → R} {Y z : (roster h R).Pr}
    (anc : Anchor (roster h R) y Y)
    (li : LinearIndependent R ![Y,(∏ q ∈ S.erase p, r q) • z])
    (v : Ideal R) [v.IsPrime] (hh : v.height = 1) :
    Clearance p v.primeCompl Y z (∏ q ∈ S.erase p, r q) := by
  have := dvr_slot v hh
  exact clearance hp v anc li (local_total hp s r bc h v hh)

/-- Abstract Kato length result.

Given the determinant conclusion and a description of the local factors
plus the real sign line, we have equality of lengths.
Here we also assume:
* condition on determinant on one element (independent of the series
  variable and nonzero; we will realize this on the cyclotomic kernel),
* the rich unramified condition on χ away from p (`Signal`).
-/
theorem settle_lattice (h : Ready S (ocean ρ χ))
    (ax : ∃ g : Γ, ∃ a : Z, a ≠ 0 ∧ (ocean ρ χ g - 1).det = C a)
    {y : ι → R} {Y z : (roster h R).Pr}
    (anc : Anchor (roster h R) y Y)
    {b : R} (hb : b ≠ 0)
    (cap : Captures _ Y ((∏ q ∈ S.erase p, r q) • z) b)
    {V : Type} (t : V → R) (prim : ∃ w, t w = 1) :
    BaseSettlement p (roster h R) (forgetPr _ z) b t := by
  intro v _ hh two
  obtain ⟨g,hg⟩ := sight h v hh s ax
  have := dvr_slot v hh
  have pl : Plain R (ι → R) := fun _ hr _ e => (smul_eq_zero.mp e).resolve_left hr
  exact transfer v hh two anc pl hb cap hg
    ((clearance_lattice hp s r bc h anc cap.independent v hh).away two) t prim

end BSD.P6.Length

namespace BSD.P6.Length

/-! ## Change of lattice, on cohomology -/

open Common CRep _root_.CategoryTheory CategoryTheory Function
open Nat (Primes)

variable {R : Type} [CommRing R]
    {p : Primes} {S : Finset Primes}
    {L M N : CRep R (GalS ℚ S)}


private def minimap (p : Primes) (i : L ⟶ N) : minimal p L →ₗ[R] minimal p N :=
  (i.H 2).hom.restrict fun x hx => funext fun q =>
    (restriction_natural i x q).symm.trans (by
      rw [show restrictionAway p L 2 x = 0 from hx]
      exact map_zero _)

private theorem mini_left (p : Primes) (e : L ≅ N) :
    LeftInverse (minimap p e.inv) (minimap p e.hom) := fun x =>
  Subtype.ext (ConcreteCategory.congr_hom
    (show e.hom.H 2 ≫ e.inv.H 2 = 𝟙 (L.H 2) by rw [← Hom.H_comp,e.hom_inv_id,Hom.H_id]) x.val)

private theorem mini_gauge (p : Primes) (T : Submonoid R) (e : L ≅ N) :
    gauge T (minimal p L) = gauge T (minimal p N) :=
  gauge_equiv T <| LinearEquiv.ofBijective (minimap p e.hom)
    ⟨(mini_left p e).injective,(mini_left p e.symm).surjective⟩

private theorem one_left (e : L ≅ N) : LeftInverse e.inv.H1 e.hom.H1 := by
  intro x
  rw [← LinearMap.comp_apply, ← Hom.H1_comp,e.hom_inv_id,Hom.H1_id,LinearMap.id_apply]


private theorem one_square (i : L ⟶ M) (f : M ⟶ N) (g : L ⟶ N)
    (n : R) (h : ∀ x, f (i x) = n • g x) (x : L.H1) :
    f.H1 (i.H1 x) = n • g.H1 x := by
  cases x with
  | mk z =>
    rw [Hom.H1_mk, Hom.H1_mk, Hom.H1_mk, ← map_smul]
    exact congrArg H1.mk (DFunLike.ext _ _ (fun a => h (z a)))

/-- Change lattice, identifying the change with a new standard lattice.
Here i is the inclusion, g this identification (thus an isomorphism);
f the isogeny, k the pairing factor. -/
theorem change [IsDomain R] {V W : Type}
    (i : L ⟶ M) (z : M.H1) (b : R) (r : V → R) (unram : FullyUnram p L)
    {r₀ : V → R} (h₀ : BaseSettlement p M z b r₀)
    (f : M ⟶ N) (u : V ≃ W) (g : L ⟶ N) [IsIso g]
    (k n : R) (hk : k ≠ 0) (hn : n ≠ 0)
    (h : ∀ x, f (i x) = n • g x)
    (t : W → R) (eq : ∀ v, n * t (u v) = k * r v)
    (std : BaseSettlement p N (f.H1 z) (k*b) t) :
    Settlement p i z b r := by
  refine ⟨unram, ?_⟩
  intro v _ hh two
  let T := v.primeCompl
  let j := algebraMap R (Localization T)

  have jn {x : R} : x ≠ 0 → j x ≠ 0 :=
    (map_ne_zero_iff j (IsLocalization.injective _ v.primeCompl_le_nonZeroDivisors)).mpr
  have bij : Bijective g.H1 :=
    ⟨(one_left (asIso g)).injective,(one_left (asIso g).symm).surjective⟩
  let e := LinearEquiv.ofBijective (localized T g.H1)
    ⟨localized_inj T bij.1, Port.onto _ _ bij.2⟩
  refine transport (Y := LocalizedModule T (minimal p N))
    _ (shift T z) (j b) (fun x => j (r x)) (h₀ v hh two).1 (mini_gauge p T (asIso g))
    (localized T f.H1) u e (j k) (j n) (jn hk) (jn hn) (fun x => ?_)
    (fun y => j (t y)) (fun y => ?_) ?_
  · rw [localized_square T (i := g.H1) (j := LinearMap.lsmul R _ n)
        (one_square _ _ _ _ h), localized, Port.map_lsmul]
    rfl
  · rw [← map_mul, ← map_mul,eq]
  · rw [shifted, ← map_mul]
    exact std v hh two

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
