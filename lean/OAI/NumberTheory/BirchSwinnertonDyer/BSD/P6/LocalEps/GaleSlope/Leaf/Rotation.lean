module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CRep
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Descent in rotation

On an eligible summand, let ψ on stacked vectors be φ, composed
with a weighted cyclic rotation. The wrap-around weight `a` is the
power-Frobenius scalar of the summand: ψ^m is pointwise Galois F^m.
Descent for ψ thus works, and gives a Qp representation with open
kernel. This is the core construction for two purposes:

* character computation (away from inertia, vanishing trace is
  important);
* crystalline comparison up to scalars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}

open scoped Fin.CommRing

variable {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]
namespace Leaf
variable {m : ℕ} [NeZero m] (L : Leaf V m)

abbrev Stack := Fin m → L.D

def w (i : Fin m) : ℚ_[p] := if i = 0 then L.a else 1

lemma w_ne (i : Fin m) : L.w i ≠ 0 := by
  unfold w; split
  · exact L.ne
  · exact one_ne_zero

/-- Rotation semilinear operator. -/
def psi : End ℚ_[p] L.Stack where
  toFun x i := L.w i • ⟨Air.phi p V (x (i-1)), L.phi_mem (x (i-1)).property⟩
  map_add' x y := by
    funext i
    rw [Pi.add_apply, Pi.add_apply, ← smul_add]
    congr 1
    exact Subtype.ext (map_add (Air.phi p V) _ _)
  map_smul' c x := by
    funext i
    rw [Pi.smul_apply, Pi.smul_apply, smul_comm (RingHom.id _ c)]
    congr 1
    exact Subtype.ext (map_smul (Air.phi p V) c _)


lemma psi_apply (x : L.Stack) (i : Fin m) :
    (L.psi x i).val = L.w i • Air.phi p V (x (i-1)) := rfl

lemma psi_semilin (u : Snow p) (x : L.Stack) :
    L.psi (u • x) = Snow.sigma p u • L.psi x := by
  funext i
  apply Subtype.ext
  rw [psi_apply, Pi.smul_apply, Pi.smul_apply, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, Air.phi_smul, smul_comm (L.w i), psi_apply]

lemma psi_iter (x : L.Stack) (i : Fin m) (k : ℕ) :
    ((L.psi ^ k) x i).val = (∏ j ∈ Finset.range k, L.w (i-j)) •
      (Air.phi p V ^ k) (x (i-k)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', End.mul_apply, psi_apply, ih, map_smul, ← mul_smul,
        Finset.prod_range_succ', mul_comm (L.w i), pow_succ', LinearEquiv.mul_apply]
    simp [sub_sub, add_comm]

lemma psi_m (x : L.Stack) (i : Fin m) :
    ((L.psi ^ m) x i).val = Air.gal p V (localFrob ℚ_[p] ^ m) (x i) := by
  have c : (∏ j ∈ Finset.range m, L.w (i-j)) = L.a := by
    rw [← Fin.prod_univ_eq_prod_range (fun n : ℕ => L.w (i-n))]
    simp [w, sub_eq_zero]
  have hm (k : ℕ) : (Air.phi p V ^ k) (x i) ∈ L.D := by
    induction k with
    | zero => rw [pow_zero]; exact (x i).prop
    | succ k ih => rw [pow_succ']; exact L.phi_mem ih
  have he := Air.weil_gal (WeilP.frob p ^ m) (x i).val
  rw [WeilP.gal_pow, WeilP.gal_frob, WeilP.deg_pow, WeilP.deg_frob, mul_one, zpow_natCast,
    map_pow, L.scalar _ (hm m)] at he
  rw [psi_iter, c, Fin.natCast_self, sub_zero, he]

def gust : Gp p →* End ℚ_[p] L.Stack where
  toFun g :=
    { toFun := fun x i => ⟨_, L.gal_mem g (x i).prop⟩
      map_add' := fun _ _ => funext fun _ => Subtype.ext (map_add (Air.gal p V g) _ _)
      map_smul' := fun c _ => funext fun _ => Subtype.ext (map_smul (Air.gal p V g) c _) }
  map_one' := LinearMap.ext fun x => funext fun i => Subtype.ext
    (show Air.gal p V 1 (x i) = _ by rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun x => funext fun i => Subtype.ext
    (show Air.gal p V (g*h) (x i) = _ by rw [map_mul]; rfl)

omit [NeZero m] in
lemma gust_apply (g : Gp p) (x : L.Stack) (i : Fin m) :
    (L.gust g x i).val = Air.gal p V g (x i) := rfl

lemma gust_psi (g : Gp p) (x : L.Stack) : L.gust g (L.psi x) = L.psi (L.gust g x) := by
  funext i
  apply Subtype.ext
  rw [gust_apply, psi_apply, map_smul, Air.gal_phi, psi_apply, gust_apply]

lemma psi_pow : L.psi ^ m = L.gust (localFrob ℚ_[p] ^ m) :=
  LinearMap.ext fun x => funext fun i => Subtype.ext (L.psi_m x i)

omit [NeZero m] in
lemma gust_near (x : L.Stack) : ∀ᶠ g in 𝓝 1, L.gust g x = x := by
  filter_upwards [eventually_all.mpr (fun i => Air.smooth (x i).val)] with g hg
  exact funext fun i => Subtype.ext (hg i)


lemma psi_periodic (x : L.Stack) : ∃ n : ℕ, 0 < n ∧ (L.psi ^ n) x = x := by
  obtain ⟨k, hk, pos⟩ := (((mapClusterPt_one_atTop_pow (localFrob ℚ_[p] ^ m)).frequently
      (L.gust_near x)).and_eventually (eventually_gt_atTop 0)).exists
  refine ⟨m*k, Nat.mul_pos (NeZero.pos _) pos, ?_⟩
  rwa [pow_mul, psi_pow, ← map_pow]

/-- Underlying descended space. -/
def ice : Submodule ℚ_[p] L.Stack := LinearMap.ker (L.psi - 1)

lemma mem_ice {x : L.Stack} : x ∈ L.ice ↔ L.psi x = x := sub_eq_zero

abbrev ix := Fin (finrank (Snow p) L.Stack)

lemma ices :
    ∃ (b : Basis L.ix (Snow p) L.Stack) (c : Basis L.ix ℚ_[p] L.ice),
    ∀ i, (c i).val = b i :=
  Snow.descent L.psi L.psi_semilin L.psi_periodic

def cloud : Basis L.ix (Snow p) L.Stack := L.ices.choose

def frost : Basis L.ix ℚ_[p] L.ice := L.ices.choose_spec.choose

lemma frost_cloud (i : L.ix) : (L.frost i).val = L.cloud i :=
  L.ices.choose_spec.choose_spec i

instance : Module.Finite ℚ_[p] L.ice := Module.Finite.of_basis L.frost


def storm : Representation ℚ_[p] (Gp p) L.ice where
  toFun g := (L.gust g).restrict (by
    intro x hx
    rw [mem_ice, ← gust_psi, L.mem_ice.mp hx])
  map_one' := LinearMap.ext fun x => Subtype.ext (show L.gust 1 x = x by rw [map_one]; rfl)
  map_mul' g h :=
    LinearMap.ext fun x => Subtype.ext (show L.gust (g*h) x = _ by rw [map_mul]; rfl)

lemma storm_near : ∀ᶠ g in 𝓝 1, L.storm g = 1 := by
  filter_upwards [eventually_all.mpr (fun i => L.gust_near (L.frost i))] with g hg
  exact L.frost.ext fun i => Subtype.ext (hg i)

lemma storm_continuous [TopologicalSpace L.ice] (x : L.ice) :
    Continuous fun g => L.storm g x := by
  rw [continuous_iff_continuousAt]
  intro g
  suffices (fun _ => L.storm g x) =ᶠ[𝓝 g] fun h => L.storm h x from
    continuousAt_const.congr_of_eventuallyEq this.symm
  have ht : Tendsto (fun h => g⁻¹*h) (𝓝 g) (𝓝 1) := by
    simpa using! ((continuous_const (y := g⁻¹)).mul continuous_id').tendsto g
  filter_upwards [ht.eventually L.storm_near] with h hh
  rw [← mul_one (L.storm g), ← hh, ← map_mul, mul_inv_cancel_left]

/-- Artin model attached to the summand and cycle length. -/
def hail : CRep ℚ_[p] (Gp p) :=
  letI := moduleTopology ℚ_[p] L.ice
  haveI : IsModuleTopology ℚ_[p] L.ice := ⟨rfl⟩
  CRep.ofModuleTopology L.storm L.storm_continuous

def hailBasis : Basis L.ix ℚ_[p] L.hail := L.frost

instance : Module.Finite ℚ_[p] L.hail := Module.Finite.of_basis L.hailBasis

instance : IsModuleTopology ℚ_[p] L.hail := ⟨rfl⟩

lemma hail_near : ∀ᶠ g in 𝓝 1, L.hail.ρ g = 1 := L.storm_near

def thaw : L.hail →ₗ[ℚ_[p]] L.Stack := L.ice.subtype

lemma thaw_basis (i : L.ix) : L.thaw (L.hailBasis i) = L.cloud i := L.frost_cloud i

lemma thaw_gal (g : Gp p) (x : L.hail) :
    L.thaw (L.hail.ρ g x) = L.gust g (L.thaw x) := rfl

lemma thaw_phi (x : L.hail) (i : Fin m) :
    Air.phi p V (L.thaw x i) = (L.w (i+1))⁻¹ • (L.thaw x (i+1)).val := by
  have he := L.psi_apply (L.thaw x) (i+1)
  rw [L.mem_ice.mp (show L.thaw x ∈ L.ice from (x : L.ice).property),
    add_sub_cancel_right] at he
  rw [he, inv_smul_smul₀ (L.w_ne _)]


lemma hail_cycle : L.hail.ρ (localFrob ℚ_[p] ^ m) = 1 := by
  change L.storm _ = 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change L.gust _ x = x
  rw [← psi_pow]
  suffices ∀ k : ℕ, (L.psi ^ k) x = (x : L.Stack) from this _
  intro k
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ', End.mul_apply, ih]; exact L.mem_ice.mp x.property


end Leaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
