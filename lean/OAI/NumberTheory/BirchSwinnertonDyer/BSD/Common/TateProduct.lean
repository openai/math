module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TateCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Products and Tate modules
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped RepNotation
namespace BSD.Common

variable {ι : Type}

namespace CoeffRealization

open GS
variable {R : Type} [CommRing R] {S : Type*} [CommRing S]
  {V : GS R → Type*} [∀ X, AddCommGroup (V X)] [∀ X, Module S (V X)]
  (r : CoeffRealization S V)

private lemma map_map_apply {X Y Z : GS R} (f : X ⟶ Y) (g : Y ⟶ Z) (x : V X) :
    r.map g (r.map f x) = r.map (f ≫ g) x := by rw [r.map_comp]; rfl

def prodGSEquiv (X Y : GS R) : V (X.prod Y) ≃ₗ[S] V X × V Y where
  __ := (r.map (prodFst X Y)).prod (r.map (prodSnd X Y))
  invFun y := r.map (prodInl X Y) y.1 + r.map (prodInr X Y) y.2
  left_inv x := by
    change r.map _ (r.map _ _) + r.map _ (r.map _ _) = _
    rw [map_map_apply, map_map_apply, ← LinearMap.add_apply, ← map_add,
      prod_total, r.map_id, LinearMap.id_apply]
  right_inv y := by
    ext <;> simp [map_map_apply, prodInl, prodInr, r.map_id]

def piGSEquiv [Finite ι] (X : ι → GS R) : V (GS.pi X) ≃ₗ[S] (∀ i, V (X i)) where
  __ := LinearMap.pi fun i => r.map (piπ X i)
  invFun y := ∑ᶠ i, r.map (piι X i) (y i)
  left_inv x := by
    let := Fintype.ofFinite ι
    change ∑ᶠ i, r.map (piι X i) (r.map (piπ X i) x) = x
    simp_rw [finsum_eq_sum_of_fintype, map_map_apply]
    rw [← LinearMap.sum_apply, ← map_sum, pi_total, r.map_id, LinearMap.id_apply]
  right_inv y := by
    let := Fintype.ofFinite ι
    funext i
    change r.map _ (∑ᶠ _, _) = _
    simp_rw [finsum_eq_sum_of_fintype, map_sum, map_map_apply]
    rw [Finset.sum_eq_single i]
    · rw [piι_π_same, r.map_id, LinearMap.id_apply]
    · intro j _ h
      rw [piι_π_ne _ h, map_zero, LinearMap.zero_apply]
    · simp

end CoeffRealization

namespace GS

variable {K : Type} [Field K]

section

variable (p : Nat.Primes)

def prodTp (G H : GS K) :
    (G.prod H).ρT p ≃ᵣ (G.ρT p).prod (H.ρT p) :=
  .ofLinearEquiv ((tpCoeff p).prodGSEquiv G H) (fun _ _ =>
    Prod.ext (onTp_intertwines ..) (onTp_intertwines ..))

lemma prodTp_apply (G H : GS K) (x : (G.prod H).Tp p) :
    prodTp p G H x = ((prodFst G H).onTp p x, (prodSnd G H).onTp p x) := rfl

lemma prodTp_symm_apply (G H : GS K) (x : G.Tp p × H.Tp p) :
    (prodTp p G H).symm x = (prodInl G H).onTp p x.1 + (prodInr G H).onTp p x.2 := rfl

def piTp [Finite ι] (G : ι → GS K) :
    (pi G).ρT p ≃ᵣ Representation.pi (fun i => (G i).ρT p) :=
  .ofLinearEquiv ((tpCoeff p).piGSEquiv G) (fun _ _ => funext fun _ => onTp_intertwines ..)

lemma piTp_apply [Finite ι] (G : ι → GS K) (x : (pi G).Tp p) (i : ι) :
    piTp p G x i = (piπ G i).onTp p x := rfl

lemma piTp_symm_apply [Fintype ι] (G : ι → GS K) (x : ∀ i, (G i).Tp p) :
    (piTp p G).symm x = ∑ i, (piι G i).onTp p (x i) :=
  finsum_eq_sum_of_fintype _

end

section

variable (p : Nat.Primes)

def prodVp (G H : GS K) :
    (G.prod H).ρV p ≃ᵣ (G.ρV p).prod (H.ρV p) :=
  .ofLinearEquiv ((vpCoeff p).prodGSEquiv G H) (fun _ _ =>
    Prod.ext (onVp_intertwines ..) (onVp_intertwines ..))

lemma prodVp_apply (G H : GS K) (x : (G.prod H).Vp p) :
    prodVp p G H x = ((prodFst G H).onVp p x, (prodSnd G H).onVp p x) := rfl

lemma prodVp_symm_apply (G H : GS K) (x : G.Vp p × H.Vp p) :
    (prodVp p G H).symm x = (prodInl G H).onVp p x.1 + (prodInr G H).onVp p x.2 := rfl

def piVp [Finite ι] (G : ι → GS K) :
    (pi G).ρV p ≃ᵣ Representation.pi (fun i => (G i).ρV p) :=
  .ofLinearEquiv ((vpCoeff p).piGSEquiv G) (fun _ _ => funext fun _ => onVp_intertwines ..)

lemma piVp_apply [Finite ι] (G : ι → GS K) (x : (pi G).Vp p) (i : ι) :
    piVp p G x i = (piπ G i).onVp p x := rfl

lemma piVp_symm_apply [Fintype ι] (G : ι → GS K) (x : ∀ i, (G i).Vp p) :
    (piVp p G).symm x = ∑ i, (piι G i).onVp p (x i) :=
  finsum_eq_sum_of_fintype _

end

section

variable (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

def prodVpC (G H : GS K) :
    (G.prod H).ρVC p ≃ᵣ (G.ρVC p).prod (H.ρVC p) :=
  .ofLinearEquiv ((vpcCoeff p).prodGSEquiv G H) (fun _ _ =>
    Prod.ext (onVpC_intertwines ..) (onVpC_intertwines ..))

lemma prodVpC_apply (G H : GS K) (x : (G.prod H).VpC p) :
    prodVpC p G H x = ((prodFst G H).onVpC p x, (prodSnd G H).onVpC p x) := rfl

lemma prodVpC_symm_apply (G H : GS K) (x : G.VpC p × H.VpC p) :
    (prodVpC p G H).symm x = (prodInl G H).onVpC p x.1 + (prodInr G H).onVpC p x.2 := rfl

def piVpC [Finite ι] (G : ι → GS K) :
    (pi G).ρVC p ≃ᵣ Representation.pi (fun i => (G i).ρVC p) :=
  .ofLinearEquiv ((vpcCoeff p).piGSEquiv G) (fun _ _ => funext fun _ => onVpC_intertwines ..)

lemma piVpC_apply [Finite ι] (G : ι → GS K) (x : (pi G).VpC p) (i : ι) :
    piVpC p G x i = (piπ G i).onVpC p x := rfl

lemma piVpC_symm_apply [Fintype ι] (G : ι → GS K) (x : ∀ i, (G i).VpC p) :
    (piVpC p G).symm x = ∑ i, (piι G i).onVpC p (x i) :=
  finsum_eq_sum_of_fintype _

end

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
