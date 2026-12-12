module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.CocharacterOrbit
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Groups.Torus.Split

/-!
# Weak approximation for tori at infinity
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Operand

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

abbrev mist (G : QGrp) : Subgroup G := (G.pts ℚ).topologicalClosure

def galHom (G : QGrp) (σ : GalC) : G →* G := ⟨⟨G.gal σ,G.gal_one σ⟩,G.gal_mul σ⟩

variable {G : QGrp}

private abbrev torusCG (ht : IsTorus G.sub) : CommGroup G where
  mul_comm a b := Subtype.ext (ht.commute a.property b.property).eq

lemma mist_cochar_norm (ht : IsTorus G.sub) (m : ℂˣ →* G) (hm : Regular m) (t : ℂˣ) :
    m t * G.gal cc (m t) ∈ G.mist := by
  classical
  obtain ⟨b,fin,F,e,r,g⟩ := family m ht hm
  let := torusCG ht
  let := Fintype.ofFinite (Index b)
  let N : (Index b → ℂˣ) →* G :=
    { toFun := fun f => ∏ i, F i (f i)
      map_one' := by simp
      map_mul' := by intros; simp [Finset.prod_mul_distrib] }
  have c : Continuous N := continuous_finsetProd _ fun i _ =>
    (r i).continuous_euclidean.comp (continuous_apply i)
  have nat (σ) (f h : Index b → ℂˣ) (he : ∀ i, twist σ (f i) = h (perm σ i)) :
      G.gal σ (N f) = N h := by
    change G.galHom σ (∏ i, F i (f i)) = ∏ i, F i (h i)
    rw [map_prod]
    exact Fintype.prod_equiv (perm σ) _ _ fun i =>
      (g σ i _).trans (congrArg _ (he i))
  let f (i : Index b) := if i = main b then t else 1
  let f' (i) := twist cc (f (perm cc i))
  have he : N f = m t := by
    change ∏ i, F i (f i) = m t
    rw [Fintype.prod_eq_single (main b)]
    · simp [f,e]
    · intro i ne; simp [f,ne]
  rw [← he,nat cc f f' (by simp [f',perm_invol]),← map_mul]
  refine closure_minimal ?_ ((G.pts ℚ).isClosed_topologicalClosure.preimage c)
    (approx_mul_cc f)
  intro h hh
  exact (G.pts ℚ).le_topologicalClosure (mem_subpoints.mpr (fun σ _ =>
    congrArg Subtype.val (nat σ h h (hh σ))))

lemma mist_torus_norm (ht : IsTorus G.sub) (x : G) :
    x * G.gal cc x ∈ G.mist := by
  obtain ⟨d,⟨c⟩⟩ := ht.exists_coordinates
  let := torusCG ht
  let f i := c.power (fun j => if j = i then 1 else 0) (c.equiv x i)
  have e : ∏ i, f i = x := by
    apply c.equiv.injective
    rw [map_prod]
    ext j : 1
    rw [Finset.prod_apply,Fintype.prod_eq_single j]
    · simp [f,c.equiv_power]
    · intro i hij; simp [f,c.equiv_power,Ne.symm hij]
  change x * G.galHom cc x ∈ _
  rw [← e,map_prod,← Finset.prod_mul_distrib]
  exact G.mist.prod_mem fun i _ => mist_cochar_norm ht _ (c.regular_power _) _
