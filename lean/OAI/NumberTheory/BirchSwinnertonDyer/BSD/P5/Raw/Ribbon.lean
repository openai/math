module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC

/-!
# Invariant 1-forms, as global algebraic forms

On the smooth quasi-projective group schemes we consider (`GroupQP`), take
an invariant differential, given by a linear form on Lie. We view it
as a raw field (`ribbon`), evaluated via the tangent–Lie identification.
We verify algebraicity directly by expanding locally in coordinate frames.
The coefficients come from the chart ring since the tangent construction
already works there and is compatible with specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate Filter
open scoped BSD.Common.Analytic

namespace BSD.P5.Raw

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

structure GroupQP (R : Type) [CommRing R] extends GS R where
  smooth : toGS.IsSmooth
  ft : toGS.FiniteType
  sep : toGS.Separated
  quasi : QProj toGS.space

namespace GroupQP

attribute [instance] smooth ft sep

variable (G : GroupQP R)

@[instance_reducible]
def qp : QP R :=
  ⟨G.space, inferInstance, inferInstance, G.quasi⟩

variable (ℓ : G.Lie →ₗ[R] R) {f : R →+* S} {g : R →+* T}

def invDiff (x : G.pt f) : G.space.Tangent x →ₗ[S] S :=
  (G.lieDualBC f ℓ).comp (G.tangentLie x).toLinearMap

theorem invDiff_map (x : G.pt f) (i : S →+* T) (hi : i.comp f = g) {y : G.pt g}
    (e : G.space.map i hi x = y) (v : G.space.Tangent x) :
    G.invDiff ℓ y (G.space.tangentMap i hi e v) = i (G.invDiff ℓ x v) := by
  change G.lieDualBC _ ℓ (G.tangentLie _ _) = _
  rw [G.tangentLie_map x i hi e, G.lieDualBC_lieMap]
  rfl

def ribbon : G.qp.Raw :=
  fun x => Blade.of ((G.invDiff ℓ x.pt).restrictScalars ℝ)

section chart
variable {ι : Type} {c : G.space.AffChart} {z : ι → c.S} (h : c.IsCoord z)

def spool (h : c.IsCoord z) (i : ι) : c.S :=
  G.invDiff ℓ c.pt (h.vector c.contains_pt i)

theorem coord_spool {x : G.pt f} (hx : c.contains x) (i : ι) :
    c.coord (G.spool ℓ h i) x = G.invDiff ℓ x (h.vector hx i) := by
  rw [c.coord_of_contains hx, ← h.vector_map c.contains_pt hx _ _ (c.map_lift hx)]
  exact (G.invDiff_map ℓ c.pt _ _ (c.map_lift hx) _).symm

variable [Fintype ι]

theorem expansion {x : G.qp.space.All} (hx : x ∈ c.region) :
    G.ribbon ℓ x = (∑ i, c.value (G.spool ℓ h i) • G.qp.df (c.value (z i))) x := by
  rw [Finset.sum_apply]
  change Blade.of ((G.invDiff ℓ x.pt).restrictScalars ℝ) =
    ∑ i, c.coord (G.spool ℓ h i) x.pt • G.qp.df _ x
  simp only [G.qp.df_value c _ hx, ← Blade.of.map_smul, ← map_sum]
  congr 1
  ext v
  rw [LinearMap.sum_apply]
  change G.invDiff ℓ x.pt v = ∑ i, c.coord _ _ * (c.dcoord hx (z i)) v
  conv_lhs => rw [← h.vector_sum hx v]
  simp only [map_sum, map_smul, smul_eq_mul, G.coord_spool ℓ h hx]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end chart

theorem valid_ribbon (x) :
    (Boundary.none G.qp).Valid .alg (G.ribbon ℓ) x := by
  let D := Boundary.none G.qp
  obtain ⟨p,hp⟩ := D.exists_plaque x
  have hx : x ∈ p.c.region := hp.1
  have h : D.Valid .alg
      (∑ i, p.c.value (G.spool ℓ p.coord i) • G.qp.df (p.c.value (p.z i))) x :=
    .sum _ fun _ _ => .smul (.df (p.c.algAt hx _)) (p.c.algAt hx _)
  apply h.congr
  exact (D.punct_le .alg x) (mem_of_superset (p.c.isOpen_region.mem_nhds hx)
    (fun _ => G.expansion ℓ p.coord))

end GroupQP

end BSD.P5.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
