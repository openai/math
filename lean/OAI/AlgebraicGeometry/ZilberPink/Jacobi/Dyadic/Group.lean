module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdelicMaps
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.DyadicLevel
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-!
# Dyadic points and complex embedding
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Groups Modularity Arith.Local Pink Matrix Set

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev dmap : GL n ℚ_[2] →* GL n ℂ := GeneralLinearGroup.map (stdEmb 2)
lemma dmap_injective : Function.Injective (dmap (n := n)) :=
  fun _ _ h => Units.ext (Matrix.ext fun i j => (stdEmb 2).injective
    (congrArg (fun x => x.val i j) h))

namespace Dyadic
variable (G : QGrp)

/-- Dyadic points. -/
abbrev group := G.ptsOn ℚ_[2]

abbrev dAlg : ℚ_[2] →ₐ[ℚ] ℂ :=
  ⟨stdEmb 2, DFunLike.congr_fun (Subsingleton.elim ((stdEmb 2).comp _) _)⟩

lemma mem_iff {x} : x ∈ group G ↔ dmap x ∈ G.sub := by
  have h := modelPoints.map_mem_iff (x := x) (s := (G.sub : Set (GL G.n ℂ))) dAlg.injective
  rw [G.closed.modelPoints_complex G.rational] at h
  exact h.symm

lemma closed : IsClosed (group G : Set (GL G.n ℚ_[2])) :=
  isClosed_modelPoints ..

def emb : group G →* G :=
  (dmap.comp (group G).subtype).codRestrict _ fun x => (mem_iff G).mp x.property

lemma injective_emb : Function.Injective (emb G) :=
  fun _ _ h => Subtype.ext (dmap_injective (congrArg Subtype.val h))

abbrev rat : G.pts ℚ →* group G :=
  (G.post (Algebra.ofId ℚ ℚ_[2])).comp G.ratToPts

lemma emb_rat (x) : emb G (rat G x) = x.val := by
  apply Subtype.ext
  refine Eq.trans ?_ (congrArg (fun x : G.ptsOn ℂ => x.val) (G.post_rat x))
  apply Units.ext
  exact Matrix.ext fun i k => dAlg.commutes _

lemma natural {H : QGrp} (f : G.Hom H) (x) :
    emb H (f.onPts ℚ_[2] x) = f (emb G x) :=
  Subtype.ext (congrArg (fun x : H.ptsOn ℂ => x.val)
    ((f.onPts_post dAlg x).symm.trans (f.onPts_complex (emb G x))))

open _root_.Topology
open scoped Matrix.Norms.Elementwise OAI.NumberTheory.Transcendence.MatrixUltra

abbrev Mat := Matrix G.n G.n ℚ_[2]
abbrev entry (g : group G) : Mat G := g.val.val

lemma embed : IsClosedEmbedding (fun g : group G => (entry G g, entry G g⁻¹)) :=
  ((Homeomorph.prodCongr (Homeomorph.refl (Mat G)) MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    Units.isClosedEmbedding_embedProduct).comp (closed G).isClosedEmbedding_subtypeVal

lemma proper : ProperSpace (Mat G) :=
  inferInstanceAs (ProperSpace (G.n → G.n → ℚ_[2]))

lemma td : TotallyDisconnectedSpace (group G) := by
  have : TotallyDisconnectedSpace (Mat G) :=
    inferInstanceAs (TotallyDisconnectedSpace (G.n → G.n → ℚ_[2]))
  exact (embed G).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

lemma sigma : SigmaCompactSpace (group G) := by
  have : SigmaCompactSpace (Mat G) := inferInstanceAs (SigmaCompactSpace (G.n → G.n → ℚ_[2]))
  exact (embed G).sigmaCompactSpace

/-- The quarter level. -/
def K : Subgroup (group G) := (quarter _).comap (group G).subtype

lemma open_K : IsOpen (K G : Set (group G)) :=
  open_quarter.preimage continuous_subtype_val

lemma K_mem {g} : g ∈ K G ↔ ‖entry G g - 1‖ ≤ 1/4 := Iff.rfl

lemma compact_K : IsCompact (K G : Set (group G)) := by
  have := proper G
  let B := Metric.closedBall (1 : Mat G) (1/4)
  have c : IsCompact B := isCompact_closedBall ..
  have e (g) : entry G g ∈ B ↔ g ∈ K G := by
    rw [Metric.mem_closedBall,dist_eq_norm,K_mem]
  have : (K G : Set (group G)) = (fun g => (entry G g, entry G g⁻¹)) ⁻¹' (B ×ˢ B) := by
    ext g; rw [mem_preimage,mem_prod, e,e,Subgroup.inv_mem_iff, and_self]; rfl
  rw [this]
  exact (embed G).isCompact_preimage (c.prod c)

end Dyadic
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
