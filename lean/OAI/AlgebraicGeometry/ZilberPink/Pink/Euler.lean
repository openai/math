module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightLayers

/-!
# A rational infinitesimal with weight action
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp DirectSum AffineSubspace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {h : Hodge G} {U : G.QSub} {θ X Y : G.lie}

namespace QGrp

lemma lieGal_bracket (σ) (X Y : G.lie) :
    G.lieGal σ ⁅X,Y⁆ = ⁅G.lieGal σ X,G.lieGal σ Y⁆ :=
  Subtype.ext (by
    change twist σ (X.val * Y.val - Y.val * X.val) = _
    rw [twist_sub,twist_matrix_mul,twist_matrix_mul]; rfl)

lemma ad_bracket (g) (X Y : G.lie) :
    G.ad g ⁅X,Y⁆ = ⁅G.ad g X,G.ad g Y⁆ := (lieConj g).map_lie X Y

lemma rat_affine (A : AffineSubspace ℂ G.lie) (hX : X ∈ A)
    (g : ∀ σ, ∀ Y ∈ A, G.lieGal σ Y ∈ A) :
    ∃ θ ∈ A, ∀ σ, G.lieGal σ θ = θ := by
  obtain ⟨p⟩ := exists_panel A.direction (fun σ Y hy => by
    rw [← add_sub_cancel_right Y X, map_sub]
    exact vsub_mem_direction (g σ _ (vadd_mem_of_mem_direction hy hX)) (g σ _ hX))
  let θ := -p.lift (p.π X) + X
  have h : θ ∈ A :=
    vadd_mem_of_mem_direction (neg_mem (p.mem (p.π X))) hX
  refine ⟨θ,h,fun σ => ?_⟩
  have e : p.π θ = 0 := by simp [θ,p.π_lift]
  rw [← sub_eq_zero, ← p.lift_π (X := G.lieGal σ θ - θ)
    (vsub_mem_direction (g σ _ h) h),map_sub,p.π_gal,e,twist_zero,sub_self,map_zero]

/-- Infinitesimal acting as weight on three layers. -/
def Euler (U : G.QSub) (θ : G.lie) :=
  ∀ ⦃T S j⦄, Layer U T S j → ∀ ⦃X⦄, X ∈ T.skin → ⁅θ,X⁆ - (j : ℂ) • X ∈ S.skin

lemma Euler.gal (e : Euler U θ) (σ) : Euler U (G.lieGal σ θ) := by
  intro T S j l X hx
  have r := (S.gal_skin σ _).mpr (e l ((T.gal_skin σ.symm _).mpr hx))
  rwa [map_sub,lieGal_bracket,map_smulₛₗ,map_intCast,
    show G.lieGal σ (G.lieGal σ.symm X) = X from Subtype.ext (twist_twist_symm _ _)] at r

lemma Euler.rat (e : Euler U θ) : ∃ Y, Euler U Y ∧ ∀ σ, G.lieGal σ Y = Y := by
  let A : AffineSubspace ℂ G.lie := ⟨{Y | Euler U Y},by
    intro c x y z hx hy hz T S j l X hX
    change ⁅c • (x-y) + z,X⁆ - _ ∈ _
    rw [add_lie, smul_lie, sub_lie, add_sub_assoc]
    refine add_mem (S.skin.smul_mem _ ?_) (hz l hX)
    simpa using sub_mem (hx l hX) (hy l hX)⟩
  exact rat_affine A e (fun _ _ h => Euler.gal h _)

lemma Euler.diff (e : Euler U θ) (hc : G.Conn) (g) :
    G.ad g θ - θ ∈ G.unipRad.skin := by
  refine (G.closed.rep_diff_mem_iff hc coeffRegular_adjointRep _ _).mpr
    (fun k X => ?_) g
  obtain ⟨Y,rfl⟩ := (G.adTorch.bijective k).2 X
  rw [lieDeriv_adjointRep]
  change ⁅G.ad k Y,G.ad k θ⁆ ∈ _
  rw [← ad_bracket,G.rind_drop.normal.ad_skin,← lie_skew]
  exact neg_mem (by simpa using e .head (X := Y) (by rw [QSub.skin_top]; trivial))

end QGrp

lemma Hodge.WeightReality.euler (v : h.WeightReality U) :
    ∃ θ, Euler U θ ∧ ∀ σ, G.lieGal σ θ = θ := by
  let f := h.hom.comp onWeight
  have hf : Regular f := h.regular.comp (regular_id.prodMk regular_id)
  apply Euler.rat (θ := -cocharLie f hf)
  intro T S j l X hX
  rw [(l.slab v).upper] at hX
  refine part_induction hX ?_ (by simp) (fun _ _ ha hb => ?_)
  · intro i hi Y hy
    have band : Y ∈ h.adj.band (i.1+i.2) := le_part h.adj.piece i (by rfl) hy
    rw [neg_lie, (mem_cocharWeight_adjoint f hf (-(i.1+i.2)) Y).mp
      (mem_cocharWeight.mpr ((h.adj.mem_band _ _).mp band)), Int.cast_neg, neg_smul, neg_neg]
    rcases hi.eq_or_lt with rfl|k
    · simp
    · have m : Y ∈ S.skin := by
        rw [(l.slab v).lower]
        exact le_part h.adj.piece i (by omega) hy
      exact sub_mem (S.skin.smul_mem _ m) (S.skin.smul_mem _ m)
  · rw [lie_add,smul_add,add_sub_add_comm]; exact add_mem ha hb
