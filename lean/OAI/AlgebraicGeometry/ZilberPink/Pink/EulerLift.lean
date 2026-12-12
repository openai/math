module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Euler

/-!
# Two affine origins
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {h : Hodge G} {U : G.QSub} {θ X Y : G.lie}

namespace Hodge.WeightReality

lemma origin (v : h.WeightReality U) (e : Euler U θ) (r : G.lieGal cc θ = θ) :
    ∃ T, T - θ ∈ G.unipRad.skin ∧ (∀ s, G.ad (h s) T = T) ∧ G.lieGal cc T - T ∈ U.skin := by
  have l := (Layer.head (U := U))
  obtain ⟨q⟩ := l.plate v.drop
  have d := l.slab v
  obtain ⟨T,hb,t⟩ := d.restrict_surj q (q.π θ)
  have top (X) : X ∈ (⊤ : G.QSub).skin := by rw [QSub.skin_top]; trivial
  have fixd (s) : G.ad (h s) T = T := by
    refine (d.restrict_inj q) (show G.ad _ _ ∈ h.adj.band 0 from
      h.adj.band_stable s hb) hb ?_
    rw [q.π_ad _ (top T),t,← q.π_ad _ (top θ),← sub_eq_zero, ← map_sub]
    exact q.π_zero (e.diff v.conn _)
  refine ⟨T,by rw [← q.ker (top _),map_sub,t,sub_self],fixd,?_⟩
  have hz : T ∈ h.adj.piece (0,0) := by
    rw [adj_mem_piece]; intro s; rw [fixd]; simp [char]
  obtain ⟨A,ha,B,hb',w⟩ :=
    Submodule.mem_sup.mp (v.mirror_adj.map_le (0,0) ⟨_,hz,rfl⟩)
  have hu : B ∈ U.skin := by
    rw [← v.bottom]
    exact part_mono _ (fun i hi => by rcases hi with ⟨a,b⟩; dsimp at a b; omega) hb'
  change A+B = G.lieGal cc T at w
  have hab : A ∈ h.adj.band 0 := le_part h.adj.piece (0,0) (by rfl) ha
  have a : A = T := by
    apply (d.restrict_inj q) hab hb
    rw [← add_zero (q.π A), ← q.π_zero (QSub.skin_mono v.drop.le hu), ← map_add, w,
      q.π_gal,t,← q.π_gal,r]
  rw [← w,a,add_sub_cancel_left]; exact hu

end Hodge.WeightReality

lemma Hodge.bracket_W (h : Hodge G) {i j k} (e : i+j=k) (hx : X ∈ h.adj.W i) (hy : Y ∈ h.adj.W j) :
    ⁅X,Y⁆ ∈ h.adj.W k := by
  subst k
  rw [← lieDeriv_adjointRep]
  exact G.adTorch.d_part (h := h) (fun s => s.1+s.2 ≤ i) X
    (fun s => s.1+s.2 ≤ j) (fun s => s.1+s.2 ≤ i+j) hx
    (fun _ hs _ _ hs' => by rw [Prod.fst_add, Prod.snd_add]; omega) Y hy

namespace Hodge.WeightReality

variable (v : h.WeightReality U)
include v

lemma bracket_w (hx : X ∈ G.unipRad.skin) (hy : Y ∈ G.unipRad.skin) : ⁅X,Y⁆ ∈ U.skin := by
  rw [← v.middle] at hx hy
  rw [← v.bottom]; exact h.bracket_W (by decide) hx hy

lemma bracket_u (hx : X ∈ G.unipRad.skin) (hy : Y ∈ U.skin) : ⁅X,Y⁆ = 0 := by
  rw [← v.middle] at hx
  rw [← v.bottom] at hy
  have w := h.bracket_W (k := -2-1) (by decide) hx hy
  rwa [← (RadLayer.low.slab v).lower,QSub.skin_bot,Submodule.mem_bot] at w

lemma ad_u (s) (hx : X ∈ U.skin) : G.ad (h s) X = ((s.1 : ℂ) * s.2) • X := by
  rw [← v.bottom] at hx
  refine part_induction hx ?_ (by simp) (fun _ _ ha hb => by rw [map_add,ha,hb,smul_add])
  intro i hi Z hz
  by_cases n : Z = 0
  · simp [n]
  obtain ⟨a,b,-⟩ := h.types_iff.mp v.shape.types i Z hz n
  have : i = (-1,-1) := Prod.ext (by dsimp;omega) (by dsimp;omega)
  subst i
  rw [h.adj_mem_piece.mp hz]
  simp [char]

end Hodge.WeightReality

namespace QGrp

/-- Bottom coordinate, with respect to the origin θ. -/
def depth (θ : G.lie) : Module.End ℂ G.lie where
  toFun X := -(⁅θ,X⁆ + X)
  map_add' _ _ := by rw [lie_add]; abel
  map_smul' c X := by rw [lie_smul, RingHom.id_apply, smul_neg, smul_add]

lemma depth_eq : depth θ X = -(⁅θ,X⁆ + X) := rfl

lemma depth_shift (θ T X : G.lie) : depth θ X = ⁅T - θ,X⁆ + depth T X := by
  rw [depth_eq,depth_eq,sub_lie]; abel

lemma depth_ad (g) (t : G.ad g θ = θ) (X) :
    depth θ (G.ad g X) = G.ad g (depth θ X) := by
  rw [depth_eq,depth_eq,map_neg,map_add,ad_bracket,t]

lemma depth_gal (σ) (t : G.lieGal σ θ = θ) (X) :
    depth θ (G.lieGal σ X) = G.lieGal σ (depth θ X) := by
  rw [depth_eq,depth_eq,map_neg,map_add,lieGal_bracket,t]

lemma Euler.depth_w (e : Euler U θ) (hx : X ∈ G.unipRad.skin) : depth θ X ∈ U.skin :=
  neg_mem (by simpa using e (.rad .mid) hx)

lemma Euler.depth_u (e : Euler U θ) (hx : X ∈ U.skin) : depth θ X = X := by
  have m := e (.rad .low) hx
  rw [QSub.skin_bot, Submodule.mem_bot,sub_eq_zero] at m
  rw [depth_eq,m]
  norm_num
  module

lemma Euler.no_comm (e : Euler U θ) (hx : X ∈ G.unipRad.skin) (z : ⁅X,θ⁆ = 0) : X = 0 := by
  have d : depth θ X = -X := by rw [depth_eq,← lie_skew,z,neg_zero,zero_add]
  have m := e.depth_w hx
  rw [d,neg_mem_iff] at m
  have t := sub_eq_zero.mpr ((e.depth_u m).symm.trans d)
  rw [sub_neg_eq_add, ← two_smul ℂ, smul_eq_zero] at t
  exact t.resolve_left (by norm_num)
