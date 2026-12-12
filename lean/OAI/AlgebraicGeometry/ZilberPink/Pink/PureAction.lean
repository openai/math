module

import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PurePolarization
import OAI.AlgebraicGeometry.ZilberPink.Pink.TransporterBounds
import OAI.AlgebraicGeometry.ZilberPink.Pink.EllipticNeighborhood
import OAI.AlgebraicGeometry.ZilberPink.Pink.RealComponents

/-!
# Group fields of the pure PureDomain
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.Operator

private lemma warmer (G : QGrp) {x} (h : x ∈ warm (G.pts ℝ)) :
    x ∈ closure {y | y ∈ G.pts ℚ ∧ y ∈ warm (G.pts ℝ)} := by
  let u : G.pts ℝ := ⟨x,warm_le _ h⟩
  obtain ⟨V,o,e⟩ := G.steam_clear.open_comp
  have xv : x ∈ V := show u ∈ Subtype.val ⁻¹' V by rw [e]; exact (mem_warm _ u).mp h
  rw [mem_closure_iff_frequently]
  refine ((mem_closure_iff_frequently.mp (G.mist_warm h)).and_eventually
    (o.eventually_mem xv)).mono (fun y ⟨r,v⟩ => ⟨r,(mem_warm _ ⟨y,G.rat_real r⟩).mpr ?_⟩)
  rw [← e]; exact v

namespace PointedDomain
variable {m : PointedDomain}

lemma moves_compact (C : ℝ) :
    IsCompact {g : m.moves | ‖m.movesMat g‖ ≤ C ∧ ‖m.movesMat (g⁻¹)‖ ≤ C} := by
  have k := (isCompact_closedBall (0 : m.P.Mat) C).prod (isCompact_closedBall (0 : m.P.Matᵐᵒᵖ) C)
  have e := Units.isClosedEmbedding_embedProduct.comp
    (m.P.closedEmbedding_std.comp m.closed_moves.isClosedEmbedding_subtypeVal)
  simpa only [Set.preimage,Set.mem_prod,Metric.mem_closedBall,dist_zero_right]
    using! e.isCompact_preimage k

lemma toric_stable (g) (h : g ∈ m.rats) :
    MapsTo (fun x => g • x) m.toric m.toric :=
  fun x => ((m.h x).toric_iff_conj _ h (h_act g.property x)).mp

namespace Prime
variable (p : m.Prime)
include p

lemma warm : warm m.moves = Pink.warm (m.P.pts ℝ) := by rw [m.warm_eq,actionGroup,p.real]

lemma warm_le : Pink.warm (m.P.pts ℝ) ≤ m.moves := by rw [← p.warm]; exact Pink.warm_le _

lemma powers (g : m.moves) : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ connectedComponent 1 := by
  have v : VLe m.moves (Pink.warm m.moves) := by
    rw [p.warm]
    exact (VLe.of_le p.moves_real).trans m.P.few
  obtain ⟨k,n,-,h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero v g
  exact ⟨k,n,(mem_warm _ _).mp h⟩

lemma dense : connectedComponent (1 : m.moves) ⊆ closure (m.rats : Set m.moves) := by
  intro g hg
  rw [closure_subtype]
  refine closure_mono ?_
    (warmer m.P (by rw [← p.warm]; exact (mem_warm _ g).mpr hg))
  exact fun y ⟨r,w⟩ => ⟨⟨y,p.warm_le w⟩,r,rfl⟩

lemma span_moves :
    Submodule.span ℂ (m.movesMat '' connectedComponent 1) = ⊤ := by
  refine top_unique (p.span.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨g,rfl⟩
  have h : VRegular m.P.mat := vRegular_matrix.mpr (regular_subtype_val.units_val)
  have hg : g ∈ zClosure (Subtype.val '' connectedComponent (1 : m.moves)) := by rw [m.zdense]; trivial
  refine zClosure_minimal ?_ (h.zClosed_mem (Submodule.span ℂ (m.movesMat '' connectedComponent 1))) hg
  rintro _ ⟨g,hg,rfl⟩; exact Submodule.subset_span ⟨g,hg,rfl⟩

lemma fixed (g : m.moves) (x : m.dom) (c : ∀ t, Commute g.val (m.h x t)) :
    g • x = x :=
  Subtype.ext (p.inj (Hodge.ext_fun fun t => (h_act g.property x t).trans
    (by rw [(c t).eq,mul_inv_cancel_right])))

lemma elliptic :
    ∃ h : m.rats, ∀ᶠ g : m.rats in 𝓝 h, ∃ x ∈ m.toric, g.val • x = x := by
  obtain ⟨a,r,h⟩ := (p.seed m.pt).silver.elliptic
  let b : m.rats := ⟨⟨a,p.warm_le (h.self_of_nhds r).1⟩,r⟩
  refine ⟨b,?_⟩
  have t : Tendsto (fun g : m.rats => g.val.val) (𝓝 b) (𝓝 a) :=
    (continuous_subtype_val.comp continuous_subtype_val).tendsto b
  filter_upwards [t.eventually h] with g hg
  obtain ⟨-,tor,y,w,c⟩ := hg g.property
  have u (s) : Commute g.val.val (m.h (m.act y m.pt) s) := by rw [h_act (p.warm_le w)]; exact c s
  exact ⟨_, Hodge.toric_of_inside (T := QGrp.denQ (x := g.val.val) g.property) tor
    (fun s => (QGrp.denQ_mem ..).mpr (u s)), p.fixed _ _ u⟩

open DirectSum in
lemma centralizer (x) (hx : x ∈ m.toric) (b : m.P.Mat)
    (h : ∀ g ∈ m.rats, g • x = x → Commute (m.movesMat g) b) :
    ∀ n v, v ∈ m.flag x n → b *ᵥ v ∈ m.flag x n := by
  let T := (m.h x).mumfordTate
  have tor : T.group.Tor := hx
  have reg : Regular T.group.mat := regular_subtype_val.units_val
  have z : ZClosed {y | Commute (T.group.mat y) b} :=
    (reg.mul regular_const).zClosed_eq (regular_const.mul reg)
  have zw : SetLike.coe (Pink.warm (T.group.pts ℝ)) ⊆ _ := fun y w =>
    closure_minimal (by
      rintro u ⟨r,k⟩
      have ww := p.warm_le (warm_map T.inc.hom T.inc.continuous
        (fun _ => T.inc.mem_pts) k)
      refine h ⟨_,ww⟩ (T.inc.mem_pts r) (p.fixed _ _ fun s => ?_)
      have c : Commute u ((m.h x).localize s) := tor.diagonalizable.commute ..
      exact c.map T.inc.hom)
      z.isClosed_euclidean (warmer _ w)
  have l := zClosure_minimal zw z
  rw [T.group.steam_clear.heated.dense (m.h x).conn_pigment T.group.span_clear] at l
  intro n v hv
  rw [flag,(m.h x).F_eq] at hv ⊢
  refine map_part_le ((m.h x).hue.map_piece _ b.mulVecLin ?_) _ ⟨v,hv,rfl⟩
  intro s a
  have e : Commute (m.P.mat (m.h x s)) b := l (mem_univ ((m.h x).localize s))
  rw [Hodge.hue_act,Hodge.hue_act,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,e.eq]
