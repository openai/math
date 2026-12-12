module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.TorusApproximation
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieCentralizers
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Levi
import OAI.NumberTheory.Transcendence.Groups.Structure.Levi
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Weak approximation at infinity for linear algebraic groups

For any rational Lie element, restrict to the connected center
of its centralizer; Levi torus; unipotent logarithm.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

attribute [local instance] LieTheory.assemblyStep

variable {G H : QGrp}

lemma torus_of_comm (hc : G.Conn) (hr : G.Red) (hm : ∀ a b : G, Commute a b) :
    IsTorus G.sub := by
  have e : subgroupCenter G.sub = G.sub :=
    le_antisymm (subgroupCenter_le _) fun x hx =>
      mem_subgroupCenter.mpr ⟨hx,fun y hy => congrArg Subtype.val (hm ⟨y,hy⟩ ⟨x,hx⟩)⟩
  exact ⟨G.closed,hc,e ▸ G.closed.lieMore.diagonalizable_center hr⟩

lemma closed_mist (G : QGrp) : IsClosed (SetLike.coe G.mist) :=
  (G.pts ℚ).isClosed_topologicalClosure

lemma Hom.mem_mist (f : G.Hom H) {x} (hx : x ∈ G.mist) : f x ∈ H.mist :=
  closure_minimal
    (show SetLike.coe (G.pts ℚ) ⊆ f.hom ⁻¹' SetLike.coe H.mist from
      fun _ h => (H.pts ℚ).le_topologicalClosure (f.mem_pts h))
    (H.closed_mist.preimage f.continuous) hx

lemma mist_unip (hu : Unipotent G.sub) : G.pts ℝ ≤ G.mist := by
  intro x hr
  let e := G.closed.lieMore.logEquiv hu
  have y : e x ∈ G.clear := by
    apply Subtype.ext
    change twist cc (nilLog x.val) = nilLog x.val
    rw [twist_nilLog,show twist cc x.val = _ from congrArg Subtype.val (G.real_iff.mp hr)]
  rw [← e.symm_apply_apply x]
  have c := (G.closed.lieMore.regular_logEquiv_symm hu).continuous_euclidean
  refine closure_minimal ?_ (G.closed_mist.preimage c) (G.lie_approx y)
  intro Y h
  refine (G.pts ℚ).le_topologicalClosure (mem_subpoints.mpr fun σ hs => ?_)
  change twist σ (nilExp Y.val) = nilExp Y.val
  rw [twist_nilExp,h σ hs]

lemma mist_comm (hc : G.Conn) (hm : ∀ a b : G, Commute a b) (x : G) :
    x * G.gal cc x ∈ G.mist := by
  obtain ⟨L,l⟩ := G.levi
  obtain ⟨g,u,rfl⟩ := QSub.Levi.decomp l x
  have m (S : G.QSub) (a b : S.group) : Commute a b :=
    S.injective (by rw [map_mul,map_mul]; exact hm ..)
  have t := torus_of_comm (QSub.Levi.conn l hc) l.reductive (m L)
  rw [G.gal_mul,← L.inc.gal,← G.unipRad.inc.gal,
    show ∀ a b c d : G, a*b*(c*d) = a*c*(b*d) from fun _ b c _ => by
      rw [mul_assoc,(hm b c).left_comm,← mul_assoc],← map_mul,← map_mul]
  refine mul_mem (L.inc.mem_mist (mist_torus_norm t g))
    (G.unipRad.inc.mem_mist (mist_unip G.rind_drop.unip ?_))
  rw [real_iff,gal_mul,gal_cc_invol _ _]
  exact m _ _ _

lemma mist_exp_rat (X : G.lie) (h : IsRationalPoint ℚ X.val) :
    G.ex X ∈ G.mist := by
  obtain ⟨S,c,hx,m⟩ := comm_leaf h
  let Y := (2⁻¹ : ℝ) • X
  have hy : Y ∈ S.skin :=
    (S.skin.restrictScalars ℝ).smul_mem _ hx
  obtain ⟨y,e⟩ := (S.mem_iff _).mp (S.ex_mem hy)
  have r : G.gal cc (G.ex Y) = G.ex Y :=
    G.real_iff.mp (G.steam_clear.ex
      (G.clear.smul_mem _ (Subtype.ext (h cc (Fixes.rat cc)))))
  have := S.inc.mem_mist (mist_comm c m y)
  have a : Y + Y = X := by dsimp [Y]; module
  rw [map_mul,S.inc.gal,e,r,← G.ex_add _ _ (Commute.refl _),a] at this
  exact this

/-- Weak approximation at the real place, identity component version. -/
lemma mist_warm (G : QGrp) : warm (G.pts ℝ) ≤ G.mist :=
  G.steam_clear.warm_le_of_ex fun _ hx =>
    closure_minimal (fun _ h => mist_exp_rat _ h)
      (G.closed_mist.preimage G.continuous_ex) (G.lie_approx hx)
