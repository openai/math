module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureWeights
public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeilDecomposition
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalRegular
public import OAI.AlgebraicGeometry.ZilberPink.Pink.MumfordTate
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LocalZariskiDensity
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn

/-!
# Elliptic neighborhood. Uses mist for rational points,
the doubled Weil element and an axis stitch for conjugacy,
and regular (torus centralizer) elements.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

lemma QGrp.rat_real (G : QGrp) : G.pts ℚ ≤ G.pts ℝ :=
  fun _ h => mem_subpoints.mpr ((mem_subpoints.mp h).of_rat ℝ)

lemma QGrp.QSub.plus_bot (G : QGrp) : (⊥ : G.QSub).plus = G.pts ℝ :=
  le_antisymm (sup_le le_rfl (show (⊥ : G.QSub).inside ≤ _ from fun _ hx =>
    (mem_bot _ |>.mp hx).symm ▸ one_mem _)) le_sup_left

namespace Hodge

open QGrp
open scoped RealApproximation Matrix.Norms.Operator

variable {G : QGrp} {h : Hodge G} {U : G.QSub}

lemma continuous (h : Hodge G) : Continuous h := h.regular.continuous_euclidean

lemma WeightReality.warm_mem (v : h.WeightReality U) (s : SDel) (hs : twist cc s.swap = s) :
    h s ∈ warm U.plus := by
  let f (z : ℂˣ) : U.plus := ⟨h (z,star z), v.mem_plus _ (Prod.ext (star_star _) rfl)⟩
  have e : s = (s.1,star s.1) := Prod.ext rfl (congrArg Prod.snd hs).symm
  rw [e]
  refine (mem_warm _ (f _)).mpr ?_
  have o : f 1 = 1 := Subtype.ext (by change h (1,star 1) = 1; rw [star_one]; exact map_one _)
  have c : Continuous f :=
    (h.continuous.comp (continuous_id.prodMk continuous_star)).subtype_mk _
  rw [← o]
  exact c.image_connectedComponent_subset 1 ⟨_,by simp,rfl⟩

lemma axis_stitch (h : Hodge G) (p) :
    stitch h.axis p * h score =
      MulAut.conj (G.ex p.1) (G.ex p.2 * h score) := by
  have e : h.axis p.1 - p.1 = -(G.ad (h score) p.1) := by
    change p.1 - _ - p.1 = _
    abel
  simp [stitch, e, ex_neg, ex_ad, MulAut.conj_apply, mul_assoc]

lemma still_commute {X} (hx : X ∈ h.still) (t) :
    Commute (G.ex X) (h t) :=
  Commute.symm (mul_inv_eq_iff_eq_mul.mp (by rw [← ex_ad, (h.mem_still _).mp hx t]))

lemma axis_near (ht : h.Types) {S : Subgroup G} {V} (m : AnalyticSubgroup S V)
    (hs : h score ∈ warm S) :
    ∀ᶠ y in 𝓝 (h score), y ∈ S → y ∈ warm S ∧
      ∃ g ∈ warm S, ∀ t, Commute y (g * h t * g⁻¹) := by
  have hu := warm_le _ hs
  obtain ⟨s⟩ := h.axis_sew m hu ht
  have t : Tendsto (fun y => y * (h score)⁻¹) (𝓝 (h score)) (𝓝 1) := by
    simpa using (continuous_mul_const (h score)⁻¹).tendsto (h score)
  filter_upwards [t.eventually s.right] with y e hy
  let p := s.cut (y * (h score)⁻¹)
  have h₁ := m.heated.ex (s.parts (y * (h score)⁻¹)).1.1
  have h₂ := m.heated.ex (s.parts (y * (h score)⁻¹)).2.1
  have e' := e (mul_mem hy (inv_mem hu))
  rw [mul_inv_eq_iff_eq_mul.mp e'.symm, axis_stitch]
  refine ⟨mul_mem (mul_mem h₁ (mul_mem h₂ hs)) (inv_mem h₁),_,h₁,fun u => ?_⟩
  have c : Commute (h score) (h u) := (Commute.all _ _).map h.hom
  exact ((still_commute (s.parts _).2.2 u).mul_left c).map (MulAut.conj (G.ex p.1))

lemma toric_of_inside {T : G.QSub} (ht : T.group.Tor) (e : ∀ t, h t ∈ T.inside) :
    h.Toric := by
  rw [toric_iff]
  exact { closed := h.mumfordTate.closed, connected := h.conn_pigment
          diagonalizable := ht.diagonalizable.subgroup_GL
            ((QSub.le_iff _ _).mp ((h.pigment_le T).mpr e)) }

namespace PureWeights

lemma elliptic (v : h.PureWeights) :
    ∃ x ∈ G.pts ℚ, ∀ᶠ y in 𝓝 x, y ∈ G.pts ℚ →
      y ∈ warm (G.pts ℝ) ∧ IsTorus (den y) ∧
      ∃ g ∈ warm (G.pts ℝ), ∀ t, Commute y (g * h t * g⁻¹) := by
  obtain ⟨u,hu,hn,hg⟩ := den_open v.conn v.red
  have hs := v.varnish.warm_mem score score_real
  rw [QSub.plus_bot] at hs
  obtain ⟨x,⟨hx,xu⟩,n⟩ := ((freq_rat v.conn hs hu hn).and_eventually
    (eventually_eventually_nhds.mpr (axis_near v.types G.steam_clear hs))).exists
  refine ⟨x,hx,?_⟩
  filter_upwards [hu.isOpen_euclidean.eventually_mem xu, n] with y yu yn hy
  exact ⟨(yn (G.rat_real hy)).1,hg _ yu,(yn (G.rat_real hy)).2⟩

lemma may (v : h.PureWeights) :
    ∃ (T : G.QSub), T.group.Tor ∧ G.core ≤ T ∧
      ∃ g ∈ warm (G.pts ℝ), ∀ t, g * h t * g⁻¹ ∈ T.inside := by
  obtain ⟨x,hx,r⟩ := v.elliptic
  obtain ⟨-,t,g,hg,m⟩ := r.self_of_nhds hx
  exact ⟨denQ hx,t,denQ_core hx,g,hg,fun _ => (denQ_mem _ _).mpr (m _)⟩
