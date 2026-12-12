module

import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Transversality

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Extending transversality to all boundary frames
-/

open Matrix KaehlerDifferential
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}

lemma dense_smooth (B : BoundaryPair E ι) : DenseRange (smooth (B:=B)) := by
  apply ((dense_compl_singleton (0:ℂ)).preimage
    ((isOpenMap_eval none).comp B.isOpenEmbedding_coord.isOpenMap)).mono
  intro x hx
  obtain ⟨y,hy⟩ := B.U.surjective (B.open.point (B.coord x)
    ((B.good_open _).mpr ⟨B.good_coord _,hx⟩))
  refine ⟨y,B.injective_coord ?_⟩
  rw [smooth,hy,B.coord_loc,B.open.coord_point]

variable {e : n → ℤ} {g : Sq n B.A}

lemma low_any (h : V.Good) (hg : V.Adapts g e) (x : B.H.Pt)
    (u : IsUnit (g.map x)) (i : ι) {r s} (hrs : e r < e s - 1) :
    ((g.map x)⁻¹ * ((V.ω (some i)).map x * g.map x +
      (g.map (B.partialD (some i))).map x)) r s = 0 := by
  have c (m : Sq n B.A) : ContinuousAt (fun y : B.H.Pt => m.map y) x :=
    (continuous_matrix (fun _ _ => Sol.continuous_apply _)).continuousAt
  have inv := (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp u)))).comp (c g)
  by_contra hu
  have C := inv.mul (((c (V.ω (some i))).mul (c g)).add (c (g.map (B.partialD (some i)))))
  have ev := (continuousAt_pi.mp (continuousAt_pi.mp C r) s).eventually_ne hu
  obtain ⟨_,⟨p,rfl⟩,up,hp⟩ := (mem_closure_iff_frequently.mp (dense_smooth B x)).and_eventually
    ((unit_near (c g) u).and ev) |>.exists
  exact hp (low_smooth h hg p up i hrs)

omit [DecidableEq n] [Fintype n] in
lemma diff_sheet (g : Sq n B.A) (i : ι) :
    diff i (sheet g) = sheet (g.map (B.partialD (some i))) := by
  classical
  ext
  simp only [diff, sheet, map_apply]
  rw [B.chain, Fintype.sum_option]
  simp [B.base_X,splice,Plain.partialD_X]

lemma face_legal (h : V.Good) [Tangent.Current] {b : NearbyMark B} (c : BoundaryVariation b V)
    (hg : V.Adapts g e) (x : B.D.Mark) (u : IsUnit (value x (sheet g))) :
    FlatFrame e (value x (sheet g)) (fun i => value x (diff i (sheet g)))
      (fun j => value x (form V j)) (fun j i => value x (diff i (form V j))) where
  unit := u
  flat i j := by
    have f := congrArg ((B.D.eval x).mapMatrix) (flat c i j)
    simp only [_root_.map_add, _root_.map_mul] at f
    exact f
  lower i r s hrs := by
    rw [diff_sheet]
    exact low_any h hg (B.base.pt (B.D.loc x)) u i hrs

theorem step_face (x : B.D.Mark) {G : Sq n B.D.A} (u : IsUnit (value x G)) (a : ι → ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < ‖z‖ ∧ ∃ y : B.D.Mark,
      IsUnit (value y G) ∧ center B y = center B x + w • a := by
  have c : Continuous (fun y => value y G) := continuous_matrix fun _ _ =>
    (Sol.continuous_apply _).comp B.D.loc.continuous
  have t : IsOpenMap (center B) :=
    B.face.isOpenEmbedding_coord.isOpenMap.comp B.D.covering.isOpenMap
  have e : Tendsto (fun w : ℂ => center B x + w • a) (𝓝[≠] 0) (𝓝 (center B x)) := by
    simpa using (tendsto_const_nhds (x:=center B x)).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
        ((tendsto_id (x := 𝓝 (0:ℂ))).smul (tendsto_const_nhds (x:=a))))
  have b : ∀ᶠ w in 𝓝[≠] (0:ℂ), ‖w‖ < ‖z‖ :=
    mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using norm_pos_iff.mpr hz))
  exact (eventually_mem_nhdsWithin.and (b.and
    (e.eventually (t.image_mem_nhds (unit_near c.continuousAt u))))).exists
