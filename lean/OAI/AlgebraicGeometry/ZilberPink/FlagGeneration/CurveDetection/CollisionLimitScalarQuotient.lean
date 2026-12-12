module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitLimitSocle
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionTranslation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionCommutingMeridians
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMeridianTransport

/-!
# Scalar action on the meridian quotient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

variable {b : NearbyMark B}

open Filter _root_.Topology NormedSpace
open scoped Real Matrix.Norms.Elementwise

local notation "θ" => (2 * π * Complex.I : ℂ)
local notation "σ" => (algebraMap ℚ ℂ)

open MiddleConvolution
open scoped unitInterval

variable {s : Set ℂ} (d : ConfigFamily D.cove.out s)
  (o : PuncturedPlane s) (y : B.D.Mark) (e : B.D.loc y = d.param o)

include d in
lemma zero_hole : 0 ∈ s := by
  obtain ⟨t,ht⟩ := (d.finite.insert 0).exists_notMem
  rw [Set.mem_insert_iff,not_or] at ht
  by_contra k
  exact ((D.cove.good ..).mp ((d.away ⟨t,ht.2⟩ 0).mpr ⟨k,Ne.symm ht.1⟩)).1 rfl

/-- Detect commutation with a dial loop using a tiny hoop. -/
lemma ConvolvedVariation.time_motion [Tangent.Current]
    (f : ConvolvedVariation D T W) (a : SlitMarking D b) (c : BoundaryVariation b W)
    (h : d.ConfigSigns D.spot (a.chill T).toArithmeticSystem)
    (S : MarkedSector D y)
    (g) (hg : g ∈ d.band c.panel.toArithmeticSystem o y e) :
    ∃ u : ℂ, u ≠ 0 ∧ ∃ R, Commute
      (fromBlocks (S.northC a T) (S.residueBlockC a T) 0 1)
      (fromBlocks (u • 1) R 0 g.val) := by
  obtain ⟨k,rfl⟩ := hg
  obtain ⟨q,rfl⟩ := all_loops k
  let trace := Set.range fun i => (q i : ℂ)
  have tc : IsClosed trace :=
    (isCompact_range (continuous_subtype_val.comp q.continuous)).isClosed
  have no : 0 ∈ traceᶜ := by
    rintro ⟨i,hi⟩
    dsimp only at hi
    exact (q i).property (by rw [hi]; exact zero_hole d)
  obtain ⟨r,pos,rh⟩ := Metric.mem_nhds_iff.mp (tc.isOpen_compl.mem_nhds no)
  obtain ⟨t,ht⟩ := Puiseux.sector_nonempty (lt_min S.pos pos)
  change ‖Puiseux.q t‖ < min S.r r at ht
  have ts : t ∈ S.sector := (lt_min_iff.mp ht).1
  have ne (j : ℝ) (i : I) : Puiseux.q (t+j) ≠ (q i : ℂ) := by
    intro eq
    refine rh (a := Puiseux.q (t+j)) ?_ ⟨i,eq.symm⟩
    rw [Metric.mem_ball, dist_zero_right]
    simpa [Puiseux.norm_q] using (lt_min_iff.mp ht).2
  have good {v} (hv : v ∈ S.sector) : Puiseux.q v ∈ shorter o := by
    rw [← d.away, ← S.z hv, ← e, ← S.base_loc hv]
    exact D.cove.out.good_coord _
  let w := zLine o ⟨_,good ts⟩
  let x := S.μ t
  have loc : (LimitFiber D).loc x = d.total w :=
    D.cove.out.ext_pt (((S.base_loc ts).trans e).trans (d.base w).symm)
      ((S.z ts).trans (d.z w).symm)
  let p : Path (hBase w) (hBase w) := {
    toFun i := ⟨_, good (S.rotate ts i)⟩
    continuous_toFun := (Puiseux.continuous_q.comp (continuous_const.add
      (Complex.continuous_ofReal.comp continuous_subtype_val))).subtype_mk _
    source' := by apply Subtype.ext; simp; rfl
    target' := by apply Subtype.ext; simp [Puiseux.q_add_one]; rfl }
  let q' : Path (tBase w) (tBase w) := {
    toFun i := ⟨q i,(q i).property,Ne.symm (show Puiseux.q t ≠ (q i : ℂ) from by simpa using ne 0 i)⟩
    continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : PuncturedPlane s => z.val) q.source)
    target' := Subtype.ext (congrArg (fun z : PuncturedPlane s => z.val) q.target) }
  let P := rep (a.frost T) d.total x loc
  let i := zMap w (loop p)
  let j := tMap w (loop q')
  have co : Commute i j := MiddleConvolution.comm w p q' fun k l => ne k l
  have iz : P i = GeneralLinearGroup.map σ (S.wind (a.frost T))⁻¹ := by
    let r : Path w w := p.map (zLine (time w)).continuous
    change rep _ _ _ _ (loop r) = _
    have ep : sailPath d.total x loc r = S.hoop ts rfl :=
      Path.ext (funext fun l => D.cove.out.ext_pt
        ((d.base (r l)).trans ((S.base_loc (S.rotate ts l)).trans e).symm)
        ((d.z (r l)).trans (S.z (S.rotate ts l)).symm))
    rw [rep_loop, ep]
    exact congrArg (GeneralLinearGroup.map σ) (S.hoop_betti (a.frost T) ts rfl)
  have jp : rep (c.panel.toArithmeticSystem.pull (proj D)) d.total x loc j =
      rep c.panel.toArithmeticSystem d.param y e (loop q) :=
    rep_pull c.panel.toArithmeticSystem (proj D) d.total d.param (horizontal s) d.base
      x y (S.base ts) loc e j
  obtain ⟨R,bj⟩ := tandem_rep (f.frost a c) d.total x loc j
  obtain ⟨u,sj⟩ := (h.blink w x loc).scalar (loop q')
  change (rep _ d.total x loc j).val = _ at sj
  have : Nonempty n := Fintype.card_pos_iff.mp (by have := f.big; omega)
  refine ⟨u, ?_, R, ?_⟩
  · rintro rfl; rw [zero_smul] at sj
    exact (Units.ne_zero _ sj).elim
  rw [← S.windC a f c, ← sj, ← jp, ← bj]
  have c := (co.map P).inv_left
  rw [iz,map_inv,inv_inv] at c
  exact c.map (Units.coeHom _)

lemma ConvolvedVariation.scales [Tangent.Current] [CocycleExtension]
    (f : ConvolvedVariation D T W) (a : SlitMarking D b) (c : BoundaryVariation b W)
    (h : d.ConfigSigns D.spot (a.chill T).toArithmeticSystem) :
    Scales (d.band c.panel.toArithmeticSystem o y e) (fold c) := by
  obtain ⟨S⟩ := markedSector_exists f.geo y
  obtain ⟨K⟩ := S.eulerFrame_exists a f
  obtain ⟨L,l,m⟩ := K.detects c f
  intro g hg
  obtain ⟨u,un,R,co⟩ := f.time_motion d o y e a c h S g hg
  refine ⟨u,un,fun v => ?_⟩
  rw [fold,hem, ← m]
  change (L * S.residueBlockC a T) *ᵥ _ = 0
  rw [mulVec_sub,mulVec_mulVec,commuteMeridians co L l,smul_mulVec,mulVec_smul,sub_self]
