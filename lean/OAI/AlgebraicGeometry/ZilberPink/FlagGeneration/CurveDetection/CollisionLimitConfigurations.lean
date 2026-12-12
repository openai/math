module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionSignCharacters
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitSpecialization

/-!
# Configurations before and after collision
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι} {S : P.Strip}
  {s : Set ℂ} {n : Type} [DecidableEq n] [Fintype n]

lemma dial_exists (τ : ι) (c : ℂ) (h : MovingPuncture.ConfigSlices S τ c) (p : P.H.Pt) :
    ∃ s, c ∈ s ∧ ∃ (d : ConfigFamily S s) (o : PuncturedPlane s), d.Timed τ ∧ d.param o = p := by
  classical
  let s := MovingPuncture.holes S τ p
  let o : PuncturedPlane s := ⟨P.coord p τ, fun k => k.1 rfl⟩
  choose q k v using (fun t : PuncturedPlane s => h.exists_pt p t t.property)
  have cont : Continuous q := by
    refine P.continuous_of_coord (continuous_pi fun i => ?_)
    by_cases eq : i = τ
    · subst i; exact continuous_subtype_val.congr fun t => (v t).symm
    · exact continuous_const.congr fun t => k t i eq
  have away (t : PuncturedPlane s) (z : ℂ) : S.Good (q t) z ↔ z ∈ shorter t := by
    rw [shorter, Set.mem_ofPred_eq,
      show z ∉ s ↔ z ∉ MovingPuncture.holes S τ (q t) from by rw [← h.same _ _ (k t)]]
    have ne : S.Good (q t) z → z ≠ t.val :=
      fun a e => h.diag _ (by rw [v,← e]; exact a)
    simp [MovingPuncture.holes,v]
    tauto
  exact ⟨s,h.spot_hole p, ⟨h.finite p,⟨q,cont⟩,away⟩,o,
    ⟨fun t u i hi => ((k t i hi).symm.trans (k u i hi)), v⟩,
    P.injective_coord (funext fun i => if hi : i = τ then (by rw [hi]; exact v o) else (k o i hi).symm)⟩

end MiddleConvolution

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

open MiddleConvolution

variable {b : NearbyMark B}

def CalibratedFamily (D : CollisionGeometry G) {s : Set ℂ} (d : ConfigFamily G.open s) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)},
    ConvolvedVariation D T W → d.ConfigSigns D.spot (T.V.toArithmeticSystem.pull (pilot G).lift)

lemma clear_dial (h : D.Good) (p : B.U.Pt) :
    ∃ (s : Set ℂ) (d : ConfigFamily G.open s) (o : PuncturedPlane s), d.param o = p ∧ CalibratedFamily D d := by
  obtain ⟨s,c,d,o,t,e⟩ := dial_exists _ _ h.slides (B.loc.pt p)
  let q (z : PuncturedPlane s) := B.open.point (B.coord (d.param z)) <|
    (B.good_open _).mpr ⟨B.good_coord _,by
      rw [t.slice z o none (by simp),e]
      exact wet p⟩
  have k z : B.open.coord (q z) = B.coord (d.param z) := B.open.coord_point _ _
  have ct : Continuous q := B.open.continuous_of_coord
    ((B.continuous_coord.comp d.param.continuous).congr fun z => (k z).symm)
  have up z : B.loc.pt (q z) = d.param z := B.injective_coord (by rw [B.coord_loc,k])
  let d' : ConfigFamily G.open s :=
    ⟨d.finite,⟨q,ct⟩,fun z w =>
      (good_open _ (q z) w).trans (by rw [up]; exact d.away ..)⟩
  refine ⟨s,d',o,B.open.injective_coord ((k o).trans (by rw [e,B.coord_loc])), ?_⟩
  intro n _ _ T W f
  exact d.flash_pull d' B.loc (pilot G).lift (lift_over G) up (d.flash t c f.signConditions)

lemma ConvolvedVariation.cold_dial (f : ConvolvedVariation D T W) (a : SlitMarking D b) (p : B.D.Pt) :
    ∃ (s : Set ℂ) (d : ConfigFamily D.cove.out s) (o : PuncturedPlane s), d.param o = p ∧ d.Timed D.t ∧
      d.ConfigSigns D.spot (a.chill T).toArithmeticSystem := by
  obtain ⟨s,c,d,o,t,e⟩ := dial_exists _ _ f.geo.slides (B.base.pt p)
  let x z := (B.coord (d.param z)) ∘ some
  have all z : splice (x z) 0 = B.coord (d.param z) := by
    funext i
    cases i with
    | none => rw [t.slice z o none (by simp),e,B.coord_base]; rfl
    | some => rfl
  let q z := B.face.point (x z)
    ((B.good_face _).mpr (by rw [all]; exact B.good_coord _))
  have k z : B.face.coord (q z) = x z := B.face.coord_point _ _
  have ct : Continuous q := B.face.continuous_of_coord (by
    simp_rw [k]
    exact continuous_pi fun i =>
      continuous_pi_iff.mp (B.continuous_coord.comp d.param.continuous) (some i))
  have up z : B.base.pt (q z) = d.param z := B.injective_coord (by rw [B.coord_base,k,all])
  let d' : ConfigFamily D.cove.out s :=
    ⟨d.finite,⟨q,ct⟩,fun z w =>
      (dry_good f.geo (q z) w).trans (by rw [up]; exact d.away ..)⟩
  refine ⟨s,d',o,B.face.injective_coord ((k o).trans (by
    unfold x; rw [e,B.coord_base]; rfl)), ⟨?_,?_⟩,
    d.flash_pull d' B.base a.face a.face_over up (d.flash t c f.signConditions)⟩
  · intro z z' i hi
    change B.face.coord (q z) i = B.face.coord (q z') i
    rw [k,k]; exact t.slice _ _ (some i) (by simpa)
  · intro z
    exact (congrFun (k z) D.t).trans (t.coord z)
