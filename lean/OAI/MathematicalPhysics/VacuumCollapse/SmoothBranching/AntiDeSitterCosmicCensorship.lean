module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TopologyGeneric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reflect
public import Mathlib

/-!
# Smooth future crossing near anti-de Sitter space

We express the marking in stereographic coordinates. The comparison below
preserves the initial forms, their spatial jets and the observer's first exit.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Coordinates

open scoped ContDiff Matrix Topology

/-! ## Reflecting boundary in stereographic coordinates -/

open sph in
/-- Stereographic inverse as a point of the unit sphere. -/
def spherePoint {n : ℕ} (b : Bool) (y : V n) : Points n := ⟨param b y, by
  have hs : sign b * sign b = 1 := by
    cases b
    · exact (neg_one_mul (-1 : ℝ)).trans (neg_neg _)
    · exact one_mul _
  have hp : 0 < 1 + y ⬝ᵥ y :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
  have hf : factor y * (1 + y ⬝ᵥ y) = 2 := div_mul_cancel₀ _ hp.ne'
  delta param
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  change (factor y • y) ⬝ᵥ (factor y • y) + _ = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination factor y * hf + (factor y - 1)^2 * hs⟩

abbrev WallCylinder := ℝ × sph.Points 2

instance : Nonempty (sph.Points 2) := ⟨spherePoint true 0⟩

def cylMap (q : WallCylinder) : V 4 := tx q.1 q.2.1

def coords (p q : WallCylinder) : V 3 :=
  vprod 1 2 ((fun _ => q.1), sph.proj (sph.side p.2) q.2.1)

def uncoords (p : WallCylinder) (y : V 3) : WallCylinder :=
  let u := (vprod 1 2).symm y
  (u.1 default, spherePoint (sph.side p.2) u.2)

def cylJac (M : Mfd 4) (f : WallCylinder → M) (q : WallCylinder) : Mat 4 3 :=
  (matCL 4 3).symm (fderiv ℝ (M.chart (f q) ∘ f ∘ uncoords q) (coords q q))

/-- Cylinder metric −dt² + the round metric on the unit sphere. -/
def cylMetric (q : WallCylinder) : Mat 3 3 :=
  pull (bg (cylMap q)) (cylJac (flat 4) cylMap q)

def cylCdOn (M : Mfd 4) (k : ℕ∞ω) (f : WallCylinder → M) (D : Set WallCylinder) : Prop :=
  ∀ x ∈ D, ContinuousWithinAt f D x ∧
    ∀ (p : WallCylinder) (q : M), sph.denom (sph.side p.2) x.2.1 ≠ 0 →
      f x ∈ (M.chart q).source →
      ContDiffWithinAt ℝ k (M.chart q ∘ f ∘ uncoords p) (uncoords p ⁻¹' D) (coords p x)

structure Wall (M : Mfd 4) where
  h : Lor M
  Ω : M → ℝ
  mark : M → WallCylinder

section

variable {M N : Mfd 4} (W : Wall M)

namespace Wall

def g : Lor M := ⟨fun x => (W.h.cone x).scale (if 0 < W.Ω x then (W.Ω x ^ 2)⁻¹ else 1)⟩

def face (U : Set M) : Set M := {x ∈ U | W.Ω x = 0}

abbrev Open (U : Set M) : Prop := RelOpen U {x | 0 ≤ W.Ω x}

structure Basic (k : ℕ∞ω) (U : Set M) : Prop where
  low : 2 ≤ k
  high : k ≤ ∞
  isOpen : W.Open U
  regularNear : ∃ O, U ⊆ O ∧ W.h.Regular k O
  cdNear : CdNear M line k W.Ω U
  transverse : ∀ x ∈ W.face U, jac M line W.Ω x ≠ 0

structure IsParam (k : ℕ∞ω) (U : Set M) (D : Set WallCylinder) (f : WallCylinder → M) : Prop where
  isOpen : IsOpen D
  maps : MapsTo f D (W.face U)
  mark : ∀ q ∈ D, W.mark (f q) = q
  cdCoords : cylCdOn M k f D
  conformalCoords : ∀ q ∈ D, ∃ a : ℝ, 0 < a ∧ pull (W.h.mat (f q)) (cylJac M f q) = a • cylMetric q
  timeCoords : ∀ q ∈ D, W.h.time (f q) (cylJac M f q *ᵥ Pi.single 0 1)

structure Dirichlet (k : ℕ∞ω) (U : Set M) : Prop extends W.Basic k U where
  param_exists : ∀ x ∈ W.face U, ∃ D f, W.IsParam k U D f ∧ x ∈ f '' D

structure Local (k : ℕ∞ω) (U : Set M) : Prop extends W.Dirichlet k U where
  einstein : W.g.Einstein (-3) k (interior U)

structure Good (k : ℕ∞ω) (U : Set M) : Prop extends W.Local k U where
  injOn : InjOn W.mark (W.face U)

structure Imm (X : Wall N) (k : ℕ∞ω) (U : Set M) (V : Set N) (f : M → N) : Prop where
  cdNear : CdNear M N (k + 1) f U
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0
  phys : W.g.LocalIso X.g k (interior U) (interior V) f
  face : MapsTo f (W.face U) (X.face V)
  mark : EqOn (X.mark ∘ f) W.mark (W.face U)

structure Emb (X : Wall N) (k : ℕ∞ω) (U : Set M) (V : Set N) (f : M → N) : Prop
    extends W.Imm X k U V f where
  injOn : InjOn f U

end Wall

end

section

variable {M : Mfd 4} (W : Wall M)

namespace Wall

def data (σ : V 3 → M) : IData where
  h := (interior disk).indicator (W.g.first (flat 3) σ)
  k := (interior disk).indicator (W.g.dataK (flat 3) σ)

structure Slice (U : Set M) (σ : V 3 → M) : Prop where
  cdNear : CdNear (flat 3) M ∞ σ disk
  spacelike : ∀ x ∈ disk, (W.h.first (flat 3) σ x).PosDef
  maps : MapsTo σ disk U
  boundary : ∀ x : sph.Points 2, σ x.1 ∈ W.face U
  mark : ∀ x : sph.Points 2, W.mark (σ x.1) = (0, x)
  injOn : InjOn σ disk

structure Dev (U : Set M) (σ : V 3 → M) : Prop extends W.Good ∞ U where
  slice : W.Slice U σ
  cauchy : W.h.Cauchy U (σ '' disk)

structure MG (U : Set M) (σ : V 3 → M) : Prop extends W.Dev U σ where
  terminal {M' : Mfd 4} {W' : Wall M'} {U' : Set M'} {σ' : V 3 → M'} :
    W'.Dev U' σ' → W'.data σ' = W.data σ →
    ∃ f, W'.Emb W ∞ U' U f ∧ EqOn (f ∘ σ') σ disk

end Wall

end

abbrev Rep := V 4 → Mat 4 4

section

variable (a : Rep)

namespace Rep

def wall : Wall (flat 4) where
  h := Lor.ofSlice a
  Ω := defZ
  mark := Function.invFun cylMap

def data : IData := a.wall.data (tx 0)

open scoped Matrix.Norms.Elementwise

structure Adapted : Prop where
  spacelike : ∀ x ∈ disk, (a.wall.h.first (flat 3) (tx 0) x).PosDef
  time : ∀ p ∈ sheet, a.wall.h.time p (tx 1 0)

structure Compatible : Prop extends a.Adapted where
  regular : ∃ U, sheet ⊆ U ∧ a.wall.Dirichlet ∞ U
  formal : ∀ x ∈ interior disk, ∀ j : ℕ,
    iteratedFDeriv ℝ j ((flat 4).ricci a.wall.g.mat + (3:ℝ) • a.wall.g.mat) (tx 0 x) = 0

end Rep

end

def Admissible (d : IData) : Prop :=
  ∃ a : Rep, a.Compatible ∧ a.data = d

/-! ## Reflecting developments -/

structure Universe where
  M : Mfd 4
  W : Wall M
  U : Set M
  σ : V 3 → M

section

variable (X : Universe)

namespace Universe

abbrev h := X.W.h

abbrev g := X.W.g

abbrev phys := interior X.U

abbrev data := X.W.data X.σ

abbrev MG := X.W.MG X.U X.σ

def baseSlice (x : V 3) : X.M :=
  X.σ ((Real.sqrt (1 + x ⬝ᵥ x))⁻¹ • x)

end Universe

end

section

open scoped Matrix.Norms.Elementwise UniformConvergence

/-! ## Uniform convergence of all compactified spatial jets -/

structure Datum where
  data : IData
  admissible : Admissible data

def forms (d : Datum) (x : V 3) : Mat 3 3 × Mat 3 3 :=
  (defZ (tx 0 x)) ^ 2 • (d.data.h x, d.data.k x)

def spatialJets (d : Datum) (j : ℕ) :
    interior disk →ᵤ (V 3 [×j]→L[ℝ] (Mat 3 3 × Mat 3 3)) :=
  UniformFun.ofFun fun x => iteratedFDeriv ℝ j (forms d) x.val

instance : UniformSpace Datum := .comap spatialJets inferInstance

end

namespace Datum

/-! ## Smooth extension and the nonresiduality theorem -/

def HasCrossing (d : Datum) : Prop :=
  ∃ X : Universe, X.MG ∧ X.data = d.data ∧
    ∃ D : Set X.M, X.W.Good ∞ D ∧ IsConnected D ∧ X.h.StronglyCausal D ∧
      X.U ⊆ D ∧ X.h.PastSet D X.U ∧ (interior D \ X.U).Nonempty ∧
      ∃ l, ∃ t > (0 : ℝ),
        let p := X.g.launch X.baseSlice l
        X.g.Lives (interior D) p t ∧
        (∀ s ∈ Ico 0 t, X.g.pos (interior D) p s ∈ X.phys) ∧
        X.g.pos (interior D) p t ∉ X.phys

end Datum

/-- Inside every open neighborhood of empty AdS, some nonempty open set of
compatible data admits smooth future crossing. The data without such a crossing
do not form a residual set in that neighborhood. -/
def NonResidual : Prop :=
  ∃ empty : Datum, empty.data = Rep.data bg ∧ ∀ O : Set Datum, IsOpen O → empty ∈ O →
    (∃ S ⊆ O, IsOpen S ∧ S.Nonempty ∧ ∀ d ∈ S, d.HasCrossing) ∧
    {x : O | ¬ x.val.HasCrossing} ∉ residual O

/-! ## Comparison with the bundled cylinder -/

namespace Wall

variable {M : Mfd 4} {W : Wall M} {k : ℕ∞ω} {U : Set M} {σ : V 3 → M}

private def bundled (W : Wall M) : ADS.Wall M := ⟨W.h, W.Ω, W.mark⟩

private lemma param_iff {D : Set WallCylinder} {f : WallCylinder → M} :
    W.IsParam k U D f ↔ W.bundled.IsParam k U D f := by
  constructor
  · intro h
    refine ⟨h.isOpen, h.maps, h.mark, ?_, h.conformalCoords, h.timeCoords⟩
    intro x hx
    obtain ⟨hc, hd⟩ := h.cdCoords x hx
    exact ⟨hc, fun p q hp hq => hd p q hp.1.2 hq⟩
  · intro h
    refine ⟨h.isOpen, h.maps, h.mark, ?_, h.conformal, h.time⟩
    intro x hx
    obtain ⟨hc, hd⟩ := h.cd x hx
    exact ⟨hc, fun p q hp hq => hd p q ⟨⟨trivial, hp⟩, trivial⟩ hq⟩

private lemma dirichlet_iff : W.Dirichlet k U ↔ W.bundled.Dirichlet k U := by
  constructor <;> intro h
  · refine ⟨⟨h.low, h.high, h.isOpen, h.regularNear, h.cdNear, h.transverse⟩, ?_⟩
    intro x hx
    obtain ⟨D, f, hf, hx⟩ := h.param_exists x hx
    exact ⟨D, f, param_iff.mp hf, hx⟩
  · refine ⟨⟨h.low, h.high, h.isOpen, h.regularNear, h.cdNear, h.transverse⟩, ?_⟩
    intro x hx
    obtain ⟨D, f, hf, hx⟩ := h.param_exists x hx
    exact ⟨D, f, param_iff.mpr hf, hx⟩

private lemma good_iff : W.Good k U ↔ W.bundled.Good k U :=
  ⟨fun h => ⟨⟨dirichlet_iff.mp h.toDirichlet, h.einstein⟩, h.injOn⟩,
   fun h => ⟨⟨dirichlet_iff.mpr h.toDirichlet, h.einstein⟩, h.injOn⟩⟩

private lemma dev_iff : W.Dev U σ ↔ W.bundled.Dev U σ := by
  constructor <;> intro h
  · obtain ⟨a, b, c, d, e, f⟩ := h.slice
    exact ⟨good_iff.mp h.toGood, ⟨a, b, c, d, e, f⟩, h.cauchy⟩
  · obtain ⟨a, b, c, d, e, f⟩ := h.slice
    exact ⟨good_iff.mpr h.toGood, ⟨a, b, c, d, e, f⟩, h.cauchy⟩

private lemma of_mg (h : W.bundled.MG U σ) : W.MG U σ := by
  refine ⟨dev_iff.mpr h.toDev, ?_⟩
  intro M' W' U' σ' hd he
  obtain ⟨f, hf, hs⟩ := h.terminal (dev_iff.mp hd) he
  exact ⟨f, ⟨⟨hf.cdNear, hf.det, hf.phys, hf.face, hf.mark⟩, hf.injOn⟩, hs⟩

end Wall

private lemma admissible_iff {d : IData} : Admissible d ↔ d.Admissible := by
  constructor <;> rintro ⟨a, h, ha⟩
  · obtain ⟨U, hU, hw⟩ := h.regular
    exact ⟨a, ⟨⟨h.spacelike, h.time⟩, ⟨U, hU, Wall.dirichlet_iff.mp hw⟩, h.formal⟩, ha⟩
  · obtain ⟨U, hU, hw⟩ := h.regular
    exact ⟨a, ⟨⟨h.spacelike, h.time⟩, ⟨U, hU, Wall.dirichlet_iff.mpr hw⟩, h.formal⟩, ha⟩

/-- The underlying data and every compactified spatial jet are unchanged. -/
private def dataHomeo : Geo.Datum ≃ₜ Datum where
  toFun d := ⟨d.data, admissible_iff.mpr d.admissible⟩
  invFun d := ⟨d.data, admissible_iff.mp d.admissible⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_le_induced]
    unfold instUniformSpaceDatum Geo.instUniformSpaceDatum
    rw [UniformSpace.toTopologicalSpace_comap, UniformSpace.toTopologicalSpace_comap,
      induced_compose]
    exact le_rfl
  continuous_invFun := by
    rw [continuous_iff_le_induced]
    unfold instUniformSpaceDatum Geo.instUniformSpaceDatum
    rw [UniformSpace.toTopologicalSpace_comap, UniformSpace.toTopologicalSpace_comap,
      induced_compose]
    exact le_rfl

private lemma crossing {d : Geo.Datum} (hc : d.HasCrossing) : (dataHomeo d).HasCrossing := by
  obtain ⟨X, hmg, he, D, hd, hconn, hcausal, hsub, hpast, hne, _, l, t, h⟩ := hc
  let Y : Universe := ⟨X.M, ⟨X.W.h, X.W.Ω, X.W.mark⟩, X.U, X.σ⟩
  exact ⟨Y, Wall.of_mg hmg, he, D, Wall.good_iff.mpr hd, hconn, hcausal, hsub, hpast, hne,
    l, t, h.pos, h.lives, h.before, h.outside⟩

theorem nonResidual : NonResidual := by
  obtain ⟨empty, he, h⟩ := ADS.nonResidual
  refine ⟨dataHomeo empty, he, fun O ho h₀ => ?_⟩
  obtain ⟨⟨S, hs, hopen, hne, hc⟩, hn⟩ :=
    h (dataHomeo ⁻¹' O) (ho.preimage dataHomeo.continuous) h₀
  constructor
  · refine ⟨dataHomeo '' S, image_subset_iff.mpr hs, dataHomeo.isOpenMap S hopen,
      hne.image _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact crossing (hc x hx)
  · intro hr
    let e : (dataHomeo ⁻¹' O) ≃ₜ O := dataHomeo.subtype (fun _ => Iff.rfl)
    rw [← e.residual_map_eq] at hr
    exact hn (mem_of_superset (mem_map.mp hr) fun _ hx hy => hx (crossing hy))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Coordinates
