module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Etale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
import Mathlib.Topology.Homotopy.Lifting

/-!
Archimedean geometry of the tower.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Topology Filter AlgebraicGeometry

open scoped BSD.Common.Analytic
open Propagation Sch
namespace Tower
variable (T : Tower) (σ : Emb) (n : ℕ+)


attribute [local instance] Sch.proper_curve Sch.smooth_dim_curve Tower.j_open

public lemma compactC : CompactSpace (T.C.pt σ) :=
  T.C.compactSpace_pt_of_universallyClosed σ

public lemma hausC : T2Space (T.C.pt σ) := T.C.t2Space_pt σ

public lemma compactX : CompactSpace ((T.X n).pt σ) :=
  (T.X n).compactSpace_pt_of_universallyClosed σ

public lemma dimC : SmoothOfRelativeDimension 1 T.C.scheme.hom := T.C.smooth_dim_curve

public lemma sepO : IsSeparated T.O.scheme.hom := by
  rw [← Over.w T.j.scheme]
  infer_instance

public lemma dimO : SmoothOfRelativeDimension 1 T.O.scheme.hom := by
  rw [← Over.w T.j.scheme]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (_ ≫ _))

local notation "ψ" => fiberSnd
local notation "ι" => fiberFst

local instance openFst : IsOpenImmersion (ι (T.p n) T.j).scheme.left :=
  MorphismProperty.of_isPullback (fiberSquare ..).scheme.flip T.j_open

local instance etale : Etale (ψ (T.p n) T.j).scheme.left := by
  apply ((T.p n).etale_iff (ψ _ _) (ι _ _) T.j (by infer_instance) T.j_open (fiberSquare ..).pb.w).mpr
  intro x
  exact T.pram n _ _ x.prop

local instance proper : IsProper (ψ (T.p n) T.j).scheme.left := by
  apply MorphismProperty.of_isPullback (fiberSquare ..).scheme
  have : IsProper ((T.p n).scheme.left ≫ T.C.scheme.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp _ T.C.scheme.hom

attribute [local instance] sepO

-- As in OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.NatHom.Covering, proper is enough here.
lemma proper_cov {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    {g : A → B} (hp : IsProperMap g) (hl : IsLocalHomeomorph g) :
    IsCoveringMap g := by
  intro y
  have h (x) (_ : x ∈ g ⁻¹' {y}) : ∃ φ : OpenPartialHomeomorph A B, x ∈ φ.source ∧ φ = g := by
    obtain ⟨φ,hx,e⟩ := hl x
    exact ⟨φ,hx,e.symm⟩
  refine hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph ?_ h
  exact (hp.isCompact_preimage isCompact_singleton).finite
    (.of_openPartialHomeomorph _ (Set.Subset.refl _) h)

public lemma cov : IsCoveringMap ((ψ (T.p n) T.j).app σ) := by
  have : IsSeparated (fiberProd (T.p n) T.j).scheme.hom := by
    rw [← Over.w (ψ (T.p n) T.j).scheme]; infer_instance
  have := (fiberProd (T.p n) T.j).t2Space_pt σ
  exact proper_cov ((ψ (T.p n) T.j).isProperMap_app σ) ((ψ (T.p n) T.j).isLocalHomeomorph_app σ)

section
variable {T σ n} {C : Scene T} {A : C.Access σ} {g g' : C.D → (T.X n).pt σ}

@[expose] public def pair (h : A.Lift g) (y : C.D) : (fiberProd (T.p n) T.j).pt σ :=
  ⟨⟨g y,A.π y⟩, h.2 y⟩

public lemma continuous_pair (h : A.Lift g) : Continuous (pair h) :=
  ((ι _ _).isOpenEmbedding_app σ).isEmbedding.continuous_iff.mpr h.1

public lemma unique (h : A.Lift g) (h' : A.Lift g') {x} (hx : g x = g' x) : g = g' := by
  have e : pair h = pair h' :=
    (T.cov σ n).eq_of_comp_eq (continuous_pair h) (continuous_pair h') rfl x
      (Subtype.ext (Prod.ext hx rfl))
  exact congrArg (fun f => (ι _ _).app σ ∘ f) e

public lemma lift_analytic (h : A.Lift g) {d : ℂ → C.D} {z : ℂ} (hc : ContinuousAt d z)
    (hd : T.O.AnalyticPtAt (A.π ∘ d) z) : (T.X n).AnalyticPtAt (g ∘ d) z := by
  have hf := (ψ _ _).analyticPtAt_of_etale ((continuous_pair h).continuousAt.comp hc) hd
  exact hf.app (ι _ _)

public lemma thru {U : DivTable T} {M : C.Mark U}
    (h : A.Visits M) (a : U.Index n) :
    ∃ g, A.Lift g ∧ g (M.d a.base 0) = (T.X n).map σ rfl a.pt := by
  let x := M.d a.base 0
  have hx : (T.p n).app σ ((T.X n).map σ rfl a.pt) = T.j.app σ (A.π x) := by
    rw [show A.π x = _ from h a.base,(T.p n).naturality,T.j.naturality]
    exact congrArg _ a.over
  let y : (fiberProd (T.p n) T.j).pt σ := ⟨⟨_,_⟩,hx⟩
  obtain ⟨g,⟨hg,e⟩,_⟩ := (T.cov σ n).existsUnique_continuousMap_lifts ⟨A.π,A.cont⟩ x y rfl
  let f := (ι (T.p n) T.j).app σ
  refine ⟨f ∘ g,⟨((ι _ _).continuous_app σ).comp g.continuous,fun z => ?_⟩, congrArg f hg⟩
  exact (g z).prop.trans (congrArg _ (congrFun e z))

end

local instance jbc : IsOpenImmersion (T.j.bc σ).scheme.left :=
  MorphismProperty.of_isPullback (isPullback_bcProj T.j σ).flip T.j_open

local instance smoothO : Smooth T.O.scheme.hom :=
  letI := T.dimO; SmoothOfRelativeDimension.smooth 1 _

public lemma finite_compl (x : T.O.pt σ) : (range (T.j.app σ))ᶜ.Finite :=
  Sch.finite_compl_range (T.j.bc σ) x

public lemma path (x : T.O.pt σ) : PathConnectedSpace (T.O.pt σ) := by
  have := (T.C.toSch.bc σ).integral_curve
  have : Nonempty (T.O.bc σ).scheme.left :=
    ⟨(T.O.bc σ).support (f:=RingHom.id ℂ) x⟩
  have := (T.j.bc σ).scheme.left.isOpenEmbedding.irreducibleSpace
  have : LocallyOfFiniteType (T.O.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (T.O.isPullback_bc σ) inferInstance
  have : ConnectedSpace (T.O.pt σ) := Sch.connected_complex (T.O.bc σ)
  exact T.O.pathConnected_pt σ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Tower
