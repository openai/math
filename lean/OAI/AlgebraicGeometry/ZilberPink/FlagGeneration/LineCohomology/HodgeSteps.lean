module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Forms

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Step filtration through the fiberVariation

Read LaurentComplex.step via the coefficient flags. In particular Griffiths
induces the step condition for D.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

variable (L : Line G n)
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

-- adaptation level: independent of the whole fiberVariation, from LineCohomology.Glass.Dry branch
lemma View.branch (x : Y) :
    ∃ y, FiberVariation.Branch V.z y (V.z x) ∧ y (V.z x) = x := by
  obtain ⟨e, hx, he⟩ := V.lh x
  have ht := e.map_source hx
  rw [he]
  exact ⟨e.symm, ⟨e.symm.continuousAt ht, e.eventually_right_inverse ht⟩, e.left_inv hx⟩

lemma View.ext_z {f g : LP ℂ} (e : ∀ y, laurentEval (V.z y) f = laurentEval (V.z y) g) :
    f = g :=
  sub_eq_zero.mp (laurentEval_zero (s := Set.range V.z) (by simpa using V.finite.infinite_compl)
    (by rintro _ ⟨y,rfl⟩; exact V.nz y)
    (by rintro _ ⟨y,rfl⟩; rw [map_sub,e,sub_self]))

namespace Line

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma bell_face (y x) :
    L.bell V y x = (L.V.P (V.see y)).val *ᵥ evalColumn (V.z y) ((L.page p).face x) := by
  rw [bell_eq, LaurentComplex.face_eq, evalColumn_mat, mulVec_mulVec]
  have e : ((L.fiberVariation V).P y).val = _ := L.split_P _ (V.base y) (V.coord y)
  have m : (L.page p).s.val.map (laurentEval (V.z y)) = (L.rack p).S.val.map (·.eval (V.z y)) :=
    Matrix.ext fun _ _ => laurentEval_poly (V.nz y) _
  rw [m,e]

lemma bell_mem {x j} {y} :
    L.bell V y x ∈ (L.fiberVariation V).F y j ↔
      ∀ i, (L.page p).grade i < j → laurentEval (V.z y) ((L.page p).face x i) = 0 := by
  rw [bell_face]
  exact mulVec_mem_push_iff (F := OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration L.V.grade) (Units.isUnit _)

lemma bell_step {x j} :
    x ∈ (L.page p).step j ↔ ∀ y, L.bell V y x ∈ (L.fiberVariation V).F y j := by
  simp_rw [LaurentComplex.mem_step',bell_mem]
  exact ⟨fun h _ i hi => by rw [h _ hi,map_zero],
    fun h i hi => V.ext_z fun y => by rw [map_zero,h y i hi]⟩

lemma bell_step_surj {y j} {v} (hv : v ∈ (L.fiberVariation V).F y j) :
    ∃ x ∈ (L.page p).step j, L.bell V y x = v := by
  obtain ⟨u,hu,rfl⟩ := hv
  refine ⟨(L.page p).face.symm (C ∘ u),
    (L.page p).face_mem.mpr (mem_std.mpr fun i hi => ?_),?_⟩
  · rw [Function.comp_apply, hu i hi, map_zero]
  · rw [bell_face,LinearEquiv.apply_symm_apply, show evalColumn (V.z y) (C ∘ u) = u from
        funext fun _ => laurentEval_C _ _]; rfl

lemma note_mem {x j y} :
    L.note V y x ∈ (L.fiberVariation V).F y j ↔ L.bell V y x ∈ (L.fiberVariation V).F y j := by
  rw [note_eq, Submodule.smul_mem_iff _ (inv_ne_zero (V.mem y))]

lemma note_step {x j} :
    x ∈ (L.page p).step j ↔ ∀ y, L.note V y x ∈ (L.fiberVariation V).F y j := by
  simp_rw [note_mem]; exact L.bell_step V

lemma note_ext {x x'} (e : ∀ y, L.note V y x = L.note V y x') : x = x' := by
  funext i
  refine V.ext_z fun y => ?_
  specialize e y
  rw [note_eq,note_eq,bell_eq,bell_eq] at e
  exact congrFun (mulVec_injective_of_isUnit (Units.isUnit _)
    (smul_right_injective _ (inv_ne_zero (V.mem y)) e)) i

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
include V

lemma D_step {x j} (hx : x ∈ (L.page p).step j) :
    (L.page p).D x ∈ (L.page p).step (j-1) := by
  rw [L.bell_step V] at hx
  apply (L.note_step V).mpr
  intro y
  obtain ⟨b,e,ey⟩ := V.branch y
  rw [← ey]
  exact transverse h.coeff (V.branch_glow e).toGlass (h.der_bell V e x)
    (Eventually.of_forall fun _ => hx _)
