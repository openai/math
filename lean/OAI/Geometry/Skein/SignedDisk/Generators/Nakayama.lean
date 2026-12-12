import OAI.Geometry.Skein.SignedDisk.Generators.PlanarCriterion

/-!
Concentration of specialized homology lifts to the formal sector and gives surjectivity of
specialization.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.TwistedComplex
open WebSector ResolutionCube MovieMap

namespace Specialization

variable {a b : BoundaryDegree}
variable {u v : WebComplexes .formal a b}

local notation "τ" => qDegree 4
local notation "D" => WebComplexes Base.formal a b
variable {d : Degree}

private def termCover (u : D) : BasisFrame (webObject .formal) u :=
  (frameDense_singleton _).pick u

private abbrev termFrame (u : D) : TermFrame u (termCover u).base (termCover u).shift :=
  (termCover u).decomposition

private theorem floor_exists (u v : D) :
    ∃ k : ℤ, ∀ (d) (f : (D).homComplex u v), Homogeneous d f → f ≠ 0 → k ≤ d.2 := by
  let w (p : (termCover v).Index × (termCover u).Index) : ℤ :=
    MinDegree.leastDegree (S := webModel a b) ((termCover u).base p.2) ((termCover v).base p.1) -
      ((termCover u).shift p.2).2 + ((termCover v).shift p.1).2
  obtain ⟨k, hk⟩ := (Set.finite_range w).bddBelow
  refine ⟨k, ?_⟩
  intro d f hf nz
  obtain ⟨i, j, neq⟩ : ∃ i j, component (termFrame u) (termFrame v) i j f ≠ 0 := by
    by_contra! h
    exact nz (component_ext (termFrame u) (termFrame v) (fun _ _ => by rw [h, map_zero]))
  have h := MinDegree.degreeBound (S := webModel a b)
    ((homogeneous_component_iff (termFrame u) (termFrame v)).mp hf i j) neq
  apply (hk (Set.mem_range_self (i, j))).trans
  dsimp [w]; simp only [Prod.snd_sub, Prod.snd_add] at h
  omega

private theorem multiplyParameter {x y : Web a b} {m : x.Matrix y}
    (h : ResolutionCube.Admissible d m) :
    ResolutionCube.Admissible (τ + d) m := by
  refine ⟨?_, h.2.1, ?_⟩
  · simpa [qDegree] using h.1
  intro C _ L i n
  obtain ⟨k, hk⟩ := h.2.2 C L i n
  exact ⟨k+1, by simp only [qDegree, Prod.snd_add]; omega⟩

private theorem t_exists (v : D) :
    ∃ f : (D).homComplex v v, Homogeneous τ f ∧ ∀ i j, blockMatrix (termFrame v)
      (termFrame v) i j f =
      blockMatrix (termFrame v) (termFrame v) i j (unit _ _) := by
  apply blockMatrix_surj
  intro i j
  convert multiplyParameter (blockMatrix_loc (termFrame v) (termFrame v) i j (homogeneous_unit D v)) using 1
  abel

def t (v : D) : (D).homComplex v v := (t_exists v).choose

theorem t_loc (v : D) : Homogeneous τ (t v) := (t_exists v).choose_spec.1

private theorem dot_t (v : D) (i j) :
    blockMatrix (termFrame v) (termFrame v) i j (t v) = blockMatrix (termFrame v) (termFrame v) i j
      (unit _ _) :=
  (t_exists v).choose_spec.2 ..

theorem t_closed (v : D) : ∂₀ (t v) = 0 := by
  apply blockMatrix_ext (termFrame v) (termFrame v) (homogeneous_d (t_loc v)) (Submodule.zero_mem _)
  intro i j
  rw [blockMatrix_d _ _ _ _ (t_loc v), ← d_unit D v, blockMatrix_d _ _ _ _ (homogeneous_unit D v)]
  simp_rw [dot_t]; rfl

private theorem dot_t_mul (f : (D).homComplex u v) (i j) :
    blockMatrix (termFrame u) (termFrame v) i j (t v ⊚₀ f) = blockMatrix (termFrame u)
      (termFrame v) i j f := by
  rw [blockMatrix_mul _ (termFrame v)]
  conv_lhs =>
    arg 2; ext
    rw [dot_t]
  rw [← blockMatrix_mul, CategoryTheory.TwistedComplex.left]

theorem t_mul_inj {f g : (D).homComplex u v} (hf : Homogeneous d f) (hg : Homogeneous d g)
    (h : t v ⊚₀ f = t v ⊚₀ g) : f = g := by
  apply blockMatrix_ext (termFrame u) (termFrame v) hf hg
  intro i j
  rw [← dot_t_mul, h, dot_t_mul]

theorem exact_t {f : (D).homComplex u v} (hf : Homogeneous d f) (z : map reductionFunctor f = 0) :
    ∃ g, Homogeneous (d-τ) g ∧ t v ⊚₀ g = f := by
  obtain ⟨g, hg, he⟩ :=
    blockMatrix_surj (termFrame u) (termFrame v) _ ((reduction_blockMatrix _ _ hf).mp z)
  refine ⟨g, hg, blockMatrix_ext (termFrame u) (termFrame v) ?_ hf (fun i j => by rw [dot_t_mul]; exact he i j)⟩
  simpa using homogeneous_mul (t_loc v) hg

theorem t_mul_diff (g : (D).homComplex u v) : ∂₀ (t v ⊚₀ g) = t v ⊚₀ ∂₀ g := by
  rw [d_mul (t_loc v), t_closed]
  rw [show sign ℂ τ = sign ℂ 0 from rfl, Algebra.BigradedComplex.sign_zero]; simp

local notation "D'" => WebComplexes Base.special a b

private theorem bound {C : Cochain} {f : C} (hf : Homogeneous d f) (h : Represents f 0) :
    ∃ x, Homogeneous (d - step) x ∧ ∂₀ x = f := by
  obtain ⟨_, he⟩ := h
  let p :=
    Morita.primitiveOfEq hf (Submodule.zero_mem _) (he.trans (Cochain.cl_zero C (map_zero _)).symm)
  exact ⟨_, p.degree, p.boundary.trans (sub_zero _)⟩

private theorem sub_boundary {C : Cochain} {f : C} {x : Morita.Cohomology C} (h : Represents f x)
    (g : C) :
    Represents (f - ∂₀ g) x := by
  obtain ⟨hf, rfl⟩ := h
  refine ⟨by rw [map_sub, hf, show ∂₀ (∂₀ g) = 0 from C.dd g, sub_zero], ?_⟩
  symm
  exact (C.cl_eq ..).mpr ⟨g, (sub_sub_cancel ..).symm⟩

private theorem lift_chain {g : (D').homComplex (ResolutionCube.reduce u) (ResolutionCube.reduce v)}
    (hg : Homogeneous d g) :
    ∃ f : (D).homComplex u v, Homogeneous d f ∧ map reductionFunctor f = g := by
  obtain ⟨f, hf⟩ := full_R (termFrame u) (termFrame v) g
  let X := (D).homComplex u v
  let Y := (D').homComplex (ResolutionCube.reduce u) (ResolutionCube.reduce v)
  exact ⟨_, X.cx.mem_component.mpr (X.cx.proj_idempotent ..),
    (X.cx.map_proj Y.cx.toGrading (map reductionFunctor)
      (fun _ _ => homogeneous_map _) d f).trans (by rw [hf]; exact Y.cx.mem_component.mp hg)⟩

def parameterClass (v : D) : HomologyMap v v := Cochain.cl _ (t v) (t_closed v)

private theorem t_mul_cycle {g : (D).homComplex u v} (hg : Homogeneous d g)
    (h : ∂₀ (t v ⊚₀ g) = 0) : ∂₀ g = 0 :=
  t_mul_inj (homogeneous_d hg) (Submodule.zero_mem _) (by rw [map_zero, ← t_mul_diff, h])

theorem lower {x : HomologyMap u v} (hx : Morita.Homogeneous d x) (z : reduceMap x = 0) :
    ∃ y : HomologyMap u v, Morita.Homogeneous (d-τ) y ∧ parameterClass v ⋄ y = x := by
  obtain ⟨f, hf, e⟩ := rep_homogeneous hx
  obtain ⟨t, ht, et⟩ :=
    bound (homogeneous_map reductionFunctor hf) (z ▸ show Represents _
        (reduceMap x) from e.map reductionFunctor)
  obtain ⟨s, hs, es⟩ := lift_chain ht
  have loc : Homogeneous d (f - ∂₀ s) :=
    Submodule.sub_mem _ hf (by simpa using homogeneous_d hs)
  obtain ⟨g, hg, he⟩ := exact_t loc (by rw [map_sub, ← d_map, es, et, sub_self])
  have e' := sub_boundary e s
  rw [← he] at e'
  let y := Cochain.cl _ g (t_mul_cycle hg e'.choose)
  exact ⟨y, Cochain.cl_G _ _ hg, Represents.unique (Represents.mul ⟨_, rfl⟩ ⟨_, rfl⟩) e'⟩

/-- Nonzero class forces specialized nonzero in same h, possibly lower q. -/
theorem bottom {x : HomologyMap u v} (hx : Morita.Homogeneous d x) (nz : x ≠ 0) :
    ∃ e : Degree, e.1 = d.1 ∧ e.2 ≤ d.2 ∧ ∃ y : HomologyMap (ResolutionCube.reduce u)
      (ResolutionCube.reduce v), Morita.Homogeneous e y ∧ y ≠ 0 := by
  obtain ⟨b, hb⟩ := floor_exists u v
  generalize hw : (d.2-b).toNat = w
  induction w using Nat.strong_induction_on generalizing d x with
  | h w ih =>
    by_cases z : reduceMap x = 0
    · obtain ⟨y, hy, ey⟩ := lower hx z
      have ny : y ≠ 0 := by
        intro yt
        exact nz (by rw [← ey, yt, map_zero])
      have pos : b ≤ d.2 - 4 := by
        obtain ⟨f, hf, h⟩ := rep_homogeneous hy
        apply hb (d-τ) f hf
        intro eq
        rw [eq] at h
        exact ny (h.unique ⟨_, Cochain.cl_zero _ (map_zero _)⟩)
      obtain ⟨e, h, g, t⟩ := ih (d.2 - 4 - b).toNat (by omega) hy ny rfl
      simp only [qDegree, Prod.fst_sub, Prod.snd_sub, sub_zero] at h g
      exact ⟨e, h, by omega, t⟩
    exact ⟨d, rfl, le_rfl, reduceMap x, reduceMap_gr hx, z⟩

end Specialization
open Specialization

variable {a b : BoundaryDegree}
variable {u v : WebComplexes .formal a b}

theorem NonnegHom.lift (h : NonnegHom (ResolutionCube.reduce u) (ResolutionCube.reduce v)) :
    NonnegHom u v := by
  intro d f hf nz
  obtain ⟨e, ei, le, _, hg, ng⟩ := bottom hf nz
  exact ⟨ei.symm.trans (h _ _ hg ng).1, (h _ _ hg ng).2.trans le⟩

theorem NonnegHom.inj (h : NonnegHom (ResolutionCube.reduce u) (ResolutionCube.reduce v))
    {f g : HomologyMap u v}
    (hf : Morita.Homogeneous 0 f) (hg : Morita.Homogeneous 0 g) (e : reduceMap f = reduceMap g) :
      f = g := by
  obtain ⟨y, hy, he⟩ :=
    lower (hf.sub hg) ((map_sub (Morita.BundledCategory.StrictFunctor.mapCohomology
            reductionFunctor) _ _).trans
    (sub_eq_zero.mpr e))
  by_cases z : y = 0
  · rw [z, map_zero] at he
    exact sub_eq_zero.mp he.symm
  have w := (h.lift _ _ hy z).2
  simp [qDegree] at w

theorem GradedBrick.lift (h : GradedBrick (ResolutionCube.reduce v)) : GradedBrick v := by
  obtain ⟨nz, k, p⟩ := h
  have e := reduceMap_identityMap v
  change Morita.BundledCategory.StrictFunctor.mapCohomology reductionFunctor
    ((WebComplexes ..).one v) = _ at e
  refine ⟨fun z => nz ?_, k.lift, ?_⟩
  · rw [z, map_zero] at e
    exact e.symm
  intro f hf
  obtain ⟨c, hc⟩ := p _ (reduceMap_gr hf)
  refine ⟨c, k.inj hf ((Morita.IndexedCategory.one_degree ..).smul c) ?_⟩
  change reduceMap f = Morita.BundledCategory.StrictFunctor.mapCohomology reductionFunctor _
  rw [map_smul, hc, e]

end

end OAI.Geometry.Skein.SignedDisk.Generators
