module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PIDDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Subdivision

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
## Comparison between ordinary cubical cohomology and Betti

The quotient modulo locally zero is a QI (quasi-isomorphism).
Uses small chains (subdivision) and Whitehead PID.

* `q_qi`
-/

open Topology

namespace Shape

variable {X Y : Type} {S : Shape X} {T : Shape Y} {f : X → Y}
variable (M : Type) [AddCommGroup M]

instance ch_free (S : Shape X) : Module.Free ℤ S.ch := by
  classical
  let ι := Σ n, S.Cube n
  let l : S.ch →+ (ι →₀ ℤ) := chainLift fun n c => Finsupp.single ⟨n,c⟩ 1
  let p := Finsupp.linearCombination ℤ fun i : ι => i.2.gen
  have e : Function.LeftInverse p l := by
    intro x
    induction x using chain_ind with
    | gen n c =>
      by_cases h : Degen c
      · simp [c.gen_zero h]
      · unfold l; rw [chainLift_gen _ _ (by intro; contradiction)]; simp [p]
    | _ => simp [*]
  exact free_of_injective l.toIntLinearMap e.injective

theorem pull_of_qi (hf : S.Map T f) (h : (mapCh hf).QI) : (rPull hf M).QI :=
  h.dualMap M

/-- Quasi-isomorphism when target small cubes lift and map is injective. -/
theorem small_qi [TopologicalSpace Y] (hT : T.Map (space Y) id)
    (hf : S.Map T f) (hi : Function.Injective f)
    (h : ∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∀ n (c : T.Cube n), Set.range c ⊆ U → ∃ x, mapCh hf x = c.gen) :
    (mapCh hf).QI := by
  have inj := mapCh_injective hf hi
  rw [DG.Hom.qi_iff, DG.Hom.H_injective_iff, DG.Hom.H_surjective_iff]
  constructor
  · rintro x _ ⟨y,hy⟩
    obtain ⟨w,z,hz⟩ := small_resolve hT hf h hy.symm
    exact ⟨z, inj (by rw [← DG.Hom.d_apply₀, hz]; simp [hy])⟩
  · intro y hy
    obtain ⟨w,x,hx⟩ := small_resolve hT hf h ((map_zero _).trans hy.symm)
    refine ⟨x, (mapCh hf).cycle_of inj ?_, w, ?_⟩
    · simp [DG.Cycle,hx,hy.eq]
    · rw [hx]; abel

variable [TopologicalSpace X] {ι : Type}

theorem small_map_qi (hS : S.Map (space X) id)
    (U : ι → Set X) (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) :
    (mapCh (S.small_map U)).QI := by
  refine small_qi hS _ Function.injective_id fun x => ?_
  obtain ⟨i,hi⟩ := hU x
  obtain ⟨v,hv,o,e⟩ := mem_nhds_iff.mp hi
  refine ⟨v,o,e,fun n c hc => ?_⟩
  let d : (S.small U).Cube n := ⟨c, c.good, i, hc.trans hv⟩
  exact ⟨_,mapCh_gen (S.small_map U) d⟩

variable {M}

omit [TopologicalSpace X] in
theorem rPull_small_eq_zero (U : ι → Set X) {a : S.raw M} :
    rPull (S.small_map U) M a = 0 ↔ ∀ i, rZeroOn (U i) a := by
  constructor
  · intro h i; refine rZeroOn_iff.mpr fun n c hc => ?_
    let d : (S.small U).Cube n := ⟨c,c.good,i,hc⟩
    have := DFunLike.congr_fun h d.gen
    rw [rPull_apply,mapCh_gen] at this
    exact this
  · intro h; refine raw_ext fun n c => ?_
    rw [rPull_apply,mapCh_gen]
    obtain ⟨i,hi⟩ := c.good.2
    exact (h i).gen _ hi

theorem cq_small_eq_zero {a : S.raw M} :
    S.cq M a = 0 ↔ ∃ U : X → Set X, (∀ x, U x ∈ 𝓝 x) ∧ rPull (S.small_map U) M a = 0 := by
  simp only [cq_eq_zero, rZeroNear, rPull_small_eq_zero, Classical.skolem, forall_and]

variable (M)

theorem cq_boundary_of_local (hS : S.Map (space X) id)
    (a : S.raw M) (ha : (S.raw M).Cycle a) (hz : S.cq M a = 0) :
    (S.raw M).Boundary a := by
  obtain ⟨U,hU,h⟩ := cq_small_eq_zero.mp hz
  have qi := pull_of_qi M _ (small_map_qi hS U (fun x => ⟨_,hU x⟩))
  exact (DG.Hom.H_injective_iff _).mp qi.injective a ha (h ▸ DG.boundary_zero _)

theorem cq_lift_cycle (hS : S.Map (space X) id)
    (b : S.co M) (hb : (S.co M).Cycle b) :
    ∃ a, (S.raw M).Cycle a ∧ S.cq M a = b := by
  obtain ⟨a,rfl⟩ := S.cq_surjective M b
  rw [DG.Cycle,DG.Hom.d_apply₀] at hb
  obtain ⟨U,hU,h⟩ := cq_small_eq_zero.mp hb
  have qi := pull_of_qi M _ (small_map_qi hS U (fun x => ⟨_,hU x⟩))
  rw [← DG.Hom.d_apply₀] at h
  obtain ⟨c,hc,d,e⟩ := (DG.Hom.H_surjective_iff _).mp qi.surjective _ h
  obtain ⟨v,rfl⟩ := rPull_surjective (S.small_map U) M Function.injective_id d
  refine ⟨c + (S.raw M).d v,hc.add (DG.cycle_d ..),?_⟩
  rw [← sub_eq_zero, ← map_sub, cq_small_eq_zero]
  refine ⟨U,hU,?_⟩
  rw [map_sub,map_add,← DG.Hom.d_apply₀,e]
  abel

theorem cq_qi (hS : S.Map (space X) id) : (S.cq M).QI := by
  rw [DG.Hom.qi_iff, DG.Hom.H_injective_iff, DG.Hom.H_surjective_iff]
  constructor
  · rintro a ha ⟨b,e⟩
    obtain ⟨c,rfl⟩ := S.cq_surjective M b
    have h := cq_boundary_of_local M hS _ (ha.sub (DG.cycle_d _ c))
      (by rw [map_sub,← DG.Hom.d_apply₀,e,sub_self])
    simpa using h.add (DG.boundary_d _ c)
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := cq_lift_cycle M hS b hb
    exact ⟨a,ha, by simp⟩

end Shape

variable {X Y Z : Type} {n : ℕ}
variable {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Ordinary cochains compute Betti. -/
theorem q_qi (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    (q X M).QI :=
  Shape.cq_qi M .id

theorem q_lift_cycle (b : Co X M) (hb : (Co X M).Cycle b) :
    ∃ a, (Raw X M).Cycle a ∧ q X M a = b :=
  Shape.cq_lift_cycle M .id b hb

/-- Induced map on cohomology from ordinary cochains. -/
abbrev bQ (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :=
  (q X M).H

theorem bQ_bijective (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    Function.Bijective (bQ X M) :=
  q_qi X M

theorem bQ_linear (X : Type) [TopologicalSpace X]
    (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (bQ X M).Linear R :=
  (q_linear X M R).H

@[simp] theorem bPull_bQ (hf : Continuous f) (a) :
    bPull hf M (bQ Y M a) = bQ X M ((Shape.rPull (space_map hf) M).H a) := by
  obtain ⟨_,_,rfl⟩ := (Raw Y M).exists_cl a
  simp

@[simp] theorem bCoeff_bQ (u : M →+ N) (a) :
    bCoeff X u (bQ X M a) = bQ X N (((space X).rCoeff u).H a) := by
  obtain ⟨_,_,rfl⟩ := (Raw X M).exists_cl a
  simp

@[simp] theorem bCupWith_bQ (p : M →+ N →+ L) (a b) :
    bCupWith X p (bQ X M a) (bQ X N b) = bQ X L (((space X).rCupWith p).H a b) := by
  obtain ⟨_,_,rfl⟩ := (Raw X M).exists_cl a
  obtain ⟨_,_,rfl⟩ := (Raw X N).exists_cl b
  simp

theorem bCnst_eq_bQ (m : M) :
    bCnst X M m = bQ X M ((Raw X M).cl _ (Shape.cycle_rCnst _ m)) := by
  simp [cl_cnst]

theorem exists_bQ_cl (b : Betti X M) :
    ∃ a ha, bQ X M ((Raw X M).cl a ha) = b := by
  obtain ⟨a,rfl⟩ := (q_qi X M).surjective b
  obtain ⟨_,_,rfl⟩ := (Raw X M).exists_cl a
  exact ⟨_,_,rfl⟩

theorem exists_bQ_cl_deg {i} {b : Betti X M} (hb : (Betti X M).Deg i b) :
    ∃ a ha, (Raw X M).Deg i a ∧ bQ X M ((Raw X M).cl a ha) = b := by
  obtain ⟨a,ha,e⟩ := exists_bQ_cl b
  refine ⟨_,ha.part i,DG.deg_part ..,?_⟩
  rw [← DG.part_cl ha, ← DG.Hom.part_apply₀,e,hb.eq]

/-! Evaluation on integral cycles. -/

variable (X M)

/-- Evaluation on homology. -/
@[no_expose]
def bEval : (Betti X M).Hom ((Ch X).H.dual M) :=
  ((Ch X).evalH ℤ M).comp ((bQ X M).inverse₀ (bQ_bijective X M))

theorem bEval_linear (R : Type) [CommRing R] [Module R M] : (bEval X M).Linear R :=
  ((Ch X).evalH_linear R ℤ M).comp ((bQ_linear X M R).inverse _)

theorem bEval_surjective : Function.Surjective (bEval X M) :=
  ((Ch X).surjective_evalH ℤ M).comp ((bQ X M).bijective_inverse _).surjective

theorem bEval_bijective [Module.Free ℤ (Ch X).H] :
    Function.Bijective (bEval X M) :=
  ((Ch X).bijective_evalH ℤ M).comp ((bQ X M).bijective_inverse _)

variable {X M}

theorem bEval_bQ_cl (a ha z hz) :
    bEval X M (bQ X M ((Raw X M).cl a ha)) ((Ch X).cl z hz) = a z := by
  rw [bEval, DG.Hom.comp_apply,DG.Hom.inverse₀_apply,DG.evalH_cl]

@[simp] theorem bEval_cl_q (a ha z hz) :
    bEval X M ((Co X M).cl (q X M a) ((q X M).cycle ha)) ((Ch X).cl z hz) = a z := by
  rw [← DG.Hom.H_cl _ _ ha,bEval_bQ_cl]

theorem bEval_bPull (hf : Continuous f) (a z) :
    bEval X M (bPull hf M a) z = bEval Y M a ((push hf).H z) := by
  obtain ⟨_,_,rfl⟩ := exists_bQ_cl a
  obtain ⟨_,_,rfl⟩ := (Ch X).exists_cl z
  rw [bPull_bQ, DG.Hom.H_cl,bEval_bQ_cl,(push hf).H_cl,bEval_bQ_cl]
  rfl

theorem bEval_bCoeff (u : M →+ N) (a z) :
    bEval X N (bCoeff X u a) z = u (bEval X M a z) := by
  obtain ⟨_,_,rfl⟩ := exists_bQ_cl a
  obtain ⟨_,_,rfl⟩ := (Ch X).exists_cl z
  rw [bCoeff_bQ, DG.Hom.H_cl,bEval_bQ_cl,bEval_bQ_cl]
  rfl

theorem Shape.cPull_qi_iff {S : Shape X} {T : Shape Y}
    (hS : S.Map (space X) id) (hT : T.Map (space Y) id)
    (hf : S.CMap T f) (M : Type) [AddCommGroup M] :
    (Shape.cPull hf M).QI ↔ (Shape.rPull hf.map M).QI := by
  have e : (Shape.cPull hf M).comp (T.cq M) =
      (S.cq M).comp (Shape.rPull hf.map M) := by ext; simp
  rw [← (Shape.cq_qi M hT).comp_right_iff, e, (Shape.cq_qi M hS).comp_left_iff]

theorem pull_qi_iff_raw (hf : Continuous f) (M : Type) [AddCommGroup M] :
    (pull hf M).QI ↔ (Shape.rPull (space_map hf) M).QI :=
  Shape.cPull_qi_iff .id .id (space_cMap hf) M

theorem pull_qi_of_push (hf : Continuous f) (h : (push hf).QI)
    (M : Type) [AddCommGroup M] : (pull hf M).QI :=
  (pull_qi_iff_raw hf M).mpr (Shape.pull_of_qi M _ h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
