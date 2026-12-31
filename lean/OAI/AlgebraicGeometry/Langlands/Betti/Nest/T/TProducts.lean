module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.Product
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.THomotopy
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Pi

/-! # The product condition for T on compact manifolds -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.T

open EtaleTheory Function Set Topology TopologicalSpace

variable (X : Type) [TopologicalSpace X] (A : ℕ → Ab)

private abbrev family := fun i : ULift.{1} ℕ => T X (A i.down)

private def compare : (T X (pi A)).Hom (Cx.pi (family X A)) :=
  Cx.Pi.lift (fun i => coeff X (proj A i.down))

private lemma compare_H (n x i) :
    Cx.Pi.H n ((compare X A).H n x) i = (coeff X (proj A i.down)).H n x := by
  induction x using Cx.induction; rfl

private lemma products_of_qi (h : ∀ A, (compare X A).QI) : Products X := by
  intro A n
  constructor
  · intro x y e
    refine (h A n).1 ((Cx.Pi.H_bijective n).1 (funext fun i => ?_))
    rw [compare_H, compare_H]
    exact congrFun e _
  · intro x
    obtain ⟨y, e⟩ := (Cx.Pi.H_bijective (A := family X A) n).2 (fun i => x i.down)
    obtain ⟨z, rfl⟩ := (h A n).2 y
    exact ⟨z, funext fun i => (compare_H _ _ _ _ ⟨i⟩).symm.trans (congrFun e _)⟩

private lemma contractible_qi [T2Space X] [CompactSpace X] [ContractibleSpace X] :
    (compare X A).QI := by
  intro n
  cases n with
  | zero =>
    have u (a i) : Cx.Pi.H 0 ((compare X A).H 0 (unit X (pi A) a)) i =
        unit X _ (a i.down) := by
      rw [compare_H, coeff_unit]
      rfl
    constructor
    · intro x y e
      obtain ⟨a, rfl⟩ := unit_surj x
      obtain ⟨b, rfl⟩ := unit_surj y
      refine congrArg _ (funext fun i => ?_)
      exact unit_inj X ((u a ⟨i⟩).symm.trans (by rw [e, u]))
    · intro x
      choose a ha using fun i => unit_surj (Cx.Pi.H 0 x ⟨i⟩)
      exact ⟨_, (Cx.Pi.H_bijective _).1 (funext fun i => (u a i).trans (ha _))⟩
  | succ n =>
    constructor
    · exact fun x y _ => (contractible x).trans (contractible y).symm
    · exact fun x => ⟨0, (Cx.Pi.H_bijective _).1 (funext fun _ =>
        (contractible _).trans (contractible _).symm)⟩

variable {X} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  {f : Y → X} {g : Z → Y}

private def across (cf : Continuous f) :
    (Cx.pi (family X A)).Hom (Cx.pi (family Y A)) :=
  Cx.Pi.map (fun i => pull (A i.down) cf)

private lemma compare_natural (cf : Continuous f) (n x) :
    (compare Y A).f n ((pull (pi A) cf).f n x) =
      (across A cf).f n ((compare X A).f n x) :=
  funext fun i => congrArg (fun m => m.f n x) (pull_coeff cf (proj A i.down)).symm

private lemma natural_H (cf : Continuous f) (n x) :
    (compare Y A).H n ((pull (pi A) cf).H n x) =
      (across A cf).H n ((compare X A).H n x) :=
  Cx.comm_H (compare_natural A cf) n x

private lemma across_comp (cf : Continuous f) (cg : Continuous g) (n x) :
    (across A cg).H n ((across A cf).H n x) =
      (across A (cf.comp cg)).H n x := by
  induction x using Cx.induction
  exact Cx.cls_congr _ (funext fun _ => pull_pull_f cf cg _)

variable (X)

private def allPort : Port X where
  obj U := Cx.pi (family U A)
  res h := across A (c_in h)
  id U i _ := funext fun _ => (port X _).id U i _
  comp h k i _ := funext fun _ => (port X _).comp h k i _

private def uPort : (port X (pi A)).Hom (allPort X A) where
  app U := compare U A
  nat h := compare_natural A (c_in h)

private lemma allGood : (allPort X A).Good := by
  rw [Port.good_iff]
  intro i
  have p (j : ULift.{1} ℕ) : (port X (A j.down)).Fine i := (Port.good_iff _).mp good i
  constructor
  · exact ⟨fun _ _ => funext fun j => (p j).empty.allEq _ _⟩
  · intro U V x y h k
    exact funext fun j => (p j).sep (U := U) (V := V) _ _ (congrFun h j) (congrFun k j)
  · intro U V x y h
    choose z hz kz using fun j =>
      (p j).glue (U := U) (V := V) (x j) (y j) (congrFun h j)
    exact ⟨z, funext hz, funext kz⟩
  · intro U V z
    choose x y h using fun j => (p j).split (U := U) (V := V) (z j)
    exact ⟨x, y, funext h⟩

variable {X} [PlotSpace X] [Nice X]

private lemma factor {x : X} {U : Opens X} (hx : x ∈ U) :
    ∃ K : Set X, K ⊆ U ∧ (compare K A).QI ∧ ∃ V : Opens X, x ∈ V ∧ (V : Set X) ⊆ K := by
  obtain ⟨K, hk, s, h, h'⟩ := box x _ (U.isOpen.mem_nhds hx)
  have := isCompact_iff_compactSpace.mp h
  obtain ⟨V, k, o, hx⟩ := mem_nhds_iff.mp hk
  exact ⟨K, s, contractible_qi _ _, ⟨V, o⟩, hx, k⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma local_qi (x : X) : (uPort X A).QINear {x} := by
  constructor
  · intro n U hu y e
    change (compare (U : Set X) A).H n y = 0 at e
    obtain ⟨K, s, q, V, hx, t⟩ := factor A (hu rfl)
    refine ⟨V, t.trans s, singleton_subset_iff.mpr hx,
      (pull_pull (continuous_inclusion s) (continuous_inclusion t) y).symm.trans ?_⟩
    have z : (pull (pi A) (continuous_inclusion s)).H n y = 0 :=
      (q n).1 (by rw [natural_H, e, map_zero, map_zero])
    rw [z, map_zero]
    rfl
  · intro n U hu y
    obtain ⟨K, s, q, V, hx, t⟩ := factor A (hu rfl)
    obtain ⟨z, e⟩ := (q n).2 ((across A (continuous_inclusion s)).H n y)
    refine ⟨V, t.trans s, singleton_subset_iff.mpr hx, _,
      (natural_H A (continuous_inclusion t) n z).trans ?_⟩
    rw [e, across_comp]
    rfl

/-- For product coefficients use compact MV; the comparison
is locally a quasi-isomorphism thanks to a neighborhood basis
of compact contractible sets. -/
theorem products [CompactSpace X] : Products X := by
  apply products_of_qi
  intro A n
  have q : (compare (univ : Set X) A).QI :=
    (uPort X A).qi_compact good (allGood X A) (local_qi A)
  let e := (Homeomorph.Set.univ X).symm
  have t : (across A e.continuous).QI := Cx.Pi.qi _ (fun _ => pull_qi e)
  apply ((pull_qi (A := pi A) e n).of_comp_iff _).mp
  have d : ((compare X A).H n) ∘ (pull (pi A) e.continuous).H n =
      ((across A e.continuous).H n) ∘ (compare _ A).H n :=
    funext (natural_H A e.continuous n)
  rw [d]
  exact (t n).comp (q n)

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.T
