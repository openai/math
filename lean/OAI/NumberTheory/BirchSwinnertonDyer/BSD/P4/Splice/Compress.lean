module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CommSq.HCart
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.TowerFill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy

/-!
# Compression map and homotopy cartesian square
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open P3.Paired
open SharedCat FM

variable {C : Type*} [Category* C] [Abelian C]

variable {I : Type} [Finite I] {A : Lines I C} {p : I}

instance : PreservesFiniteLimits (air C) := ⟨fun _ _ _ => by unfold air; infer_instance⟩
instance : PreservesFiniteColimits (air C) := ⟨fun _ _ _ => by unfold air; infer_instance⟩

namespace Press
variable (s : Press A p)

lemma square : CommSq ((air C).map s.fin) ((air C).map s.emb)
    ((air C).map s.pin) ((air C).map s.loc) :=
  ⟨by rw [← Functor.map_comp, ← Functor.map_comp, s.fin_pin]⟩

lemma Coverage.hCart {s : Press A p} (h : s.Coverage) : s.square.HCart := by
  let := h.epi
  rw [← CommSq.hCart_flip_iff]
  refine ((s.square.flip.hCart_iff_cokernel (𝟙 _)
    ((IsSES.kernel s.out).map (air C))
    ((IsSES.cokernel s.pin).map (air C)) ?_)).mpr inferInstance
  rw [comp_id, ← Functor.map_comp]
  rfl

open Strict

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

def plumbParts (X : Plumb I C) : Parts X.L X.P where
  ι := X.incl
  π := X.proj
  ι_π := biproduct.ι_π_self _
  ι_π_ne := biproduct.ι_π_ne _
  sum_id := by
    let := Fintype.ofFinite I
    exact ⟨_, biproduct.total⟩

lemma tot_fin_π (X : Plumb I C) (i) : X.tot.fin ≫ (plumbParts X).π i = X.fin i :=
  biproduct.lift_π _ _

/-- Quotienting away-local lanes. -/
def compress : A.plumb.P ⟶ (air C).obj s.T :=
  (plumbParts _).diag (s.parts.map (air C)) (fun i => (air C).map (s.π i))

@[reassoc] lemma compress_pin :
    A.plumb.incl p ≫ s.compress = (air C).map s.pin := by
  rw [pin, Functor.map_comp]
  exact (plumbParts _).ι_diag ..

@[reassoc] lemma compress_loc :
    A.plumb.tot.fin ≫ s.compress = (air C).map s.loc := by
  apply (s.parts.map (air C)).π_ext
  intro i
  rw [assoc, compress, Parts.diag_π, ← assoc, tot_fin_π]
  change (air C).map (A.fin i) ≫ _ = _ ≫ (air C).map _
  rw [← Functor.map_comp, ← Functor.map_comp, s.loc_π]

open _root_.HomologicalComplex HomologicalComplex

omit [Finite I] in
lemma qi_diag {X Y : I → CochainComplex C ℤ} {K L : CochainComplex C ℤ}
    (k : Parts X K) (l : Parts Y L) (f : ∀ i, X i ⟶ Y i)
    (h : ∀ i, QuasiIso (f i)) : QuasiIso (k.diag l f) := by
  rw [quasiIso_iff]
  intro n
  let H := homologyFunctor C (ComplexShape.up ℤ) n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let e (i) : ((X i).homology n) ≅ ((Y i).homology n) :=
    @asIso _ _ _ _ (homologyMap (f i) n)
      ((quasiIsoAt_iff_isIso_homologyMap ..).mp ((quasiIso_iff _).mp (h i) n))
  refine (k.map H).isIso_diag (l.map H) e (fun i => ?_)
  change H.map (k.ι i) ≫ H.map (k.diag l f) = H.map (f i) ≫ H.map (l.ι i)
  rw [← H.map_comp, ← H.map_comp, Parts.ι_diag]

/-- Away conditions are acyclic. -/
def Light : Prop :=
  ∀ q ≠ p, ((air C).obj (s.stable q).restrict).Acyclic

variable {s}

omit [Finite I] in
lemma Light.qi_π (h : s.Light) (q) : QuasiIso ((air C).map (s.π q)) := by
  by_cases e : q = p
  · subst q
    let := s.iso_π
    infer_instance
  · exact ((IsSES.cokernel _).map (air C)).quasiIso_g_iff.mpr (h _ e)

lemma Light.compress (h : s.Light) : QuasiIso s.compress :=
  qi_diag _ _ _ h.qi_π

end Press

open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

lemma acyclic_air (X : Pair C ℤ) (h : X.complex.Acyclic) :
    ((air C).obj X).Acyclic := by
  intro i
  rw [exactAt_iff_isZero_homology]
  let e := asIso (down.cohom X.complex i _ rfl)
  exact ((exactAt_iff_isZero_homology ..).mp (h (i+1))).of_iso e

section
variable {X : Pair C ℤ} {U : ℕ → ∀ i, Subobject (X.R i)}

/-- The perturbation improves the depth, which is complete. -/
structure Evaporates (X : Pair C ℤ) (U : ℕ → ∀ i, Subobject (X.R i)) : Prop where
  fill (i) : Fill (fun n => U n i)
  pass (n : ℕ) : Pass (X.blocks - Blocks.basic X.R) (U n) (U (n+1))

lemma Evaporates.anti (h : Evaporates X U) : Antitone U :=
  fun _ _ l i => (h.fill i).anti l

lemma Evaporates.stable (h : Evaporates X U) (n) : Stable X (U n) :=
  ((h.pass n).mono_right (h.anti (Nat.le_succ _))).of_sub_basic le_rfl

variable [HasCountableLimits C] [CountableAB4Star C]

lemma Evaporates.acyclic (h : Evaporates X U) {V : ∀ i, Subobject (X.R i)}
    (v : Stable X V) (e : V = U 0) :
    ((air C).obj v.restrict).Acyclic := by
  subst V
  have : ∀ i, IsIso (v.restrict.blocks.p i) := by
    intro i
    refine (h.fill i).neumann (X.blocks.p i) (fun n => ?_) (v.pass.p i)
    rw [← neg_sub]
    exact ((h.pass n).p i).neg
  exact acyclic_air _ (v.restrict.acyclic _)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice
