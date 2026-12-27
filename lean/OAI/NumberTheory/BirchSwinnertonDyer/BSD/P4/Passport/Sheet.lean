module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Topology.UnitInterval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc

/-!
Charts for edges, and adelic bounds on their vertices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport

open Common P2 CategoryTheory AlgebraicGeometry
open scoped Common.Analytic unitInterval

variable {X Y : Sch Qbar}

/-- An affine sheet with an étale coordinate. -/
structure Sheet (X : Sch Qbar) where
  V : Sch Qbar
  [aff : V.Aff]
  φ : V ⟶ X
  z : V ⟶ (GS.Ga Qbar).space
  [etaleφ : Etale φ.scheme.left]
  [etalez : Etale z.scheme.left]

attribute [instance] Sheet.aff Sheet.etaleφ Sheet.etalez

/-- A short crossing at a sector. -/
def Sheet.Crosses (S : Sheet X) (γ : ArchSector) (p q : S.V.pts Qbar)
    (r : ℝ) (f : I → S.V.pt γ.emb.toRingHom) : Prop :=
  Continuous f ∧
  f 0 = S.V.map γ.emb.toRingHom rfl p ∧
  f 1 = S.V.map γ.emb.toRingHom rfl q ∧
  ∀ t u, @dist ℂ _ (S.z.app _ (f t) : ℂ) (S.z.app _ (f u) : ℂ) ≤ r

/-- Sets of points on which all regular functions are adelically bounded. -/
def Safe (s : Set (X.pts Qbar)) : Prop :=
  ∀ a : X.Func, ∃ b : Pole, ∀ x ∈ s, b.Fits (X.eval x a)

namespace Safe

variable {s s' : Set (X.pts Qbar)} {t : Set (Y.pts Qbar)}

lemma mono (h : Safe s) (h' : s' ⊆ s) : Safe s' := by
  intro a
  obtain ⟨b, hb⟩ := h a
  exact ⟨b, fun x hx => hb x (h' hx)⟩

lemma singleton (x : X.pts Qbar) : Safe {x} := by
  intro a
  refine ⟨Pole.growth (X.eval x a), ?_⟩
  rintro _ rfl
  exact Pole.Fits.self _

lemma empty : Safe (∅ : Set (X.pts Qbar)) :=
  fun _ => ⟨0, by simp⟩

lemma union (h : Safe s) (h' : Safe s') : Safe (s ∪ s') := by
  intro a
  obtain ⟨b, hb⟩ := h a
  obtain ⟨c, hc⟩ := h' a
  refine ⟨b ⊔ c, fun x hx => ?_⟩
  rcases hx with hx | hx
  · exact (hb x hx).mono le_sup_left
  · exact (hc x hx).mono le_sup_right

lemma iUnion {ι : Type*} [Finite ι] {s : ι → Set (X.pts Qbar)}
    (h : ∀ i, Safe (s i)) : Safe (⋃ i, s i) := by
  intro a
  choose b hb using fun i => h i a
  obtain ⟨c, hc⟩ := (Set.finite_range b).bddAbove
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
  exact (hb i x hx).mono (hc (Set.mem_range_self i))

lemma of_finite (h : s.Finite) : Safe s := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact empty
  | @insert x s _ _ ih =>
    rw [← Set.singleton_union]
    exact (singleton x).union ih

lemma image (h : Safe s) (f : X ⟶ Y) : Safe (f.app _ '' s) := by
  intro a
  obtain ⟨b, hb⟩ := h (f.pullFun a)
  refine ⟨b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← Sch.eval_pullFun]
  exact hb x hx

open Pole in
lemma preimage [X.Aff] [Y.Aff] (h : Safe t)
    (f : X ⟶ Y) [IsFinite f.scheme.left] : Safe (f.app _ ⁻¹' t) := by
  let := f.pullFun.toRingHom.toAlgebra
  have hfin := (Sch.prop_pullFun f (@IsFinite)).mp inferInstance
  have hf : Module.Finite Y.Func X.Func :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom f.pullFun.toRingHom)).mp hfin
  obtain ⟨B, hB⟩ := hf.fg_top
  classical
  let B' := insert (1 : X.Func) B
  have h1 : 1 ∈ B' := Finset.mem_insert_self ..
  let e (x : X.pts Qbar) := B'.sup' ⟨1, h1⟩ (fun i => growth (X.eval x i))
  -- Pay uniformly up to the growth envelope of the generators.
  have claim (a : X.Func) : ∃ b : Pole, ∀ x ∈ f.app _ ⁻¹' t, (e x + b).Fits (X.eval x a) := by
    have ha : a ∈ Submodule.span Y.Func (B : Set X.Func) := hB ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      refine ⟨0, fun x _ => (Fits.self _).mono ?_⟩
      rw [add_zero]
      exact Finset.le_sup' (fun i => growth (X.eval x i)) (Finset.mem_insert_of_mem ha)
    | zero => exact ⟨0, by simp⟩
    | add a a' _ _ ih ih' =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := ih'
      refine ⟨(b ⊔ c) + Real.log 2 • H, fun x hx => ?_⟩
      rw [map_add, ← add_assoc]
      exact ((hb _ hx).mono (by gcongr; exact le_sup_left)).add
        ((hc _ hx).mono (by gcongr; exact le_sup_right))
    | smul r a _ ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := h r
      refine ⟨c + b, fun x hx => ?_⟩
      change Fits _ (X.eval x (f.pullFun r * a))
      rw [map_mul, Sch.eval_pullFun, add_left_comm]
      exact (hc _ hx).mul (hb _ hx)
  intro a
  choose b hb using fun i => claim (i * a)
  obtain ⟨c', hc⟩ := (B'.finite_toSet.image b).bddAbove
  let c := c' ⊔ 0
  refine ⟨c, fun x hx => ?_⟩
  by_cases ha : X.eval x a = 0
  · simp [ha]
  refine (Fits.self _).mono ?_
  have he : 0 ≤ e x := by
    simpa using (Finset.le_sup' (fun i => growth (X.eval x i)) h1)
  have upper (i : X.Func) (hi : i ∈ B') :
      growth (X.eval x (i * a)) ≤ e x + c :=
    have hbc : b i ≤ c := (hc ⟨i, hi, rfl⟩).trans le_sup_left
    ((hb i x hx).mono (add_le_add le_rfl hbc)).growth_le (add_nonneg he le_sup_right)
  -- Remove the envelope by paying also for products of a with the generators.
  suffices e x ≤ e x + c - growth (X.eval x a) from
    (add_le_add_iff_left (e x)).mp (le_sub_iff_add_le.mp this)
  refine Finset.sup'_le _ _ fun i hi => le_sub_iff_add_le.mpr ?_
  by_cases hi0 : X.eval x i = 0
  · simpa [hi0] using upper 1 h1
  · rw [← growth_mul hi0 ha, ← map_mul]
    exact upper i hi

end Safe

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
