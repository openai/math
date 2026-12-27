module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ArrowRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank

/-!
## Closure of standard operators

Upgrade the ring of standard operators to a real algebra, using inverse graph
to get rational scalars followed by cost closure. Record sequential closure
for both rank and cost.

Also record a route to standardness by restricting to a dense subgroup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Support
open Probe Probe.RAb Vol Vol.Ban Filter Topology

open scoped ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts in
theorem LocalPP.admits_inverse
    {C : Type*} [Category* C] [Abelian C] [SharedCat.SubobjectComplete C]
    {X : C} (P : LocalPP X) {f g : X ⟶ X} (hf : P.Admits f)
    (h₁ : f ≫ g = 𝟙 _) (h₂ : g ≫ f = 𝟙 _) : P.Admits g := by
  let w : Wiring Bool Bool := fun j ↦ some (false,!j)
  have eq : graphMap f ≫ w.run X = f ≫ graphMap g := by
    ext j
    rw [Category.assoc, Wiring.run_π]
    cases j <;> simp [w, Wiring.read, h₁]
  have : IsIso f := ⟨g,h₁,h₂⟩
  have h := P.wire _ (w.wired X) hf
  rw [graphRel, ← Subobject.image_comp, eq, Subobject.image_comp] at h
  have e : Subobject.push f ⊤ = Subobject.pull (inv f) ⊤ := Subobject.push_iso (asIso f) _
  rw [← Subobject.push_top, e, Subobject.pull_top, Subobject.push_top] at h
  exact h

universe u
variable {P : Probe.{u}} [P.Saturated] {W : Ban ℝ P}

namespace Kit
variable (k : Kit W) {f g : End W}

theorem operator_inverse (hf : k.Operator f) (h₁ : f*g = 1) (h₂ : g*f = 1) :
    k.Operator g :=
  k.localPP.admits_inverse hf
    (congrArg (fun x : End W ↦ x.coeHom.hom) h₂)
    (congrArg (fun x : End W ↦ x.coeHom.hom) h₁)

theorem operator_natCast_inv (n : ℕ) :
    k.Operator (algebraMap ℝ (End W) (n:ℝ)⁻¹) := by
  obtain rfl|hn := n.eq_zero_or_pos
  · simpa using (k.mem_operators 0).mp k.operators.zero_mem
  have h : k.Operator (algebraMap ℝ (End W) (n:ℝ)) := by
    rw [map_natCast]; exact natCast_mem k.operators _
  apply k.operator_inverse h
  · rw [← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  · rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]

theorem operator_rat (q : ℚ) : k.Operator (algebraMap ℝ (End W) (q:ℝ)) := by
  rw [Rat.cast_def, div_eq_mul_inv, map_mul, map_intCast]
  exact k.operators.mul_mem (intCast_mem _ _) (k.operator_natCast_inv _)

theorem operator_isClosed :
    IsClosed {f : W ⟶ W | k.Operator (End.of f)} := by
  rw [isClosed_iff_frequently]
  intro f hf
  apply k.operator_cost
  intro t ε hε
  have he : Tendsto (fun g ↦ ocost (g - f) t) (𝓝 f) (𝓝 0) :=
    (tendsto_iff_ocost.mp tendsto_id) _
  obtain ⟨g,hg,h⟩ := (hf.and_eventually (he.eventually (ge_mem_nhds hε))).exists
  refine ⟨End.of g,hg,?_⟩
  rw [← neg_sub, ocost_neg]
  exact h

theorem operator_real (a : ℝ) : k.Operator (algebraMap ℝ (End W) a) :=
  Rat.denseRange_cast.induction_on a
    (k.operator_isClosed.preimage continuous_cost_smul_id)
    k.operator_rat

def algebra : Subalgebra ℝ (End W) where
  __ := k.operators
  algebraMap_mem' := k.operator_real

theorem operator_seq_cost {s : ℕ → End W} (hs : ∀ n, k.Operator (s n))
    (h : Tendsto (fun n ↦ (s n).coeHom) atTop (𝓝 f.coeHom)) : k.Operator f :=
  k.operator_isClosed.mem_of_tendsto h (Eventually.of_forall hs)

theorem operator_seq_rank (hW : W.Finite)
    {s : ℕ → End W} (hs : ∀ n, k.Operator (s n))
    (h : Tendsto (fun n ↦ arrowRank (s n - f).coeHom) atTop (𝓝 0)) : k.Operator f := by
  apply k.operator_rank
  intro ε hε
  have h' := (ENNReal.tendsto_ofReal h)
  rw [ENNReal.ofReal_zero] at h'
  obtain ⟨n,hn⟩ := (h'.eventually (ge_mem_nhds hε)).exists
  refine ⟨_,hs n,?_⟩
  rw [← ENNReal.ofReal_toReal (rk_ne_top hW _), rk_toReal_eq_dim_image hW]
  change ENNReal.ofReal (arrowRank (f.coeHom - (s n).coeHom)) ≤ _
  rw [arrowRank_sub_comm hW]
  exact hn

variable {I : Type} [Finite I]

theorem standard_push_scalar (r : ℝ)
    {A : Subobject (W.pow I).obj} (hc : (W.pow I).gauge.IsClosed A)
    (h : (k.atArity I).Standard A.part) :
    (k.atArity I).Standard (A.push ((W.pow I).scalar r)).part := by
  classical
  refine k.standard_push ((W.pow I).action r) ?_ hc h
  intro i j
  rw [action_eq_smul]
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  by_cases e : i = j
  · subst i
    simp
    exact k.operator_real r
  · simp [e]
    exact k.algebra.zero_mem

open Tuple

/-- Standardness of an operator from its graph restricted to `L` whose scaled
copies have dense union. -/
theorem operator_dense {L : W.obj.Part}
    (hd : ∀ {s}, W.gauge.Closed s → (∀ r, L.image (W.scalar r) ≤ s) → ⊤ ≤ s)
    {A : Subobject (W.pow Bool).obj} (he : A.part = L.image (pair f.coeHom).hom)
    (hc : (W.pow Bool).gauge.IsClosed A)
    (h : (k.atArity Bool).Standard A.part) : k.Operator f := by
  let X := W.pow Bool
  let B (r) := A.push (X.scalar r)
  let p := pair f.coeHom
  have e (r) : (B r).part = (L.image (W.scalar r)).image p.hom := by
    dsimp only [B]
    rw [Subobject.part_push, he, ← Part.image_comp, ← Part.image_comp, p.comm]
  have closed : X.gauge.Closed (graph f.coeHom).part := k.localPP.closed_graphRel _
  have hle : (⨆ r, B r) ≤ graph f.coeHom := by
    refine iSup_le fun r ↦ ?_
    rw [← Subobject.part_le_iff, e, graph_eq, Subobject.part_image]
    exact Part.image_mono _ le_top
  have heq : X.gauge.cl (⨆ r, B r).part = (graph f.coeHom).part := by
    refine le_antisymm (closed.cl_le_iff.mpr (Subobject.part_le_iff.mpr hle)) ?_
    rw [graph_eq, Subobject.part_image, Part.image_le_iff_le_preimage]
    refine hd ((X.gauge.closed_cl _).preimage (Ban.continuous _)) fun r ↦ ?_
    rw [← Part.image_le_iff_le_preimage, ← e]
    exact (Subobject.part_le_iff.mpr (le_iSup B r)).trans (X.gauge.le_cl _)
  change (k.atArity Bool).Standard (graph f.coeHom).part
  rw [← heq, Tables.standard_cl]
  exact Tables.standard_subobject_iSup _ (fun r ↦ k.standard_push_scalar r hc h)

end Kit

/-! ### Coordinates of relations -/

namespace Power
omit [P.Saturated]
variable {X Y : P.RAb} {I : Type} [Finite I]

def coords (R : Subobject (Power X I)) : (Tuple X I).Part := (tupleRel R).part

theorem coords_le {R S : Subobject (Power X I)} : coords R ≤ coords S ↔ R ≤ S :=
  Subobject.part_le_iff.trans tupleRel.le_iff_le

theorem coords_injective : Function.Injective (@coords P X I _) :=
  fun _ _ e ↦ le_antisymm (coords_le.mp e.le) (coords_le.mp e.ge)

theorem coords_push (R : Subobject (Power X I)) (f : X ⟶ Y) :
    coords (R.push (powerMap I f)) = (coords R).image (piMap (fun _ ↦ f)) := by
  rw [coords, tupleRel_push, tupleMap_powerMap, Subobject.part_push]
  rfl

theorem coords_pull (R : Subobject (Power Y I)) (f : X ⟶ Y) :
    coords (R.pull (powerMap I f)) = (coords R).preimage (piMap (fun _ ↦ f)) := by
  rw [coords, tupleRel_pull, tupleMap_powerMap, Subobject.part_pull]
  rfl

theorem coords_top : coords (⊤ : Subobject (Power X I)) = ⊤ := by
  simp [coords]

theorem coords_iInf {ι : Sort*} (F : ι → Subobject (Power X I)) :
    coords (⨅ i, F i) = ⨅ i, coords (F i) := by
  rw [coords, map_iInf, Subobject.part_iInf]
  rfl

def graphPair (f : X ⟶ X) : X ⟶ Tuple X Bool :=
  piLift (fun i ↦ if i then f else 𝟙 _)

instance (f : X ⟶ X) : Mono (graphPair f) :=
  mono_of_mono_fac (show graphPair f ≫ proj _ false = 𝟙 _ from rfl)

theorem coords_graphRel (f : X ⟶ X) :
    coords (graphRel f) = Part.image ⊤ (graphPair f) := by
  have h : graphMap f ≫ (tupleIso X Bool).hom = graphPair f := by
    refine RAb.pi_ext fun i ↦ ?_
    rw [Category.assoc, tupleIso_hom_proj, graphMap_π]
    cases i <;> rfl
  simp [coords, graphRel, tupleRel, ← Subobject.image_comp, h, Subobject.part_image]

theorem coords_graphRel_apply (f : X ⟶ X) {U} (z : Tuple X Bool U) :
    coords (graphRel f) z ↔ f (z false) = z true := by
  rw [coords_graphRel, Part.image_apply_of_mono]
  constructor
  · rintro ⟨x,_,rfl⟩; rfl
  · exact fun h ↦ ⟨z false,trivial,funext (fun | false => rfl | true => h)⟩

end Power
end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
