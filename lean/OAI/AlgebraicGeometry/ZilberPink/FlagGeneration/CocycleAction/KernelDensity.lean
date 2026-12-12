module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.Exactness
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.FreeKernel
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.AffineModel
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Loop
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Density of the Betti kernel in the arithmetic kernel
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix
open Curves Jacobi.Route SquareLift

variable {T H : Hall} (f : Pass T H) (x : T.Mark)

abbrev tone : ArithmeticLoops x →* Color := colorHom (base T) _
abbrev Geo := (tone x).ker
abbrev rel : ProPath (T.loc x) (T.loc x) ≃ₜ* Geo x :=
  (exact_hall T).loop _

def verticalComparison : BettiLoops x →* Geo x :=
  (rel x).toMulEquiv.toMonoidHom.comp (ProPath.ofLoop _)

lemma comparison_val (g) : (verticalComparison x g).val = compareLoops x g := sail_of T g

lemma comparison_dense : DenseRange (verticalComparison x) :=
  (rel x).surjective.denseRange.comp ProPath.denseRange_of (rel x).continuous

lemma tone_pa (r) : tone (f.lift x) (pa f x r) = tone x r :=
  color_send ..

lemma ontoA (p : Hom H T) (onto : Function.Surjective (pb f x)) :
    Function.Surjective (pa f x) := by
  let y := f.lift x
  have hit (g : Geo y) : g.val ∈ range (pa f x) := by
    induction g using (comparison_dense y).induction_on with
    | hp => exact (isCompact_range (pa f x).continuous).isClosed.preimage continuous_subtype_val
    | ih a =>
      obtain ⟨b,rfl⟩ := onto a
      exact ⟨compareLoops x b, (pa_sea f x b).trans (comparison_val y _).symm⟩
  intro r
  obtain ⟨q,_⟩ := p.exists_pass
  let z := q.lift y
  let g := pa q y r
  let e := Pair.close x g
  have eq : tone y (pa f x e) = tone y r := by
    rw [tone_pa]
    suffices tone x e = tone z g by exact this.trans (tone_pa ..)
    have w : color (base T) (T.sail (Pair.link x z)) = 1 := color_arch ..
    change color (base T) (((T.sail _).trans g).trans _) = color (base T) g
    rw [color_trans,color_symm,color_trans,w,inv_one,one_mul,mul_one]
  have ok : tone y (r * (pa f x e)⁻¹) = 1 := by rw [map_mul,map_inv,eq,mul_inv_cancel]
  obtain ⟨u,hu⟩ := hit ⟨_,ok⟩
  change pa f x u = r * (pa f x e)⁻¹ at hu
  exact ⟨u * e, by rw [map_mul,hu,inv_mul_cancel_right]⟩

lemma prolong {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (w : BettiLoops x →* G) :
    ∃ W : Geo x →ₜ* G, ∀ g, W (verticalComparison x g) = w g := by
  refine ⟨(ProPath.extendHom w).comp (rel x).symm, fun g => ?_⟩
  change ProPath.extendHom w ((rel x).symm (rel x (ProPath.of g))) = _
  rw [ContinuousMulEquiv.symm_apply_apply,ProPath.extendHom_of]

def deep : C(Ka f x, Geo x) where
  toFun r := ⟨r, by
    change tone x _ = 1
    rw [← tone_pa f,show pa f x r = 1 from r.property,map_one]⟩
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val

lemma deep_sea (g : Kb f x) : deep f x (subSea f x g) = verticalComparison x g :=
  Subtype.ext (comparison_val x _).symm

private lemma via_ret {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (K : Set Y) {J : Type*} (p : J → K) {i : B → X} (hi : DenseRange i)
    {ret : X → Y} (c : Continuous ret)
    (h : ∀ g, ∃ j, (p j).val = ret (i g)) (r : ∀ y : K, ∃ x, ret x = y.val) :
    DenseRange p := by
  intro y
  rw [closure_subtype]
  obtain ⟨x,e⟩ := r y
  change y.val ∈ _
  rw [← e]
  clear e
  induction x using hi.induction_on with
  | hp => exact isClosed_closure.preimage c
  | ih g =>
    obtain ⟨j,eq⟩ := h g
    exact subset_closure ⟨p j,mem_range_self j,eq⟩

lemma jet (s : BettiLoops (f.lift x) →* BettiLoops x) :
    ∃ w : Geo (f.lift x) →ₜ* Geo x, ∀ g, w (verticalComparison _ g) = verticalComparison x (s g) := by
  obtain ⟨W,e⟩ := prolong (f.lift x) ((ProPath.ofLoop _).comp s)
  refine ⟨ContinuousMonoidHom.comp (rel x) W, fun g => ?_⟩
  exact congrArg (rel x) (e g)

private lemma denseAux
    {A A' : Type*} {B B' : Type}
    [Group A] [Group A'] [TopologicalSpace A] [TopologicalSpace A']
    [IsTopologicalGroup A] [Group B] [Group B']
    (a : A →ₜ* A') (b : B →* B')
    {S : Subgroup A} {S' : Subgroup A'}
    (r : B →* S) (r' : B' →* S') (hr : DenseRange r)
    (hr' : ∀ g, a (r g) = r' (b g))
    (ha : ∀ x : S, a x ∈ S')
    (hs : a.toMonoidHom.ker ≤ S)
    (p : b.ker → a.toMonoidHom.ker) (hp : ∀ g, (p g).val = r g)
    (hb : SplitMap b)
    (h : ∀ s : B' →* B, ∃ w : S' →ₜ* S, ∀ g, w (r' g) = r (s g)) :
    DenseRange p := by
  obtain ⟨s,he⟩ := hb
  obtain ⟨w,e⟩ := h s
  let d (x : S) : S' := ⟨a x,ha x⟩
  have cd : Continuous d := continuous_induced_rng.mpr (a.continuous.comp continuous_subtype_val)
  let q (x : S) : A := (x * (w (d x))⁻¹).val
  have cq : Continuous q :=
    continuous_subtype_val.comp (continuous_id.mul (w.continuous.comp cd).inv)
  refine via_ret a.toMonoidHom.ker p hr cq (fun g => ?_) (fun y => ?_)
  · refine ⟨⟨g * (s (b g))⁻¹,?_⟩, ?_⟩
    · change b _ = 1
      rw [map_mul,map_inv,he,mul_inv_cancel]
    · rw [hp]
      dsimp only [q]
      rw [map_mul,map_inv, show d (r _) = r' (b g) from Subtype.ext (hr' g), e]
  · let z : S := ⟨y,hs y.property⟩
    refine ⟨z, ?_⟩
    unfold q
    rw [show d z = 1 from Subtype.ext y.property,map_one,inv_one,mul_one]

lemma dense (h : SplitMap (pb f x)) : DenseRange (subSea f x) :=
  denseAux (pa f x) (pb f x) (verticalComparison x) (verticalComparison (f.lift x)) (comparison_dense x)
    (fun g => by rw [comparison_val,comparison_val,pa_sea]) (fun r => (tone_pa f x r).trans r.property)
    (fun r hr => (deep f x ⟨r,hr⟩).property)
    (subSea f x) (fun g => (comparison_val x g.val).symm) h (jet f x)

private lemma extend {n : Type} [DecidableEq n] [Fintype n] (ρ : BettiLoops x →* Matrix n n ℚ)
    (h : ∀ g, IntegralMatrix ℤ (ρ g)) :
    ∃ L : C(Ka f x, Matrix n n ℚ_[2]), ∀ g : Kb f x,
      L (subSea f x g) = (ρ g).map (algebraMap ℚ ℚ_[2]) := by
  obtain ⟨w,e⟩ := IntegralMatrix.lift (S := ℤ_[2]) (fun _ _ he => Subtype.ext he)
    ((algebraMap ℚ ℚ_[2]).mapMatrix.toMonoidHom.comp ρ) (fun g => (h g).dyad)

  let : CompactSpace (Matrix n n ℤ_[2]) := inferInstanceAs (CompactSpace (n → n → ℤ_[2]))
  let : TotallyDisconnectedSpace (Matrix n n ℤ_[2]) :=
    inferInstanceAs (TotallyDisconnectedSpace (n → n → ℤ_[2]))
  have : TotallyDisconnectedSpace (GL n ℤ_[2]) :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn (fun _ _ => Units.ext)
       (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨W,g⟩ := prolong x w
  have cv : Continuous (fun A : GL n ℤ_[2] => A.val) := Units.continuous_val
  let u : C(GL n ℤ_[2],Matrix n n ℚ_[2]) := ⟨fun A => A.val.map (algebraMap ℤ_[2] ℚ_[2]),
    continuous_matrix fun i j => continuous_subtype_val.comp (cv.matrix_elem i j)⟩
  refine ⟨u.comp (W.toContinuousMap.comp (deep f x)), fun k => ?_⟩
  change u (W (deep f x _)) = _
  rw [deep_sea,g]
  exact e k

public theorem sound {A : Type} [Finite A]
    (D : SquareLift f.pt A) (p : Hom H T) : ∃ x, Sound f x A := by
  obtain ⟨v,w⟩ := D.free H.a
  obtain ⟨x,rfl⟩ := T.surjective v
  have go {y} (e : f.pt (T.loc x) = y) :
      SplitMap (FundamentalGroup.mapOfEq f.pt e) ∧
      Nonempty ((FundamentalGroup.mapOfEq f.pt e).ker ≃* FreeGroup A) := by
    subst y
    have eq : FundamentalGroup.mapOfEq f.pt (rfl (a := f.pt (T.loc x))) =
        FundamentalGroup.map f.pt (T.loc x) := MonoidHom.ext fun g => by
      rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    rw [eq]
    exact w
  obtain ⟨sp,fr⟩ := go (f.loc_lift x).symm
  have sur : Function.Surjective (pb f x) := fun g => ⟨_,sp.choose_spec g⟩
  exact ⟨x,D.loopExact,fr,sur,ontoA f x p sur,dense f x sp,extend f x⟩
