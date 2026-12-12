import Mathlib.Analysis.Convex.Contractible
import OAI.AlgebraicTopology.NatChainComplex.EulerCharacteristic
import OAI.AlgebraicTopology.SingularHomology.Chains

/-!
Small chains give excision and the chain comparison underlying the Mayer–Vietoris sequence.
Applications compute the homology of punctured Euclidean spaces and the Euler characteristic of
unions.
-/

/-! ## Small, excision for relative groups -/

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open Set Function _root_.Topology TopologicalSpace Filter NatChainComplex NatChainComplex.Subcomplex
  BarycentricSubdivision
universe u v w
variable {k : Type u} [CommRing k] {X : Type v} {Y : Type w}
 [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {A B : Set X}

lemma iteratedHomotopy_preserves (t : ℕ) {A : Subcomplex (chain k X)} (a : MapsInto A A subdivision)
    (b : homotopy.Preserves A A) :
    (iteratedHomotopy t).Preserves A A := by
 induction t with
 | zero =>
   intro n x hx; rw [Submodule.mem_comap]

   change (0 : Chains k X n→ₗ[k] Chains k X (n+1)) x ∈ _
   rw [LinearMap.zero_apply]; exact A.S.zero_mem
 | succ t ih =>
   intro n x hx; rw [Submodule.mem_comap]; change (iteratedHomotopy t).l x+homotopy.l ((iterate t).f x) ∈ _
   exact A.S.add_mem (ih _ hx) (b _ (iterate_mapsInto a t n hx))

def coverSubcomplex (k : Type u) [CommRing k] (A B : Set X) :=
  (subspaceChains k A).plus (subspaceChains k B)

abbrev fullSubcomplex (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] :=
  subspaceChains k (Set.univ : Set X)

lemma coverSubcomplex_le (A B : Set X) :
    IsSubcomplexOf (coverSubcomplex k A B) (subspaceChains k (A∪B)) :=
  fun n => sup_le (subspaceChains_mono subset_union_left n)
    (subspaceChains_mono subset_union_right n)

lemma mem_coverSubcomplex_iff (A B : Set X) (x : Chains k X n) :
    x ∈ (coverSubcomplex k A B).S ↔ ∃ a, SupportedOn A a ∧ ∃ b, SupportedOn B b ∧ a+b = x :=
  mem_plus (subspaceChains k A) _

variable (h : A∪B ⊆ interior A∪interior B)

lemma acyclicQuotient_cover (h : A∪B ⊆ interior A∪interior B) :
    AcyclicQuotient (coverSubcomplex k A B) (subspaceChains k (A∪B)) := by
  refine ⟨coverSubcomplex_le _ _, fun {n x} p c => ?_⟩
  obtain ⟨t, F⟩ := (SmallChains.eventually_small (subspaceChains_mono h _ p)).exists
  have V :=
    iteratedHomotopy_preserves t (A := coverSubcomplex k A B) (subdivision_mapsInto_sum
        (subdivision_mapsInto A) (subdivision_mapsInto B)) (homotopy_preserves_sum
        (homotopy_preserves A) (homotopy_preserves B))
  refine ⟨(iteratedHomotopy t).l x, iteratedHomotopy_preserves t (subdivision_mapsInto _)
      (homotopy_preserves _) _ p, ?_⟩
  cases n with
  | zero => exact (show x-(chain k X).d ((iteratedHomotopy t).l x) = (iterate t).f x by rw [←(iteratedHomotopy t).comm_zero, show (Hom.id _).f (A:=chain k X) x=x from rfl, sub_sub_cancel]).symm ▸ F
  | succ n =>
    have e :
        x-(iterate t).f x = (chain k X).d ((iteratedHomotopy t).l x)+(iteratedHomotopy t).l
          ((chain k X).d x) :=
      (iteratedHomotopy t).comm_succ x
    rw [show x-(chain k X).d ((iteratedHomotopy t).l x) = (iteratedHomotopy t).l ((chain k X).d x)+(iterate t).f x by rw [sub_eq_iff_eq_add]; exact (eq_add_of_sub_eq e).trans (by abel)]
    exact (coverSubcomplex k A B).S.add_mem (V _ (((coverSubcomplex k A B).isRelCycle_iff _).mp c))
      F

lemma full_quasiIso : (fullSubcomplex k X).inc.QuasiIso :=
  Hom.quasiIso_of_bijective _ (fun _ => ⟨Subtype.val_injective,
  fun x => ⟨(fullSubcomplex k X).term x (supportedOn_univ _), rfl⟩⟩)

theorem cover_quasiIso (E : Set.univ ⊆ interior A ∪ interior B) :
    (coverSubcomplex k A B).inc.QuasiIso := by
 have Q := acyclicQuotient_cover (k := k) (A := A) (B := B) ((subset_univ _).trans E); rw [show A∪B = Set.univ from Set.Subset.antisymm (subset_univ _) (E.trans (union_subset_union interior_subset interior_subset))] at Q
 rw [←inclusionOfLE_inc (p := Q.le)]; exact Hom.QuasiIso.comp Q.quasiIso_inclusion full_quasiIso

variable (f : C(Y, X)) (w : IsEmbedding f)
include w

lemma supported_pushforward_iff (x : Chains k Y n) :
    SupportedOn B ((pushforward f).f x) ↔ SupportedOn (f ⁻¹' B) x := by
 refine ⟨fun U => ?_, fun V => pushforward_mapsInto f (A := _) (D := B) (fun _ h => h) n V⟩
 have H := supportedOn_inter U (supportedOn_range f x)
 let g := f.comp (subtypeInclusion (f ⁻¹' B))
 have e : Set.range g = B∩Set.range f  := by
   ext y; constructor
   · rintro ⟨⟨z, hz⟩, rfl⟩; exact ⟨hz, z, rfl⟩
   rintro ⟨hx, z, rfl⟩; exact ⟨⟨z, hx⟩, rfl⟩
 rw [SupportedOn, ← e, ← range_of_embedding g (w.comp IsEmbedding.subtypeVal)] at H
 obtain ⟨z, hz⟩ := H; dsimp only [g] at hz; rw [← pushforward_comp_apply] at hz
 apply (pushforward_injective f w.injective hz).symm ▸ (show SupportedOn _ ((pushforward (subtypeInclusion (f ⁻¹' B))).f z) from ?_); exact (range_pushforward_subtype (f ⁻¹' B)).le (show _ ∈ LinearMap.range ((pushforward (k := k) (subtypeInclusion (f ⁻¹' B))).f) from ⟨z, rfl⟩)

lemma isRelCycle_pushforward_iff (x : Chains k Y n) :
    (subspaceChains k B).IsRelCycle ((pushforward f).f x) ↔ (subspaceChains k (f ⁻¹' B)).IsRelCycle
      x := by
 cases n with
 | zero => exact ⟨fun _ => IsCycle.degree_zero _,fun _ => IsCycle.degree_zero _⟩
 | succ n => rw [isRelCycle_iff,isRelCycle_iff,Hom.comm]; exact supported_pushforward_iff f w _

omit w in
def relativePushforward (B : Set X) :
    Hom (subspaceChains k (f ⁻¹' B)).rel (subspaceChains k B).rel :=
  quotientMap (pushforward_mapsInto f (A := f ⁻¹' B) (D := B) (fun _ h => h))

theorem excision (E : Set.univ ⊆ interior (Set.range f) ∪ interior B) :
    (relativePushforward f (k := k) B).QuasiIso := by
  let A := Set.range f
  have a : AcyclicQuotient (coverSubcomplex k A B) (fullSubcomplex k X) := by
    have Q := acyclicQuotient_cover (k := k) (A := A) (B := B) ((subset_univ _).trans E); rwa [show A∪B = Set.univ from Set.Subset.antisymm (subset_univ _) (E.trans (union_subset_union interior_subset interior_subset))] at Q
  intro n
  let D := (subspaceChains k (f ⁻¹' B))
  let T := coverSubcomplex k A B
  have L : IsSubcomplexOf (subspaceChains k B) T :=
    le_plus_right (subspaceChains k A) (subspaceChains k B)
  have N (j) (x : Chains k Y j) : ((pushforward f).f x) ∈ T.S :=
    le_plus_left (subspaceChains k A) (subspaceChains k B) j (supportedOn_range f x)
  have J {j} (x : Chains k Y j) :
      (relativePushforward f B).f (D.proj.f x) = (subspaceChains k B).proj.f
        ((pushforward f).f x) := rfl
  refine ⟨(relativePushforward ..).injective_iff.mpr ?_, (relativePushforward ..).surjective_iff.mpr
      ?_⟩
  · intro x p q; obtain ⟨x, rfl⟩ := D.repr x
    obtain ⟨y, V⟩ := ((subspaceChains k B).isRelBoundary_iff ((pushforward f).f x)).mp q
    have W : T.IsRelCycle y :=
      (T.isRelCycle_iff y).mpr (by simpa only [sub_add_cancel] using T.S.add_mem (L _ V) (N _ x))
    obtain ⟨z, _, Hz⟩ := a.exists_preimage_mod (supportedOn_univ y) W; obtain ⟨r, K, s, S, b⟩ := (mem_coverSubcomplex_iff A B _).mp Hz
    obtain ⟨l, rfl⟩ :=
      (show r ∈ LinearMap.range ((pushforward f).f : Chains k Y (n+1) →ₗ[k] Chains k X
            (n+1)) from (range_of_embedding f w).ge K)
    refine (D.isRelBoundary_iff x).mpr ⟨l, (supported_pushforward_iff f w _).mp ?_⟩
    rw [map_sub, ← Hom.comm]
    apply (show (chain k X).d ((pushforward f).f l)-(pushforward f).f x =
        (chain k X).d y-(pushforward f).f x-(chain k X).d s from ?_).symm ▸ SupportedOn.sub V S.δ
    have e := DFunLike.congr_arg (chain k X).d b; rw [map_add, map_sub, (chain k X).d_d, sub_zero] at e
    rw [← e]; abel
  intro x p; obtain ⟨x, rfl⟩ := (subspaceChains k B).repr x
  have W : T.IsRelCycle x := IsRelCycle.mono p L
  obtain ⟨z, _, Hz⟩ := a.exists_preimage_mod (supportedOn_univ x) W; obtain ⟨r, K, s, S, b⟩ := (mem_coverSubcomplex_iff A B _).mp Hz
  obtain ⟨l, rfl⟩ :=
    (show r ∈ LinearMap.range ((pushforward f).f : Chains k Y n →ₗ[k] Chains k X
          n) from (range_of_embedding f w).ge K)
  have e : (pushforward f).f l = x-(chain k X).d z-s := eq_sub_of_add_eq b
  refine ⟨D.proj.f l, (isRelCycle_pushforward_iff f w _).mp (show (subspaceChains k B).IsRelCycle ((pushforward f).f l) by rw [e]; exact IsRelCycle.sub (IsRelCycle.sub p (IsRelCycle.of_cycle (IsCycle.d z))) (IsRelCycle.of_mem S)), ?_⟩
  rw [J, e, ← map_sub]
  refine ((subspaceChains k B).isRelBoundary_iff _).2 ⟨-z, ?_⟩
  rw [map_neg, show -(chain k X).d z-(x-(chain k X).d z-s-x) = s by abel]; exact S

end

end OAI.AlgebraicTopology.SingularHomology

/-! ## Homology concentrated in a degree, the beginning of spaces calculations -/

namespace OAI.AlgebraicTopology

noncomputable section

open Set Function _root_.Topology TopologicalSpace Filter NatChainComplex NatChainComplex.Subcomplex
  SingularHomology
open scoped ContinuousMap
universe u v w w'
variable {k : Type u} [CommRing k]
 {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
   [TopologicalSpace Z]
 {n i : ℕ} {A : NatChainComplex.{u, v} k} {B : NatChainComplex.{u, w} k}
   {C : NatChainComplex.{u, w'} k}
namespace NatChainComplex

structure HasSingleGenerator (A : NatChainComplex k) (n : ℕ) : Prop where
 exactAt_of_ne : ∀ i, i ≠ n → A.ExactAt i
 homology_equiv : Nonempty (A.H n ≃ₗ[k] k)

lemma Hom.hasSingleGenerator_iff {f : A.Hom B} (h : f.QuasiIso) :
    HasSingleGenerator A n ↔ HasSingleGenerator B n := by
 constructor
 · intro q; exact ⟨fun i w => (f.exactAt_iff (h i)).mp (q.exactAt_of_ne i w), q.homology_equiv.map fun e => (f.equiv (h n)).symm.trans e⟩
 intro q; exact ⟨fun i w => (f.exactAt_iff (h i)).mpr (q.exactAt_of_ne i w), q.homology_equiv.map fun e => (f.equiv (h n)).trans e⟩

lemma hasSingleGenerator_succ {f : A.Hom B} {g : B.Hom C} (s : ShortExact f g)
    (e : HasSingleGenerator A n) (a : ∀ i, B.ExactAt i) :
    HasSingleGenerator C (n+1) := by
 let l (m) := LinearEquiv.ofBijective (s.δ m) (s.δ_bijective_of_acyclic a)
 refine ⟨?_, e.homology_equiv.map (fun t => (l n).trans t)⟩
 rintro (_ | k) h
 · let _ := exactAt_iff_subsingleton.mp (a 0)
   exact exactAt_iff_subsingleton.mpr s.surjective_zero.subsingleton
 let _ := exactAt_iff_subsingleton.mp (e.exactAt_of_ne k (by omega)); exact exactAt_iff_subsingleton.mpr (l k).injective.subsingleton

lemma exactAt_biprod (u : A.ExactAt i) (v : B.ExactAt i) : (A.biprod B).ExactAt i := by
 let _ := exactAt_iff_subsingleton.mp u; let _ := exactAt_iff_subsingleton.mp v; exact exactAt_iff_subsingleton.mpr (biprod.homologyEquiv _ _ i).injective.subsingleton

end NatChainComplex
namespace SingularHomology
open LinearMap AugmentedSemisimplicialSet.Tuple

lemma quasiIso_of_homotopyEquiv (v : X ≃ₕ Y) : (pushforward (k := k) v.toFun).QuasiIso :=
  quasiIso_of_homotopyInverse v.left_inv v.right_inv

lemma hasSingleGenerator_iff_of_homotopyEquiv (v : X ≃ₕ Y) :
    HasSingleGenerator (chain k X) n ↔ HasSingleGenerator (chain k Y) n :=
  Hom.hasSingleGenerator_iff (quasiIso_of_homotopyEquiv v)

namespace Spheres

private def unitInterpolation : SimplexInterpolation Unit where
  interpolate _ := ContinuousMap.const _ ()
  map_vertex _ _ := Subsingleton.elim ..
  const _ _ := Subsingleton.elim ..
  map_face _ _ := Subsingleton.elim ..

-- All tuple and singular cells are constant. show bijective inverse operator via unique maps.
private def toUnitTuples (n) : Chains k Unit n →ₗ[k] (tupleChains k Unit).M n :=
  linearExtension (fun _ => tupleChain (fun _ => ()))

private lemma realize_toUnitTuples : (unitInterpolation.realize (k := k)).QuasiIso :=
  Hom.quasiIso_of_bijective _ (fun i => by
 have a : toUnitTuples (k := k) i ∘ₗ unitInterpolation.realize.f=.id := ext_tupleChain (fun x => by
   change toUnitTuples i (unitInterpolation.realize.f (tupleChain x)) = _; rw [SimplexInterpolation.realize_generator, toUnitTuples, linearExtension_basisChain]
   exact congrArg (fun x => (tupleChain x : (tupleChains k Unit).M i)) (Subsingleton.elim ..))
 have b : unitInterpolation.realize.f ∘ₗ toUnitTuples (k := k) i=.id := ext_basisChain (fun x => by
   change unitInterpolation.realize.f (toUnitTuples i (basisChain x)) = _; rw [toUnitTuples, linearExtension_basisChain, SimplexInterpolation.realize_generator]; exact congrArg _ (Subsingleton.elim _ x))
 have A : LeftInverse (toUnitTuples i) (unitInterpolation.realize.f (k := k)) :=
   LinearMap.congr_fun a
 have B : RightInverse (toUnitTuples i) (unitInterpolation.realize.f (k := k)) :=
   LinearMap.congr_fun b
 exact ⟨A.injective, B.surjective⟩)

lemma unit_exactAt : (chain k Unit).ExactAt i :=
  ((unitInterpolation.realize).exactAt_iff (realize_toUnitTuples i)).1
    (fun x hx => ⟨cone () x, d_cone_of_cycle _ hx⟩)

lemma contractible_exactAt [ContractibleSpace X] : (chain k X).ExactAt i := by
 obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
 exact (Hom.exactAt_iff _ (quasiIso_of_homotopyEquiv e i)).mpr unit_exactAt

lemma nonempty_exactAt_zero [Nonempty X] : (chain k X).ExactAt 0 := by
 intro x _; apply AugmentedSemisimplicialSet.range_le_of_generators (f := (LinearMap.id : Chains k X 0 →ₗ[k] Chains k X 0)) (L := LinearMap.range (chain k X).d) (x := x) ?_
 intro a; change (chain k X).IsBoundary (basisChain a)
 let c : Simplex X 1 := ContinuousMap.const _ (Classical.arbitrary X)
 refine ⟨basisChain c, ?_⟩; rw [d_basisChain]; simp [Subsingleton.elim (c.comp _) (show Simplex X 0 from a)]

lemma empty_chain_eq_zero [IsEmpty X] (x : Chains k X (n+1)) : x = 0 := by
  have : (Set.univ : Set X)=∅ := Set.eq_empty_of_isEmpty _
  exact (supportedOn_empty_iff x).mp (this ▸ supportedOn_univ x)

lemma singleGenerator_empty [IsEmpty X] : (chain k X).HasSingleGenerator 0 := by
 refine ⟨?_, ?_⟩
 · rintro (_|i) h; exacts [False.elim (h rfl),fun x _ => (empty_chain_eq_zero x).symm ▸ IsBoundary.zero]
 let l := (chain k X).boundary 0
 have q : l=⊥ := eq_bot_iff.mpr (fun x hx => by
     rcases (show (chain k X).IsBoundary x.val from hx) with ⟨y, S⟩
     apply (Submodule.mem_bot k).mpr; apply Subtype.ext
     exact S.symm.trans ((congrArg ((chain k X).d) (empty_chain_eq_zero y)).trans (map_zero _)))
 exact ⟨(l.quotEquivOfEqBot q).trans ((show (chain k X).Z 0 ≃ₗ[k] Chains k X
         0 from Submodule.topEquiv).trans
   (show Chains k X 0 ≃ₗ[k] k from Finsupp.uniqueLinearEquiv k (α := Simplex X 0) k (default : (Simplex X 0))))⟩

lemma suspension {A B : Set X} (p : Set.univ ⊆ interior A ∪ interior B)
    (a : ∀ i, (chain k A).ExactAt i) (b : ∀ i, (chain k B).ExactAt i)
    (c : HasSingleGenerator (chain k ↥(A∩B)) n) :
    HasSingleGenerator (chain k X) (n+1) := by
 apply (Hom.hasSingleGenerator_iff (cover_quasiIso p)).mp
 apply hasSingleGenerator_succ (shortExact_sum (subspaceChains k A) (subspaceChains k B))
 · rw [← subspaceChains_inter]; exact (Hom.hasSingleGenerator_iff (subspaceMap_quasiIso (A∩B))).mp c
 intro i; exact exactAt_biprod ((Hom.exactAt_iff _ (subspaceMap_quasiIso A i)).mp (a i)) ((Hom.exactAt_iff _ (subspaceMap_quasiIso B i)).mp (b i))

end Spheres
end SingularHomology

end

end OAI.AlgebraicTopology

/-! ## Punctured Euclidean space on arbitrary point, in all dimensions (including 0) -/

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  Spheres
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {V : Type v} [TopologicalSpace V] {n : ℕ}
variable (x : V)

abbrev complementPoint : Set V := {x}ᶜ

abbrev PuncturedSpace := ↥(complementPoint x)

abbrev PuncturedProduct := PuncturedSpace ((0 : ℝ), x)

namespace PuncturedProduct
-- x,y coordinates in factor order.
abbrev Side (e : ℝ) := {w : PuncturedProduct x | e*w.val.1>0 ∨ w.val.2≠x}

theorem isOpen_side [T2Space V] (e : ℝ) : IsOpen (Side x e) :=
 (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst)).union
   (isOpen_ne_fun continuous_subtype_val.snd continuous_const)

lemma side_cover [T2Space V] : Set.univ ⊆ interior (Side x 1) ∪ interior (Side x (-1)) := by
 rw [(isOpen_side x 1).interior_eq, (isOpen_side x (-1)).interior_eq]; rintro y _
 by_cases p : y.val.2 = x
 · have a : y.val.1 ≠ 0 := fun e => y.2 (show y.val = (0, x) from Prod.ext e p)
   rcases lt_or_gt_of_ne a with h|h
   · exact Or.inr (Or.inl (mul_pos_of_neg_of_neg (by norm_num) h))
   exact Or.inl (Or.inl (mul_pos (by norm_num) h))
 exact Or.inl (Or.inr p)

variable {x}

private def mk' {e : ℝ} (a : ℝ) (y : V) (p : e*a > 0 ∨ y ≠ x) : Side x e :=
 ⟨⟨(a, y), fun h => by
   replace h : (a, y) = (0, x) := h
   rw [Prod.mk.injEq] at h; rcases p with u|u; simp [h.1] at u; exact u h.2⟩,p⟩

variable (x)

def projection (e : ℝ) : C(Side x e, V) :=
  ⟨fun z => z.val.val.2, (continuous_subtype_val.comp continuous_subtype_val).snd⟩

variable {e : ℝ} (h : 0 < e*e)

def inclusion : C(V, Side x e) where
 toFun y := mk' e y (Or.inl h)
 continuous_toFun := by
   apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

private def interpolate {x : V} (a : ℝ) (y : Side x e) := (1-a)*e + a*y.val.val.1

include h in
omit [TopologicalSpace V] in
private lemma interpolate_mem (y : Side x e) (t : I) : 0 < e*interpolate t y ∨ y.val.val.2 ≠ x := by
 rcases y.property with p|p
 · refine Or.inl ?_; rw [interpolate, mul_add, show e*((1-(t : ℝ))*e) = (1-t.val)*(e*e) by ring, show e*(t.val*_) = t.val*(e*y.val.val.1) by ring]
   by_cases u : t.val = 0; simp [u, h]
   exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) h.le)
     (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm u)) p)
 exact Or.inr p

def sideHomotopyEquiv : (Side x e) ≃ₕ V where
 toFun := projection x e
 invFun := inclusion x h
 left_inv := by
   let y (w : I × Side x e) : Side x e :=
     mk' (interpolate w.1 w.2) w.2.val.val.2 (interpolate_mem x h w.2 w.1)
   refine ⟨{ toFun := y
             continuous_toFun := ?_
             map_zero_left := ?_
             map_one_left := ?_ }⟩
   · dsimp only [y]; apply Continuous.subtype_mk; apply Continuous.subtype_mk; dsimp [interpolate]; fun_prop
   · intro z; refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)); change interpolate (0 : I) z = e; simp [interpolate]
   intro z; refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)); change interpolate (1 : I) z = z.val.val.1; simp [interpolate]
 right_inv := ContinuousMap.Homotopic.refl _

omit [TopologicalSpace V] in
lemma mem_inter_iff {y : PuncturedProduct x} : y ∈ Side x 1 ∩ Side x (-1) ↔ y.val.2 ≠ x := by
 change ( _ ∨ y.val.2 ≠ x) ∧ (_ ∨ y.val.2 ≠ x) ↔ _; rw [← and_or_right]; simp; grind

def interHomeomorph : (↥(Side x 1 ∩ Side x (-1))) ≃ₜ ℝ × PuncturedSpace x where
 toFun w := (w.val.val.1, ⟨w.val.val.2, (mem_inter_iff x).mp w.2⟩)
 invFun w := by
   refine ⟨⟨(w.1, w.2), fun e => w.2.2 (show w.2.val = x from congrArg Prod.snd
           (show (w.1, w.2.val) = (0, x) from e))⟩, (mem_inter_iff x).mpr w.2.2⟩
 left_inv x := rfl
 right_inv x := rfl
 continuous_toFun := by fun_prop
 continuous_invFun := by fun_prop

end PuncturedProduct
-- Product with a contractible factor.
variable {W : Type*} [TopologicalSpace W]

def contractLeft (V W : Type*) [TopologicalSpace V] [TopologicalSpace W] [ContractibleSpace W] :
    (W × V) ≃ₕ V :=
 ((Classical.choice (ContractibleSpace.hequiv_unit W)).prodCongr (HomotopyEquiv.refl V)).trans
 (((Homeomorph.prodComm Unit V).trans (Homeomorph.prodUnique V Unit)).toHomotopyEquiv)

namespace Spheres

abbrev CoordSpace (n : ℕ) := Fin n → ℝ

def splitCoord : CoordSpace (n+1) ≃ₜ ℝ × CoordSpace n where
 toFun z := (z 0, z ∘ Fin.succ)
 invFun z := Fin.cons z.1 z.2
 left_inv y := by ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
 right_inv y := by ext k <;> simp
 continuous_toFun := by unfold Function.comp; fun_prop
 continuous_invFun := continuous_pi (fun i => Fin.cases (by simpa using (continuous_fst (X := ℝ) (Y := CoordSpace n))) (fun i => by
   simpa [Function.comp_def] using (continuous_apply i).comp (continuous_snd (X := ℝ) (Y := CoordSpace n))) i)

def punctureHomeomorph {W : Type*} [TopologicalSpace W] (h : V ≃ₜ W) {x : V} {y : W} (w : h x = y) :
    PuncturedSpace x≃ₜ PuncturedSpace y :=
 Homeomorph.subtype h (fun i => by subst y; exact (not_congr h.injective.eq_iff).symm)

lemma splitCoord_zero : splitCoord (0 : CoordSpace (n+1)) = (0, 0) := rfl

theorem punctured_origin : HasSingleGenerator (chain k (PuncturedSpace (0 : CoordSpace n))) n := by
 induction n with
 | zero =>
   let _ : IsEmpty (PuncturedSpace (0 : CoordSpace 0)) :=
     ⟨fun y => y.2 (Subsingleton.elim (y.val) 0)⟩
   exact Spheres.singleGenerator_empty
 | succ n ih =>
   apply (hasSingleGenerator_iff_of_homotopyEquiv (punctureHomeomorph splitCoord
         (x := 0) splitCoord_zero).toHomotopyEquiv).mpr
   apply suspension (PuncturedProduct.side_cover (0 : CoordSpace n))
   · intro i; exact (Hom.exactAt_iff _ (quasiIso_of_homotopyEquiv (PuncturedProduct.sideHomotopyEquiv _ (by norm_num : (0 : ℝ) < 1*1)) i)).mpr contractible_exactAt
   · intro i; exact (Hom.exactAt_iff _ (quasiIso_of_homotopyEquiv (PuncturedProduct.sideHomotopyEquiv _ (by norm_num : (0 : ℝ) < (-1)*(-1))) i)).mpr contractible_exactAt
   exact (hasSingleGenerator_iff_of_homotopyEquiv
       ((PuncturedProduct.interHomeomorph _).toHomotopyEquiv.trans (contractLeft _ ℝ))).mpr ih

lemma punctured_space (x : CoordSpace n) : HasSingleGenerator (chain k (PuncturedSpace x)) n :=
 (hasSingleGenerator_iff_of_homotopyEquiv (punctureHomeomorph (Homeomorph.addLeft x)
       (add_zero x)).toHomotopyEquiv).mp punctured_origin

end Spheres

end

end OAI.AlgebraicTopology.SingularHomology

/-! ## Euler bookkeeping for open covers -/

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres LinearMap
open scoped unitInterval
universe u v w w'
variable {k : Type u} [Field k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {A B : Set X} {e a b c d : ℤ}

-- Value `e=1-partialEulerChar` (usual finite Euler convention, whether empty or nonempty).
def HasEulerChar (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] (e : ℤ) :=
  (chain k X).HasEulerChar (1-e)

namespace HasEulerChar

lemma of_homotopyEquiv (f : X≃ₕ Y) (p : SingularHomology.HasEulerChar k X e) :
    SingularHomology.HasEulerChar k Y e :=
  (HasEulerChar.iff_of_quasiIso (quasiIso_of_homotopyEquiv f)).mp p

lemma of_homeomorph (f : X ≃ₜ Y) (p : SingularHomology.HasEulerChar k X e) :
    SingularHomology.HasEulerChar k Y e :=
  of_homotopyEquiv f.toHomotopyEquiv p

lemma subspace_iff :
    NatChainComplex.HasEulerChar (subspaceChains k A).obj (1-e) ↔
      SingularHomology.HasEulerChar k A e :=
  (HasEulerChar.iff_of_quasiIso (subspaceMap_quasiIso _)).symm

lemma empty [IsEmpty X] : SingularHomology.HasEulerChar k X 0 := by
 let A := chain k X; have h : HasSingleGenerator A 0 := Spheres.singleGenerator_empty
 have f (n) : FiniteDimensional k (A.H n) := by
   cases n with
   | zero => exact Module.Finite.equiv (Nonempty.some h.homology_equiv).symm
   | succ n => let _ := exactAt_iff_subsingleton.mp (h.exactAt_of_ne (n+1) (by omega)); infer_instance
 have p := HasEulerChar.of_vanishing (n := 0) (fun i x => h.exactAt_of_ne i (by omega)) f
 change A.HasEulerChar (1-0)
 exact (show A.partialEulerChar 0 = 1-(0 : ℤ) by rw [partialEulerChar, (Nonempty.some h.homology_equiv).finrank_eq]; simp) ▸ p

lemma contractible [ContractibleSpace X] : SingularHomology.HasEulerChar k X 1 := by
  unfold SingularHomology.HasEulerChar; rw [sub_self]; exact HasEulerChar.of_acyclic (fun _ => Spheres.contractible_exactAt)

lemma on_inter (p : SingularHomology.HasEulerChar k ↥(A∩B) e) :
    NatChainComplex.HasEulerChar ((subspaceChains k A).inter (subspaceChains k B)).obj (1-e) := by
  rw [← subspaceChains_inter]; exact subspace_iff.mpr p

variable (p : Set.univ ⊆ interior A ∪ interior B)
include p
lemma inclusion_exclusion (x : SingularHomology.HasEulerChar k A a)
    (y : SingularHomology.HasEulerChar k B b) (i : SingularHomology.HasEulerChar k ↥(A∩B) c) :
    SingularHomology.HasEulerChar k X (a+b-c) := by
  have e :=
    HasEulerChar.of_shortExact_right (shortExact_sum ..) (on_inter i)
      (HasEulerChar.biprod_add (subspace_iff.mpr x) (subspace_iff.mpr y))
  unfold SingularHomology.HasEulerChar; rw [show 1-(a+b-c) = 1-a+(1-b)-(1-c) by ring]; exact (HasEulerChar.iff_of_quasiIso (cover_quasiIso p)).mp e

lemma of_union (y : SingularHomology.HasEulerChar k B b)
    (i : SingularHomology.HasEulerChar k ↥(A∩B) c) (x : SingularHomology.HasEulerChar k X e) :
    SingularHomology.HasEulerChar k A (e+c-b) := by
  have p' :=
    HasEulerChar.of_shortExact_middle (shortExact_sum ..) (on_inter i)
      ((HasEulerChar.iff_of_quasiIso (cover_quasiIso p)).mpr (show NatChainComplex.HasEulerChar
          (chain k X) (1-e) from x))
  apply subspace_iff.mp; rw [show 1-(e+c-b) = 1-c+(1-e)-(1-b) by ring]; exact HasEulerChar.of_biprod_left p' (subspace_iff.mpr y)

end HasEulerChar

end

end OAI.AlgebraicTopology.SingularHomology

/-! Carry Euler identities under product on the first component. -/

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres LinearMap
open scoped unitInterval
universe u
variable {k : Type u} [Field k] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {A B : Set X} {e a b c d : ℤ}

lemma HasEulerChar.sum (a' : SingularHomology.HasEulerChar k X a)
    (b' : SingularHomology.HasEulerChar k Y b) :
    SingularHomology.HasEulerChar k (X ⊕ Y) (a+b) := by
 let A : Set (X⊕Y) := Set.range Sum.inl; let B : Set (X⊕Y) := Set.range Sum.inr
 have h : Set.univ ⊆ interior A ∪ interior B := by
   rw [(show IsOpen A from isOpen_range_inl).interior_eq,(show IsOpen B from isOpen_range_inr).interior_eq]; rintro (x|x) _; exacts [Or.inl (mem_range_self _),Or.inr (mem_range_self _)]
 have W : IsEmpty (↥(A∩B)) := ⟨fun ⟨x, u⟩ => by obtain ⟨⟨x, rfl⟩, y, h⟩ := u; cases h⟩
 have t := HasEulerChar.inclusion_exclusion h (HasEulerChar.of_homeomorph (IsOpenEmbedding.inl.isEmbedding.toHomeomorph) a') (HasEulerChar.of_homeomorph (IsOpenEmbedding.inr.isEmbedding.toHomeomorph) b') (HasEulerChar.empty (k := k)); simpa using t

structure HasProductEulerChar (k : Type u) [Field k] (X : Type) [TopologicalSpace X] (x : ℤ) :
    Prop where
    prod_left : ∀ {Z : Type} [TopologicalSpace Z] {y}, SingularHomology.HasEulerChar k Z y → SingularHomology.HasEulerChar k (X × Z) (x*y)

namespace HasProductEulerChar

theorem mul_left (p : HasProductEulerChar k X a) (q : SingularHomology.HasEulerChar k Y b) :
    SingularHomology.HasEulerChar k (X × Y) (a*b) :=
  p.prod_left q

lemma of_homotopyEquiv (f : X≃ₕ Y) (p : HasProductEulerChar k X e) : HasProductEulerChar k Y e :=
 ⟨fun {Z} [_] {_} u => HasEulerChar.of_homotopyEquiv (f.prodCongr (HomotopyEquiv.refl Z))
     (p.mul_left u)⟩

lemma of_homeomorph (f : X≃ₜ Y) (p : HasProductEulerChar k X e) : HasProductEulerChar k Y e :=
  of_homotopyEquiv f.toHomotopyEquiv p

lemma empty [IsEmpty X] : HasProductEulerChar k X 0 := by
  constructor; intro Z _ y _; rw [zero_mul]; exact HasEulerChar.empty

lemma contractible [ContractibleSpace X] : HasProductEulerChar k X 1 := by
 constructor; intro Z _ y u; rw [one_mul]; exact HasEulerChar.of_homotopyEquiv (contractLeft Z X).symm u

lemma hasEulerChar (p : HasProductEulerChar k X a) : SingularHomology.HasEulerChar k X a := by
  rw [← mul_one a]; exact HasEulerChar.of_homeomorph (Homeomorph.prodUnique X Unit) (p.mul_left HasEulerChar.contractible)

lemma mul_right (p : HasProductEulerChar k Y b) (q : SingularHomology.HasEulerChar k X a) :
    SingularHomology.HasEulerChar k (X × Y) (a*b) := by
  rw [mul_comm]; exact HasEulerChar.of_homeomorph (Homeomorph.prodComm Y X) (p.mul_left q)

lemma sum (p : HasProductEulerChar k X a) (q : HasProductEulerChar k Y b) :
    HasProductEulerChar k (X ⊕ Y) (a+b) := by
 constructor; intro Z _ y u; rw [add_mul]; exact HasEulerChar.of_homeomorph Homeomorph.sumProdDistrib.symm (HasEulerChar.sum (p.mul_left u) (q.mul_left u))

lemma of_discrete_equiv [DiscreteTopology X] [DiscreteTopology Y] (f : X≃ Y)
    (p : HasProductEulerChar k X e) :
    HasProductEulerChar k Y e :=
  of_homeomorph
    (X := X) (Y := Y) { f with continuous_toFun := continuous_of_discreteTopology, continuous_invFun := continuous_of_discreteTopology } p

lemma fin (n) : HasProductEulerChar k (Fin n) n := by induction n with
 | zero => rw [Nat.cast_zero]; exact HasProductEulerChar.empty
 | succ n ih => rw [Nat.cast_succ]; exact of_discrete_equiv finSumFinEquiv (X:=(Fin n⊕Fin 1)) (sum ih contractible)

lemma finite_discrete [Fintype X] [DiscreteTopology X] : HasProductEulerChar k X (Fintype.card X) :=
  of_discrete_equiv (Fintype.equivFin X).symm (fin _)

variable (T : Type) [TopologicalSpace T]

def prodUnivHomeomorph (A : Set X) : (↥(A ×ˢ (Set.univ : Set T))) ≃ₜ A × T :=
 (Homeomorph.Set.prod ..).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _))

lemma inclusion_exclusion (p : Set.univ ⊆ interior A ∪ interior B) (x : HasProductEulerChar k A a)
    (y : HasProductEulerChar k B b) (z : HasProductEulerChar k ↥(A∩B) c) :
    HasProductEulerChar k X (a+b-c) := by
 constructor; intro V _ u l; rw [sub_mul, add_mul]
 let U : Set V := univ
 apply HasEulerChar.inclusion_exclusion (A := A ×ˢ U) (B := B ×ˢ U)
 · rw [interior_prod_eq,interior_prod_eq,isOpen_univ.interior_eq]; intro x _; rcases p (mem_univ x.1) with h|h; exacts [Or.inl ⟨h,mem_univ _⟩,Or.inr ⟨h,mem_univ _⟩]
 · exact HasEulerChar.of_homeomorph (prodUnivHomeomorph V A).symm (x.mul_left l)
 · exact HasEulerChar.of_homeomorph (prodUnivHomeomorph V B).symm (y.mul_left l)
 rw [Set.prod_inter_prod, Set.inter_self]; exact HasEulerChar.of_homeomorph (prodUnivHomeomorph V _).symm (z.mul_left l)

lemma punctured_succ {n} (p : HasProductEulerChar k (PuncturedSpace (0 : CoordSpace n)) a) :
    HasProductEulerChar k (PuncturedSpace (0 : CoordSpace (n+1))) (2-a) := by
 apply of_homotopyEquiv (Spheres.punctureHomeomorph Spheres.splitCoord
     (x := 0) Spheres.splitCoord_zero).toHomotopyEquiv.symm
 rw [show 2-a = 1+1-a by ring]; apply inclusion_exclusion (PuncturedProduct.side_cover (0 : CoordSpace n))
 · exact of_homotopyEquiv (PuncturedProduct.sideHomotopyEquiv _ (by norm_num : (0 : ℝ) < 1*1)).symm
     contractible
 · exact of_homotopyEquiv (PuncturedProduct.sideHomotopyEquiv _
       (by norm_num : (0 : ℝ) < (-1)*(-1))).symm contractible
 exact of_homotopyEquiv ((PuncturedProduct.interHomeomorph _).toHomotopyEquiv.trans
     (contractLeft _ ℝ)).symm p

lemma punctured_plane : HasProductEulerChar k (PuncturedSpace (0 : CoordSpace 2)) 0 := by
 let _ : IsEmpty (PuncturedSpace (0 : CoordSpace 0)) := ⟨fun x => x.2 (Subsingleton.elim x.val 0)⟩
 exact (show 2-(2-0 : ℤ) = 0 by ring) ▸ (@punctured_succ k _  (2-(0 : ℤ)) _
     (@punctured_succ k _ 0 0 empty))

end HasProductEulerChar

end

end OAI.AlgebraicTopology.SingularHomology
