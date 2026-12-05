module

public import OAI.DifferentialTopology.FrameLoops
public import OAI.DifferentialTopology.AvoidancePaths
public import OAI.DifferentialTopology.CircleCoordinates
public import OAI.DifferentialTopology.Orientations
public import OAI.DifferentialTopology.ContinuousExtensions

namespace OAI

@[expose] public section

/-! Delete a column, up to homotopy of loops in GL. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {F : Type}
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type}
 [TopologicalSpace X]

omit [FiniteDimensional ℝ E] in
lemma HomotopicOn.linspace {K : Set X} {A : Set E} {f g : X → E}
   (c : ContinuousOn f K) (d : ContinuousOn g K) (m :∀ x ∈ K,∀ t ∈ timeInterval, f x+t • (g x-f x) ∈ A) :
   HomotopicOn f g K A := by
 refine HomotopicOn.intro (fun z => f z.2+z.1 • (g z.2-f z.2)) ?_ (fun _ w => m _ w.2 _ w.1)
   (fun _ _ => by simp) (fun _ _ => by simp)
 have e : MapsTo Prod.snd (timeInterval ×ˢ K) K := fun _ w => w.2
 fun_prop

section
variable {A : E×F →L[ℝ] E×F}

/-- Lower right block. -/
def secondBlock (A:E×F →L[ℝ] E×F) : F→L[ℝ] F:=
 ContinuousLinearMap.snd ℝ E F ∘L (A ∘L ContinuousLinearMap.inr ℝ E F)

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
@[fun_prop] lemma continuous_secondBlock : Continuous (secondBlock (E := E) (F := F)) := by unfold secondBlock; fun_prop

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma snd_eq_secondBlock {B:E→L[ℝ] E}(h:∀r,A (r,0)=(B r,0))(v:E×F):(A v).2=secondBlock A v.2:=by
 calc
   _ = (A (v.1, 0)+A (0, v.2)).2 := by rw [← map_add]; simp
   _ = _ := by rw [h, Prod.snd_add, zero_add]; rfl

omit [FiniteDimensional ℝ E] in
lemma secondBlock_invertible {B:E→L[ℝ] E}(a:A.IsInvertible)(h:∀r,A (r,0)=(B r,0)):
   (secondBlock A).IsInvertible := by
 apply iso_surj
 intro v; obtain ⟨u, p⟩ := a.surjective (0, v)
 exact ⟨u.2, by rw[←snd_eq_secondBlock h, p]⟩

lemma homotopicOn_blockDiagonal {A:X → E×F →L[ℝ] E×F}
   {B:X→E→L[ℝ] E} (c:Continuous A)(d:Continuous B)
   (a :∀ x, (A x).IsInvertible)
   (b :∀ x, (B x).IsInvertible)
   (h :∀ x r, A x (r, 0) = (B x r, 0)) :
   HomotopicOn A (fun x => (B x).prodMap (secondBlock (A x))) univ (isomorphismLocus _ _) := by
 refine HomotopicOn.linspace c.continuousOn
   (((ContinuousLinearMap.prodMapL ℝ E E F F).continuous.comp
       (d.prodMk (continuous_secondBlock.comp c))).continuousOn) fun x _ t _ =>?_
 refine isomorphismLocus_tri (b x) (secondBlock_invertible (a x) (h x)) (fun w =>?_) (fun w =>?_)
 · rw [add_apply, smul_apply, sub_apply, h]
   change _ + t • ((B x w, secondBlock (A x) 0) - _) = _
   rw [map_zero, sub_self, smul_zero, add_zero]
 rw [add_apply, smul_apply, sub_apply]
 simp [snd_eq_secondBlock (h x)]
end

section
open ContinuousLinearMap
lemma invertible_one_add_squareZero {N:E→L[ℝ] E}
    (a :∀ u, N (N u) = 0) : (1+N).IsInvertible := by
 have e : (1+N)*(1-N) = 1 := by
   rw [add_mul, one_mul, mul_sub, mul_one, show N*N = 0 from ext a, sub_zero, sub_add_cancel]
 have d : (1-N)*(1+N) = 1 := by
   rw [mul_add, mul_one, sub_mul, one_mul, show N*N = 0 from ext a, sub_zero, sub_add_cancel]
 exact iso_unit.mpr ⟨⟨_, _, e, d⟩, rfl⟩
lemma homotopy_one_add_squareZero {N:X→E→L[ℝ] E}
    (c : Continuous N) (a :∀ x u, N x (N x u) = 0) :
    HomotopicOn (fun _ => 1) (fun x => 1+N x) univ (isomorphismLocus E E) := by
 apply HomotopicOn.linspace continuousOn_const (by fun_prop)
 intro x _ t _
 rw [add_sub_cancel_left]
 exact invertible_one_add_squareZero fun u => by simp [map_smul, a]
end

lemma exists_continuous_dualFamily {v : X → E} (c : Continuous v) (n :∀ x, v x ≠ 0) :
   ∃g:X→E→L[ℝ] ℝ, Continuous g ∧ ∀x,g x (v x)=1:=by
 have s x : toEuclidean (v x) ≠ 0 := (map_ne_zero_iff _ toEuclidean.injective).mpr (n x)
 refine ⟨fun x => ((‖toEuclidean (v x)‖ ^ 2)⁻¹ •
    innerSL ℝ (toEuclidean (v x))) ∘L toEuclidean.toContinuousLinearMap,?_,fun x=>?_⟩
 · fun_prop (disch := simp[s])
 simp [s]

/-- Move off the line of the first column. -/
lemma exists_nonvanishing_shear {f : unitCircle → ℝ×F} (a :∀ x, SmoothAt f x) (n :∀ x, f x ≠ 0)
    (d : 2 ≤ finrank ℝ F) :
    ∃ w : F,∀ x, (f x).2+(f x).1 • w ≠ 0 := by
 let C := {x|(f x).1 ≠ 0}
 let p := fun x =>-(f x).1⁻¹ • (f x).2
 have z : CountablyParametrized 1 (p '' C) := by
    refine countablyParametrized_source _ (fun x (h : (f x).1 ≠ 0) =>?_) (fun _ _ => le_of_eq <| size_unitCircle _)
    unfold p; fun_prop
 obtain ⟨w, _, j⟩ := z.point localDim_eq_finrank d isOpen_univ univ_nonempty
 refine ⟨w, fun x b =>?_⟩
 by_cases e : (f x).1 = 0
 · rw[e, zero_smul, add_zero] at b
   exact n x (Prod.ext e b)
 exact j ⟨x, e, by simp [p, (eq_neg_of_add_eq_zero_left b), smul_smul, e]⟩

section
variable {f g : X → ℝ×F} {v : X → F}
local notation "EL" => ℝ×F →L[ℝ] ℝ×F
open ContinuousLinearMap (fst snd inl inr lsmul)
lemma homotopic_shear (v : X → F) (c : Continuous v) :
   ∃ M : X → EL, HomotopicOn (fun _ => 1) M univ (isomorphismLocus _ _) ∧
     ∀ x p, M x p = (p.1, p.2+p.1 • v x) :=
 let y (x:X): ℝ→L[ℝ] F:= (lsmul ℝ ℝ).flip (v x)
 ⟨fun x=>1+ inr .. ∘L y x ∘L fst ..,
   homotopy_one_add_squareZero (by unfold y; fun_prop)
     (by intro x u; simp), fun x p => Prod.ext (add_zero _) rfl⟩

lemma col_homotopicOn (c : Continuous f) (n :∀ x, (f x).2 ≠ 0) :
   ∃ M : X → EL, HomotopicOn (fun _ => 1) M univ (isomorphismLocus _ _) ∧ ∀ x, M x (f x) = (1, 0) := by
 obtain ⟨g, s, h⟩ := exists_continuous_dualFamily c.snd n
 let Q:X→EL := fun x=>inl .. ∘L ((1-(f x).1) • g x) ∘L snd ..
 have u x : (1+ Q x) (f x) = (1, (f x).2) := by
    rw [add_apply]; unfold Q
    simp [Prod.ext_iff, h]

 obtain ⟨M, p, b⟩ := homotopic_shear (fun x =>-(f x).2) (by fun_prop)
 refine ⟨_, p.composeLinearMap (homotopy_one_add_squareZero (N := Q) (by unfold Q; fun_prop) (by intro x u; unfold Q; simp)),?_⟩
 intro x
 rw[ContinuousLinearMap.comp_apply, u, b]
 simp

/-- Shear the first columns to (1,0) and collapse the top right block. -/
lemma drop_column {A : unitCircle → EL}
   (c : Continuous A) (a :∀ x, (A x).IsInvertible) (d : 2 ≤ finrank ℝ F) :
   ∃p:unitCircle→(F→L[ℝ] F),
     Continuous p ∧ (∀ x, (p x).IsInvertible) ∧
       HomotopicOn A (fun x=>(1:ℝ→L[ℝ] ℝ).prodMap (p x)) univ (isomorphismLocus _ _):=by
 obtain ⟨B, b, q⟩ := (frequently_smooth isCompact_univ c.continuousOn).and_eventually
    (compactOpenNhds_rel isCompact_univ c.continuousOn isomorphismLocus_open
      (fun x _ => show A x ∈ isomorphismLocus _ _ from a x)) |>.exists
 have j := q (fun _ m => (b _ m).continuousAt.continuousWithinAt) ∅ (fun _ w => w.2.elim)
 let r : ℝ×F := (1, (0 : F))
 have h := fun x => mem_isomorphismLocus.mp (j.swap.maps (mem_univ x))
 obtain ⟨v, z⟩ := exists_nonvanishing_shear (f := fun x => (B x r)) (by intro x; have := b x trivial; fun_prop)
    (fun x => (map_ne_zero_iff _ (h x).injective).mpr (by simp [r, Prod.ext_iff])) d
 obtain ⟨L, y, e⟩ := homotopic_shear (fun _ : unitCircle => v) continuous_const
 have cB := continuousOn_univ.mp j.swap.cont
 have cL := continuousOn_univ.mp y.swap.cont
 obtain ⟨N, s, p⟩ := col_homotopicOn (f := fun x => L x (B x r)) (by fun_prop)
   (fun x => by rw[e]; exact z x)
 let D:unitCircle→EL:=fun x=>N x ∘L (L x ∘L B x)
 have t : HomotopicOn A D univ (isomorphismLocus _ _) := s.composeLinearMap (y.composeLinearMap j)
 have u (x:unitCircle) (r':ℝ) : D x (r',0)=((1:ℝ→L[ℝ] ℝ) r',0):=by
   rw[show (r', 0) = r' • r by unfold r; simp, map_smul]
   unfold D; rw[ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, p]
   simp
 have m := fun x => mem_isomorphismLocus.mp (t.swap.maps (mem_univ x))
 have g := continuousOn_univ.mp t.swap.cont
 exact ⟨_, continuous_secondBlock.comp g, fun x => secondBlock_invertible (m x) (u x),
    t.trans (homotopicOn_blockDiagonal g continuous_const m (fun _ => iso_one ℝ) u)⟩

end

end DifferentialTopology

end

end

end OAI
