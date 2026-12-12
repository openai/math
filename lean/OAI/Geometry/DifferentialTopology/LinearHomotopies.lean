import Mathlib.Analysis.Quaternion
import OAI.Analysis.Calculus.LinearOperators
import OAI.Geometry.DifferentialTopology.Circle

/-!
Homotopies through invertible linear maps respect determinant signs. Reduce loops of matrices by
fixing a column and represent planar rotation loops by circle maps.
-/

/-! Loops and matrix operations. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]

variable {K L P : Set X} {U : Set Y} {V : Set Z} {f g : X→Y} {s r : X→Z}

lemma HomotopicOn.intro (a : ℝ×X → Y)
   (c : ContinuousOn a (timeInterval ×ˢ K))
   (m : MapsTo a (timeInterval ×ˢ K) U)
   (l : EqOn (fun x => a (0, x)) f K)(r : EqOn (fun x => a (1, x)) g K) :
   HomotopicOn f g K U := ⟨a, c, m, l, r, fun _ _ _ _ w => w.elim⟩

lemma HomotopicOn.prodMap (h : HomotopicOn f g K U P) (d : HomotopicOn r s K V P) :
    HomotopicOn (fun x => (f x, r x)) (fun x => (g x, s x)) K (U×ˢ V) P := by
 obtain ⟨a, A⟩ := h;obtain ⟨b, B⟩ := d
 exact ⟨fun x => (a x, b x), A.cont.prodMk B.cont, fun _ w => ⟨A.maps w, B.maps w⟩,
    fun _ w => Prod.ext (A.left w) (B.left w), fun _ w => Prod.ext (A.right w) (B.right w),
    fun _ t _ w p => Prod.ext (A.rel _ t _ w p) (B.rel _ t _ w p)⟩

def NullhomotopicOn (U : Set Y) (f : X→Y) (K : Set X := univ) :=
 ∃u, u ∈ U ∧ HomotopicOn f (fun _ => u) K U

lemma NullhomotopicOn.of_homotopic_const {u} (h : HomotopicOn f (fun _ => u) K U) (v : u ∈ U) :
    NullhomotopicOn U f K := ⟨u, v, h⟩

lemma NullhomotopicOn.const {u} (v : u ∈ U) : NullhomotopicOn U (fun _ : X => u) K :=
 .of_homotopic_const (.refl continuousOn_const (fun _ _ => v)) v

lemma HomotopicOn.nullhomotopicOn (h : HomotopicOn f g K U) (a : NullhomotopicOn U g K) :
    NullhomotopicOn U f K :=
 ⟨_, a.choose_spec.1, h.trans a.choose_spec.2⟩

lemma NullhomotopicOn.maps (h : NullhomotopicOn U f K) : MapsTo f K U := h.choose_spec.2.maps

lemma NullhomotopicOn.compWith (h : NullhomotopicOn U f K) {p : Y→Z} (c : ContinuousOn p U)
    (m : MapsTo p U V) :
    NullhomotopicOn V (p ∘ f) K :=
 ⟨_, m h.choose_spec.1, h.choose_spec.2.compWith c m⟩

lemma NullhomotopicOn.precomp (h : NullhomotopicOn U f K) {J : Set Z}
   {p : Z→X}(c : ContinuousOn p J)(m : MapsTo p J K) : NullhomotopicOn U (f ∘ p) J :=
 ⟨_, h.choose_spec.1, h.choose_spec.2.precomp c m⟩

lemma NullhomotopicOn.prodMap (a : NullhomotopicOn U f K) (b : NullhomotopicOn V r K) :
    NullhomotopicOn (U×ˢ V) (fun x => (f x, r x)) K :=
 ⟨_, ⟨a.choose_spec.1, b.choose_spec.1⟩, a.choose_spec.2.prodMap b.choose_spec.2⟩

variable {E F H : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma continuousOn_comp :
   ContinuousOn (fun t : (F→L[ℝ] H) × (E →L[ℝ] F) => t.1 ∘L t.2)
     (invertibles F H×ˢ invertibles E F) := by
 fun_prop

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma mapsTo_invertibles_comp :
   MapsTo (fun t : (F→L[ℝ] H) × (E →L[ℝ] F) => t.1 ∘L t.2) (invertibles F H×ˢ invertibles E F)
     (invertibles E H) :=
 fun _ h => (mem_invertibles.mp h.1).comp h.2

lemma continuousOn_inverse : ContinuousOn ContinuousLinearMap.inverse (invertibles E F) :=
 fun _ w => (smoothAt_inv_invertible w).cont.continuousWithinAt

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma mapsTo_invertibles_inverse :
    MapsTo ContinuousLinearMap.inverse (invertibles E F) (invertibles F E) :=
 fun _ w => (mem_invertibles.mp w).inverse

variable {d₁ e₁ : X→F→L[ℝ] H} {d₂ e₂ : X→E→L[ℝ] F}

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma HomotopicOn.compCLM (a : HomotopicOn d₁ e₁ K (invertibles F H) P)
    (b : HomotopicOn d₂ e₂ K (invertibles E F) P) :
   HomotopicOn (fun x => d₁ x ∘L d₂ x) (fun x => e₁ x ∘L e₂ x) K (invertibles E H) P :=
 (a.prodMap b).compWith continuousOn_comp mapsTo_invertibles_comp

lemma HomotopicOn.inverseCLM (a : HomotopicOn d₁ e₁ K (invertibles F H) P) :
    HomotopicOn (fun x => (d₁ x).inverse) (fun x => (e₁ x).inverse) K (invertibles H F) P :=
 a.compWith continuousOn_inverse mapsTo_invertibles_inverse

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma NullhomotopicOn.compCLM (a : NullhomotopicOn (invertibles F H) d₁ K)
    (b : NullhomotopicOn (invertibles E F) d₂ K) :
    NullhomotopicOn (invertibles E H) (fun x => d₁ x ∘L d₂ x) K :=
      (a.prodMap b).compWith continuousOn_comp mapsTo_invertibles_comp

lemma NullhomotopicOn.inverseCLM (a : NullhomotopicOn (invertibles F H) d₁ K) :
    NullhomotopicOn (invertibles H F) (fun x => (d₁ x).inverse) K :=
      a.compWith continuousOn_inverse mapsTo_invertibles_inverse

variable {J : Type}
 [NormedAddCommGroup J] [NormedSpace ℝ J]

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma HomotopicOn.prodMapCLM {p q : X→H →L[ℝ] J}
   (a : HomotopicOn d₂ e₂ K (invertibles E F) P)(b : HomotopicOn p q K (invertibles H J) P) :
    HomotopicOn (fun x => (d₂ x).prodMap (p x)) (fun x => (e₂ x).prodMap (q x)) K
      (invertibles (E×H) (F×J)) P :=
 (a.prodMap b).compWith ((ContinuousLinearMap.prodMapL ℝ E F H J).continuous.continuousOn)
      fun _ w => (OAI.Analysis.Calculus.isInvertible_prodMap (mem_invertibles.mp w.1)) w.2

variable {p q : X→E→L[ℝ] E}

lemma HomotopicOn.detSign_eq (h : HomotopicOn p q K (invertibles E E) P) {x : X} (v : x ∈ K) :
    detSign (p x) = detSign (q x) := by
 obtain ⟨a, c⟩ := h
 rw [←c.left v, ←c.right v]
 exact detSign_along isPreconnected_Icc ((c.cont.comp (f := fun t => (t, x))
   (by fun_prop) (s:=timeInterval) (fun _ j=>⟨j,v⟩))) (fun _ i=>c.maps ⟨i,v⟩) zero_mem_timeInterval one_mem_timeInterval

lemma NullhomotopicOn.homotopic_of_sign_eq (n : NullhomotopicOn (invertibles E E) p K)
    {A : E→L[ℝ] E} (a : A.IsInvertible)
   {x : X} (v : x ∈ K)(d : detSign (p x) = detSign A) : HomotopicOn p (fun _ => A) K
     (invertibles E E) := by
 obtain ⟨_, b, h⟩ := n
 exact h.trans (detSign_homotopicOn b a (d.symm.trans (h.detSign_eq v)))

end

end OAI.Geometry.DifferentialTopology

/-! Remove a fixed column up to homotopy through invertible matrices. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {F : Type}
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type}
 [TopologicalSpace X]

omit [FiniteDimensional ℝ E] in
lemma HomotopicOn.of_segments_subset {K : Set X} {A : Set E} {f g : X→E}
   (c : ContinuousOn f K)(d : ContinuousOn g K)(m : ∀x ∈ K, ∀t ∈ timeInterval, f x+t•(g x-f x) ∈
       A) :
   HomotopicOn f g K A := by
 refine HomotopicOn.intro (fun z => f z.2+z.1•(g z.2-f z.2)) ?_ (fun _ w => m _ w.2 _ w.1)
   (fun _ _ => by simp) (fun _ _ => by simp)
 have e : MapsTo Prod.snd (timeInterval×ˢ K) K := fun _ w => w.2
 fun_prop

section
variable {A : E×F →L[ℝ] E×F}

def lowerRightBlock (A : E×F →L[ℝ] E×F) : F→L[ℝ] F :=
 ContinuousLinearMap.snd ℝ E F ∘L (A ∘L ContinuousLinearMap.inr ℝ E F)

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
@[fun_prop] lemma continuous_lowerRightBlock : Continuous (lowerRightBlock (E := E) (F := F)) := by
  unfold lowerRightBlock;fun_prop

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma snd_eq_lower {B : E→L[ℝ] E} (h : ∀r, A (r, 0) = (B r, 0)) (v : E×F) :
    (A v).2 = lowerRightBlock A v.2 := by
 calc
   _ = (A (v.1,0)+A (0,v.2)).2:=by rw [← map_add];simp
   _ = _:= by rw [h,Prod.snd_add,zero_add];rfl

omit [FiniteDimensional ℝ E] in
lemma invertible_lower {B : E→L[ℝ] E} (a : A.IsInvertible) (h : ∀r, A (r, 0) = (B r, 0)) :
   (lowerRightBlock A).IsInvertible := by
 apply invertible_surj
 intro v; obtain ⟨u, p⟩ := a.surjective (0, v)
 exact ⟨u.2, by rw[←snd_eq_lower h, p]⟩

lemma homotopic_block_diagonal {A : X → E×F →L[ℝ] E×F}
   {B : X→E→L[ℝ] E} (c : Continuous A)(d : Continuous B)
   (a : ∀x, (A x).IsInvertible)
   (b : ∀x, (B x).IsInvertible)
   (h : ∀x r, A x (r, 0) = (B x r, 0)) :
   HomotopicOn A (fun x => (B x).prodMap (lowerRightBlock (A x))) univ (invertibles _ _) := by
 refine HomotopicOn.of_segments_subset c.continuousOn
   (((ContinuousLinearMap.prodMapL ℝ E E F F).continuous.comp
       (d.prodMk (continuous_lowerRightBlock.comp c))).continuousOn) fun x _ t _ => ?_
 refine invertible_of_blockTriangular (b x) (invertible_lower (a x) (h x)) (fun w => ?_)
   (fun w => ?_)
 · rw [add_apply, smul_apply, sub_apply, h]
   change _ + t • ((B x w, lowerRightBlock (A x) 0) - _) = _
   rw [map_zero, sub_self, smul_zero, add_zero]
 rw [add_apply, smul_apply, sub_apply]
 simp [snd_eq_lower (h x)]

end

section
open ContinuousLinearMap

lemma invertible_add_sq_zero {N : E→L[ℝ] E}
    (a : ∀u, N (N u) = 0) : (1+N).IsInvertible := by
 have e : (1+N)*(1-N) = 1 := by
   rw [add_mul, one_mul, mul_sub, mul_one, show N*N = 0 from ext a, sub_zero, sub_add_cancel]
 have d : (1-N)*(1+N) = 1 := by
   rw [mul_add, mul_one, sub_mul, one_mul, show N*N = 0 from ext a, sub_zero, sub_add_cancel]
 exact invertible_unit.mpr ⟨⟨_, _, e, d⟩, rfl⟩

lemma homotopic_add_sq_zero {N : X→E→L[ℝ] E}
    (c : Continuous N)(a : ∀x u, N x (N x u) = 0) :
    HomotopicOn (fun _ => 1) (fun x => 1+N x) univ (invertibles E E) := by
 apply HomotopicOn.of_segments_subset continuousOn_const (by fun_prop)
 intro x _ t _
 rw [add_sub_cancel_left]
 exact invertible_add_sq_zero fun u=>by simp [map_smul,a]

end

lemma exists_continuous_normalized_dual {v : X→E} (c : Continuous v) (n : ∀x, v x ≠ 0) :
   ∃g : X→E→L[ℝ] ℝ, Continuous g ∧ ∀x, g x (v x) = 1 := by
 have s x : toEuclidean (v x) ≠ 0 := (map_ne_zero_iff _ toEuclidean.injective).mpr (n x)
 refine ⟨fun x => ((‖toEuclidean (v x)‖ ^ 2)⁻¹ •
    innerSL ℝ (toEuclidean (v x))) ∘L toEuclidean.toContinuousLinearMap, ?_, fun x => ?_⟩
 · fun_prop (disch := simp[s])
 simp [s]

lemma exists_nonvanishing_shear {f : UnitCircle→ ℝ×F} (a : ∀x, SmoothAt f x) (n : ∀x, f x ≠ 0)
    (d : 2 ≤ finrank ℝ F) :
    ∃w : F, ∀x, (f x).2+(f x).1 • w ≠ 0 := by
 let C:={x|(f x).1≠0}
 let p := fun x => -(f x).1⁻¹ • (f x).2
 have z : SmoothDimLE 1 (p '' C) := by
    refine smoothDimLE_source _ (fun x (h : (f x).1≠0)=>?_) (fun _ _=>le_of_eq <| localDim_unitCircle _)
    unfold p;fun_prop
 obtain ⟨w, _, j⟩ := z.point localDim_low d isOpen_univ univ_nonempty
 refine ⟨w, fun x b => ?_⟩
 by_cases e : (f x).1 = 0
 · rw[e, zero_smul, add_zero] at b
   exact n x (Prod.ext e b)
 exact j ⟨x, e, by simp [p, (eq_neg_of_add_eq_zero_left b), smul_smul, e]⟩

variable {f g : X→ℝ×F} {v : X→F}
local notation "EL" => ℝ×F →L[ℝ] ℝ×F
open ContinuousLinearMap (fst snd inl inr lsmul)

lemma homotopic_shear (v : X→F) (c : Continuous v) :
   ∃M : X→EL, HomotopicOn (fun _ => 1) M univ (invertibles _ _) ∧
     ∀x p, M x p = (p.1, p.2+p.1• v x) :=
 let y (x : X) : ℝ→L[ℝ] F := (lsmul ℝ ℝ).flip (v x)
 ⟨fun x => 1+ inr .. ∘L y x ∘L fst ..,
   homotopic_add_sq_zero (by unfold y;fun_prop)
     (by intro x u; simp),fun x p=>Prod.ext (add_zero _) rfl⟩

lemma col_homotopicOn (c : Continuous f) (n : ∀x, (f x).2 ≠ 0) :
   ∃M : X→EL, HomotopicOn (fun _ => 1) M univ (invertibles _ _) ∧ ∀x, M x (f x) = (1, 0) := by
 obtain ⟨g, s, h⟩ := exists_continuous_normalized_dual c.snd n
 let Q : X→EL := fun x => inl .. ∘L ((1-(f x).1) • g x) ∘L snd ..
 have u x : (1+ Q x) (f x) = (1, (f x).2) := by
    rw [add_apply];unfold Q
    simp [Prod.ext_iff, h]

 obtain ⟨M, p, b⟩ := homotopic_shear (fun x => -(f x).2) (by fun_prop)
 refine ⟨_, p.compCLM (homotopic_add_sq_zero (N := Q) (by unfold Q;fun_prop) (by intro x u;unfold Q;simp)), ?_⟩
 intro x
 rw[ContinuousLinearMap.comp_apply, u, b]
 simp

lemma drop_column {A : UnitCircle → EL}
   (c : Continuous A)(a : ∀x, (A x).IsInvertible)(d : 2 ≤ finrank ℝ F) :
   ∃p : UnitCircle→(F→L[ℝ] F),
     Continuous p ∧ (∀x, (p x).IsInvertible) ∧
       HomotopicOn A (fun x => (1 : ℝ→L[ℝ] ℝ).prodMap (p x)) univ (invertibles _ _) := by
 obtain ⟨B, b, q⟩ := (smooth_approx isCompact_univ c.continuousOn).and_eventually
    (compactOpenNhds_rel isCompact_univ c.continuousOn invertibles_open
      (fun x _ => show A x ∈ invertibles _ _ from a x)) |>.exists
 have j := q (fun _ m => (b _ m).cont.continuousWithinAt) ∅ (fun _ w => w.2.elim)
 let r : ℝ×F := (1, (0 : F))
 have h := fun x => mem_invertibles.mp (j.swap.maps (mem_univ x))
 obtain ⟨v, z⟩ := exists_nonvanishing_shear (f := fun x => (B x r)) (by intro x;have := b x trivial;fun_prop)
    (fun x => (map_ne_zero_iff _ (h x).injective).mpr (by simp [r, Prod.ext_iff])) d
 obtain ⟨L, y, e⟩ := homotopic_shear (fun _ : UnitCircle => v) continuous_const
 have cB := continuousOn_univ.mp j.swap.cont
 have cL := continuousOn_univ.mp y.swap.cont
 obtain ⟨N, s, p⟩ := col_homotopicOn (f := fun x => L x (B x r)) (by fun_prop)
   (fun x => by rw[e];exact z x)
 let D : UnitCircle→EL := fun x => N x ∘L (L x ∘L B x)
 have t : HomotopicOn A D univ (invertibles _ _) := s.compCLM (y.compCLM j)
 have u (x : UnitCircle) (r' : ℝ) : D x (r', 0) = ((1 : ℝ→L[ℝ] ℝ) r', 0) := by
   rw[show (r', 0) = r' • r by unfold r;simp, map_smul]
   unfold D;rw[ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, p]
   simp
 have m := fun x => mem_invertibles.mp (t.swap.maps (mem_univ x))
 have g := continuousOn_univ.mp t.swap.cont
 exact ⟨_, continuous_lowerRightBlock.comp g, fun x => invertible_lower (m x) (u x),
    t.trans (homotopic_block_diagonal g continuous_const m (fun _ => invertible_one ℝ) u)⟩

end

end OAI.Geometry.DifferentialTopology

/-! Rotations represent oriented loops of plane frames. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

@[fun_prop] lemma continuous_circleParam : Continuous circleParam :=
  continuous_iff_continuousAt.mpr fun t => (smoothAt_circleParam t).cont

instance : PathConnectedSpace UnitCircle where
 joined x y := by
    obtain ⟨u, rfl⟩ := circleParam_surj x;obtain ⟨v, rfl⟩ := circleParam_surj y
    exact (PathConnectedSpace.joined u v).map continuous_circleParam
 nonempty:=by infer_instance

variable {X : Type}
 [TopologicalSpace X]

lemma homotopicOn_circle_consts {K : Set X} (x y : UnitCircle) :
    HomotopicOn (fun _ => x) (fun _ => y) K univ := by
 obtain ⟨p⟩ := PathConnectedSpace.joined x y
 exact HomotopicOn.intro (fun z => p.extend z.1) (by fun_prop) (fun _ _ => trivial)
    (fun _ _ => p.extend_zero) (fun _ _ => p.extend_one)

lemma NullhomotopicOn.by_angle {K : Set UnitCircle} {t : ℝ} (w : circleParam t ∉ K) :
    NullhomotopicOn univ id K := by
 have h : ContinuousOn (angle t) K :=
   fun _ i => (smoothAt_angle (ne_of_mem_of_not_mem i w)).cont.continuousWithinAt
 exact ⟨1, trivial, ((HomotopicOn.of_segments_subset (g := fun _ : UnitCircle => (0 : ℝ))
         (A := univ) h
   continuousOn_const (fun _ _ _ _ => trivial)).compWith continuous_circleParam.continuousOn
      (fun _ _ => mem_univ _)).congr (fun x _ => (circleParam_angle ..).symm) (fun _ _ => circleParam_zero.symm)⟩

/-- Suppress all motion near the complement. -/
lemma exists_localized_circleMap {p : UnitCircle→UnitCircle} (c : Continuous p) {U : Set UnitCircle}
   (o : IsOpen U)(w : U.Nonempty) :
   ∃f : UnitCircle→UnitCircle, (∀x, SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧
     HomotopicOn p f univ univ := by
 obtain ⟨x, v⟩ := w;obtain ⟨t, rfl⟩ := circleParam_surj x
 have h := NullhomotopicOn.by_angle (t := t) (K := Uᶜ) (not_not.mpr v)
 obtain ⟨z, _, d⟩ := h.compWith c.continuousOn (fun _ _ => mem_univ _)
 obtain ⟨g, q, j⟩ := HomotopicOn.extend isCompact_univ o.isClosed_compl.isCompact c.continuousOn
   isOpen_univ (fun _ _ => trivial) (fun _ _ => rfl) (d.trans (homotopicOn_circle_consts z 1))
 obtain ⟨f, ⟨a, b⟩, h⟩ := (smooth_approx_rel isCompact_univ o.isClosed_compl.isCompact q.swap.cont
   (h:=fun _=>1) (by intro _ _;fun_prop) (j.symm.mono inter_subset_left)).and_eventually
    (compactOpenNhds_rel isCompact_univ q.swap.cont isOpen_univ q.swap.maps) |>.exists
 exact ⟨f, fun x => a x trivial, b, q.trans (h (fun _ w => (a _ w).cont.continuousWithinAt) _
   (fun _ w => w.2.elim))⟩

lemma det_eq_apply_one {A : ℝ→L[ℝ] ℝ} : A.det = A 1 := by
 have h : A.toLinearMap = A 1 • LinearMap.id := LinearMap.ext fun v => by
   nth_rw 1 [show v = v • (1 : ℝ) by simp]
   rw[map_smul]
   simp [mul_comm]
 change LinearMap.det _ = _
 rw[h, LinearMap.det_smul];simp

lemma homotopic_pos_scalar {B : X→(ℝ→L[ℝ] ℝ)}
   (c : Continuous B)(i : ∀x, 0 < B x 1) : HomotopicOn B (fun _ => 1) univ (invertibles _ _) := by
 apply HomotopicOn.of_segments_subset c.continuousOn continuousOn_const;intro x _ t u
 apply invertible_det.mpr
 rw[det_eq_apply_one, add_apply, smul_apply, sub_apply, smul_eq_mul]
 change B x 1 + t * (1-_ ) ≠ 0
 exact ne_of_gt (by by_cases z:t=1
                    · subst t;ring_nf;norm_num
                    nlinarith [i x, u.1, u.2.lt_of_ne z, mul_pos (sub_pos.mpr (u.2.lt_of_ne z)) (i x)])

def rotation : UnitCircle → ℂ→L[ℝ] ℂ := fun x => (ContinuousLinearMap.mul ℝ ℂ) x.1

lemma rotation_apply (x : UnitCircle) (v : ℂ) : rotation x v = x.val * v := rfl

theorem norm_rotation (x : UnitCircle) (v : ℂ) : ‖rotation x v‖ = ‖v‖ := by
  rw [rotation_apply, norm_mul, mem_sphere_zero_iff_norm.mp x.prop, one_mul]

@[simp] lemma rotation_one : rotation 1 = 1 := ContinuousLinearMap.ext fun _ => one_mul _

@[fun_prop] lemma rotation_smoothAt (x : UnitCircle) : SmoothAt rotation x := by
  unfold rotation;fun_prop

@[fun_prop] lemma rotation_cont : Continuous rotation := by unfold rotation;fun_prop

lemma invertible_rotation (x : UnitCircle) : (rotation x).IsInvertible :=
  invertible_inj fun _ _ e => mul_left_cancel₀ (UnitSphere.coe_ne_zero _) e

lemma rotation_detSign (x : UnitCircle) : detSign (rotation x) = 1 :=
 Eq.trans (detSign_along isPreconnected_univ rotation_cont.continuousOn
     (fun _ _ => invertible_rotation _)
      (mem_univ x) (mem_univ 1)) (rotation_one ▸ detSign_one _)

section
variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def conjugate (M : E≃L[ℝ] F) (A : E→L[ℝ] E) : F→L[ℝ] F :=
 M.toContinuousLinearMap ∘L (A ∘L M.symm.toContinuousLinearMap)

variable {M : E≃L[ℝ] F} {A : E→L[ℝ] E}
omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F]

lemma conjugate_apply (u : F) : conjugate M A u = M (A (M.symm u)) := rfl

@[fun_prop] lemma cont_conjugate : Continuous (conjugate M) := by unfold conjugate;fun_prop

@[simp] lemma conjugate_one : conjugate M 1 = 1 :=
  ContinuousLinearMap.ext fun _ => ContinuousLinearEquiv.apply_symm_apply ..

@[simp] lemma conjugate_symm : conjugate M.symm (conjugate M A) = A :=
  ContinuousLinearMap.ext fun u => by simp [conjugate_apply]

lemma invertible_conjugate (a : A.IsInvertible) : (conjugate M A).IsInvertible :=
 ContinuousLinearMap.isInvertible_equiv.comp (a.comp ContinuousLinearMap.isInvertible_equiv)

lemma detSign_conjugate : detSign (conjugate M A) = detSign A := by
 rw[conjugate, detSign_comm ContinuousLinearMap.isInvertible_equiv]
 congr 1; exact ContinuousLinearMap.ext fun _=>by simp

lemma HomotopicOn.conjugate {p q : X→E→L[ℝ] E} {K : Set X} (h : HomotopicOn p q K (invertibles E E))
    (m : E≃L[ℝ] F) :
   HomotopicOn (conjugate m ∘ p) (conjugate m ∘ q) K (invertibles F F) :=
 h.compWith cont_conjugate.continuousOn fun _ w => invertible_conjugate w

end

lemma homotopic_id_of_fixes_ray {A : X→ℂ→L[ℝ] ℂ} {r : X→ℝ}
   (c : Continuous A)(a : ∀x, (A x).IsInvertible) (u : ∀x, detSign (A x) = 1)
   (d : Continuous r)(w : ∀x, 0 < r x)(j : ∀x, A x 1 = r x • 1) :
   HomotopicOn A (fun _ => 1) univ (invertibles ℂ ℂ) := by
 let M := Complex.equivRealProdCLM
 let G := fun x => conjugate M (A x)
 let B := fun x => r x • (1 : ℝ→L[ℝ] ℝ)
 have b x:0<B x 1:= by simp [B,w]
 have bi x : (B x).IsInvertible := invertible_det.mpr (det_eq_apply_one.trans rfl ▸ ne_of_gt (b x))
 have h (x : X) (s : ℝ) : G x (s, 0) = (B x s, 0) := by
   have v : M 1 = (1, 0) := rfl
   have h : M.symm (s, 0) = s•1 := M.injective (by rw[M.apply_symm_apply, map_smul, v];ext <;>simp)
   unfold G
   rw[conjugate_apply, h, map_smul, j, map_smul, map_smul, v]
   ext <;>simp[B, mul_comm]
 have g : Continuous G:=by unfold G;fun_prop
 have e := homotopic_block_diagonal g (B := B) (by unfold B;fun_prop) (fun x => invertible_conjugate (a x)) bi h

 have pos (x : X) : 0 < lowerRightBlock (G x) 1 := by
   have l := invertible_lower (invertible_conjugate (M := M) (a x)) (h x)
   have m := e.detSign_eq (mem_univ x)
   specialize u x
   simp only [G, detSign_conjugate, u, detSign_prod (bi x) l] at m
   rw [←det_eq_apply_one, ←detSign_eq_one_iff l]
   simpa [(detSign_eq_one_iff (bi x)).mpr (det_eq_apply_one ▸ b x)] using m.symm
 have f := e.trans ((homotopic_pos_scalar (by unfold B;fun_prop) b).prodMapCLM
    (homotopic_pos_scalar (by fun_prop) pos))
 change HomotopicOn G (fun _ => 1) _ _ at f
 exact (f.conjugate M.symm).congr
    (fun _ _ => conjugate_symm.symm) (fun _ _ => conjugate_one.symm)

variable {A : X→ ℂ→L[ℝ] ℂ}

lemma homotopic_rotation (c : Continuous A) (a : ∀x, (A x).IsInvertible)
    (u : ∀x, detSign (A x) = 1) :
   ∃p : X→UnitCircle, Continuous p ∧ HomotopicOn A (rotation ∘ p) univ (invertibles _ _) := by
 let p := fun x => direction (A x 1)
 have h x : A x 1 ≠ 0 := map_ne_zero_iff (A x) (a x).injective|>.mpr one_ne_zero
 have cp : Continuous p := continuous_iff_continuousAt.mpr fun x =>
    (SmoothAt.direction_smoothAt (h x)).cont.comp (f := fun x => A x 1) (by fun_prop)
 let B := fun x => rotation (p x)⁻¹ ∘L A x
 have i x : B x 1 = ‖A x 1‖ • 1 := by
    change (p x).val⁻¹ * A x 1 = _
    nth_rw 1 [←scale_direction (A x 1)]
    rw [show direction (A x 1) = p x from rfl, mul_smul_comm, inv_mul_cancel₀
        (UnitSphere.coe_ne_zero _)]
 have j := homotopic_id_of_fixes_ray (by fun_prop)
    (fun x => (invertible_rotation _).comp (a x)) (fun x => by rw[detSign_comp (invertible_rotation _) (a x), rotation_detSign, u, mul_one])
    (by fun_prop) (fun x => norm_pos_iff.mpr (h x)) i
 exact ⟨p, cp, ((HomotopicOn.refl (rotation_cont.comp cp).continuousOn
    (fun _ _ => show rotation _ ∈ invertibles _ _ from invertible_rotation _)).compCLM j).congr
       (fun x _ => ContinuousLinearMap.ext fun v => by
         show A x v = (p x).val * ((p x).val⁻¹ * _)
         rw [mul_inv_cancel_left₀ (UnitSphere.coe_ne_zero _)];rfl)
       (fun _ _ => rfl)⟩

lemma rotation_loop {A : UnitCircle→ ℂ→L[ℝ] ℂ}
   (c : Continuous A)(a : ∀x, (A x).IsInvertible) (u : detSign (A 1) = 1)
   {U : Set UnitCircle} (o : IsOpen U)(w : U.Nonempty) :
   ∃f : UnitCircle→UnitCircle, (∀x, SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧
     HomotopicOn A (rotation ∘ f) univ (invertibles _ _) := by
 obtain ⟨p, b, h⟩ := homotopic_rotation c a fun _ =>
   (detSign_along isPreconnected_univ c.continuousOn (fun x _ => a x) trivial trivial).trans u
 obtain ⟨f, s, t, q⟩ := exists_localized_circleMap b o w
 exact ⟨_,s,t,h.trans <| q.compWith rotation_cont.continuousOn (fun _ _=>invertible_rotation _)⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def invertiblesFixing (v:E) := {A:E→L[ℝ] E|A.IsInvertible ∧ A v=v}

open scoped Quaternion in
lemma invertiblesFixing_retract (h : finrank ℝ E = 4) {v : E} (w : v ≠ 0) :
   ∃r : (E→L[ℝ] E)→(E→L[ℝ] E), ContinuousOn r (invertibles E E) ∧ MapsTo r (invertibles E E)
     (invertiblesFixing v) ∧
      ∀A, A v = v → r A = A := by
 let C : E ≃L[ℝ] ℍ := (LinearEquiv.ofFinrankEq E ℍ
   (h.trans Quaternion.finrank_eq_four.symm)).toContinuousLinearEquiv
 have n : C v ≠ 0 := (map_ne_zero_iff _ C.injective).mpr w
 have g {A : E→L[ℝ] E} (a : A.IsInvertible) : C (A v) ≠ 0 := (map_ne_zero_iff _ C.injective).mpr
    ((map_ne_zero_iff _ a.injective).mpr w)
 let t := fun A : E→L[ℝ] E => C v * (C (A v))⁻¹
 refine ⟨fun A => C.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.mul ℝ ℍ (t A)) ∘L
     C.toContinuousLinearMap ∘L A, ?_, ?_, ?_⟩
 · unfold t; fun_prop (disch := intro A a; apply g; exact mem_invertibles.mp a)
 · intro A a; replace a := mem_invertibles.mp a
   have b : t A ≠ 0 := mul_ne_zero n (inv_ne_zero (g a))
   exact ⟨ContinuousLinearMap.isInvertible_equiv.comp
      ((invertible_inj (L := ContinuousLinearMap.mul ℝ ℍ (t A)) fun _ _ e => mul_left_cancel₀ b e).comp
        (ContinuousLinearMap.isInvertible_equiv.comp a)),
      by change C.symm (C v * _ * C (A v))=v
         rw [inv_mul_cancel_right₀ (g a), C.symm_apply_apply]⟩
 intro A a;refine ContinuousLinearMap.ext fun u => ?_
 show C.symm (t A * C (A u)) = A u
 simp [t, a, n]

variable {X : Type}
 [TopologicalSpace X]

omit [FiniteDimensional ℝ F] in
lemma fixes_axis_of_one {A : ℝ×F →L[ℝ] ℝ×F} (h : A (1, 0) = (1, 0)) (r : ℝ) :
    A (r, 0) = ((1 : ℝ→L[ℝ] ℝ) r, 0) := by
   rw [show (r, (0 : F)) = r • ((1 : ℝ), 0) by simp, map_smul, h]
   simp

lemma homotopicOn_lowerRightBlock
   {A : X→ℝ×F →L[ℝ] ℝ×F}
   (h : finrank ℝ F = 3)
   (q : HomotopicOn (fun _ => 1) A univ (invertibles _ _))
   (f : ∀x, A x (1, 0) = (1, 0)) :
   HomotopicOn (fun _ => 1) (lowerRightBlock ∘ A) univ (invertibles _ _) := by
 obtain ⟨r, c, m, e⟩ := invertiblesFixing_retract (E := ℝ×F) (by simp[finrank_prod, h])
    (v := (1, 0)) (by simp [Prod.ext_iff])
 exact (((q.compWith c m).congr (g' := A) (f' := fun _ => 1) (fun _ _ => (e 1 rfl).symm)
         (fun x _ => (e _ (f x)).symm)).compWith continuous_lowerRightBlock.continuousOn fun _ a =>
   show _ ∈ invertibles F F from invertible_lower a.1 (fixes_axis_of_one a.2))

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X E : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma IsFrame.unique {x : X} {A : E→L[ℝ] Ambient X}
   {L M : Ambient X→L[ℝ] E}(v : IsFrame x A L)(w : IsFrame x A M) : L = M :=
 ContinuousLinearMap.ext fun u => by
    rw [←v.coframe_tangentProj, ←w.right, v.left]

def circleFrame (x : UnitCircle) : ℝ →L[ℝ] Ambient UnitCircle :=
  ambientDeriv circleParam (angle 0 x)

def circleCoframe (x : UnitCircle) : Ambient UnitCircle→L[ℝ] ℝ :=
  inverseDeriv circleParam (angle 0 x)

lemma isFrameUnitCircle (x : UnitCircle) : IsFrame x (circleFrame x) (circleCoframe x) :=
 by have p:=(regularAt_circleParam (angle 0 x)).emb;rw[circleParam_angle] at p;exact p

@[simp] lemma circleFrame_circleParam (t : ℝ) :
    circleFrame (circleParam t) = ambientDeriv circleParam t :=
  ContinuousLinearMap.ext fun _ => by
 rw[circleFrame, smoothAt_circleParam.ambientDerivRule, smoothAt_circleParam.ambientDerivRule,
     circleParam_angle]

@[simp] lemma circleCoframe_circleParam (t : ℝ) :
    circleCoframe (circleParam t) = inverseDeriv circleParam t :=
  IsFrame.unique
    (circleFrame_circleParam t ▸ isFrameUnitCircle (circleParam t)) (regularAt_circleParam t).emb

lemma smoothAt_of_circleParam {f : UnitCircle→X} (h : ∀t, SmoothAt (f ∘ circleParam) t)
    (x : UnitCircle) :
    SmoothAt f x := by
 obtain ⟨t, rfl⟩ := circleParam_surj x
 obtain ⟨g, w⟩ := (regularAt_circleParam t).smoothInverseAt
 exact (w.smooth_inverse.compWith (g:=f ∘ circleParam) (by rw [w.left_apply];exact h _)).congr <|
    w.right.mono fun _ v => congrArg f v.symm

@[fun_prop] lemma smoothAt_circleFrame : ∀x, SmoothAt circleFrame x :=
 smoothAt_of_circleParam <| by
   rw [comp_def];simp_rw[circleFrame_circleParam];exact fun t => (smoothAt_circleParam t).ambientDeriv

@[fun_prop] lemma smoothAt_circleCoframe : ∀x, SmoothAt circleCoframe x :=
 smoothAt_of_circleParam <| by
   rw [comp_def];simp_rw[circleCoframe_circleParam];exact fun t => (regularAt_circleParam t).smoothAt_inverseDeriv

def circleOrientation : Orientation UnitCircle ℝ where
 read := frameSign circleCoframe (fun _ => 1)
 changeBasis := fun a _ v => frameSign_comp (isFrameUnitCircle _) _ a v
 locallyConstant x := ⟨_, _, (smoothAt_circleFrame x).cont, (smoothAt_circleCoframe x).cont,
    Eventually.of_forall fun _=>⟨isFrameUnitCircle _, by rw[frameSign_self (isFrameUnitCircle _),
                                                       frameSign_self (isFrameUnitCircle _)]⟩⟩

end

end OAI.Geometry.DifferentialTopology
