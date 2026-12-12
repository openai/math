import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import OAI.Geometry.DifferentialTopology.GeneralPosition

/-!
In the stable dimension range a homotopy of one column reduces a family of positive-determinant maps
to one smaller block. Induction gives paths to the identity.
-/

namespace OAI.Geometry.DifferentialTopology.PositiveDeterminant

open Set Function Filter _root_.Topology TopologicalSpace Metric

noncomputable section

set_option maxHeartbeats 600000

open OAI.Analysis.Calculus.SmoothInverse
open scoped ContDiff
variable {D E : Type*}
   [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
   [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_smooth_nonvanishing_approx {f : D→E} (c : Continuous f) {r : ℝ} (h : 0 < r)
    (d : Module.finrank ℝ D < Module.finrank ℝ E) :
    ∃ g : D→E, ContDiff ℝ ∞ g ∧ ∀ x, dist (g x) (f x) < r ∧ g x ≠ 0 := by
 obtain ⟨g, b, G, -⟩ := c.exists_contDiff_approx ⊤ continuous_const (fun _ => half_pos h)
 let Z := fun z : E×D => z.1+g z.2
 obtain ⟨a, l, v⟩ :=
   GeneralPosition.exists_of_haarAE_of_eventually
     (GeneralPosition.ae_regularAt_slice_of_parameter_lines Z d.le) (show ∀ᶠ a in 𝓝 (0 : E),
       ‖a‖ < r/2 from
    (((continuous_norm.tendsto (0:E)).eventually_lt_const (by simpa using half_pos h))))
 refine ⟨fun x => a+g x, contDiff_const.add b, fun x => ⟨?_, fun j =>
   d.ne (l x (SmoothNear.of_contDiff (contDiff_fst.add (b.comp contDiff_snd))) ?_ j).1⟩⟩
 · refine (dist_triangle _ (g x) _).trans_lt ?_
   rw [dist_eq_norm, add_sub_cancel_right]
   exact (add_lt_add v (G x)).trans_eq (add_halves _)
 intro y; exact ⟨y, fun _ => by dsimp [Z]; abel⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev timeInterval : Set ℝ := Icc 0 1

open unitInterval

/-- Continuous homotopy on C. Allows a general condition a for locations. -/
def HomotopicOnWith {S : Type*} [TopologicalSpace S] (C : Set S) (a : S→X→Prop) (f g : S→X) :
    Prop :=
   ∃ h : ℝ×S→X, ContinuousOn h (timeInterval ×ˢ C) ∧
      (∀x ∈ C, h (0, x) = f x ∧ h (1, x) = g x) ∧ ∀ r ∈ timeInterval, ∀x ∈ C, a x (h (r, x))

variable {S : Type*} [TopologicalSpace S] {C : Set S} {a : S→X→Prop} {f g j : S→X}

lemma HomotopicOnWith.refl (p : ContinuousOn f C) (m : ∀x ∈ C, a x (f x)) :
    HomotopicOnWith C a f f :=
  ⟨_, p.comp continuous_snd.continuousOn (mapsTo_snd_prod ..), fun _ _ => ⟨rfl, rfl⟩, fun _ _ => m⟩

lemma continuousOn_ite_of_closed_cover {A B : Set S} [DecidablePred (· ∈ A)]
   (cover : C ⊆ A∪B) (d : IsClosed A) (e : IsClosed B)
   (h : ContinuousOn f (C∩A)) (k : ContinuousOn g (C∩B))
   (t : EqOn f g (C∩A∩B)) :
   ContinuousOn (fun x => if x ∈ A then f x else g x) C := by
 -- Reduce to closed cover of C in subtype.
 rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
 apply ContinuousOn.mono (s := (Subtype.val ⁻¹' A) ∪ (Subtype.val ⁻¹' B))
 · apply ContinuousOn.union_of_isClosed _ _
     (d.preimage continuous_subtype_val) (e.preimage continuous_subtype_val)
   · refine ContinuousOn.congr (h.comp continuous_subtype_val.continuousOn
       (fun x y => ⟨x.prop, y⟩)) (fun x y => ite_eq_left y)
   · refine ContinuousOn.congr (k.comp continuous_subtype_val.continuousOn
       (fun x y => ⟨x.prop, y⟩)) (fun x y => ?_ )
     dsimp [domRestrict]; split
     · exact t ⟨⟨x.prop, by assumption⟩, y⟩
     exact rfl
 exact fun x _ => cover x.prop

lemma HomotopicOnWith.trans (p : HomotopicOnWith C a f g) (k : HomotopicOnWith C a g j) :
    HomotopicOnWith C a f j := by
 obtain ⟨u, c, T, R⟩ := p
 obtain ⟨v, d, U, P⟩ := k
 let t(x : ℝ×S) := (if 2*x.1 ≤ 1 then u (2*x.1, x.2) else v (2*x.1-1, x.2))

 have R1 {x : ℝ} (w : x ∈ timeInterval) (h : 2*x ≤ 1) : 2*x ∈ timeInterval := ⟨by linarith [w.1], h⟩
 have R2 {x : ℝ} (w : x ∈ timeInterval) (h : 1 ≤ 2*x) : 2*x-1 ∈ timeInterval :=
   ⟨by linarith , by linarith [w.2]⟩
 refine ⟨t, ?_, fun x h => by norm_num [t, T x h, U x h], fun x h y z => ?_⟩
 · exact continuousOn_ite_of_closed_cover (A:={x:ℝ×S|2*x.1≤ 1}) (B:={x:ℝ×S|1≤ 2*x.1}) (C:=timeInterval ×ˢ C)
     (fun x _ => le_total (2*x.1) 1) (isClosed_le (by fun_prop) continuous_const)
     (isClosed_le continuous_const (by fun_prop))
     (c.comp (show ContinuousOn (fun x : ℝ×S => (2*x.1, x.2)) _ from by fun_prop)
      (fun _ h => ⟨R1 h.1.1 h.2, h.1.2⟩))
     (d.comp (show ContinuousOn (fun x : ℝ×S => (2*x.1-1, x.2)) _ from by fun_prop)
      (fun _ h => ⟨R2 h.1.1 h.2, h.1.2⟩))
     (by intro x h; dsimp only [comp_apply];rw [le_antisymm (a := 2*x.1) (b := 1) h.1.2 h.2, sub_self, (T _ h.1.1.2).2, (U _ h.1.1.2).1])
 dsimp [t]; split
 · exact R _ (R1 h ‹_›) _ z
 rename_i v; exact P _ (R2 h (not_le.mp v).le) _ z

end

end OAI.Geometry.DifferentialTopology.PositiveDeterminant

/-! ## Homotopies of linear groups in low degrees -/

namespace OAI.Geometry.DifferentialTopology.PositiveDeterminant

open Set Function Filter _root_.Topology TopologicalSpace Metric

noncomputable section

set_option maxHeartbeats 600000

open OAI.Analysis.Calculus.SmoothInverse
open scoped ContDiff
variable {E F G D : Type} {X : Type} [TopologicalSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

variable {Y : Type} [TopologicalSpace Y]

lemma exists_nonvanishing_extension {f : D→E} {K : Set D} (k : IsCompact K) (c : ContinuousOn f K)
    (v : ∀x ∈ K, f x ≠ 0) (d : Module.finrank ℝ D < Module.finrank ℝ E) :
    ∃g : D→E, Continuous g ∧ EqOn g f K ∧ ∀x, g x ≠ 0 := by
 let e : E≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
 let := TietzeExtension.of_homeo e.toHomeomorph
 let F : C(K, E) := ⟨_, continuousOn_iff_continuous_domRestrict.mp c⟩
 obtain ⟨u, q⟩ := ContinuousMap.exists_restrict_eq k.isClosed F
 have i : EqOn u f K := fun x t => DFunLike.congr_fun q ⟨x, t⟩
 obtain ⟨a, p, A⟩ := k.exists_forall_le' u.continuous.norm.continuousOn
    (fun x y => norm_pos_iff.mpr ((i y) ▸ v x y))
 obtain ⟨r, h, y⟩ := exists_between p
 obtain ⟨g, t, j⟩ := exists_smooth_nonvanishing_approx u.continuous h d
 obtain ⟨b, w, z, -, Q, b01⟩ :=
   exists_smooth_cutoff k (isOpen_lt (continuous_const (y := r)) u.continuous.norm)
   (fun x d => y.trans_le (A x d))

 have C : Continuous b := w.continuous
 have T := t.continuous
 refine ⟨fun x=>b x•u x+(1-b x)•g x, by fun_prop,fun x c=>by
    simp [Q.self_of_nhdsSet x c, i c], fun x l => ?_⟩
 by_cases B : x ∈ tsupport b
 · have e := convex_ball (u x) r (mem_ball_self h) (show g x ∈ _ from (j x).1)
      (b01 x).1 (sub_nonneg.mpr (b01 x).2) (add_sub_cancel ..)
   dsimp only at l
   rw [l, mem_ball, dist_zero_left] at e
   exact asymm e (z B)
 simp [image_eq_zero_of_notMem_tsupport B, (j x).2] at l

/-- Rel a compact set where already at desired value. -/
lemma exists_nonvanishing_homotopy_rel {K B : Set D} {f : D→E} {e : E}
    (k : IsCompact K) (b : IsClosed B) (c : ContinuousOn f K)
    (h : ∀x ∈ K, f x ≠ 0) (u : e ≠ 0) (w : ∀x ∈ K, x ∈ B→f x = e)
    (r : Module.finrank ℝ (ℝ×D) < Module.finrank ℝ E) :
    ∃H : ℝ×D→E, Continuous H ∧ (∀x, H x ≠ 0) ∧
      ∀x ∈ K, H (0, x) = f x ∧ H (1, x) = e ∧ (x ∈ B→∀t ∈ timeInterval, H (t, x) = e) := by
 let C := ({0} : Set ℝ)×ˢK
 let N := (({1} : Set ℝ)×ˢK) ∪ timeInterval×ˢ(K∩B)

 classical
 have d : IsCompact C := isCompact_singleton.prod k
 have p : IsCompact N := (isCompact_singleton.prod k).union
        (isCompact_Icc.prod (k.inter_right b))
 let a (x : ℝ×D) := if x ∈ C then f x.2 else e
 have M {x} (z : x ∈ N) : a x = e := by
    cases x with | mk t y=>
    dsimp only [a]; split_ifs with d
    · rcases d with ⟨(_ : (t : ℝ) = 0), _⟩
      subst t
      rcases z with z|z
      · norm_num at z
      exact w _ z.2.1 z.2.2
    exact rfl
 obtain ⟨H, R, F, P⟩ :=
   exists_nonvanishing_extension (f := a) (d.union p) (ContinuousOn.union_of_isClosed
       ((c.comp continuous_snd.continuousOn mapsTo_snd_prod).congr
         (fun _ t => ite_eq_left t))
       (continuousOn_const.congr fun _ t => M t)
       d.isClosed p.isClosed)
       (fun x m => m.elim (fun m => by simpa only [a, ite_eq_left m] using h _ m.2)
          fun m => M m ▸ u) r
 let A : EqOn H _ N := EqOn.trans (F.mono subset_union_right)
         (show EqOn a (fun _ => e) N from fun _ v => M v)
 exact ⟨_, R, P, fun x t =>
    ⟨(F (Or.inl (show (0, x) ∈ C from ⟨rfl, t⟩))).trans (ite_eq_left ⟨rfl, t⟩),
     A (Or.inl ⟨rfl, t⟩), fun i r s => A (Or.inr ⟨s, t, i⟩)⟩⟩

lemma forall_of_locallyConstant [PreconnectedSpace X] (P : X→Prop) (h : ∀x, ∀ᶠ y in 𝓝 x, P x ↔ P y)
    {x} (d : P x) (y) : P y := by
 have o:IsClopen {x|P x}:= by
    exact ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun x k =>
       (h x).mono fun _ d => mt d.mpr k)), isOpen_iff_mem_nhds.mpr fun x k =>
        (h x).mono fun _ d => d.mp k⟩
 exact isPreconnected_univ.subset_isClopen o ⟨x, trivial, d⟩ (mem_univ y)

open ContinuousLinearMap
namespace Column

theorem exists_normalized_covector (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ r : E→E→L[ℝ]ℝ, ∀x ≠ 0, ContinuousAt r x ∧ r x x = 1 := by
 let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
 let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [F])
 refine ⟨fun x => (‖e x‖^2)⁻¹•((innerSL ℝ (e x)) ∘L (e : E→L[ℝ]F)), fun x d => ?_⟩
 have v : ‖e x‖^2 ≠ 0 :=
   pow_ne_zero _ (norm_ne_zero_iff.mpr ((map_ne_zero_iff _ e.injective).mpr d))
 exact ⟨by fun_prop (disch := assumption), by simpa [real_inner_self_eq_norm_sq] using inv_mul_cancel₀ v⟩

end Column

abbrev Endomorphism (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E] := E→L[ℝ]E
-- Our homotopies take place here.
def PosDetRel {X : Type} (B : Set X) (x : X) (L : Endomorphism E) := 0 < L.det ∧ (x ∈ B→L = 1)

omit [FiniteDimensional ℝ E] in
@[simp] lemma det_one : (1 : Endomorphism E).det = 1 := LinearMap.det_id

omit [FiniteDimensional ℝ E] in
lemma det_mul_endomorphism (A B : Endomorphism E) : (A*B).det = A.det*B.det :=
   LinearMap.det_comp ..

lemma isInvertible_iff_det_ne_zero {A : Endomorphism E} : A.IsInvertible ↔ A.det ≠ 0 := by
   rw [(GeneralPosition.isInvertible_iff_of_finrank_eq rfl).2, ContinuousLinearMap.det, Ne,
       LinearMap.det_eq_zero_iff_ker_ne_bot]
   rw [Classical.not_not, LinearMap.ker_eq_bot];rfl

variable {K B : Set X} {f g : X→Y}

lemma HomotopicOnWith.right {a : X→Y→Prop} (h : HomotopicOnWith K a f g) :
    ContinuousOn g K ∧ ∀x ∈ K, a x (g x) := by
    obtain ⟨u, c, d, e⟩ := h
    refine ⟨((c.comp (continuousOn_const.prodMk continuousOn_id)
       (fun x z=> ⟨show 1∈timeInterval from by simp [timeInterval],z⟩)).congr
       (fun x z => (d _ z).2.symm)), fun x z => ?_⟩
    rw [←(d x z).2]
    exact e _ (by simp [timeInterval]) _ z

variable {f : X→Endomorphism E}

theorem Column.lift_homotopy {L : X→Endomorphism E} {e : E}
    (k : IsCompact K) (d : ContinuousOn L K) (v : ∀x ∈ K, PosDetRel B x (L x))
    {H : ℝ×X→E} (t : Continuous H)
    (w : ∀x, H x ≠ 0)
    (i : ∀x ∈ K, H (0, x) = L x e)
    (s : ∀q ∈ timeInterval, ∀x ∈ K, x ∈ B→H (q, x) = e) :
    ∃g : X→Endomorphism E, HomotopicOnWith K (PosDetRel B) L g ∧ ∀x ∈ K, g x e = H (1, x) := by
 obtain ⟨r, j⟩ := Column.exists_normalized_covector E
 let A := fun (u : ℝ×E×E) => (1 : Endomorphism E) + u.1 •
     (smulRightL ℝ E E (r u.2.1) (u.2.2-u.2.1))
 have Rest (q:ℝ) a:A (q,a,a)=1 := by simp [A]
 have C {u b c}(d : b ≠ 0) : ContinuousAt A (u, b, c) :=
    continuousAt_const.add (continuousAt_fst.smul
      (((smulRightL ℝ E E).continuous.continuousAt.comp
        ((j _ d).1.comp (continuousAt_fst.comp continuousAt_snd))).clm_apply
         ((continuousAt_snd.snd).sub (continuousAt_snd.fst))))

 let P (q : unitInterval) :=
   ∃g : X→Endomorphism E, HomotopicOnWith K (PosDetRel B) L g ∧ ∀x ∈ K, g x e = H (q, x)
 let V (q a : unitInterval) := ∀j ∈ timeInterval, ∀x ∈ K, 0 < (A (j, H (q, x), H (a, x))).det
 have move (q a : unitInterval) (y : V q a) : P q→P a := by
    rintro ⟨g, h, b⟩
    let m (u : ℝ×X) := A (u.1, H (q, u.2), H (a, u.2))*g u.2
    refine ⟨_, HomotopicOnWith.trans h ⟨m, ?_, fun x t => ⟨by simp [m, A], rfl⟩,
       fun i v x l => ⟨?_, ?_⟩⟩, ?_⟩
    · intro u k
      exact (((C (w _)).comp_of_eq (show ContinuousAt (fun n : ℝ×X =>
        (n.1,H (q,n.2),H (a,n.2))) u from by fun_prop) rfl).continuousWithinAt).mul
         ((h.right.1.comp continuous_snd.continuousOn mapsTo_snd_prod) u k)
    · unfold m; rw [det_mul_endomorphism]; exact mul_pos (y i v x l) (h.right.2 x l).1
    · intro j; dsimp [m]; rw [s _ q.prop _ l j, s _ a.prop _ l j, Rest, one_mul]; exact (h.right.2 x l).2 j
    intro x l; dsimp [m]
    rw [mul_def, ContinuousLinearMap.comp_apply, b _ l]
    simp [A, (j _ (w _)).2]

 have Q (q : unitInterval) : ∀ᶠ a : unitInterval in 𝓝 q, ∀j ∈ timeInterval, ∀x ∈ K,
       0 < (A (j, H ((q : ℝ), x), H (a, x))).det ∧ 0 < (A (j, H (a, x), H ((q : ℝ), x))).det := by
    let D (a : unitInterval) (p : ℝ × X) :=
      0 < (A (p.1, H (q, p.2), H (a, p.2))).det ∧
      0 < (A (p.1, H (a, p.2), H (q, p.2))).det
    have dc : IsCompact (timeInterval ×ˢ K) := isCompact_Icc.prod k
    have h : ∀ᶠ u in 𝓝 q ×ˢ 𝓝ˢ (timeInterval ×ˢ K), D u.1 u.2 := by
      rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq dc]
      refine eventually_nhdsSet_iff_forall.mpr ?_
      rintro ⟨a, r, x⟩ ⟨hq, _⟩
      change a = q at hq
      subst a
      have hf : ContinuousAt (fun u : unitInterval × ℝ × X => H (q, u.2.2)) (q, r, x) := by
        fun_prop
      have hg : ContinuousAt (fun u : unitInterval × ℝ × X => H (u.1, u.2.2)) (q, r, x) := by
        fun_prop
      have hj : ContinuousAt (fun u : unitInterval × ℝ × X => u.2.1) (q, r, x) := by
        fun_prop
      have hp : 0 < (A (r,H (q,x),H (q,x))).det := by rw [Rest, det_one]; exact zero_lt_one
      have hv := continuous_det.continuousAt.eventually_mem (lt_mem_nhds hp)
      exact (((C (w _)).comp_of_eq (hj.prodMk (hf.prodMk hg)) rfl).eventually_mem hv).and
        (((C (w _)).comp_of_eq (hj.prodMk (hg.prodMk hf)) rfl).eventually_mem hv)
    exact h.curry.mono fun a ha j hj x hx => ha.self_of_nhdsSet (j, x) ⟨hj, hx⟩

 exact forall_of_locallyConstant P (fun q => (Q q).mono fun _ h => ⟨move _ _
       (fun _ l _ d => (h _ l _ d).1),
     move _ _ (fun _ l _ d => (h _ l _ d).2)⟩) (x := 0)
     ⟨L, HomotopicOnWith.refl d v, fun x h => (i _ h).symm⟩ 1

lemma det_blockTriangular {L : Endomorphism (E×F)} {A : Endomorphism E} {B : Endomorphism F}
   (h : ∀x, L (x, 0) = (A x, 0)) (v : ∀y, (L (0, y)).2 = B y) : L.det = A.det*B.det := by
 classical
 let m := Module.Free.chooseBasis ℝ E
 let n := Module.Free.chooseBasis ℝ F
 let M := LinearMap.toMatrix m m A.toLinearMap
 let D := LinearMap.toMatrix n n B.toLinearMap
 let C := LinearMap.toMatrix n m
   (fst ℝ _ F ∘L L ∘L inr ℝ E F).toLinearMap
 have U : LinearMap.toMatrix (m.prod n) (m.prod n) L.toLinearMap = Matrix.fromBlocks M C 0 D := by
    ext (r|r) (s|s) <;> simp [LinearMap.toMatrix_apply,h,M,C,D,v]
 simp only [det, ←LinearMap.det_toMatrix (m.prod n) L.toLinearMap, U,
     Matrix.det_fromBlocks_zero₂₁, D, M, LinearMap.det_toMatrix]

def rightBlock (L : Endomorphism (E×F)) := snd ℝ E F ∘L L ∘L inr ℝ E F

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma rightBlock_one : rightBlock (1 : Endomorphism (E×F)) = 1 := by ext;rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[fun_prop]
lemma continuous_rightBlock : Continuous (@rightBlock E F _ _ _ _) :=
   continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

lemma det_eq_det_rightBlock {L : Endomorphism (E×F)} (h : ∀x : E, L (x, 0) = (x, 0)) :
    L.det = (rightBlock L).det := by
    simpa using (det_blockTriangular (A := (1 : Endomorphism E)) (B := rightBlock L) h fun _ => rfl)

def extendById (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E] (q : Endomorphism F) :
    Endomorphism (E×F) :=
    (fst ℝ E F).prod (q.comp (snd ℝ E F))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem extendById_apply (p : Endomorphism F) (x : E × F) :
    extendById E p x = (x.1, p x.2) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem extendById_one : extendById E (1 : Endomorphism F) = 1 := by ext <;> rfl

@[simp] theorem det_extendById (q : Endomorphism F) : (extendById E q).det = q.det := by
   simpa using det_blockTriangular (L := extendById E q) (A := (1 : Endomorphism E)) (B := q)
     (by simp) fun y => rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[fun_prop]

lemma continuous_extendById : Continuous (extendById E (F := F)) := by
    have u (A:Endomorphism F): extendById E A=(inl ℝ E F ∘L fst ℝ E F)+(inr ℝ E F ∘L A ∘L snd ℝ E F):=by ext <;>simp
    rw [funext u]
    fun_prop

lemma Column.homotopic_extendById {K B : Set D} {L : D→Endomorphism (ℝ×F)}
    (k : IsCompact K) (b : IsClosed B) (c : ContinuousOn L K)
    (v : ∀x ∈ K, PosDetRel B x (L x))
    (r : Module.finrank ℝ (ℝ×D) < Module.finrank ℝ (ℝ×F)) :
     ∃f : D→Endomorphism F, HomotopicOnWith K (PosDetRel B) L (fun y => extendById ℝ (f y)) ∧
         ContinuousOn f K ∧ ∀x ∈ K, PosDetRel B x (f x) := by
 let e : ℝ×F := (1, 0)
 have u:e≠0:=by simp [e,Prod.ext_iff]
 have w : ∀x ∈ K, L x e ≠ 0 := fun x t =>
    (map_ne_zero_iff _ ((GeneralPosition.isInvertible_iff_of_finrank_eq rfl).2.mp (isInvertible_iff_det_ne_zero.mpr (v _ t).1.ne'))).mpr u
 obtain ⟨H, d, S, Y⟩ := exists_nonvanishing_homotopy_rel k b (c.clm_apply continuousOn_const) w u
     (fun x t i => by simp [(v _ t).2 i]) r
 obtain ⟨A, f, h⟩ := Column.lift_homotopy k c v d S (fun x t => (Y x t).1) fun m g x v i =>
        (Y x v).2.2 i m g
 have M x(t : x ∈ K)(w : ℝ) : A x (w, 0) = (w, 0) := by
     have d' : (w,0)=w•e := by simp [e,Prod.smul_mk]
     rw [d', map_smul, h _ t, (Y _ t).2.1]

 have V x (t : x ∈ K) : PosDetRel B x (rightBlock (A x)) :=
    ⟨(det_eq_det_rightBlock (M _ t) ▸ (f.right.2 x t).1), fun v => by rw [(f.right.2 _ t).2 v, rightBlock_one]⟩
 let g := rightBlock ∘ A
 let W(t : ℝ×D) := A t.2 + t.1•(extendById ℝ (g t.2)-A t.2)
 have D : ContinuousOn (A ∘ Prod.snd) (timeInterval×ˢK) :=
    f.right.1.comp continuous_snd.continuousOn mapsTo_snd_prod
 refine ⟨g, f.trans ⟨W, D.add (continuous_fst.continuousOn.smul
      ((continuous_extendById.comp_continuousOn (continuous_rightBlock.comp_continuousOn D)).sub D)),
       fun x u=>by simp [W],?_⟩,continuous_rightBlock.comp_continuousOn f.right.1,V⟩
 intro t d x u
 have Q : (W (t, x)).det = 1*(g x).det := by
    rw [det_blockTriangular (A := (1 : Endomorphism ℝ)) (B := g x)]
    · simp
    · intro y;simp [W, M _ u]
    intro y; simp [W, g, rightBlock]
 refine ⟨by simpa [Q, g] using (V x u).1, ?_⟩
 intro e;dsimp [W, g];simp [(f.right.2 _ u).2 e]

def PosDetJoinedToOne (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
    ∀A:Endomorphism E,0<A.det→JoinedIn {L:Endomorphism E|0<L.det} A 1

lemma PosDetJoinedToOne.prod_real (h : PosDetJoinedToOne F) (r : 0 < Module.finrank ℝ F) :
    PosDetJoinedToOne (ℝ×F) := by
 intro A d
 let D := Fin 0→ℝ
 obtain ⟨f, ⟨u, k, e, b⟩, _, v⟩ :=
   Column.homotopic_extendById (L := fun _ : D => A) (isCompact_singleton (x := 0))
     isClosed_empty continuousOn_const (fun _ _ => ⟨d, fun a => a.elim⟩)
     (by simpa [D] using r)
 refine (JoinedIn.ofLine
   (k.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : D))))
      (fun _ t => ⟨t, rfl⟩))
   (e 0 rfl).1 (e 0 rfl).2 (by rintro _ ⟨y,g,rfl⟩; exact (b _ g _ rfl).1)).trans ?_
 rw [←extendById_one (E := ℝ) (F := F)]
 exact ((h _ (v _ rfl).1).map continuous_extendById.continuousOn).mono (by rintro _ ⟨y, z, rfl⟩;simpa using z)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma det_arrowCongr (e : E≃L[ℝ]F) (A : E→L[ℝ]E) :
    (e.arrowCongr e A).det = A.det := LinearMap.det_conj _ e.toLinearEquiv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma arrowCongr_one (e : E≃L[ℝ]F) : e.arrowCongr e 1 = 1 := by ext; simp

lemma PosDetJoinedToOne.of_finrank_eq (h : PosDetJoinedToOne F) (d : Module.finrank ℝ F =
      Module.finrank ℝ E) :
    PosDetJoinedToOne E := by
 let e : F≃L[ℝ]E := ContinuousLinearEquiv.ofFinrankEq d
 intro A p
 have j : 0 < ((e.arrowCongr e).symm A).det := by
    change 0 < (e.symm.arrowCongr e.symm A).det
    simpa using p
 simpa only [ContinuousLinearEquiv.apply_symm_apply, arrowCongr_one] using ((h _ j).map
     (e.arrowCongr e).continuous.continuousOn).mono
     (V:={x|0<x.det}) (by rintro _ ⟨x,v,rfl⟩;simpa using v)

lemma det_real_eq_apply_one (A : Endomorphism ℝ) : A.det = A 1 := by
 let x := A 1
 have : A=x•(1:Endomorphism ℝ):=by ext;simp [x]
 change A.det = x
 calc _= _ := congr_arg _ this
      _=_ := by simp

lemma posDetJoinedToOne_real : PosDetJoinedToOne ℝ := by
 intro A d
 refine JoinedIn.ofLine (f := fun r => r • (1 : Endomorphism ℝ) + (1-r) • A)
    (by fun_prop) (by simp) (by simp) ?_
 rintro _ ⟨r, ⟨r0, r1⟩, rfl⟩
 simp
 rw [det_real_eq_apply_one] at d
 rcases r1.eq_or_lt with rfl|w
 · simp
 exact add_pos_of_nonneg_of_pos r0 (by exact mul_pos (by linarith) d)

theorem posDetJoinedToOne_of_finrank_succ {n : ℕ} (d : Module.finrank ℝ E = n+1) :
    PosDetJoinedToOne E := by
 induction n generalizing E with
 | zero=> exact posDetJoinedToOne_real.of_finrank_eq (by simp [d])
 | succ n i =>
   exact ((i (E := Fin (n+1)→ℝ) (by simp)).prod_real (by simp)).of_finrank_eq
      (by simp [d];omega)

variable (E)

theorem posDetJoinedToOne : PosDetJoinedToOne E := by
 cases m : Module.finrank ℝ E with
 | zero=>
    have : Subsingleton E := Module.finrank_zero_iff.mp m
    intro A d;rw [show A = 1 from ContinuousLinearMap.ext (fun _ => Subsingleton.elim ..)]
    apply JoinedIn.refl; simp
 | succ _=>exact posDetJoinedToOne_of_finrank_succ m

theorem isPreconnected_posDet : IsPreconnected {L:Endomorphism E|0<L.det} :=
  (show IsPathConnected {L:Endomorphism E|0<L.det} from ⟨1,by simp,fun x d=>(posDetJoinedToOne _ x d).symm⟩).isConnected.2

end

end OAI.Geometry.DifferentialTopology.PositiveDeterminant
