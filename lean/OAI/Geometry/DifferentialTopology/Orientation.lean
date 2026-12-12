import OAI.Analysis.Calculus.LinearOperators
import OAI.Geometry.DifferentialTopology.NormalFrames
import OAI.LinearAlgebra.PositiveDet

/-!
Determinant signs compare tangent frames. They define local signs of regular maps and orientations
of products and pullbacks.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section

def detSign (A : E→L[ℝ] E) : ℤˣ := if 0 ≤ A.det then 1 else -1

variable {A B : E→L[ℝ] E}

omit [FiniteDimensional ℝ E] in
lemma detSign_of_pos (a : 0 < A.det) : detSign A = 1 := ite_eq_left a.le

omit [FiniteDimensional ℝ E] in
lemma detSign_pos (a : 0 ≤ A.det) : detSign A = 1 := ite_eq_left a

omit [FiniteDimensional ℝ E] in
lemma detSign_minus (a : A.det < 0) : detSign A = -1 := ite_eq_right a.not_ge

lemma detSign_split (a : A.IsInvertible) :
    (detSign A = 1 ∧ 0 < A.det) ∨ (detSign A = -1 ∧ A.det < 0) :=
 (invertible_det.mp a).symm.lt_or_gt.imp (fun i => ⟨detSign_of_pos i, i⟩)
   (fun i => ⟨detSign_minus i, i⟩)

lemma detSign_eq_one_iff (a : A.IsInvertible) : detSign A = 1 ↔ 0 < A.det := by
 rcases detSign_split a with ⟨r,s⟩|⟨r,s⟩
 · exact iff_of_true r s
 rw[r];exact iff_of_false (by decide) (not_lt.2 s.le)

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
lemma detSign_compWith {B : F→L[ℝ] F} {D : H→L[ℝ] H}
    (a : A.IsInvertible)(b : B.IsInvertible) (e : D.det = A.det*B.det) :
    detSign D = detSign A*detSign B := by
 rcases detSign_split a with ⟨r,s⟩|⟨r,s⟩ <;>
   rcases detSign_split b with ⟨i,j⟩|⟨i,j⟩
 · rw[detSign_of_pos (A := D) (e.symm ▸ mul_pos s j), r, i, one_mul]
 · rw[detSign_minus (A := D) (e.symm ▸ mul_neg_of_pos_of_neg s j), r, i, one_mul]
 · rw[detSign_minus (A := D) (e.symm ▸ mul_neg_of_neg_of_pos s j), r, i, mul_one]
 rw[detSign_of_pos (A := D) (e.symm ▸ mul_pos_of_neg_of_neg s j), r, i];decide

lemma detSign_comp (a : A.IsInvertible) (b : B.IsInvertible) :
    detSign (A ∘L B) = detSign A*detSign B :=
 detSign_compWith a b (LinearMap.det_comp ..)

@[simp] lemma detSign_one (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E] :
   detSign (1 : E→L[ℝ] E) = 1 := detSign_of_pos (show 0 < LinearMap.det (1 : E→ₗ[ℝ]E) by simp)

lemma detSign_prod {B : F→L[ℝ] F} (a : A.IsInvertible) (b : B.IsInvertible) :
    detSign (A.prodMap B) = detSign A*detSign B := detSign_compWith a b (LinearMap.det_prodMap ..)

lemma detSign_inv (a : A.IsInvertible) : detSign A.inverse = detSign A := by
 have r := detSign_comp a.inverse a
 rw[a.inverse_comp_self, show ContinuousLinearMap.id ℝ E = 1 from rfl, detSign_one] at r
 exact mul_right_cancel (r.symm.trans (Int.units_mul_self _).symm)

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F] in
lemma detSign_comm {f : E→L[ℝ] F} {g : F→L[ℝ] E} (h : f.IsInvertible) :
    detSign (f ∘L g) = detSign (g ∘L f) := by
 obtain ⟨b, rfl⟩ := h
 suffices e : (b.toContinuousLinearMap ∘L g).det = (g ∘L b.toContinuousLinearMap).det by
   rw[detSign, e];rfl
 have m := LinearMap.det_conj (g ∘L b.toContinuousLinearMap).toLinearMap b.toLinearEquiv
 rw[ContinuousLinearMap.det, ContinuousLinearMap.det, ←m]
 congr 1
 ext x
 change b (g x) = b (g (b (b.symm x)))
 rw[b.apply_symm_apply]

lemma detSign_eventually (a : A.IsInvertible) : detSign =ᶠ[𝓝 A] fun _ => detSign A := by
 rcases detSign_split a with ⟨i,j⟩|⟨i,j⟩
 · filter_upwards[ContinuousLinearMap.continuous_det.continuousAt.eventually
       (lt_mem_nhds j)] with _ r
   exact (detSign_of_pos r).trans i.symm
 filter_upwards[ContinuousLinearMap.continuous_det.continuousAt.eventually
       (gt_mem_nhds j)] with _ r
 exact (detSign_minus r).trans i.symm

end

variable {X : Type*}[TopologicalSpace X] {K : Set X}

lemma detSign_along {f : X→E→L[ℝ] E} (a : IsPreconnected K) (c : ContinuousOn f K)
    (m : MapsTo f K (invertibles E E)) {s t : X}(i : s ∈ K)(j : t ∈ K) : detSign (f s) =
      detSign (f t) :=
 a.induction₂' (fun s t => detSign (f s) = detSign (f t))
   (fun _ u => ((c _ u).eventually (detSign_eventually (m u))).mono fun _ r => ⟨r.symm, r⟩)
   (fun _ _ _ _ _ _ => Eq.trans) i j

variable {A : E→L[ℝ] E}

omit [FiniteDimensional ℝ E] in
private lemma det_pos_on_segment {I : Type} [Fintype I][DecidableEq I][Subsingleton I]
    (b : Basis I ℝ E)(d : 0 < A.det)(t : ℝ)(i : t ∈ timeInterval) :
    0 < ((1-t) • (1 : E→L[ℝ] E) +t • A).det := by
 have h : 0 < LinearMap.det A.toLinearMap := d
 show 0 < LinearMap.det ((1-t) • 1+t • A.toLinearMap)
 rw[←LinearMap.det_toMatrix b] at h ⊢
 cases isEmpty_or_nonempty I
 · rw[Matrix.det_isEmpty];exact zero_lt_one
 let : Unique I := uniqueOfSubsingleton (Classical.arbitrary I)
 rw[Matrix.det_unique] at h ⊢
 rw[map_add, map_smul, map_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
     smul_eq_mul, smul_eq_mul,
   LinearMap.toMatrix_one, Matrix.one_apply_eq, mul_one]
 rcases i.1.eq_or_lt with e|e
 · rw[←e];simp
 exact add_pos_of_nonneg_of_pos (sub_nonneg.2 i.2) (mul_pos e h)

lemma exists_path_pos_det (d : 0 < A.det) :
    ∃a : ℝ→E→L[ℝ] E, Continuous a ∧ a 0 = 1 ∧ a 1 = A ∧ ∀t, 0 < (a t).det := by
 let p := projIcc (0 : ℝ) 1 zero_le_one
 cases subsingleton_or_nontrivial (Fin (finrank ℝ E))
 · refine ⟨fun t => (1-(p t).val) • 1+(p t).val • A, ?_, ?_, ?_,
      fun t => det_pos_on_segment (finBasis ℝ E) d _ (p t).prop⟩
   · have h : Continuous p := continuous_projIcc; fun_prop
   · simp [p]
   · simp [p]
 obtain ⟨a, i, j, h, r⟩ := LinearAlgebra.PositiveDet.exists_path_of_det_pos (finBasis ℝ E) A d
 exact ⟨a ∘ p, h.comp continuous_projIcc,
    (by simp only [p, comp_apply, projIcc_of_mem _ zero_mem_timeInterval]; exact i),
    (by simp only [p, comp_apply, projIcc_of_mem _ one_mem_timeInterval]; exact j),
    fun t => r _⟩

omit [FiniteDimensional ℝ E] in
lemma detSign_path {L N : E→L[ℝ] F}
    (a : L.IsInvertible)(b : N.IsInvertible)(h : detSign (N ∘L L.inverse) = 1) :
    ∃p : ℝ→E→L[ℝ] F, Continuous p ∧ p 0 = L ∧ p 1 = N ∧ ∀t, (p t).IsInvertible := by
 obtain ⟨u, z, i, j, v⟩ := exists_path_pos_det ((detSign_eq_one_iff (b.comp a.inverse)).mp h)
 refine ⟨fun t => u t ∘L L, z.clm_comp continuous_const,
   by dsimp only; rw[i];rfl, ?_,fun t=>(invertible_det.mpr (v t).ne').comp a⟩
 apply ContinuousLinearMap.ext;intro x
 dsimp only; rw[j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, a.inverse_apply_self]

lemma exists_invertible_path {L N : E→L[ℝ] E}
    (a : L.IsInvertible)(b : N.IsInvertible)(h : detSign N = detSign L) :
    ∃p : ℝ→E→L[ℝ] E, Continuous p ∧ p 0 = L ∧ p 1 = N ∧ ∀t, (p t).IsInvertible :=
 detSign_path a b (by rw[detSign_comp b a.inverse, detSign_inv a, h, Int.units_mul_self])

lemma detSign_homotopicOn {L N : E→L[ℝ] E}
    (a : L.IsInvertible)(b : N.IsInvertible)(h : detSign N = detSign L) :
    HomotopicOn (fun _ : X => L) (fun _ => N) K (invertibles E E) :=
 let ⟨p, c, r, s, v⟩ := exists_invertible_path a b h
 ⟨p ∘ Prod.fst, (c.comp continuous_fst).continuousOn,
    fun _ _ => v _, fun _ _ => r, fun _ _ => s, fun _ _ _ _ i => i.elim⟩

end

end OAI.Geometry.DifferentialTopology

/-! Algebra of pointwise frames. -/

namespace OAI

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open OAI.Geometry.Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z E F H : Type}
 [TopologicalSpace X] [Geometry.DifferentialTopology.SmoothRetract X] [TopologicalSpace Y]
   [Geometry.DifferentialTopology.SmoothRetract Y] [TopologicalSpace Z]
   [Geometry.DifferentialTopology.SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

open Geometry.DifferentialTopology (Ambient)

variable {x : X} {y : Y} {L : Ambient X→L[ℝ] E} {A : E→L[ℝ] Ambient X}

structure Geometry.DifferentialTopology.IsFrame (x : X) (A : E→L[ℝ] Ambient X)
    (L : Ambient X→L[ℝ] E) :
    Prop where
 left : ∀v, L (A v) = v
 right : ∀v, A (L v) = Geometry.DifferentialTopology.tangentProj x v

namespace Geometry.DifferentialTopology.IsFrame
variable (a : IsFrame x A L)
include a
omit [FiniteDimensional ℝ E]

lemma coframe_tangentProj (v : Ambient X) : L (tangentProj x v) = L v := by rw[←a.right, a.left]

lemma tangentProj_frame (v : E) : tangentProj x (A v) = A v := by rw[←a.right, a.left]

lemma dim_eq : localDim x = finrank ℝ E := by
 have e : E≃ₗ[ℝ] Tangent x :=
   .ofBijective (A.codRestrict _ (fun _ => tangent_eq.mpr (a.tangentProj_frame _))).toLinearMap
    ⟨fun _ _ e => LeftInverse.injective a.left (congrArg Subtype.val e),
      fun w => ⟨L w.val, Subtype.ext ((a.right w.val).trans (tangent_eq.mp w.prop))⟩⟩
 exact e.finrank_eq.symm

variable {B : F→L[ℝ] Ambient X} {M : Ambient X→L[ℝ] F}

omit [FiniteDimensional ℝ F] in
lemma frame_changeBasis (b : IsFrame x B M) : A ∘L L ∘L B = B :=
 ContinuousLinearMap.ext fun _ => (a.right _).trans (b.tangentProj_frame _)

omit [FiniteDimensional ℝ F] in
lemma transition_inv (b : IsFrame x B M) (v : F) : M (A (L (B v))) = v := by
  rw[a.right, b.tangentProj_frame, b.left]

lemma invertible_changeBasis (b : IsFrame x B M) : (L ∘L B).IsInvertible :=
 invertible_of_bijective ⟨LeftInverse.injective (f := fun v => L (B v)) (g := fun u => M (A u))
     (a.transition_inv b),
   RightInverse.surjective (g := fun u => M (A u)) (b.transition_inv a)⟩

omit [FiniteDimensional ℝ F]
lemma prodMap {B : F→L[ℝ] Ambient Y} {M : Ambient Y→L[ℝ] F}
   (b : IsFrame y B M) :
    IsFrame (x, y) (A.prodMap B) (L.prodMap M) :=
 ⟨fun _ => Prod.ext (a.left _) (b.left _),
   fun _=>by rw[tangentProj_mk];exact Prod.ext (a.right _) (b.right _)⟩

lemma rebase {P : F→L[ℝ] E} (p : P.IsInvertible) :
    IsFrame x (A ∘L P) (P.inverse ∘L L) :=
 ⟨fun v => by
    show P.inverse (L (A (P v))) = v
    rw[a.left, p.inverse_apply_self],
   fun v=>by show A (P (P.inverse (L v)))=_;rw[p.self_apply_inverse,a.right]⟩

lemma forward {f : X→Y} (m : DifferentialTopology.RegularAt f x) :
    IsFrame (f x) (ambientDeriv f x ∘L A) (L ∘L inverseDeriv f x) := by
 obtain ⟨g, d⟩ := m.smoothInverseAt
 rw[d.inverseDeriv_eq]
 exact ⟨fun v=>by show L (ambientDeriv g _ (ambientDeriv f _ (A v)))=_; rw[d.diff,a.coframe_tangentProj,a.left],
  fun v => by
    show ambientDeriv f x (A (L (ambientDeriv g _ v))) = tangentProj (f x) v
    rw[a.right, m.smoothAt.deriv_tangentProj, ←d.inverseDeriv_eq, m.inv_right]⟩

end Geometry.DifferentialTopology.IsFrame

lemma Geometry.DifferentialTopology.isFrame_id (x : E) :
    Geometry.DifferentialTopology.IsFrame x (1 : E→L[ℝ] E) 1 :=
 ⟨fun _ => rfl, fun _ => (Geometry.DifferentialTopology.tangentProj_euclidean_apply ..).symm⟩

lemma Geometry.DifferentialTopology.RegularAt.emb {x : E} {f : E→X}
    (m : Geometry.DifferentialTopology.RegularAt f x) :
    Geometry.DifferentialTopology.IsFrame (f x) (Geometry.DifferentialTopology.ambientDeriv f x)
      (Geometry.DifferentialTopology.inverseDeriv f x) :=
 (Geometry.DifferentialTopology.isFrame_id x).forward m

lemma Geometry.DifferentialTopology.RegularAt.coordinate {f : X→E}
    (m : Geometry.DifferentialTopology.RegularAt f x) :
    Geometry.DifferentialTopology.IsFrame x (Geometry.DifferentialTopology.inverseDeriv f x)
      (Geometry.DifferentialTopology.ambientDeriv f x) :=
 ⟨fun _ => (m.inv_right _).trans (Geometry.DifferentialTopology.tangentProj_euclidean_apply ..),
     m.inv_left⟩

structure Geometry.DifferentialTopology.Orientation (X E : Type) [TopologicalSpace X]
    [Geometry.DifferentialTopology.SmoothRetract X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
 read : X→(E→L[ℝ] Ambient X)→ℤˣ
 changeBasis : ∀{x A L}, Geometry.DifferentialTopology.IsFrame x A L→∀{p : E→L[ℝ] E}, p.IsInvertible→
           read x (A ∘L p) = read x A * Geometry.DifferentialTopology.detSign p
 locallyConstant : ∀x, ∃A : X→(E→L[ℝ] Ambient X), ∃L : X→(Ambient X→L[ℝ] E),
        ContinuousAt A x ∧ ContinuousAt L x ∧
        ∀ᶠu in 𝓝 x, Geometry.DifferentialTopology.IsFrame u (A u) (L u) ∧ read u (A u) = read x (A x)

namespace Geometry.DifferentialTopology.Orientation
variable (b : Orientation X E)
include b
lemma frame (x : X) : ∃A : E→L[ℝ] Ambient X, ∃L, IsFrame x A L :=
 let ⟨_, _, _, _, r⟩ := b.locallyConstant x;⟨_, _, r.self_of_nhds.1⟩

lemma hasDimension : HasDimension X (finrank ℝ E) :=
 fun x => let ⟨_, _, r⟩ := b.frame x; r.dim_eq

lemma sign_eq_mul (a : IsFrame x A L)
    {B : E→L[ℝ] Ambient X}{M : Ambient X→L[ℝ] E}(r : IsFrame x B M) :
    b.read x B = b.read x A * detSign (L ∘L B) :=
 (congrArg (b.read x) (a.frame_changeBasis r)).symm.trans (b.changeBasis a
     (a.invertible_changeBasis r))

lemma eventually_sign_eq {S : Type*} {m : Filter S}
    {a : S→E→L[ℝ] Ambient X}{l : S→Ambient X→L[ℝ] E}{f : S→X}
    (o : IsFrame x A L)(e : Tendsto f m (𝓝 x))(c : Tendsto a m (𝓝 A))
    (r : ∀ᶠs in m, IsFrame (f s) (a s) (l s)) :
    ∀ᶠs in m, b.read (f s) (a s) = b.read x A := by
 obtain ⟨P, Q, _, d, i⟩ := b.locallyConstant x
 have z := i.self_of_nhds.1
 have u : Tendsto (fun s => Q (f s) ∘L a s) m (𝓝 (Q x ∘L A)) :=
   (OAI.Analysis.Calculus.tendsto_clm_comp (d.tendsto.comp e)) c
 filter_upwards[r, e.eventually i, u.eventually (detSign_eventually
       (z.invertible_changeBasis o))] with s g w q
 rw[b.sign_eq_mul w.1 g, w.2, b.sign_eq_mul z o, q]

end Geometry.DifferentialTopology.Orientation

def Geometry.DifferentialTopology.Orientation.std (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Geometry.DifferentialTopology.Orientation E E where
 read _ A := Geometry.DifferentialTopology.detSign A
 changeBasis := by
   intro x A L a p i
   exact Geometry.DifferentialTopology.detSign_comp
     ((Geometry.DifferentialTopology.isFrame_id x).invertible_changeBasis a) i
 locallyConstant x := ⟨fun _ => 1, fun _ => 1, continuousAt_const, continuousAt_const,
           Filter.Eventually.of_forall (fun _ => ⟨Geometry.DifferentialTopology.isFrame_id _, rfl⟩)⟩

def Geometry.DifferentialTopology.Orientation.sign
    (b : Geometry.DifferentialTopology.Orientation X E) (r : ℤˣ) :
    Geometry.DifferentialTopology.Orientation X E where
 read x A := r*b.read x A
 changeBasis:=fun a _ u=>by rw[b.changeBasis a u,mul_assoc]
 locallyConstant x := let ⟨_, _, t, u, w⟩ := b.locallyConstant x
         ⟨_, _, t, u, w.mono fun _ v => ⟨v.1, congrArg (fun z => r*z) v.2⟩⟩

def Geometry.DifferentialTopology.Orientation.rebase
    (b : Geometry.DifferentialTopology.Orientation X E) {D : F→L[ℝ] E} (d : D.IsInvertible) :
    Geometry.DifferentialTopology.Orientation X F where
 read x A := b.read x (A ∘L D.inverse)
 changeBasis := by
    intro x A L a p i
    have h := b.changeBasis (a.rebase d.inverse) (d.comp (i.comp d.inverse))
    have v :
        Geometry.DifferentialTopology.detSign (D ∘L p ∘L D.inverse) =
          Geometry.DifferentialTopology.detSign p := by
        rw[Geometry.DifferentialTopology.detSign_comm d]
        congr 1;ext; simp [d.inverse_apply_self]
    rw[v] at h
    rwa[show (A ∘L p) ∘L D.inverse = (A ∘L D.inverse) ∘L D ∘L p ∘L D.inverse by
       ext
       simp [d.inverse_apply_self]]
 locallyConstant x := by
    obtain ⟨P, L, r, s, t⟩ := b.locallyConstant x
    have e(u:X):(P u ∘L D) ∘L D.inverse=P u:=by ext; simp [d.self_apply_inverse]
    exact ⟨_, _, r.clm_comp continuousAt_const, continuousAt_const.clm_comp s,
       t.mono fun u a=>⟨a.1.rebase d,by rw[e,e];exact a.2⟩⟩

variable {x : X} {f : X→Y} {g : Y→Z}

def Geometry.DifferentialTopology.localSign (b : Geometry.DifferentialTopology.Orientation X E)
    (c : Geometry.DifferentialTopology.Orientation Y E) (f : X→Y) (x : X) :
    ℤˣ :=
 let A := (b.frame x).choose
 b.read x A * c.read (f x) (Geometry.DifferentialTopology.ambientDeriv f x ∘L A)

variable (b : Geometry.DifferentialTopology.Orientation X E)
  (c : Geometry.DifferentialTopology.Orientation Y E)
  (d : Geometry.DifferentialTopology.Orientation Z E)

omit [FiniteDimensional ℝ E] in
lemma Geometry.DifferentialTopology.IsFrame.glue {B : E→L[ℝ]Ambient X} {M : Ambient X→L[ℝ] E}
    {A : E→L[ℝ]Ambient X}{L : Ambient X→L[ℝ] E}
    (a : Geometry.DifferentialTopology.IsFrame x A L)(_ : Geometry.DifferentialTopology.IsFrame x B
        M)(p : Geometry.DifferentialTopology.RegularAt f x) :
   (M ∘L Geometry.DifferentialTopology.inverseDeriv f x) ∘L
     Geometry.DifferentialTopology.ambientDeriv f x ∘L A = M ∘L A :=
 ContinuousLinearMap.ext fun v => show M (Geometry.DifferentialTopology.inverseDeriv f x
     (Geometry.DifferentialTopology.ambientDeriv f x (A v))) = M (A v) from by
    rw[p.inv_left, a.tangentProj_frame]

lemma Geometry.DifferentialTopology.localSign_eq {A : E→L[ℝ]Ambient X} {L : Ambient X→L[ℝ] E}
    (m : Geometry.DifferentialTopology.RegularAt f x)
    (a : Geometry.DifferentialTopology.IsFrame x A L) :
   Geometry.DifferentialTopology.localSign b c f x = b.read x A * c.read (f x)
     (Geometry.DifferentialTopology.ambientDeriv f x ∘L A) := by
 have r := (b.frame x).choose_spec.choose_spec
 rw[b.sign_eq_mul r a, c.sign_eq_mul (r.forward m) (a.forward m), a.glue r m, mul_mul_mul_comm,
    Int.units_mul_self, mul_one];rfl

lemma Geometry.DifferentialTopology.localSign_compWith
    (a : Geometry.DifferentialTopology.RegularAt f x) (r : Geometry.DifferentialTopology.RegularAt g
      (f x)) :
    Geometry.DifferentialTopology.localSign b d (g∘f) x = Geometry.DifferentialTopology.localSign b
      c f x*Geometry.DifferentialTopology.localSign c d g (f x) := by
 obtain ⟨A, L, t⟩ := b.frame x
 rw[Geometry.DifferentialTopology.localSign_eq _ _ (a.compWith r) t,
     Geometry.DifferentialTopology.localSign_eq _ _ a t, Geometry.DifferentialTopology.localSign_eq
     _ _ r (t.forward a),
    Geometry.DifferentialTopology.ambientDeriv_comp a.smoothAt r.smoothAt, comp_apply,
    mul_assoc (b.read ..), ←mul_assoc (c.read ..), Int.units_mul_self, one_mul]
 rfl

@[simp] lemma Geometry.DifferentialTopology.localSign_id (x : X) :
    Geometry.DifferentialTopology.localSign b b id x = 1 := by
 obtain ⟨A, L, t⟩ := b.frame x
 rw[Geometry.DifferentialTopology.localSign_eq _ _ (Geometry.DifferentialTopology.RegularAt.id _) t,
     show Geometry.DifferentialTopology.ambientDeriv id x ∘L A =
     A from ContinuousLinearMap.ext t.tangentProj_frame]
 exact Int.units_mul_self _

lemma Geometry.DifferentialTopology.localSign_euclideanRetract {f : E→E} {x : E}
    (m : Geometry.DifferentialTopology.RegularAt f x) :
    Geometry.DifferentialTopology.localSign (.std E) (.std E) f x =
      Geometry.DifferentialTopology.detSign (Geometry.DifferentialTopology.ambientDeriv f x) := by
 rw[Geometry.DifferentialTopology.localSign_eq _ _ m (Geometry.DifferentialTopology.isFrame_id x)]
 show Geometry.DifferentialTopology.detSign 1 * _ = _
 rw[Geometry.DifferentialTopology.detSign_one, one_mul];rfl

lemma Geometry.DifferentialTopology.localSign_read {f : E→Y} {x : E}
    (m : Geometry.DifferentialTopology.RegularAt f x) :
    Geometry.DifferentialTopology.localSign (.std E) c f x = c.read (f x)
      (Geometry.DifferentialTopology.ambientDeriv f x) := by
 rw[Geometry.DifferentialTopology.localSign_eq _ _ m (Geometry.DifferentialTopology.isFrame_id x)]
 show Geometry.DifferentialTopology.detSign 1 * _ = _
 rw[Geometry.DifferentialTopology.detSign_one, one_mul];rfl

lemma Geometry.DifferentialTopology.localSign_congr {g : X→Y} (e : f =ᶠ[𝓝 x] g) :
    Geometry.DifferentialTopology.localSign b c f x= Geometry.DifferentialTopology.localSign b c g x:=by unfold Geometry.DifferentialTopology.localSign;rw[e.eq_of_nhds,Geometry.DifferentialTopology.ambientDeriv_congr e]

lemma Geometry.DifferentialTopology.localSign_tendsto {S : Type*} {m : Filter S}
    {u : S→X}{j : S→X→Y}
    (a : Geometry.DifferentialTopology.RegularAt f x)
    (t : ∀ᶠs in m, Geometry.DifferentialTopology.RegularAt (j s) (u s))
    (i : Tendsto u m (𝓝 x))
    (e : Tendsto (fun s => j s (u s)) m (𝓝 (f x)))
    (p : Tendsto (fun s => Geometry.DifferentialTopology.ambientDeriv (j s) (u s)) m
        (𝓝 (Geometry.DifferentialTopology.ambientDeriv f x))) :
    ∀ᶠs in m, Geometry.DifferentialTopology.localSign b c (j s) (u s) =
      Geometry.DifferentialTopology.localSign b c f x := by
 obtain ⟨A, L, r, _, w⟩ := b.locallyConstant x
 have q := w.self_of_nhds.1
 have v :=
   c.eventually_sign_eq (l := fun s => L (u s) ∘L Geometry.DifferentialTopology.inverseDeriv (j s)
       (u s))
         (q.forward a) e ((OAI.Analysis.Calculus.tendsto_clm_comp p) (r.tendsto.comp i))
         ((t.and (i.eventually w)).mono fun _ h => h.2.1.forward h.1)
 filter_upwards[t, i.eventually w, v] with s d y z
 rw[Geometry.DifferentialTopology.localSign_eq _ _ d y.1, Geometry.DifferentialTopology.localSign_eq _ _ a q, y.2];exact congrArg _ z

lemma Geometry.DifferentialTopology.RegularAt.localSign_eventually
    (a : Geometry.DifferentialTopology.RegularAt f x) :
    ∀ᶠy in 𝓝 x, Geometry.DifferentialTopology.localSign b c f y =
      Geometry.DifferentialTopology.localSign b c f x :=
 Geometry.DifferentialTopology.localSign_tendsto b c (j := fun _ => f) a a.eventually tendsto_id
   a.smoothAt.cont a.smoothAt.ambientDeriv.cont

lemma Geometry.DifferentialTopology.localSign_constant {K : Set X} (k : IsPreconnected K)
    (a : ∀x ∈ K, Geometry.DifferentialTopology.RegularAt f x)
    {x y : X}(u : x ∈ K)(v : y ∈ K) : Geometry.DifferentialTopology.localSign b c f x =
      Geometry.DifferentialTopology.localSign b c f y :=
 k.induction₂' (fun x y => Geometry.DifferentialTopology.localSign b c f x =
     Geometry.DifferentialTopology.localSign b c f y)
    (fun _ m => ((a _ m).localSign_eventually b c).mono (fun _ r => ⟨r.symm, r⟩)
              |>.filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Eq.trans) u v

variable {j : Z×X→Y}

lemma Geometry.DifferentialTopology.localSign_track {p : Z×X}
    (a : Geometry.DifferentialTopology.RegularAt (Geometry.DifferentialTopology.track j) p) :
    ∀ᶠq in 𝓝 p, Geometry.DifferentialTopology.localSign b c (fun x => j (q.1, x)) q.2 =
      Geometry.DifferentialTopology.localSign b c (fun x => j (p.1, x)) p.2 :=
 have t := Geometry.DifferentialTopology.track_smoothAt.mp a.smoothAt
 Geometry.DifferentialTopology.localSign_tendsto b c (j := fun (q : Z×X) x => j (q.1, x)) a.ofTrack
     (a.eventually.mono fun _ r => r.ofTrack) continuousAt_snd t.cont t.d_right_smoothAt.cont

end

end OAI

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z E F H : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {x : X}

def frameSign (L : X→Ambient X→L[ℝ] E) (t : X→ℤˣ) (x : X) (A : E→L[ℝ] Ambient X) : ℤˣ :=
 t x * detSign (L x ∘L A)

variable {L : X→Ambient X→L[ℝ] E} {t : X→ℤˣ}

lemma frameSign_comp {C : E→L[ℝ] Ambient X}
    (c : IsFrame x C (L x)) (t : X→ℤˣ)
    {A : E→L[ℝ] Ambient X}{M : Ambient X→L[ℝ] E}{p : E→L[ℝ] E}
    (a : IsFrame x A M)(r : p.IsInvertible) :
    frameSign L t x (A ∘L p) = frameSign L t x A * detSign p := by
 rw[frameSign, frameSign, mul_assoc, ←detSign_comp (c.invertible_changeBasis a) r];rfl

omit [FiniteDimensional ℝ E] in
lemma frameSign_self {C : E→L[ℝ] Ambient X}
    (c : IsFrame x C (L x)) (t : X→ℤˣ) : frameSign L t x C = t x := by
 rw[frameSign, show L x ∘L C = 1 from ContinuousLinearMap.ext c.left, detSign_one, mul_one]

namespace Orientation

def prodCoframe (b : Orientation X E) (c : Orientation Y F) (z : X×Y) :=
 ((b.frame z.1).choose_spec.choose.prodMap (c.frame z.2).choose_spec.choose)

def prodSign (b : Orientation X E) (c : Orientation Y F) (z : X×Y) : ℤˣ :=
 b.read z.1 ((b.frame z.1).choose) * c.read z.2 ((c.frame z.2).choose)

variable (b : Orientation X E) (c : Orientation Y F)

lemma prodFrame_sign {y : Y} {A : E→L[ℝ] Ambient X} {B : F→L[ℝ] Ambient Y}
    {M : Ambient X→L[ℝ] E}{N : Ambient Y→L[ℝ] F}
    (a : IsFrame x A M)(d : IsFrame y B N) :
    frameSign (prodCoframe b c) (prodSign b c) (x, y) (A.prodMap B) =
       b.read x A * c.read y B := by
 have u := (b.frame x).choose_spec.choose_spec
 have v := (c.frame y).choose_spec.choose_spec
 rw[b.sign_eq_mul u a, c.sign_eq_mul v d, mul_mul_mul_comm,
    ←detSign_prod (u.invertible_changeBasis a) (v.invertible_changeBasis d)]
 rfl

def prod : Orientation (X×Y) (E×F) where
 read := frameSign (prodCoframe b c) (prodSign b c)
 changeBasis {x A L} d {p} h := frameSign_comp (x := x) (L := prodCoframe b c)
   ((b.frame x.1).choose_spec.choose_spec.prodMap (c.frame x.2).choose_spec.choose_spec) _ d h
 locallyConstant z := by
    obtain ⟨A, M, e, f, g⟩ := b.locallyConstant z.1
    obtain ⟨B, N, r, s, t⟩ := c.locallyConstant z.2
    refine ⟨fun q => (A q.1).prodMap (B q.2),
            fun q => (M q.1).prodMap (N q.2), ?_, ?_, ?_⟩
    · change ContinuousAt (fun q : X×Y => (ContinuousLinearMap.prodMapL ℝ _ _ _ _) (A q.1, B q.2)) _; fun_prop
    · change ContinuousAt (fun q : X×Y => (ContinuousLinearMap.prodMapL ℝ _ _ _ _) (M q.1, N q.2)) _; fun_prop
    filter_upwards[continuousAt_fst.eventually g, continuousAt_snd.eventually t] with q u v
    refine ⟨u.1.prodMap v.1, ?_⟩
    cases q; cases z
    rw[prodFrame_sign _ _ u.1 v.1, prodFrame_sign _ _ g.self_of_nhds.1 t.self_of_nhds.1, u.2, v.2]

lemma read_prod {y : Y} {A : E→L[ℝ] Ambient X} {B : F→L[ℝ] Ambient Y}
    {M : Ambient X→L[ℝ] E}{N : Ambient Y→L[ℝ] F}
    (a : IsFrame x A M)(d : IsFrame y B N) :
    (b.prod c).read (x, y) (A.prodMap B) = b.read x A * c.read y B := prodFrame_sign b c a d

end Orientation
end

section
variable {W : Type} [TopologicalSpace W][SmoothRetract W]

lemma d_split {x : X} {z : Z} {f : X→Y} {g : Z→W}
    (a : SmoothAt f x)(b : SmoothAt g z)(v : Ambient (X×Z)) :
    ambientDeriv (Prod.map f g) (x, z) v = (ambientDeriv f x v.1, ambientDeriv g z v.2) := by
    rw [show Prod.map f g = (fun p : X×Z => (f p.1, g p.2)) from rfl]
    simp only[ambientDerivProc, a.deriv_tangentProj, b.deriv_tangentProj]

lemma localSign_prod
    (a : Orientation X E)(b : Orientation Y E)(c : Orientation Z F)(d : Orientation W F)
    {x : X}{z : Z}{f : X→Y}{g : Z→W}
    (m : DifferentialTopology.RegularAt f x)(n : DifferentialTopology.RegularAt g z) :
    localSign (a.prod c) (b.prod d) (Prod.map f g) (x, z) = localSign a b f x *
      localSign c d g z := by
 obtain ⟨A, L, i⟩ := a.frame x;obtain ⟨B, M, j⟩ := c.frame z
 have e :
     ambientDeriv (Prod.map f g) (x, z) ∘L (A.prodMap B) = (ambientDeriv f x ∘L A).prodMap
       (ambientDeriv g z ∘L B) := by
    have pf := m.smoothAt
    have pg := n.smoothAt
    refine ContinuousLinearMap.ext fun _ => ?_
    rw[ContinuousLinearMap.comp_apply, d_split pf pg]
    rfl
 rw [localSign_eq _ _ (m.prodMap n) (i.prodMap j), e]
 have t := (Orientation.read_prod b d (i.forward m) (j.forward n))
 change ((b.prod d).read (f x, g z) _) = _ at t
 rw [show Prod.map f g (x, z) = (f x, g z) from rfl, t, Orientation.read_prod a c i j,
    localSign_eq _ _ m i, localSign_eq _ _ n j, mul_mul_mul_comm]

end

lemma invertible_of_blockTriangular {P : E→L[ℝ] E} {Q : F→L[ℝ] F}
    {L : E×F→L[ℝ] E×F}
    (a : P.IsInvertible)(b : Q.IsInvertible)
    (v : ∀w, L (w, 0) = (P w, 0))(q : ∀w, (L w).2 = Q w.2) : L.IsInvertible := by
 apply invertible_inj
 intro u w r
 have s : L (u-w) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr r)
 have e : (u-w).2 = 0 := b.injective (by rw[← q, s, map_zero];rfl)
 have t : L ((u-w).1, 0) = 0 :=
   (congrArg L (Prod.ext rfl e.symm : ((u-w).1, (0 : F)) = u-w)).trans s
 exact sub_eq_zero.mp (Prod.ext (a.injective
    (by rw[v] at t;rw[Prod.fst_zero,map_zero];exact congrArg Prod.fst t)) e)

lemma detSign_blockTriangular {P : E→L[ℝ] E} {Q : F→L[ℝ] F}
    {L : E×F→L[ℝ] E×F}
    (a : P.IsInvertible)(b : Q.IsInvertible)
    (v : ∀w, L (w, 0) = (P w, 0))(q : ∀w, (L w).2 = Q w.2) :
    detSign L = detSign P*detSign Q := by
 let B := P.prodMap Q
 let A(t : ℝ) := L+t • (B-L)
 have e(u : E×F) : (B u).2 = Q u.2 := rfl
 have r(t) : (A t).IsInvertible := by

    refine invertible_of_blockTriangular a b (fun w => ?_) (fun w => ?_)
    · unfold A;rw[add_apply, smul_apply, sub_apply, v, show B (w, 0) = (P w, Q 0) from rfl,
       map_zero, sub_self, smul_zero, add_zero]
    unfold A;rw[add_apply, smul_apply, sub_apply]
    simp [q, e]
 have := detSign_along isPreconnected_Icc (f := A) (by unfold A;fun_prop)
    (fun _ _ => r _) zero_mem_timeInterval one_mem_timeInterval
 simp [A] at this
 rw[this];exact detSign_prod a b

lemma localSign_normalTransition {x : X} {f : X→Y} {j h : X×F→Y}
    (u : Orientation (X×F) (E×F))(w : Orientation Y (E×F))
    (a : ThickeningAt j f x)(b : ThickeningAt h f x) :
    localSign u w j (x, 0) = localSign u w h (x, 0) * detSign (normalTransition j h x) := by

 have d : localDim x = finrank ℝ E := by
    have r := u.hasDimension (x, (0 : F))
    rw [localDim_split, localDim_low, finrank_prod] at r
    exact Nat.add_right_cancel r
 obtain ⟨p, _, c⟩ := has_chart x E d
 let e := c.regularAt.coordinate
 let r := e.prodMap (isFrame_id (0 : F))
 have i := r.forward a.regularAt
 have t := r.forward b.regularAt
 rw [a.apply_zero] at i; rw[b.apply_zero] at t
 rw [localSign_eq _ _ a.regularAt r, localSign_eq _ _ b.regularAt r, a.apply_zero, b.apply_zero,
    w.sign_eq_mul t i, mul_assoc]
 congr 2

 rw [detSign_blockTriangular (invertible_one E) (a.invert b), detSign_one, one_mul]
 · intro z
   have v (t : Ambient X) : ambientDeriv j (x, 0) (t, 0) = ambientDeriv h (x, 0) (t, 0) := by
     rw[a.der, b.der];simp

   show Prod.map (ambientDeriv p x) id (inverseDeriv h (x, 0) (ambientDeriv j (x, 0)
         (inverseDeriv p x z, 0))) = (z, 0)
   rw[v, b.regularAt.inv_left, tangentProj_mk]; exact Prod.ext
      ((c.regularAt.smoothAt.deriv_tangentProj _).trans (e.left _)) (map_zero _)
 · intro z
   change normalComponent h x (ambientDeriv j (x, 0) (inverseDeriv p x z.1, z.2)) = _
   rw[a.der, map_add, b.normalComponent_base, zero_add]
   rfl

end

end OAI.Geometry.DifferentialTopology

/-! Local prescription of an orientation. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev FrameSigns (X E : Type) [TopologicalSpace X] [SmoothRetract X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :=
  X → (E→L[ℝ] Ambient X) → ℤˣ

def IsOrientationAt (P : FrameSigns X E) (x : X) : Prop :=
 (∀(A : E→L[ℝ] Ambient X) (L : Ambient X→L[ℝ] E), IsFrame x A L→∀p : E→L[ℝ] E, p.IsInvertible→
    P x (A ∘L p) = P x A * detSign p) ∧
 (∃A : X→(E→L[ℝ] Ambient X), ∃L : X→(Ambient X→L[ℝ] E),
       ContinuousAt A x ∧ ContinuousAt L x ∧
       ∀ᶠu in 𝓝 x, IsFrame u (A u) (L u) ∧ P u (A u) = P x (A x))

def Orientation.ofRead (P : FrameSigns X E) (h : ∀x, IsOrientationAt P x) : Orientation X E where
 read := P
 changeBasis {x _ _} v := fun {_} => (h x).1 _ _ v _
 locallyConstant x := (h x).2

variable {P : FrameSigns X E} {x : X}

lemma isOrientationAt_of {f : X→Y} (a : RegularAt f x)
    (b : Orientation Y E)
    (h : ∀ᶠu in 𝓝 x, ∀ A L, IsFrame u A L → P u A = b.read (f u) (ambientDeriv f u ∘L A)) :
    IsOrientationAt P x := by
 constructor
 · intro A L v p q
   rw [h.self_of_nhds _ _ v, h.self_of_nhds _ _ (v.rebase q), ← b.changeBasis (v.forward a) q]
   rfl

 obtain ⟨p, q, u⟩ := has_chart x E (a.dim_eq.trans (b.hasDimension _))
 refine ⟨_, _, u.regularAt.smoothAt_inverseDeriv.cont, u.smoothAt.ambientDeriv.cont, ?_⟩
 filter_upwards [h, u.regularAt.eventually,
   b.eventually_sign_eq (l := fun z => ambientDeriv p z ∘L inverseDeriv f z) (u.regularAt.coordinate.forward a)
    a.smoothAt.cont (a.smoothAt.ambientDeriv.cont.clm_comp u.regularAt.smoothAt_inverseDeriv.cont)
    ((u.regularAt.eventually.and a.eventually).mono fun _ d => d.1.coordinate.forward d.2)]
   with z i j k
 rw [i _ _ j.coordinate, h.self_of_nhds _ _ u.regularAt.coordinate]
 exact ⟨j.coordinate, k⟩

def Orientation.pullback (b : Orientation Y E) (f : X→Y) (a : ∀x, RegularAt f x) :
    Orientation X E :=
 ofRead (fun u A => b.read (f u) (ambientDeriv f u ∘L A))
   fun x=>isOrientationAt_of (a x) b (Eventually.of_forall <| by simp)

lemma localSign_pullback (b : Orientation Y E) (f : X→Y) (a : ∀x, RegularAt f x) (x : X) :
     localSign (b.pullback f a) b f x = 1 := Int.units_mul_self _

variable {b : Orientation X E} {c : Orientation Y E}

lemma SmoothInverseAt.localSign_eq_inv {f : X→Y} {g : Y→X} (d : SmoothInverseAt f g x) :
   localSign b c f x = localSign c b g (f x) := by
 have h := localSign_compWith b c b d.regularAt d.flip.regularAt
 rw[localSign_congr _ _ d.left, localSign_id] at h
 rw[←mul_one (localSign b c f x), h, ←mul_assoc, Int.units_mul_self, one_mul]

lemma read_of_localSign_one {f : X→Y} (a : RegularAt f x)
    (d : localSign b c f x = 1){A L}(v : IsFrame x A L) :
    c.read (f x) (ambientDeriv f x ∘L A) = b.read x A := by
 exact mul_left_cancel ((localSign_eq b c a v).symm.trans <| d.trans (Int.units_mul_self _).symm)

end

end OAI.Geometry.DifferentialTopology

/-! Induce an orientation from a thickening. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y F E G : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

section
variable {M : F→L[ℝ] F} {t : ℝ}

lemma invertible_smul (m : M.IsInvertible) (a : t ≠ 0) : (t • M).IsInvertible :=
 invertible_inj (fun _ _ e => m.injective (smul_right_injective _ a e))

omit [FiniteDimensional ℝ F] in
open ContinuousLinearMap in
lemma detSign_scale {t : ℝ} (p : 0 < t) : detSign (t • (1 : F→L[ℝ] F)) = 1 := by
 apply detSign_of_pos
 simp [ContinuousLinearMap.det, LinearMap.det_smul, pow_pos p]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma invertible_product {A : E→L[ℝ] F} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D]
    {B : D→L[ℝ] G}(a : A.IsInvertible)(b : B.IsInvertible) :
    (A.prodMap B).IsInvertible := invertible_of_bijective (a.bijective.prodMap b.bijective)

lemma local_isFrame (x : X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : localDim x = finrank ℝ E) :
    ∃A : X→E→L[ℝ] Ambient X, ∃L : X→Ambient X→L[ℝ] E,
     ContinuousAt A x ∧ ContinuousAt L x ∧ ∀ᶠy in 𝓝 x, IsFrame y (A y) (L y) := by
 obtain ⟨f, _, t⟩ := has_chart x E d
 exact ⟨inverseDeriv f, ambientDeriv f, t.regularAt.smoothAt_inverseDeriv.cont,
     t.smoothAt.ambientDeriv.cont, t.regularAt.eventually.mono fun _ m => m.coordinate⟩

end

variable {f : X×G→Y}

def Orientation.trim (b : Orientation Y (E×G)) (z : G) (a : ∀x, DifferentialTopology.RegularAt f
      (x, z)) :
    Orientation X E where
 read x A := b.read (f (x, z)) (ambientDeriv f (x, z) ∘L (A.prodMap (1 : G→L[ℝ] G)))
 changeBasis := by
   intro x A L d p r
   have h := (d.prodMap (isFrame_id z)).forward (a x)
   have v := b.changeBasis h (invertible_product r (invertible_one G))
   rw [detSign_prod r (invertible_one G), detSign_one, mul_one] at v
   exact v
 locallyConstant x := by
   have u : localDim x = finrank ℝ E := by
      have e := (a x).dim_eq.trans (b.hasDimension _)
      rw [finrank_prod, localDim_split, localDim_low] at e
      exact Nat.add_right_cancel e
   obtain ⟨A, L, c, d, w⟩ := local_isFrame x E u
   have n: ContinuousAt (fun u=>(u,z)) x:=by fun_prop
   have v : ContinuousAt (fun u => (A u).prodMap (1 : G→L[ℝ] G)) x := by
      change ContinuousAt (fun u => (ContinuousLinearMap.prodMapL ℝ _ _ _ _) (A u, (1 : G→L[ℝ]G))) _
      fun_prop
   have k := (a x).smoothAt.cont.tendsto.comp n
   have e :=
     (OAI.Analysis.Calculus.tendsto_clm_comp ((a x).smoothAt.ambientDeriv.cont.comp
           (f := fun u => (u, z)) n).tendsto) v.tendsto
   exact ⟨A,L,c,d,w.and <| b.eventually_sign_eq ((w.self_of_nhds.prodMap (isFrame_id z)).forward (a x))
     k e (l := fun u : X => (L u).prodMap 1 ∘L inverseDeriv f (u, z))
     (w.mono fun _ i => (i.prodMap (isFrame_id z)).forward (a _))⟩

variable {z : G}
    {x : X}{A : E→L[ℝ] Ambient X}{L : Ambient X→L[ℝ] E}

lemma localSign_trim (b : Orientation Y (E×G)) (a : ∀x, DifferentialTopology.RegularAt f (x, z)) :
    localSign ((b.trim z a).prod (.std G)) b f (x, z) = 1 := by
 obtain ⟨V, W, d⟩ := (b.trim z a).frame x
 rw[localSign_eq _ _ (a _) (d.prodMap (isFrame_id z)), Orientation.read_prod _ _ d (isFrame_id z),
    show (Orientation.std G).read z 1 = 1 from detSign_one G, mul_one]
 exact Int.units_mul_self _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma invertible_invertible (p : E≃L[ℝ] F) : (p : E→L[ℝ] F).IsInvertible :=
 ⟨p, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma inv_invertible (p : E ≃L[ℝ] F) : (p : E→L[ℝ] F).inverse = (p.symm : F→L[ℝ] E) :=
 ContinuousLinearMap.ext fun _ => (invertible_invertible _).injective
   (((invertible_invertible _).self_apply_inverse _).trans (p.apply_symm_apply _).symm)

def Orientation.ofLinearEquiv (p : F ≃L[ℝ] E) : Orientation F E :=
 (Orientation.std F |>.rebase (invertible_invertible p.symm))

lemma Orientation.read_ofLinearEquiv (p : F ≃L[ℝ] E) (x : F) (A : E→L[ℝ] F) :
    (Orientation.ofLinearEquiv p).read x A = detSign ((p : F→L[ℝ] E) ∘L A) := by
 rw[detSign_comm (invertible_invertible p)]
 change detSign (A ∘L (p.symm : E→L[ℝ] F).inverse) = _
 rw[inv_invertible]
 rfl

lemma localSign_invertible {x : F} {f : F→F} (p : F ≃L[ℝ] E)
    (a : DifferentialTopology.RegularAt f x) :
    localSign (.ofLinearEquiv p) (.ofLinearEquiv p) f x = detSign (ambientDeriv f x) := by
 rw [localSign_eq _ _ a ((isFrame_id x).rebase (invertible_invertible p.symm)),
     Orientation.read_ofLinearEquiv, Orientation.read_ofLinearEquiv,
    detSign_comm (invertible_invertible p), detSign_comm (invertible_invertible p)]
 have i : ((1 : F→L[ℝ] F) ∘L (p.symm : E→L[ℝ] F)) ∘L (p : F→L[ℝ] E) = 1 :=
    ContinuousLinearMap.ext fun _ => p.symm_apply_apply _
 rw[i, detSign_one, one_mul];exact congrArg detSign (congrArg ((ambientDeriv f x).comp ·) i)

end

end OAI.Geometry.DifferentialTopology
