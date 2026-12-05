module

public import OAI.DifferentialTopology.Orientations

/-! Orientation of an immersion induced by a framing of its normal directions. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y F E G : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

section
variable {M:F→L[ℝ] F}{t:ℝ}

lemma iso_smul (m : M.IsInvertible) (a : t ≠ 0) : (t • M).IsInvertible :=
 iso_inj (fun _ _ e => m.injective (smul_right_injective _ a e))

omit [FiniteDimensional ℝ F] in
open ContinuousLinearMap in
lemma detSign_scale {t:ℝ}(p:0<t) : detSign (t • (1:F→L[ℝ] F))=1:=by
 apply detSign_plus
 simp [ContinuousLinearMap.det, LinearMap.det_smul, pow_pos p]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma iso_product {A:E→L[ℝ] F}{D:Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D]
    {B:D→L[ℝ] G}(a:A.IsInvertible)(b:B.IsInvertible):
    (A.prodMap B).IsInvertible := make_iso (a.bijective.prodMap b.bijective)

lemma local_frame (x : X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : localDim x = finrank ℝ E) :
    ∃A:X→E→L[ℝ] Ambient X,∃L:X→Ambient X→L[ℝ] E,
     ContinuousAt A x∧ContinuousAt L x∧∀ᶠy in 𝓝 x, TangentFrame y (A y) (L y):=by
 obtain ⟨f, _, t⟩ := has_chart x E d
 exact ⟨inverseDifferential f, differential f, t.localDiffeoAt.smoothAt_inverseDifferential.continuousAt, t.smoothAt.differential_smooth.continuousAt, t.localDiffeoAt.near.mono fun _ m => m.coordinate⟩

end

variable {f : X×G → Y}

/-- Orient the unthickened manifold. -/
def Orientation.inducedOrientation (b : Orientation Y (E×G)) (z : G)
    (a :∀ x, LocalDiffeoAt f (x, z)) : Orientation X E where
 frameSign x A:=b.frameSign (f (x,z)) (differential f (x,z) ∘L (A.prodMap (1:G→L[ℝ] G)))
 transformationRule := by
   intro x A L d p r
   have h := (d.sep (tangentFrame_id z)).forward (a x)
   have v := b.transformationRule h (iso_product r (iso_one G))
   rw [detSign_prod r (iso_one G), detSign_one, mul_one] at v
   exact v
 localFrame x := by
   have u : localDim x = finrank ℝ E := by
      have e := (a x).same.trans (b.height _)
      rw [finrank_prod, localDim_split, localDim_eq_finrank] at e
      exact Nat.add_right_cancel e
   obtain ⟨A, L, c, d, w⟩ := local_frame x E u
   have n : ContinuousAt (fun u => (u, z)) x := by fun_prop
   have v : ContinuousAt (fun u=> (A u).prodMap (1:G→L[ℝ] G)) x:=by
      change ContinuousAt (fun u=>(ContinuousLinearMap.prodMapL ℝ _ _ _ _) (A u,(1:G→L[ℝ]G))) _
      fun_prop
   have k := (a x).smoothAt.continuousAt.tendsto.comp n
   have e := ((a x).smoothAt.differential_smooth.continuousAt.comp (f := fun u => (u, z)) n).tendsto.clm_comp v.tendsto
   exact ⟨A, L, c, d, w.and <| b.orientation ((w.self_of_nhds.sep (tangentFrame_id z)).forward (a x))
     k e (l:=fun u:X=>(L u).prodMap 1 ∘L inverseDifferential f (u,z))
     (w.mono fun _ i => (i.sep (tangentFrame_id z)).forward (a _))⟩

variable {z : G}
    {x:X}{A:E→L[ℝ] Ambient X}{L:Ambient X→L[ℝ] E}

lemma orientationSign_inducedOrientation (b : Orientation Y (E×G)) (a :∀ x, LocalDiffeoAt f (x, z)) :
    orientationSign ((b.inducedOrientation z a).prod (.std G)) b f (x, z) = 1 := by
 obtain ⟨V, W, d⟩ := (b.inducedOrientation z a).exists_frame x
 rw[orientationSign_eq _ _ (a _) (d.sep (tangentFrame_id z)), Orientation.sign_prod _ _ d (tangentFrame_id z),
    show (Orientation.std G).frameSign z 1 = 1 from detSign_one G, mul_one]
 exact Int.units_mul_self _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma iso_iso (p:E≃L[ℝ] F) : (p:E→L[ℝ] F).IsInvertible:=
 ⟨p, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma inv_iso (p:E ≃L[ℝ] F) : (p:E→L[ℝ] F).inverse=(p.symm:F→L[ℝ] E) :=
 ContinuousLinearMap.ext fun _ => (iso_iso _).injective (((iso_iso _).self_apply_inverse _).trans (p.apply_symm_apply _).symm)

def Orientation.iso (p:F ≃L[ℝ] E): Orientation F E:=
 (Orientation.std F |>.rebase (iso_iso p.symm))

lemma Orientation.read_iso (p:F ≃L[ℝ] E) (x:F)(A:E→L[ℝ] F):
    (Orientation.iso p).frameSign x A=detSign ((p : F→L[ℝ] E) ∘L A):=by
 rw[detSign_comm (iso_iso p)]
 change detSign (A ∘L (p.symm:E→L[ℝ] F).inverse)=_
 rw[inv_iso]
 rfl

lemma orientationSign_iso {x:F}{f:F→F} (p:F ≃L[ℝ] E) (a:LocalDiffeoAt f x):
    orientationSign (.iso p) (.iso p) f x = detSign (differential f x) := by
 rw [orientationSign_eq _ _ a ((tangentFrame_id x).rebase (iso_iso p.symm)), Orientation.read_iso, Orientation.read_iso,
    detSign_comm (iso_iso p), detSign_comm (iso_iso p)]
 have i: ((1:F→L[ℝ] F) ∘L (p.symm:E→L[ℝ] F)) ∘L (p:F→L[ℝ] E) =1:=
    ContinuousLinearMap.ext fun _ => p.symm_apply_apply _
 rw[i, detSign_one, one_mul]; exact congrArg detSign (congrArg ((differential f x).comp ·) i)

end DifferentialTopology

end

end

end OAI
