module

public import OAI.DifferentialTopology.LinearGroupComponents

/-! Homotopies and pointwise operations on loops of linear isomorphisms. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]

variable {K L P : Set X} {U : Set Y} {V : Set Z} {f g : X → Y} {s r : X → Z}

lemma HomotopicOn.intro (a : ℝ×X → Y)
   (c : ContinuousOn a (timeInterval ×ˢ K))
   (m : MapsTo a (timeInterval ×ˢ K) U)
   (l : EqOn (fun x => a (0, x)) f K) (r : EqOn (fun x => a (1, x)) g K) :
   HomotopicOn f g K U := ⟨a, c, m, l, r, fun _ _ _ _ w => w.elim⟩

lemma HomotopicOn.sep (h : HomotopicOn f g K U P) (d : HomotopicOn r s K V P) :
    HomotopicOn (fun x => (f x, r x)) (fun x => (g x, s x)) K (U ×ˢ V) P := by
 obtain ⟨a, A⟩ := h; obtain ⟨b, B⟩ := d
 exact ⟨fun x => (a x, b x), A.continuousOn.prodMk B.continuousOn, fun _ w => ⟨A.mapsTo w, B.mapsTo w⟩,
    fun _ w => Prod.ext (A.initial w) (B.initial w), fun _ w => Prod.ext (A.final w) (B.final w),
    fun _ t _ w p => Prod.ext (A.fixedOn _ t _ w p) (B.fixedOn _ t _ w p)⟩

/-- Unbased nullhomotopy. -/
def NullhomotopicIn (U : Set Y) (f : X → Y) (K : Set X := univ) :=
 ∃ u, u ∈ U ∧ HomotopicOn f (fun _ => u) K U

lemma NullhomotopicIn.to {u} (h : HomotopicOn f (fun _ => u) K U) (v : u ∈ U) :
    NullhomotopicIn U f K := ⟨u, v, h⟩

lemma NullhomotopicIn.take {u} (v : u ∈ U) : NullhomotopicIn U (fun _ : X => u) K :=
 .to (.refl continuousOn_const (fun _ _ => v)) v

lemma HomotopicOn.null (h : HomotopicOn f g K U) (a : NullhomotopicIn U g K) :
    NullhomotopicIn U f K :=
 ⟨_, a.choose_spec.1, h.trans a.choose_spec.2⟩

lemma NullhomotopicIn.cont (h : NullhomotopicIn U f K) : ContinuousOn f K := h.choose_spec.2.cont
lemma NullhomotopicIn.maps (h : NullhomotopicIn U f K) : MapsTo f K U := h.choose_spec.2.maps
lemma NullhomotopicIn.join (h : NullhomotopicIn U f K) {p : Y → Z} (c : ContinuousOn p U)
    (m : MapsTo p U V) : NullhomotopicIn V (p ∘ f) K :=
 ⟨_, m h.choose_spec.1, h.choose_spec.2.join c m⟩
lemma NullhomotopicIn.front (h : NullhomotopicIn U f K) {J : Set Z}
   {p : Z → X} (c : ContinuousOn p J) (m : MapsTo p J K) : NullhomotopicIn U (f ∘ p) J :=
 ⟨_, h.choose_spec.1, h.choose_spec.2.front c m⟩
lemma NullhomotopicIn.sep (a : NullhomotopicIn U f K) (b : NullhomotopicIn V r K) :
    NullhomotopicIn (U ×ˢ V) (fun x => (f x, r x)) K :=
 ⟨_, ⟨a.choose_spec.1, b.choose_spec.1⟩, a.choose_spec.2.sep b.choose_spec.2⟩
lemma NullhomotopicIn.mono (a : NullhomotopicIn U f K) (i : L ⊆ K) {W} (l : U ⊆ W) :
    NullhomotopicIn W f L :=
 ⟨_, l a.choose_spec.1, a.choose_spec.2.weaken i l .rfl⟩
variable {E F H : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma cont_glmix :
   ContinuousOn (fun t:(F→L[ℝ] H) × (E →L[ℝ] F) =>t.1 ∘L t.2) (isomorphismLocus F H×ˢ isomorphismLocus E F):=by
 fun_prop

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma maps_glmix :
   MapsTo (fun t:(F→L[ℝ] H) × (E →L[ℝ] F) =>t.1 ∘L t.2) (isomorphismLocus F H×ˢ isomorphismLocus E F) (isomorphismLocus E H):=
 fun _ h => (mem_isomorphismLocus.mp h.1).comp h.2

lemma cont_glinv : ContinuousOn ContinuousLinearMap.inverse (isomorphismLocus E F) :=
 fun _ w => (smoothAt_inv_iso w).continuousAt.continuousWithinAt
omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma maps_glinv : MapsTo ContinuousLinearMap.inverse (isomorphismLocus E F) (isomorphismLocus F E) :=
 fun _ w => (mem_isomorphismLocus.mp w).inverse

variable {d₁ e₁:X→F→L[ℝ] H}{d₂ e₂:X→E→L[ℝ] F}

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma HomotopicOn.composeLinearMap (a : HomotopicOn d₁ e₁ K (isomorphismLocus F H) P)
    (b : HomotopicOn d₂ e₂ K (isomorphismLocus E F) P) :
   HomotopicOn (fun x=>d₁ x ∘L d₂ x) (fun x=>e₁ x ∘L e₂ x) K (isomorphismLocus E H) P:=
 (a.sep b).join cont_glmix maps_glmix

lemma HomotopicOn.inverseLinearMap (a : HomotopicOn d₁ e₁ K (isomorphismLocus F H) P) :
    HomotopicOn (fun x => (d₁ x).inverse) (fun x => (e₁ x).inverse) K (isomorphismLocus H F) P :=
 a.join cont_glinv maps_glinv

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma NullhomotopicIn.composeLinearMap (a : NullhomotopicIn (isomorphismLocus F H) d₁ K)
    (b : NullhomotopicIn (isomorphismLocus E F) d₂ K) :
    NullhomotopicIn (isomorphismLocus E H) (fun x=>d₁ x ∘L d₂ x) K:= (a.sep b).join cont_glmix maps_glmix
lemma NullhomotopicIn.inverseLinearMap (a : NullhomotopicIn (isomorphismLocus F H) d₁ K) :
    NullhomotopicIn (isomorphismLocus H F) (fun x => (d₁ x).inverse) K := a.join cont_glinv maps_glinv
variable {J : Type}
 [NormedAddCommGroup J] [NormedSpace ℝ J]

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma _root_.OAI.DifferentialTopology.prodMap
  {A:E→L[ℝ] F}{B:H→L[ℝ] J}(i:A.IsInvertible)(j:B.IsInvertible):(A.prodMap B).IsInvertible:=
 by obtain ⟨a, rfl⟩ := i; obtain ⟨b, rfl⟩ := j; exact ⟨a.prodCongr b, rfl⟩

omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F][FiniteDimensional ℝ H] in
lemma HomotopicOn.prodMapLinearMap {p q:X→H →L[ℝ] J}
   (a : HomotopicOn d₂ e₂ K (isomorphismLocus E F) P) (b : HomotopicOn p q K (isomorphismLocus H J) P) :
    HomotopicOn (fun x => (d₂ x).prodMap (p x)) (fun x => (e₂ x).prodMap (q x)) K (isomorphismLocus (E×H) (F×J)) P :=
 (a.sep b).join ((ContinuousLinearMap.prodMapL ℝ E F H J).continuous.continuousOn)
      fun _ w => DifferentialTopology.prodMap (mem_isomorphismLocus.mp w.1) w.2

variable {p q:X→E→L[ℝ] E}
lemma HomotopicOn.detSign_eq (h : HomotopicOn p q K (isomorphismLocus E E) P) {x : X}
    (v : x ∈ K) : detSign (p x) = detSign (q x) := by
 obtain ⟨a, c⟩ := h
 rw [←c.initial v,←c.final v]
 exact detSign_along isPreconnected_Icc ((c.continuousOn.comp (f := fun t => (t, x))
   (by fun_prop) (s := timeInterval) (fun _ j => ⟨j, v⟩))) (fun _ i => c.mapsTo ⟨i, v⟩) zero_mem_timeInterval one_mem_timeInterval

lemma NullhomotopicIn.homotopic_const (n:NullhomotopicIn (isomorphismLocus E E) p K){A:E→L[ℝ] E}
    (a:A.IsInvertible)
   {x : X} (v : x ∈ K) (d : detSign (p x) = detSign A) : HomotopicOn p (fun _ => A) K (isomorphismLocus E E) := by
 obtain ⟨_, b, h⟩ := n
 exact h.trans (detSign_homotopicOn b a (d.symm.trans (h.detSign_eq v)))

lemma NullhomotopicIn.one (n : NullhomotopicIn (isomorphismLocus E E) p K)
   {x : X} (v : x ∈ K) (d : detSign (p x) = 1) : HomotopicOn p (fun _ => 1) K (isomorphismLocus E E) :=
 n.homotopic_const (iso_one E) v (by simp [d, detSign_one])

end DifferentialTopology

end

end

end OAI

namespace ContinuousLinearMap.IsInvertible

export OAI.DifferentialTopology (prodMap)

end ContinuousLinearMap.IsInvertible
