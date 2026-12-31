module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Data
public import OAI.NumberTheory.Langlands.Ram.Herbrand
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Compare

/-!
# Compatibility of finite presentations
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v}

namespace Presentation

variable (S : Presentation P)

omit [StabProjection K] in
lemma conj (x : P.D) :
    (∃ w : S.W, ∀ y : S.W, x * y * x⁻¹ = ((w * y * w⁻¹ : S.W) : P.D)) ∧
    (∃ t : SU2, ∀ u, x * S.s u * x⁻¹ = S.s (t*u*t⁻¹)) := by
  obtain ⟨w,t,rfl⟩ := S.onto x
  refine ⟨⟨w,fun y => ?_⟩,⟨t,fun u => ?_⟩⟩
  · rw [mul_assoc (w:P.D), ← (S.comm y t).eq]
    change _ = (w:P.D)*y*w.val⁻¹
    group
  · rw [(S.comm w t).eq,mul_assoc (S.s t), (S.comm w u).eq,
      map_mul,map_mul,map_inv]
    group

end Presentation


namespace Data

open Langlands

variable (X : Data P)

/-- Ramification subgroup viewed in D. -/
def layer (r : ℝ) : Subgroup P.D :=
  (X.upper.ram r).map X.S.W.subtypeₜ.toMonoidHom

lemma layer_mem (r : ℝ) (x : X.S.W) :
    (x : P.D) ∈ X.layer r ↔ x ∈ X.upper.ram r := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (show y = x from Subtype.ext e) ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

lemma layer_closed (r : ℝ) : IsClosed (X.layer r : Set P.D) :=
  X.S.W.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ (X.upper.closed r)

instance (r : ℝ) : (X.layer r).Normal where
  conj_mem := by
    rintro _ ⟨y,hy,rfl⟩ x
    obtain ⟨w,e⟩ := (X.S.conj x).1
    exact ⟨_,(X.upper.normal r).conj_mem y hy w, (e y).symm⟩

end Data

variable {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : FinPlace E} {Q : Prolong K ι' w}

/-- Compatible data. Ramification is pulled back with Herbrand shift. -/
structure Moves (b : LocalArc P Q) (X : Data P) (Y : Data Q) : Prop where
  weil (x) : b.map x ∈ X.S.W ↔ x ∈ Y.S.W
  inner : ∃ t : SU2, ∀ u, b.map (Y.S.s u) = X.S.s (t*u*t⁻¹)
  layer (r : ℝ) (x) : b.map x ∈ X.layer r ↔ x ∈ Y.layer (Ram.psi v.Comp w.Comp r)

lemma moves_id (X : Data P) : Moves (.id P) X X := by
  exact ⟨by simp, ⟨1,by simp⟩, by simp⟩

variable {L : Type} [Field L] [NumberField L] {ι'' : ClosureHom ℚ L}
  {u : FinPlace L} {R : Prolong K ι'' u}

lemma Moves.cancel {X : Data P} {Y : Data Q} {Z : Data R}
    {b : LocalArc P Q} {c : LocalArc Q R}
    (h : Moves b X Y) (h' : Moves (c.comp b) X Z) : Moves c Y Z := by
  constructor
  · intro x
    rw [← h.weil,← h'.weil,LocalArc.comp_map]
    rfl
  · obtain ⟨s,es⟩ := h.inner
    obtain ⟨t,et⟩ := h'.inner
    refine ⟨s⁻¹*t,fun y => b.map_injective ?_⟩
    rw [es]
    simpa [LocalArc.comp_map,mul_assoc] using et y
  · intro r x
    obtain ⟨t,rfl⟩ := (Ram.psi v.Comp w.Comp).surjective r
    rw [← h.layer, Ram.psi_trans, ← h'.layer,LocalArc.comp_map]
    rfl

lemma Moves.change_arc {v : FinPlace ℚ} {P : Prolong K (.id ℚ) v}
    {b : LocalArc P Q} {X : Data P} {Y : Data Q} (h : Moves b X Y) (c : LocalArc P Q) :
    Moves c X Y := by
  constructor
  · intro x
    rw [← h.weil]
    apply arc_compare_iff c b x X.S.W.isClosed'
    intro y z hz
    obtain ⟨w,e⟩ := (X.S.conj y).1
    let t : X.S.W := ⟨z,hz⟩
    change y * t * y⁻¹ ∈ X.S.W
    rw [e]
    exact Subtype.property _
  · let f (t u : SU2) := X.S.s (t*u*t⁻¹)
    have hf : IsClosed (range f) := (isCompact_range (by unfold f; fun_prop)).isClosed
    obtain ⟨s,es⟩ := h.inner
    have eh (x : P.D) : (fun u => x * b.map (Y.S.s u) * x⁻¹) ∈ range f := by
      obtain ⟨t,et⟩ := (X.S.conj x).2
      exact ⟨t*s,funext fun u => by rw [es,et]; simp [f,mul_assoc]⟩
    obtain ⟨t,et⟩ := arc_compare b c Y.S.s hf eh
    exact ⟨t,congrFun et.symm⟩
  · intro r x
    rw [← h.layer]
    exact arc_compare_iff c b x (X.layer_closed r)
      (fun x y hy => Subgroup.Normal.conj_mem inferInstance y hy x)

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
