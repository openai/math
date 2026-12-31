module

public import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
public import OAI.NumberTheory.Langlands.ALab.Hom
public import OAI.NumberTheory.Langlands.Hint
public import OAI.NumberTheory.Langlands.EN.CapAlg

/-!
# Product of emitters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Em

open ALab Lab

variable {K : LabelKit} {G : Geo K} {A B : ALab K}

variable (x : Em G A) (y : Em G B)

/-- Tensor product. -/
def pair : Em G (A.prod B) :=
  ⟨x.state ⊗ₑ y.state, x.capped.prod y.capped, x.emits.prod y.emits⟩

@[simp] theorem state_pair : (x.pair y).state = x.state ⊗ₑ y.state := rfl

theorem lon_pair : lon (x.pair y).state = lon x.state + lon y.state :=
  lon_tens ..

theorem dist_pair_sq (x' : Em G A) (y' : Em G B) :
    dist (x.pair y) (x'.pair y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  dist_tens_sq ..

theorem pair_translate (t : ℝ) :
    (x.translate t).pair (y.translate t) = (x.pair y).translate t :=
  ext (warm_tens ..).symm

@[simp] theorem pair_zero : (0 : Em G A).pair (0 : Em G B) = 0 :=
  ext (zero_tens_zero ..)

theorem pair_c (t : ℝ) : (c G A t).pair (c G B t) = c G (A.prod B) t :=
  ext (anchor_prod ..).symm

theorem pair_fst : Emit A (Hom.fst A B).toMap (x.pair y).state x.state :=
  (emit_fst_iff A (.id _) ..).mpr x.emits

theorem pair_snd : Emit B (Hom.snd A B).toMap (x.pair y).state y.state :=
  (emit_snd_iff B (.id _) ..).mpr y.emits

theorem pair_inl : Emit (A.prod B) (Hom.inl A B).toMap x.state (x.pair y).state :=
  x.emits.column (emit_zero ..)

theorem pair_inr : Emit (A.prod B) (Hom.inr A B).toMap y.state (x.pair y).state :=
  (emit_zero ..).column y.emits

variable {x y}

theorem emit_pair_iff {J : Lab K} {f : Map J (A.prod B).lab} {z : State G J} :
    Emit (A.prod B) f z (x.pair y).state ↔
      Emit A ((Hom.fst A B).toMap.comp f) z x.state ∧
      Emit B ((Hom.snd A B).toMap.comp f) z y.state := by
  refine ⟨fun h => ⟨h.trans (x.pair_fst y), h.trans (x.pair_snd y)⟩, ?_⟩
  exact fun h => h.1.column h.2

theorem pair_emit_iff {C : ALab K} (f : (A.prod B).Hom C) (z : State G C.lab) :
    Emit C f.toMap (x.pair y).state z ↔
      Emit C (f.comp (.inl A B)).toMap x.state z ∧
      Emit C (f.comp (.inr A B)).toMap y.state z := by
  refine ⟨fun h => ⟨(x.pair_inl y).trans h, (x.pair_inr y).trans h⟩, ?_⟩
  rintro ⟨h, k⟩
  have ee : f = (f.comp (.inl A B)).comp (.fst A B) + (f.comp (.inr A B)).comp (.snd A B) := by
    ext v
    rw [Hom.add_apply]
    simp only [Hom.comp_apply, ← map_add]
    congr 1
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [ee]
  exact ((x.pair_fst y).trans h).add ((x.pair_snd y).trans k)

theorem pair_mono {x' : Em G A} {y' : Em G B} (h : x ≤ x') (k : y ≤ y') :
    x.pair y ≤ x'.pair y' :=
  le_def.mpr (emit_pair_iff.mpr
    ⟨(x'.pair_fst y').trans_id h, (x'.pair_snd y').trans_id k⟩)

theorem emit_neg_id {x y : Em G A} :
    Emit A (-Hom.id A).toMap x.state y.state ↔ y ≤ x :=
  emit_neg_iff (f := .id _)

end OAI.NumberTheory.Langlands.EN.Em
