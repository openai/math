module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveGear

/-!
# Field components of gear
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {F : Type} [Gear F]

/-- Representation conditions only (e.g., zero value at zero). -/
def Rep : F → Prop := Valid (fun _ => True)

variable [AddCommGroup F] [Module ℝ F]

/-- Read off a field. -/
structure Channel (F : Type) [AddCommGroup F] [Module ℝ F] where
  d : ℕ
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [fin : FiniteDimensional ℝ E]
  val : F →ₗ[ℝ] (X d → E)

attribute [instance] Channel.norm Channel.space Channel.fin

/-- Interpretation of Gear via a finite collection of fields. -/
class Lawful (F : Type) [Gear F] [AddCommGroup F] [Module ℝ F] where
  Tap : Type
  [ne : Nonempty Tap]
  [finite : Finite Tap]
  ch : Tap → Channel F
  valid_iff (p : Check Prop) (f : F) :
    Valid p f ↔ Rep f ∧ ∀ i, p ((ch i).val f)
  size_le (q : Check ℝ) (f : F) (C : ℝ) :
    size q f ≤ C ↔ ∀ i, q ((ch i).val f) ≤ C
  ext {f g : F} : Rep f → Rep g → (∀ i, (ch i).val f = (ch i).val g) → f = g
  origin {f : F} : Rep f → ∀ i, (ch i).val f 0 = 0
  scale_ch (i) {t : ℝ} : 0 < t → ∀ f, (ch i).val (scale t f) = scale t ((ch i).val f)
  rep_zero : Rep (0 : F)
  rep_add {f g : F} : Rep f → Rep g → Rep (f + g)
  rep_smul (r : ℝ) {f : F} : Rep f → Rep (r • f)
  rep_scale {t : ℝ} : 0 < t → ∀ {f : F}, Rep f → Rep (scale t f)
  scale_add (t : ℝ) (f g : F) : scale t (f + g) = scale t f + scale t g
  scale_smul (t r : ℝ) (f : F) : scale t (r • f) = r • scale t f
  scale_one (f : F) : scale 1 f = f
  scale_scale (t s : ℝ) (f : F) : scale t (scale s f) = scale (s * t) f

attribute [instance] Lawful.ne Lawful.finite

export Lawful (Tap ch valid_iff size_le origin scale_ch rep_zero
  scale_add scale_smul scale_one scale_scale)

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

instance : Lawful (X d → E) where
  Tap := Unit
  ch _ := ⟨d, E, .id⟩
  valid_iff _ f := ⟨fun h => ⟨⟨h.1, trivial⟩, fun _ => h.2⟩, fun h => ⟨h.1.1, h.2 ()⟩⟩
  size_le _ _ _ := ⟨fun h _ => h, fun h => h ()⟩
  ext _ _ h := h ()
  origin h _ := h.1
  scale_ch _ _ _ _ := rfl
  rep_zero := ⟨rfl, trivial⟩
  rep_add h k := ⟨by rw [Pi.add_apply, h.1, k.1, add_zero], trivial⟩
  rep_smul r _ h := ⟨by rw [Pi.smul_apply, h.1, smul_zero], trivial⟩
  rep_scale {t} _ {f} h := ⟨show f (t • 0) = 0 by rw [smul_zero, h.1], trivial⟩
  scale_add _ _ _ := rfl
  scale_smul _ _ _ := rfl
  scale_one f := funext fun x => congrArg f (one_smul ℝ x)
  scale_scale t s f := funext fun x => congrArg f (mul_smul s t x).symm

variable {G : Type} [Gear G] [AddCommGroup G] [Module ℝ G]

def Channel.comp (a : Channel F) (L : G →ₗ[ℝ] F) : Channel G :=
  ⟨a.d, a.E, a.val.comp L⟩

variable [Lawful F] [Lawful G]

open Lawful

instance : Lawful (F × G) where
  Tap := Tap F ⊕ Tap G
  ch := Sum.elim (fun i => (ch i).comp (.fst _ _ _)) (fun i => (ch i).comp (.snd _ _ _))
  valid_iff p f := by
    change (Valid p f.1 ∧ Valid p f.2) ↔ (Rep f.1 ∧ Rep f.2) ∧ _
    rw [valid_iff p f.1, valid_iff p f.2, Sum.forall]
    exact and_and_and_comm
  size_le q f c := by
    change max (size q f.1) (size q f.2) ≤ c ↔ _
    rw [max_le_iff, size_le q f.1, size_le q f.2, Sum.forall]
    rfl
  ext h k g := Prod.ext (Lawful.ext h.1 k.1 fun i => g (.inl i))
    (Lawful.ext h.2 k.2 fun i => g (.inr i))
  origin h := Sum.rec (origin h.1) (origin h.2)
  scale_ch i _ ht f := by
    rcases i with i | i
    · exact scale_ch i ht f.1
    · exact scale_ch i ht f.2
  rep_zero := ⟨rep_zero, rep_zero⟩
  rep_add h k := ⟨rep_add h.1 k.1, rep_add h.2 k.2⟩
  rep_smul r _ h := ⟨rep_smul r h.1, rep_smul r h.2⟩
  rep_scale {_} ht {_} h := ⟨rep_scale ht h.1, rep_scale ht h.2⟩
  scale_add t f g := Prod.ext (scale_add t f.1 g.1) (scale_add t f.2 g.2)
  scale_smul t r f := Prod.ext (scale_smul t r f.1) (scale_smul t r f.2)
  scale_one f := Prod.ext (scale_one f.1) (scale_one f.2)
  scale_scale t s f := Prod.ext (scale_scale t s f.1) (scale_scale t s f.2)

variable {f g : F}

/-- Read off field `i`. -/
abbrev tap (i : Tap F) := (ch i).val

theorem Rep.add : Rep f → Rep g → Rep (f + g) := rep_add

theorem Rep.smul (h : Rep f) (r : ℝ) : Rep (r • f) := rep_smul r h

theorem Rep.neg (h : Rep f) : Rep (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem Rep.sub (h : Rep f) (k : Rep g) : Rep (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Rep.scale (h : Rep f) {t : ℝ} (ht : 0 < t) : Rep (scale t f) := rep_scale ht h

def scaleLinear (t : ℝ) : F →ₗ[ℝ] F where
  toFun := scale t
  map_add' := scale_add t
  map_smul' := scale_smul t

theorem scale_zero (t : ℝ) : scale t (0 : F) = 0 := (scaleLinear t).map_zero
theorem scale_neg (t : ℝ) (f : F) : scale t (-f) = -scale t f := (scaleLinear t).map_neg f
theorem scale_sub (t : ℝ) (f g : F) :
    scale t (f - g) = scale t f - scale t g := (scaleLinear t).map_sub f g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
