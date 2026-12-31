module

public import OAI.NumberTheory.Langlands.AG.Parts
public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-!
# Homogeneous bivariant operations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C]
variable {X Y Z L : C} {f : Y ⟶ X} {g : L ⟶ Z}

namespace Raw

/-- Homogeneity for a raw operation. -/
def Homogeneous (α : Raw f) (d : ℤ) : Prop :=
  ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    (s : IsPullback v p f u), DegMap (grade T) (grade U) d (α.act s)

/-- Homogeneous component. -/
def part (α : Raw f) (d : ℤ) : Raw f :=
  fun s => gradePart (grade _) (grade _) d (α s)

lemma part_act (α : Raw f) (d : ℤ)
    {T U : C} [Good T] {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) :
    (α.part d).act s = gradePart (grade T) (grade U) d (α.act s) := rfl

variable [GradeLaw C]
variable {α : Raw f} {β : Raw g}

open GradeLaw

lemma part_homogeneous (α : Raw f) (hf : BRep f) (d : ℤ) :
    (α.part d).Homogeneous d := by
  intro T U _ u v p s
  have := hf s
  exact (split T).deg_part (split U) _ _

lemma Commutes.part (h : α.Commutes β) (hf : BRep f)
    {e : ℤ} (hb : β.Homogeneous e) (d : ℤ) :
    (α.part d).Commutes β := by
  intro T U V W _ _ _ u v p i j q a b s t r x
  have := hf (r.paste_horiz s)
  have l := r.paste_horiz s
  have m := r.flip.paste_horiz t
  have E : (α.act l).comp (β.act t) = (β.act m).comp (α.act s) :=
    LinearMap.ext (h s t r)
  have eq : ((α.part d).act l).comp (β.act t) =
      (β.act m).comp ((α.part d).act s) := by
    rw [part_act, part_act,
      (hb t).part_comp (split T) (split V),
      (hb m).comp_part (split T) (split U) (split W), add_comm e d, E]
  exact LinearMap.congr_fun eq x

lemma commutes_of_part (h : ∀ d : ℤ, (α.part d).Commutes β)
    (hf : BRep f) : α.Commutes β := by
  intro T U V W _ _ _ u v p i j q a b s t r x
  have := hf (r.paste_horiz s)
  obtain ⟨A,hA⟩ := (split V).finite_sum_part (split W)
    (α.act (r.paste_horiz s)) (β.act t x)
  obtain ⟨B,hB⟩ := (split T).finite_sum_part (split U) (α.act s) x
  rw [← hA (A ∪ B) Finset.subset_union_left, ← hB (A ∪ B) Finset.subset_union_right,
    map_sum]
  exact Finset.sum_congr rfl (fun d _ => h d s t r x)

lemma Natural.part [BMLaws C] (h : α.Natural) (hf : BRep f)
    (d : ℤ) : (α.part d).Natural := by
  intro T U V W _ _ u v p i j q s t a b ha eu ev ep x
  have r : IsPullback b p q a := .of_right (by rw [ev, eu]; exact s) ep t
  have := hf s
  have := hf t
  have E : (α.act t).comp (push a) = (push b).comp (α.act s) :=
    LinearMap.ext (h s t ha eu ev ep)
  have A : DegMap (grade T) (grade V) 0 (push a) := by
    intro i x hx; rw [sub_zero]; exact push_grade ha hx
  have B : DegMap (grade U) (grade W) 0 (push b) := by
    intro i x hx; rw [sub_zero]; exact push_grade (ha.base r.flip) hx
  have eq : ((α.part d).act t).comp (push a) = (push b).comp ((α.part d).act s) := by
    rw [part_act, part_act, A.part_comp (split T) (split V),
      B.comp_part (split T) (split U) (split W), E, add_comm 0]
  exact LinearMap.congr_fun eq x

lemma valid_of_parts [Biv C] (hf : BRep f) (hn : α.Natural)
    (h : ∀ d, (α.part d).Valid) : α.Valid :=
  ⟨hn, fun _ _ _ _ r n c => commutes_of_part (fun d => (h d).central r n c) hf⟩

end Raw

variable (C) [Biv C]

/-- Seeds are homogeneous. -/
class HomogeneousSeeds : Prop where
  homogeneous {X Y : C} {f : Y ⟶ X} {α : Raw f} :
    Biv.seed α → ∃ d, α.Homogeneous d

variable {C}

namespace Raw

variable [GradeLaw C] [HomogeneousSeeds C] {α : Raw f}

lemma Compatible.part (h : α.Compatible) (hf : BRep f) (d : ℤ) :
    (α.part d).Compatible := by
  intro _ _ _ _ r n s
  obtain ⟨_,hs⟩ := HomogeneousSeeds.homogeneous s
  exact (h r n s).part hf hs d

lemma Valid.part (h : α.Valid) (hf : BRep f) (d : ℤ) :
    (α.part d).Valid := by
  refine ⟨h.natural.part hf d, ?_⟩
  intro _ _ _ β r n c
  rcases c with s | c
  · exact h.compatible.part hf d r n s
  · exact (commutes_of_part (fun e =>
      ((h.central r (n.part r e) (.inr (c.part r e))).part hf
        (part_homogeneous β r e) d).symm) r).symm

end Raw

namespace Op

/-- Homogeneous component. -/
def part (α : Op f) (d : ℤ) : Op f :=
  Classical.epsilon fun β => β.raw = α.raw.part d

variable [GradeLaw C] [HomogeneousSeeds C]

lemma part_raw (α : Op f) (hf : BRep f) (d : ℤ) :
    (α.part d).raw = α.raw.part d :=
  Classical.epsilon_spec (p := fun β : Op f => β.raw = _)
    ⟨_, raw_mk _ (α.valid.part hf d)⟩

lemma part_degree (α : Op f) (hf : BRep f) (d : ℤ) :
    (α.part d).HasDegree d := by
  change (α.part d).raw.Homogeneous d
  rw [part_raw _ hf]
  exact Raw.part_homogeneous _ hf d

variable {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

lemma part_act [Good T] (α : Op f) (hf : BRep f) (d : ℤ)
    (s : IsPullback v p f u) :
    (α.part d).act s = gradePart (grade T) (grade U) d (α.act s) := by
  rw [act, part_raw _ hf]
  rfl

lemma part_action [Good T] (α : Op f) (hf : BRep f) (d : ℤ)
    (s : IsPullback v p f u) {i : ℤ} {x : CH T} (hx : x ∈ grade T i) :
    (α.part d).act s x = gradeProj (grade U) (i-d) (α.act s x) := by
  rw [part_act _ hf]
  exact (GradeLaw.split T).part _ _ _ hx

lemma part_base (α : Op f) (hf : BRep f) (d : ℤ)
    (s : IsPullback v p f u) :
    (α.part d).base s = (α.base s).part d := by
  apply ext
  intro _ _ _ _ _ _ _ _
  rw [base_act, part_act _ hf, part_act _ (hf.base s), base_act]

lemma part_ext (hf : BRep f) {α β : Op f}
    (h : ∀ d, α.part d = β.part d) : α = β := by
  apply ext
  intro T U _ _ _ _ s x
  have := hf s
  refine LinearMap.congr_fun
    ((GradeLaw.split T).part_ext (GradeLaw.split U) fun d => ?_) x
  rw [← part_act _ hf, ← part_act _ hf, h]

lemma HasDegree.part_self {α : Op f} {d : ℤ} (ha : α.HasDegree d) (hf : BRep f) :
    α.part d = α := by
  apply ext
  intro T U _ _ _ _ s x
  have := hf s
  rw [part_act _ hf, DegMap.part_self (ha s) (GradeLaw.split T) (GradeLaw.split U)]

end Op
end OAI.NumberTheory.Langlands.AG
