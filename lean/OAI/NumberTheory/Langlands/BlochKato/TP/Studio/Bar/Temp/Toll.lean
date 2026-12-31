module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Bills
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Function DC

namespace Temp

variable {R : Type} [Ring R]

/-- Desired vanishing range testing threshold n. -/
def out : Temp → ℤ → ℤ → Prop
| .cold => fun n i => i < n
| .hot => fun n i => n < i

def Bound (z : Temp) (n : ℤ) (X : DC R) : Prop :=
  ∀ i, z.out n i → X.Van i

/-- Pay a possible degree moving onto a cut. -/
def toll : Temp → ℤ → ℤ
| .cold => fun n => n-1
| .hot => id

/-- Width box offset to the top twist. -/
def crest {A : Type} [Zero A] : Temp → A → A
| .cold => id
| .hot => fun _ => 0

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {K : Set D} {d a : D} {z : Temp} {n : ℤ}

omit [IsOrderedAddMonoid D] in
lemma Bound.empty : z.Bound n (F.slot ∅ d) ↔ z.Bound n (F.w d).cx :=
  forall_congr' fun _ => forall_congr' fun _ =>
    ((Hom.quasi_of_bijective _ (F.rf_empty_bij d)).van_iff _).symm

lemma wedge (h : F.Monic K a)
    (s : z.Bound n (F.slot K d)) (p : z.Bound n (F.slot K (d-a))) :
    z.Bound (z.toll n) (F.slot (insert a K) d) := by
  intro i hi
  refine (h.short d).van_right i (s i ?_) (p _ ?_)
  all_goals cases z <;> simp only [out,toll,id_eq] at * <;> omega

private lemma factor {e : D} (p : d-a ≤ e) (q : e ≤ d)
    {i : ℤ} (he : (F.slot K e).Van i) (x) :
    (F.up K (p.trans q)).H i x = 0 := by
  have eq : (F.up K q).comp (F.up K p) = F.up K (p.trans q) :=
    Hom.ext (LinearMap.ext (F.up_up K p q))
  rw [← eq,Hom.comp_H,LinearMap.comp_apply,Subsingleton.elim ((F.up K p).H i x) 0,map_zero]

/-- Back up, for lower bound from the low twist or upper from the high twist:
the possibly unpaid increase factors through a known middle twist. The bound
on the contact then forces vanishing. -/
lemma back (h : F.Monic K a) {u} (hu : 0 ≤ u) (ua : u ≤ a)
    (s : z.Bound n (F.slot K (d + z.crest a - u)))
    (p : z.Bound (z.toll n) (F.slot (insert a K) (d + z.crest a))) :
    z.Bound n (F.slot K d) := by
  intro i hi
  have f := factor (d := d + z.crest a) (sub_le_sub_left ua _) (sub_le_self _ hu) (s i hi)
  cases z with
  | cold =>
    rw [show d = d+a-a by rw [add_sub_cancel_right]]
    have g := inj_of_van ((h.short (d+a)).exact_δ_H (i-1) i (by omega))
      (p _ (by simp only [out,toll] at hi ⊢; omega))
    exact ⟨fun x y => g ((f x).trans (f y).symm)⟩
  | hot =>
    rw [← add_zero d]
    have g := surj_of_van ((h.short (d+0)).exact_H i) (p i hi)
    refine ⟨fun x y => ?_⟩
    obtain ⟨x,rfl⟩ := g x
    obtain ⟨y,rfl⟩ := g y
    exact (f x).trans (f y).symm

end Temp
end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
