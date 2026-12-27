module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thick
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.DensityProof

/-!
# Sieve density API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'

-- retain Group input for API uniformity and stability
/-- Induction by subdividing down to stars with short windows. -/
lemma Habitat.induction {ι G : Type} [Group G] {p : Aster ι G → Prop} {b : Base ι G}
    (hp : Habitat b p) {d : ℝ} (dpos : 0 < d)
    (P : Subtype p → Prop) (short : ∀ A, b.Short d A.val → P A)
    (cut : ∀ c : BinaryCut ι G, ∀ h : c.Within p,
      P ⟨_,h.left⟩ → P ⟨_,h.right⟩ → P ⟨_,h.meet⟩ → P ⟨_,h.parent⟩) :
    ∀ A, P A := by
  exact hp.uniform dpos P short (fun c h _ => cut c h)

variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

/-- A section has a unique extension from any thick sublocus. -/
lemma Thick.bijective (hp : Habitat b p) {S R} (h : Thick b S R)
    {X : Subtype p ⥤ C} (x : Subdivision X) (T) :
    Function.Bijective (fun f : Section X S T => f.shrink h.sub) := by
  exact Proof.bijective hp h x T

namespace Thick

variable {S R : Subtype p → Prop}

lemma induction (h : Thick b S R) (hp : Habitat b p)
    (P : ∀ (A : Subtype p), S A → Prop)
    (base : ∀ A, ∀ a : R A, P A (h.sub _ a))
    (cut : ∀ c : BinaryCut ι G, ∀ k : c.Within p, ∀ a,
      P ⟨_,k.left⟩ (h.trim a (.setWind c.u_le)) →
      P ⟨_,k.right⟩ (h.trim a (.setWind c.v_le)) →
      P ⟨_,k.meet⟩ (h.trim a (.setWind (c.both_u.trans c.u_le))) →
      P ⟨_,k.parent⟩ a) :
    ∀ A a, P A a := by
  intro A a
  obtain ⟨d,pos,g⟩ := h.short A a
  exact hp.induction pos (fun B => ∀ t : Trim A.val B.val, P B (h.trim a t))
    (fun B s t => base B (g B t s))
    (fun c k l r m t => cut c k _ (l (t.trans (.setWind c.u_le)))
      (r (t.trans (.setWind c.v_le))) (m (t.trans (.setWind (c.both_u.trans c.u_le)))))
    A (.refl _)

variable {X : Subtype p ⥤ C} {T : C}

lemma represents (h : Thick b S R) (hp : Habitat b p) (hx : Subdivision X)
    (x : Section X S T) : x.Represents ↔ (x.shrink h.sub).Represents := by
  have ext {T} (f g : Section X S T) (k : ∀ A, ∀ a : R A,
      f.proj A (h.sub _ a) = g.proj A (h.sub _ a)) : f = g :=
    (h.bijective hp hx T).1 (Section.ext (funext (fun _ => funext (k _))))
  constructor
  · intro r
    constructor
    · intro T f g k
      have e := ext (x.pre f) (x.pre g) k
      exact r.hom_ext (fun A a => congrArg (fun s => s.proj A a) e)
    · intro T y
      obtain ⟨y',rfl⟩ := (h.bijective hp hx T).2 y
      exact ⟨_,fun A a => r.lift_proj y' A (h.sub _ a)⟩
  · intro r
    constructor
    · intro _ _ _ k
      exact r.hom_ext (fun A a => k A (h.sub _ a))
    · intro T y
      obtain ⟨f,k⟩ := r.liftExists (y.shrink h.sub)
      have e := ext (x.pre f) y k
      exact ⟨f, fun A a => congrArg (fun s => s.proj A a) e⟩

end Thick

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
