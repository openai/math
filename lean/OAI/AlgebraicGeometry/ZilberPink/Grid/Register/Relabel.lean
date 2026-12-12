module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Bounds
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

@[implicit_reducible] def Relabel [M : World] (A B : Wire) := ★ (A.X ≃+ B.X)

namespace Relabel

variable [M : World] {a : ★ Arena} {A B : Wire}

/-- The transpose of f is the inverse of the relabeling. -/
@[implicit_reducible] def Mirrors (e : Relabel A B) (f : Hom A B) : Prop :=
  ☆(A.tr B f = e.symm.toAddMonoidHom)

@[implicit_reducible] def play (e : Relabel A B) (x : A.Register a) : B.Register a :=
  ☆(OAI.NumberTheory.Transcendence.Schanuel.Circuit.run e.toEquiv x)

end Relabel

class RelabelKit (M : World) : Prop extends SwitchKit M where
  mirror {A : Wire} {B : Wire} {f : Hom A B} : f.Bij ↔ ∃ e : Relabel A B, e.Mirrors f
  play_caps {a : ★ Arena} {A : Wire} {B : Wire} {t : Temp} (e : Relabel A B) (x : A.Register a) :
    x.Caps t → (e.play x).Caps t
  play_fee {a : ★ Arena} {A : Wire} {B : Wire} {C : Wire} {e : Relabel A B} {f : Hom A B} (h : e.Mirrors f)
     (g : Hom B C) (x : A.Register a) (y : C.Register a) :
    fee g (e.play x) y = fee (g.comp f) x y
  fee_play {a : ★ Arena} {A : Wire} {B : Wire} {e : Relabel A B} {f : Hom A B} (h : e.Mirrors f) (x : A.Register a) :
    fee f x (e.play x) = fee (.id A) x x

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Arena DigitWindows.PairedData in
theorem RelabelKit.event : ∀ᵂ M, RelabelKit M := by
  eventually M =>
  refine' { toSwitchKit := ‡SwitchKit.event, .. }
  all_goals transfer

  · intro A B f
    constructor
    · intro h
      exact ⟨(AddEquiv.ofBijective _ ⟨(injective_tr A B f).mpr h.2,(surjective_tr A B f).mpr h.1⟩).symm,rfl⟩
    · rintro ⟨e,h⟩
      refine ⟨(surjective_tr A B f).mp ?_,(injective_tr A B f).mp ?_⟩ <;> rw [h]
      · exact e.symm.surjective
      · exact e.symm.injective
  · intros _ _ _ _ _ _ h; exact h.run _
  · intro a A B C e f h g x y
    rw [defect_run_target,tr_comp,h]; rfl
  · intro a A B e f h x
    rw [defect_run,h,tr_id]
    simp

    rfl

variable [M : World] [Arith M] [RelabelKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}
variable {e : Relabel A B} {f : Hom A B}

omit [Arith M] in
lemma Relabel.Mirrors.bij (h : e.Mirrors f) : f.Bij := RelabelKit.mirror.mpr ⟨_,h⟩

omit [Arith M] in
lemma Hom.Bij.mirror (h : f.Bij) : ∃ e : Relabel A B, e.Mirrors f := RelabelKit.mirror.mp h

lemma free_play (h : e.Mirrors f) (g : Hom B C) (x : A.Register a) (z : C.Register a) :
    Free ρ g (e.play x) z ↔ Free ρ (g.comp f) x z := by
  unfold Free
  rw [RelabelKit.play_fee h]

lemma Live.play (l : Live ρ t x) (h : e.Mirrors f) : Live ρ t (e.play x) := by
  have i : Free ρ f x (e.play x) := .of_le (RelabelKit.fee_play h x).le l.free
  refine ⟨RelabelKit.play_caps _ _ l.caps, ?_, ?_⟩ <;> rw [free_play h]
  · simpa using i
  · simpa using i.comp l.free_neg

open ValuedLattice

lemma RegisterModel.Rep.play {b : RegisterModel ρ a t} {X : b.Obj A}
    (l : b.Rep x X) (h : e.Mirrors f) :
    b.Rep (e.play x) (push f X) := by
  have m := b.rep_obj (l.live.play h)
  refine ⟨m.live,eq_of_forall_ge_iff fun Y => ?_⟩
  obtain ⟨y,k⟩ := exists_rep Y
  rw [push_le,← arr_id,m.arr k,l.arr k,free_play h,Hom.id_comp]

end OAI.AlgebraicGeometry.ZilberPink.Grid
