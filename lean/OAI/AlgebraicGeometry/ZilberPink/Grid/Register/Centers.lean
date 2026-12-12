module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Boundary
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

class CenterKit (M : World) : Prop extends RimKit M where
  rim_pack {a : ★ Arena} {A : Wire} {B : Wire} (u : A.Rim a) (v : B.Rim a) :
    ∃ p : (A.prod B).Rim a, ∀ w, p w = pack (u w) (v w)
  rim_eval {a : ★ Arena} {A : Wire} {B : Wire} (s : Pattern A B) (u : A.Rim a) : ∃ v : B.Rim a, ∀ w, v w = s.eval (u w)

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Arena DigitWindows.PairedData in
theorem CenterKit.event : ∀ᵂ M, CenterKit M := by
  eventually M =>
  refine' { toRimKit := ‡RimKit.event, .. }
  all_goals transfer

  · intro a A B u v
    exact ⟨⟨_,(OAI.NumberTheory.Transcendence.Schanuel.Circuit.PreservesInterpolation.wMap_pack).continuous.comp
      (u.continuous.prodMk v.continuous)⟩,fun w => rfl⟩
  · intro a A B s u
    have l : LipschitzWith 1 (fun x : a A.X => s.eval x) :=
      LipschitzWith.of_dist_le_mul fun x y =>
        (dist_gradeQ ..).trans ((dist_gradeK ..).trans (by simp))
    exact ⟨⟨_,l.continuous.comp u.continuous⟩,fun _ => rfl⟩

variable [M : World] [Arith M] [CenterKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}

open ValuedLattice

namespace RegisterModel

variable {b : RegisterModel ρ a t}
variable {X : CircleFactor → b.Obj A} {X₀ : b.Obj A} {Y : CircleFactor → b.Obj B} {Y₀ : b.Obj B}

def BoundaryRep (b : RegisterModel ρ a t) (X : CircleFactor → b.Obj A) := ∃ X₀, b.Centers X X₀

lemma Centers.rim (h : b.Centers X X₀) : b.BoundaryRep X := ⟨_,h⟩

namespace BoundaryRep

lemma const (X : b.Obj A) : b.BoundaryRep (fun _ => X) := (Centers.const _).rim

lemma prod (hx : b.BoundaryRep X) (hy : b.BoundaryRep Y) : b.BoundaryRep (fun w => prod (X w) (Y w)) := by
  obtain ⟨_,u,h,_⟩ := hx
  obtain ⟨_,v,k,_⟩ := hy
  obtain ⟨p,l⟩ := CenterKit.rim_pack u v
  apply Centers.rim
  exact Centers.mk (u := p) fun w => (l w).symm ▸ (h w).pack (k w)

lemma residue (hx : b.BoundaryRep X) (s : DropSpec A B) :
    b.BoundaryRep (fun w => residue s (X w)) := by
  obtain ⟨_,u,h,_⟩ := hx
  obtain ⟨p,f⟩ := s.pattern
  obtain ⟨v,k⟩ := CenterKit.rim_eval p u
  exact ⟨_,Centers.mk (u := v) fun w => (k w).symm ▸ f (h w)⟩

lemma push (hx : b.BoundaryRep X) (f : Hom A B) : b.BoundaryRep (fun w => push f (X w)) := by
  simpa [residue_row] using (hx.prod (const ⊥)).residue (.row f)

lemma pull (hx : b.BoundaryRep X) (f : Hom B A) : b.BoundaryRep (fun w => pull f (X w)) := by
  simpa [residue_col] using ((const ⊤).prod hx).residue (.col f)

variable {Z : CircleFactor → b.Obj A}

lemma sup (hx : b.BoundaryRep X) (hz : b.BoundaryRep Z) : b.BoundaryRep (fun w => X w ⊔ Z w) := by
  simpa [residue_row] using (hx.prod hz).residue (.row (.id A))

lemma inf (hx : b.BoundaryRep X) (hz : b.BoundaryRep Z) : b.BoundaryRep (fun w => X w ⊓ Z w) := by
  simpa [residue_col] using (hx.prod hz).residue (.col (.id A))

end BoundaryRep

namespace Centers

lemma prod (hx : b.Centers X X₀) (hy : b.Centers Y Y₀) :
    b.Centers (fun w => prod (X w) (Y w)) (prod X₀ Y₀) := by
  obtain ⟨Z,h⟩ := hx.rim.prod hy.rim
  have e : ValuedLattice.prod X₀ Y₀ = Z := by
    apply le_antisymm
    · rw [prod_le]
      exact ⟨hx.arr h (fun _ => arr_inl ..),hy.arr h (fun _ => arr_inr ..)⟩
    · rw [le_prod]
      exact ⟨h.arr hx (fun _ => arr_fst ..),h.arr hy (fun _ => arr_snd ..)⟩
  exact e.symm ▸ h

lemma push (hx : b.Centers X X₀) (f : Hom A B)
    (cost : ∀ w, size (push f (X w)) - size (X w) = size (push f X₀) - size X₀) :
    b.Centers (fun w => push f (X w)) (push f X₀) := by
  obtain ⟨Y,h⟩ := hx.rim.push f
  have e : ValuedLattice.push f X₀ = Y := by
    apply eq_of_ht_le
    · rw [push_le]
      exact hx.arr h (fun _ => (push_le ..).mp le_rfl)
    · exact (sub_left_inj.mp (h.size_diff hx cost)).le
  exact e.symm ▸ h

lemma pull (hx : b.Centers X X₀) (f : Hom B A)
    (cost : ∀ w, size (pull f (X w)) - size (X w) = size (pull f X₀) - size X₀) :
    b.Centers (fun w => pull f (X w)) (pull f X₀) := by
  obtain ⟨Y,h⟩ := hx.rim.pull f
  have e : Y = ValuedLattice.pull f X₀ := by
    apply eq_of_ht_le
    · rw [le_pull]
      exact h.arr hx (fun _ => (le_pull ..).mp le_rfl)
    · exact (sub_left_inj.mp (h.size_diff hx cost)).ge
  exact e ▸ h

variable {Z : CircleFactor → b.Obj A} {Z₀ : b.Obj A}

lemma sup (hx : b.Centers X X₀) (hz : b.Centers Z Z₀)
    (cost : ∀ w, size (X w ⊔ Z w) = size (X₀ ⊔ Z₀)) :
    b.Centers (fun w => X w ⊔ Z w) (X₀ ⊔ Z₀) := by
  obtain ⟨Y,h⟩ := hx.rim.sup hz.rim
  have e : X₀ ⊔ Z₀ = Y :=
    eq_of_ht_le (sup_le (hx.le h (fun _ => le_sup_left)) (hz.le h (fun _ => le_sup_right))) (h.size_eq cost).le
  exact e.symm ▸ h

lemma inf (hx : b.Centers X X₀) (hz : b.Centers Z Z₀)
    (cost : ∀ w, size (X w ⊓ Z w) = size (X₀ ⊓ Z₀)) :
    b.Centers (fun w => X w ⊓ Z w) (X₀ ⊓ Z₀) := by
  obtain ⟨Y,h⟩ := hx.rim.inf hz.rim
  have e : Y = X₀ ⊓ Z₀ :=
    eq_of_ht_le (le_inf (h.le hx (fun _ => inf_le_left)) (h.le hz (fun _ => inf_le_right))) (h.size_eq cost).ge
  exact e ▸ h

end Centers
end RegisterModel

end OAI.AlgebraicGeometry.ZilberPink.Grid
