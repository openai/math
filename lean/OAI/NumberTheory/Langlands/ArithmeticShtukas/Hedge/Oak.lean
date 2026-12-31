module

public import OAI.ArithmeticGeometry.Langlands.Aviary.AviaryMirror
public import OAI.NumberTheory.Langlands.LowFlip

/-!
# Turning the tail tensor on window categories

A mirror between two tail models, with an *arbitrary* two-product
installation on one, induces a structure-preserving equivalence
from that model's opposite to the other: preserves the tail tensor,
unit windows, and the given reversal square on all widths, with
reduction of wires as tensor functors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open CategoryTheory.Langlands
open scoped Ac
open ArithmeticGeometry.Langlands.Aviary Nightfall Mor

variable {C D B : Ac}
variable [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
variable [Abel D] [TauDepth D] [Measured D] [LocalCore D] [SemTensor D] [TailTensor D]
variable [Tensor B]

namespace Reforest

def gauge (H : Embeds C) {p q : Choice C} (l : Link p q) :
    @STFun C C q.star.alt p.star.alt := by
  refine @STFun.mk C C q.star.alt p.star.alt (AF.id C) l.α l.natural ?_
    (fun X Y => (l.braid H X Y).symm)
  intro X Y Z
  change p.map (l.α X Y).hom (aid Z) ≫ₐ (l.α (q.obj X Y) Z).hom ≫ₐ (q.assoc X Y Z).hom =
    (p.assoc X Y Z).hom ≫ₐ p.map (aid X) (l.α Y Z).hom ≫ₐ (l.α X _).hom
  rw [← seq_assoc, l.natural, l.natural]
  apply (p.assoc X Y Z).inv_isIso.cancel_left.mp
  change _ ≫ₐ l.liftL X Y Z ≫ₐ _ = _
  rw [← seq_assoc, l.assoc H, seq_assoc, IsoA.inv_hom, seq_aid, ← seq_assoc,
    IsoA.inv_hom, aid_seq]
  rfl

end Reforest

/-- Equivalence of window categories as *tail* models (on lengths see separately). -/
structure Oak (C D : Ac)
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Abel D] [TauDepth D] [Measured D] [LocalCore D] [SemTensor D] [TailTensor D]
    extends STFun C D where
  equiv : toAF.IsEquiv
  depth (a : ℝ) (X : C) : map (tau a X) = tau a _
  unit (d : ℝ) : IsoA (obj (win d (winUnit C))) (win d (winUnit D))
  down_unit {d e : ℝ} (h : d ≤ e) :
    map (down _ h) ≫ₐ (unit d).hom = (unit e).hom ≫ₐ down _ h
  tail (d : ℝ) (X : C) :
    map (winTail d X) ≫ₐ (mul _ _).inv ≫ₐ obj X ◁ₐ (unit d).hom = winTail d (obj X)

instance : CoeFun (Oak C D) (fun _ => C → D) := ⟨fun R => R.obj⟩

variable {F : TFun B (FB C)} {G : TFun B.op (FB D)} {r : AF C D.op} (s : Mirror F G r)

structure Oak.Bark (R : Oak C D) (F : TFun B (FB C)) (G : TFun B (FB D)) where
  via (d : ℝ) (A : B) : IsoA (R (red F d A)) (red G d A)
  nat (d : ℝ) {A A'} (f : Mor A A') :
    R.map ((red F d).map f) ≫ₐ (via d A').hom =
      (via d A).hom ≫ₐ (red G d).map f
  drop {d e : ℝ} (h : d ≤ e) (A : B) :
    R.map (down (F A) h) ≫ₐ (via d A).hom =
      (via e A).hom ≫ₐ down (G A) h
  tensor (d : ℝ) (A A' : B) :
    R.map ((red F d).mul A A').hom ≫ₐ (via d (A ⊗ₒ A')).hom =
      (R.mul _ _).inv ≫ₐ (via d A).hom ⊗ₐ (via d A').hom ≫ₐ
        ((red G d).mul A A').hom
  unit (d : ℝ) :
    R.map (one F d).hom ≫ₐ (via d _).hom = (R.unit d).hom ≫ₐ (one G d).hom

namespace Oak
variable (R : Oak C D)

theorem killed (X : C) (d : ℝ) :
    Depths.Killed d (R X) ↔ Depths.Killed d X := by
  rw [killed_iff_tau, killed_iff_tau, ← R.depth, ← R.map_zero]
  exact ⟨fun h => R.equiv.faithful h, fun h => by rw [h]⟩

theorem profile (ℓ : Length C ℝ) (m : Length D ℝ)
    (h : ∀ X, m (R X) = ℓ X) (X : C) (a : ℝ) :
    m.profile (R X) a = ℓ.profile X a := by
  have hl (t) : m.h (R X) t = ℓ.h X t := by
    unfold Length.h Depths.T
    rw [← h, ← tau_range, ← tau_range, ← R.depth,
      ← R.equiv.exact.sub_range]
    exact m.iso (R.equiv.exact.rightExact.quotComp_isIso _).iso
  simp only [Length.profile, hl]

private theorem up_of_down (f : FB C) (g : FB D) {d e} (h : d ≤ e)
    (i : Mor (R (win d f)) (win d g)) (j : Mor (R (win e f)) (win e g))
    (drop : R.map (down f h) ≫ₐ i = j ≫ₐ down g h) :
    R.map (up f h) ≫ₐ j = i ≫ₐ up g h := by
  apply (R.equiv.exact.rightExact.map_epic (epic_down f h)).cancel.mp
  rw [← seq_assoc, ← R.map_seq, down_up, R.depth, tau_nat,
    ← seq_assoc _ i, drop, seq_assoc, down_up]

theorem up_unit {d e} (h : d ≤ e) :
    R.map (up _ h) ≫ₐ (R.unit e).hom = (R.unit d).hom ≫ₐ up _ h :=
  up_of_down _ _ _ h _ _ (R.down_unit h)

theorem Bark.lift {R : Oak C D} {G : TFun B (FB D)}
    (b : R.Bark F G) {d e} (h : d ≤ e) (A : B) :
    R.map (up (F A) h) ≫ₐ (b.via e A).hom = (b.via d A).hom ≫ₐ up (G A) h :=
  up_of_down _ _ _ h _ _ (b.drop h A)

end Oak

namespace Reforest

def bracket (H : Embeds C) {p : Choice C} (l : Link (matched s) p) :
    @STFun C D.op p.star.alt _ :=
  @STFun.seq C C D.op p.star.alt (matched s).star.alt _ (gauge H l) s.basis.supply

variable [Abel C.op] [StarTensor C] [WindowTensor C]
open scoped WindowOp

abbrev here : Choice C := ⟨inferInstance, inferInstance⟩

def turn (H : Embeds C) (l : Link (matched s) here) :
    STFun C.op D := @STFun.op C D.op here.star.alt _ (bracket s H l)

omit [Abel C.op] in
theorem mate (l : Link (matched s) here) (d : ℝ) (X : C) :
    ((aid (r X) ⊗ₐ (s.moon.iso d).hom ≫ₐ
      (s.basis.mul _ _).hom ≫ₐ r.map (l.α X _).hom) ≫ₐ r.map (winPref d X)) =
        (winTail d _).op := by
  have hl : (l.α X _).hom ≫ₐ winPref d X = s.pref s.moon d X :=
    (l.pref d X).trans (s.glow_pref s.moon d X)
  rw [seq_assoc, seq_assoc, ← r.map_seq, hl, ← seq_assoc]
  exact (s.rel_pref_ident s.moon d X).trans (seq_aid _)

def wheel (H : Embeds C) (l : Link (matched s) here) : Oak C.op D where
  toSTFun := turn s H l
  equiv :=
    { full := by intro X Y; exact s.full (X := Y.unop) (Y := X.unop)
      faithful := by intro X Y; exact s.faithful (X := Y.unop) (Y := X.unop)
      essSurj := fun Y =>
        let ⟨X, ⟨i⟩⟩ := s.essSurj Y.op; ⟨X.op, ⟨i.unop.symm⟩⟩ }
  depth a X := s.tau_rel X.unop a
  unit d := (s.moon.iso d).unop
  down_unit h := s.moon.lift h
  tail d X := mate s l d X.unop

def Ready (l : Link (matched s) here) : Prop :=
  ∀ (d : ℝ) (A A' : B), winComp d (red F d A) (red F d A') =
    ((red F d).mul A A').hom ≫ₐ (δ s d A A').hom ≫ₐ (l.α _ _).hom

private theorem align {D : Ac} {X Y Z T U : D}
    (f : Mor X Y) (g : Mor Y Z) (k : Mor Z T) (l : Mor T U) :
    (f ≫ₐ g ≫ₐ k) ≫ₐ l = (f ≫ₐ g) ≫ₐ k ≫ₐ l := by simp only [seq_assoc]

theorem mult (l : Link (matched s) here) (hl : Ready s l) (d : ℝ) (A A' : B) :
    (s.iso d (A ⊗ₒ A')).hom ≫ₐ r.map (((red (Low.flip F) d).mul A.op A'.op).hom).unop =
      ((((red G d).mul A.op A'.op).hom.op ≫ₐ
       ((s.iso d A).hom ⊗ₐ (s.iso d A').hom)) ≫ₐ
         (s.basis.mul _ _).hom ≫ₐ r.map (l.α _ _).hom) := by
  change _ ≫ₐ r.map (((red F d).mul A A').inv ≫ₐ winComp d (red F d A) (red F d A')) = _
  rw [hl, IsoA.inv_hom_seq, r.map_seq, ← seq_assoc]
  have h : (s.iso d _).hom ≫ₐ r.map (δ s d A A').hom =
      ((red G d).mul A.op A'.op).hom.op ≫ₐ
      (s.iso d A).hom ⊗ₐ (s.iso d A').hom ≫ₐ (s.basis.mul _ _).hom :=
    s.rel_delta d A A'
  rw [h]
  exact align (D := D.op) _ _ _ _

def branch (H : Embeds C) (l : Link (matched s) here) (hl : Ready s l) :
    (wheel s H l).Bark (Low.flip F) G where
  via d A := (s.iso d A.unop).unop
  nat d _ _ f := s.nat d f.unop
  drop h A := s.lift h A.unop
  tensor d A A' := mult s l hl d A.unop A'.unop
  unit d := by
    change (s.iso d _).hom ≫ₐ r.map ((one F d).inv ≫ₐ aid _) = _
    rw [seq_aid]
    exact s.rel_unit d

/-- Full comparison functor on tail windows, based on `r`. -/
@[implicit_reducible] def wood : Oak C.op D :=
  wheel s (calibrated s here).1 (calibrated s here).2.choose

/-- Reduction square over the comparison. -/
@[implicit_reducible] def woodBark : (wood s).Bark (Low.flip F) G :=
  branch s _ _ (calibrated s here).2.choose_spec

end Reforest

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
