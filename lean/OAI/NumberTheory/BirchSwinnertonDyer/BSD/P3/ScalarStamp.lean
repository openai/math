module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Issue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CrossPush

/-!
# Formal tags on scalar sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3

namespace Formal
open P4

theorem desk_exists (C : Context) : Nonempty (TagDesk C) := by
  exact ⟨Issue.make C⟩

def desk (C : Context) : TagDesk C :=
  Classical.choice (desk_exists C)

end Formal

namespace Raw
open P4 Stars SharedCat Common Formal

variable {C : Context} {D E : Sheet C}
variable {n n' : Node} {S : Finset Nat.Primes}
variable {M N P : FAb}

private lemma coeff_seq (D : Sheet C) (a) {f : M ⟶ N} {g : N ⟶ P}
    (h : IsSES f.hom g.hom) : Wide.WSES (D.coeff a f) (D.coeff a g) := by
  exact D.coeff_wses a h

namespace Sheet
variable (D)

/-- Formal tag for sections at a node. -/
abbrev tag (a : Wheel C n) (M : FAb) :
    FTag ((incl C).obj ((D.V a).obj M)) :=
  ((desk C).per (D.wide a.val M)).tag n.panel

/-- Formal tag for principal sections. -/
abbrev tagY (a : Wheel C (.glob S)) (M : FAb) :
    FTag ((incl C).obj ((D.Y a).obj M)) :=
  ((desk C).per (D.wide a.val M)).tag (.prin S)

lemma k_glob (a : Wheel C (.glob S)) (M) : IsZero (D.tag a M).k :=
  ((desk C).per _).mero_k S

lemma k_laur {v} (a : Wheel C (.laur v)) (M)
    {Z} (x : Z ⟶ (incl C).obj ((D.V a).obj M)) :
    (∃ f, f ≫ (D.tag a M).ka = x) ↔
      ∀ d, ∃ f, f ≫ (incl C).map (((D.wide a.val M).band v).jetι d) = x :=
  ((desk C).per _).laur_k v x

lemma ba_Y (a : Wheel C (.glob S)) (M) : IsIso (D.tagY a M).ba :=
  ((desk C).per _).prin_b S

lemma coeff_maps (a : Wheel C n) (f : M ⟶ N) :
    (D.tag a M).Maps (D.tag a N) ((incl C).map ((D.V a).map f)) :=
  (desk C).panel_maps (n.panel.ready (D.coeff_fits a.val f))

lemma coeffY_maps (a : Wheel C (.glob S)) (f : M ⟶ N) :
    (D.tagY a M).Maps (D.tagY a N) ((incl C).map ((D.Y a).map f)) :=
  (desk C).panel_maps ((Panel.prin S).ready (D.coeff_fits a.val f))

lemma coeff_ses_child (a : Wheel C n) {f : M ⟶ N} {g : N ⟶ P}
    (h : IsSES f.hom g.hom) (c : Child) :
    IsSES ((D.coeff_maps a f).child c) ((D.coeff_maps a g).child c) :=
  (desk C).ses n.panel (coeff_seq D a.val h) c

lemma coeffY_ses_child (a : Wheel C (.glob S)) {f : M ⟶ N} {g : N ⟶ P}
    (h : IsSES f.hom g.hom) (c : Child) :
    IsSES ((D.coeffY_maps a f).child c) ((D.coeffY_maps a g).child c) :=
  (desk C).ses (.prin S) (coeff_seq D a.val h) c

lemma quot_maps (a : Wheel C (.glob S)) (v : SPlace ℚ S) (M) :
    (D.tag (a.up (Node.toLaur S v.val)) M).Maps (D.tagY a M)
      ((incl C).map ((D.quot a v).app M)) :=
  (desk C).comp_maps (D.wide a.val M) v

end Sheet

lemma move_maps {a : Wheel C n} {b : Wheel C n'}
    (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val) (M) :
    (D.tag a M).Maps (E.tag b M) ((incl C).map ((move d e h).app M)) := by
  rw [move, NatTrans.comp_app, Functor.map_comp]
  exact ((desk C).jump_maps (D.wide a.val M) e).comp
    ((desk C).panel_maps ((Pass.ofWheel d h).nodeReady n' M))

lemma moveY_maps {a b : Wheel C (.glob S)}
    (d : D ≤ E) (h : a.val ≤ b.val) (M) :
    (D.tagY a M).Maps (E.tagY b M) ((incl C).map ((moveY d h).app M)) :=
  (desk C).panel_maps ((Pass.ofWheel d h).prinReady S M)

namespace Sheet
variable (D)

lemma principalSES_child (a : Wheel C (.glob S)) (M) (c : Child) :
    RowSES
      (fun v : SPlace ℚ S => (move_maps (a := a) (b := a.up (Node.toLaur S v.val))
        (le_refl D) (Node.toLaur S v.val) le_rfl M).child c)
      (fun v => (D.quot_maps a v M).child c) := by
  have e : (fun v : SPlace ℚ S => (move_maps (a := a) (b := a.up (Node.toLaur S v.val))
      (le_refl D) (Node.toLaur S v.val) le_rfl M).child c) =
      fun v : SPlace ℚ S => ((desk C).jump_maps (D.wide a.val M) (Node.toLaur S v.val)).child c := by
    funext v
    apply FTag.Maps.child_congr
    rw [move_up]; rfl
  rw [e]
  exact (desk C).principal (D.wide a.val M) S c

lemma res_maps {a b : Wheel C n} (u : a ⟶ b) (M) :
    (D.tag a M).Maps (D.tag b M) ((incl C).map ((D.systemV n M).map u)) := by
  rw [D.systemV_map]
  exact move_maps ..

lemma resY_maps {a b : Wheel C (.glob S)} (u : a ⟶ b) (M) :
    (D.tagY a M).Maps (D.tagY b M) ((incl C).map ((D.systemY S M).map u)) := by
  rw [D.systemY_map]
  exact moveY_maps ..

/-- Untwisted systems on all three children. -/
abbrev systemVC (n) (M : FAb) (c : Child) : Wheel C n ⥤ IP C where
  obj a := (D.tag a M).child c
  map u := (D.res_maps u M).child c
  map_id a := (D.res_maps (𝟙 a) M).relates.unique (.id _)
    ((D.systemV n M ⋙ incl C).map_id a) _
  map_comp u w := (D.res_maps (u ≫ w) M).relates.unique
    ((D.res_maps u M).relates.comp (D.res_maps w M).relates)
    ((D.systemV n M ⋙ incl C).map_comp u w) _

abbrev systemYC (S) (M : FAb) (c : Child) : Wheel C (.glob S) ⥤ IP C where
  obj a := (D.tagY a M).child c
  map u := (D.resY_maps u M).child c
  map_id a := (D.resY_maps (𝟙 a) M).relates.unique (.id _)
    ((D.systemY S M ⋙ incl C).map_id a) _
  map_comp u w := (D.resY_maps (u ≫ w) M).relates.unique
    ((D.resY_maps u M).relates.comp (D.resY_maps w M).relates)
    ((D.systemY S M ⋙ incl C).map_comp u w) _

end Sheet
end Raw
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
