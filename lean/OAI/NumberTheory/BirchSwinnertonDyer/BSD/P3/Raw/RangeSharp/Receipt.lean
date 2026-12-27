module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Hue

/-!
# Local tests

Route to the raw principal sector through a common scheme.
The tests are epic even on bounded input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

open P4

variable {C : Context} {S : Finset Nat.Primes} {n : Node}
  (D : Sheet C) {J : Finset ℝ} {m : Canvas J} (X : Station n)
  (w : Fits m (.glob S) C.model.axes)
  (z : Fits m n C.model.axes) (v : SPlace ℚ S) (h : n ≤ .laur v.val)

abbrev bead := X.transport.split (D.venue n) z.sun

abbrev into (h : n ≤ .laur v.val) :
    (X.system D).obj z.sun ⟶ (D.Y w.sun).obj X.A :=
  (bead D X z).ι ≫
    (move (a:=z.sun) (b:=Wheel.up w.sun (Node.toLaur S v.val)) (le_refl D) h le_rfl).app X.A ≫
      (D.quot w.sun v).app X.A

lemma LocalTest {Q} {q : (D.Y w.sun).obj X.A ⟶ Q}
    (plain : Plain X m)
    (test : ∀ s, (moveY (le_refl D) (w.le s)).app X.A ≫ q = 0) :
    Test z (X.system D) (into D X w z v h ≫ q) := by
  rw [into,Category.assoc]
  refine plain.test (D.venue n) ?_
  intro s
  change (D.systemV n X.A).map _ ≫ _ = _
  rw [D.systemV_map]
  change (move (a:=z.moon s) (b:=z.sun) (le_refl D) le_rfl (z.le s)).app X.A ≫
    ((move (a:=z.sun) (b:=Wheel.up w.sun (Node.toLaur S v.val))
      (le_refl D) h le_rfl).app X.A ≫ (D.quot w.sun v).app X.A) ≫ q = 0
  rw [← Category.assoc,← NatTrans.comp_app,← NatTrans.comp_app,move_move_assoc,
    ← move_move_assoc (a:=z.moon s) (b:=Wheel.up (w.moon s) (Node.toLaur S v.val))
      (c:=Wheel.up w.sun (Node.toLaur S v.val)) (le_refl D) h le_rfl (le_refl D) le_rfl (w.le s),
    ← quot_moveY,NatTrans.comp_app,NatTrans.comp_app (D.quot _ _),Category.assoc,Category.assoc ((D.quot _ _).app _),
    test,comp_zero,comp_zero]

theorem receipt (X : Station (.laur v.val)) (z : Fits m (.laur v.val) C.model.axes)
    [Nontrivial X.A.obj] {v'} (wind : Windfall D w v') (hf : Plain X m) (R : ℝ) :
    ∃ Q, ∃ q : (D.Y w.sun).obj X.A ⟶ Q,
      elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧ Reads D w.sun X.A q ∧
      Test z (X.system D) (into D X w z v le_rfl ≫ q) ∧
      ∃ k, Epi (((BeamBand D w.sun X.A v).jetι k ≫ (bead D X z).π) ≫
        into D X w z v le_rfl ≫ q) := by
  obtain ⟨Q,q,e,read,-,fin,len,test⟩ := wind.probe D X.A R
  refine ⟨Q,q,fin,len,read,LocalTest D X w z v le_rfl hf test,?_⟩
  obtain ⟨U,s⟩ := signal X z.sun.val.root
  have eye := s.eye (a:=z.sun) (fun x hx => (hf _ x hx).hit z.sun.val.root_mem) D
  obtain ⟨k,hk⟩ := grip_zone D w.sun X.A e read v s.exists_mem
  refine ⟨k,?_⟩
  rw [into,move_refl,NatTrans.id_app,Category.id_comp,Category.assoc,
    Category.assoc (IdemSplit.ι _), IdemSplit.π_ι_assoc,eye]
  exact hk

theorem stampDisc {p} (hp : p ∈ S)
    (X : Station (.disc p)) (z : Fits m (.disc p) C.model.axes)
    (full : X.seat.full) [Nontrivial X.A.obj]
    (wind : Windfall D w (SPlace.rat p hp)) (hf : Plain X m) (R : ℝ) :
    ∃ Q, ∃ q : (D.Y w.sun).obj X.A ⟶ Q,
      elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧ Reads D w.sun X.A q ∧
      Test z (X.system D) (into D X w z (SPlace.rat p hp) (.incl p) ≫ q) ∧
      Epi ((bead D X z).π ≫ into D X w z (SPlace.rat p hp) (.incl p) ≫ q) := by
  obtain ⟨Q,q,-,read,g,fin,len,test⟩ := wind.probe D X.A R
  refine ⟨Q,q,fin,len,read,LocalTest D X w z _ _ hf test,?_⟩
  rw [into,Category.assoc,IdemSplit.π_ι_assoc,X.transport.projector_full _ _ full,
    Category.id_comp,Category.assoc,move_up,Sheet.jump_app,Node.jump_incl]
  exact g

def Rich {A B : Type*} [Category* A] [Abelian A] [LengthInf A]
    [Category* B] [Abelian B] (F : A ⥤ B) {L : Set ℝ} (u : Fits m n L)
    (Y : n.Site L ⥤ B) : Prop :=
  ∀ R : ℝ, ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
    ∃ q : Y.obj u.sun ⟶ F.obj Q, Test u Y q ∧ Epi q

lemma rich_laur (X : Station (.laur v.val)) (z : Fits m (.laur v.val) C.model.axes)
    [Nontrivial X.A.obj] {v'} (wind : Windfall D w v') (hf : Plain X m) :
    Rich (𝟭 (Curr C)) z (X.system D) := by
  intro R
  obtain ⟨Q,q,fin,len,-,test,k,e⟩ := receipt D w v X z wind hf R
  exact ⟨Q,fin,len,_,test,@epi_of_epi _ _ _ _ _ _ _ e⟩

lemma rich_disc {p} (hp : p ∈ S)
    (X : Station (.disc p)) (z : Fits m (.disc p) C.model.axes)
    (full : X.seat.full) [Nontrivial X.A.obj]
    (wind : Windfall D w (SPlace.rat p hp)) (hf : Plain X m) :
    Rich (𝟭 (Curr C)) z (X.system D) := by
  intro R
  obtain ⟨Q,q,fin,len,-,test,e⟩ := stampDisc D w hp X z full wind hf R
  exact ⟨Q,fin,len,_,test,@epi_of_epi _ _ _ _ _ _ _ e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
