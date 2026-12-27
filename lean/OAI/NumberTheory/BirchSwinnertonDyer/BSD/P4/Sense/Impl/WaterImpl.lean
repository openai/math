module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Water
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Passage

/-! # Transport on slices by the scalar walk matrix -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory LegTwist

variable {I : Type} {p : Nat.Primes} {A : Primary} {x y : I}
variable {cx cy : ℝ} {E : Cut Seam} {P : Pole}
variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] (S : Sense R p I)
variable {ps : List (Cut (SBase p I))}

private lemma switch {C : Type*} [Category* C] {A B A' B' X Y : C}
    (s : A ≅ A') (t : B ≅ B')
    {a : A' ⟶ X} {b : X ⟶ Y} {c : Y ⟶ B'} {m : A ⟶ B}
    {i : A' ⟶ A} {j : B' ⟶ B} (hi : i = s.inv) (hj : j = t.inv)
    (h : a ≫ b ≫ c ≫ j = i ≫ m) : s.hom ≫ a ≫ b ≫ c = m ≫ t.hom := by
  subst i j
  rw [← cancel_mono t.inv]
  simp only [Category.assoc,h,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id]


section
variable {S} {r : Crossing I} {d : Cut (SBase p I)}
variable {f : S.Crew r none E d}

private lemma lagoon_walk (w : r.Paid E d) (c : S.Channel r.x r.y E ps) (hf : Pilots f)
    (i k) {s t} (st : s + d.val ≤ t) :
    (S.lagoonAt ps s).hom ≫
      ((c.whiteX none).ι k).app (atLeg 0 s) ≫
      (f.onSlot c.boards).app _ _ (atLeg_paid 0 st) ≫
      ((c.whiteY none).π i).app (atLeg 0 t) =
    (S.route r E ps d i k).app _ _ st ≫ (S.lagoonAt ps t).hom := by
  have h := hf.entry (bg := none) (s := s) (t := t) (u := t) (v := s) w c
    (S.lagoonSpy r.both) i k st (add_zero _).le (add_zero _).le st
  exact switch _ _ (S.lagoonSpy_watch c.harbor s) (S.lagoonSpy_watch c.harbor t) h
end

lemma walk_tran
    (ne : x ≠ y) (hf : Forward E.val cx cy) (hp : Pays A E.val true P)
    (hk : S.Killed (shallow ps) (edgeCut x y E))
    (mx : S.Moored (shallow ps) x) (my : S.Moored (shallow ps) y)
    (i k) {t t' : SBase p I}
    (paid : plain t + STw.ofTT p (WAtom.tran A x y cx cy E true P).cost ≤ plain t') :
    (S.lagoonAt ps t).hom ≫
      ((S.white (.ins (.plus A) y cy) none (by simp) my).ι k).app (plain t) ≫
      ((WAtom.tran A x y cx cy E true P).eval S (shallow ps)).app _ _ paid ≫
      ((S.white (.ins (.plus A) x cx) none (by simp) mx).π i).app (plain t') =
    (S.walk x y E ps (A.job p .toX cx cy) (SBase.ordPin p x ⟨P,hp.nonneg⟩) i k).app t t'
      ((paid_plain ..).mp paid) ≫ (S.lagoonAt ps t').hom := by
  let q : Passage I := ⟨A,x,y,cx,cy,E,P,ne,hf,hp⟩
  have c : S.Channel q.cross.x q.cross.y q.E ps := ⟨mx,my,hk⟩
  have st : t + (q.fee p).val ≤ t' := (paid_plain ..).mp paid
  have h := lagoon_walk (q.walkable p) c (q.pilots none S) i k st
  rw [q.crew_onSlot, Sat.relax_app] at h
  rw [Channel.whiteX, Channel.whiteY, S.canvas_eq, S.canvas_eq] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl
