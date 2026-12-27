module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Comatch


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 BSD.Bound

namespace P4.Divide

open QSlot Time
open scoped Cut

section
open Txn

variable {I J T U D E : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* D] [Abelian D] [Category* E] [Abelian E]
    {F : D ⥤ E} [F.PreservesMonomorphisms] {τ : TMap T U}
    {X Y Z : Sh I T D} {X' Y' Z' : Sh J U E}
    {s : Txn F τ X X'} {r : Txn F τ Y Y'} {t : Txn F τ Z Z'}
    {a c : T} {b d : U} {f : Sat X Y a} {f' : Sat X' Y' b}

lemma test_post {g : Sat Y Z c} {g' : Sat Y' Z' d}
    (fee : Fee τ τ a b) (i : r.Rel t g g') (j : s.Rel t (f.comp g) (f'.comp g'))
    (x y z : T) (l : x+a ≤ y) (k : y+c ≤ z)
    (m : Mono (g.Γ.app y z k)) :
    F.map (f.Γ.app x y l) ≫ (r.app y).hom =
      (s.app x).hom ≫ f'.Γ.app (τ x) (τ y) (fee l) := by
  refine test_sq (i.comm _ _ k) m ?_
  have e : x + (a+c) ≤ z := by rw [←add_assoc]; exact (add_le_add_left l _).trans k
  have h := j.comm _ _ e
  rw [Sat.Γ_comp,Sat.Γ_comp,Sat.comp_app _ _ l k, Sat.comp_app _ _ (fee l) (i.fee k)] at h
  exact h

lemma test_append {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (i : r.NatRel t g g') (j : s.Rel t (f.append g) (f'.append g'))
    (x y : T) (l : x+a ≤ y)
    (m : Mono ((Γmap g).app y)) :
    F.map (f.Γ.app x y l) ≫ (r.app y).hom =
      (s.app x).hom ≫ f'.Γ.app (τ x) (τ y) (j.fee l) :=
  test_sq (i.comm _) m (by
    simpa only [Sat.Γ_append,Sat.append_app] using j.comm _ _ l)

open QSlot
omit [LinearOrder I] in
lemma mono_inverse {g : Sat Y X c} (h : f.InvertedBy g)
    (reg : Reg X ⟨_,h.nonneg⟩) (x) :
    Mono (f.Γ.app x _ le_rfl) := by
  have k : x+a+c ≤ x+(a+c) := (add_assoc ..).le
  refine @mono_of_mono _ _ _ _ _ _ (g.Γ.app _ _ k) ?_
  rw [← Sat.comp_app _ _ le_rfl k (h:=le_rfl),← Sat.Γ_comp,h.left]
  exact mono_inc_Γ reg (le_add_of_nonneg_right h.nonneg) le_rfl

lemma rel_inverse {g : Sat Y X c} {g' : Sat Y' X' d}
    (j : s.Rel r f f') (fee : Fee τ τ c d)
    (h : f.InvertedBy g) (h' : f'.InvertedBy g')
    (reg : Reg X ⟨_,h.nonneg⟩) :
    r.Rel s g g' := by
  refine ⟨fee,fun x y l => test_post fee j ?_ x y _ l le_rfl (mono_inverse h reg y)⟩
  rw [h.right, h'.right]
  exact (Rel.id _).relax _ _ (fee.comp j.fee)

end

variable {C : Context} {W V : WX C} {s : W.Step V}
variable {w : W.α → Wrd W.I}

structure Coast.Meets (s : W.Step V) (c : Coast W) (d : Coast V) : Prop where
  x : s.e c.m.x = d.m.x
  y : s.e c.m.y = d.m.y
  q : c.q ∘ s.r = d.q
  mark : s.tm.cut c.markCut = d.markCut
  word : s.word c.w = d.w

lemma Beacon.reedge {a : W.α → ℝ} {p : Edge W.b.u}
    (h : Beacon a p) (s : W.Step V) :
    Beacon (a ∘ s.r) (reedge s p) :=
  let ⟨f,t,k,u⟩ := h
  ⟨fun i => f (s.r i),t ∘ s.r,(k.comp _).mono s.linLe.lin,fun i => u (s.r i)⟩

lemma Lane.sun_pure : White (Lane.sun W) := fun _ => Pole.isPin_H

namespace Coast
variable (c : Coast W)

lemma rooted : W.Rooted false c.rim [c.m.y] := c.voyage.rooted

section
variable {p : Edge W.b.u} (hp : Seam.Short W.b.u p.val.val)
include hp

lemma atSea_forest : W.Forest false (c.atSea p) :=
  (c.voyage.focus hp).forest

lemma clear (hw : W.Valid w) : Clean W w (c.atSea p) :=
  (c.voyage.focus hp).clean hw

lemma watches (hw : W.Valid w) : Watches ((sky W w).slot (c.atSea p)) c.m.y c.m.x :=
  (c.voyage.focus hp).watches hw
end

namespace Meets
variable {c} {d : Coast V} (e : Meets s c d)
include e

lemma wordX : s.word c.X = d.X := by
  funext i
  unfold WX.Step.word X Lane.X pack
  rw [WW.reaxis_mul,WW.reaxis_ins,e.x,←e.q,←e.word]
  rfl

lemma wordY : s.word c.Y = d.Y := by
  funext i
  unfold WX.Step.word Y Lane.Y pack
  rw [WW.reaxis_mul,WW.reaxis_ins,e.y,←e.word]
  rfl

lemma cuts : c.rim.map s.tm.cut = d.rim := congrArg (fun t => [t]) e.mark

end Meets

end Coast

namespace Coast.Meets

variable {c : Coast W} {d : Coast V} (e : Meets s c d)
    {p : Edge W.b.u} (hp : Beacon c.q p)
include e

lemma edge (p) : s.tm.cut (c.m.e p) = d.m.e (reedge s p) := by
  unfold Lane.e
  rw [WX.Step.tm_edgeCut,e.x,e.y]

lemma beam : s.tm.lin c.m.beam.val = d.m.beam.val := by
  have : s.tm.cut c.m.beam = d.m.beam := by
    unfold Lane.beam
    rw [WX.Step.tm_pinCut,e.y]
    rfl
  exact congrArg Subtype.val this

include hp

lemma beacon : Beacon d.q (reedge s p) := e.q ▸ hp.reedge s

abbrev shipOp (c : Coast W) (p) :=
  c.m.swing c.q 0 c.w p true (Lane.sun W)

omit e hp in
lemma shipWorks (c : Coast W) {p} (hp : Beacon c.q p) :
    W.station.Works (c.m.gate p) c.m.beam.val (shipOp c p) :=
  (c.m.ticket c.lin hp).works c.valid

lemma shipMatches :
    s.Matches [c.m.e p] [d.m.e (reedge s p)]
      (shipOp c p) (shipOp d (reedge s p)) := by
  refine .of_works (shipWorks c hp) (shipWorks d (e.beacon hp)) ?_ ?_
  · intro i
    unfold Lane.gate
    rw [← e.x,← e.y]
    rfl
  · intro i ℓ g _
    unfold shipOp Lane.swing
    rw [← e.word, ← e.x, ← e.y, ← e.q]
    rfl

end Coast.Meets

end P4.Divide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
