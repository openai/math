module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Panel
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Probe coherence

Twins for reassociation, swap, unitors and shuffles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac
open Filter

variable {C : Ac.{0}} [Tensor C]

namespace Jack

variable {d : Pole} {X X' X'' Y Y' Y'' A A' A'' B B' U U' V V' : C}

local macro "jack_eq" : tactic =>
  `(tactic| (dsimp only [one,pair,prepend,attach,Pole.other,Pole.join,Pole.tack,
      Pole.map,tInterchange]; strings))

private lemma assoc (x : Jack d X Y A) (y : Jack d X' Y' A') (z : Jack d X'' Y'' A'') :
    Tie (tAssoc ..).hom (tAssoc ..).hom (tAssoc ..).hom
      ((x.pair y).pair z) (x.pair (y.pair z)) := by
  unfold Tie
  cases d <;> jack_eq

private lemma braid (x : Jack d X Y A) (y : Jack d X' Y' A') :
    Tie (tBraid ..).hom (tBraid ..).hom (tBraid ..).hom (x.pair y) (y.pair x) := by
  unfold Tie
  cases d <;> jack_eq

private lemma lunit (x : Jack d X Y A) :
    Tie (tLUnit _).hom (tLUnit _).hom (tLUnit _).hom ((one d).pair x) x := by
  unfold Tie
  cases d <;> jack_eq

private lemma runit (x : Jack d X Y A) :
    Tie (tRUnit _).hom (tRUnit _).hom (tRUnit _).hom (x.pair (one d)) x := by
  unfold Tie
  cases d <;> jack_eq

private lemma attach_one :
    attach (aid (tUnit C)) (one _) (one _) = aid _ := by jack_eq

private lemma attach_pair (f : Mor A B) (g : Mor A' B')
    (x : Jack .send X Y A) (x' : Jack .send X' Y' A')
    (y : Jack .take U V B) (y' : Jack .take U' V' B') :
    attach (f ⊗ₐ g) (x.pair x') (y.pair y') ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ attach f x y ⊗ₐ attach g x' y' := by jack_eq

private lemma attach_prepend (f : Mor A B) (a : Mor X' Y') (b : Mor U' V')
    (x : Jack .send X Y A) (y : Jack .take U V B) :
    (a ⊗ₐ b) ⊗ₐ attach f x y ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ attach f (x.prepend a) (y.prepend b) := by jack_eq

private lemma prepend_one (x : Jack d X Y A) :
    Tie (aid A) (tLUnit _).hom (tLUnit _).hom (x.prepend (aid (tUnit C))) x := by
  unfold Tie
  cases d <;> jack_eq

private lemma prepend_pair (x : Jack d X Y A) (y : Jack d X' Y' A')
    (a : Mor U V) (b : Mor U' V') :
    Tie (aid _) (tInterchange ..).hom (tInterchange ..).hom
      ((x.pair y).prepend (a ⊗ₐ b)) ((x.prepend a).pair (y.prepend b)) := by
  unfold Tie
  cases d <;> jack_eq

private lemma attach_prepend_left (f : Mor A B) (a : Mor X' Y')
    (x : Jack .send X Y A) (y : Jack .take U V B) :
    a ⊗ₐ attach f x y ≫ₐ (tAssoc ..).inv =
      (tAssoc ..).inv ≫ₐ attach f (x.prepend a) y := by jack_eq

end Jack

variable {I H : Type} [QLinear C] [Zero H] {w : World I C H} {L : Label I}

/-- The link for tensor interchange. -/
def Link.interchange {P Q R S} (p : w.Valid P) (q : w.Valid Q)
    (r : w.Valid R) (s : w.Valid S) :
    Link w ((P.pair Q).pair (R.pair S)) ((P.pair R).pair (Q.pair S)) :=
  (assoc p q (r.pair s)).trans <|
  ((refl p).tensor <| (assoc q r s).symm.trans <|
    ((braid q r).tensor (refl s)).trans (assoc r q s)).trans <|
  (assoc p r (q.pair s)).symm

namespace Probe

variable {d : Pole} {A B D A' B' : I → C}

section
variable {x : Probe H d L A} {y : Probe H d L B} {z : Probe H d L D}

lemma twin_assoc (a : x.Legal w.t w.k) (b : y.Legal w.t w.k) (c : z.Legal w.t w.k) :
    ((x.pair y).pair z).Twin w (fun _ => (tAssoc ..).hom) (x.pair (y.pair z)) :=
  ⟨add_assoc ..,.assoc a.src b.src c.src,.assoc a.tgt b.tgt c.tgt,
    .of_forall fun _ _ => Jack.assoc ..⟩

lemma twin_braid (a : x.Legal w.t w.k) (b : y.Legal w.t w.k) :
    (x.pair y).Twin w (fun _ => (tBraid ..).hom) (y.pair x) :=
  ⟨add_comm ..,.braid a.src b.src,.braid a.tgt b.tgt,
    .of_forall fun _ _ => Jack.braid ..⟩

lemma twin_lunit (a : x.Legal w.t w.k) :
    (pair .one x).Twin w (fun _ => (tLUnit _).hom) x :=
  ⟨zero_add _,.lunit a.src,.lunit a.tgt,.of_forall fun _ _ => Jack.lunit _⟩

lemma twin_runit (a : x.Legal w.t w.k) :
    (x.pair .one).Twin w (fun _ => (tRUnit _).hom) x :=
  ⟨add_zero _,.runit a.src,.runit a.tgt,.of_forall fun _ _ => Jack.runit _⟩

lemma same_prepend_one (a : x.Legal w.t w.k) :
    (x.prepend .one).Same w x :=
  ⟨zero_add _,.lunit a.src,.lunit a.tgt,.of_forall fun _ _ => Jack.prepend_one _⟩

lemma same_prepend_pair {o p : Offer C H L}
    (a : x.Legal w.t w.k) (b : y.Legal w.t w.k)
    (u : o.Legal w.t w.k) (v : p.Legal w.t w.k) :
    ((x.pair y).prepend (o.pair p)).Same w ((x.prepend o).pair (y.prepend p)) :=
  ⟨add_add_add_comm ..,.interchange u.src v.src a.src b.src,.interchange u.tgt v.tgt a.tgt b.tgt,
    .of_forall fun _ _ => Jack.prepend_pair ..⟩

end

lemma attach_one (w : World I C H) (L : Label I) :
    (attach (L := L) (fun _ _ => aid (tUnit C)) .one .one).Twin w .one := by
  have h : w.Valid .one := Rack.valid_one ..
  refine ⟨zero_add _,.lunit h,.lunit h,.of_forall fun _ _ => ?_⟩
  change Jack.attach (aid _) (Jack.one _) (Jack.one _) ≫ₐ _ = _ ≫ₐ aid _
  rw [Jack.attach_one,Mor.aid_seq,Mor.seq_aid]

variable {x : Probe H .send L A} {y : Probe H .take L B}

lemma attach_pair {x' : Probe H .send L A'} {y' : Probe H .take L B'}
    (f : Payload L A B) (g : Payload L A' B')
    (a : x.Legal w.t w.k) (b : y.Legal w.t w.k)
    (c : x'.Legal w.t w.k) (d : y'.Legal w.t w.k) :
    (attach (fun i l => f i l ⊗ₐ g i l) (x.pair x') (y.pair y')).Twin w
      ((attach f x y).pair (attach g x' y')) :=
  ⟨add_add_add_comm ..,.interchange a.src c.src b.src d.src,.interchange a.tgt c.tgt b.tgt d.tgt,
    .of_forall fun _ _ => Jack.attach_pair ..⟩

lemma attach_prepend {o p : Offer C H L}
    (f : Payload L A B)
    (a : x.Legal w.t w.k) (b : y.Legal w.t w.k)
    (u : o.Legal w.t w.k) (v : p.Legal w.t w.k) :
    ((o.pair p).pair (attach f x y)).Twin w (attach f (x.prepend o) (y.prepend p)) :=
  ⟨add_add_add_comm ..,.interchange u.src v.src a.src b.src,.interchange u.tgt v.tgt a.tgt b.tgt,
    .of_forall fun _ _ => Jack.attach_prepend ..⟩

lemma attach_prepend_left {o : Offer C H L}
    (f : Payload L A B)
    (a : x.Legal w.t w.k) (b : y.Legal w.t w.k) (u : o.Legal w.t w.k) :
    (o.pair (attach f x y)).Twin w (attach f (x.prepend o) y) :=
  ⟨(add_assoc ..).symm,(Link.assoc u.src a.src b.src).symm,(Link.assoc u.tgt a.tgt b.tgt).symm,
    .of_forall fun _ _ => Jack.attach_prepend_left ..⟩

end Probe

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
