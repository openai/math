module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Grade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof
open Flow (Packet Deck)

variable {D A B : Type} [AddCommGroup D] [AddCommGroup A] [AddCommGroup B]

lemma deck_discard {F : Flow} [F.Laws] (x : Deck F D) (f : D →+ A) (g : D →+ B)
    (z : Deck F (A × B)) (null : (x.map g).ent = 0) :
    ((x.map f).map (.inl ..) + z).ent ≤ (x.map (f.prod g) + z).ent := by
  let w : Deck F ((A × B) × B) := x.map ((f.prod g).prod g) + z.map (.inl ..)
  have h : w.ent ≤ (x.map (f.prod g) + z).ent := by
    apply w.ent_fst_snd.trans
    simp only [w,Deck.add_map,Deck.map_map]
    change (x.map (f.prod g) + z.map (.id _)).ent + (x.map g + z.map 0).ent ≤ _
    simp [null]
  let c : (A × B) × B →+ A × B := AddMonoidHom.fst .. -
    (AddMonoidHom.inr ..).comp (.snd ..)
  apply le_trans _ h
  have l := Deck.ent_map_le w c
  rw [show w.map c = _ from Deck.add_map ..,Deck.map_map,Deck.map_map] at l
  have e : c.comp ((f.prod g).prod g) = (AddMonoidHom.inl ..).comp f := by
    ext <;> simp [c]
  have e' : c.comp (.inl ..) = .id _ := by ext <;> simp [c]
  rwa [e,e',Deck.map_id,← Deck.map_map] at l

/-- Projected noise on A and on B are independent, the test trial is fixed.
Right leg A is tested on the kernel, left B on the original. -/
lemma deck_divide {F : Flow} [F.Laws] (x k : Deck F D) (f : D →+ A) (g : D →+ B)
    (a : Deck F A) (b : Deck F B) (full : x.Full) (ker : k ≤ x)
    (null : (k.map g).ent = 0) :
    (a + k.map f).ent + (b + x.map g).ent ≤
      (a.prod b + x.map (f.prod g)).ent + x.defect := by
  let h := f.prod g
  let z := b.map (.inr ..) + x.map h
  have eq : z.map (.snd ..) = b + x.map g := by
    simp only [z,Deck.add_map,Deck.map_map]
    exact congrArg (· + x.map g) (Deck.map_id b)
  rw [← eq]
  apply (Deck.ent_triangular ..).trans
  rw [Deck.add_map,add_comm (a.map _),add_assoc]
  apply (deck_discard k f g _ null).trans
  apply (Deck.ent_mono (add_le_add_left (Deck.map_mono h ker) _)).trans
  apply le_trans _ (full.ent_dpi x (a.prod b) h)
  apply le_of_eq
  congr 1
  rw [Deck.prod_eq]
  unfold z
  ac_rfl

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K}
variable {k : Kit C} {x : Packet k.flow D} {f : D →+ A} {g : D →+ B} {ε : ℝ}

variable {A' B' : Type} [AddCommGroup A'] [AddCommGroup B']

/-- Divide a test cost through grading, paying doubling defect.
Right tested on right packet, left term here still tested on projection
of original (left packet satisfies corresponding domination on repeats). -/
lemma Cut.divide (c : Cut x f g ε) (p : A →+ A') (q : B →+ B')
    (a : Deck k.flow A') (b : Deck k.flow B') :
    (a + (x.deck.map f).map p).ent + (b + c.right.deck.map q).ent ≤
      (b.prod a + x.deck.map ((q.comp g).prod (p.comp f))).ent + x.deck.defect := by
  rw [add_comm]
  have l := Deck.ent_mono (add_le_add_right (Deck.map_mono q c.right_le) b)
  apply (add_le_add_left l _).trans
  rw [Deck.map_map,Deck.map_map]
  refine deck_divide _ _ _ _ _ _ x.deck_full c.ker_le ?_
  apply le_antisymm _ (Deck.ent_nonneg _)
  rw [← Deck.map_map,← c.ker_null]
  exact Deck.ent_map_le ..
