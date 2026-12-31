module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Cloth
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Voice

/-!
# Spinning fees

One-step transfer in any scene. The fee of a specified probe (bus
or fax) or duo feed in the given scene pays for a cost comparison:
a pair of chart inputs Q,R with small **generic** ideal gate cost
will have small scene physical gate cost.

The inputs must be tame and depend only on width; the gates needn't.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Probability.Langlands.Cov Grant port

lemma Fog.trip_lip {G : Geo finiteKit} {A B : Type}
    [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (d : Fog G) (e : A ≃ B) (x x' : Node G A) (y y' : Node G B) :
    d.trip e x' y' ≤ dist x x' + (d.trip e x y + dist y y') := by
  refine (d.triangle _ (sendBy e x) _).trans (add_le_add ?_
    ((d.triangle _ y _).trans (add_le_add le_rfl (d.le ..))))
  refine (d.le ..).trans_eq ((dist_push ..).trans (dist_comm ..))

abbrev Hue {C : Type} [Fintype C] [DecidableEq C] := Tame (I := C) (home.scale 0.81)

variable {κ : Type} {E : κ → Type} [∀ a, Finite (E a)] [∀ a, Nonempty (E a)]
    {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}
variable {I C : Type} [Finite I] [Fintype C] [DecidableEq C]
    {c : Cloth g E W} {L : Layout E I C} {Ω : Type} {p : Run Ω}
    {d w : Fogs g p} {b : Grant p}

/-- Transfers a gate fee. -/
def Spun (c : Cloth g E W) (L : Layout E I C) (w : Fogs g p) (b : Grant p)
    (m n : ∀ i, Equiv.Perm (Ribbon (W (p.k i)) C)) :=
  ∀ {Q R}, Hue Q → Hue R →
    (b.Pays fun i => dist (sendBy (n i) (c.ideal L (p.k i) (Q (p.k i))))
      (c.ideal L (p.k i) (R (p.k i)))) →
    b.Pays fun i => (w i).trip (m i) (c.weave L (p.k i) (Q (p.k i)))
      (c.weave L (p.k i) (R (p.k i)))

variable (H : c.Law) (s : Scene d w) (hb : tiny p ≤ b)
include H s hb

omit s in
private lemma via {m n : ∀ i, Equiv.Perm (Ribbon (W (p.k i)) C)}
    (f : ∀ {Q R}, Hue Q → Hue R →
      (b.Pays fun i => (d i).trip (n i) (c.ideal L (p.k i) (Q (p.k i)))
        (c.ideal L (p.k i) (R (p.k i)))) →
      b.Pays fun i => (w i).trip (m i) (c.made L (p.k i) (Q (p.k i)))
        (c.made L (p.k i) (R (p.k i)))) : Spun c L w b m n := by
  intro Q R q r h
  have g := f q r (h.pay (.of_forall fun _ => Fog.le ..))
  exact ((hb (H.paid L Q).pull).add (g.add (hb (H.paid L R).pull))).pay
    (.of_forall fun _ => Fog.trip_lip ..)

namespace Cloth.Law
variable {S T : Type}

lemma shell {l : S ↪ C} {r : T ↪ C} (hl : Apart L.loc l) (hr : Apart L.loc r)
    (a : Apart l r)
    (f : ∀ i, Ribbon (W (p.k i)) S → Ribbon (W (p.k i)) T) :
    Spun c L w b (fun i => stitch a (f i)) (fun i => stitch a (f i)) := by
  apply via H hb (d := d)
  intro Q R _ _ h
  apply (h.add ((hb tiny_dapple).times 2)).pay
  filter_upwards [H.floats L Q R s] with i t using t.shell hl hr a _

lemma core {l : S ↪ I} {r : T ↪ I} (a : Apart l r)
    (f : ∀ i, Ribbon (W (p.k i)) S → Ribbon (W (p.k i)) T)
    (v : ∀ i, Ribbon (W (p.k i)) S →+ Ribbon (W (p.k i)) T)
    (k : b.Pays fun i => (d i).shakes (c.stack L (p.k i)) ((stitch a (f i)).prodCongr
      (stitch a (v i)))) :
    Spun c L w b (fun i => stitch (apart_trans L.loc a) (f i))
      (fun i => stitch (apart_trans L.loc a) (v i)) := by
  apply via H hb (d := d)
  intro Q R _ _ h
  apply ((k.add h).add ((hb tiny_dapple).times 2)).pay
  filter_upwards [H.floats L Q R s] with i t using t.core a _ _

variable {α β : κ}

lemma internal {l : E α ↪ C} {r : E β ↪ C} (a : Apart l r)
    (hl : L.Has α l) (hr : L.Has β r)
    (f : ∀ i, Ribbon (W (p.k i)) (E α) → Ribbon (W (p.k i)) (E β))
    (v : ∀ i, Ribbon (W (p.k i)) (E α) →+ Ribbon (W (p.k i)) (E β))
    (k : b.Pays fun i => (d i).feed (c.note α (p.k i)) (c.note β (p.k i)) (duo (f i) (v i))) :
    Spun c L w b (fun i => stitch a (f i)) (fun i => stitch a (v i)) := by
  obtain ⟨l,ls,rfl⟩ := hl
  obtain ⟨r,rs,rfl⟩ := hr
  let l' : L.stack.Slot := ⟨_,ls⟩
  let r' : L.stack.Slot := ⟨_,rs⟩
  have ne : l' ≠ r' := by
    have a : Apart (l'.emb.trans L.loc) (r'.emb.trans L.loc) := a
    intro e
    rw [e] at a
    exact a Classical.ofNonempty _ rfl
  apply H.core s hb (Stack.Slot.apart ne) f v
  exact k.pay (.of_forall fun i => (d i).post_slot _ l' r' ne _ _ fun _ => rfl)

variable [Finite S]

lemma column {l : S ↪ C} {r : E α ↪ C} (a : Apart l r)
    (hl : Apart L.loc l) (hr : L.Has α r)
    (f v : ∀ i, Ribbon (W (p.k i)) S →+ Ribbon (W (p.k i)) (E α))
    (z : ∀ i, Node (g.G (p.k i)) (Ribbon (W (p.k i)) S))
    (z₁ : ∀ {Q}, Hue Q → b.Pays fun i =>
      (d i).feed (c.ideal L (p.k i) (Q (p.k i))) (z i) (see l))
    (z₂ : b.Pays fun i => (d i).feed (z i) (c.note α (p.k i)) (bus (f i) (v i))) :
    Spun c L w b (fun i => stitch a (f i)) (fun i => stitch a (v i)) := by
  obtain ⟨r,rs,rfl⟩ := hr
  let r' : L.stack.Slot := ⟨_,rs⟩
  apply via H hb (d := d)
  intro Q R q _ h
  obtain ⟨_,k,t⟩ := (H.raw L R).cap
  apply (((((z₁ q).add z₂).times 2).add h).add ((hb k.pull).times 4) |>.add
    ((hb tiny_dapple).times 2)).pay
  filter_upwards [H.floats L Q R s,p.tendsto.eventually H.heat,p.tendsto.eventually t]
    with i ff hu ht using ff.bus_cost hu ht hl r' (z i) (f i) (v i)

lemma row {l : S ↪ C} {r : E α ↪ C} (a : Apart r l)
    (hl : Apart L.loc l) (hr : L.Has α r)
    (f v : ∀ i, Ribbon (W (p.k i)) (E α) →+ Ribbon (W (p.k i)) S)
    (z : ∀ i, Node (g.G (p.k i)) (Ribbon (W (p.k i)) S))
    (z₁ : ∀ {Q}, Hue Q → b.Pays fun i =>
      (d i).feed (z i) (c.ideal L (p.k i) (Q (p.k i))) (ins l))
    (z₂ : b.Pays fun i => (d i).feed (c.note α (p.k i)) (z i) (fax (f i) (v i))) :
    Spun c L w b (fun i => stitch a (f i)) (fun i => stitch a (v i)) := by
  obtain ⟨r,rs,rfl⟩ := hr
  let r' : L.stack.Slot := ⟨_,rs⟩
  apply via H hb (d := d)
  intro Q R q _ h
  obtain ⟨_,k,t⟩ := (H.raw L R).cap
  apply ((((z₂.add (z₁ q)).times 2).add h).add ((hb k.pull).times 4) |>.add
    ((hb tiny_dapple).times 2)).pay
  filter_upwards [H.floats L Q R s,p.tendsto.eventually H.heat,p.tendsto.eventually t]
    with i ff hu ht using ff.fax_cost hu ht hl r' (z i) (f i) (v i)
end Cloth.Law

end OAI.NumberTheory.Langlands.BlochKato.Cal
