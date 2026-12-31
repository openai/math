module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Coupon

/-!
# Covering a transmission

Can pay contact cost of announced shear x→y if also accompanied by
a third bag z. Thus we can add together fees that route through z
on coupons.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump EN Lab _root_.Filter Grant

section Trio
variable {Y : Geo finiteKit} {A B C : Bus} {L : Type} [Finite L] [Nonempty L]
    (d : Fog Y) (p : Node Y L) (x : Bag Y A) (y : Bag Y B) (z : Bag Y C)

abbrev trio := tandem x.node (tandem y.node z.node)
abbrev quartet := tandem p (trio x y z)
abbrev trioWire : Bus := wire (x.slots × y.slots × z.slots)

def gliss (L : Type) (x : Bag Y A) (y : Bag Y B) (z : Bag Y C) (f : A →+ B) :
    Equiv.Perm (L × trioWire x y z) :=
  (Equiv.refl _).prodCongr (lowerWire fun i => (x.plug y f i,0))

-- Similar glides on the pair of edges through z.
private def inGliss (L : Type) (x : Bag Y A) (y : Bag Y B) (z : Bag Y C) (f : A →+ C) :
    Equiv.Perm (L × trioWire x y z) :=
  (Equiv.refl _).prodCongr (lowerWire fun i => (0, x.plug z f i))

private def outGliss (L : Type) (x : Bag Y A) (y : Bag Y B) (z : Bag Y C) (g : C →+ B) :
    Equiv.Perm (L × trioWire x y z) :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (upperWire (z.plug y g)))

omit [Finite L] [Nonempty L] in
lemma gliss_apply (f : A →+ B) (i) :
    gliss L x y z f i =
      (i.1,i.2.1,(i.2.2.1.1 + f i.2.1.1,i.2.2.1.2),i.2.2.2) := by
  change (_,_,(_,_ + 0), _ + 0) = _
  rw [add_zero,add_zero]; rfl

lemma gliss_cost (f : A →+ B) :
    cost d (quartet p x y z) (gliss _ x y z f) = x.give y d f := by
  rw [x.give_feed]
  exact (cost_pad_left ..).trans ((cost_shakes ..).trans
    (d.feed_left x.node y.node z.node (x.plug y f)))

private lemma in_cost (f : A →+ C) :
    cost d (quartet p x y z) (inGliss _ x y z f) = x.give z d f := by
  rw [x.give_feed]
  exact (cost_pad_left ..).trans ((cost_shakes ..).trans
    (d.feed_right x.node z.node y.node (x.plug z f)))

private lemma out_cost (g : C →+ B) :
    cost d (quartet p x y z) (outGliss _ x y z g) = z.give y d g := by
  rw [z.give_feed]
  exact (cost_pad_left ..).trans ((cost_pad_left ..).trans
    ((cost_shakes ..).trans (d.shakes_upper z.node y.node (z.plug y g))))

omit [Finite L] [Nonempty L]

lemma gliss_add (f g : A →+ B) :
    (gliss L x y z f).trans (gliss L x y z g) = gliss L x y z (f + g) :=
  Equiv.ext fun i => by simp [gliss_apply x y z,add_assoc]

lemma gliss_neg (f : A →+ B) :
    (gliss L x y z f).symm = gliss L x y z (-f) :=
  Equiv.ext fun i => by symm; apply (Equiv.eq_symm_apply _).mpr; simp [gliss_apply x y z]

private lemma pathGliss (f : A →+ C) (g : C →+ B) (i) :
    inGliss L x y z f (outGliss L x y z g (gliss L x y z (g.comp f) i)) =
      outGliss L x y z g (inGliss L x y z f i) := by
  have h1 (i) : inGliss L x y z f i =
      (i.1,i.2.1,i.2.2.1,(i.2.2.2.1 + f i.2.1.1,i.2.2.2.2)) := by
    change (_,_,_+0,_,_+0) = _
    rw [add_zero,add_zero]; rfl
  have h2 (i) : outGliss L x y z g i =
      (i.1,i.2.1,(i.2.2.1.1 + g i.2.2.2.1,i.2.2.1.2),i.2.2.2) := by
    change (_,_,(_,_+0),_) = _
    rw [add_zero]; rfl
  simp [h1,h2,gliss_apply x y z,add_assoc]
  exact add_comm ..

end Trio

variable {d : Drum} {A T R L : Line}
    {b a : Bands d} (v : Grant home) (w : Belts b a)
    (x : Carton d A) (y : Carton d T) (z : Carton d R)

abbrev lineFour (x : Carton d A) (y : Carton d T) (z : Carton d R) (L : Line) : Line :=
  fun k => wire (L k × trioWire (x k) (y k) (z k))

abbrev four (p : Seats d L) : Seats d (lineFour x y z L) :=
  fun k => quartet (p k) (x k) (y k) (z k)

def front (p : Seats d L) : Chair x y (four x y z p) where
  sit k f := gliss _ (x k) (y k) (z k) f
  equal _ _ _ := gliss_cost ..

def Covers (f : Beam d A T) :=
  ∀ ⦃s L⦄ (p : Seats d L), Studio v w s (four x y z p) →
    Paid v w s (four x y z p) (fun k i => gliss _ (x k) (y k) (z k) (f k i))

variable {v w x y z} {f g : Beam d A T}

lemma Coupon.covers (h : Coupon v w x y f) : Covers v w x y z f :=
  fun _ _ p u => h u (front x y z p)

namespace Covers

lemma zero : Covers v w x y z (fun _ _ => 0) :=
  Coupon.covers (Coupon.localizes fun _ _ => Sings.zero)

lemma congr (h : Covers v w x y z f)
    (e : ∀ᶠ k in home.f, ∀ i, (w k).Live i → f k i = g k i) : Covers v w x y z g :=
  fun _ _ p u => u.live (h p u) (e.mono fun _ a i hi => congrArg _ (a i hi))

lemma add (h : Covers v w x y z f) (e : Covers v w x y z g) :
    Covers v w x y z (fun k i => f k i + g k i) :=
  fun _ _ p u => u.live (u.trans (h p u) (e p u)) (.of_forall fun _ _ _ => gliss_add ..)

lemma neg (h : Covers v w x y z f) :
    Covers v w x y z (fun k i => -f k i) :=
  fun _ _ p u => u.live (u.symm (h p u)) (.of_forall fun _ _ _ => gliss_neg ..)

lemma sum {I : Type} [Fintype I] {f : I → Beam d A T}
    (h : ∀ i, Covers v w x y z (f i)) :
    Covers v w x y z (fun k i => ∑ j, f j k i) := by
  classical
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert j _ e ih => simpa only [Finset.sum_insert e] using (h j).add ih

lemma chain {j g} (h : Coupon v w x z j) (e : Coupon v w z y g) :
    Covers v w x y z (fun k i => (g k i).comp (j k i)) := by
  intro s L p u
  let a : Chair x z (four x y z p) :=
    ⟨fun k => inGliss _ (x k) (y k) (z k),fun _ _ _ => in_cost ..⟩
  let b : Chair z y (four x y z p) :=
    ⟨fun k => outGliss _ (x k) (y k) (z k),fun _ _ _ => out_cost ..⟩
  exact u.comm (e u b) (h u a) fun _ _ _ => pathGliss ..

end Covers

private def retune {Y : Geo finiteKit} {A T R : Bus} (L : Type)
    (x : Bag Y A) (y : Bag Y T) (z : Bag Y R) (g : Equiv.Perm T) :
    Equiv.Perm (L × trioWire x y z) :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((y.lift g).prodCongr (.refl _)))

private lemma retunes {Y : Geo finiteKit} {A T R : Bus} {L : Type}
    {x : Bag Y A} {y : Bag Y T} {z : Bag Y R} {g : Equiv.Perm T} {h f : A →+ T}
    (e : ∀ u t, g (t + h u) = g t + f u) (i) :
    gliss L x y z f (retune L x y z g i) = retune L x y z g (gliss L x y z h i) := by
  have a (i) : retune L x y z g i =
      (i.1,i.2.1,(g i.2.2.1.1,i.2.2.1.2),i.2.2.2) := rfl
  simp [gliss_apply x y z,a,e]

namespace Covers

/-- Cheap conjugation on receiver, varies with sky. -/
lemma conjugate (h : Covers v w x y z f) (j : Pilots d T)
    (e : ∀ᶠ k in home.f, ∀ i, (w k).Live i →
      ∀ u t, j k i (t + g k i u) = j k i t + f k i u)
    (c : ∀ i, Active w i →
      v.Pays (fun k => cost (clearFog _) (y k).node ((y k).lift (j k (i k))))) :
    Covers v w x y z g := by

  intro s L p u
  refine u.conjugate (h p u)
    (f := fun k i => retune _ (x k) (y k) (z k) (j k i)) (u.cheap fun i hi => ?_)
    (e.mono fun k a i hi => retunes (a i hi))
  exact (c i hi).congr (.of_forall fun k => Eq.symm
    ((cost_pad_left ..).trans ((cost_pad_left ..).trans (cost_pad ..))))

lemma back {s} {p : Seats d L} {f : Cells b A T}
    (h : Covers v w x y z (fun k i => f k ((w k).l i)))
    (u : Studio v w s (four x y z p))
    (e : ∀ᶠ k in home.f, (w k).Reverse (s k)) :
    Sounds v x y b f :=
  (u.reverse e (fun k i => gliss _ (x k) (y k) (z k) (f k i)) (h p u)).congr
    (.of_forall fun k => (front x y z p).buzz b f k)
end Covers

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
