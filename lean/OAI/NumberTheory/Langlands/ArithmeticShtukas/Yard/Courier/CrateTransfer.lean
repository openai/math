module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Parcel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Polish

/-!
# Courier enamel and packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Courier

variable (q : Courier) (w : Height)

lemma car_smul {g X Y} (f : q.C g X Y) (r : ℚ) :
    q.car (r • f) = r • q.car f := by
  let F : q.C g X Y →+ q.C' g (q.img X) (q.img Y) :=
    ⟨⟨q.car, q.car_zero⟩, q.car_add⟩
  exact map_rat_smul F r f

abbrev col (X) (_ : Unit) := q.img X

def mate {g X Y X' Y'} (hx : q.col X = X') (hy : q.col Y = Y')
    (f : q.C g X Y) (u : ∀ i, q.C' g (X' i) (Y' i)) : Prop := by
  subst X' Y'
  exact q.car f = u ()

@[instance_reducible] def enamel : Cart.Enamel q.R (fun _ : Unit => q.R') where
  Cross X x := q.col X = x
  unit := rfl
  tensor := by rintro _ _ _ _ rfl rfl; rfl
  Mate := q.mate
  id := by
    rintro X _ rfl
    exact (q.car_pure _).trans (congrArg _ (q.send_aid X))
  zero := by rintro _ _ _ _ rfl rfl g; exact q.car_zero
  add := by
    rintro _ _ _ _ _ rfl rfl _ _ _ _ h k
    exact (q.car_add _ _).trans (congrArg₂ _ h k)
  smul := by
    rintro _ _ _ _ _ rfl rfl _ _ _ h
    exact (q.car_smul _ _).trans (congrArg _ h)
  thenTo := by
    rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl _ _ _ _ e h k
    exact (q.car_thenTo _ _ e).trans (congrArg₂ (fun f g => Car.thenTo f g e) h k)
  whiskL := by
    rintro _ _ _ _ _ Z _ rfl rfl rfl _ _ h
    exact (q.car_whiskL Z _).trans (congrArg _ h)
  whiskR := by
    rintro _ _ _ _ _ Z _ rfl rfl rfl _ _ h
    exact (q.car_whiskR _ Z).trans (congrArg (fun f => Car.whiskR f _) h)

abbrev PP := Pkt q.N PIT.Grade
abbrev PP' := Pkt q.N' PIT.Grade

abbrev atom (x : Atom q.N PIT.Grade) : q.enamel.Atom := ⟨x.g, x.aux, _, rfl⟩
abbrev pair (p : q.PP) : q.enamel.Pkt := ⟨p.idx, fun i => q.atom (p.term i)⟩
abbrev pkt (p : q.PP) : q.PP' := (q.pair p).right ()

abbrev M := Mat q.R q.D.B.A
abbrev M' := Mat q.R' q.D'.B.A

def mat {a b} (f : q.M a b) : q.M' (q.pkt a) (q.pkt b) :=
  fun i j => q.car (f i j)

lemma atom_left (x : q.enamel.Atom) : q.atom x.left = x := by
  rcases x with ⟨g,X,X',h⟩
  change q.col X = X' at h
  subst X'
  rfl

lemma pair_left (x : q.enamel.Pkt) : q.pair x.left = x :=
  congrArg (Cart.Enamel.Pkt.mk x.idx) (funext fun _ => q.atom_left _)

lemma pair_surjective : Function.Surjective q.pair :=
  fun x => ⟨_, q.pair_left x⟩

lemma wrapped_iff (p t) : q.enamel.Wrapped p t ↔ (fun _ => q.pkt p) = t := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨y,rfl⟩ := q.pair_surjective x
    rfl
  · rintro rfl
    exact .mk (q.pair p)

lemma matched_iff {a b} (f : q.M a b) (f' : Unit → q.M' (q.pkt a) (q.pkt b)) :
    q.enamel.Matched f f' ↔ q.mat f = f' () :=
  (Cart.Enamel.matched_iff (q.pair a) (q.pair b)).trans
    ⟨fun h => funext fun i => funext fun j => h i j,
     fun h i j => congrFun (congrFun h i) j⟩

lemma matched {a b} (f : q.M a b) :
    q.enamel.Matched f (fun _ => q.mat f) :=
  (q.matched_iff ..).mpr rfl

lemma wrapped (p) : q.enamel.Wrapped p (fun _ => q.pkt p) :=
  (q.wrapped_iff ..).mpr rfl

lemma mat_id (a) :
    q.mat (Mat.id _ _ a) = Mat.id _ _ (q.pkt a) :=
  (q.matched_iff ..).mp (.id (q.wrapped a))

lemma mat_seq {a b c} (f : q.M a b) (g : q.M b c) :
    q.mat (f.seq g) = (q.mat f).seq (q.mat g) :=
  (q.matched_iff ..).mp ((q.matched f).seq (q.matched g))

lemma mat_wl {a b} (f : q.M a b) (c) :
    q.mat (f.wl c) = (q.mat f).wl (q.pkt c) :=
  (q.matched_iff ..).mp ((q.matched f).wl (q.wrapped c))

lemma mat_wr {a b} (f : q.M a b) (c) :
    q.mat (f.wr c) = (q.mat f).wr (q.pkt c) :=
  (q.matched_iff ..).mp ((q.matched f).wr (q.wrapped c))

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
