module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AddOn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.White

/-! # White coordinates on pin slots -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (STw p I))} {i : I}

/-- White coordinates, displaying insertion of a unary word as copies
of the background slot. -/
abbrev white (x : Wrd I) (bg : Option (Wrd I)) (hx : x.axes ⊆ {i})
    (m : S.Moored ps i) :
    Parts (fun _ : x.ι => S.slot (bg.getD 1) ps) (S.slot (x.onRight bg) ps) :=
  (S.addOn x bg).white i (S.unary_basis _ _ hx) _ (m.live _) (m.live _)

/-- Action at pin slot. -/
def brume (x : Wrd I) (m : S.Moored ps i) : Brume p →+* End (S.slot x ps) :=
  ((S.sky x).act i (m.live x)).comp (Brume.red p S.n).toRingHom

variable (x : Wrd I) (bg : Option (Wrd I)) (hx : x.axes ⊆ {i})
variable {j : I} (m : S.Moored ps i) (n : S.Moored ps j) (h : S.Restr ps qs)

lemma brume_apply (a) :
    S.brume x m a = (S.sky x).act i (m.live _) (Brume.red p S.n a) := rfl

@[reassoc] lemma res_brume (a) :
    S.res x h ≫ S.brume x (m.res h) a = S.brume x m a ≫ S.res x h :=
  TowerEnd.res_slot _ _ _ (m.live x) (h x)

@[reassoc] lemma res_white_π (a) :
    S.res _ h ≫ (S.white x bg hx (m.res h)).π a =
      (S.white x bg hx m).π a ≫ S.res _ h :=
  ((S.addOn _ _).strip _ (S.unary_basis _ _ hx)).res_π
    (m.live _) (m.live _) (h _) (h _) _

@[reassoc] lemma brume_white_π (a b) :
    S.brume _ n a ≫ (S.white x bg hx m).π b =
      (S.white x bg hx m).π b ≫ S.brume _ n a :=
  ((S.addOn _ _).strip _ (S.unary_basis _ _ hx)).act_π
    (m.live _) (m.live _) _ (n.live _) (n.live _) _ _

@[reassoc] lemma res_white_ι (a) :
    S.res _ h ≫ (S.white x bg hx (m.res h)).ι a =
      (S.white x bg hx m).ι a ≫ S.res _ h :=
  ((S.addOn _ _).strip _ (S.unary_basis _ _ hx)).res_ι
    (m.live _) (m.live _) (h _) (h _) _

@[reassoc] lemma brume_white_ι (a b) :
    S.brume _ n a ≫ (S.white x bg hx m).ι b =
      (S.white x bg hx m).ι b ≫ S.brume _ n a :=
  ((S.addOn _ _).strip _ (S.unary_basis _ _ hx)).act_ι
    (m.live _) (m.live _) _ (n.live _) (n.live _) _ _

@[reassoc] lemma brume_comm (a b) :
    S.brume x m a ≫ S.brume x n b = S.brume x n b ≫ S.brume x m a :=
  ((S.sky x).joint _ _ _ _ _ (n.live x) (m.live x)).eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
