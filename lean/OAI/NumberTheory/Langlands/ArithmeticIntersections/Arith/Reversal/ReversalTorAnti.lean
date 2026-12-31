module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsCat
public import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare

/-!
# Anti-equivalence on torsion objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {X Y : R.C} [IsTorsion X] [IsTorsion Y] (P : TorPres X)

@[instance_reducible]
def presBack : TorPres (r.symm.tor (r.tor X)) := r.symm.pres (r.pres P)

def torBounceAux : IsoA X (r.symm.tor (r.tor X)) :=
  P.short.exact.cokIso (r.presBack P).short.exact P.short.epic (r.presBack P).short.epic
    (r.bounceBundle P.A) (r.bounceBundle P.B) (r.naturalBundle _ _ P.i)

private theorem torBounceAux_p :
    P.p ≫ₐ (r.torBounceAux P).hom = (r.bounceBundle P.B).hom ≫ₐ (r.presBack P).p :=
  ExactA.cokIso_hom ..

private theorem torBounceAux_nat {P : TorPres X} {Q : TorPres Y}
    {a b f} (h : P.Comm Q a b f) :
    f ≫ₐ (r.torBounceAux Q).hom =
      (r.torBounceAux P).hom ≫ₐ r.symm.tmap (r.tmap f) := by
  apply P.short.epic.cancel.mp
  have hb : (r.presBack P).Comm (r.presBack Q) _ _ _ :=
    r.symm.comm_pres (r.comm_pres h)
  rw [← Mor.seq_assoc, h.right, ← Mor.seq_assoc P.p, Mor.seq_assoc,
    torBounceAux_p, torBounceAux_p, Mor.seq_assoc, hb.right,
    ← Mor.seq_assoc, r.naturalBundle, Mor.seq_assoc]
  rfl

def torBounce (X : R.C) [IsTorsion X] : IsoA X (r.symm.tor (r.tor X)) :=
  r.torBounceAux (.chosen X)

private theorem torBounce_eq : r.torBounce X = r.torBounceAux P := by
  refine TorPres.constant r.torBounceAux ?_ _ P
  intro P Q a b h
  exact IsoA.ext (by simpa using (r.torBounceAux_nat h).symm)

theorem torBounce_p :
    P.p ≫ₐ (r.torBounce X).hom = (r.bounceBundle P.B).hom ≫ₐ r.symm.markOf (r.pres P) := by
  rw [r.torBounce_eq P]
  exact r.torBounceAux_p P

theorem torBounce_nat (f : Mor X Y) :
    f ≫ₐ (r.torBounce Y).hom =
      (r.torBounce X).hom ≫ₐ r.symm.tmap (r.tmap f) := by
  induction f using TorPres.lift_induction with
  | _ P Q a b f h =>
    rw [r.torBounce_eq P, r.torBounce_eq Q]
    exact r.torBounceAux_nat h

theorem comm_torBounce :
    P.Comm (r.presBack P) (r.bounceBundle P.A).hom (r.bounceBundle P.B).hom
      (r.torBounce X).hom :=
  ⟨r.naturalBundle _ _ P.i, r.torBounce_p P⟩

theorem torTri :
    r.tmap (r.torBounce X).hom = (r.symm.torBounce (r.tor X)).inv := by
  let P := TorPres.chosen X
  have h₁ : r.markOf P ≫ₐ (r.symm.torBounce (r.tor X)).hom =
      (r.symm.bounceBundle (r.bundle P.A)).hom ≫ₐ r.markOf (r.presBack P) :=
    r.symm.torBounce_p (r.pres P)
  have h₂ : r.markOf (r.presBack P) ≫ₐ r.tmap (r.torBounce X).hom =
      (r.symm.bounceBundle (r.bundle P.A)).inv ≫ₐ r.markOf P := by
    rw [r.markOf_tmap (r.comm_torBounce P)]
    exact congrArg (· ≫ₐ r.markOf P) (r.triBundle P.A)
  apply (r.symm.torBounce (r.tor X)).hom_epic.cancel.mp
  apply (r.markOf_epic P).cancel.mp
  rw [IsoA.hom_inv, ← Mor.seq_assoc, h₁, Mor.seq_assoc, h₂, ← Mor.seq_assoc,
    IsoA.hom_inv, Mor.aid_seq, Mor.seq_aid]

@[instance_reducible]
def tors : Contra R.Tors S.Tors where
  obj X := ⟨r.tor (R.forgetTors X), inferInstance⟩
  map f := r.tmap (R.forgetTors.map f)
  map_aid X := r.tmap_aid (X := R.forgetTors X)
  map_seq f g := r.tmap_seq (R.forgetTors.map f) (R.forgetTors.map g)
  map_add f g := r.tmap_add (R.forgetTors.map f) (R.forgetTors.map g)

def torsBounce : AntiUnit r.tors r.symm.tors where
  app X := let e := r.torBounce (R.forgetTors X); ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩
  natural f := r.torBounce_nat (R.forgetTors.map f)

@[instance_reducible]
def torAnti : AntiEquivA R.Tors S.Tors :=
  ⟨r.tors, r.symm.tors, r.torsBounce, r.symm.torsBounce,
    fun X => r.torTri (X := R.forgetTors X),
    fun X => r.symm.torTri (X := S.forgetTors X)⟩

private abbrev inTor (X : R.C) [IsTorsion X] : R.Tors := ⟨X, inferInstance⟩

private abbrev up (f : Mor X Y) : Mor (inTor X) (inTor Y) := f

theorem tmap_injective : Function.Injective (r.tmap (X := X) (Y := Y)) :=
  r.torAnti.faithful (X := inTor X) (Y := inTor Y)

theorem tmap_surjective : Function.Surjective (r.tmap (X := X) (Y := Y)) :=
  r.torAnti.full (X := inTor X) (Y := inTor Y)

variable {Z : R.C} [IsTorsion Z]

theorem monic_tmap {f : Mor X Y} : (r.tmap f).Monic ↔ f.Epic :=
  r.torAnti.monic_iff (f := up f)

theorem epic_tmap {f : Mor X Y} : (r.tmap f).Epic ↔ f.Monic :=
  r.torAnti.epic_iff (f := up f)

theorem exact_tmap {f : Mor X Y} {g : Mor Y Z} :
    ExactA (r.tmap g) (r.tmap f) ↔ ExactA f g :=
  r.torAnti.exact_iff (f := up f) (g := up g)

theorem short_tmap {f : Mor X Y} {g : Mor Y Z} :
    ShortExactA (r.tmap g) (r.tmap f) ↔ ShortExactA f g :=
  ⟨fun h => ⟨r.epic_tmap.mp h.epic, r.exact_tmap.mp h.exact, r.monic_tmap.mp h.monic⟩,
   fun h => ⟨r.monic_tmap.mpr h.epic, r.exact_tmap.mpr h.exact, r.epic_tmap.mpr h.monic⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
