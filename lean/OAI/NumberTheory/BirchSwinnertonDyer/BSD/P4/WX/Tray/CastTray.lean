module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Cast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C}
variable (x y z : W.Tray) (g : Glass C.R) (k : g.Over) {d e : W.T}

/-- Cast Sat to a further glass. -/
def castSat (f : Sat (x.slotG g) (y.slotG g) d) :
    Sat (x.slotG (g.trans k)) (y.slotG (g.trans k)) d :=
  Txn.canonCast (W.XG_trans ..).symm (W.XG_trans ..).symm f

lemma rel_castSat (f : Sat (x.slotG g) (y.slotG g) d) :
    (x.moreSlot g k).Rel (y.moreSlot g k) f (x.castSat y g k f) :=
  Txn.rel_canonCast ..

lemma castSat_comp (f : Sat (x.slotG g) (y.slotG g) d)
    (j : Sat (y.slotG g) (z.slotG g) e) :
    x.castSat z g k (f.comp j) =
      (x.castSat y g k f).comp (y.castSat z g k j) :=
  Txn.canonCast_comp ..

@[simp] lemma castSat_id : x.castSat x g k (.id _) = .id _ :=
  Txn.canonCast_id ..

lemma castSat_relax (f : Sat (x.slotG g) (y.slotG g) d) (h : d ≤ e) :
    x.castSat y g k (f.relax h) = (x.castSat y g k f).relax h :=
  Txn.canonCast_relax ..


def castHom (f : x.slotG g ⟶ y.slotG g) :
    x.slotG (g.trans k) ⟶ y.slotG (g.trans k) :=
  (x.castSat y g k (.ofNat f)).nat

lemma rel_castHom (f : x.slotG g ⟶ y.slotG g) :
    (x.moreSlot g k).NatRel (y.moreSlot g k) f (x.castHom y g k f) := by
  simpa only [castHom, Sat.nat_ofNat] using (x.rel_castSat y g k (.ofNat f)).nat

lemma ofNat_castHom (f : x.slotG g ⟶ y.slotG g) :
    Sat.ofNat (x.castHom y g k f) = x.castSat y g k (.ofNat f) :=
  Sat.ofNat_nat _

lemma castHom_comp (f : x.slotG g ⟶ y.slotG g) (h : y.slotG g ⟶ z.slotG g) :
    x.castHom z g k (f ≫ h) = x.castHom y g k f ≫ y.castHom z g k h := by
  rw [← Sat.nat_ofNat (x.castHom z g k _), ← Sat.nat_ofNat (x.castHom y g k f ≫ _),
      ofNat_castHom, Sat.ofNat_comp, castSat_relax, castSat_comp x y, Sat.ofNat_comp,
      ofNat_castHom, ofNat_castHom]

@[simp] lemma castHom_id : x.castHom x g k (𝟙 _) = 𝟙 _ := by
  unfold castHom
  rw [Sat.ofNat_id, castSat_id]
  rw [← Sat.ofNat_id, Sat.nat_ofNat]


/-- From clear coefficients. -/
abbrev pushSat (f : Sat x.slot y.slot d) : Sat (x.slotG g) (y.slotG g) d :=
  x.castSat y (.clear _) g f

abbrev pushHom (f : x.slot ⟶ y.slot) : x.slotG g ⟶ y.slotG g :=
  x.castHom y (.clear _) g f

lemma rel_pushSat (f : Sat x.slot y.slot d) :
    (x.pushSlot g).Rel (y.pushSlot g) f (x.pushSat y g f) :=
  x.rel_castSat y (.clear _) g f

lemma rel_pushHom (f : x.slot ⟶ y.slot) :
    (x.pushSlot g).NatRel (y.pushSlot g) f (x.pushHom y g f) :=
  x.rel_castHom y (.clear _) g f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray
