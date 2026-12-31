module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Stored.Active

/-!
## Support and duty of a toll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications PIT Supply Cache Filter
open scoped Ac
variable {I : Type} {b : Machine I} {v : Grain b.N}

lemma duty {i : I} {d : Drum (b.bench i)}
    (g : Shoot b v v) {f} (e : g = Shoot.fromWire b v v rfl f)
    (h : d.hit (f i)) (s p : Batch b.N) (k : ∀ i, b.Mask i) :
    d.hit (((((g.mx.wl s).wr p).seq ((MX.id b p).wl (s.mul v.box))).tape k).fire i) := by
  rw [MX.wl_id, MX.seq_id, e]
  have x : Drummed b i d ((Shoot.fromWire b v v rfl f).mx.val i (k i)) := {
    off := fun ne => (ne (by rfl)).elim
    tick := fun _ => ⟨f i,h,rfl⟩
  }
  exact ((x.wl (s i)).wr (p i)).fire

section
variable {B : Bench} {r : B.S.Region} {X Y : B.N}

private lemma regrade {R : Graded B.N Grade} {j k}
    (g : Car R B.A j X Y) (e : j = k)
    (h : B.s.Supports r (g.regrade e).arr) : B.s.Supports r g.arr := by
  subst k
  exact h

private lemma static_back {R : Graded B.N Grade} {x : Atom B.N Grade}
    {f : B.Arr x.aux x.aux}
    (h : B.s.Supports r (Ent.ofEq (x := x) (y := x) R B.A rfl f).arr) :
    B.s.Supports r f := by
  rw [Ent.ofEq] at h
  have hh : B.s.Supports r (f ≫ₐ B.F.map (R.eta _).hom) := regrade _ _ h
  have u := hh.seq (B.s.supports_passive r (R.eta _).inv)
  rw [Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid] at u
  exact u

private lemma unit_back {f : B.Arr X Y} (h : B.s.Supports r (B.A.wl (tUnit _) f)) :
    B.s.Supports r f := by
  have u := (B.s.supports_passive r (tLUnit _).inv).seq
    (h.seq (B.s.supports_passive r (tLUnit _).hom))
  rw [Active.wl_unit, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom,
    AF.map_aid, Mor.aid_seq] at u
  exact u

end

lemma toll_support {p : Batch b.N} (f : Tape b p p) (w : Aglet I) {i : I} {r}
    (h : (b.bench i).s.Supports r ((Freight.toll f (w.root b)).val i).arr) :
    (b.bench i).s.Supports r (f.fire i) := by
  exact unit_back (static_back (R := b.R i)
    (x := (Freight.load p (w.root b)).atom i) (B := b.bench i)
    (f := (b.bench i).A.wl _ (f.fire i)) h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
