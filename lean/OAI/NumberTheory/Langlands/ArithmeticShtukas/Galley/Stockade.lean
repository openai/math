module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Flight

/-!
# The Palm cover

Assemble the annual crossings into a single crossing on the active
stocks. The interface tracks tensor and support on the nose.

`H.Cert`: the cover `c` covering a Palm is calibrated by its values
on matchings to standard wires. This is a relation instead of a function
so endpoints (e.g. wires on a positively tested packet) do not depend
type-theoretically on eligibility conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    (H : Flight z w b g)

namespace Flight

section
variable {A B : x.Bundle} {A' B' : y.Bundle}
    {X Y : x.Spool} {X' Y' : y.Spool}

structure Cert (p : Palm H.helm A A') (c : Cover g X X') : Prop where
  left : X.1 = A
  right : X'.1 = A'
  exits (T : x.Bark) (f : Thick A T.left.1) (h : Thick A' (H.k.reach T).left.1) :
    p.Rel (H.helm.std T.1) f h →
      c.pass (H.k.cover T) (loop X _ f) = loop X' _ h

end

/-- Terms of Palm licensing. -/
structure Certified : Prop where
  exists_cert {A A'} {X : x.Spool} {X' : y.Spool} (p : Palm H.helm A A') : X.1 = A → X'.1 = A' →
    ∃ c : Cover g X X', H.Cert p c
  short {A A'} (p : Palm H.helm A A') : x.Short A → y.Short A'
  unique {A A' X X'} {p : Palm H.helm A A'} {c d : Cover g X X'} :
    H.Cert p c → H.Cert p d → c = d
  std (T : x.Bark) : H.Cert (H.helm.std T.1) (H.k.cover T)
  unit : H.Cert H.helm.unit (Cover.unit g)
  zip {A A' X X' B B' Y Y'}
    {p : Palm H.helm A A'} {q : Palm H.helm B B'} {c : Cover g X X'} {d : Cover g Y Y'} :
    H.Cert p c → H.Cert q d → H.Cert (p.zip q) (c.zip d)
  natural {A A' X X' B B' Y Y'}
    {p : Palm H.helm A A'} {q : Palm H.helm B B'} {c : Cover g X X'} {d : Cover g Y Y'}
    {f : Thick A B} {h : Thick A' B'} :
    H.Cert p c → H.Cert q d → p.Rel q f h →
      c.pass d (loop X Y f) = loop X' Y' h

end Flight

/-- Calibration seam. -/
class CertLaw : Prop where
  holds {K : Ac} [Tensor K] {S : Store} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}
    {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    (H : Flight z w b g) : H.Certified

namespace Flight

variable [CertLaw]

variable {A B : x.Bundle} {A' B' : y.Bundle}
    {X Y : x.Spool} {X' Y' : y.Spool}

theorem cert_std (T : x.Bark) : H.Cert (H.helm.std T.1) (H.k.cover T) :=
  (CertLaw.holds H).std _

theorem cert_unit : H.Cert H.helm.unit (Cover.unit g) :=
  (CertLaw.holds H).unit

theorem short (p : Palm H.helm A A') : x.Short A → y.Short A' :=
  (CertLaw.holds H).short p

theorem exists_cert (p : Palm H.helm A A') (l : X.1 = A) (r : X'.1 = A') :
    ∃ c : Cover g X X', H.Cert p c :=
  (CertLaw.holds H).exists_cert p l r

section
variable {H}
    {p : Palm H.helm A A'} {q : Palm H.helm B B'} {c : Cover g X X'} {d : Cover g Y Y'}

theorem Cert.unique (hp : H.Cert p c) {e} (he : H.Cert p e) : c = e :=
  (CertLaw.holds H).unique hp he

theorem Cert.zip (hp : H.Cert p c) (hq : H.Cert q d) : H.Cert (p.zip q) (c.zip d) :=
  (CertLaw.holds H).zip hp hq

theorem Cert.natural (hp : H.Cert p c) (hq : H.Cert q d)
    {f : Thick A B} {h : Thick A' B'} (e : p.Rel q f h) :
    c.pass d (loop X Y f) = loop X' Y' h :=
  (CertLaw.holds H).natural hp hq e

theorem Cert.pass (hp : H.Cert p c) (hq : H.Cert q d)
    {f : Thick A B} {h : Thick A' B'} (e : p.Rel q f h)
    {f₀ : x.Ws.arr X Y} {h₀ : y.Ws.arr X' Y'} (sf : Shows f₀ f) (sh : Shows h₀ h) :
    c.pass d f₀ = h₀ := by
  rw [← sf.2.2, ← sh.2.2, hp.natural hq e]

end

variable [Db.Law]
    {L M : x.C.Obj} {L' M' : y.C.Obj}

/-- Matching on a pair of spots, across a Palm. -/
def Glints (t : Spot A L) (t' : Spot A' L') (p : Palm H.helm A A') (f : g.pour.ob L ⟶ L') :
    Prop :=
  ∃ c : Cover g t.wire t'.wire,
    H.Cert p c ∧ g.pour.h.map t.mark ≫ f = c.step.hom ≫ t'.mark

theorem exists_glints {t : Spot A L} {t' : Spot A' L'}
    (p : Palm H.helm A A') (ht : t.Clear) (ht' : t'.Clear) :
    ∃ i : g.pour.ob L ≅ L', H.Glints t t' p i.hom := by
  obtain ⟨c, h⟩ := H.exists_cert p ht.ok ht'.ok
  have := ht.iso
  have := ht'.iso
  let j := asIso (g.pour.h.map t.mark)
  exact ⟨j.symm ≪≫ c.step ≪≫ asIso t'.mark, c, h, j.hom_inv_id_assoc _⟩

namespace Glints

variable {H} {t : Spot A L} {t' : Spot A' L'}
    {p : Palm H.helm A A'} {f : g.pour.ob L ⟶ L'}
    {s : Spot B M} {s' : Spot B' M'} {q : Palm H.helm B B'} {k : g.pour.ob M ⟶ M'}

theorem eq (e : H.Glints t t' p f)
    {c : Cover g t.wire t'.wire} (h : H.Cert p c) :
    g.pour.h.map t.mark ≫ f = c.step.hom ≫ t'.mark := by
  obtain ⟨d, hd, r⟩ := e
  exact hd.unique h ▸ r

theorem unique (e : H.Glints t t' p f) {f'} (e' : H.Glints t t' p f') (ht : t.Clear) :
    f = f' := by
  obtain ⟨c, hc, r⟩ := e'
  have := ht.iso
  exact (cancel_epi _).mp ((e.eq hc).trans r.symm)

theorem isIso (e : H.Glints t t' p f) (ht : t.Clear) (ht' : t'.Clear) : IsIso f := by
  obtain ⟨i, h⟩ := H.exists_glints p ht ht'
  rw [e.unique h ht]
  infer_instance

theorem match_spot (e : H.Glints t t' p f) (e' : H.Glints s s' q k)
    {u : L ⟶ M} {u' : L' ⟶ M'} {l : Thick A B} {l' : Thick A' B'}
    (seen : t.Seen s u l) (seen' : t'.Seen s' u' l') (rel : p.Rel q l l') (ht : t.Clear) :
    g.pour.h.map u ≫ k = f ≫ u' := by
  obtain ⟨c, hc, ce⟩ := e
  obtain ⟨d, hd, de⟩ := e'
  obtain ⟨v, vh, ve⟩ := seen
  obtain ⟨v', vh', ve'⟩ := seen'
  have := ht.iso
  rw [← cancel_epi (g.pour.h.map t.mark), ← Category.assoc, ← Functor.map_comp, ← ve,
    Functor.map_comp, Category.assoc, de, ← Category.assoc, c.step_pass, hc.pass hd rel vh vh',
    Category.assoc, ve', ← Category.assoc, ← ce, Category.assoc]

end Glints
end Flight

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
