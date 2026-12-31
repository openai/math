module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Passage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Calm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Island.Mild

/-!
# Accepting invoices on a corridor
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

open ArcRY Stride Cyc Supply Nub Filter Wall

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes} {l : g.setup.Scope p}
    {floor : ℕ} {r : Sash g l floor}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {s : Stage g.d.N} {y : s.Packet}
    {X : Col → g.clock.Color} {f : Face}
    (ff : Crown.Fuse) (hp : ¬ p.val ∣ g.setup.n)
    (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (X a))
    {a : Census} [Bunker.EstateAPI l.ground]

namespace Sash.Accepted

include ff hp hx

lemma mild (hr : r.Accepted a) {x : Passage p y U V}
    {i} (h : x.Fine i) {j} (hj : j ∈ f.slots) :
    (x.isle g l X i).Mild (a.emblem l) (r.legend j) f where
  palm := palm ff hp h.1 hx hr hj
  fits _ := Stride.fits l hx _
  atEP e := hr.openAt (g.bay_standard _ _ _) (h.1.pale X ((x.isle g l X i).z e) j)
  anchor e _ hg :=
    r.anchor ff hp (h.1.points X j) (Finset.mem_singleton_self j)
      (h.1.pale X ((x.isle g l X i).z e) j) (hg j (Finset.mem_singleton_self j))

end Sash.Accepted

end OAI.NumberTheory.Langlands.ArithmeticShtukas
