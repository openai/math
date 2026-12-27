module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.FleetArchive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtlanticSplit

/-!
# Exact delivery

Designated sequences split on lanes. Indeed they split on stars:
this is coefficient-wise vertical exactness on Y at cutoff zero,
pushed to archimedean realization. Each lane is a natural retract of
a sum of stars.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Wide P2 Shore

section
variable {R : Realization} {X Y Z : Calm R}

private theorem delivery_flash (S : Finset Nat.Primes) (f : X ⟶ Y) (g : Y ⟶ Z)
    {e : ESES (f.app 0) (g.app 0)}
    (he : ESES.Tame R.W.tameA Place.sizeR (0 : Unit → ℝ) (fun _ => e)) :
    Wide.Splits (flashMap S f) (flashMap S g) := by
  let sp := Atlantic.ofSmooth_actY_ses (hf := (f.wet 0).lifts) (hg := (g.wet 0).lifts) he
    (f.steady.app (.const ..)) (g.steady.app (.const ..))
    (opens S) 0 (arch_mem_opens S)
  exact ⟨(sp.map (lit R.W)).map (mist R)⟩

end

theorem delivery (C : Context) (S : Finset Nat.Primes)
    {U V W : Primary} (f : U ⟶ V) (g : V ⟶ W) (h : Coeff.Designated f.hom g.hom)
    (a : C.Coast) :
    Wide.Splits (flashMap S (C.cCoeff f a)) (flashMap S (C.cCoeff g a)) :=
  delivery_flash _ _ _ (Ribbon.primary_eses_tame (C.rock_valid a) h _ _)

variable {B : Basin}

theorem Cove.delivery_star (c : Cove B)
    {U V W : Entries c.S} (f : U ⟶ V) (g : V ⟶ W)
    (h : Coeff.Designated f.hom.hom g.hom.hom) (a : c.Test) :
    Wide.Splits ((c.pmYCoeff f).app a) ((c.pmYCoeff g).app a) := by
  rw [pmYCoeff_flash,pmYCoeff_flash]
  exact delivery B.toContext c.S f.hom g.hom h (c.bay a)

theorem Fleet.splits (F : Fleet B) : Splits F.archive := by
  intro T h n
  refine (F.full _).splitting (F.full _) (F.full _) (F.inter T.f) (F.inter T.g) n (fun i => ?_)
  obtain ⟨s⟩ := F.cove.delivery_star T.f T.g h (F.cell 0 n i)
  exact ⟨s.zero, ⟨⟨s.r,s.s,s.i_r,s.s_p,s.total⟩⟩⟩

theorem Fleet.zero (F : Fleet B) (U : Entries F.S) (n : ℤ) (h : n ≤ 0) :
    Limits.IsZero (F.lane U n) :=
  (F.full U).zero h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
