module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Surface
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Employ

/-!
# A full palette stem for the vertical comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)

open Emission

variable {L : Ac.{0}} [Tensor L]
  (G : GGov g L)
  {I J : Type} {U : UFrame I} {V : UFrame J}


abbrev florist (t : Tempo U) : Node G U :=
  ⟨t, 0, (G.seat b b.union t).data⟩

variable {b G}

lemma florist_stem {s : Stage g.d.N} (hc : G.bureau.GCharter s)
    (hb : b.Short) {t : Tempo U} (ht : t.Valid) :
    Stem b G (florist b G t) :=
  Travel.Realm.plot_apt (R := ((patch b G).sector U b.face b.union).realm)
    (p := b.union) (Gov.employ hc hb (sub_union b false) ht)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
