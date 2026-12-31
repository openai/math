module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShrinkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-!
# Galley boosts match resize
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {T : Theme I}

namespace Port

/-- Standard docket using bare Era screen and given mode. -/
abbrev resizeDock (p : Port x T) (m : T.Records) (F : Face) (c : Seal.Mode) (L : Layout S) :
    Dock (p.bow m) F L :=
  ⟨(p.years L).screen U F m, c⟩

structure Lanced (p : Port x T) (m : T.Records) (F : Face) (c : Seal.Mode)
    (L N : Layout S) : Prop where
  up {b s} (e : (p.years L).Enlarges U (fun _ => L) (fun _ => N) b s F m)
    (roles holds)
    (t : (Winch.boost (.byLe roles holds)).Tight
      (p.resizeDock m F c L) (p.resizeDock m F c N)) :
    DMap.mk ((Winch.boost (.byLe roles holds)).send
      (p.resizeDock m F c L) (p.resizeDock m F c N)) =
      (p.years L).enlarge U (fun _ => L) (fun _ => N) c F m
  down {b s ν} (e : (p.years L).Shrinks U (fun _ => L) (fun _ => N) b s F m (fun _ => ν))
    (roles holds)
    (t : (Winch.boost (.byMove ν roles holds)).Tight
      (p.resizeDock m F c N) (p.resizeDock m F c L)) :
    DMap.mk ((Winch.boost (.byMove ν roles holds)).send
      (p.resizeDock m F c N) (p.resizeDock m F c L)) =
      (p.years L).shrink U (fun _ => L) (fun _ => N) c F m (fun _ => ν)
  across {b s ν} (R : Layout S)
    (up : (p.years L).Enlarges U (fun _ => L) (fun _ => N) b s F m)
    (down : (p.years R).Shrinks U (fun _ => R) (fun _ => N) b s F m (fun _ => ν))
    (roles holds)
    (t : (Winch.boost (.byMove ν roles holds)).Tight
      (p.resizeDock m F c L) (p.resizeDock m F c R)) :
    DMap.mk ((Winch.boost (.byMove ν roles holds)).send
      (p.resizeDock m F c L) (p.resizeDock m F c R)) =
      (p.years L).enlarge U (fun _ => L) (fun _ => N) c F m ≫
      (p.years R).shrink U (fun _ => R) (fun _ => N) c F m (fun _ => ν)

end Port

class LanceLaw : Prop where
  works {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    [S.Pulls] [U.CI] {x : Brine K S U} {T : Theme I}
    (p : Port x T) (m : T.Records) (F : Face) (c : Seal.Mode) (L N : Layout S) :
    p.Lanced m F c L N

alias Port.lanced := LanceLaw.works

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
