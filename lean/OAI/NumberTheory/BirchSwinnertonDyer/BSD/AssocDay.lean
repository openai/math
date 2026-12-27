module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AssocSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Coherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.FrameRepVec

/-!
# Day rebasing at represented twists
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

universe h

variable {A B C D E H : Type*} [Category.{h} A] [Preadditive A]
  [Category.{h} B] [Preadditive B]
  [Category.{h} C] [Preadditive C]
  [Category.{h} D] [Preadditive D]
  [Category.{h} E] [Preadditive E]
  [Category.{h} H] [Preadditive H]
variable {μ : BiAdd A B D}
variable {ν : BiAdd B C E}
variable {ξ : BiAdd D C H}
variable {ζ : BiAdd A E H}
variable {σ : μ.Assoc ν ξ ζ}
variable {A' B' C' D' E' H' : Type*} [Category.{h} A'] [Preadditive A']
  [Category.{h} B'] [Preadditive B']
  [Category.{h} C'] [Preadditive C']
  [Category.{h} D'] [Preadditive D']
  [Category.{h} E'] [Preadditive E']
  [Category.{h} H'] [Preadditive H']
variable {μ' : BiAdd A' B' D'}
variable {ν' : BiAdd B' C' E'}
variable {ξ' : BiAdd D' C' H'}
variable {ζ' : BiAdd A' E' H'}
variable {σ' : μ'.Assoc ν' ξ' ζ'}
variable {i : A ⥤ A' } [i.Additive]
variable {j : B ⥤ B' } [j.Additive]
variable {k : C ⥤ C' } [k.Additive]
variable {m : D ⥤ D' } [m.Additive]
variable {n : E ⥤ E' } [n.Additive]
variable {o : H ⥤ H' } [o.Additive]
variable {eμ : μ.Compare μ' i j m}
variable {eν : ν.Compare ν' j k n}
variable {eξ : ξ.Compare ξ' m k o}
variable {eζ : ζ.Compare ζ' i n o}


namespace SharedCat.BiAdd.Compare

lemma Coherent.day_at (h : eμ.Coherent eν eξ eζ σ σ')
    {X : Obj A} {Y : Obj B} {Z : Obj C}
    (hx : (reps A).essImage X) (hy : (reps B).essImage Y) (hz : (reps C).essImage Z) :
    eμ.day.CoherentAt eν.day eξ.day eζ.day σ.day σ'.day X Y Z := by
  obtain ⟨a,⟨hx⟩⟩ := hx
  obtain ⟨b,⟨hy⟩⟩ := hy
  obtain ⟨c,⟨hz⟩⟩ := hz
  let r : RepBy X a := ⟨hx.symm⟩
  let s : RepBy Y b := ⟨hy.symm⟩
  let t : RepBy Z c := ⟨hz.symm⟩
  apply (((r.change i).rel_assoc (s.change j) σ' (t.change k)).comp
    (((RepBy.Rel.id (r.change i)).day ζ' (s.rel_compare t eν)).comp
      (r.rel_compare (s.day t ν) eζ))).inject
  rw [h]
  exact ((r.rel_compare s eμ).day ξ' (RepBy.Rel.id (t.change k))).comp
    (((r.day s μ).rel_compare t eξ).comp ((r.rel_assoc s σ t).change o))

end SharedCat.BiAdd.Compare

namespace P2.Stack

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {M : Type*} [Finite M] [LinearOrder M]
  {L : Type*} [AddCommGroup L] [Preorder L] [IsOrderedAddMonoid L]
variable {N : Type*} [Finite N] [LinearOrder N]
  {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]
variable {O : Type*} [Finite O] [LinearOrder O]
  {Λ : Type*} [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]
variable {τ : TMap₂ T U L}
variable {υ : TMap₂ U V R}
variable {δ : TMap₂ L V Λ}
variable {ε : TMap₂ T R Λ}
variable {X : Sh I T (Obj A)}
variable {Y : Sh J U (Obj B)}
variable {Z : Sh K V (Obj C)}
variable {P : Sh M L (Obj D)}
variable {Q : Sh N R (Obj E)}
variable {W : Sh O Λ (Obj H)}
variable {SL : Stack μ.day τ X Y P}
variable {SR : Stack ν.day υ Y Z Q}
variable {DL : Stack ξ.day δ P Z W}
variable {DR : Stack ζ.day ε X Q W}
variable {X' : Sh I T (Obj A')}
variable {Y' : Sh J U (Obj B')}
variable {Z' : Sh K V (Obj C')}
variable {P' : Sh M L (Obj D')}
variable {Q' : Sh N R (Obj E')}
variable {W' : Sh O Λ (Obj H')}
variable {SL' : Stack μ'.day τ X' Y' P'}
variable {SR' : Stack ν'.day υ Y' Z' Q'}
variable {DL' : Stack ξ'.day δ P' Z' W'}
variable {DR' : Stack ζ'.day ε X' Q' W'}
variable {ix : Txn (Obj.change i) (TMap.id T) X X'}
variable {iy : Txn (Obj.change j) (TMap.id U) Y Y'}
variable {iz : Txn (Obj.change k) (TMap.id V) Z Z'}
variable {ip : Txn (Obj.change m) (TMap.id L) P P'}
variable {iq : Txn (Obj.change n) (TMap.id R) Q Q'}
variable {iw : Txn (Obj.change o) (TMap.id Λ) W W'}

lemma AssocAt.rebase_day {x : T} {y : U} {z : V}
    (a : SL.AssocAt SR DL DR σ.day x y z)
    (hμ : SL.Square SL' ix iy ip eμ.day)
    (hν : SR.Square SR' iy iz iq eν.day)
    (hξ : DL.Square DL' ip iz iw eξ.day)
    (hζ : DR.Square DR' ix iq iw eζ.day)
    (h : eμ.Coherent eν eξ eζ σ σ')
    (hx : (reps A).essImage ((Γ X).obj x))
    (hy : (reps B).essImage ((Γ Y).obj y))
    (hz : (reps C).essImage ((Γ Z).obj z)) :
    SL'.AssocAt SR' DL' DR' σ'.day x y z :=
  a.rebase hμ hν hξ hζ (h.day_at hx hy hz)

end P2.Stack

namespace SharedCat.BiAdd.Assoc

variable [HasVectors A]
variable [HasVectors B]
variable [HasVectors C]
variable [HasVectors D]
variable [HasVectors E]
variable [HasVectors H]
variable [Vec.Prod μ]
variable [Vec.Prod ν]
variable [Vec.Prod ξ]
variable [Vec.Prod ζ]


open RepBy

lemma Pointed.day (h : σ.Pointed) : σ.day.Pointed :=
  ((((RelVec.one A).prod μ (RelVec.one B)).prod ξ (RelVec.one C)).ap
    (rel_assoc _ _ σ _)).eq
    ((RelVec.one A).prod ζ ((RelVec.one B).prod ν (RelVec.one C))) h

end SharedCat.BiAdd.Assoc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
