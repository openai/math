module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Assoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAddMatch

/-!
# Associativity passes through squares
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory Limits Filter SharedCat

namespace SharedCat.BiAdd.Compare

variable {A B C D E H : Type*} [Category* A] [Preadditive A]
  [Category* B] [Preadditive B]
  [Category* C] [Preadditive C]
  [Category* D] [Preadditive D]
  [Category* E] [Preadditive E]
  [Category* H] [Preadditive H]
variable {μ : BiAdd A B D}
variable {ν : BiAdd B C E}
variable {ξ : BiAdd D C H}
variable {ζ : BiAdd A E H}
variable {σ : μ.Assoc ν ξ ζ}
variable {A' B' C' D' E' H' : Type*} [Category* A'] [Preadditive A']
  [Category* B'] [Preadditive B']
  [Category* C'] [Preadditive C']
  [Category* D'] [Preadditive D']
  [Category* E'] [Preadditive E']
  [Category* H'] [Preadditive H']
variable {μ' : BiAdd A' B' D'}
variable {ν' : BiAdd B' C' E'}
variable {ξ' : BiAdd D' C' H'}
variable {ζ' : BiAdd A' E' H'}
variable {σ' : μ'.Assoc ν' ξ' ζ'}
variable {i : A ⥤ A' }
variable {j : B ⥤ B' }
variable {k : C ⥤ C' }
variable {m : D ⥤ D' }
variable {n : E ⥤ E' }
variable {o : H ⥤ H' }
variable {eμ : μ.Compare μ' i j m}
variable {eν : ν.Compare ν' j k n}
variable {eξ : ξ.Compare ξ' m k o}
variable {eζ : ζ.Compare ζ' i n o}


/-- Compatibility of comparisons with associativity at one triple of objects. -/
def CoherentAt
    (eμ : μ.Compare μ' i j m)
    (eν : ν.Compare ν' j k n)
    (eξ : ξ.Compare ξ' m k o)
    (eζ : ζ.Compare ζ' i n o)
    (σ : μ.Assoc ν ξ ζ) (σ' : μ'.Assoc ν' ξ' ζ')
    (a : A) (b : B) (c : C) : Prop :=
  (σ'.app _ _ _).hom ≫ ζ'.map (𝟙 _) (eν.app b c).hom ≫ (eζ.app a (ν.obj b c)).hom =
    ξ'.map (eμ.app a b).hom (𝟙 _) ≫ (eξ.app (μ.obj a b) c).hom ≫ o.map (σ.app a b c).hom

variable {a : A} {b : B} {c : C}

lemma Coherent.at_triple (h : eμ.Coherent eν eξ eζ σ σ') :
    eμ.CoherentAt eν eξ eζ σ σ' a b c :=
  h a b c

lemma CoherentAt.tracks {x : A'} {y : B'} {z : C'}
    (h : eμ.CoherentAt eν eξ eζ σ σ' a b c)
    (u : x ≅ i.obj a) (v : y ≅ j.obj b) (w : z ≅ k.obj c) :
    Tracks (eξ.pair (eμ.pair u v) w) (eζ.pair u (eν.pair v w))
      (σ.app a b c).hom (σ'.app x y z).hom := by
  -- As in Coherent.tracks
  simp only [Tracks, pair, Iso.trans_hom, iso_hom]
  conv_lhs =>
    rw [← Category.comp_id u.hom, ζ'.map_comp, Category.assoc, ← σ'.naturality_assoc, h]
  rw [comp_map_assoc, Category.comp_id]
  simp only [Category.assoc]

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
variable {A B C D E H : Type*} [Category* A] [Abelian A]
  [Category* B] [Abelian B]
  [Category* C] [Abelian C]
  [Category* D] [Abelian D]
  [Category* E] [Abelian E]
  [Category* H] [Abelian H]
variable {μ : BiAdd A B D}
variable {ν : BiAdd B C E}
variable {ξ : BiAdd D C H}
variable {ζ : BiAdd A E H}
variable {σ : μ.Assoc ν ξ ζ}
variable {X : Sh I T A}
variable {Y : Sh J U B}
variable {Z : Sh K V C}
variable {P : Sh M L D}
variable {Q : Sh N R E}
variable {W : Sh O Λ H}
variable {SL : Stack μ τ X Y P}
variable {SR : Stack ν υ Y Z Q}
variable {DL : Stack ξ δ P Z W}
variable {DR : Stack ζ ε X Q W}
variable {A' B' C' D' E' H' : Type*} [Category* A'] [Abelian A']
  [Category* B'] [Abelian B']
  [Category* C'] [Abelian C']
  [Category* D'] [Abelian D']
  [Category* E'] [Abelian E']
  [Category* H'] [Abelian H']
variable {μ' : BiAdd A' B' D'}
variable {ν' : BiAdd B' C' E'}
variable {ξ' : BiAdd D' C' H'}
variable {ζ' : BiAdd A' E' H'}
variable {σ' : μ'.Assoc ν' ξ' ζ'}
variable {X' : Sh I T A'}
variable {Y' : Sh J U B'}
variable {Z' : Sh K V C'}
variable {P' : Sh M L D'}
variable {Q' : Sh N R E'}
variable {W' : Sh O Λ H'}
variable {SL' : Stack μ' τ X' Y' P'}
variable {SR' : Stack ν' υ Y' Z' Q'}
variable {DL' : Stack ξ' δ P' Z' W'}
variable {DR' : Stack ζ' ε X' Q' W'}
variable {i : A ⥤ A' }
variable {j : B ⥤ B' }
variable {k : C ⥤ C' }
variable {m : D ⥤ D' }
variable {n : E ⥤ E' }
variable {o : H ⥤ H' }
variable {eμ : μ.Compare μ' i j m}
variable {eν : ν.Compare ν' j k n}
variable {eξ : ξ.Compare ξ' m k o}
variable {eζ : ζ.Compare ζ' i n o}
variable {ix : Txn i (TMap.id T) X X'}
variable {iy : Txn j (TMap.id U) Y Y'}
variable {iz : Txn k (TMap.id V) Z Z'}
variable {ip : Txn m (TMap.id L) P P'}
variable {iq : Txn n (TMap.id R) Q Q'}
variable {iw : Txn o (TMap.id Λ) W W'}


set_option backward.isDefEq.respectTransparency false in
lemma Square.tracks (h : SL.Square SL' ix iy ip eμ) (x : T) (y : U) :
    Tracks (eμ.pair (ix.app x).symm (iy.app y).symm) (ip.app (τ x y)).symm
      (SL.app x y).hom (SL'.app x y).hom := by
  simp only [Tracks, BiAdd.Compare.pair, Iso.trans_hom, Iso.symm_hom]
  erw [← cancel_epi (μ'.iso (ix.app x) (iy.app y)).hom, BiAdd.iso_hom,
    h.comm_assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
    BiAdd.iso_hom, Iso.symm_hom, Iso.symm_hom, μ'.comp_map_assoc,
    Iso.hom_inv_id, Iso.hom_inv_id, μ'.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma tracks_map {x y : Λ} (a : x ≤ y) :
    Tracks (iw.app x).symm (iw.app y).symm
      ((Γ W).map (homOfLE a)) ((Γ W').map (homOfLE a)) :=
  iw.inv_naturality a

lemma AssocAt.rebase {x : T} {y : U} {z : V}
    (a : SL.AssocAt SR DL DR σ x y z)
    (hμ : SL.Square SL' ix iy ip eμ)
    (hν : SR.Square SR' iy iz iq eν)
    (hξ : DL.Square DL' ip iz iw eξ)
    (hζ : DR.Square DR' ix iq iw eζ)
    (h : eμ.CoherentAt eν eξ eζ σ σ' ((Γ X).obj x) ((Γ Y).obj y) ((Γ Z).obj z)) :
    SL'.AssocAt SR' DL' DR' σ' x y z := by
  refine ⟨a.twist, ?_⟩
  exact Tracks.eq
    ((eξ.tracks (hμ.tracks x y) (Tracks.id (iz.app z).symm)).comp
      ((hξ.tracks _ _).comp (tracks_map a.twist.le)))
    ((h.tracks _ _ _).comp
      ((eζ.tracks (Tracks.id (ix.app x).symm) (hν.tracks y z)).comp
        (hζ.tracks _ _)))
    a.comm

end P2.Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
