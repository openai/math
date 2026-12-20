module

public import OAI.NumberTheory.BSD.C10.Outer.SpoolBasic
public import OAI.NumberTheory.BSD.C10.Twins.Operators
import OAI.NumberTheory.BSD.Cat.Ultra.Wiring
import OAI.NumberTheory.BSD.Cat.External.Interchange

/-!
# Raw powers and cube structure

Using compatibility of external realization with a monoidal square.
These allow combining horizontal readings from raw masks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Spool

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.Stage.Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {C L M : Stage} {ι : Type} [C.Tensor] [L.Tensor] [M.Tensor]
variable {forget : ι → Ind} {T : Transport (fun _ : Ind => C) L}
variable {P : Carrier L M} {U : Transport (fun _ : ι => C) M}
variable {sq : Square forget (fun _ => .id C) P.F T U}
variable (S : Spool forget T P U)

@[implicit_reducible] def pow (I : Idx) (i : ι) : C.Obj :=
  tensor (fun _ : I => S.piece i)

def powBlock (I J : Idx) (i : ι) :
    S.pow I i ⊗ₒ S.pow J i ≅ₒ S.pow (I.sum J) i :=
  (tensorSum (fun _ : I ⊕ J => S.piece i)).symm

def powBraid (I J : Idx) (e : I ≃ J) (i : ι) :
    S.pow I i ≅ₒ S.pow J i :=
  tensorEquiv e (fun _ => S.piece i)

def rawBlock [T.Monoidal] (I J : Idx) (E D : T.External) (i : ι) :
    S.raw I E i ⊗ₒ S.raw J D i ≅ₒ S.raw (I.sum J) (E ⊗ₓ D) i :=
  (interchange (S.pow I i) (E.fin (forget i)) (S.pow J i) (D.fin (forget i))).trans
    ((S.powBlock I J i).tens (.refl _))

def rawPiIso (I : Idx) {κ : Type} [Finite κ] (E : κ → T.External) (i : ι) :
    S.raw I (T.pi E) i ≅ₒ C.pi (fun k => S.raw I (E k) i) :=
  (S.pow I i).tensLeft.piIso (fun k => (E k).fin (forget i))

variable [U.Monoidal]

def linkPow (I : Idx) : U.Link (S.pow I) (P.pow I) :=
  Link.tensor (fun _ : I => S.link)

theorem rel_powBlock (I J : Idx) :
    ((S.linkPow I).tens (S.linkPow J)).relIso (S.linkPow (I.sum J))
      (S.powBlock I J) (P.powBlock I J) :=
  (Link.rel_tensorSum (fun _ : I ⊕ J => S.link)).symm

theorem rel_powBraid (I J : Idx) (e : I ≃ J) :
    (S.linkPow I).relIso (S.linkPow J) (S.powBraid I J e) (P.powBraid I J e) :=
  Link.rel_tensorEquiv e (fun _ => S.link)

variable {S}

theorem Compatible.rel_rawBlock [T.Monoidal] (h : S.Compatible sq)
    (hm : sq.IsMonoidal) (I J : Idx) (E D : T.External) :
    ((S.linkRaw I E).tens (S.linkRaw J D)).relIso
      (S.linkRaw (I.sum J) (E ⊗ₓ D))
      (S.rawBlock I J E D) (P.block I J E.lim D.lim) :=
  (External.interchange (P := U) ⟨_,_,S.linkPow I⟩ ⟨_,_,S.externalLink E⟩
    ⟨_,_,S.linkPow J⟩ ⟨_,_,S.externalLink D⟩).link.trans
    ((S.rel_powBlock I J).tens
      ((h.rel_external_tens hm E D).symm.congr (fun _ => Iso.symm_refl _)))

theorem Compatible.rel_rawPiIso (h : S.Compatible sq) (I : Idx)
    {κ : Type} [Finite κ] (E : κ → T.External) :
    (S.linkRaw I (T.pi E)).relIso
      (Link.pi (fun k => S.linkRaw I (E k)))
      (S.rawPiIso I E) (P.piIso I (fun k => (E k).lim)) := by
  unfold Link.relIso
  exact Link.rel_pi_of _ _ (fun k => h.rel_rawMap I (External.eval E k))

end OAI.NumberTheory.BSD.C10.Spool
