module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Flat

/-!
# Padding through flattened limit

The provider interface.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet Coh Diag Filter
universe u v

/-- Bottom, top, meet. -/
structure MeetCuts {C : Sheet} (r : C.Cut → Prop) (x : C.Cut) : Prop where
  bot : r ⊥
  top : r x
  inf {a b} : r a → r b → r (a ⊓ b)

def Distinguish.Meets {C : Sheet} [C.Tensor] {X : C.Ob} (R : Distinguish X) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] A,
    MeetCuts (R I A) A.total.full

class PadLimitService : Prop where
  padded [UPTheory]
    {ι : Type u} {κ : ι → Type v} {Ω : Type v}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
    {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)}
    [FreeUl U] [∀ i, FreeUl (S i)] {z : ∀ i, κ i → Ω}
    {W T : Coh} [W.Here] [T.Here]
    {X : ι → Coh} {D : Coh} [∀ i, (X i).Here] [D.Here]
    {F : W.Strong T}
    {K : ∀ i, Joint (S i) T (X i)}
    {L : Limit U X D} {l : L.g.UPLink}
    {N : Joint (fubiniOn U S z) T D}
    {ν : Limit.Flatten z (fun _ => T) K L N}
    {G : QGroup} {Φ : CoreAction W G}
    {M : ∀ i, Rig F (K i) Φ} {M' : Rig F N Φ} (hm : Rig.Flat ν M M')
    {P : Type} {r : ∀ i, Realize G F (K i) P} {r' : Realize G F N P}
    (hv : ∀ i, (r i).Valid (l.src i))
    (hv' : r'.Valid l.tgt) (hf : Flat ν r l r')
    {R : ∀ i, Distinguish (l.src i)} {R' : Distinguish l.tgt}
    (hp : ∀ i, (r i).Padded (M i) (l.src i) (R i))
    (hR : ∀ i, (R i).Meets)
    (hr : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (m : I → WaveMode G Ω P)
      {k} {a : ∀ i, ((l.src i).word I).Col} {A : (l.tgt.word I).Col} {y},
      (Finset.univ.ten (fun _ : I => l)).Col k a A → R' I A y →
      ∃ x, Deg.Recover U k.Cut
        (fun i => (X i).D ((X i).amp (a i) ((r i).wordObj (fun j => (m j).comp (z i)))))
        (D.D (D.amp A (r'.wordObj m))) x y ∧
        (∀ᶠ i in U, R i I (a i) (x i))) :
    r'.Padded M' l.tgt R'

end OAI.NumberTheory.BSD.RADCOM.Realize
