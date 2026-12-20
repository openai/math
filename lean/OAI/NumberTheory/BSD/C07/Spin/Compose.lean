module

public import OAI.NumberTheory.BSD.C07.Spin.Action
public import OAI.NumberTheory.BSD.C07.Spin.Lift

/-!
# Composition and transport of motions
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {C D B : Stage} {E : Geo}

namespace Motion

variable {F F' : AddFun C D} {G : AddFun D B}

def comp (n : Motion G) (m : Motion F) : Motion (G.comp F) where
  run p v := n.run p (m.play p v)

/-- Transport a motion across a natural iso. -/
def rebase (m : Motion F) (η : F.NatIso F') : Motion F' where
  run p v := (m.run p v).changeObj (fun _ => η.app _)

variable {m m' : Motion F} {n n' : Motion G}

section
variable {K : C.Scalars Kalg} {L : D.Scalars Kalg} {M : B.Scalars Kalg}

theorem Valid.comp (hn : n.Valid E L M) (hm : m.Valid E K L) :
    (n.comp m).Valid E K M where
  maps hv := hn.maps (hm.maps hv)
  natural_shift hv hw h _ hf :=
    hn.natural_shift (hm.maps hv) (hm.maps hw) h (hm.natural_shift hv hw h hf)

theorem Concurrent.comp (hn : n.Concurrent n' E L M) (hm : m.Concurrent m' E K L) :
    (n.comp m).Concurrent (n'.comp m') E K M :=
  fun hu => hn (hm hu)

end

theorem Passenger.comp [C.Tensor] [D.Tensor] [B.Tensor] [C.TensorFlat] [D.TensorFlat]
    {K : C.KLin Kalg} {L : D.KLin Kalg} {M : B.Scalars Kalg}
    {F₀ : AddFun C D} {G₀ : AddFun D B} {P : F.Pairing F F₀} {Q : G.Pairing G G₀}
    (hn : n.Passenger E L.toScalars Q) (hm : m.Passenger E K.toScalars P)
    (vn : n.Valid E L.toScalars M) (vm : m.Valid E K.toScalars L.toScalars) :
    (n.comp m).Passenger E K.toScalars (Q.comp P) := by
  intro p X v hv Y
  exact (hn (vm.maps hv) (F₀.obj Y)).comp
    (vn.natural (vm.maps (hv.push (K.tensRight_linear Y)))
      ((vm.maps hv).push (L.tensRight_linear (F₀.obj Y)))
      (Set.Subset.refl p) (hm hv Y))

variable {K : C.Scalars Kalg} {L : D.Scalars Kalg}

theorem Concurrent.of_comm (hm : m.Valid E K L) (hm' : m'.Valid E K L)
    (comm : ∀ {p r} {X : ℚ → ℚ → C.Obj} {u : GDuet X}, u.Valid E K x x p r →
      ∀ {d d' e e' s t}, d ∈ p → d' ∈ p → e ∈ r → e' ∈ r →
      s ∈ marks E (x.w (d'-d)) → t ∈ marks E (x.w (e'-e)) →
      Sq ((m.run p (u.va e)).op d d' s) ((m.run p (u.va e')).op d d' s)
        ((m'.run r (u.vb d)).op e e' t) ((m'.run r (u.vb d')).op e e' t)) :
    m.Concurrent m' E K L :=
  fun hu => .mk' hu.duet.pne hu.duet.qne
    (fun _ he => hm.maps (hu.va he))
    (fun _ hd => hm'.maps (hu.vb hd))
    fun hd hd' he he' hs ht => (comm hu hd hd' he he' hs ht).w

variable {p r : Set ℚ} {V : ℚ → C.Obj} {X : ℚ → ℚ → C.Obj}

variable (m) in
theorem inter_rebase (η : F.NatIso F') (v : GVoice V) :
    (m.run p v).Intertwines ((m.rebase η).run p v) E x p (fun d => (η.app (V d)).hom) :=
  Voice.inter_changeObj ..

variable (m) in
theorem inter_first_rebase (η : F.NatIso F') (u : GDuet X) {j} :
    (m.first p u).toDuet.Intertwines ((m.rebase η).first p u).toDuet
      E x j p r (fun d e => (η.app (X d e)).hom) where
  a _ := m.inter_rebase η _
  b _ := Voice.inter_push _ η

theorem Valid.rebase [MarkAPI] (hm : m.Valid E K L) (η : F.NatIso F') :
    (m.rebase η).Valid E K L := by
  apply Valid.of_voice
  · intro p V v hv
    exact (hm.maps hv).voice.of_intertwines (m.inter_rebase η v) fun _ _ => (η.app _).bijective
  · intro p q V W v w s hv hw h f hf
    exact (hm.natural_shift hv hw h hf).voice.transfer (m.inter_rebase η v)
      (((m.inter_rebase η w).shift s).mono fun ⦃d⦄ => h d)
      (fun _ _ => (η.app _).bijective.2)
      fun _ _ => η.sq _

theorem Concurrent.rebase [MarkAPI] (h : m.Concurrent m' E K L)
    (hm : m.Valid E K L) (hm' : m'.Valid E K L) (η : F.NatIso F') :
    (m.rebase η).Concurrent (m'.rebase η) E K L := by
  apply Concurrent.of_comm (hm.rebase η) (hm'.rebase η)
  intro p r X u hu d d' e e' s t hd hd' he he' hs ht
  have v : ((m.rebase η).both (m'.rebase η) p r u).toDuet.Valid E L x x p r :=
    (h hu).duet.of_intertwines
      ⟨fun _ => m.inter_rebase η _, fun _ => m'.inter_rebase η _⟩
      fun _ _ _ _ => (η.app _).bijective
  exact ⟨v.comm hd hd' he he' hs ht⟩

theorem Passenger.rebase [C.Tensor] [D.Tensor]
    {F₀ F₀' : AddFun C D} {P : F.Pairing F F₀} {P' : F'.Pairing F' F₀'}
    (hm : m.Passenger E K P)
    {η : F.NatIso F'} {η₀ : F₀.NatIso F₀'} (hover : Over η η₀ P P') :
    (m.rebase η).Passenger E K P' := by
  apply Passenger.of_voice
  intro p V v hv Y
  refine (hm hv Y).voice.transfer (m.inter_rebase η _) ?_
    (fun _ _ => (η.app _).bijective.2) (fun _ _ => hover _ Y)
  intro _ hd _ hd' _ hs
  exact ((m.inter_rebase η v |>.sq hd hd' hs).tens (.hid _)).w

end Motion
end OAI.NumberTheory.BSD.Spin
