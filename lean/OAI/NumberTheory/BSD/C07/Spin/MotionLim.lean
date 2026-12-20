module

public import OAI.NumberTheory.BSD.C07.Spin.Limits
public import OAI.NumberTheory.BSD.C07.Spin.Compose

/-!
# Limits of motions

If the functors have an accompanying system over a transport,
we can limit motions and retain validity.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07


open Transport
variable {ι : Type} {B : Stage} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {f g : AddFun B D} {F G : ∀ i, AddFun B (C i)}

section
variable [B.Tensor] [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]

/-- Accompaniment respecting pairings. -/
def KeepsPair (A : P.Accompanies f F) (H : P.Accompanies g G)
    (pair : f.Pairing f g) (pairs : ∀ i, (F i).Pairing (F i) (G i)) : Prop :=
  ∀ X Y : B.Obj, (A.app (X ⊗ₒ Y)).relIso ((A.app X).tens (H.app Y))
    (fun i => (pairs i).iso X Y) (pair.iso X Y)

variable {J : ∀ i, (C i).Obj} {j : D.Obj} (A : P.Accompanies f F) (l : P.Link J j)

/-- Lift accompanying system by spectator. -/
def liftAc : P.Accompanies (lift j f) (fun i => lift (J i) (F i)) where
  app X := l.tens (A.app X)
  rel_map h := l.rel_id.tens (A.rel_map h)

theorem keepsPair_lift [f.Monoidal] [∀ i, (F i).Monoidal] (h : A.IsMonoidal) :
    KeepsPair (liftAc A l) A (liftPair j f) (fun i => liftPair (J i) (F i)) := by
  intro X Y
  exact (l.rel_assoc (A.app X) (A.app Y)).symm.hom.comp
    (l.rel_id.tens (h.rel_tens X Y).hom)

end

namespace Motion

/-- Motion by limits. -/
def limit (A : P.Accompanies f F) (m : ∀ i, Motion (F i)) : Motion f where
  run p v := takeVoice (p := p) (fun i => (m i).run p v) (fun _ _ => A.app _)

variable {E : Geo} {p r : Set ℚ} {V : ℚ → B.Obj} {X : ℚ → ℚ → B.Obj}
variable {K : B.Scalars Kalg} {L : ∀ i, (C i).Scalars Kalg} {M : D.Scalars Kalg}
variable (A : P.Accompanies f F) (m : ∀ i, Motion (F i))

theorem ties_limit (v : GVoice V) :
    Ties E x p (fun i => (m i).run p v) ((limit A m).run p v) (fun d _ => A.app (V d)) :=
  by dsimp [limit]; exact ties_takeVoice

theorem ties_first_limit (v : GDuet X) (j) :
    Ties₂ E x j p r (fun i => ((m i).first p v).toDuet) ((limit A m).first p v).toDuet
      (fun d _ e _ => A.app (X d e)) where
  fst _ := ties_limit ..
  snd _ := { op := fun _ _ _ => A.rel_map _ }

variable {m}

theorem passenger_limit [B.Tensor] [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]
    {H : P.Accompanies g G} {pair : f.Pairing f g} {pairs : ∀ i, (F i).Pairing (F i) (G i)}
    (keeps : KeepsPair A H pair pairs)
    (hm : ∀ i, (m i).Passenger E K (pairs i)) :
    (limit A m).Passenger E K pair := by
  apply Passenger.of_voice
  intro p V v hv Y
  exact (ties_limit A m (v.push Y.tensRight)).inter
    ((ties_limit A m v).tensRight (H.app Y))
    (fun i => (hm i hv Y).voice)
    fun _ _ => (keeps _ _).hom

variable [P.Exact] [D.Strict] [MarkAPI] {u : Ultrafilter ι}

theorem valid_limit (lim : P.Limit u) (lin : P.Linear L M)
    (hm : ∀ i, (m i).Valid E K (L i)) :
    (limit A m).Valid E K M := by
  apply Valid.of_voice
  · intro p V v hv
    exact (ties_limit A m v).valid lim lin (.of_forall fun i => ((hm i).maps hv).voice)
  · intro p q V W v w s hv hw h f hf
    exact (ties_limit A m v).inter (((ties_limit A m w).shift s).mono fun ⦃d⦄ => h d)
      (fun i => ((hm i).natural_shift hv hw h hf).voice)
      fun d _ => A.rel_map (f d)

theorem concurrent_limit (lim : P.Limit u) (lin : P.Linear L M)
    {n : ∀ i, Motion (F i)}
    (hm : ∀ i, (m i).Valid E K (L i))
    (hn : ∀ i, (n i).Valid E K (L i))
    (h : ∀ i, (m i).Concurrent (n i) E K (L i)) :
    (limit A m).Concurrent (limit A n) E K M := by
  apply Concurrent.of_comm (valid_limit A lim lin hm) (valid_limit A lim lin hn)
  intro p r X u hu d d' e e' s t hd hd' he he' hs ht
  constructor
  exact (((ties_limit A m (u.va e')).op hd hd' hs).comp
    ((ties_limit A n (u.vb d)).op he he' ht)).congr_eq
    (((ties_limit A n (u.vb d')).op he he' ht).comp
      ((ties_limit A m (u.va e)).op hd hd' hs))
    fun i => (h i hu).duet.comm hd hd' he he' hs ht

end Motion
end OAI.NumberTheory.BSD.Spin
