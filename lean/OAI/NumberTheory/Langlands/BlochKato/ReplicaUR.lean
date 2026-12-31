module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegreeAPI
public import OAI.NumberTheory.Langlands.UltraRealization.Recovery
import OAI.NumberTheory.Langlands.BlochKato.Both
import Mathlib.Data.Fintype.BigOperators

/-!
# Recovery interface with replica realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {K : LabelKit} [ReplicaAPI]

def repUR (d : PosReal) (G : Geo K) (A : Lab K) :
    UltraRealization UFrame.omega (State (replica d G) A) (fun n => State G (rep n A)) where
  scale := repScale d
  rep := repRealizer
  pos := repScale_pos d
  tendsto_dist x y := (repTo_realizer x).dist (repTo_realizer y)

@[simp] theorem repUR_scale (d) (G : Geo K) (A) : (repUR d G A).scale = repScale d := rfl

variable {d : PosReal} {G : Geo K} {A : Lab K}

theorem repUR_realizes {u x} : (repUR d G A).Realizes u x ↔ RepTo u x :=
  (repTo_realizer x).iff_dist.symm

theorem RepRecovers.ur {f g} (h : RepRecovers f g) : (repUR d G A).Recovers g f 0 where
  M x _ ht := by
    simp only [repUR_scale, Pi.zero_apply, sub_zero]
    exact h.tendsto_M (repTo_realizer x) ht
  prox x _ ht := repUR_realizes.mpr (h.repTo_prox (repTo_realizer x) ht)

variable [IsCone G] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI]

omit [ReplicaAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] in
private theorem testLaw {T : Test G} (h : T.Law) : (T.repl d).Law :=
  ⟨fun i => ReplicaInteractionAPI.repl_law (h.law i), h.nonneg⟩

theorem ReplicaGradesAPI.recovers_augPair
    {D : Grades G} (hD : D.Law) {T U : Test G} (hT : T.Law) (hU : U.Law)
    (h : D.h.Admits T) (k : D.v.Admits U)
    {u : ∀ n, T.Refs (rep n A)} {v : ∀ n, U.Refs (rep n A)}
    {z} (hz : T.RepRefs u z) {w} (hw : U.RepRefs v w) :
    (repUR d G A).RecoversPair ((D.repl d).aug (T.repl d) (U.repl d) z w)
      (fun n => D.aug T U (u n) (v n)) 0 0 := by
  have hh : D.h.Replicates (D.repl d).h := ReplicaFamilyAPI.repl hD.h
  have hv : D.v.Replicates (D.repl d).v := ReplicaFamilyAPI.repl hD.v
  refine ⟨(ReplicaFamilyAPI.recovers_aug hh hT h hz).ur,
    (ReplicaFamilyAPI.recovers_aug hv hU k hw).ur, ?_⟩
  intro a b ha hb
  rw [(ReplicaFamilyAPI.admits hh hT h).aug_mix (ReplicaFamilyAPI.admits hv hU k)
    (testLaw hT) (testLaw hU) ha hb]
  simp only [h.aug_mix k hT hU ha hb, Pi.zero_apply, mul_zero, add_zero]
  let r : ((T.both U a b).repl d).Refs A
    | .inl i => z i
    | .inr i => w i
  have hr : (T.both U a b).RepRefs (fun n => T.bothRefs U a b (u n) (v n)) r := by
    rintro (i | i)
    · exact hz i
    · exact hw i
  have e : ((T.repl d).both (U.repl d) a b).value ((T.repl d).bothRefs (U.repl d) a b z w) =
      ((T.both U a b).repl d).value r := by
    funext x
    unfold Test.value
    change ∑ _ : T.ι ⊕ U.ι, _ = ∑ _ : T.ι ⊕ U.ι, _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  rw [Family.aug, e]
  exact (ReplicaFamilyAPI.recovers_aug (ReplicaGradesAPI.mix hD a b)
    (hT.both hU ha.le hb.le) (h.mix k ha hb) hr).ur

end OAI.NumberTheory.Langlands.BlochKato
