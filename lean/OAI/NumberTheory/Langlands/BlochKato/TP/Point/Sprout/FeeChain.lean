module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Fee

/-!
# Chain inequality, finitary version
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set Filter

variable {W : Field} {α β : Type}

def Obs.prod (A : Obs W α) (B : Obs W β) : Obs W (α ⊕ β) :=
  A.sub Sum.inl ⊓ B.sub Sum.inr

private theorem left_test {i : W.I} {T : Set ((α → W.D i) × (β → W.D i))}
    (h : Pre.stable (W.S i).M T) :
    Pre.stable (W.S i).M (Prod.fst '' T) := by
  rintro m _ ⟨_,a,rfl⟩
  exact ⟨_,h m a,rfl⟩

variable (A : Obs W α) (B : Obs W β) (T : Obs W (α ⊕ β)) {i : W.I}

private theorem small {γ δ : Type} [Finite γ] [Finite δ]
    (f : γ → α) (g : δ → β)
    (P U : Obs W γ) (Q : Obs W δ)
    (hp : T ≤ (P.sub f).sub Sum.inl)
    (hq : T ⊓ (U.sub f).sub Sum.inl ≤ (Q.sub g).sub Sum.inr)
    (na : (A.test i).Nonempty) (nb : (B.test i).Nonempty)
    (fin : read A (U.sub f) i ≠ ⊤) :
    read A (P.sub f) i + read B (Q.sub g) i ≤ read (A.prod B) T i := by
  let a := push A f
  let b := push B g
  let e := Sum.map f g
  let R := push T e
  let Z := Seed.split '' R.test i
  have st : Pre.stable (W.S i).M Z := by
    rintro m _ ⟨_,h,rfl⟩
    exact ⟨_,R.stable i m h,rfl⟩
  rw [read_sub] at fin
  have cost := (W.S i).laws.chain (a.stable i) (b.stable i) (U.stable i) st
    (na.image _) (nb.image _) fin
  rw [read_sub,read_sub]
  refine le_trans (le_trans (add_le_add ?_ ?_) cost) ?_
  · refine (W.S i).laws.mono (a.stable i) (a.stable i) (P.stable i) (left_test st)
      Subset.rfl ?_
    rintro _ ⟨_,⟨_,⟨_,h,rfl⟩,rfl⟩,rfl⟩
    exact hp i h
  · refine (W.S i).laws.mono (b.stable i) (b.stable i) (Q.stable i) ?_ Subset.rfl ?_
    · rintro m _ ⟨_,⟨hz,hu⟩,rfl⟩
      exact ⟨_,⟨st m hz,U.stable i m hu⟩,rfl⟩
    · rintro _ ⟨_,⟨⟨_,⟨_,h,rfl⟩,rfl⟩,hu⟩,rfl⟩
      exact hq i ⟨h,hu⟩
  · suffices key : read (A.prod B) (R.sub e) i ≤ read (A.prod B) T i by
      rw [read_sub] at key
      have le : (a.prod b).test i ⊆ (push (A.prod B) e).test i := by
        rintro x ⟨⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩
        refine ⟨Sum.elim y z,⟨hy,hz⟩,?_⟩
        funext j
        cases j with
        | inl k => exact congrFun ey k
        | inr k => exact congrFun ez k
      refine le_trans ?_ key
      refine (W.S i).laws.mono ((a.prod b).stable i) (Obs.stable _ i) ?_ (R.stable i)
        le (fun _ h => ⟨_,h,rfl⟩)
      exact fun m _ h => st m h
    exact read_local (fun _ h => ⟨_,h.2,rfl⟩)

private theorem big (P U : Obs W α) (Q : Obs W β)
    (hp : T ≤ P.sub Sum.inl) (hq : T ⊓ U.sub Sum.inl ≤ Q.sub Sum.inr)
    (na : (A.test i).Nonempty) (nb : (B.test i).Nonempty)
    (fin : read A U i ≠ ⊤) :
    read A P i + read B Q i ≤ read (A.prod B) T i := by
  obtain ⟨p⟩ : Nonempty (Code P) := inferInstance
  obtain ⟨q⟩ : Nonempty (Code Q) := inferInstance
  obtain ⟨u⟩ : Nonempty (Code U) := inferInstance
  rw [p.same] at hp ⊢
  rw [q.same] at hq ⊢
  rw [u.same] at hq fin
  exact small A B T (Sum.elim p.f u.f) q.f (p.test.sub Sum.inl)
    (u.test.sub Sum.inr) q.test hp hq na nb fin

theorem fee_chain (U : Obs W α)
    (ha : A.Possible) (hb : B.Possible) (fin : fee A U ≠ ⊤) :
    fee A T.left + fee B (T ⊓ U.sub Sum.inl).right ≤ fee (A.prod B) T := by
  apply le_of_tendsto_of_tendsto ((fee_limit ..).add (fee_limit ..)) (fee_limit ..)
  filter_upwards [ha,hb,(fee_limit A U).eventually_lt_const (lt_top_iff_ne_top.mpr fin)]
    with i a b lt
  rw [← mul_add]
  refine mul_le_mul_right (big A B T _ U (T ⊓ U.sub Sum.inl).right T.le_left
    (fun _ _ h => ⟨_,h,rfl⟩) a b ?_) _
  intro e
  rw [e, ENNReal.mul_top (W.pos _)] at lt
  exact lt_irrefl _ lt

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
