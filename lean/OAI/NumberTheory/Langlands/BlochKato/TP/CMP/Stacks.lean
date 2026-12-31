module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library

/-!
# The short-fan stack of tails
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
noncomputable section

open DC Function

variable {R : Type} [Ring R] {S : Finset VPlace} {h : ℝ}

lemma Scene.hasPlace (c : Scene S h) : S.Nonempty := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace ℚ))
  exact ⟨_, c.arch v⟩

/-- Lift a depth schedule on S to a depth vector. -/
lemma Here.liftDepth (t : ↥S → ℝ) :
    ∃ d, Here S d ∧ charge d = ∑ i, t i ∧ t = fun v : ↥S => d v := by
  classical
  refine ⟨∑ i : ↥S, Finsupp.single i.val (t i), ?_, by simp, ?_⟩
  · intro v hv
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ =>
      Finsupp.single_eq_of_ne (show v ≠ i.val from by rintro rfl; exact hv i.property)
  · funext v
    rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single v]
    · rw [Finsupp.single_eq_same]
    intro i h
    exact Finsupp.single_eq_of_ne (show v.val ≠ i.val from
      fun e => h (Subtype.ext e.symm))

namespace Album.Library

variable {W : Nominal R} {B : Album W} {M : Coef} {a : Dye M}
  (L : B.Library) (c : Scene S h) (g : a.Good S)

lemma collect_mkP (D : ShortFan h) (t) (x) :
    (L.net c g).collect.app ⟨D,t⟩ x =
      (B.curve M D.val.test).mkP S ((B.fil M D.val.test).mer S)
        (fun v => (x v).val) := by
  classical
  rw [Net.collect_apply]
  change ∑ i : ↥S,
    (B.curve M D.val.test).mkP S ((B.fil M D.val.test).mer S)
      ((LinearMap.single R (fun i : ↥S => (B.curve M D.val.test).L i) i) (x i).val) = _
  rw [← map_sum]
  congr 1
  funext i
  rw [Finset.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro j ne; simp [Ne.symm ne]

lemma collect_stack (D : ShortFan h) (d : Holes) :
    (L.net c g).collect.app ⟨D,fun v => d v⟩ =
      (B.fil M D.val.test).stack S ((B.fil M D.val.test).mer S) d :=
  LinearMap.ext (L.collect_mkP c g D (fun v => d v))

lemma injective_collect (D : ShortFan h) :
    ∃ t, Injective ((L.net c g).collect.app ⟨D,t⟩) := by
  obtain ⟨v,hv⟩ := c.hasPlace
  obtain ⟨r,H⟩ := (L.good M D.val.test).rates
  let d : Holes := Finsupp.single v r
  refine ⟨fun i => d i, ?_⟩
  rw [collect_stack]
  apply Curve.Fil.stack_inj _ rfl _ (H.cold d (charge_single _ _).ge)
  intro w hw
  exact Finsupp.single_eq_of_ne (show w ≠ v from by rintro rfl; exact hw hv)

end Album.Library

namespace Album.Library

variable {E : Point} {W : Nominal E.R} {B : Album W} {L : B.Library}
  {b : ℕ → ℝ} {M : Coef} {a : Dye M}

lemma green (book : L.Book) (cubes : L.Cubes b) (c : Scene S h) (g : a.Good S) :
    (L.net c g).Green b where
  deep v := {
    inserts := (cubes.opens c g).vaultInserts v
    forward := (book.chapter c g).forward v
    backward := (book.chapter c g).backward v
    lift := (book.chapter c g).lift v
  }
  stone D := book.p_stone S M D.val
  tailStone i D t := book.tailStone M D.val i t
  finite := by
    rintro ⟨D,t⟩
    obtain ⟨d,p,_,rfl⟩ := Here.liftDepth t
    rw [collect_stack]
    exact (book.chapter c g).finite D D.property d p
  injective := L.injective_collect c g
  separated i D := by
    refine eq_bot_iff.mpr (fun x hx => ?_)
    exact (L.good M D.val.test).sep i x ((Submodule.mem_iInf _).mp hx)

end Album.Library

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
