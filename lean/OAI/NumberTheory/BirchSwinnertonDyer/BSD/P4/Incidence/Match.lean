module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Braid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Deck

/-!
# Matching

Comaximality away from matches and two triangles within each matched pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot Grid
open scoped Cut

open RefinesPole
variable {C : Type*} [Category* C] [Abelian C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {I P : Type} [Fintype I] [LinearOrder I]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {F : Sh I (Twist I P Seam) C} {ps : List (Cut (Twist I P Seam))}
variable {X Z : Cut Pole} {x y z : I} {E G : Cut Seam} {δ : ℝ} {p : Nat.Primes}

local notation "T" => Twist I P Seam

def lift (P : Type) [AddCommGroup P] [PartialOrder P] [HasOrdinary P]
    (X : Cut Pole) : Cut P :=
  ⟨ordinary P X.val, map_nonneg _ X.2⟩


lemma no_pair (h : Deck F) {a b : Cut P} (n : apart a.val b.val)
    (ka : Killed (QSlot F ps) (unaryCut x a))
    (kb : Killed (QSlot F ps) (unaryCut x b)) :
    Killed (QSlot F ps) 0 := by
  intro d
  have := (h.unit_apart n kb).inc_iso (d - (0 : Cut T).val)
  rw [← cancel_epi (inc _ (unaryCut x a) _), ka _, zero_comp, zero_comp]

private lemma miss (h : Deck F) {a b : Cut Seam} (ha : a.val.Compact) (hb : b.val.Compact)
    (n : x ≠ z) (m : Dry Z a b)
    (kz : Killed (QSlot F ps) (unaryCut z (lift P Z)))
    (ka : Killed (QSlot F ps) (seamCut x z a))
    (kb : Killed (QSlot F ps) (seamCut x z b)) :
    Killed (QSlot F ps) 0 := by
  obtain ⟨e,g,l,u⟩ := m
  apply no_pair h (a := lift P g) (apart_ordinary l) _ kz
  exact h.killed_rule (.costEdges n ha hb e ⟨_,rfl,u⟩) ka kb

private lemma glue_cells (h : Deck F) (n : x ≠ z)
    (Zmem : unaryCut z (lift P Z) ∈ ps)
    {A : Type} [Fintype A] (r : A → Cut Seam) (c : ∀ i, (r i).val.Compact)
    (dry : Pairwise (fun i j => Dry Z (r i) (r j)))
    (g : Cut T)
    (k : ∀ i, Killed (QSlot F (seamCut x z (r i)::ps)) g) :
    Killed (QSlot F (seamCut x z (∑ i, r i)::ps)) g := by
  rw [show (seamCut x z (∑ i, r i) : Cut T) = ∑ i, seamCut x z (r i) by
    let m : Cut Seam →+ Cut T := {
      toFun := seamCut x z
      map_zero' := Subtype.ext (map_zero (Twist.pairHom x z))
      map_add' := fun _ _ => Subtype.ext (map_add (Twist.pairHom x z) _ _) }
    exact map_sum m _ _]
  apply glue_sum _ _ (fun i _ => k i)
  intro i j ne
  exact miss h (c i) (c j) n (dry ne)
    (killed _ (by simp [Zmem]))
    (killed _ List.mem_cons_self)
    (killed _ (by simp))

lemma match_braid (h : Deck F) (xy : x ≠ y) (xz : x ≠ z) (zy : z ≠ y)
    (cE : E.val.Compact) (cG : G.val.Compact)
    (Zmem : unaryCut z (lift P Z) ∈ ps)
    (Emem : seamCut x y E ∈ ps)
    (b : Braid X E G Z δ) :
    ∃ R S, Thick X Z δ R ∧ Thick X Z δ S ∧
      Killed (QSlot F (seamCut x z R::seamCut x z S::ps)) (seamCut x y G) := by
  obtain ⟨A,f,r,s,cr,cs,R,S,u,v,w,t⟩ := b
  refine ⟨_, _, R, S, ?_⟩
  apply glue_cells h xz (List.mem_cons_of_mem _ Zmem) _ cr u
  intro i
  refine Killed.res ?_ (killed_of_subset _ (List.Perm.swap ..).subset)
  apply glue_cells h xz (List.mem_cons_of_mem _ Zmem) _ cs v
  intro j
  by_cases eq : i = j
  · subst j
    obtain ⟨Q,cQ,t₁,t₂⟩ := t i
    apply h.killed_rule (.triangle xz.symm zy xy (cEdges.rev (cs i)) cQ cG t₂)
    · rw [seamCut_rev]
      exact killed _ List.mem_cons_self
    · exact h.killed_rule (.triangle xz xy zy (cr i) cE cQ t₁)
        (killed _ (by simp)) (killed _ (by simp [Emem]))
  · exact (miss h (cr i) (cs j) xz (w eq)
      (killed _ (by simp [Zmem])) (killed _ (by simp)) (killed _ List.mem_cons_self)).mono
      (seamCut _ _ _).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
