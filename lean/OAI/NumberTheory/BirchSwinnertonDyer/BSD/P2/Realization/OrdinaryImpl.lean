module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WindowPort.Receives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GridOrd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.JumpPatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalOrd

/-! # Ordinary broadcasts by unary detection -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization
open P3 Jump Grid SharedCat QSlot
open scoped NNReal Cut

variable {R : Realization} [R.World] {p : Nat.Primes}

namespace WindowPort

section

variable {I : Type} [Subsingleton I] {i : I} {d : ℝ≥0}
  {L : Type*} [AddCommGroup L] [Lattice L] [IsOrderedAddMonoid L] [HasOrdinary L]

private lemma pinned (q : Endpt p d) :
    Pinned (.finite (ratPlace p)) [q.cut (P := L) i] := by
  cases q
  · exact pinned_window ..
  · exact pinned_wsector ..
  · exact pinned_window ..

private lemma restrict {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] (X : T ⥤ C) {a b : Cut T} (h : b ≤ a) :
    Restr X [a] [b] := by
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  exact (killed _ List.mem_cons_self).mono h


variable {J K : Type} [Finite I] [Finite J] [Finite K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K]
    {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
    [Abelian C] [Abelian D] [Abelian E] [Abelian A] [LengthInf A]
    {r : L} {μ : BiAdd C D E} {e : I ↪ K} {f : J ↪ K}
    {X : Sh I (Twist I L Seam) C}
    {Y : Sh J (Twist J L Seam) D}
    {Z : Sh K (Twist K L Seam) E}
    {P : C ⥤ A} [P.Additive] {Q : E ⥤ A} [Q.Additive]
    {S : Stack μ (Twist.joinMap r e f) X Y Z}
    {x : ℝ}
    {M : R.WindowPort p x X [window p i 1]}
    {N : R.WindowPort p x Z [window p (e i) 1]}
    {H : WindowHub p} {n : ℕ}

/-- Extra axes may be dropped via measured legs. On the unary
side we are allowed to use all twists. -/
theorem ofTrace (tr : S.Traces P Q (Pinned (.finite (ratPlace p))))
    (rx : Regular X [window p i 1])
    (rz : Regular Z [window p (e i) 1])
    (rel : ∀ a {u} (hc : Concentrated Y u),
      (S.right hc).TowerRel (M.pFan a) (N.pFan a))
    (hx : ∀ t, M.Receives P H n t)
    (v) :
    N.Receives Q H n v := by
  intro d q

  obtain ⟨t,m,s,g,hs,_,sq,hg⟩ := tr.shrink (pinned_window p i d) (pinned (i := i) q)
    (by simp [Twist.joinMap_cut₁])
    (by cases q <;> simp [Twist.joinMap_cut₁,Endpt.cut])
    (restrict X (q.cut_le i)) (restrict Z (q.cut_le (e i))) v
  refine WindowHub.Score.of_squares s g ?_ ?_ (fun _ k => hg k) (fun _ => hx t d q)
  · intro j a
    rw [symbols_eval,symbols_eval]
    exact hs j rx rz (by simp [Twist.joinMap_cut₁]) (@rel _) _ _
  · simp only [along_refl] at sq
    exact sq

end
end WindowPort

section

variable (R) (p)


variable {H : WindowHub p} (h : View.Serves (R.TestCat 2) H)
  (n : ℕ)
  {I : Type} [Finite I] [LinearOrder I] (B : AxBlock ℝ I)

local notation "m" => p.val ^ n
local notation "D" => R.windowPort p m
local notation "P" => R.apply m

private def η (i : I) :
    R.paneProbe (B.k i) m ≅ Obj.toReps (R.wireOver m B i rfl) ⋙ P _ :=
  Functor.isoWhiskerLeft (R.wireOver m B i rfl) (R.applyReps _ _).symm

include h

private lemma seed (i : I)
    (a : ℝ) (s : Pole) (hs : ∀ u : PhasePlace p, s (.inl u.val) = a) :
    (D B i rfl).Receives (P _) H n (Twist.spotMap R.ref i s) :=
  WindowPort.receives_uniform _ (R.wireTxn m B i rfl)
    (fun _ _ => R.fan_wire _ m rfl) (Twist.spotMap_lin ..)
    (P _) (η R p n B i) H h (-a) s (fun u => by rw [neg_neg]; exact hs u)


private lemma unarySeed (B : AxBlock ℝ Unit) (t) :
    (D B () rfl).Receives (P _) H n t := by
  refine WindowPort.receives_ordinary ((R.framem m).isSheaf B)
    ((R.framem m).frame B) ?_ t
  intro s a hs
  have e : s = Twist.spotMap R.ref () (s.pole ()) := by
    apply Twist.ext
    · funext u; cases u; rw [Twist.pole_spotMap_self]
    · ext ⟨⟩ ⟨⟩; simp
  rw [e]
  exact seed R p h n B () a _ hs


private lemma allSeed (i : I) (t) :
    (D B i rfl).Receives (P _) H n t := by
  let e := AxBlock.spot i
  let f := other e
  have d := B.part_disjoint (disjoint_other e)
  exact WindowPort.ofTrace
    (R.traces m e f (B.part_sub e) (B.part_sub f) d (cover_other e) _)
    (R.window_regular p m (B.part e) () _)
    (R.window_regular p m B i _)
    (fun a _ c => R.pFan_stack_right p m e f (B.part_sub e) (B.part_sub f) d c rfl a)
    (unarySeed R p h n (B.part e)) t

theorem windowProof_of_serves :
    R.WindowProof p H := by
  intro n I _ _ B i
  exact WindowPort.exists_of_receives (R.setting _ B)
    (fun _ _ => ((R.framem _).frame B).regular_single ((R.framem _).isSheaf B) _)
    (allSeed R p h n B i)

end

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
