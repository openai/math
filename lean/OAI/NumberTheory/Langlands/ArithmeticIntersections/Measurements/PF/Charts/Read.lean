module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Net
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bins
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Dress

/-!
# Lower semicontinuity for literal readers at two bus times
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

open Filter Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {N L : Type} [Finite L] {X : Roster B N} {p : Nat.Primes}

open Literal OC Classical

variable (S : Station X) {A D : Literal.Bundle X.s} {T : Literal.Tag N}

theorem net_slots (C E : Slots X.s)
    (g : Entries (QpBar p) L (.ofSlots C) (.ofSlots E) T)
    (hg : Valid (localBudget X.f p) (.ofSlots C) (.ofSlots E) T g) :
    Net (fun i => (S.reader p i).read (.ofSlots C) (.ofSlots E) T g) := by
  have h := (S.bridge p (Classical.ofNonempty)).legal C E hg
  simp_rw [(S.bridge p _).read_slots C E hg, Scene.token_eq _ h]
  exact net_issue X ⟨_,_,_,_,_,h⟩

theorem net_read {ta tb : ℝ} {f : Entries (QpBar p) L A D T}
    (ha : A.At ta) (hb : D.At tb) (hf : Valid (localBudget X.f p) A D T f) :
    Net (fun i => (S.reader p i).read A D T f) := by
  apply net_of_approx
  intro ε hε
  have e : 0 < ε/2 := by positivity
  obtain ⟨a⟩ := exists_bins (fun _ : Unit => A.jointScores) e
  obtain ⟨d⟩ := exists_bins (fun _ : Unit => D.jointScores) e
  let C := Slots.leaf A.joint ta
  let E := Slots.leaf D.joint tb
  let A' := Literal.Bundle.ofSlots C
  let D' := Literal.Bundle.ofSlots E
  let U := (.single (0,ta) (a.lo ()) ⊗ₜₛ T) ⊗ₜₛ .single (0,tb) (d.lo ())
  let g : Entries (QpBar p) L A' D' U := fun l u k j i =>
    if u.1.1 = a.color k i ∧ u.2 = d.color k j then f l u.1.2 k j i else 0
  have cheap (i : X.world p) :
      Valid (localBudget X.f p) A' D' U g ∧
      (S.reader p i).read A' D' U g ≤ (S.reader p i).read A D T f :=
    (S.bridge p i).readerLaw.dress (A' := A') (B' := D') ha hb
      (fun _ => rfl) (fun _ => rfl)
      (Literal.Bundle.grade_join A ta) (Literal.Bundle.grade_join D tb)
      (a.lo ()) (d.lo ()) a.color d.color (fun _ => id) (fun _ => id)
      (by
        filter_upwards [a.good ()] with k h j
        rw [Literal.Bundle.score_ofSlots,zero_add]
        exact (h j).1)
      (by
        filter_upwards [d.good ()] with k h j
        rw [Literal.Bundle.score_ofSlots,zero_add]
        exact (h j).1)
      hf
  refine ⟨_, net_slots S C E g (cheap ofNonempty).1,
    fun i => (cheap i).2.trans (Probe.le_shift _ (by positivity)), fun i => ?_⟩
  let z := (S.bridge p i).readerLaw
  rw [← (z.join ha hb hf).2]
  let I : Route (A.join ta) A' := .rescore A' (fun _ => A.jointScores)
  let J : Route (D.join tb) D' := .rescore D' (fun _ => D.jointScores)
  let t (u : U.Val) := some u.1.2
  have er : Erasure U.fmt T.fmt (fun _ => True) t := {
    drop _ _ h := by cases h
    localize _ _ _ _ _ _ h k _ v := by cases h; cases k; exact v.1.2
  }
  have thin := z.thin (cheap i).1 I J t _ er
    (fun _ _ => Eventually.of_forall fun _ _ _ _ => trivial) ε
  have ent : (fun l v k r s => ∑ᶠ u,
      if t u = some v then g l u k (J.row k r) (I.row k s) else 0) = f := by
    funext l v k r s
    change (∑ᶠ u, if some u.1.2 = some v then g l u k r s else 0) = _
    rw [finsum_eq_single _ (show U.Val from ((a.color k s,v),d.color k r))]
    · rw [ite_eq_left rfl]
      exact ite_eq_left ⟨rfl,rfl⟩
    · intro u hu
      split
      · rename_i eq
        exact ite_eq_right (fun h => hu (Prod.ext (Prod.ext h.1 (Option.some.inj eq)) h.2))
      · rfl
  rw [ent] at thin
  apply thin
  rintro z' hz l ⟨⟨col,v⟩,row⟩ v' hv
  cases hv
  filter_upwards [a.good (),d.good ()] with k hu hd r s hn
  change (if col = a.color k s ∧ row = d.color k r then _ else 0) ≠ 0 at hn
  obtain ⟨rfl,rfl⟩ := of_not_not (fun h => hn (ite_eq_right h))
  simp only [A', D', Literal.Bundle.score_join, Literal.Bundle.score_ofSlots]
  change A.score k s + D.score k r + T.score v ≤ 0+0 +
    (a.lo () (a.color k s) + T.score v + d.lo () (d.color k r)) + z'
  have ua : A.score k s ≤ _ := (hu s).2
  have ud : D.score k r ≤ _ := (hd r).2
  linarith only [ua,ud,hz]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts
