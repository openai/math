module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpsPatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carpet

/-!
# Visible batches

The batch adjunctions on seen objects apply to represented rigs by the
`Carpet` formalism. In particular:

* `resums_batch`: if a morphism lifts between two pulled rigs, then its
  batch sum lifts between the base rigs.
* `spans_batch`: can rig the total, lifting inclusions and projections.

This doesn't require batch adjunctions on abelian envelopes of VP categories:
use those directly on VP and use the full embedding via `reps`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory P2 Log

variable {α I : Type} (R : Realization) [R.World] (b : Budget α)
    (B : α → AxBlock ℝ I)

abbrev chamber (z : α × Nat.Primes × ℕ) :=
  Obj (Sonde.sense (show Sonde R b B from z)).P

variable (β : α → Type) [∀ i, Fintype (β i)]

namespace Seen

abbrev batchTotal :
    Seen R (b.comp (Sigma.fst (β := β))) (fun i => B i.1) ⥤ Seen R b B :=
  BundlePi.total (chamber R b B) β

variable {R b B}

def adj : BatchAdj (Seen.reindex Sigma.fst) (batchTotal R b B β) :=
  BundlePi.adj (chamber R b B) β

lemma adj_sum {X Y : Seen R b B}
    (f : (Seen.reindex (Sigma.fst (β := β))).obj X ⟶ (Seen.reindex Sigma.fst).obj Y)
    (s : Sonde R b B) :
    (adj β).sum f s = ∑ j : β s.i, f (s.atIndex ⟨s.i,j⟩) :=
  BundlePi.adj_sum (chamber R b B) β f s

end Seen

variable {β} [∀ i, DecidableEq (β i)] (h : b.Batch β)

namespace House

abbrev watch (z : α × Nat.Primes × ℕ) :
    RawOver (R.live (B z.1).s) ⥤ chamber R b B z :=
  (R.refine z.2.1).point ((B z.1).map phy) z.2.2 ⋙ reps _

local instance (z) : (watch R b B z).Additive :=
  inferInstanceAs ((R.refine z.2.1).point ((B z.1).map phy) z.2.2 ⋙ reps _).Additive

def batch :
    (VP.adj h).Hom (Seen.adj β) (reps _ ⋙ saw R b B)
      (reps _ ⋙ saw R (b.comp Sigma.fst) (fun i => B i.1)) :=
  without_expected_type BundlePi.watchAdj (L := R.plot) (S := fun i => R.live (B i).s)
    (C := chamber R b B) (watch R b B) h

end House

namespace Rig

variable {R b B} {X Y : Seen R b B}

lemma Lift.reindex_comp {μ ν : Type} {r : μ → α} (q : ν → μ)
    {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}
    {f} (hf : (u.reindex r).Lift (v.reindex r) f) :
    (u.reindex (r ∘ q)).Lift (v.reindex (r ∘ q))
      (without_expected_type (Seen.reindex q).map f) := by
  unfold reindex
  rw [pull_comp (d := b.comp (r ∘ q)) u r .rfl q .rfl,
    pull_comp (d := b.comp (r ∘ q)) v r .rfl q .rfl]
  exact hf.pull q .rfl

lemma post_batch (u : Rig (reps _ ⋙ saw R b B) X) :
    (u.push (House.batch R b B h).pullIso).post =
      u.post.reindex Sigma.fst := by
  let J := Seen.reindex (R := R) (b := b) (B := B) (Sigma.fst (β := β))
  exact congrArg (fun e => Rig.mk (u.post.reindex Sigma.fst).rep e)
    (Iso.refl_trans (J.mapIso u.iso))


include h in
lemma resums_batch {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}
    (hu : u.Represented) (hv : v.Represented) :
    Resums (Seen.adj β) u v (u.reindex Sigma.fst) (v.reindex Sigma.fst) := by
  have s := (resums (House.batch R b B h) (u.extract hu) (v.extract hv)).post
  erw [post_batch,post_batch] at s
  exact s.replace (lIso_extract hu) (lIso_extract hv)
    ((lIso_extract hu).pull _ _) ((lIso_extract hv).pull _ _)

include h in
lemma spans_batch
    {Z} {w : Rig (saw R (b.comp (Sigma.fst (β := β))) (fun i => B i.1)) Z}
    (hw : w.Represented) :
    ∃ t : Rig (saw R b B) ((Seen.batchTotal R b B β).obj Z),
      t.Represented ∧ Spans (Seen.adj β) w (t.reindex Sigma.fst) := by
  have s := (spans (House.batch R b B h) (w.extract hw)).post
  erw [post_batch] at s
  exact ⟨_, represented_post _, s.replace (lIso_extract hw) (lIso_refl _)⟩

end Rig

variable {R b B}

namespace Rig

lemma lift_indicator {X} {u : Rig (saw R b B) X} (hu : u.Represented)
    (p : α → Prop) [DecidablePred p] :
    u.Lift u (fun s => if p s.i then 𝟙 (X s) else 0) := by
  refine lift_patch (fun i => decide (p i)) hu hu ?_
  rintro (_|_)
  · refine (lift_zero _ _).congr (funext fun t => ?_)
    exact (_root_.ite_eq_right (of_decide_eq_false t.i.property)).symm
  · refine (lift_id _).congr (funext fun t => ?_)
    exact (_root_.ite_eq_left (of_decide_eq_true t.i.property)).symm

variable (β)

lemma cover_id {X} {u : Rig (saw R b B) X} (hu : u.Represented)
    (k : ∀ i, β i) :
    Cover (Seen.adj β) (u.reindex Sigma.fst) (u.reindex Sigma.fst) (𝟙 _) := by
  refine ⟨lift_id _, _, lift_indicator (hu.pull Sigma.fst .rfl)
    (fun ij : Σ i, β i => k ij.1 = ij.2), ?_⟩
  rw [Category.comp_id]
  funext s
  rw [Seen.adj_sum]
  change ∑ j, (if k s.i = j then 𝟙 (X s) else 0) = 𝟙 (X s)
  simp

end Rig

end BSD.P4

namespace BSD.P4
open _root_.CategoryTheory CategoryTheory P2 Log

variable {α I K : Type} (R : Realization) [R.World] (b : Budget (α × K))
    (B : α × K → AxBlock ℝ I)
    (β : α → Type) [∀ i, Fintype (β i)]

namespace Seen

abbrev panTotal :
    Seen R (b.comp (pan β K)) (fun i => B (pan β K i)) ⥤ Seen R b B :=
  BundlePi.panTotal (chamber R b B) β

variable {R b B}

def panAdj : BatchAdj (Seen.reindex (pan β K)) (panTotal R b B β) :=
  BundlePi.panAdj (chamber R b B) β

lemma pan_sum {X Y : Seen R b B}
    (f : (Seen.reindex (pan β K)).obj X ⟶ (Seen.reindex (pan β K)).obj Y)
    (s : Sonde R b B) :
    (panAdj β).sum f s = ∑ j : β s.i.1, f (s.atIndex (⟨s.i.1,j⟩,s.i.2)) :=
  BundlePi.panAdj_sum (chamber R b B) β f s.i.1 s.i.2 s.2

lemma pan_eq {X Y : Seen R b B}
    (f : (Seen.reindex (pan β K)).obj X ⟶ (Seen.reindex (pan β K)).obj Y) :
    (panAdj β).sum f =
      (adj (panShape β K)).sum (Y := X) (Y' := Y)
        (without_expected_type (Seen.reindex (panIn β K)).map f) := by
  funext s
  rw [pan_sum, adj_sum]
  rfl

end Seen

variable {R b B} [∀ i, DecidableEq (β i)] (h : b.Batch (panShape β K))

namespace Rig

include h in
lemma resums_pan {X Y} {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}
    (hu : u.Represented) (hv : v.Represented) :
    Resums (Seen.panAdj β) u v (u.reindex (pan β K)) (v.reindex (pan β K)) := by
  intro f hf
  rw [Seen.pan_eq]
  apply resums_batch h hu hv
  exact without_expected_type hf.reindex_comp (panIn β K)

end Rig
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
