module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Single

/-!
# Reindexing in K
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory Factor
universe u v w h

namespace Rig
variable {α γ I : Type} {R : Realization} [R.World] {b : Budget α}
    {B : α → AxBlock ℝ I}
    {S : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {j : Job R M n b I S}
    {v : Sail j} {r : v.Coat}

variable (q : γ → α)

lemma rise_reindex {X} (x : Rig (saw R b B) X) :
    x.rise.reindex (Prod.map q id) = (x.reindex q).rise :=
  let h := (b.comp q).linLe_bump.le
  (x.pull_comp Prod.fst b.linLe_bump.le (Prod.map q id) (.refl _) h).symm.trans
    (x.pull_comp q (.refl _) Prod.fst h h)

variable {X} {x : Rig (saw R b j.A) X}

lemma boat_reindex (q : γ → α)
    (hx : x.Represented) (hr : r.Represented) :
    ((x.boat r).reindex (Prod.map q id)).Same
      (without_expected_type Rig.boat (j := j.pull q) (x.reindex q) (v.recoat r q)) := by
  suffices ((x.boat r).reindex (Prod.map q id)).Same
      (without_expected_type
        (v.recoat r q).tensor (tensorSquare (j.pull q).bump.fork) ((x.reindex q).rise)) from this
  rw [← rise_reindex]
  exact without_expected_type
    lIso_tensor_pull j.bump.fork (Prod.map q id) .rfl hr (show x.rise.Represented from hx.pull _ _)

end Rig

namespace Factor
open P2 Log SharedCat Short CategoryTheory Limits ShelfSpot
open scoped NNReal

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

abbrev retwist (q : β → α) (D : OTb b I) : OTb (b.comp q) I :=
  D.reindex q (.refl _)

variable {v : Sail j} {u : Wing v} (r : Suit v) (q : β → α)

omit [LinearOrder I] in
lemma Job.Early.pull (d : j.Early D) :
    (j.pull q).Early (retwist q D) := d.ok.pull q

lemma Suit.pull_ww (d : j.Early D) :
    ((r.ww X C d).push (X.mate b j.B q)).Same
      (without_expected_type (r.pull q).ww X C (d.pull q)) := by
  refine (X.glass_pull q _ _).same_trans ?_
  refine without_expected_type (X.iso_glass (b := b.comp q) (B := j.B ∘ q) _ _ (i := .refl _) ?_).congr
    (j := .refl _) ((S.haze ..).map_id _)
  refine (Rig.boat_reindex q (d.ow_repr C) r.repr).same_trans ?_
  have t := j.ow_pull C q .rfl D
  exact ⟨without_expected_type (t.hom.boat (r.pull q).coat).congr ((v.pull q).boat.map_id _),
    without_expected_type (t.inv.boat (r.pull q).coat).congr ((v.pull q).boat.map_id _)⟩

omit [Finite I] [LinearOrder I] in
lemma retwist_mono (l : D ≤ E) : retwist q D ≤ retwist q E :=
  OrderHomClass.monotone (Twist.reindexHom q (.refl _)) l

variable (j) in
lemma Job.pull_inc (l : D ≤ E) :
    (S.pull q).map (j.pq.hop (wi l)) = (j.pull q).pq.hop (wi (retwist_mono q l)) :=
  S.haze_pull_map q _

variable (v) in
lemma Sail.pull_inc (l : D ≤ E) :
    (S.pull q).map (v.wq.hop (wi l)) = (v.pull q).wq.hop (wi (retwist_mono q l)) :=
  S.haze_pull_map q _

namespace Wing

variable {q X C r} {u' : Wing (v.pull q)}

lemma Pull.fg (h : u.Pull q u') (d : j.Wide D) :
    (S.pull q).map (u.f d) = u'.f (d.pull q) ∧
    (S.pull q).map (u.g d) = u'.g (d.pull q) :=
  ⟨h.pullF d, h.pullG d⟩

lemma Good.pull {d : j.Wide D} {z} (k : u.Good X C r d z) (h : u.Pull q u') :
    u'.Good X C (r.pull q) (d.pull q) (z.push (X.mate b j.B q)) := by
  have t := (Rig.LSM.push (X.mate b j.B q) k).replace (Rig.lIso_refl _) (r.pull_ww X C q d.early)
  rw [(h.fg d).1] at t
  exact t

lemma Pull.back (h : u.Pull q u') (d : j.Early D) :
    (S.pull q).map (u.back d) = u'.back (d.pull q) := by
  obtain ⟨E,l,e⟩ := D.exists_ge_wideWith j.margin
  change j.Wide E at e
  have a := congrArg (S.pull q).map (u.fence d e l)
  rw [Functor.map_comp,Functor.map_comp,
    j.pull_inc q (j.up_mono l), v.pull_inc q l, (h.fg e).2] at a
  have m := retwist_mono q l
  have k := (j.pull q).up_mono m
  have := (d.pull q).ok.pq_mono k
  exact (cancel_mono ((j.pull q).pq.hop (wi k))).mp (a.trans (u'.fence _ _ m).symm)

lemma Pull.move (h : u.Pull q u') (d : j.Early D) :
    (S.pull q).map (u.move d) = u'.move (d.pull q) := by
  unfold Wing.move
  rw [Functor.map_comp,h.back, (h.fg d.ok).1]

end Wing
end Factor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
