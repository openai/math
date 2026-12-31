module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Course
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver.Lock

/-!
# Shipboard signals

A fleet, with search cut at each stage and the return maps already
constructed. Assume an audition (slope transport, recovery). This gives
a degree-compatible trimming of the relation into the *target*
arithmetic. Assuming also slope transport for local charges at a place,
the trimming is compatible with all local data there, with recovery by
the cropped points.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith Receiver

variable {I : Type} {U : UFrame I} [U.CI] {R S : Arith}
    [Ambient R] [Full S] {p : Passage U (fun _ => R) S}
    {A : I → Row R.B} {u : ∀ i, (A i).bdl.Cut}
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

attribute [local instance] Bridge.cohWide Bridge.cohMid

set_option backward.isDefEq.respectTransparency.types false in
structure Pilot (D : Degree L) (H : ∀ i, Score L → Score (A i).bdl.Cut) (F : Fleet p u) where
  pos : 0 < F.Y.rank
  r : Receiver L F.Window
  audition : Audition F.sliced.berth r H D (fun i => (A i).bdl.degree) F.localDegree

namespace Pilot
variable {D : Degree L} {H : ∀ i, Score L → Score (A i).bdl.Cut} {F : Fleet p u}
    (e : Pilot D H F)

def accord := e.r.pair.trimmed D F.plank

theorem saved : e.r.pair.Saved D F.localDegree F.Y.d F.plank :=
  ⟨F.keeping, fun h => e.audition.compared.cut h⟩

variable {e} {f : Score L} {g : Score F.Y.Cut}

theorem recovers [Full R] (h : e.accord.rel f g)
    (f' : ∀ i, Score (A i).bdl.Cut) (he : ∀ᶠ i in U.f, H i f = f' i) :
    Recovered F.harvest F.q f' g := by
  obtain ⟨z,hz,rfl⟩ := ScorePair.trimmed_rel h
  apply F.recovered
  rw [e.r.matches_sig hz]
  exact (e.audition.reaches _ hz.bounded.1).hasScore.congr
    (he.mono fun i hi => by rw [hi])

variable [LMS.CompletionTheory.{0}] [GoodModelAPI]
    {X : Type} [Lattice X] [Ranked X] [BT X] [RankCC X]
    {o : X} {P : Prism L o}
    {v : R.Place} {w : S.Place}
    {br : PlaceBridge p (fun _ => v) w}
    {σ : Specialization v} {τ : Specialization w}
    [σ.Good] [τ.Good]

theorem resolves {n : ℝ} (hn : 0 < n)
    (hi : Illumine U H D (fun i => (A i).bdl.degree) P (fun _ => σ.prismSystem _) n)
    (hs : br.Spec (fun _ => σ) τ)
    (hga : e.accord.rel f g)
    (z : ∀ i, v.Total (A i))
    (hz : ∀ᶠ i in U.f, z i = (σ.prismSystem _).send (H i f))
    {a b : ℝ} (hab : a ≤ b) (hb : g.InRange a b) :
    Settles br F.q a b (fun i => (F.harvest i).cap v (z i).val b) ((τ.prism F.Y).send g) ∧
    ∀ x y, e.accord.cut x y →
      (τ.prism F.Y).J (.ind y) ((τ.prism F.Y).send g) =
        e.accord.ratio * P.J (.ind x) (P.send f) := by
  obtain ⟨Q,hQ,hf⟩ := F.route σ τ br hs
  obtain ⟨s,hg,rfl⟩ := ScorePair.trimmed_rel hga
  have hr := e.audition.reaches _ hg.bounded.1
  rw [← e.r.matches_sig hg] at hr
  have hs₁ : s.InRange a b := by
    constructor
    · exact (F.plank.dst.mapScore_le_mapScore_iff _ _ (by simp)).mp (by simpa using hb.1)
    · exact (F.plank.dst.mapScore_le_mapScore_iff _ _ (by simp)).mp (by simpa using hb.2)
  have hs₂ : (F.plank.src.mapScore s).InRange a b := by
    exact ⟨by simpa using F.plank.src.mapScore_mono hs₁.1,
      by simpa using F.plank.src.mapScore_mono hs₁.2⟩
  let x i := (v.dimmer (F.c i).sat).restrict (z i)
  obtain ⟨hl,hrev,hd⟩ := hQ.forecast (x := x)
    (q := fun i u => (σ.prismSystem _).J (.ind u.val) ((σ.prismSystem _).send (H i f)))
    hr (.of_forall fun _ => torch_feed _) (by
      filter_upwards [hz, e.audition.l2 _ hg.bounded.1] with i hi hf
      unfold x
      rw [hi]
      exact ((F.c i).dims σ).tracks_slice (torch_feed _) (torch_feed _) hf) hab hs₂
  have hm := (F.land br).look_mem x hab
  obtain ⟨he,hbill⟩ := e.audition.lock hn hi hg hl hab hm.1 hm.2 hrev
  constructor
  · rw [hf.send hg.bounded.2, he]
    exact F.settles br e.pos hab hd
  · intro u v hv
    obtain ⟨hu,t,ht,rfl⟩ := ScorePair.trimmed_cut hv
    rw [hf.bill hg.bounded.2]
    rw [accord, ScorePair.trimmed_ratio]
    exact hbill _ _ ht hu

end Pilot
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
