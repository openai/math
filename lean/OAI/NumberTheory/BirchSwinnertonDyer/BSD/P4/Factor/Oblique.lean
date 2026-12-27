module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Skyline
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realize

/-!
# Fan covers in K
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

open Tiles

variable (j) in
lemma Job.p_tiling {e : Fringe b} {A D : OTb b I} {N : OTb e.top I} {y}
    (a : j.Wide A) (f : e.Fan y A N D) :
    Batched (β := e.fiber)
      (j.p.hop (wi f.AD))
      (without_expected_type (j.pull e.drop).p.hop (wi f.AN))
      (without_expected_type (j.pull e.drop).p.hop (wi f.ND))
      (without_expected_type (j.pull e.drop).p.hop (wi f.behind_le)) := by
  rw [← j.wire_hop f.AD, ← (j.pull e.drop).wire_hop f.AN,
    ← (j.pull e.drop).wire_hop f.ND, ← (j.pull e.drop).wire_hop f.behind_le]
  exact f.batched a.lit

section transfer
variable {B : α → AxBlock ℝ I} (H : Horizon.{u,v} R)
    {e : Fringe b}
    {x y : Seen R b B} {s t : Seen R e.top (B ∘ e.drop)}
    {d : x ⟶ y} {a : (Seen.reindex e.drop).obj x ⟶ s}
    {i : s ⟶ (Seen.reindex e.drop).obj y}
    {g : (Seen.reindex e.drop).obj x ⟶ t}
    {k : t ⟶ (Seen.reindex e.drop).obj y}

omit [Finite I] [LinearOrder I] in
private lemma transfer
    (bch : Batched d a i k) (hd : IsSplitMono d)
    (pb : IsPullback a g i k) :
    Residual (H.adj e.expBatch) ((H.mist ..).map d)
      (without_expected_type (H.mist ..).map i)
      (without_expected_type (H.mist ..).map k) := by
  let G := H.mist e.top (B ∘ e.drop)
  obtain ⟨q,hq⟩ := bch.picks (fun s => inferInstanceAs (IsSplitMono ((Pi.eval _ s).map d)))
  refine residual_of_one _ ?_ (without_expected_type G.map q) ?_ ?_
  · intro f hi hk
    have hp := Lands.pull (pb.map G) hi hk
    erw [← G.map_comp, bch.via] at hp
    -- haze pull
    erw [H.haze_pull_map]
    exact hp
  · obtain ⟨r,l⟩ := hq
    exact ⟨G.map r, by erw [← G.map_comp,l,G.map_sub,G.map_id,G.map_comp]; rfl⟩
  · obtain ⟨r,l⟩ := bch.residual q hq
    refine ⟨(H.mist ..).map r, ?_⟩
    erw [← Functor.map_comp,l,Functor.map_sub,CategoryTheory.Functor.map_id,H.mist_sum e.expBatch]
    erw [Functor.map_comp]
    rfl

end transfer

namespace Kit

variable {X C} (z : Kit X C j)

private lemma pick {y} {p q : Cut (Ctrl b.u Pole)} (h : apart p.val q.val)
    {a b' c d : j.Wides}
    (i : a.val + (unaryCut y p).val = b'.val)
    (k : a.val + (unaryCut y q).val = c.val)
    (l : b'.val + (unaryCut y q).val = d.val)
    (f : a ⟶ b') (g : a ⟶ c) (r : b' ⟶ d) (s : c ⟶ d) :
    ∃ w, (z.near.tie d.prop).Lift (z.near.tie b'.prop) w ∧
      Lands (𝟙 _ - w ≫ j.pq.hop (wi r.le)) (j.pq.hop (wi s.le)) := by
  obtain ⟨_,_,u⟩ := z.frame.exists_calculates
  have e : z.canvas.map f ≫ z.canvas.map r = z.canvas.map g ≫ z.canvas.map s := by
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  have a : IsSplitMono (z.canvas.map f) :=
    (z.near.rise a.prop b'.prop f.le).split_lift (Rig.ap_injective ..) (z.p_hop f)
  have ps := (u.crSquares y h i k l f g r s).2
  erw [← z.p_hop r, ← z.p_hop s]
  exact pick_lift (w := z.voice.dot _) (y := z.voice.dot _) (IsPushout.of_map (reps _) e ps)

variable {e : Fringe b} {A : OTb b I} {N : OTb e.top I} {y : I}
    (f : e.Fan y A N D) (a : j.Wide A)

lemma cover :
    Rig.Cover (S.adj e.expBatch) (x := j.pq (wire D))
      ((z.pull e.drop).near.tie (D := N) (f.wideN a))
      ((z.near.tie (D := D) (f.wideD a)).push (X.mate b j.B e.drop))
      (without_expected_type (j.pull e.drop).pq.hop (wi f.ND)) := by
  have d : j.Wide D := f.wideD a
  let k := j.pull e.drop
  let v := z.pull e.drop
  let A' : k.Wides := ⟨e.up A,a.pull e.drop⟩
  let D' : k.Wides := ⟨e.up D,d.pull e.drop⟩
  let B' : k.Wides := ⟨N,f.wideN a⟩
  let C' : k.Wides := ⟨e.behind y A,A'.prop.wideWith.add_unary y e.rest_nonneg⟩
  have m : e.up A ≤ e.behind y A :=
    le_add_of_nonneg_right (Twist.unary_nonneg y e.rest_nonneg)
  let p : Cut (Ctrl e.top.u Pole) := ⟨e.piece,e.piece_nonneg⟩
  let q : Cut (Ctrl e.top.u Pole) := ⟨e.rest,e.rest_nonneg⟩
  obtain ⟨r,l,h⟩ := v.pick (y := y) (p := p) (q := q) (a := A') (d := D') (b' := B') (c := C')
    e.piece_apart f.small.symm rfl f.up_eq.symm
    (homOfLE f.AN) (homOfLE m) (homOfLE f.ND) (homOfLE f.behind_le)
  have rls : Residual (S.adj e.expBatch) (j.pq.hop (wi f.AD))
      (without_expected_type k.pq.hop (wi f.ND))
      (without_expected_type k.pq.hop (wi f.behind_le)) :=
    transfer _ (j.p_tiling a f) (a.split_inc f.AD)
      (k.p_cart y p q e.piece_apart f.small.symm rfl f.up_eq.symm f.AN m f.ND f.behind_le)
  exact rls.cover (z.near.rise a d f.AD)
    ((k.pq.hop_hop (wi f.AN) (wi f.ND)).trans (j.pull_inc e.drop f.AD).symm)
    h
    ((v.near.rise A'.prop B'.prop f.AN).lift.replace (z.pull_near e.drop a).symm (Rig.lIso_refl _))
    ((v.near.rise B'.prop D'.prop f.ND).lift.replace (Rig.lIso_refl _) (z.pull_near e.drop d).symm)
    (l.replace (z.pull_near e.drop d).symm (Rig.lIso_refl _))
    (without_expected_type Liminal.cover_id e.expBatch e.first (z.near.tie a))
    (without_expected_type Liminal.resums e.expBatch (z.near.tie d) (z.near.tie d))
    (fun _ t => t.push (X.mate ..))

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
