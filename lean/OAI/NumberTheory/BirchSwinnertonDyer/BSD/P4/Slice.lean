module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtGate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelAligned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 Filter

variable {I α : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rail Route Station

namespace Route

variable {β : Type}

abbrev tw (r : β → α) : OTb b I → OTb (b.comp r) I :=
  Twist.reindexMap r (.refl _)

omit [LinearOrder I] in
lemma high_tw (r : β → α) :
    Tendsto (tw r) (Dial.ord b I).rays.high (Dial.ord (b.comp r) I).rays.high :=
  (Twist.reindexMap_aligned r (.refl _) (.refl _)).high

end Route

namespace Model

variable {M : Model R}
variable {P : Cut (OTb b I)}
variable (hf : (M.station b B).Has [] 0 f)
variable (hx : (M.station b B).Slot [P] x)
variable (hy : (M.station b B).Slot [P] y)

/-! On a reindex, form the projection: ascend from the
lowered wire twist to the full one and then project to the slot. -/
section Index

variable {β : Type} (r : β → α)
variable {a d : OTb (b.comp r) I} {t : OTb b I} (h : d ≤ tw r t)

variable (R B x P) in
def project : Bare R (fun i => B (r i)) (.ord _ I) (fun i => x (r i)) d ⟶
    (Seen.pull _ r).obj (cabin R B (.ord _ I) [P] x t) :=
  Bare.up R _ _ _ h ≫ (Seen.pull _ r).map (Bare.into R B (.ord _ I) x [P] t)


private lemma up_project (j : a ≤ d) :
    Bare.up R (fun i => B (r i)) (.ord _ I) _ j ≫ project R B x P r h =
      project R B x P r (j.trans h) := by
  unfold project
  rw [Bare.up_comp_assoc]

include hx in
private lemma validX : M.Valid b B x := hx.valid

private lemma lift_project :
    (wire ((validX hx).comp r) d).Lift ((hx.rig t).pull r .rfl) (project R B x P r h) :=
  (Station.lift_up (S := M.station (b.comp r) (fun i => B (r i))) ((validX hx).comp r) h).comp
    (((hx.lift_into t).pull r .rfl).replace (wire_pull (validX hx) r .rfl t) (Rig.lIso_refl _))

variable (g : (M.station (b.comp r) (fun i => B (r i))).Has [] 0 (fun i => f (r i)))

private lemma project_act :
    project R B x P r h ≫ (Seen.pull _ r).map (hf.actSlot hx hy t) =
      g.act d ≫ project R B y P r h := by
  unfold project
  rw [Category.assoc]
  have e : (Seen.pull _ r).map (Bare.into R B (.ord _ I) x [P] t) ≫
      (Seen.pull _ r).map (hf.actSlot hx hy t) =
      g.act (tw r t) ≫ (Seen.pull _ r).map (Bare.into R B (.ord _ I) y [P] t) :=
    congrArg (Seen.pull _ r).map (hf.into_act hx hy t)
  erw [e]
  exact g.up_act_assoc h _


private lemma drain_project (v : Toll (b.comp r)) (j : a ≤ d)
    (hd : (wire ((validX hx).comp r) d).Drain (wire ((validX hy).comp r) a)
      (wire ((validX hy).comp r) d) v (g.act d) (Bare.up R _ _ _ j) (𝟙 _)) :
    ((hx.rig t).pull r .rfl).Drain (wire ((validX hy).comp r) a)
      (wire ((validX hy).comp r) d) v ((Seen.pull _ r).map (hf.actSlot hx hy t))
      (project R B y P r (j.trans h)) (project R B y P r h) :=
  hd.square (lift_project hx r h) (project_act hf hx hy r h g) (up_project ..)

end Index


variable {n : α → ℕ} {t : OTb b I}
variable {N : OTb (nb b n) I} (low : N ≤ tw Sigma.fst t)

include hx in
private lemma begin_project (eq : tw (head n) N = t - P) :
    begin.map (project R B x P Sigma.fst low) = 0 :=
  hx.up_into (a := tw (head n) N) (List.mem_singleton.mpr rfl)
    (show tw (head n) N ≤ t from eq.trans_le (sub_le_self _ P.property)) eq

private lemma halt_project (eq : tw (tail n) N = t)
    (he : ((M.station b B).wireRig hx.valid t).LSE (hx.rig t)
      (Bare.into R B (.ord _ I) x [P] t)) :
    (Rig.endN (wire ((validX hx).comp Sigma.fst) N)).LSE (hx.rig t)
      (finish.map (project R B x P Sigma.fst low)) :=
  ((Station.lse_up hx.valid eq).comp he).replace
    (wire_pull ((validX hx).comp Sigma.fst) (tail n) (.refl b) N).symm
    (Rig.lIso_refl _)


variable {Q : Cut (OTb (eb b n) I)} {q : Toll b}
variable (edge : (M.station (eb b n) (fun i => B i.1)).Repays [Q] (q.edges n)
    (fun i => f i.1))

include low in
private lemma settle
    (hn : Poly b.v (fun i => n i))
    (start : tw (head n) N = t - P) (halt : tw (tail n) N = t)
    (jump : tw prev N ≤ tw post N)
    (repr : (wire ((validX hy).comp Sigma.fst) N).Represented)
    (reprX : (hx.rig t).Represented)
    (epi : ((M.station b B).wireRig hy.valid t).LSE (hy.rig t)
      (Bare.into R B (.ord _ I) y [P] t))
    (hd : (wire ((validX hx).comp Sigma.fst) (tw post N)).Drain
      (wire ((validX hy).comp Sigma.fst) (tw prev N))
      (wire ((validX hy).comp Sigma.fst) (tw post N)) (q.edges n)
      (edge.has.act (tw post N)) (Bare.up R _ _ _ jump) (𝟙 _)) :
    (hx.rig t).Settles (hy.rig t) (q.powBy hn) (hf.actSlot hx hy t) := by
  have low' : tw post N ≤ tw Sigma.fst t :=
    (Twist.reindexMap post (.refl _)).monotone low
  refine Rig.drain_path hn q _ (project R B y P Sigma.fst low)
    reprX repr (begin_project hy low start) (halt_project hy low halt epi) ?_
  exact (drain_project hf hx hy Sigma.fst low' edge.has _ jump hd).replace
    (Rig.lIso_refl _)
    (wire_pull ((validX hy).comp Sigma.fst) prev (.refl (eb b n)) N).symm
    (wire_pull ((validX hy).comp Sigma.fst) post (.refl (eb b n)) N).symm


include edge in
lemma repays_path
    (hn : Poly b.v (fun i => n i))
    (nz : ∀ i, q.val i ≠ 0)
    {test : Sonde R b B → Prop} (hit : Sonde.Hits test)
    (mono : ∀ t s, test s → Mono (hf.actSlot hx hy t s))
    (offset : Cut (OTb (nb b n) I))
    (first : tw (head n) offset.val = P.val)
    (last : tw (tail n) offset.val = 0)
    (next : tw prev offset.val = tw post offset.val + Q.val)
    (hx' : (M.station (eb b n) (fun i => B i.1)).Slot [Q] (fun i => x i.1))
    (hy' : (M.station (eb b n) (fun i => B i.1)).Slot [Q] (fun i => y i.1)) :
    (M.station b B).Repays [P] (q.powBy hn) f := by
  apply hf.repays hx hy (fun i => pow_ne_zero _ (nz i)) hit mono
  let lower : OTb b I → OTb (nb b n) I := fun t => tw Sigma.fst t - offset.val
  have high : Tendsto lower (Dial.ord b I).rays.high (Dial.ord (nb b n) I).rays.high := by
    simpa [lower, sub_eq_add_neg, Function.comp_def] using
      ((Dial.ord (nb b n) I).rays.high_shift (-offset.val)).comp (high_tw Sigma.fst)
  filter_upwards [
    high.eventually (M.scan ((validX hy).comp Sigma.fst)).represented_high,
    hx.scan.represented_high, hy.lse_into,
    high.eventually ((high_tw post).eventually (edge.drain hx'.reg hy'.reg))]
    with t Z X epi drain
  have j : tw prev (lower t) = tw post (lower t) - Q := by
    rw [show tw prev (lower t) = tw Sigma.fst t - tw prev offset.val from map_sub .., next,
      sub_add_eq_sub_sub, show tw post (lower t) = tw Sigma.fst t - tw post offset.val from map_sub ..]
  have le : tw prev (lower t) ≤ tw post (lower t) := j.trans_le (sub_le_self _ Q.property)
  refine settle (N := lower t) hf hx hy (sub_le_self _ offset.property) edge hn
    ?_ ?_ le Z X epi (drain _ le j)
  · exact (show tw (head n) (lower t) = t - tw (head n) offset.val from map_sub ..).trans
      (by rw [first])
  · exact (show tw (tail n) (lower t) = t - tw (tail n) offset.val from map_sub ..).trans
      (by rw [last, sub_zero])

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
