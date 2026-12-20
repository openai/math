module
public import OAI.NumberTheory.EllipticRank.Desk.Box
public import OAI.NumberTheory.EllipticRank.Arrow.SetList
public import OAI.NumberTheory.EllipticRank.Flux.Clean

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

section
variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y Z : C.Obj}
variable {f : X ⟶ₕ Y}
variable {a : X ⟶ₕ X} {b : Y ⟶ₕ Y} {c : Z ⟶ₕ Z}
variable {I : NSA.Obj.{0}} [G.Small I]

lemma link_copair {g : Z ⟶ₕ Y} (h : f.Links a b) (k : g.Links c b) :
    (f.copair g).Links (a.prod c) b := by
  unfold Hom.Links; ext; simp [h.app,k.app]

lemma link_neg (h : f.Links a b) : (-f).Links a b := by
  unfold Hom.Links; ext; simp [h.app]

lemma link_copi {g : I → X ⟶ₕ Y} (h : ∀ i, (g i).Links a b) (hg : Legal g := by legal) :
    (Hom.copi (A := fun _ => X) g).Links (a.pow I) b := by
  refine Hom.pi_left_ext (fun i => Hom.ext fun x => ?_)
  simpa (disch := licit) using (h i).app x

lemma link_eval (i : I) : (Hom.eval (fun _ => X) i).Links (a.pow I) a := by
  unfold Hom.Links; ext; simp (disch := licit)

lemma link_id : (Hom.id X).Links a a := by simp [Hom.Links]

lemma link_inv (h : f.Links a b) (hf : f.Bijective) :
    (f.inv hf).Links b a := by
  unfold Hom.Links; ext; apply hf.1
  simp [h.app]

end

lemma clean_prod {d : Input} {m : Mill d}
    {X Y : m.C.Obj} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    (h : Clean a) (k : Clean b) : Clean (a.prod b) :=
  have hx : Bare X := ⟨h.zero_num,h.zero_den⟩
  have hy : Bare Y := ⟨k.zero_num,k.zero_den⟩
  have p := hx.prod hy
  (h.comp (.spell (.fst X Y) p hx) p hx).pair
    (k.comp (.spell (.snd X Y) p hy) p hy) p hx hy

variable (j : Jam z.H z.upper.grid)

lemma link_choice (hs : z.H.Extra s) (tag : Hy (Fin 4)) (i : ℕˢ) :
    (Marquee.branchChoice (z := z.H) z.ribbon s tag i).Links (j.op z.upper.stage) (j.op (z.upper.matinee hs)) := by
  have e := j.ev (.inr hs) z.upper.stage (z.upper.matinee hs)
  unfold Marquee.branchChoice
  split
  · next h => exact (j.br h.2 ((show z.H.Ribbon from z.ribbon).gate_cheap i)).comp e
  · exact e

lemma link_jingle (i : z.H.Ports) : (z.H.jingle i).Links j.first (j.op z.upper.stage) :=
  j.vx (z.H.parcel_pass z.upper.stage i)

lemma link_pick (tag : Hy (Fin 4)) (pad : z.H.paddles) (k : ℕˢ) (i : z.H.Ports) :
    (z.upper.pick z.ribbon tag pad k s i).Links j.first (j.op z.upper.stage) := by
  unfold Marquee.pick; split
  · exact j.strut z.one z.upper.stage (z.upper.paddle_desc pad)
  split
  · next h => exact (j.vx (z.upper.session h.2)).comp ((z.link_choice j h.2 _ _).comp (z.link_jingle j i))

  · exact j.vx (z.H.notch_pass z.upper.stage (by trop [z.H.toParams.ports_bounds]) k)

lemma link_unsay : z.upper.unsay.Links (j.op z.upper.stage) (j.first.pow z.H.Ports) :=
  link_inv (link_copi (z.link_jingle j)) _

lemma link_alarm (i : z.Guards) : (z.guard i).Links j.first j.first := by
  have k : (z.upper.select z.ribbon notches rowCount (ifst i)).Links j.first (j.op z.upper.stage) := by
    unfold Marquee.select; exact z.link_pick j _ _ _ _
  exact (link_eval (isnd i)).comp ((z.link_unsay j).comp k)

variable {c : Quote}

/-- Jam action at tube source. -/
def baseLine (h : z.H.Client c) :=
  (((j.op (h.wide rfl).1.width).pow Quota).prod (j.op (h.wide rfl).2.width)).prod
    (j.op (z.upper.cuff_width h))

@[legal] lemma legal_baseLine : Legal (@baseLine z j) := by unfold baseLine; legal

lemma link_tube (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) :
    (z.upper.tube c f).Links (z.baseLine j h) (j.first.pow z.H.Ports) :=
  let col := fun i => (j.br h.live ((hf i).cheap h (h.wide rfl).2)).comp
    (j.live_ev h.live (h.wide rfl).1.width)
  let issue := link_copair (link_neg (link_copi col)) (j.live_ev h.live (h.wide rfl).2.width)
  let zips := link_copair (j.vx (h.live.mu.pass z.upper.stage (by trop [h.live.offstage.ports])))
    (j.vx (z.H.pass_cursor (by trop) (z.upper.cuff_width h) z.upper.stage
      (show c.s.mu + z.H.cuff c ≤ₐ[_] _ from by unfold Params.cuff; trop)))
  (z.link_unsay j).comp (zips.comp (issue.prod link_id))

lemma base_clean (h : z.H.Client c) : Clean (m := z.high) (z.baseLine j h) :=
  have k : Clean (m := z.high) (j.op (h.wide rfl).1.width) := j.clean _
  clean_prod (clean_prod (k.pow (z.bareV _) (z.bareV _) _) (j.clean _)) (j.clean _)

/-- Jam actions give good symmetries of our request. -/
lemma good : z.ask.Good j.first :=
  ⟨j.clean _,fun i => Eq.symm (z.link_alarm j i),
    fun i => z.baseLine j (z.upstairs (z.client i)), by legal,
    fun i => ⟨z.base_clean j _, Eq.symm (z.link_tube j _ (z.filled i))⟩⟩

/-- Setup from Arrow. -/
lemma setup (h : z.piece.Premiere) : Nonempty z.ask.Setup :=
  h.setup z.ask rfl z.good

end Roost
end OAI.NumberTheory.EllipticRank.Desk
