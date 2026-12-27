module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Fleet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Accessor

/-!
# Sharp cost on relay tags

Apply the projection estimate and assemble the tags.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long

open CategoryTheory P3.Stars P4

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rack

/-! ### Boxes -/

namespace Setting
variable (g : Setting) {n : ℤ} {A : Plaza}

lemma box_mouth (j : Rope.Center n) :
    BoxSector (g.sheet (Relay.initial n)) (g.ordinary j) (g.mouth j) :=
  ((g.box_zone j.property).mono (g.map_sheet _)).inter
    (g.box_time j.property Set.ordConnected_Icc)

end Setting

variable {I : Type}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] [Price C]

open Setting

namespace Treat

open Scene
open Slice.Test (Fit)
open Relay (initial)

variable (g : I → Setting) {n : I → ℤ}
    (hn : Lin (fun i => (g i).T) (fun i => (n i : ℝ)))
    (src dst : ∀ i, Rope.Center (n i)) (t : ∀ i, (g i).Tags)

abbrev play (g : I → Setting) (n : I → ℤ) (i : I) : Scene :=
  ⟨g i, n i⟩

abbrev T := fun i => (g i).T

include hn

lemma modest : Modest (play g n) := hn

lemma pinFit : Fit (T g) (fun i => (g i).pinned (n i) (src i)) :=
  (modest g hn).fit (fun i => (g i).pinned_stock ..)

lemma pre [RankAdd C] [SharpRank C] {X : ∀ i, (g i).fixed ((g i).ordinary (src i)) C}
    (q : Rapid (T g) b₀ X) :
    SubQ (T g)
      (fun i => ((g i).taste (n i) (src i) (dst i) (t i)).pre.eval (X i).val) := by
  simp_rw [taste_eq]
  change SubQ _ (fun i => see _ ((g i).foilPre (src i)))
  simp_rw [foilPre,see_comp,see_cut]
  have z := q.here.subQ_box (pinFit g hn src) (fun i => (g i).box_zone (src i).property)
  exact ((classy_foils (modest g hn) src q).subQ (q.here.rank_id (pinFit g hn src))).comp z

lemma post {X : ∀ i, (g i).fixed ((g i).ordinary (dst i)) C}
    (q : Rapid (T g) b₀ X) :
    SubQ (T g)
      (fun i => ((g i).taste (n i) (src i) (dst i) (t i)).post.eval (X i).val) := by
  let P := fun ps : ∀ i, (g i).Taste (n i) (src i) (dst i) =>
    SubQ (T g) (fun i => (ps i).post.eval (X i).val)
  change P (fun i => (g i).taste (n i) (src i) (dst i) (t i))
  simp_rw [taste_eq]
  change SubQ _ (fun i => see _ (Form.rel ((g i).landing_cover (dst i))))
  simp_rw [see_rel]
  exact (q.here.cheap_remove (pinFit g hn dst)
    ((modest g hn).fit (fun i => (g i).landing_stock _)) _ _).subQ

/-! ### Middle -/

variable {X : ∀ i, (g i).Venue C}

lemma baseFit : Fit (T g) (fun i => (g i).depart (n i)) :=
  (modest g hn).market

abbrev next (g : I → Setting) (n : I → ℤ) := play g (fun i => n i + 1)

lemma next_modest : Modest (next g n) :=
  (hn.add (Lin.const _ 1)).congr (fun i => by simp)

variable (q : Rapid (T g) b₀ X)

def studio : Studio I C where
  s := next g n
  m := next_modest g hn
  b i := ⟨X i,q.here.laws i⟩
  q := q

include q

lemma openCut :
    SubQ (T g) (fun i => (X i).pr (initial (n i)) ((g i).openCut (initial (n i)))) := by
  have c := q.here.subQ_box (baseFit g hn) (fun i => (g i).box_dry _)
  exact ((Affordable.id _).sub c).congr fun i =>
    (Venue.pr_compl (q.here.laws i) ((g i).box_dry _).isSector).symm

lemma swap :
    SubQ (T g) (fun i => (Venue.packet (q.here.laws i)).swap (last (src i))) := by
  have m := next_modest g hn
  have enter := (openCut g hn q).comp
    ((studio g hn q).add (fun i => last (src i))).subQ
  have root := q.here.subQ_box m.market (fun i => (g i).box_floor (last (src i)).mem)
  exact enter.comp (root.congr fun i =>
    (Venue.root_eq (q.here.laws i) (last (src i)).mem).symm)

variable [RankAdd C] [SharpRank C]

lemma block :
    SubQ (T g) (fun i => Venue.liftBlock (src i) (dst i) (q.here.laws i)) := by
  have m := next_modest g hn
  let z := studio g hn q
  exact (swap g hn src q).comp <| (z.top_latch.subQ (z.q.here.rank_id m.market)).comp <|
    (z.pay (fun i => last (src i)) (fun i => (dst i).property)).subQ.comp <|
      q.here.subQ_box (baseFit g hn) (fun i => (g i).box_mouth (dst i))

lemma middle :
    SubQ (T g)
      (fun i => ((g i).taste (n i) (src i) (dst i) (t i)).middle.eval (X i).val) := by
  let P := fun ps : ∀ i, (g i).Taste (n i) (src i) (dst i) =>
    SubQ (T g) (fun i => (ps i).middle.eval (X i).val)
  change P (fun i => (g i).taste (n i) (src i) (dst i) (t i))
  simp_rw [taste_eq]
  have clip := fun i => (g i).arrival_clip (src i) (t i)
  have box := fun i => (g i).box_net (src i) (t i)
  have c := q.here.subQ_box (baseFit g hn) box
  have v := q.here.subQ_box_inv (baseFit g hn)
    ((modest g hn).fit (fun i => (g i).arrival_stock ..)) clip box
  exact (v.comp (c.comp (block g hn src dst q))).congr fun i =>
    (Venue.see_middle _ _ _ (q.here.laws i)).symm

end Treat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
