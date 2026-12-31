module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Prompt
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Card
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BarePlan.BareUse

/-!
# Two dividends of ground mintage

Assume a common arity. Two gains:
* For a canonical star, high duet with the year scores enables
  mintage high via sampling. With asynchronous switching, this
  earns renewal high at the stage.
* For a low award at the canonical take, the high duet extends
  to a low duet by the ground sampling contract.

Thus the prompt in `Episode/Prompt.lean` can always be given when there is
such ground mintage at royalty. This doesn't need ground renewal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]

section
variable {K : Ac.{0}} [Tensor K] {S' : Theme I} {x : Years K S'}
  {U : UFrame I} {p : x.Buttons} {d : ℕ → ℕ}
  {Z : Type} [GeneralizedBooleanAlgebra Z]
  {t : Twin} {m : S'.Records} {r : Recipe U (x.lamp m) Z} {σ : Strait t}

omit [GenericKit] [VelocityKit] in
lemma keeps_of_bloom [Quest.KitFlow] [Bonanza] {n}
    (ready : Ready U p d t m) (good : σ.Sound)
    (switch : Switching (m.station U t.face) t r σ.Wide)
    (b : Quest.Bloom σ m r n) : Kept σ m r := by
  obtain ⟨left, right⟩ := Quest.KitFlow.bounty ready good b
  have l := BarePlan.Bounty.bids left ready.xy Finset.subset_union_left (fun w => w.1)
  have r' := BarePlan.Bounty.bids right ready.xy Finset.subset_union_right (fun w => w.1)
  have deal := Bonanza.pair ready good b.live
  exact ⟨deal.left.lasts switch l, deal.right.lasts switch r', deal.lasts switch l r'⟩

end

namespace Episode

variable {D : Daylight S} {e : Episode l a V} {u : Hut s o l} {g : Tune l a} {j : ℚ}
  {r : e.AlbumRoll u} {r' : ∀ i, e.Sheet u i}
  (w : e.OnAir D g) (pos : 0 < j)
  (roy : ∀ᶠ i in V.f, e.Royalty u i g j (r' i))

include w pos roy

lemma high_story (z : e.CanonStar u g j r) (h : e.Duet u g (g.high j) r r') :
    Quest.Story (diagonal V) (u.years e.width) (e.headliner u) g.pair.face r r'
      (g.high j).Wide (fun _ => (g.strait j).Wide)
      (fun q => Almanac.budget ((g.dial j).price e.t q))
      (fun i q => Almanac.budget ((g.dial j).price (e.T i) q)) where
  flat := z.good
  rows := roy.mono fun _ y => ⟨w.valid.ci, y.good⟩
  steady _ high := .of_forall fun _ => w.sky.covers pos _ high
  price q _ z :=
    (w.sky.tendsto_price j (x := q) (xs := fun _ => q) (fun _ _ => tendsto_const_nhds)).mul_const
      (area z)
  cross := fun {_ _ _ _ _ _} width =>
    h ⟨width.1, .of_forall fun _ => width.2.symm ▸ width.1⟩

variable {n : ℕ} (rows : ∀ᶠ i in V.f, Quest.Bloom (g.strait j) (e.bill u i) (r' i) n)
include rows

lemma high_bloom [Quest.StoryKit] (z : e.CanonStar u g j r)
    (h : e.Duet u g (g.high j) r r') :
    Quest.Bloom (g.high j) (e.headliner u) r n := by
  obtain ⟨_, ax, ay, age⟩ := z.ready.age
  have story := high_story w pos roy z h
  have ci := z.engages.runs.ci
  exact ⟨z.hot.live,
    Quest.StoryKit.sample story Function.bijective_id ci ⟨_, _, _, age⟩ ⟨_, _, _, ax⟩
      (rows.mono fun _ y => y.left),
    Quest.StoryKit.sample story Function.bijective_id ci ⟨_, _, _, age⟩ ⟨_, _, _, ay⟩
      (rows.mono fun _ y => y.right)⟩

lemma prompt [Quest.StoryKit] [Quest.KitFlow] [Bonanza] :
    e.Prompt u g j r' where
  renew z h :=
    keeps_of_bloom z.ready (w.sky.sound_high pos) (Async.switching z.hot.wavy)
      (high_bloom w pos roy rows z h)
  cross play h :=
    Quest.KitFlow.sampled (π := diagonal V) Function.bijective_id play.ready
      (roy.mono fun _ y => y.ready)
      { lo := w.sky.sound pos, hi := w.sky.sound_high pos, covers := w.sky.covers pos }
      ⟨play.active.live, play.active.kept⟩ rows h

end Episode
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
