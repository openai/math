module
public import OAI.NumberTheory.HeckeWeil.G.Ladder
public import OAI.NumberTheory.HeckeWeil.G.Tower

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Gaussian extension: construction

* Build a countable tower starting with the input stage.
* Take a stage receiving the whole tower.
* In that stage, the closure of the tower supplies the core.
  Optimality is in the **whole** stage because of locking.
* We actually first whiten the receiving stage, which adds
  normality and the arbitrary refinements.
-/

open OAI.NumberTheory.HeckeWeil.AR Web

namespace Scene

variable {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable {S T V : Scene ν F}

open Filter Topology

lemma opt_tends (c : Spec ν) (q : ℕ → Query T A) (r : Query T A)
    (hg : Tendsto (fun n => (q n).g) atTop (𝓝 r.g))
    (hz : ∀ v, Tendsto (fun n => (q n).z v) atTop (𝓝 (r.z v))) :
    Tendsto (fun n => opt c (q n)) atTop (𝓝 (opt c r)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => (c.good T A).hn_dist ..) ?_
  have h := (hg.dist (tendsto_const_nhds (x := r.g))).add (tendsto_finsetSum c.places fun v _ =>
    ((hz v).dist (tendsto_const_nhds (x := r.z v))).const_mul (c.μ v))
  simpa using h

namespace Tower.Cocone

variable {d : Tower ν F} (b : d.Cocone T)

def g : Ladder d.node T (fun n => (d.node n).st.X) T.st.X where
  leg n := (b.leg n).gen
  jump n := (d.jump n).gen
  comm := b.gen
  sync h := (b.pres _ h).gen
  installs n := (d.installs n).gen

def l (v) : Ladder d.node T (fun n => (d.node n).st.Y v) (T.st.Y v) where
  leg n := (b.leg n).loc v
  jump n := (d.jump n).loc v
  comm n := b.loc n v
  sync h := (b.pres _ h).loc v
  installs n := (d.installs n).loc v

lemma cone {x} (hx : x ∈ b.g.set A) (t) : dil t x ∈ b.g.set A := by
  obtain ⟨x, c, h⟩ := b.g.seq hx
  apply b.g.closed.mem_of_tendsto (tendsto_const_nhds.dil h)
  filter_upwards with n
  rw [← (b.g.leg n).dil_pt (c n)]
  exact b.g.hit ((c n).dil _)

lemma solar (v) {x} (hx : x ∈ b.g.set A) : T.st.R v x ∈ (b.l v).set A := by
  obtain ⟨x, c, h⟩ := b.g.seq hx
  apply (b.l v).closed.mem_of_tendsto (((T.st.solar v).continuous.tendsto _).comp h)
  filter_upwards with n
  change T.st.R v ((b.leg n).gen.pt (x n)) ∈ _
  exact (b.leg n).solar v (c n) ▸
    ((b.l v).hit (((d.node n).st.center_R v _).mpr (c n)))

/-- The optimizer for a query from level n already lies on level n+1. -/
lemma opt_level (c : Spec ν) (n) (q : Query (d.node n) A) :
    opt c ((b.leg n).send q) ∈ b.g.set A := by
  have e : opt c (((d.jump n).trans (b.leg (n + 1))).send q) =
      opt c ((b.leg n).send q) := by
    unfold opt
    congr 2
    · funext v
      exact b.loc n v (q.cz v)
    · exact b.gen n q.cg
  rw [← e, ← Arrow.Lock.lift c q (d.lock n) ((b.pres (n + 1)).weaken (Nat.le_succ n))]
  exact b.g.hit (n := n + 1) (center_opt ..)

lemma optimal (c : Spec ν) (r : Query T A)
    (hg : r.g ∈ b.g.set A) (hz : ∀ v, r.z v ∈ (b.l v).set A) :
    opt c r ∈ b.g.set A := by
  obtain ⟨p, hp, lp⟩ := b.g.seq hg
  choose z cz lz using fun v => (b.l v).seq (hz v)
  let q (n) : Query (d.node n) A := ⟨p n, fun v => z v n, hp n, fun v => cz v n⟩
  exact b.g.closed.mem_of_tendsto (opt_tends c (fun n => (b.leg n).send (q n)) r lp lz)
    (.of_forall fun _ => b.opt_level c _ _)

lemma post_image (a : Arrow T V) (ha : a.White) :
    (b.post a ha).g.set A ⊆ a.gen.ran A :=
  (a.gen.closed_ran A).closure_subset_iff.mpr (Set.iUnion_subset fun n => by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (b.leg n).gen.center hx, rfl⟩)

end Tower.Cocone

end Scene

open Scene

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}] [SpectatorAPI]

theorem gaussianAPI : GaussianAPI where
  upgrade s := by
    obtain ⟨d, ⟨η⟩⟩ := exists_tower (start s)
    obtain ⟨V, ⟨c⟩⟩ := d.cocone
    obtain ⟨T, a, ha⟩ := exists_white V
    let b := c.post a ha
    let p := (η.trans (b.leg 0)).step
    exact ⟨{
      T := T.st
      robust := ha.robust
      step := p
      flips := T.f
      X := b.g.core p.gen (fun hx => ⟨_, η.gen.center hx, rfl⟩)
      Y := fun v => (b.l v).core (p.loc v) (fun hx => ⟨_, (η.loc v).center hx, rfl⟩)
      cone := b.cone
      solar := b.solar
      optim := fun A μ hμ le s z hz x hx => b.optimal ⟨μ, hμ, le, s⟩
        ⟨x, z, b.g.center hx, fun v => (b.l v).center (hz v)⟩ hx hz
      normal := by
        intro A x hx
        obtain ⟨_, h, rfl⟩ := c.post_image a ha hx
        exact ha.normal h
      refine_all := fun A n hn => by
        obtain ⟨B, f, h⟩ := ha.root A n hn
        refine ⟨B, f, fun x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := c.post_image a ha hx
        exact h y hy
    }⟩

end OAI.NumberTheory.HeckeWeil.G
