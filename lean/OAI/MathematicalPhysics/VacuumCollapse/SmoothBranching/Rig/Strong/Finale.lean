module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.CornerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.MidLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Strong rig solver

Final assembly of the strong-step theorem.

Given a profile and a game, with a long enough tune and seed data as in the
corner theorem, we apply the recurrence theorem on the set left after the
first test. This gives us exact local banks to use in the second test. It is
important that they vary continuously **even before imposing the full
tests**. We get a venue as needed for the second stage.

After the second test, it remains to check clarity on links and hinge
conditions on the candidate bridges. For both we use the comparison laws
on short legs. Overspill gives the uniform alignment error in the theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix

open Ultra

private theorem feel_of {a : Hy Act} {j : Hy Node} {M : ℝ} (hs : Tempo a.s)
    (hf : Ev a.Fine) (hp : Player.Style a.p a.s M a.g) (hk : Std 0 a.k)
    (hj : Ev (j ∈ a.s.c.nodes)) (ht : Ev (a.X.InTune j))
    (hc : FeelCycle a.X j a.s.box) :
    Feel a.X j a.s.box := by
  have hbox : 1 ≺ a.s.box := by ugrow [hs.b_small, hs.b_pos, hs.box_big]
  refine ⟨hc, hf.mono fun h => h.clean, hj, ht, ?_, hk, hs.ε_small, hbox, hs.N_size⟩
  rw [ev_forall]
  intro i
  have hstep : Ev (a.s.Step (cy j i)) := hj.mono fun h => a.s.step_cy.mpr h
  have hgain : Ev (|a.p.gain (cy j i) - 1| ≤ a.s.ε) := by
    ugrow [hp.step_gain hstep, hs.ε_pos]
  filter_upwards [hf, hstep, hgain] with _ hf hi hg
  exact ⟨_, hg, fun _ hq => hf.quiet' hi.leg hq⟩

theorem CornerPlan.venue [RecurAPI] {R : Profile.Long} {M A : ℝ} {k : Seed}
    (hc : CornerPlan R M k A) (hM : 1 ≤ M) (hk : k.Good)
    {s : Hy Tune} (hs : Tempo s) (hA : Ev (A ≤ s.A)) {G : Hy Game}
    (hg : Ev (G.Play s (R.p s.L) M k.β k.τ))
    (hp : ∀ x : Hy Desk, Ev (x ∈ G.T) → Player.Style (G.card x).p s M (G.card x).g) :
    ∃ K : ℝ, ∃ (κ : Hy ℝ) (Y : Hy (Desk → Node → Spindle)),
      κ ≺ 1 ∧ Ev (Venue.mk G s k M K κ Y).Good := by
  let a : Hy (Desk → Act) := G.act s k M
  have check (x : Hy Desk) (hx : Ev (x ∈ G.T)) :
      Ev (a x).Fine ∧
      ∀ j : Hy Node, Ev (j ∈ s.c.nodes) → Ev ((a x).X.InTune j) → FeelCycle (a x).X j s.box := by
    have hb := Game.basic hM hk hs hg hx (hp x hx)
    exact hc (a x) hb.left hb.right (.of_forall rfl) (.of_forall rfl) hA hs (hp x hx)
  have fine : Ev (∀ x ∈ G.T, (a x).Fine) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (check x hx).1
  let X : Hy (Desk → Strings) := fun x => (a x).X
  let T : Hy (Set Desk) := Strings.round G.T X
  have htends : Ev (∀ x ∈ T, Strings.Tends s.box (𝓝[T] x) X (X x)) := by
    filter_upwards [fine, hg] with _ hf hg x hx
    exact ((hg.tends hx.1 (hf x hx.1)).mono
      (nhdsWithin_mono x (fun _ h => h.1))).strings
  have feel (x : Hy Desk) (hx : Ev (x ∈ T)) (j : Hy Node) (hj : Ev (j ∈ s.c.nodes)) :
      Feel (X x) j s.box := by
    have hx' := hx.mono fun h => h.1
    obtain ⟨hf, hc⟩ := check x hx'
    have ht : Ev ((a x).X.InTune j) := by
      filter_upwards [hf, hx, hj] with _ hf hx hj using hx.2.inTune hf.good hj
    exact feel_of (a := a x) hs hf (hp x hx') (Std.const k) hj ht (hc j hj ht)
  obtain ⟨K₀, hK₀, κ, -, hκ, hy⟩ := RecurAPI.build (nodes := s.c.nodes) htends feel
  let K := max K₀ 8
  have upper : Ev (K ≤ s.b⁻¹) := by ugrow [hs.b_small, hs.b_pos]
  have tilt : Ev (K * κ ≤ 1 / 10) := by ugrow [hκ]
  have gain : Ev (K ^ 2 * s.ε ≤ 1) := by ugrow [hs.ε_small]
  have : Ev (∃ Y, (Venue.mk G s k M K κ Y).Good) := by
    filter_upwards [hg, fine, hy, upper, tilt, gain] with _ hg hf hy hu ht hn
    let : Nonempty Spindle := ⟨⟨0, 0, 0⟩⟩
    choose! Z hZ using hy
    refine ⟨fun x j => Z j x, fun hx => hf _ hx, ⟨_, hg⟩, ?_,
      fun hx _ hj => (hZ _ hj _ hx).2.1⟩
    intro x hx
    exact ⟨hf _ hx.1, le_max_right .., hu, ht, hn,
      fun hj => hx.2.inTune (hf _ hx.1).good hj,
      fun hj => (hZ _ hj _ hx).1.weaken (zero_lt_one.trans_le hK₀) (le_max_left ..) le_rfl,
      fun hj => (hZ _ hj _ hx).2.2⟩
  obtain ⟨Y, hY⟩ := ev_exists.mp this
  exact ⟨K, κ, Y, hκ, hY⟩

theorem makeSolver [CornerAPI] [RecurAPI] [Lasso.API] [SectionAPI] [EndAPI]
    [Hinge.StrongAPI] : Solver where
  win R M Λ hM hΛ := by
    obtain ⟨k, hk, A, hc⟩ := CornerAPI.design R M hM
    refine ⟨k.β, k.τ, A, hk.τ_pos, hk.β_pos, ?_⟩
    intro s hs hA G hg hp
    obtain ⟨K, κ, Y, hκ, hv⟩ := hc.venue hM hk hs hA hg hp
    let v : Hy Venue := Venue.mk G s k M K κ Y
    obtain ⟨W, hw⟩ := ev_exists.mp (hv.mono fun h => h.perform)
    have win (η : ℝ) (hη : 0 < η) : Ev (G.Win s Λ η) := by
      have verify : Ev (∀ x ∈ W, (v.f x).Clear ∧ (v.f x).Hinged Λ η) := by
        rw [ev_forall]
        intro x
        rw [ev_imp, ev_and]
        intro hx
        have hd : Ev (v.f x).Done := (hw.and hx).mono fun h => h.1.done h.2
        have hy := hp x ((hw.and hx).mono fun h => h.1.reap.subset h.2)
        exact ⟨Show.clear hd hs hy, Show.hinged hd hs hy (Bound.const K) hκ hΛ hη⟩
      filter_upwards [hw, verify] with _ hw h
      exact hw.win (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)
    obtain ⟨n, hn, he⟩ := overspill (fun n => G.Win s Λ (1 / (n+1 : ℝ)))
      (fun n => win _ (by positivity))
    exact ⟨_, near_zero_iff.mp (hn.map tendsto_one_div_add_atTop_nhds_zero_nat), he⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Strong.makeSolver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
