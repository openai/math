module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillEquipment
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XStitch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutPlanBook
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems

-- end internal

/-!
# Installing the interior tapes

`interior_install`. See `Equipment` for the spec.
The tapes themselves are simply the original ones (at the tuned
parameter); it remains to compare to the host and actual fields.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false
open scoped Accelerate

public theorem dispersed_congr {ι : Type} {T : Ribbon.Test ι} {g : ℋ Ribbon.Tube}
    {f f' : ℋ (X 4 → ℂ)} (h : T.Dispersed g f) (e : Ev (f' = f)) : T.Dispersed g f' := /-impl-/ by
  intro _ _ hx
  obtain ⟨D, n, p, q, r, s, t, b⟩ := h hx
  refine ⟨D, n, p, q, r, s, t, fun y hy => (b y hy).congr ?_⟩
  evt [e]
  rw [e]

-- begin internal

namespace Sewing
open scoped Dominance Price Tactic.Generic

open Set Filter Topology ER View

/-!
Here `I.host` is the final interior host; `I.actual` is `gStar`.
Compare the former to `gHost` via final smoothing. Compare the latter
minus tape waves (i.e. `slowField` of `Stitch`) to `gHost` as well:
where uncut use smoothing; elsewhere use also EFill estimates.
Finally, at a tape `gHost` agrees with its original loom host.
-/

abbrev I := Region.interior

section
variable [Epoch]

theorem rig (G : Good) {i : ℋ Kit.Lens} (hi : Ev i.Ok)
    (P : PlanBook tuned i) : Rig I i := by
  have f := G.t.full
  have p := innerProduct G hi
  refine
    { inner := fun _ => f.inner hi
      outer := fun h => False.elim (h rfl)
      loaded := f.seed hi
      product := p.toProduct
      incoming := f.inc hi
      graph := f.graph hi
      strong := (f.graph hi).strong p.test p.geometry (f.inc hi)
      dispersed := ?_ }
  refine dispersed_congr
    (Ribbon.Test.dispersed P.test p.geometry P.ann (uLift tuned i)) ?_
  exact P.inc.mono fun e => congrArg _ e

variable (G : Good) {s : ℋ (Set (X 4))} {n : ℕ} {b : ℝ}
include G

theorem visible_sub : Ev (I.visible ⊆ I.chamber) :=
  (G.w.ev_subset_work (a := 60) (.all (by norm_num [levels]))).mono fun h _ hx => h hx.1

/-- Host comparison to raw host via smoothing accuracy. -/
theorem host (C : Climate) (hs : Ev (s ⊆ I.chamber)) {m : ℕ∞} (hn : (n:ℕ∞) ≤ m)
    (h : ∀ x : ℋ (X 4), Ev (x ∈ s) →
      Evap m (gHostNiceOn tuned - gHost) x) :
    (of K s).Low n b (I.host - gHost) := by
  have e : (of K s).Low n b (gHostNiceOn tuned - gHost) := by
    refine Low.intro (fun x hx k hk => (h x hx).uc k (hk.trans hn))
      (fun w hw => bd_of.mpr fun x hx => ?_)
    exact (h x hx).bound w ((by exact_mod_cast hw : (w.length:ℕ∞) ≤ n).trans hn) b
  apply e.germ
  intro x hx
  obtain ⟨_, hw⟩ := G.w.geom
  evt [hs, hx, C.host_i, hw] with hs hx hc hw
  have ht : Cyl.rad x < 1 :=
    ((hw.work 60 (by norm_num [levels])).small (hs hx)).trans_lt (by norm_num)
  exact Filter.mem_of_superset (Cyl.continuous_rad.continuousAt (ge_mem_nhds ht))
    fun y hy => congrArg (· - gHost y) (hc hy).symm

theorem host_seen (hs : Ev (s ⊆ I.chamber))
    (h : (of H s).Low n b (I.host - gHost)) :
    (of H (s ∩ I.seen)).Low n b (I.host - I.bring I.loom.G) := by
  apply (h.restrict (of_sub (Ev.all fun h => h.1))).germ
  intro x hx
  evt [hs, hx, tapes G] with hs hx ht
  exact EventuallyEq.sub EventuallyEq.rfl (ht x ⟨hs hx.1, hx.2.2⟩).2

omit G in
theorem playback (h : (of H s).Low n b (I.host - gHost))
    (e : (of H s).Low n b (slowField - gHost)) :
    (of H s).Low n b (I.actual - I.host - I.playback) := by
  apply (e.sub_trans h.sub_symm).congr
  evt []
  exact sub_right_comm I.actual I.playback I.host

theorem precise :
    (of H I.visible).Null (slowField - gHost) := by
  intro n b
  have h : (of H I.visible).Low n b (gRaw - gStar) :=
    hlow ((G.n.change n _).restrict of_sub_all) le_rfl
  apply h.sub_symm.germ
  intro x hx
  evt [hx, G.n.uncut_exact, G.t.total] with hx e t
  have ex := (e x hx).1
  change gU = _ at t
  rw [t] at ex
  change gStar - gRaw =ᶠ[_] gStar - uWavesOn tuned - gHost
  rw [sub_sub, add_comm]
  exact EventuallyEq.sub EventuallyEq.rfl ex

theorem quiet (C : Climate) :
    Ev (∀ x ∈ I.visible, Disjoint (Metric.closedBall x glossRad) I.seen →
      I.actual x = I.host x) := by
  evt [G.t.total, G.n.uncut_exact, C.host_i, visible_sub G, silent G]
    with total e host sub sil
  intro x hx hd
  apply (e x hx).2.self_of_nhds.trans
  refine Eq.trans ?_ (host (sub hx).1).symm
  have clear : EqOn gU gHost (Metric.ball x glossRad) := by
    intro y hy
    have s : y ∉ seen := fun hz => Set.disjoint_left.mp hd
      (Metric.ball_subset_closedBall hy) ⟨trivial, hz⟩
    have z : uWavesOn tuned y = 0 := (sil y s).self_of_nhds
    exact (congrFun total y).trans (by rw [Pi.add_apply, z, add_zero])
  exact (narrow_local clear).self_of_nhds

abbrev held : ℋ (Set (X 4)) := I.chamber ∩ I.seen

variable [Ladder]

theorem accurate_seen : (of H held).Low 10 (-100) (slowField - gHost) := by
  have sub : Ev (held ⊆ wedge 60) :=
    (tapes G).mono fun h x hx => (h x ⟨hx.1, hx.2.2⟩).1
  exact (in_wedge G).weaken (of_sub sub) (by price only) (by price only)

theorem amplitude : (of H held).Bd (-0.7) (I.actual - I.bring I.loom.G) := by
  apply bd_of.mpr
  intro x hx
  have s := bd_of.mp (accurate_seen G).bd x hx
  have u := (G.u.raw.u.low_noise x).val
  have e : Ev ((I.actual - I.bring I.loom.G) x =
      (slowField - gHost) x + (gUOn tuned - gHostOn tuned) x) := by
    evt [hx, tapes G, G.t.total] with hx h t
    change gStar x - (uLoomOn tuned).G x = _
    have z := (h x ⟨hx.1, hx.2.2⟩).2.self_of_nhds
    rw [← z, t]
    simp only [slowField, Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
    rw [sub_right_comm, sub_add_cancel]
  dominance only [s, u, e]

end

theorem install : Usually (Installed I ∧ (of K uncut).Null (I.host - gHost)) := by
  generic e =>
    have : Ladder := demand% ladder
    have G := demand% good
    have C := demand% climate
    have high : (of K I.visible).Null (I.host - gHost) := by
      intro n b
      apply host G C (visible_sub G) (m := ⊤) le_top
      intro x hx
      have w : Ev (x ∈ wedge 60) := hx.mono fun h => h.1
      have i : EuInside tuned x :=
        G.w.to_uncut (by norm_num [levels]) (by norm_num [levels]) (by norm_num) w
      have nz : ¬ K.Negl ‖(drum 95).rel (chartInv x)‖ := by
        have e : Ev (K.val ^ (-α * p / 10) ≤ ‖(drum 95).rel (chartInv x)‖) :=
          hx.mono fun h => h.2
        dominance only [e]
      exact G.u.host_visible i nz
    refine ⟨?_, high⟩
    have h : (of H I.chamber).Low 10 (-100) (I.host - gHost) :=
      hlow (host G C (Ev.all fun x => x) (by
        exact_mod_cast (show 10 ≤ kHost by unfold kHost; price only))
        (fun x _ => G.u.smooth.host x)) le_rfl
    exact
      { pose := Ev.all rfl
        rig := fun i hi => rig G hi ((demand% planBook) _ tuned_unit i hi)
        sound := sound G
        echo := G.t.echo.mono fun e i hi j => (e i hi j).2.2
        periodic := G.t.periodic.mono fun p => p.2
        host := fun n b =>
          host_seen G (visible_sub G) (hlow (high n _) le_rfl)
        read := fun n b =>
          playback (hlow (high n _) le_rfl) (precise G n b)
        off := quiet G C
        chamber := playback (h.grow (by norm_num))
          ((through G).mono (by price only) (by norm_num))
        chamber_host := host_seen G (Ev.all fun x => x) h
        chamber_read := playback
          (h.restrict (of_sub (Ev.all fun x => x.1))) (accurate_seen G)
        amplitude := amplitude G }

end Sewing

-- end internal

public theorem interior_install : Usually (Installed .interior ∧
    (View.of K uncut).Null (Region.interior.host - gHost)) := /-impl-/
  Sewing.install

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
