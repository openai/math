module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.RefBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarExterior
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalROfLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.CharCollar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.FarAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Station -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Regauge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Data

-- internal

/-!
# The reference box

`reference` combines passage from the station to the DN exterior (Q4)
with the reference construction (Q5).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

open Set Filter Topology Cyl

-- begin internal

namespace Ref
open scoped EO Price

/-- Station hypotheses with regularity budget from the local model. -/
private theorem station_input {m : Model} {p : Orbit} {M J : ℕ} {κ δ : ℝ}
    (hm : LocalModel m p M J κ δ) (hM : 201000 ≤ M) (hJ : 10 * M ≤ J)
    (hκ : κ ∈ Ioo (0 : ℝ) 0.001) :
    ∃ S : Station, S.m = m ∧ S.J = J := by
  obtain ⟨f, c, hf, -⟩ := hm.radial
  refine ⟨⟨m, J, by omega,
    { hm.toDSS with good := hm.extra.of_le (by enat_omega) },
    { hm.null with reg := fun x ht hr => (hm.null.reg x ht hr).lower (by enat_omega) },
    ?_, f, c, { hf with reg := fun x ht hr => (hf.reg x ht hr).lower (by enat_omega) }⟩, rfl, rfl⟩
  -- Relax angular growth bound: allow any rate strictly below the clock scaling.
  obtain ⟨μ, hμ, h⟩ := hm.growth
  refine ⟨μ, hμ.trans ?_, h⟩
  have hM' : (201000 : ℝ) ≤ M := by exact_mod_cast hM
  rw [div_lt_iff₀' (by price)]
  exact mul_lt_mul_of_pos_right (by price) (by price [hm.clock])

private lemma near_cut {a r : ℝ} {x : X 4} (hu : ret x = -1) (hy : uncY x = 1)
    {h g : GField} (he : EqOn h g (base (Icc (-1-r) (-1+r) ×ˢ Icc a (1+r))))
    (hr : 0 < r) (ha : a < 1) :
    Opt.phys h =ᶠ[𝓝 x] Opt.phys g := by
  have t := (Opt.continuous_ret.continuousAt (x := x)).prodMk
    (Opt.differentiableAt_uncY (by price)).continuousAt
  have n : Icc (-1-r) (-1+r) ×ˢ Icc a (1+r) ∈ 𝓝 (ret x, uncY x) :=
    prod_mem_nhds (Icc_mem_nhds (by price) (by price)) (Icc_mem_nhds (by price) (by price))
  filter_upwards [t n] with z hz
  rw [Opt.phys, he hz]
  rfl

/-- Assemble exterior with join to the station. -/
private theorem build (S : Station) : ∃ P : Passage, P.toStation = S := by
  obtain ⟨r, t, h, F, hr, dn, hx, hjoin⟩ := S.entry
  obtain ⟨d, hd, H, dn', he, hrd⟩ := exists_collar hr dn hx
  obtain ⟨_, hs, g, dn'', hnormal, ⟨G⟩⟩ := regauge (by price) dn' hrd
  obtain ⟨e, hready, _, he'⟩ := exists_exterior hs.1 hs.2 dn'' hnormal
  refine ⟨⟨S, G.toAnglePath, e, hready, t, F ∘ G.F, ?_,
    fun {n} hn => by rw [Function.comp_apply, G.beta_zero hn]; exact (hjoin n hn).1⟩, rfl⟩
  intro n hn
  -- Verify the join itself. G.F takes this cut point to a cut point;
  -- so locally we stay inside all overlaps needed in the composition.
  have u : ret (cut n) = -1 := Opt.ret_projectBasic (by price) hn
  have y : uncY (cut n) = 1 := Opt.uncY_projectBasic (by price) hn
  have ha := (G.acts hn).self_of_nhds
  have hc := ha.reg.continuousAt
  obtain ⟨hu, hy⟩ := ha.edge u
  rw [y] at hy
  have hz : ret (G.F (cut n)) < 0 := by rw [hu]; price
  have hj := (hjoin _ (Opt.len_dir hz)).2
  have ez := Opt.projectBasic_self hz
  rw [hu, hy] at ez
  rw [cut, ez] at hj
  filter_upwards [G.acts hn, hc.eventually hj, near_cut u y he' hready.width_pos zero_lt_one,
    hc.eventually (near_cut hu hy he hd.1 (by price only [hd.1]))] with x hx j e1 e2
  refine ⟨j.reg.chain hx.reg, fun r => j.horizon (hx.edge r).1,
    fun r => by rw [Function.comp_apply, j.time (hx.edge r).1, (hx.edge r).2],
    fun hq => ?_⟩
  rw [e1, hx.agree, pullMetric_comp _ (j.reg.diff (by decide)) (hx.reg.diff (by decide)),
    pullMetric, e2, j.agree hq]
  rfl

end Ref

-- end internal

/-- Reference datum, metric on the middle box, and a matching exterior.
The exterior is determined before choosing gate value Y; the station's
length scale s for the launch is chosen afterwards. -/
theorem reference {m : Model} {p : Orbit} {M J : ℕ} {κ δ : ℝ}
    (hm : LocalModel m p M J κ δ) (hM : 201000 ≤ M) (hJ : 10 * M ≤ J)
    (hκ : κ ∈ Ioo (0 : ℝ) 0.001) :
    ∃ e : Exterior, e.Ready ∧
      ∀ᶠ Y in 𝓝[>] 0, ∃ (s : ℝ) (_ : 0 < s) (v : AFData) (B : RefBox) (w : X 3 → ℝ),
        v.IsRef J ∧ EqOn v.data.eval (EarlySlab.ofModel m s).data.eval (Cyl.ball 1) ∧
          B.Valid ∧ B.Enters Y e.h ∧ B.Marked (EarlySlab.ofModel m s) v w := /-impl-/ by
  obtain ⟨S, rfl, rfl⟩ := Ref.station_input hm hM hJ hκ
  obtain ⟨P, rfl⟩ := Ref.build S
  exact ⟨P.e, P.ready, P.output⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
