module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks.Score
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Reed

/-!
# Lighting the beacon: nonlinear bound and provider

ADS jbelt: divided rows and the beacon.

`Setup.dimming` closes the Lipschitz hypothesis of Hearth by an arc
argument (`Bare.on_path`): along a short line in metric space the density
derivative is given by L, and L stays close to the pilot L.
We also have density bandwidth by holomorphic calculus. These are the
nonlinear estimates needed for installation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks

set_option autoImplicit false
@[expose] public section

noncomputable section

open scoped XPay
open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G M B : Rest} {xe : K} {η p : ℝ}
variable {f g : MF}
local notation "A" => pen s G

variable [ProfileTheory] [ArcTheory] [ElemTheory]

theorem Medium.linear (v : Medium s G) (h : Glow s f) : Glow s (G.L f) where
  toYoung := v.young.L v.live h.toYoung
  quick := v.quick.linear h.quick
  sym := v.live.fieldLive.sym_L h.reg h.sym
  reality := by rw [← v.live.fieldLive.L_bar h.reg, h.reality]
  reversible := by rw [← v.live.fieldLive.L_rev v.reversible h.reg h.sym, h.reversible]

open EE.Spot

theorem Medium.nonlinear (v : Medium s G) : Glow s (dense G) where
  lifts := v.live.fieldLive.reg_density.lifts
  tube t X := by
    have ge : (fun x => atlas (G.realDen x)) = dense G :=
      funext v.live.fieldLive.density_cast
    rw [← ge]
    exact (hol_density (v.young.tube t X) (box_wide s t X)
      (fun x _ => v.live.det x) G.lam).linear atlas
  quick := v.quick.ground
  sym := v.live.fieldLive.sym_density
  reality := v.live.fieldLive.bar_density
  reversible := v.live.fieldLive.rev_density v.reversible

variable [Cal.ZoomTheory]

omit [Request] [Design] [Forecast] [ElemTheory] [ProfileTheory] [Cal.ZoomTheory] in
theorem speed {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    (a b : V) (t : K) : difZ (fun u : K => a + u • b) t 1 = b := by
  rw [(HolAt.const a).difZ_add (.smul .id (.const b)), HolAt.id.difZ_smul (.const b)]
  simp

theorem Bare.on_path (c : Bare s G) (hg : Glow s g) (hf : Glow s f)
    (pf : Price p f)
    (safe : ∀ t ∈ delta, Medium s (plus M (g + t • f)) ∧
      ClosePilot (plus M (g + t • f)) A (grade s))
    {t} (ht : t ∈ delta) :
    Price (p + grade s - 110*tolerance s)
      (residual s G M (g+t • f) - residual s G M g) := by
  intro X
  let N := fun t : K => plus M (g + t • f)
  have live {u} (h : u ∈ delta) : (N u).Live := (safe u h).1.live
  have line Y : (fun u => (N u).g Y) =
      fun u => M.g Y + flesh (g Y) + u • flesh (f Y) := by
    funext u
    change M.g Y + flesh (g Y + u • f Y) = _
    rw [map_add, map_smul, add_assoc]
  have fam : ArcFamily (fun u => (N u).g) (disc (tolerance s) X) :=
    ⟨fun u h => (safe u h).1.uniform.hol X, fun Y _ => by rw [line]; exact .line ..⟩
  let D := fun u => (N u).realDen X
  have ad : Arc D := (fam.at_point (.disc ..)).density
    (fun _ h => (live h).det X) (.const M.lam)
  have derivative {u} (h : u ∈ delta) :
      difZ (fun q => atlas (D q)) u 1 = (N u).L f X := by
    rw [(ad.hol.atZ (WideZ.delta.near h)).difZ_linear]
    have eq : difZ D u 1 = linDensity (N u).lam (vol (N u).g) (N u).g
        (fun Y => difZ (fun q => (N q).g Y) u 1) X :=
      difZ_density (fam.niceJoint h (.disc ..))
        ⟨(live h).sym X, isUnit_iff_ne_zero.mpr ((live h).neg X).ne⟩ M.lam
    rw [eq]
    simp_rw [line, speed]
    calc
      _ = (N u).L (fun Y => atlas (flesh (f Y))) X :=
        (live h).fieldLive.L_cast (hf.toYoung.linear flesh).reg X
      _ = _ := by simp_rw [atlas_flesh hf.reality]

  let c₀ := dense M X + (A).L g X
  let R := fun u : K => (c₀ + u • (A).L f X) - atlas (D u)
  have aR : Arc R := (.line .. : Arc _).sub (ad.linear _)
  have cost u (h : u ∈ delta) : Price (p + grade s - 110*tolerance s) (difZ R u 1) := by
    have near := WideZ.delta.near h
    unfold R
    rw [((Arc.line ..).hol.atZ near).difZ_sub ((ad.linear _).hol.atZ near), derivative h, speed]
    have q := (safe u h).1.linear_lip c.medium c.good.valid.still (safe u h).2
      (hf.uniform.mono' (filament_le s)) pf X
    change Price _ ((N u).L f X - (A).L f X) at q
    simpa only [neg_sub] using q.neg
  have atPath {u} (h : u ∈ delta) : R u = residual s G M (g+u • f) X := by
    have cast : atlas (D u) = dense (plus M (g+u • f)) X := (live h).fieldLive.density_cast X
    have law := c.medium.live.fieldLive
    have eq : (A).L (u • f) = u • (A).L f := by
      simpa only [IsScalarTower.algebraMap_smul] using law.L_smul hf.reg (algebraMap K KC u)
    unfold R c₀ residual
    rw [cast,law.L_add hg.reg (hf.smul u).reg, eq]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    abel
  have fin := aR.price_sub_of_difZ cost ht (mem_delta.mp ht).price
  rw [add_zero, atPath ht, atPath zero_mem_delta, zero_smul, add_zero] at fin
  exact fin

theorem Setup.dimming (c : Setup s G M xe η) : Dimming s G M η where
  glow h := (c.mediumM.nonlinear.sub (c.fleck h).nonlinear).add (c.medium.linear h.glow)
  lip {f g p} h k hp := by
    have hf : 0 < fare s := by xpay s.weight_pos []
    have hf' : grade s ≤ -(fare s) + (η-fare s) :=
      le_trans (by xpay s.weight_pos [])
        (add_le_add (le_refl (-fare s)) (sub_le_sub_right c.budget_le (fare s)))
    let b := mon (-fare s) • (f-g)
    have bg : Glow s b := (h.glow.sub k.glow).smul _
    have bn : NormalF b := (h.normal.sub k.normal).smul (fun _ => mon (-fare s))
    have pb : Price (grade s) b := ((Price.mon _).smul (h.price.sub k.price)).mono hf'
    have pg : Price (grade s) g := k.price.mono (by linarith only [hf,hf'])
    have safe t (ht : t ∈ delta) :
        Medium s (plus M (g+t • b)) ∧ ClosePilot (plus M (g+t • b)) A (grade s) := by
      have price : Price (grade s) (g+t • b) := pg.add
        (((mem_delta.mp ht).price.smul pb).mono (zero_add _).ge)
      refine ⟨c.mediumM.add_glow (k.glow.add (bg.smul t))
        (k.normal.add (bn.smul fun _ => t)) price (tol_grade s), ?_⟩
      have d := close_plus M price
      constructor
      · simpa only [sub_add_sub_cancel] using d.1.add c.closeM.1
      · simpa only [sub_add_sub_cancel] using d.2.add c.closeM.2
    have q := c.on_path k.glow bg ((Price.mon _).smul hp) safe ((Price.mon _).high hf)
    have endpt : g + mon (fare s) • b = f := by
      unfold b
      rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel]
    rw [endpt] at q
    exact q.mono (by eprice [s.weight_pos])

omit [Zoom] [Request] [Design] [Forecast]

theorem install [GenericTheory] [PlaneTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory] [FourierTheory]
    [Surface] [Kick] [Edge] [RoundKit] [ReedRows] [Ladder] :
    Beacon where
  install := by
    intro _ _ _ _ s G η xe m valid calm width still through delta edge cheap
    have c := prepare ⟨valid,calm,width⟩ still through delta edge cheap
    obtain ⟨B, h⟩ := c.light c.dimming
    have z : Reed.echoes 0 := ⟨0,fun _ _ _ => (smul_zero _).symm⟩
    have q := h.flame (Reed.upgrade Reed.echoes z (fun hl => Reed.film_song hl))
    unfold pop at q
    rw [pop_push] at q
    exact ⟨_,q⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.LampWorks.install

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks
