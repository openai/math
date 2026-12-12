module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SheetReturns
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Growth
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Schwarz
import OAI.AlgebraicGeometry.ZilberPink.Period.Analytic

/-!
# Return proximity
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence PeriodBounds Period Groups Set Metric _root_.Topology Matrix
open Real (exp exp_pos exp_le_exp)

variable {ι : Type} [Fintype ι] {i : FI} {X : AffineSystem i}
variable {π : i → ι} {j : X.patch} {r : Root ι} {x : ι → ℂ} {d : ℝ}

open scoped Matrix.Norms.Operator in
private lemma smooth {g} (good : X.Good) (sheet : r.Sheet x d g)
    (maps : MapsTo g (r.globe x d) (area X π j r x)) (a b : X.n) :
    AnalyticOnNhd ℂ (fun t => (X.P j (g t ∘ π)).val a b) (r.globe x d) := by
  intro t ht
  let y := fun t => g t ∘ π
  have an : AnalyticAt ℂ y t := analyticAt_pi_iff.mpr
    fun k => analyticAt_pi_iff.mp (sheet.analytic _ ht) (π k)
  obtain ⟨Q,hQ,e,-⟩ := good.P_jet (area_sector (maps ht) : y t ∈ _)
  let p : Matrix X.n X.n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ⟨⟨(· a b),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  refine ((p.analyticAt _).comp (hQ.comp (f := y) an)).congr ?_
  refine (e.comp_tendsto (tendsto_nhdsWithin_iff.mpr ⟨an.continuousAt,?_⟩)).fun_comp p
  filter_upwards [isOpen_ball.mem_nhds ht] using fun _ hw => area_sector (maps hw)

open scoped Matrix.Norms.Elementwise in
lemma Ticket.fine {D : RootModel ι X} {q} (ticket : Ticket D π j r x q)
    {g} (good : X.Good) (hd : 0 ≤ d) (sheet : r.Sheet x d g)
    (maps : MapsTo g (r.globe x d) (area X π j r x))
    {H ρ L k η} (deep : d + X.bud * (d+2) + 1 + d ≤ L)
    (hr : 0 < ρ) (reach : ReturnBounds.Reaches (r.globe x (L+L)) H ρ)
    (hk : 0 ≤ k) (saving : q^3 * H ≤ ρ * k^(1-η)) :
    Supply D.Y D.cc (D.region π j r x ∩ {m | D.close π j x (exp (-L)) m})
      (finePrice k η) := by
  have hb : 0 ≤ X.bud * (d+2) := by positivity
  have sub := Root.globe_mono (r := r) (x := x) (by linarith : d ≤ L + L)
  refine (ticket.passengers good sheet maps (exp_pos _) sub hr reach).mono ?_
    (fun _ _ _ h => h.fine (zero_lt_one.trans_le ticket.one_le) hk saving)
  rintro m ⟨memb,t,ht,e⟩
  have last (B : ℝ) (hB : B ≤ L) : exp B * dist t (r.param x) ≤ exp (-L) := by
    refine (mul_le_mul_of_nonneg_left (mem_ball.mp ht).le (exp_pos _).le).trans ?_
    rw [← Real.exp_add, exp_le_exp]
    linarith
  refine ⟨memb,?_,fun a b => ?_⟩
  · rw [← e]
    exact (sheet.displacement (sub ht)).trans (last _ (by linarith))
  · rw [memb.2,← e]
    have bound := ball_dist (smooth good sheet maps a b).differentiableOn (fun w hw =>
      (norm_entry_le_entrywise_sup_norm _).trans ((le_max_left ..).trans
        (period_bound good hd (area_sector (maps hw)) (sheet.norm hw)))) (sub ht)
    rw [sheet.center] at bound
    exact bound.trans (last _ (by linarith))

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
