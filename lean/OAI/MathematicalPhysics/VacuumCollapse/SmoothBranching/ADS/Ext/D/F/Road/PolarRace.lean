module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool

/-!
# Derivative races

Costs for the different pocket coordinate derivatives through
a hood. Kept independent of layout commissioning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Spool

variable [Request] [Design] [Forecast] [Zoom]

theorem hood_wide (r : Road) (w : GaugeWidth) (z : Place) :
    WideZ (r.hood w z) :=
  (.prod (.disc ..) (.prod (.disc ..) (.disc ..)))

variable {r : Road} {w : GaugeWidth} {z z' : Place} {p : ℝ}

theorem hood_mem : z ∈ r.hood w z :=
  ⟨mem_disc_self, mem_disc_self, mem_disc_self⟩

theorem hood_disc (ht : r.c.η ≤ p)
    (hx : r.c.normalWidth r.center w z.2.1 ≤ p)
    (hy : r.c.yWidth r.center z.2.1 ≤ p) :
    disc p z ⊆ r.hood w z := by
  rw [disc_prod p z, disc_prod p z.2]
  exact Set.prod_mono (disc_anti ht) (Set.prod_mono (disc_anti hx) (disc_anti hy))

/-- Width fee per coordinate derivative. Parameter u charges for pocket
time velocity. -/
def race (r : Road) (w : GaugeWidth) (z : Place) (u : ℝ) : Fin 4 → ℝ :=
  ![r.c.η + u, 0, r.c.normalWidth r.center w z.2.1, r.c.yWidth r.center z.2.1]

variable {u : ℝ}

private theorem crosses {t : K} (ht : t ∈ delta) (hz : z' ∈ r.hood w z) {v : Place}
    (a : Price r.c.η v.1)
    (b : Price (r.c.normalWidth r.center w z.2.1) v.2.1)
    (c : Price (r.c.yWidth r.center z.2.1) v.2.2) :
    z' + t • v ∈ r.hood w z :=
  ⟨disc_subset hz.1 (mapsTo_line_disc _ a ht),
    disc_subset hz.2.1 (mapsTo_line_disc _ b ht),
    disc_subset hz.2.2 (mapsTo_line_disc _ c ht)⟩

theorem hood_race (time : Price (-u) (r.c.b.pocketUnit * r.c.b.red))
    (hz : z' ∈ r.hood w z) (i) {t : K} (ht : t ∈ delta) :
    z' + t • mon (r.race w z u i) • r.c.velocity i ∈ r.hood w z := by
  rw [Chance.velocity_eq]
  have k0 {q} (a : K) : Price q (a * 0) := by rw [mul_zero]; exact Price.zero
  have p0 {q} (a : K) : Price q (a • (0 : Pair)) := by rw [smul_zero]; exact Price.zero
  have k1 {q} : Price q (mon q * 1) := by rw [mul_one]; exact Price.mon _
  fin_cases i
  · exact crosses ht hz ⟨((Price.mon (r.c.η + u)).mul time).mono (by simp), k0 _⟩ (k0 _) (k0 _)
  · exact crosses ht hz (p0 _) (k0 _) (k0 _)
  · exact crosses ht hz (p0 _) k1 (k0 _)
  · exact crosses ht hz (p0 _) (k0 _) k1

theorem dp_price [ArcTheory] {V : Type} [AddCommGroup V] [Module K V]
    [Prices V] [Arcs V] [Cart V] {f : Place → V}
    (time : Price (-u) (r.c.b.pocketUnit * r.c.b.red))
    (hf : Hol f (r.hood w z)) (hp : ∀ y ∈ r.hood w z, Price p (f y))
    (hz : z' ∈ r.hood w z) (i) :
    Price (p - r.race w z u i) (r.c.dp i f z') :=
  hf.price_difZ_scaled hp fun _ ht => by
    rw [neg_neg]
    exact hood_race time hz i ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road
