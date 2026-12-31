module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.FaceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Match
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticalBand

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Bridge

-- internal

/-!
# Conformal system and geometry [V, Q2]

Bridge in both directions: solutions ↔ conformal spacetimes (allowing
regularity loss to extract a solution, and here extracting only on boxes).
Regularity margins in these interfaces are loose.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

public section
noncomputable section

open Set

theorem metric_form (x : Shell) (s : State)
    (hx : x.1.1 < 0) (h : ‖x.2‖ = 1) (hd : 0 < det s) :
    Opt.Form (project x) (metric x s) := /-impl-/
  (Geom.Here.point ⟨hx, h⟩ hd).form

theorem basis_det_ne (x : Shell) (s : State)
    (hx : x.1.1 < 0) (h : ‖x.2‖ = 1) (hd : 0 < det s) :
    (basis x s).det ≠ 0 := /-impl-/
  (Geom.Here.point ⟨hx, h⟩ hd).basis_det

theorem metric_f (x : Shell) (s : State)
    (hx : x.1.1 < 0) (h : ‖x.2‖ = 1) (hd : 0 < det s) :
    Opt.f (project x) (metric x s) = f s := /-impl-/
  (Geom.Here.point ⟨hx, h⟩ hd).opt_f

theorem metric_round (x : Shell) (s : State)
    (hx : x.1.1 < 0) (h : ‖x.2‖ = 1) (hd : 0 < det s) :
    Opt.Round (project x) (metric x s) ↔
      (horiz s).mm (horiz s).tp = Mat.one 2 := /-impl-/
  (Geom.Here.point ⟨hx, h⟩ hd).round_iff

variable {n : ℕ} {v : Field} {h : X 4 → Mat 4} {s : Set Plane}

/-- From a regular perfect solution on a Region get a matching conformal metric:
double-null vacuum (conformal rescaling physical and Ricci flat for y positive),
regular, Weyl vanishing at y zero. -/
theorem Sol.existsMetric (hv : Sol n v s) (hn : 3 ≤ n) (hs : Region s) :
    ∃ h, Matches v h s ∧ Opt.DNOn n h s := /-impl-/ by
  obtain ⟨m, c⟩ := Geom.descent hv (by omega) hs
  exact ⟨m, c.matchesRel, Geom.Full.dn hv.perfect c (by omega)⟩

/-- Extract a matching solution from a DNOn metric on a rectangular region.
Choose the angular frame map at y = y₀ by the
positive-definite square root convention. -/
theorem extract {a b c d y₀ : ℝ}
    (hs : Region s) (hbox : s = Icc a b ×ˢ Icc c d)
    (hy₀ : y₀ ∈ Icc c d) (hn : 3 ≤ n)
    (hh : Opt.DNOn (n+10) h s) :
    ∃ v, Sol n v s ∧ Matches v h s ∧
      ∀ x ∈ tube s, x.1.2 = y₀ → (horiz (v x)).PosDef := /-impl-/ by
  obtain ⟨v, sv, q, e⟩ := Geom.extract_box hs hn (Geom.dn_lower hh (by omega)) hbox
    (fun _ => hy₀)
  exact ⟨v, sv, q.matchesRel, fun x hx hy => (e x hx hy).1⟩

/-- If rounded and normalized at Scri, may take the frame normalized
there as well. -/
theorem extract_gauge {a b d : ℝ}
    (hs : Region s) (hbox : s = Icc a b ×ˢ Icc 0 d)
    (hab : -1 ∈ Icc a b) (hn : 3 ≤ n)
    (hh : Opt.DNOn (n+10) h s)
    (hnormal : ∀ z ∈ base s, uncY z = 0 → Opt.Normal h z) :
    ∃ v, Sol n v s ∧ Matches v h s ∧
      ∀ x ∈ tube s, x.1.2 = 0 → Gauge x.1.1 (v x) := /-impl-/ by
  obtain ⟨v, sv, q, e⟩ := Geom.extract_box hs hn (Geom.dn_lower hh (by omega)) hbox
    (t := 0) (fun i => ⟨le_rfl, i⟩)
  have hl : 1 ≤ (n:ℕ∞) := by exact_mod_cast show 1 ≤ n by omega
  refine ⟨v, sv, q.matchesRel, fun _ =>
    Geom.gauge_face (q.lower hl) sv.perfect hbox hab hnormal ?_⟩
  intro x hx hy
  exact (e x hx hy).2 (hnormal _ (Geom.base_proj hs hx) ((Geom.here hs hx).y.trans hy)).round

/-- Hessian equation through Scri. -/
theorem hess_uncY (hs : Region s)
    (hn : 2 ≤ n) (hh : Opt.DNOn n h s)
    {z} (hz : z ∈ base s) :
    hess h uncY z = (- uncY z) • schouten h z := /-impl-/
  Geom.hess_dn hs hn hh hz

/-- Identify trace of χ. -/
theorem Matches.chiTrace (hm : Matches v h s)
    (hs : Region s) (hn : 1 ≤ n) (hv : Sol n v s)
    {x} (hx : x ∈ tube s) (hh : CAt 1 h (project x)) {a b}
    (hab : Opt.IsPair (project x) (h (project x)) a b) :
    Opt.chiTrace h (project x) a b = trChi (v x) := /-impl-/
  Geom.read_trace hs hn hv hm hx hh hab

/-- Test positive physical expansion (intended at y > 0). -/
theorem Matches.expands (hm : Matches v h s)
    (hs : Region s) (hn : 1 ≤ n) (hv : Sol n v s)
    {x} (hx : x ∈ tube s) (hh : CAt 1 h (project x)) :
    Opt.Expands h (project x) ↔ 0 < trChi (v x) + 2 / x.1.2 := /-impl-/ by
  have p := Geom.point_sol hs hv hm x hx
  rw [← p.y]
  constructor
  · intro e
    obtain ⟨a, b, hp⟩ := p.exists_pair
    rw [← hm.chiTrace hs hn hv hx hh hp]
    exact e _ _ hp
  · intro e a b hp
    rw [hm.chiTrace hs hn hv hx hh hp]
    exact e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
