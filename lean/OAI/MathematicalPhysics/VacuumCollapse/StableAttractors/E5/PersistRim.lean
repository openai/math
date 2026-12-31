module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Geometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

-- internal

/-!
# Stability of temporal and strict-rim hypotheses

Open conditions that persist under convergence of periodic metric
values on a tube. Used when varying the metric of a block; the limit
needn't be assumed periodic.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false

open Cyl ER

variable {b : Wave.Boundary} {L R : ℝ}

/-- Fold by an integer number of periods. -/
@[expose] def Fold (L : ℝ) (x y : X 4) := ∃ n : ℤ, x = y + X.cons (n * L) 0

theorem Fold.eq {x y : X 4} (h : Fold L x y)
    {A : Type} {f : X 4 → A} (hp : Periodic f L) : f x = f y := /-impl-/ by
  obtain ⟨n, rfl⟩ := h
  exact hp.int_mul n y

/-- Fold an internal point into the fundamental block and take a limit.

Version of the slip trick (`PeriodCompact.slip_cv`) phrased using
`fold_box` and the opposite sign. -/
theorem fold_cv (hL : 0 < L) {x : ℋ (X 4)} (hx : Ev (x ∈ tube R)) :
    ∃ y : ℋ (X 4), Ev (y ∈ Wave.cyl (ball R) 0 L) ∧ Ev (Fold L x y) ∧
      ∃ p ∈ Wave.cyl (ball R) 0 L, Cv y p := /-impl-/ by
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp (hx.mono (fold_box 0 hL))
  obtain ⟨hy, hf⟩ := Ev.and_iff.mp hy
  simp only [box, zero_add] at hy
  exact ⟨y, hy, hf, exists_cv_mem (compact_cyl (ball_compact R) ..) hy⟩

variable {g : TenF} {a : ℋ TenF}

theorem Rim.persists (h : Rim b R g) (hL : 0 < L) (hp : Ev (Periodic a L))
    (hc : ∀ x : ℋ (X 4), Ev (x ∈ tube R) → ∀ y ∈ tube R, Cv x y → Cv (a x) (g y)) :
    Ev (Rim b R a) := /-impl-/ by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have xm : Ev (x ∈ tube R) := hx.mono fun e => e.le
  obtain ⟨y, hy, hf, p, pm, hcy⟩ := fold_cv hL xm
  have rp : rad p = R := by
    refine hcy.mem_closed (isClosed_eq continuous_rad continuous_const) ?_
    evt [hx, hf] with hx hf
    exact (hf.eq (fun _ => rad_shift ..)).symm.trans hx
  have ha := hc y (hy.mono fun h => h.2) p pm.2 hcy
  have he := Cv.ev (hcy.prodMk_nhds ha) (Strict.near (h p rp))
  evt [hp, hf, he] with hp hf he
  rw [hf.eq hp]
  obtain ⟨n, e⟩ := hf
  rw [e]
  exact he.shift _

theorem temporal_persists (h : ∀ x ∈ tube R, Temporal (unpack (g x)))
    (hL : 0 < L) (hp : Ev (Periodic a L))
    (hc : ∀ x : ℋ (X 4), Ev (x ∈ tube R) → ∀ y ∈ tube R, Cv x y → Cv (a x) (g y)) :
    Ev (∀ x ∈ tube R, Temporal (unpack (a x))) := /-impl-/ by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  obtain ⟨y, hy, hf, p, pm, hcy⟩ := fold_cv hL hx
  have ha := hc y (hy.mono fun h => h.2) p pm.2 hcy
  evt [hp, hf, ha.ev (temporal_eventually (h p pm.2))] with hp hf ht
  rwa [hf.eq hp]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5
