module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge.FarTame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.PastFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compact trace perturbation

Use time `p = (-u)^(-1/4)`. Take a limit of `p^5` times the weighted perturbation,
on surfaces of fixed product `(-u)y` tending to zero. Uniform symbol estimates
give a C¹ limit vanishing at time zero.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge.Compact

set_option autoImplicit false

open Filter Topology Set Gauge
open DN PastFlow
open scoped Accelerate FastAdditive

@[expose] public section

abbrev Spin := Quaternion ℝ
abbrev Label := ℝ × Spin

def zone : Set Label := {a | a.1 < 1 ∧ a.2 ≠ 0}

def unit (s : Spin) := ‖s‖⁻¹ • s

def args (n : ℕ) (a : Label) : Shell :=
  ((Real.log a.1 + Real.log a.1, n - (Real.log a.1 + Real.log a.1)), unit a.2)

def row (G p : ℝ) (n : ℕ) := Real.exp (G - 2*(n - (Real.log p + Real.log p)))

structure Trace (δ : DN.Field) (Δ : Label → State) : Prop where
  smooth (a) : a ∈ zone → CAt 1 Δ a
  zero (a) : a ∈ zone → a.1 ≤ 0 → Δ a = 0
  limit {p s} : p ∈ I → ‖s‖ = 1 →
    Cv (p^5 • δ (args Cur.n (p,s))) (Δ (p,s))

end

variable {G d p : ℝ} {s : Spin}

lemma isOpen_zone : IsOpen zone :=
  (isOpen_lt continuous_fst continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const)

lemma norm_unit (hs : s ≠ 0) : ‖unit s‖ = 1 := by
  simp [unit, norm_smul, hs]

public lemma nz (hs : ‖s‖ = 1) : s ≠ 0 :=
  norm_pos_iff.mp (hs.symm ▸ zero_lt_one)

public lemma unit_eq (hs : ‖s‖ = 1) : unit s = s := by simp [unit, hs]

public lemma row_cv (G p) : Cv (row G p Cur.n) 0 :=
  Real.tendsto_exp_atBot.comp (g := Real.exp) <| show
      Follows (G - 2*(Cur.n - (Real.log p + Real.log p))) atBot by
    refine tendsto_atBot.2 (fun b => ?_)
    have h : Follows (Cur.n : ℋ ℝ) atTop := tendsto_natCast_atTop_atTop.comp follows_n
    exact (h.ev (eventually_ge_atTop ((G-b)/2 + 2*Real.log p))).mono fun h => by linarith

public lemma D_eq (hp : p ∈ I) (s n) : D (args n (p,s)) = (p^4)⁻¹ := by
  have := Real.exp_nat_mul (Real.log p) 4
  norm_num [Real.exp_log hp.1] at this
  rw [← this, ← Real.exp_neg]
  unfold D
  congr 1
  simp only [args]; ring

public lemma w_eq (hp : p ∈ I) (s n) : w (args n (p,s)) = p^6 := by
  have := Real.exp_nat_mul (Real.log p) 6
  norm_num [Real.exp_log hp.1] at this
  rw [← this]
  unfold w
  congr 1
  simp only [args]; ring

public lemma point_eq (hp : p ∈ I) (hs : ‖s‖ = 1) (G n) :
    point G (args n (p,s)) = ((u p, row G p n), s) := by
  rw [point, D_eq hp, args, unit_eq hs]
  rfl

public lemma point_mem (hd : 0 < d) (hp : p ∈ I) (hs : s ≠ 0) (G n) :
    point G (args n (p,s)) ∈ tube (strip G d) := by
  refine ⟨⟨?_, Real.exp_pos _, ?_⟩, norm_unit hs⟩
  · change -D _ ≤ _
    rw [D_eq hp]
    exact le_add_of_le_of_nonneg (u_lt hp).le hd.le
  · simp only [point, neg_neg, D, args, ← Real.exp_add, Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) n]

def tail (δ : DN.Field) (n : ℕ) (a : Label) :=
  if 0 < a.1 then a.1^5 • δ (args n a) else 0

variable {e : Exterior} {v r δ : DN.Field}
variable (hd : 0 < d) (t : Tracks G d v e r δ)

include hd t

lemma off {a : Label} (ha : a ∈ zone) (x : ℋ Label) (hx : Cv x a) (hne : Ev (x.1 ≠ 0)) :
    OB 2 (tail δ Cur.n) x (x.1^2) := by
  by_cases pos : Ev (0 < x.1)
  swap
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr pos, hne] with h hne
    have lt : x.1 < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds lt] with y (hy : y.1 < 0)
    exact ite_eq_right hy.not_gt
  have z := hx.ev (isOpen_zone.mem_nhds ha)
  have fst : ordinary.Drift 2 Prod.fst x (fun _ => x.1⁻¹) x.1 :=
    Drift.coord_self (x := x) (Sum.inl ()) (Dom.of_le (hne.mono fun h => by simp [h]))
  have tm := fst.log Dom.refl hne
  have su : CAt 2 (fun y => unit y.2) a :=
    ((contDiffAt_snd.norm ℝ ha.2).inv (norm_ne_zero_iff.mpr ha.2)).smul contDiffAt_snd
  have cost : ordinary.Dom (1 : ℋ ℝ) x.1⁻¹ := Dom.of_le (by
    evt [z, pos]
    simp [abs_of_pos pos]
    exact (one_le_inv₀ pos).mpr z.1.le)
  have curve : ordinary.Drift 2 (args Cur.n) x (fun _ => x.1⁻¹) 1 :=
    ((tm.add tm).prodMk ((Drift.const _).sub (tm.add tm))).prodMk
      ((CvJet.fixed su hx).sym.cost_iso cost).drift

  have ob : OB 2 δ (args Cur.n x) 1 := (t.ob _ (by
    evt [z, pos]
    exact point_mem hd ⟨pos,z.1⟩ z.2 _ _)).lower (by decide)
  have s := smul_left ((fst.sym Dom.refl).pow 5) (ob.comp curve.fits_one)
  refine (s.decost (n := 2) le_rfl (fun j hj => Dom.of_le ?_)).congr ?_
  · evt [z, pos]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one pos.le z.1.le (by omega)
  · evt [pos]
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds pos] with y hy
    exact ite_eq_left hy

lemma bounded (a : Label) (ha : a ∈ zone) (x : ℋ Label) (hx : Cv x a) :
    OB 2 (tail δ Cur.n) x 1 := by
  refine Sym.mono ?_ (Cv.dom (hx.fst_nhds.pow 2))
  obtain ⟨p,s⟩ := a
  by_cases hp : p = 0
  · subst p
    exact sym_fill (n := 2)
      (fun y _ h => h.mono fun hh => ite_eq_right (not_lt.mpr hh.le))
      (off hd t ha) hx
  exact off hd t ha x hx (hx.fst_nhds.eventually_ne hp)

public lemma trace : ∃ Δ, Trace δ Δ := by
  obtain ⟨Δ,h⟩ := exists_cvJet (k := 1) isOpen_zone (bounded hd t)
  refine ⟨Δ, fun a ha => (h a ha _ cv_const).reg, fun a ha na => ?_, ?_⟩
  · exact tendsto_nhds_unique ((h a ha _ cv_const).val.congr_ev
      (Ev.all (ite_eq_right na.not_gt))) cv_const
  intro p s hp hs
  exact (h (p,s) ⟨hp.2, nz hs⟩ _ cv_const).val.congr_ev (Ev.all (ite_eq_left hp.1))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge.Compact
