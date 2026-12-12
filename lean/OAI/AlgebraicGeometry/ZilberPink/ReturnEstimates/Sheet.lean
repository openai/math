module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalParameters
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ConnectedChart
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorCondition
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.AlgebraicLoad
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Cover
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Components
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Denominator
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Perturb
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Schwarz
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# A parameter sheet with controlled depth

Can also lay the sheet within the area.
Uses persistence and root magnitude estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Metric Real MvPolynomial Set

variable {ι : Type} [Fintype ι]

namespace Root

variable (r : Root ι)

/-- The open ball around the parameter point. -/
abbrev globe (x : ι → ℂ) (d : ℝ) :=
  ball (r.param x) (exp (-d))

structure Sheet (x : ι → ℂ) (d : ℝ) (g : (r.σ → ℂ) → ι → ℂ) : Prop where
  center : g (r.param x) = x
  analytic : AnalyticOnNhd ℂ g (r.globe x d)
  right {t} : t ∈ r.globe x d → r.param (g t) = t
  base {t} : t ∈ r.globe x d → g t ∈ r.base
  norm {t} : t ∈ r.globe x d → ‖g t‖ ≤ exp d

variable {r} {x : ι → ℂ} {d : ℝ}

omit [Fintype ι] in
lemma globe_center : r.param x ∈ r.globe x d :=
  mem_ball_self (exp_pos _)

omit [Fintype ι] in
lemma globe_mono {e} (le : d ≤ e) :
    r.globe x e ⊆ r.globe x d :=
  ball_subset_ball (exp_le_exp.mpr (neg_le_neg le))

namespace Sheet
variable {g} (h : r.Sheet x d g)
include h

lemma mono {e} (le : d ≤ e) : r.Sheet x e g :=
  let s := globe_mono (r := r) (x := x) le
  ⟨h.center, h.analytic.mono s, fun ht => h.right (s ht), fun ht => h.base (s ht),
    fun ht => (h.norm (s ht)).trans (exp_le_exp.mpr le)⟩

lemma stems {t} (ht : t ∈ r.globe x d) : r.Stem (g t) g := by
  constructor <;> rw [h.right ht]
  · exact h.analytic t ht
  · filter_upwards [isOpen_ball.mem_nhds ht] using fun _ => h.base
  · filter_upwards [isOpen_ball.mem_nhds ht] using fun _ => h.right

lemma stem : r.Stem x g :=
  h.center ▸ h.stems globe_center

lemma within {s : Set (ι → ℂ)} (hs : MapsTo g (r.globe x d) s) :
    MapsTo g (r.globe x d) (connectedComponentIn s x) :=
  image_subset_iff.mp (((convex_ball ..).isPreconnected.image g
    h.analytic.continuousOn).subset_connectedComponentIn
      ⟨_,globe_center,h.center⟩ hs.image_subset)

lemma hull {t} (ht : t ∈ r.globe x d) : g t ∈ r.hull x :=
  subset_closure (h.within (fun _ => h.base) ht)

lemma displacement {t} (ht : t ∈ r.globe x d) :
    dist (g t) x ≤ exp (d+1+d) * dist t (r.param x) := by
  simpa only [h.center] using ball_dist h.analytic.differentiableOn (fun _ => h.norm) ht

end Sheet

open OAI.NumberTheory.Transcendence Arith PeriodBounds ReturnBounds

private def castP := map (σ := r.σ) (algebraMap ℤ ℂ)

private lemma good_globe
    (hd : 10 ≤ d) (hi : Nat.card ι ≤ d) (hn : Nat.card r.σ ≤ d)
    (size : r.Size d d) (hx : x ∈ r.base) (load : Load (r.param x) d d)
    {t} (ht : t ∈ r.globe x (d^80)) :
    r.e.Good t := by
  have pay : Mass (d^8) (d^8) (castP (r := r) r.e.D) :=
    Mass.of_int (by scl only [hd]) (by positivity)
      ((size_D size hd le_rfl hn hi).mono (by scl only [hd]) (by rw [← pow_succ]))
  have le : d ≤ d^8 := by scl only [hd]
  have h := pay.persist (by linarith) (hn.trans le) (load.mono le le)
    (by rw [castP,eval_map]; exact (r.solves hx).good.ne_zero)
    (by rw [← pow_mul]; exact (mem_ball.mp ht).le : dist t _ ≤ _)
  rw [castP,eval_map] at h
  exact isUnit_iff_ne_zero.mpr (norm_pos_iff.mp ((exp_pos _).trans_le h))

private lemma norm_near
    (hd : 4 ≤ d) (hn : Nat.card r.σ ≤ d)
    (size : r.Size d d) (hx : x ∈ r.base) (load : Load (r.param x) d d)
    {y} (hy : y ∈ r.base)
    (near : dist (r.param y) (r.param x) ≤ exp (-(d^10))) :
    ‖y‖ ≤ exp (d^80) := by
  rw [pi_norm_le_iff_of_nonneg (exp_pos _).le]
  intro i
  have gy := (r.solves hy).good
  have root : (r.e.poly i (r.param y)).IsRoot (y i) :=
    (r.e.eval_poly ..).trans ((r.solves hy).value i)
  refine (norm_root_le (gy.poly_ne i) root (a := exp (d^10)) ?_).trans (by scl only [hd])
  have pay n : Mass d d (castP (r := r) ((r.e.univar i).coeff n)) :=
    Mass.of_int (by linarith) (by positivity) ((size i).optionCoeff n)
  have lead := (pay (r.e.deg i)).persist hd hn load
    (by rw [castP,eval_map]; exact ((r.solves hx).good.lead i).ne_zero) near
  intro n
  have top := (pay n).eval_bound hd hn (load.near hd (near.trans (by scl only [hd])))
  rw [castP,eval_map] at lead top
  rw [Polynomial.leadingCoeff, gy.natDegree,Equations.poly,
    Polynomial.coeff_map,Polynomial.coeff_map]
  exact top.trans (le_trans (by scl only [hd])
    (mul_le_mul_of_nonneg_left lead (exp_pos _).le))

lemma lay
    (hd : 10 ≤ d) (hi : Nat.card ι ≤ d)
    (size : r.Size d d) (hx : x ∈ r.base) (load : Load (r.param x) d d) :
    ∃ g, r.Sheet x (d^80) g := by
  have hn : Nat.card r.σ ≤ d :=
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ r.inj)).trans hi
  obtain ⟨g,an,c,sec⟩ := r.section_on (convex_ball ..) isOpen_ball
    (fun _ => good_globe hd hi hn size hx load) hx globe_center
  refine ⟨g,c,an,fun ht => (sec _ ht).2,fun ht => (sec _ ht).1,fun ht =>
    norm_near (by linarith) hn size hx load (sec _ ht).1 ?_⟩
  rw [(sec _ ht).2]
  exact (mem_ball.mp ht).le.trans (by scl only [hd])

end Root

open Period OAI.NumberTheory.Transcendence.Groups

theorem InArea.lay {i : FI} {X : AffineSystem i} {pr : i → ι} {j : X.patch}
    {r : Root ι} {x} (h : InArea X pr j r x)
    {c} (safe : Safe c X.base (X.U j))
    {d : ℝ} (hd : 10 ≤ d) (hi : Nat.card ι ≤ d)
    (size : r.Size d d) (load : Load x d d) :
    ∃ g, r.Sheet x (d^c + (d^80 + 1 + d^80)) g ∧
      MapsTo g (r.globe x (d^c + (d^80 + 1 + d^80))) (area X pr j r x) := by
  obtain ⟨g,s⟩ := Root.lay hd hi size h.mem (load.comp _)
  have le : d^80 ≤ d^c + (d^80 + 1 + d^80) :=
    le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))
  have s' := s.mono le
  refine ⟨g,s',s'.within fun t ht => ⟨s'.base ht,?_⟩⟩
  have near : dist (g t) x < exp (-(d^c)) := by
    refine (s.displacement (Root.globe_mono le ht)).trans_lt
      ((mul_lt_mul_of_pos_left (mem_ball.mp ht) (exp_pos _)).trans_eq ?_)
    rw [← exp_add]
    congr 1
    ring
  exact (safe.pull h.inj h.projects).margin (r.mem_hull h.mem)
    (s'.hull ht) (by linarith) load.entry near h.sector

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
