module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Para
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-!
# Pointwise jet and wave estimates

Control the first jet and acceleration via gauge estimates on
the coefficients, field and its derivatives. For moderate growth
one can test uniformly over gauges for larger scales. We also
give criteria for negligibility, lifting an estimate tested in
such gauges (`negl_lift`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Sat.Tactic

open Wave
open scoped Accelerate

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞} {x : X 4}

@[simp] theorem first_none (u : X 4 → E) (x) : first u x none = u x := rfl

@[simp] theorem first_some (u : X 4 → E) (x i) :
    first u x (some i) = pd i u x := jet_pd ..

theorem first_reg {u : X 4 → E} (hu : CAt (n+1) u x) :
    CAt n (first u) x :=
  hu.jet (hu.pd 0 le_rfl)

end

variable {ι : Type} [Fintype ι]
variable {K L : Scale} {G : Gauge}

theorem larger (K : Scale) : ∃ L : Scale, L.Bd 0 K.val := by
  simpa only [and_true] using K.exists_bigger (fun _ => True) (by sati) (by intros; trivial)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem negl_lift {x : ℋ E} {y : ℋ F} (hx : K.Negl x)
    (h : ∀ L : Scale, L.Bd 0 K.val → L.g.Dom y ‖x‖) : K.Negl y := by
  obtain ⟨L, hl, he⟩ := K.exists_bigger_negl (fun _ : Unit => x) (fun _ => hx)
  exact Scale.Negl.of_boost hl (Scale.of_dom_bd (h L hl) ((he () (-1)).norm)) (by norm_num)

end

section

variable {E : Type} [NormedAddCommGroup E] {z : ℋ ℝ}
  [NormedSpace ℝ E] {u : ℋ (X 4 → E)} {x : ℋ (X 4)}

theorem sym_first {n : ℕ∞} (h : G.Sym (n+1) u x 1 z) :
    G.Sym n (first u) x 1 z := by
  apply Gauge.Sym.pi
  rintro (_|i)
  · exact h.lower le_self_add
  · simp only [first_some]
    simpa only [Pi.one_apply, mul_one] using h.pd i le_rfl

theorem first_dom (h : G.Sym 1 u x 1 z) : G.Dom (first u x) z :=
  (sym_first (n := 0) h).val

theorem sym_of_first (h : G.Dom (first u x) z) (hu : Ev (CAt 1 u x)) :
    G.Sym 1 u x 1 z := by
  refine Gauge.Sym.of_one_cost (UCAt.of_ev hu) (fun w hw _ => ?_)
  have hi : w.length ≤ 1 := by exact_mod_cast hw
  match w with
  | [] => exact h.coord none
  | [i] => simpa only [first_some] using! h.coord (some i)
  | _::_::_ => simp at hi

theorem first_pull_negl {φ : ℋ (X 4 → X 4)}
    (hφ : ∀ L : Scale, L.Bd 0 K.val → L.g.Drift 1 φ x 1 1)
    (hu : Ev (CAt 1 u (φ x))) (h : K.Negl (first u (φ x))) :
    K.Negl (first (u ∘ φ) x) :=
  negl_lift h fun L hl => first_dom
    ((sym_of_first Gauge.Dom.self_norm hu).comp (hφ L hl).fits_one)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ℋ (Coeff ι)} {u : ℋ (X 4 → ι → E)} {x : ℋ (X 4)} {z w : ℋ ℝ}

theorem top_dom {p : ℋ WP} {u : ℋ (X 4 → E)}
    (h : G.Dom p z) (hu : ∀ i j : Fin 4, G.Dom (pds [i, j] u x) w) :
    G.Dom (p.acc u x) (z*w) := by
  unfold WP.acc WP.vel
  apply Gauge.Dom.add
  · refine Gauge.Dom.sum _ fun i _ => Gauge.Dom.sum _ fun j _ => ?_
    exact ((h.fst.coord i).coord j).smul (hu _ _)
  · refine Gauge.Dom.sum _ fun i _ => ?_
    exact ((h.snd.coord i).const_mul 2).smul (hu _ _)

theorem low_dom {Y : ℋ (Option (Fin 4) → ι → E)}
    (h : G.Dom a.low z) (hu : G.Dom Y w) :
    G.Dom (a.lower Y) (z*w) := by
  refine Gauge.Dom.pi fun i =>
    Gauge.Dom.sum _ fun k _ => Gauge.Dom.sum _ fun j _ => ?_
  exact (((h.coord k).coord i).coord j).smul ((hu.coord k).coord j)

theorem acc_dom (h : G.Dom a z) (hu : G.Sym 2 u x 1 w) :
    G.Dom (a.acc u x) (z*w) :=
  (top_dom (p := a.p) (u := u) h.fst fun i j =>
    hu.bound_one [i, j] (le_refl 2)).add
      (low_dom (a := a) h.snd (first_dom (hu.lower (by decide))))

theorem acc_negl (h : K.Negl a) (hu : ∀ L : Scale, L.Bd 0 K.val → L.g.Sym 2 u x 1 1) :
    K.Negl (a.acc u x) :=
  negl_lift h fun L hl => by
    simpa only [mul_one] using acc_dom (a := a) Gauge.Dom.self_norm (hu L hl)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
