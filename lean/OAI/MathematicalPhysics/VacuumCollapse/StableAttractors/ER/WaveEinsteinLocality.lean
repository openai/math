module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Locality for the frozen equation

Changing fields off a neighborhood doesn't change the jet, hence doesn't
change the equation at a point. More generally one can work directly with
equalities of partial derivatives through the required order; no additional
regularity needed (`_eq_of_jets`, accepting e.g. `JEq.jets`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Filter Topology

variable {x y : X 4}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X 4 → E}

lemma grad4_eq_of_jets
    (h : ∀ w : List (Fin 4), (w.length : ℕ∞) ≤ 1 → pds w f x = pds w g y) :
    grad4 f x = grad4 g y :=
  funext fun i => h [i] (by simp)

lemma hes4_eq_of_jets
    (h : ∀ w : List (Fin 4), (w.length : ℕ∞) ≤ 2 → pds w f x = pds w g y) :
    hes4 f x = hes4 g y :=
  funext fun i => funext fun j => h [i, j] (by simp)

lemma grad4_congr (h : f =ᶠ[𝓝 x] g) : grad4 f x = grad4 g x :=
  grad4_eq_of_jets fun w _ => pds_congr w h

lemma hes4_congr (h : f =ᶠ[𝓝 x] g) : hes4 f x = hes4 g x :=
  hes4_eq_of_jets fun w _ => pds_congr w h

end

namespace Frozen

variable {s t : Frozen} {g g' h h' : TenF}

lemma data_eq_of_jets
    (ha : ∀ w : List (Fin 4), (w.length : ℕ∞) ≤ 1 → pds w s.a x = pds w t.a y)
    (hl : s.lam x = t.lam y) (hf : s.f x = t.f y) :
    s.data x = t.data y := by
  have hv : s.a x = t.a y := ha [] (by simp)
  unfold data
  rw [hv, grad4_eq_of_jets ha, hl, hf]

lemma data_congr_at (ha : s.a =ᶠ[𝓝 x] t.a) (hl : s.lam x = t.lam x) (hf : s.f x = t.f x) :
    s.data x = t.data x :=
  data_eq_of_jets (fun w _ => pds_congr w ha) hl hf

lemma input_eq_of_jets
    (hg : ∀ w : List (Fin 4), (w.length : ℕ∞) ≤ 2 → pds w g x = pds w g' y)
    (hd : s.data x = t.data y) :
    s.input g x = t.input g' y := by
  have hv : g x = g' y := hg [] (by simp)
  have hp : grad4 g x = grad4 g' y :=
    grad4_eq_of_jets fun w hw => hg w (hw.trans (by decide))
  unfold input
  rw [hv, hp, hes4_eq_of_jets hg, hd]

lemma input_congr_at (hg : g =ᶠ[𝓝 x] g') (hd : s.data x = t.data x) :
    s.input g x = t.input g' x :=
  input_eq_of_jets (fun w _ => pds_congr w hg) hd

lemma F_eq_of_input (e : s.input g x = t.input g' y) :
    s.F g x = t.F g' y :=
  (congrArg (fun j : Inp ℝ => j.F j.u j.r) e :)

lemma F_congr_at (hg : g =ᶠ[𝓝 x] g') (hd : s.data x = t.data x) :
    s.F g x = t.F g' x :=
  F_eq_of_input (input_congr_at hg hd)

lemma linF_congr_at (hg : g =ᶠ[𝓝 x] g') (hd : s.data x = t.data x) (hh : h =ᶠ[𝓝 x] h') :
    s.linF g h x = t.linF g' h' x := by
  unfold linF varF
  rw [input_congr_at hg hd, input_congr_at (s := 0) hh rfl]

end Frozen

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
