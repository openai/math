module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Game
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.Closure -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits

-- internal

/-!
# Exterior correction theorem ([V] N4.2, Drift.1)

Input: `Rig.Sound` on a fixed reference plus a `Ready` trial.
Output: exact correction while retaining stability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Dominance
set_option autoImplicit false
open scoped Accelerate -- internal

section
namespace Correct.Rig

open ER Cyl

/-- Existence and stability of the exact exterior correction. -/
public theorem Sound.correct {b : Rig} (hb : b.Sound) {S : Scale} {a p : ℋ TenF} {D ε δ : ℋ ℝ}
    (h : b.Ready S a D ε δ p) : ∃ w : ℋ TenF, b.Correction S a w ε := /-impl-/ by
  obtain ⟨w, hw⟩ := hb.estimates h
  exact ⟨w, hw.correction hb⟩

public theorem Jump.refl {b : Rig} {c m : ℋ ℝ} {f : ℋ TenF} :
    b.Jump c m f f := /-impl-/ by
  intro x _
  change Sym (b.q+1) (J (f-f)) x c m
  simp only [sub_self, J_zero]
  exact .zero

-- begin internal

lemma Sound.slow {b : Rig} (hb : b.Sound) {x : ℋ (X 4)} (hx : Ev (x ∈ b.bufferSet)) :
    Sym (b.q+2) b.g x 1 1 :=
  hb.cycle.periodic_g.sym_tube hb.cycle.period (hb.reg.lower (by norm_cast0; omega)) hx

-- end internal

/-- A convenient criterion to jump to a slow field. -/
public theorem Jump.of_slow {b : Rig} {S : Scale} {δ : ℋ ℝ} {f : ℋ TenF}
    (hb : b.Sound) (hd : Ev (S.val ^ (-0.15 : ℝ) ≤ δ))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ Cyl.tube b.buffer) →
      ordinary.Sym (b.q+2) f x (fun _ => S.val ^ (0.01 : ℝ)) (S.val ^ (0.01 : ℝ)) ∧
      ordinary.Dom (f x - b.g x, grad4 (f - b.g) x) δ) :
    b.Jump (S.val ^ (0.2 : ℝ)) δ b.g f := /-impl-/ by
  intro x hx
  obtain ⟨hf, hc⟩ := h x hx
  have hh := hf.sub (((hb.slow hx).cost_iso (by dominance only)).mono (by dominance only))
  -- Paying for the extra order is cheap at the new tariff.
  refine sym_J (n := b.q+1) ?_ (fun i => ?_)
  · have := hh.lower (show (b.q+1:ℕ∞) ≤ _ by norm_cast0; omega)
    exact (this.drift.reprice (fun _ => by dominance only)
      (fun _ => by dominance only [hd])).sym (hc.clm (.fst ..))
  · exact ((hh.pd i le_rfl).drift.reprice (fun _ => by dominance only)
      (fun _ => by dominance only [hd])).sym ((hc.clm (.snd ..)).clm (.proj i))

-- begin internal

variable {b : Rig} {S : Scale} {a p w : ℋ TenF} {D ε δ : ℋ ℝ}
  (hb : b.Sound) (h : b.Ready S a D ε δ p) (hw : b.Correction S a w ε)
  {x : ℋ (X 4)} (hx : Ev (x ∈ b.bufferSet))
include hb h hw hx

lemma Sound.near (l : List (Fin 4)) (hl : l.length ≤ 1) :
    ordinary.Dom (pds l (a+w) x - pds l b.g x) δ := by
  have hq := hb.high
  have hg := (h.gap hb hx).snd
  have hd : ordinary.Dom (pds l a x - pds l b.g x) δ := by
    match l with
    | [] => exact (hg.apply none).val
    | [i] =>
      change ordinary.Dom (pd i a x - pd i b.g x) _
      simp only [← J_some]
      exact (hg.apply (some i)).val
    | _::_::_ => simp at hl
  refine (hd.add (((hw.point x).bound_iso l (by norm_cast0; omega)).trans ?_)).congr ?_
  · obtain ⟨he, he'⟩ := Ev.and_iff.mp h.tiny
    dominance only [he, he', h.floor, hl]
  · evt [h.smooth, hx, hw.fixed] with ha hx hw
    rw [← add_sub_right_comm, ← pds_add l ((ha x hx).lower (by norm_cast0; omega))
      ((hw.smooth x trivial).lower (by norm_cast0; omega))]
    rfl

lemma Sound.total : Sym (b.q-20) (a+w) x S.val 1 := by
  obtain ⟨he, he'⟩ := Ev.and_iff.mp h.tiny
  have hd : Sym (b.q+1) (a-b.g) x S.val 1 :=
    ((h.gap hb hx).snd.apply none).mono (by dominance only [h.small])
  have hg := (hb.slow hx).cost_iso S.one_dom
  refine Gauge.Sym.add ?_ ((hw.point x).mono (by dominance only [he, he']))
  simpa using! (hd.add (hg.lower (by norm_cast0; omega))).lower (by norm_cast0; omega)

-- end internal

end Correct.Rig
end

namespace Surgery

open ER Cyl Correct
variable {c : Source.Config} {R : Station c} {r : Rim}

/-- A correction results in an exterior add-on. -/
public theorem Addon.of_correction {K S : Scale} {u a p w : ℋ TenF} {D ε : ℋ ℝ}
    (hb : (r.rig R).Sound)
    (h : (r.rig R).Ready S a D ε (K.val ^ (-0.1 : ℝ)) p)
    (hw : (r.rig R).Correction S a w ε)
    (hr : Ev (∀ x, |rad x - r.R| ≤ r.d / 8 → a x = u x)) :
    Addon R r K u (a+w) := /-impl-/ by
  have hq := hb.high
  have sub : Cyl.tube r.R ⊆ (r.rig R).bufferSet := fun _ hx => le_trans hx hb.width.le
  refine ⟨?_, fun l hl x hx => ?_, fun l hl x hx => ?_⟩
  · have he : 5*c.M ≤ (r.rig R).q - 20 := by change 500 ≤ 6*c.M at hq; change _ ≤ 6*c.M-20; omega
    evt [hw.fixed, h.smooth, h.periodic, hr] with hw ha hp hr
    refine ⟨Function.Periodic.add hp hw.periodic, fun x hx =>
      ((ha x (sub hx)).lower (by norm_cast0; omega)).add
        ((hw.smooth x trivial).lower (by exact_mod_cast he)),
      hw.solves, hw.stable, fun x hx => ?_⟩
    rw [Pi.add_apply, hw.support x (show r.R-r.d/8 ≤ _ by linarith only [(abs_le.mp hx).1]),
      add_zero, hr x hx]
  · change K.Bd _ (pds l (a+w) x - pds l (r.rig R).g x)
    dominance! only [hb.near h hw (hx.mono fun hx => sub hx) l hl]
  · have hd := (hb.total h hw (hx.mono fun hx => sub hx)).bound_iso l (by norm_cast0; omega)
    have hk : K.Modt S.val := by
      by_contra hn
      exact h.small (by dominance only [Scale.bigger_iff.mpr hn, Ev.all K.pos])
    dominance! only [hd, hk]

end Surgery

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
