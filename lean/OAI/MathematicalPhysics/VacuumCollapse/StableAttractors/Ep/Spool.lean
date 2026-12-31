module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitExt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Spools and slow estimates

Bring in a `Rims` proof to justify geometry (`Ok.good`).
Linear and monotonicity rules for the draft classes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Dominance EvRW

open Wedge ER
variable [Epoch] {S T : Spool}

theorem plain_ok : plain.Ok := /-impl-/ by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · evt []; exact le_rfl
  · evt []; exact fun _ _ ↦ zero_lt_one
  · intro t θ; change K.g.Dom (1 * 1 : ℋ ℝ) 1; dominance only
  · intros; exact .refl
  · have ht : Ev (1 ≤ RSolver) := by
      evt []; exact Real.one_le_rpow H.one_lt.le (Epoch.tiny_pos _).le
    change K.g.Dom (1 : ℋ ℝ) RSolver
    dominance only [ht]

theorem Ok.good (h : S.Ok) (hr : Rims) : GoodSlow K.g S.slow := /-impl-/ by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h.toStriped, ⟨rates, .all rfl⟩, .all rfl⟩
  · obtain ⟨C, hC⟩ := hr.point
    refine ⟨C⁻¹, ?_⟩
    evt [hC]
    exact (hC.play hC.station_near 100 (by norm_num [levels])).sturdy
  · change K.g.Dom (0.01 * 100 * rimWidth) 1
    dominance only [hr.widthMag]
  · change K.g.Dom (-0.05 * rimWidth) 1
    dominance only [hr.widthMag]
  · change K.g.Dom rimTail⁻¹ 1
    dominance only [hr.tailMag]

theorem Ok.plain_le (h : S.Ok) (hr : Rims) : SlowLE K.g plain.slow S.slow := /-impl-/ by
  apply (plain_ok.good hr).le (h.good hr) (.all rfl)
  · change K.g.Dom (1 : ℋ ℝ) S.slow.R
    dominance only [h.one_le]
  · intro x _
    change K.g.Dom (S.slow.stripe (x 0) (S.slow.θ x)) 1
    dominance only [h.one_le, h.small (x 0) (S.slow.θ x)]

theorem cap_plain (hr : Rims) {x : ℋ (X 4)} (hx : Ev (x ∈ plain.slow.active ∩ plain.slow.punct)) :
    Ev (plain.slow.cap x = 1) := /-impl-/ by
  have hs := plain_ok.good hr
  evt [hs.sound, hs.active_pos, hx] with hs ha hx
  obtain ⟨hp, hl⟩ := ha x hx
  funext i
  unfold Slow.cap
  refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun i ↦ ?_) j) i
  rw [twoCap_succ_succ]
  change min (1 / plain.slow.ρ x ^ (1/2 - αs plain.slow.b i)) (1:ℝ)⁻¹ = 1
  rw [inv_one, min_eq_right_iff]
  apply (one_le_div (Real.rpow_pos_of_pos hp _)).mpr
  exact Real.rpow_le_one hp.le hl (by linarith only [(hs.weights i).2])

variable {w w' : ℋ (ℝ → ℝ)}
variable {x : ℋ Draft} {B : ℋ TenF}

derive_ev Frame, Msg, Tiny, Small, Host, Force, Aux, AuxForce

theorem Tiny.small (h : S.Tiny w x B) : S.Small w x := /-impl-/
  ⟨_, h⟩

theorem Small.frame (h : S.Small w x) : S.Frame w x.frame := /-impl-/
  h.elim fun _ h ↦ h.frame

theorem Small.rem (h : S.Small w x) : Split K.g S.slow kRem nTail w x.rem := /-impl-/
  h.elim fun _ h ↦ h.rem.split

theorem Small.msg (h : S.Small w x) : S.Msg w x.msg := /-impl-/
  h.elim fun _ h ↦ h.msg

theorem Small.mk (hf : S.Frame w x.frame)
    (hr : Split K.g S.slow kRem nTail w x.rem)
    (hm : S.Msg w x.msg) :
    S.Small w x := /-impl-/
  hr.elim fun _ hr ↦ ⟨_, hf, hr, hm⟩

namespace Frame
variable {f g : ℋ (ℝ → Source.Frame cfg)}

theorem zero : S.Frame w 0 := /-impl-/
  fun _ ↦ .zero

variable (hf : S.Frame w f)
include hf

theorem add (hg : S.Frame w g) : S.Frame w (f + g) := /-impl-/
  fun t ↦ (hf t).add (hg t)

theorem sub (hg : S.Frame w g) : S.Frame w (f - g) := /-impl-/
  fun t ↦ (hf t).sub (hg t)

theorem neg : S.Frame w (-f) := /-impl-/
  fun t ↦ (hf t).neg

theorem const_smul (r : ℋ ℝ) : S.Frame (fun t ↦ r * w t) (r • f) := /-impl-/
  fun t ↦ (Gauge.Sym.const (a := r) .refl).smul (hf t)

theorem mono (hw : ∀ t : ℋ ℝ, K.g.Dom (w t) (w' t)) : S.Frame w' f := /-impl-/
  fun t ↦ (hf t).mono (hw t)

theorem cost (hc : SlowLE K.g S.slow T.slow) : T.Frame w f := /-impl-/
  fun t ↦ (hf t).cost fun _ ↦ hc.R

end Frame

namespace Msg
variable {f g : ℋ Source.Profile}

-- begin internal

private theorem combine (hf : S.Msg w f) (hg : S.Msg w g) {u : ℋ Source.Profile}
    (hs : Ev (tsupport u ⊆ tsupport f ∪ tsupport g))
    (hb : ∀ (x : ℋ (X 3)) (t : ℋ ℝ), K.g.Sym ⊤ u x (fun _ ↦ S.R) (w' t)) :
    S.Msg w' u := by
  have hh (x : ℋ (X 3)) (hx : Ev (x ∈ tsupport u)) :
      Ev (x ∈ tsupport f) ∨ Ev (x ∈ tsupport g) :=
    Ev.or_iff.mp (by evt [hs, hx]; exact hs hx)
  refine ⟨?_, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hb⟩
  · evt [hf.fits, hg.fits, hs] with hf hg hs
    exact fun x hx ↦ Or.elim (hs hx) (hf x) (hg x)
  · exact (hh x hx).elim (hf.support.bounded x) (hg.support.bounded x)
  · exact (hh x hx).elim (hf.support.off x) (hg.support.off x)

-- end internal

theorem zero : S.Msg w 0 := /-impl-/ by
  refine ⟨?_, ⟨?_, ?_⟩, fun _ _ ↦ .zero⟩
  · evt []; intro x hx; simp at hx
  all_goals
    intro x hx
    obtain ⟨_, hx⟩ := hx.exists
    simp at hx

variable (hf : S.Msg w f)
include hf

theorem add (hg : S.Msg w g) : S.Msg w (f + g) := /-impl-/
  combine hf hg (.all fun h ↦ tsupport_add f g h) (fun x t ↦ (hf.bound x t).add (hg.bound x t))

theorem sub (hg : S.Msg w g) : S.Msg w (f - g) := /-impl-/
  combine hf hg (.all fun h ↦ tsupport_sub f g h) (fun x t ↦ (hf.bound x t).sub (hg.bound x t))

theorem neg : S.Msg w (-f) := /-impl-/ by
  simpa only [zero_sub] using zero.sub hf

theorem const_smul (r : ℋ ℝ) : S.Msg (fun t ↦ r * w t) (r • f) := /-impl-/ by
  refine combine hf hf ?_ (fun x t ↦ (Gauge.Sym.const (a := r) .refl).smul (hf.bound x t))
  exact .all fun h ↦ .inl (tsupport_smul_subset_right (fun _ ↦ r) f h)

theorem mono (hw : ∀ t : ℋ ℝ, K.g.Dom (w t) (w' t)) : S.Msg w' f := /-impl-/
  { hf with bound x t := (hf.bound x t).mono (hw t) }

theorem cost (hc : SlowLE K.g S.slow T.slow) : T.Msg w f := /-impl-/
  { hf with bound x t := (hf.bound x t).cost (fun _ ↦ hc.R) }

end Msg

namespace Tiny
variable {f g : ℋ Draft} {C : ℋ TenF}

theorem zero : S.Tiny w 0 0 := /-impl-/
  ⟨.zero, .zero, .zero⟩

variable (hf : S.Tiny w f B)
include hf

theorem add (hg : S.Tiny w g C) : S.Tiny w (f + g) (B + C) := /-impl-/
  ⟨hf.frame.add hg.frame, hf.rem.add hg.rem, hf.msg.add hg.msg⟩

theorem sub (hg : S.Tiny w g C) : S.Tiny w (f - g) (B - C) := /-impl-/
  ⟨hf.frame.sub hg.frame, hf.rem.sub hg.rem, hf.msg.sub hg.msg⟩

theorem neg : S.Tiny w (-f) (-B) := /-impl-/
  ⟨hf.frame.neg, hf.rem.neg, hf.msg.neg⟩

theorem const_smul (r : ℋ ℝ) : S.Tiny (fun t ↦ r * w t) (r • f) (r • B) := /-impl-/
  ⟨hf.frame.const_smul r, hf.rem.const_smul r, hf.msg.const_smul r⟩

theorem mono (hw : ∀ t : ℋ ℝ, K.g.Dom (w t) (w' t)) : S.Tiny w' f B := /-impl-/
  ⟨hf.frame.mono hw, hf.rem.mono hw, hf.msg.mono hw⟩

theorem cost (hc : SlowLE K.g S.slow T.slow) : T.Tiny w f B := /-impl-/
  ⟨hf.frame.cost hc, hf.rem.cost hc, hf.msg.cost hc⟩

end Tiny

namespace Small
variable {f g : ℋ Draft}

theorem zero : S.Small w 0 := /-impl-/
  ⟨_, .zero⟩

variable (hf : S.Small w f)
include hf

theorem add (hg : S.Small w g) : S.Small w (f + g) := /-impl-/
  hf.elim fun _ hf ↦ hg.elim fun _ hg ↦ (hf.add hg).small

theorem sub (hg : S.Small w g) : S.Small w (f - g) := /-impl-/
  hf.elim fun _ hf ↦ hg.elim fun _ hg ↦ (hf.sub hg).small

theorem neg : S.Small w (-f) := /-impl-/
  hf.elim fun _ hf ↦ hf.neg.small

theorem const_smul (r : ℋ ℝ) : S.Small (fun t ↦ r * w t) (r • f) := /-impl-/
  hf.elim fun _ hf ↦ (hf.const_smul r).small

theorem mono (hw : ∀ t : ℋ ℝ, K.g.Dom (w t) (w' t)) : S.Small w' f := /-impl-/
  hf.elim fun _ hf ↦ (hf.mono hw).small

theorem cost (hc : SlowLE K.g S.slow T.slow) : T.Small w f := /-impl-/
  hf.elim fun _ hf ↦ (hf.cost hc).small

end Small

/-- For a periodic draft, choose a periodic witness by extension from the core. -/
theorem Small.witness {c : ℋ ℝ} (h : S.Small (fun _ ↦ c) x)
    (hs : S.Ok) (hr : Rims) (hp : Ev x.Periodic) :
    ∃ b : ℋ TenF, S.Tiny (fun _ ↦ c * S.R ^ ⌈nTail⌉₊) x b ∧ Ev (Cyl.Periodic b Δ) := /-impl-/ by
  have hg := hs.good hr
  have hr' : Ev (1 ≤ S.R) := hs.one_le
  have hw (_ : ℋ ℝ) : K.g.Dom c (c * S.R ^ ⌈nTail⌉₊) := by dominance only [hr']
  have hm := h.rem.canonical hg (fun _ _ _ ↦ .refl)
  refine ⟨_, ⟨h.frame.mono hw, hm, h.msg.mono hw⟩, ?_⟩
  obtain ⟨C, hC⟩ := hr.point
  evt [hg.toTidy.core.1, hC, hp] with hg hC hp
  refine hg.periodic (fun y ↦ ?_) hp.rem
  have e : S.slow.r (y + X.cons Δ 0) = S.slow.r y := hC.echo 100 y
  simp [Drum.core, Drum.cutAt, Drum.below, Drum.full, Drum.v, Drum.θ, Drum.rel,
    Cyl.tube, Cyl.rad, e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
