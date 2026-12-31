module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Cartoon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Film
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Comparison with clean short waves

See Ch6, Ci. Using a nearby ticket `τ` (origin `o`),
compare the geometry and sketch symbols on the actual drum
with the clean ones.

The most precise comparison, `match_wire`, applies at the marked
scale. Here we compare against the clean formula that *includes*
variation by the read field. The error needs to be quadratic
in the low perturbation (up to tolerable losses).
Times `u, v` specify the read window, so they have to span
(up to limited differences) the short step being tested.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab

variable [Bench] [Stock] [Scope] [Cal.Device] [Clock] [Annual] [Gait] [Master]

/-- A reservation of the comparison ticket around the origin `o`. -/
structure Airing [Scale] (τ : Hy Trial) (o : Hy ℝ) : Prop where
  alive : Alive o
  ticket : Ev (τ = actual (cal.label (cal.cycle o)))

class CartoonCloseAPI [Cal.Program] [Built] [Drum] : Prop where
  live [Scale] {τ : Hy Trial} {o : Hy ℝ} : Airing τ o → Trial.Live τ
  art_near [Scale] {τ : Hy Trial} {o : Hy ℝ} :
    Airing τ o → ArtNear o (lc 0) (clean τ) (3 * A)

@[upar_def] def matchCost : Hy ℝ := 1.997 * A

class CartoonMatchAPI [Graphite] : Prop where
  match_wire [Scale] {τ : Hy Trial} {o : Hy ℝ} (ha : Airing τ o)
      {n : Hy Fld} {l r : Hy ℝ} {F : Hy Sym}
      (hl : NearTime o l) (hF : Sketch n l r 0.129 0.130 F)
      {h u v : Hy ℝ} (hp : Ev (0 < h)) (hh' : h ≐[sub] hh)
      (hu : NearTime o u) (hv : NearTime o v) (huv : Ev (u ≤ v))
      {s t : Hy ℝ} {x k : Hy (V 3)}
      (hlft : Lim (max 0 (u - s))) (hrgt : Lim (max 0 (s - v)))
      (hslot : Ev ((stage l r).Slot s t)) (hx : Asking s t x k)
      (imp : Hy Bool) :
    Jet penOrd 0 matchCost
      (aScale h⁻¹ F.a imp - swatch τ h (wireRead h u v n) imp) (s,t,x,k)

namespace Airing
export CartoonCloseAPI (live art_near)
export CartoonMatchAPI (match_wire)
end Airing

section
omit [Bench] [Stock] [Scope] [Cal.Device] [Clock] [Annual] [Gait]
variable [Scale]

lemma Tinted.change [Fact Scale.Ok]
    {c c' : Hy Coeff} {F : Hy Sym} {K e s t : Hy ℝ} {x k : Hy (V 3)} {imp : Hy Bool}
    (h : Tinted c F K e s t x k imp)
    (hd : Jet penOrd 0 (0.9 * e) (lead c imp - lead c' imp) (s,t,x,k)) :
    Tinted c' F K e s t x k imp := by
  constructor
  · obtain ⟨r, hr, hv⟩ := h.value
    refine ⟨r, hr, ?_⟩
    apply Budget.Bound.trans _ (hv.add hd.val)
    refine Budget.of_bound _ (.of_abs_le ?_)
    filter_upwards [hr] with _ hr
    let X := aScale K F.a imp (s,t,x,k)
    let Y := lead c imp (s,t,x,k)
    let Z := lead c' imp (s,t,x,k)
    change |‖X - r • Z‖| ≤ |‖X - r • Y‖ + ‖Y - Z‖|
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← sub_add_sub_cancel X (r • Y), ← smul_sub]
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hr.2)
  · intro he
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using! (h.center he).add hd

end

namespace Airing
open scoped Ultra.UPar

variable [Cal.Program] [Built] [Drum] [CartoonCloseAPI] [Scale]
variable {τ : Hy Trial} {o : Hy ℝ} (ha : Airing τ o)
include ha

lemma story [CartoonAPI] : Story τ := live_story ha.live

variable [Graphite] [SketchAPI]

/-- General-band amplitude comparison with the clean leading symbol. -/
lemma tinted {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym}
    (hl : NearTime o l) (hF : Sketch n l r r1 r2 F)
    {K e s t : Hy ℝ} {x k : Hy (V 3)}
    (hr : Studio.Range (stage l r) K e)
    (hs : Ev ((stage l r).Slot s t)) (hx : Asking s t x k)
    (imp : Hy Bool) :
    Tinted (clean τ) F K e s t x k imp := by
  have : Fact Scale.Ok := ⟨ha.alive.ok⟩
  apply (hF.render hr hs hx imp).tinted.change
  have hn : NearTime o s :=
    hl.trans (hF.showing.near (.of_mem (hs.mono fun h =>
      ⟨h.1, h.2.1.trans h.2.2.1⟩)))
  apply (ha.art_near.lead hn hx imp).mono_cost
  filter_upwards [show Ev (0.9 * (1.6 : ℝ) ≤ 3 * A) by upar, hr.hi] with _ h he
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 0.9)).trans h

end Airing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
