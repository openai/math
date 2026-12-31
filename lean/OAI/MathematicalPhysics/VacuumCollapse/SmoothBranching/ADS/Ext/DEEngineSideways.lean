module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# Translations to derivatives
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Filter

variable [Zoom] [ArcTheory]

namespace Hull
variable {β X R : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] [Reps X R]
  [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  {w : ℝ} {P : (β → X → KC) → Prop}

variable [HullTheory]

omit [ArcTheory] in
theorem Good.loc_bound {f : β → X → KC} (h : Good f) (b : β) (q : ℝ) :
    ∃ p, ∀ x, Price q x → Price p (f b x) := by
  have h0 : LocLimAt atTop (fun i (_ : β) (_ : X) => KC.ofK (mon i)) 0 := by
    intro _ p _
    filter_upwards [eventually_ge_atTop p] with i hi x _
    simpa only [Pi.zero_apply, sub_zero] using ((Price.mon i).mono hi).ofK
  have h1 := (normal_mul' h).map_lim h0 (fun _ _ => LiftsOn.const _) stable_good.zero b 0 q
  obtain ⟨i, hi⟩ := h1.exists
  refine ⟨-i, fun x hx => ?_⟩
  have hi' := hi x hx
  simp only [zero_mul, Pi.zero_apply, sub_zero, Pi.mul_apply] at hi'
  have h2 := (Price.mon (-i)).ofK.mul hi'
  rwa [add_zero, ← mul_assoc, ← KC.ofK_mul, ← mon_add, neg_add_cancel, mon_zero,
    KC.ofK_one, one_mul] at h2

/-- Stable subspaces in which all sufficiently small translates of a regular
function lie contain its derivative. -/
theorem Stable.difZ_of_translations (s : Stable P) {f} (hf : P f)
    (width : ∀ b, UniformZ w (f b)) (v : X) (e : ℝ)
    (translate : ∀ t : K, Price e t → P (fun b x => f b (x + t • v))) :
    P (fun b x => difZ (f b) x v) := by
  obtain ⟨u, hu⟩ := exists_price v
  refine s.limNet (l := atTop) ?_ (fun i =>
    s.smul (KC.ofK (mon (-max i e)))
      (s.sub (translate _ ((Price.mon (max i e)).mono (le_max_right ..))) hf))
  intro b p q
  obtain ⟨a, ha⟩ := (s.good hf).loc_bound b (min q w)
  filter_upwards [eventually_gt_atTop (w-u), eventually_ge_atTop (p - a + 2*(w-u))]
    with i hi hi' x hx
  let j := max i e
  have hij : i ≤ j := le_max_left ..
  have hz : Price (j+u) (x + mon j • v - x) := by
    rw [add_sub_cancel_left]
    exact (Price.mon _).smul hu
  have est := ((width b).hol x).price_sub_difZ_disc (p := a)
    (fun y (hy : High w (y-x)) => ha y (by
      simpa only [sub_add_cancel] using
        (hy.price.mono (min_le_right ..)).add (hx.mono (min_le_left ..))))
    (hz.high (show w < j + u by linarith)) hz
  have hol : HolAt (f b) x := ⟨_, (width b).hol x⟩
  rw [add_sub_cancel_left, hol.difZ_dir_smul] at est
  have est' := (Price.mon (-j)).smul est
  rw [smul_sub, ← mul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul,
    KC.smul_def] at est'
  exact est'.mono (by linarith)

end Hull

namespace D.E.Engine
variable [HullTheory] {i ρ : Type} [Finite i] [Finite ρ]
namespace Space
variable {w : ℝ}

theorem Stable.difZ_of_translations
    {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
    {P : Space X} (s : Stable P) {f} (hf : P f)
    (width : UniformZ w f) (v : X) (e : ℝ)
    (translate : ∀ t : K, Price e t → P (fun x => f (x + t • v))) :
    P (fun x => difZ f x v) :=
  Hull.Stable.difZ_of_translations s (f := fun _ => f) hf (fun _ => width) v e translate

theorem Stable.dx_of_translations {P : Space (Site i)}
    (s : Stable P) {f} (hf : P f) (width : UniformZ w f)
    (e : ℝ) (translate : ∀ h : K4, Price e h →
      P (fun (a, θ, x) => f (a, θ, x + h))) (d : K4) :
    P (fun (a, θ, x) => difZ (fun y => f (a, θ, y)) x d) := by
  obtain ⟨q,hq⟩ := exists_price d
  let D : Site i := (0, 0, d)
  have add (a : Air) (θ : Clock i) (x : K4) (t : K) :
      (a, θ, x) + t • D = (a, θ, x + t • d) := by simp [D]
  convert s.difZ_of_translations hf width D (e-q) ?_ using 1
  · funext ⟨a, θ, x⟩
    exact difZ_congr_line (Eventually.of_forall fun t => by rw [add])
  · intro t ht
    convert translate (t • d) (by simpa only [sub_add_cancel] using ht.smul hq) using 1
    funext ⟨a, θ, x⟩
    rw [add]

theorem Stable.dx_of_translations_aux {P : Space (Aux ρ × Site i)}
    (s : Stable P) {f} (hf : P f) (width : UniformZ w f)
    (e : ℝ) (translate : ∀ h : K4, Price e h →
      P (fun (v, a, θ, x) => f (v, a, θ, x + h))) (d : K4) :
    P (fun (v, a, θ, x) => difZ (fun y => f (v, a, θ, y)) x d) := by
  obtain ⟨q,hq⟩ := exists_price d
  let D : Aux ρ × Site i := (0, 0, 0, d)
  have add (v : Aux ρ) (a : Air) (θ : Clock i) (x : K4) (t : K) :
      (v, a, θ, x) + t • D = (v, a, θ, x + t • d) := by simp [D]
  convert s.difZ_of_translations hf width D (e-q) ?_ using 1
  · funext ⟨v, a, θ, x⟩
    exact difZ_congr_line (Eventually.of_forall fun t => by rw [add])
  · intro t ht
    convert translate (t • d) (by simpa only [sub_add_cancel] using ht.smul hq) using 1
    funext ⟨v, a, θ, x⟩
    rw [add]

end Space

theorem Oracle.Aura.dx {P : Space (Aux ρ × Site i)} {r : Oracle} {l : Load}
    (s : r.Aura l P) {f} (hf : P f) (d : K4) :
    P (fun (v, a, θ, x) => difZ (fun y => f (v, a, θ, y)) x d) := by
  obtain ⟨e, tr⟩ := s.translate
  exact s.stable.dx_of_translations_aux hf (s.width hf) e (tr hf) d

end D.E.Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
