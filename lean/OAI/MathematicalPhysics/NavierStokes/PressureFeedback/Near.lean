module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.PicardRelabeling
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix


open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField MovingDomain Set Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Vec" => ST → AsymptoticVector3

/-! ## Near-identity shifts

A displacement priced at the launch cap has the same bound at
every cap. Its map carries all loans with the corresponding small
offset; lit and pulse tests go through the shift as well.
-/

section

theorem lit_labels {s : Sky AsymptoticVector3} : Lit s Prod.snd :=
  Lit.static (f := id) fun _ _ _ _ =>
    ⟨_, (BDisc.const _).add ((BDisc.id.mul (BDisc.const _)).smul (BDisc.const _))⟩

variable {L : MovingDomain.Ledger AsymptoticVector3}
  {a b : 𝓡} {stars : Set (Sky AsymptoticVector3)} {r : ℝ}

theorem above (e : Epoch L a b stars) {s} (hs : s ∈ stars) : Above L a s :=
  ⟨e.dom hs, e.period hs, e.launch hs, e.stable hs⟩

theorem Above.fit {s} (h : Above L a s) (e : Epoch L a b stars) : s.Fit L :=
  e.fit_of h.dom h.period h.stable

private theorem cap_le (e : Epoch L a b stars) {t} (ht : t ∈ L.clock.dom) (v : AsymptoticVector3) :
    ‖L.cap t v‖ ≤ ‖L.cap a v‖ := by
  by_contra! he
  have hp := (norm_nonneg _).trans_lt he
  obtain ⟨c, hc⟩ := NormSurj.exists_eq (K := 𝓡) hp
  have : ‖L.cap t (c⁻¹ • v)‖ < 1 := e.narrowest ht (by
    change ‖_‖ < _
    rw [(e.ok.linear e.start).map_smul, norm_smul, norm_inv, hc, inv_mul_lt_iff₀ hp, mul_one]
    exact he)
  rw [(e.ok.linear ht).map_smul, norm_smul, norm_inv, hc, inv_mul_cancel₀ hp.ne'] at this
  exact (lt_irrefl _ this)

theorem hasLineExtensionBound_of_normalized (e : Epoch L a b stars) {f : Vec}
    (h : MovingDomain.LineExtensionBound L (L.cap a ∘ f) r) :
      MovingDomain.HasLineExtensionBound L f :=
  ((h.clm (e.ok.capEquiv e.start).symm.toLinearMap.toContinuousLinearMap).congr
    (fun _ _ => ((e.ok.capEquiv e.start).symm_apply_apply _).symm)).filed

namespace Near
variable {Q : Vec} (h : Near L a Q r) (e : Epoch L a b stars)
include h e

theorem filed : MovingDomain.HasLineExtensionBound L (Q - Prod.snd) :=
  hasLineExtensionBound_of_normalized e h

theorem bound {p} (hp : p ∈ L.dom) : ‖L.cap p.1 (Q p - p.2)‖ ≤ r :=
  (cap_le e (e.ok.time hp) _).trans (LineExtensionBound.bound h hp :)

theorem reg : RegularOn Q L.dom :=
  ((h.filed e).loan.reg e.ok.sheet).add (g := Prod.snd) (by fun_prop) |>.congr
    (fun _ _ => (sub_add_cancel _ _).symm)

theorem offset (hr : r < 1) : MovingDomain.Offset L.sheet L id (MovingDomain.along Q) r := by
  let M := e.ok.capEquiv e.start
  let m := (0 : AsymptoticVector3 →ₗ[𝓡] 𝓡).prod M.symm.toLinearMap
  refine ((Carries.id L.sheet).offset m.isLinear ?_ h hr).congr (fun p _ => ?_)
  swap
  · change (p.1, Q p) = p + (0, M.symm (M _))
    simp [Prod.ext_iff]
  · intro z hz
    refine e.ok.sheet.nudge fun c hc p hp => .inr ⟨smul_zero _, e.narrowest (e.ok.time hp) ?_⟩
    change ‖M (c • M.symm z)‖ < 1
    rw [map_smul, M.apply_symm_apply, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hc

theorem carries (hr : r < 1) : MovingDomain.Carries L.sheet L (MovingDomain.along Q) :=
  (h.offset e hr).carries (.id _) hr.le

end Near

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

theorem Near.lit [EpochAPI] {Q} (h : Near L a Q r) (e : Epoch L a b stars) (hr : r < 1)
    {s : Sky AsymptoticVector3} (hs : s.Fit L) (hq : Lit s (Q - Prod.snd))
    {f : ST → E} (hf : MovingDomain.HasLineExtensionBound L f) (hf' : Lit s f) :
    Lit s (f ∘ MovingDomain.along Q) := by
  rw [show f ∘ MovingDomain.along Q = fun p => f (p.1, p.2 + (Q p - p.2)) by
    funext p; simp [MovingDomain.along]]
  exact hf'.shift hs hf hq ⟨_, hr, fun _ hp => h.bound e (hs.sub hp)⟩

/-- Pulse through an arbitrary pointwise petite shift. -/
theorem Pulse.petite {Q : 𝓡 → Vec}
    (h : Pulse L.dom Q) (ok : L.OK)
    (hq : ∀ z, ‖z‖ < 1 → ∀ p ∈ L.dom, ‖L.cap p.1 (Q z p - p.2)‖ < 1)
    {f : 𝓡 → ST → E} (hf : Pulse L.dom f)
      (hf' : ∀ z, ‖z‖ < 1 → MovingDomain.HasLineExtensionBound L (f z)) :
    Pulse L.dom (fun z => f z ∘ MovingDomain.along (Q z)) := by
  rintro ⟨t, x⟩ hp
  have ht := ok.time hp
  have s := ok.slice ht
  have u z hz := ((hf' z hz).slice ok ht).loan
  exact Disc.substitute_cap (f := fun z y => f z (t, y)) (x := x) s.open_dom hp
    (fun _ hv _ hw => (s.move hp hv _ (MovingDomain.slit_of_norm_lt hw)).1)
    (fun z hz => (u z hz).reg s) (fun _ hy => hf _ hy)
    (fun z hz => ⟨_, fun _ hy => (u z hz).cjet s hy⟩) (h _ hp)
    (fun z hz => Disc.step_of_dilate (MovingDomain.cap_dilates (ok.linear ht) _ (hq z hz _ hp)))

theorem Pulse.near {Q : 𝓡 → Vec}
    (h : Pulse L.dom Q) (e : Epoch L a b stars) (hr : r < 1)
    (hq : ∀ z, ‖z‖ < 1 → Near L a (Q z) r)
    {f : 𝓡 → ST → E} (hf : Pulse L.dom f)
      (hf' : ∀ z, ‖z‖ < 1 → MovingDomain.HasLineExtensionBound L (f z)) :
    Pulse L.dom (fun z => f z ∘ MovingDomain.along (Q z)) :=
  h.petite e.ok (fun z hz _ hp => ((hq z hz).bound e hp).trans_lt hr) hf hf'

end

/-! ## Changing reference with an imposed stress

Use `Sails.iff` when the Euler force includes a stress;
as with the other forces, charge it at the old labels,
via the inverse drift (`back`). Also Pulse (analytic) and
Lit (early-color) tests associated with the change.
-/

local notation "Ten" => ST → AsymptoticMatrix3

variable {S K : Set ST}

section
lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Delta.iff_force
    {Y v h f g : Vec} (e : EqOn f g S) :
    MovingDomain.Delta S K Y v h f ↔ MovingDomain.Delta S K Y v h g :=
  ⟨fun d => d.congr (eqOn_refl _ _) (eqOn_refl _ _) (eqOn_refl _ _) e.symm,
    fun d => d.congr (eqOn_refl _ _) (eqOn_refl _ _) (eqOn_refl _ _) e⟩

variable {Y v : Vec} {a : 𝓡}
local notation "Y'" => (sail a Y v)
local notation "P" => (MovingDomain.along (back a (wind Y v)))

lemma Sails.iff_stress (s : Sails a Y v S) {H h F : Vec} {σ : Ten} {m n}
    (k : Holds a Y v K)
    (e : MovingDomain.Euler S K Y (H ∘ MovingDomain.along Y) 0)
      (b : MovingDomain.Starts S Y (MovingDomain.dot Y) a m)
    (rf : RegularOn F S) (rs : RegularOn σ S) :
    (MovingDomain.Delta S K Y v (h ∘ MovingDomain.along Y)
      (vortex Y v + F ∘ P - MovingDomain.sdivY Y (σ ∘ P)) ∧
        MovingDomain.Starts S Y v a n) ↔
    (MovingDomain.Euler S K Y' ((H + h) ∘ MovingDomain.along Y') (F - MovingDomain.sdivY Y' σ) ∧
        MovingDomain.Starts S Y' (MovingDomain.dot Y') a (m + n)) := by
  have eq : EqOn (vortex Y v + F ∘ P - MovingDomain.sdivY Y (σ ∘ P))
      (vortex Y v + (F - MovingDomain.sdivY Y' σ) ∘ P) S := by
    rw [add_sub_assoc]
    intro q hq
    rw [Pi.add_apply, Pi.sub_apply, s.sdiv rs hq]
    rfl
  rw [Delta.iff_force eq]
  constructor
  · rintro ⟨d, n⟩
    have r := rf.sub ((s.move d.div).reg_sdivY rs)
    exact (s.iff k e b r).mp ⟨d, n⟩
  · rintro ⟨d, w⟩
    exact (s.iff k e b d.reg_force).mpr ⟨d, w⟩

/-- Sail with just a stress. -/
lemma Sails.with_stress (s : Sails a Y v S) {H h : Vec} {σ : Ten} {m n}
    (k : Holds a Y v K)
    (e : MovingDomain.Euler S K Y (H ∘ MovingDomain.along Y) 0)
      (b : MovingDomain.Starts S Y (MovingDomain.dot Y) a m)
    (rs : RegularOn σ S)
    (d : MovingDomain.Delta S K Y v (h ∘ MovingDomain.along Y)
      (vortex Y v - MovingDomain.sdivY Y (σ ∘ P)) ∧ MovingDomain.Starts S Y v a n) :
    MovingDomain.Euler S K Y' ((H + h) ∘ MovingDomain.along Y') (0 - MovingDomain.sdivY Y' σ) ∧
      MovingDomain.Starts S Y' (MovingDomain.dot Y') a (m + n) :=
  (s.iff_stress k e b (.const 0) rs).mp (by rwa [← add_zero (vortex Y v)] at d)

end

namespace Pulse

variable {Y : Vec} {v : 𝓡 → Vec} {σ : 𝓡 → Ten}

lemma frame (p : Pulse S v) (hs : IsOpen S) (r : ∀ z, ‖z‖ < 1 → RegularOn (v z) S) :
    Pulse S (MovingDomain.frame ∘ v) := by
  rintro ⟨t, x⟩ hp
  have n := (hs.preimage (by fun_prop : Continuous (Prod.mk t))).mem_nhds hp
  exact Disc.cjac ((eventually_mem_set.mpr n).mono fun _ hy => p _ hy)
    fun z hz => ((r z hz).freeze t).regAt n

lemma jacY (p : Pulse S v) (hs : IsOpen S) (r : ∀ z, ‖z‖ < 1 → RegularOn (v z) S) :
    Pulse S (MovingDomain.jacY Y ∘ v) :=
  fun q hq => (p.frame hs r q hq).matMul (Disc.const _)

lemma curlY (p : Pulse S v) (hs : IsOpen S) (r : ∀ z, ‖z‖ < 1 → RegularOn (v z) S) :
    Pulse S (MovingDomain.curlY Y ∘ v) := by
  intro q hq
  have m := p.jacY (Y := Y) hs r q hq
  refine Disc.pi fun i => ?_
  simp only [Function.comp_apply, MovingDomain.curlY, axial_apply]
  exact (m.apply₂ _ _).sub (m.apply₂ _ _)

lemma vortex (p : Pulse S v) (hs : IsOpen S) (r : ∀ z, ‖z‖ < 1 → RegularOn (v z) S) :
    Pulse S (Motor.vortex Y ∘ v) :=
  fun q hq => (p q hq).cross (p.curlY hs r q hq)

lemma sdivY (p : Pulse S σ) (hs : IsOpen S) (r : ∀ z, ‖z‖ < 1 → RegularOn (σ z) S) :
    Pulse S (MovingDomain.sdivY Y ∘ σ) := by
  intro q hq
  refine Disc.pi fun i => ?_
  simp only [Function.comp_apply, MovingDomain.sdivY, MovingDomain.divY]
  have m := Pulse.jacY (Y := Y) (fun x hx => (p x hx).apply i) hs
    (fun z hz => (r z hz).rowApply i) q hq
  exact Disc.sum _ (fun _ _ => m.apply₂ _ _)

end Pulse

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Lit.vortex {s}
    {Y v : Vec} (p : Lit s v) (m : Lit s (MovingDomain.jacY Y v)) :
    Lit s (vortex Y v) := by
  unfold Motor.vortex MovingDomain.curlY axial
  jets

end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes
