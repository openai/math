module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Early
import OAI.NumberTheory.BSD.RADCOM.ClosedInf

/-!
# Basic core action API

Lattice calculus on core cuts, isometry, uniform continuity and
the early and late minimum-intersection limits.

This file focuses on consequences of the abstract axioms of
`CoreAction.Basic`; more API (e.g. clear fixed point criterion,
codes calculus) needs input from bundle theory.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace CoreAction

variable {W : Coh} {G : QGroup}
variable {Φ : CoreAction W G} [Φ.Basic]
variable {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}
variable {x y : Z G → W.G.Cut} {z u : Z G}

namespace Orbit

lemma neutral (h : Φ.Orbit A x) : W.Neutral A := Basic.neutral h
lemma visible (h : Φ.Orbit A x) (z) : W.Visible A (x z) := Basic.visible h z
lemma continuous (h : Φ.Orbit A x) : Continuous x := Basic.continuous h
lemma cheap (h : Φ.Orbit A x) : W.Cheap A Z.early x := Basic.cheap h
lemma len_eq (h : Φ.Orbit A x) (z) : len (x z) = len (x 1) := Basic.length h z

lemma early (h : Φ.Orbit A x) (h' : W.Visible A Y) :
    Tendsto (fun z => len (x z ⊓ Y)) Z.early (𝓝 (⨅ z, len (x z ⊓ Y))) :=
  Basic.early h h'

lemma shift (h : Φ.Orbit A x) (z) : Φ.Orbit A (fun y => x (z * y)) :=
  Basic.shift h z

lemma inf (h : Φ.Orbit A x) (h' : Φ.Orbit A y) :
    Φ.Orbit A (fun z => x z ⊓ y z) := Basic.inf h h'
lemma sup (h : Φ.Orbit A x) (h' : Φ.Orbit A y) :
    Φ.Orbit A (fun z => x z ⊔ y z) := Basic.sup h h'
lemma mul (h : Φ.Orbit A x) (h' : Φ.Orbit B y) :
    Φ.Orbit (A * B) (fun z => x z * y z) := Basic.mul h h'

lemma map (h : Φ.Orbit A x) (hf : W.Integral A B f) (hb : W.Neutral B) :
    Φ.Orbit B (fun z => f.map (x z)) := Basic.map h hf hb
lemma comap (h : Φ.Orbit B x) (hf : W.Integral A B f) (ha : W.Neutral A) :
    Φ.Orbit A (fun z => f.comap (x z)) := Basic.comap h hf ha

lemma core (h : Φ.Orbit A x) (z) : Φ.Core A (x z) :=
  ⟨_, h.shift z, congrArg x (mul_one _)⟩

lemma gap_eq (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (z) :
    gap (x z) (y z) = gap (x 1) (y 1) :=
  congrArg₂ (· - ·) (h.len_eq z) ((h.inf h').len_eq z)

lemma dist_eq (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (z) :
    dist (x z) (y z) = dist (x 1) (y 1) :=
  congrArg₂ (· + ·) (h.gap_eq h' z) (h'.gap_eq h z)

lemma le_iff (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (z) :
    x z ≤ y z ↔ x 1 ≤ y 1 := by
  rw [← gap_eq_zero, h.gap_eq h', gap_eq_zero]

lemma unique (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (he : x 1 = y 1) : x = y := by
  funext z
  rw [← dist_eq_zero, h.dist_eq h', he, dist_self]

lemma tr_eq (h : Φ.Orbit A x) (he : x 1 = X) (z) : Φ.tr A X z = x z :=
  congrFun ((he ▸ h.core 1 : Φ.Core A X).orbit.unique h
    (by subst X; exact (h.core 1).tr_one)) z

lemma tr (h : Φ.Orbit A x) (z u) : Φ.tr A (x z) u = x (z * u) :=
  (h.shift z).tr_eq (congrArg x (mul_one _)) u

lemma uniformContinuous (h : Φ.Orbit A x) : UniformContinuous x := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hd, he⟩ := Metric.continuous_iff.mp h.continuous 1 ε hε
  refine ⟨δ, hd, fun {z u} hzu => ?_⟩
  have b : dist (z * u⁻¹) 1 < δ := by
    rw [← dist_mul_right _ _ u, one_mul, inv_mul_cancel_right]
    exact hzu
  have e := (h.shift z).dist_eq (h.shift u) u⁻¹
  simp only [mul_one, mul_inv_cancel] at e
  rw [← e]
  exact he _ b

lemma len_inf_inv (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (z) :
    len (x z ⊓ y 1) = len (y z⁻¹ ⊓ x 1) := by
  rw [inf_comm _ (x 1)]
  simpa using ((h.shift z).inf h').len_eq z⁻¹ |>.symm

lemma late (h : Φ.Orbit A x) (h' : Φ.Orbit A y) :
    Tendsto (fun z => len (x z ⊓ y 1)) Z.late (𝓝 (⨅ z, len (x z ⊓ y 1))) := by
  simp only [h.len_inf_inv h']
  rw [Function.Surjective.iInf_comp inv_surjective (fun z => len (y z ⊓ x 1))]
  exact (h'.early (h.visible 1)).comp Z.tendsto_inv_late

end Orbit

lemma orbit_iff : Φ.Orbit A x ↔ Φ.Core A (x 1) ∧ Φ.tr A (x 1) = x :=
  ⟨fun h => ⟨h.core _, funext (h.tr_eq rfl)⟩, fun ⟨h,e⟩ => e ▸ h.orbit⟩

lemma isClosed_core (Φ : CoreAction W G) [Φ.Basic] (A : W.C.Ob) :
    IsClosed {X | Φ.Core A X} := Basic.closed _

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Coh.Clear.orbit (h : W.Clear A X)
    (Φ : CoreAction W G) [Φ.Basic] : Φ.Orbit A (fun _ => X) := Basic.clear h

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Coh.Clear.core (h : W.Clear A X)
    (Φ : CoreAction W G) [Φ.Basic] : Φ.Core A X := (h.orbit Φ).core 1

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Coh.Clear.code (h : W.Clear A X)
    (Φ : CoreAction W G) [Φ.Basic] : Φ.Code A X := ⟨h.core Φ, h.reg⟩

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Coh.Clear.tr (h : W.Clear A X)
    (Φ : CoreAction W G) [Φ.Basic] (z) : Φ.tr A X z = X := (h.orbit Φ).tr_eq rfl z

namespace Core

lemma neutral (h : Φ.Core A X) : W.Neutral A := h.orbit.neutral
lemma bundle (h : Φ.Core A X) : W.Bundle A := h.neutral.bundle
lemma visible (h : Φ.Core A X) : W.Visible A X := h.tr_one ▸ h.orbit.visible 1
lemma host (h : Φ.Core A X) : W.Host A X := h.visible.toHost
lemma le (h : Φ.Core A X) : X ≤ (W.η.ob A).full := h.host.le
lemma continuous (h : Φ.Core A X) : Continuous (Φ.tr A X) := h.orbit.continuous
lemma uniformContinuous (h : Φ.Core A X) : UniformContinuous (Φ.tr A X) :=
  h.orbit.uniformContinuous
lemma cheap (h : Φ.Core A X) : W.Cheap A Z.early (Φ.tr A X) := h.orbit.cheap

lemma tr (h : Φ.Core A X) (z) : Φ.Core A (Φ.tr A X z) := h.orbit.core z
lemma tr_tr (h : Φ.Core A X) (z u) : Φ.tr A (Φ.tr A X z) u = Φ.tr A X (z * u) :=
  h.orbit.tr z u

lemma inf (h : Φ.Core A X) (h' : Φ.Core A Y) : Φ.Core A (X ⊓ Y) := by
  simpa only [h.tr_one, h'.tr_one] using (h.orbit.inf h'.orbit).core 1

lemma tr_inf (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    Φ.tr A (X ⊓ Y) z = Φ.tr A X z ⊓ Φ.tr A Y z :=
  (h.orbit.inf h'.orbit).tr_eq (by simp [h.tr_one, h'.tr_one]) z

lemma sup (h : Φ.Core A X) (h' : Φ.Core A Y) : Φ.Core A (X ⊔ Y) := by
  simpa only [h.tr_one, h'.tr_one] using (h.orbit.sup h'.orbit).core 1

lemma tr_sup (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    Φ.tr A (X ⊔ Y) z = Φ.tr A X z ⊔ Φ.tr A Y z :=
  (h.orbit.sup h'.orbit).tr_eq (by simp [h.tr_one, h'.tr_one]) z

lemma mul (h : Φ.Core A X) (h' : Φ.Core B Y) : Φ.Core (A * B) (X * Y) := by
  simpa only [h.tr_one, h'.tr_one] using (h.orbit.mul h'.orbit).core 1

lemma tr_mul (h : Φ.Core A X) (h' : Φ.Core B Y) (z) :
    Φ.tr (A * B) (X * Y) z = Φ.tr A X z * Φ.tr B Y z :=
  (h.orbit.mul h'.orbit).tr_eq (by simp [h.tr_one, h'.tr_one]) z

lemma map (h : Φ.Core A X) (hf : W.Integral A B f) (hb : W.Neutral B) :
    Φ.Core B (f.map X) := by
  simpa only [h.tr_one] using (h.orbit.map hf hb).core 1

lemma tr_map (h : Φ.Core A X) (hf : W.Integral A B f) (hb : W.Neutral B) (z) :
    Φ.tr B (f.map X) z = f.map (Φ.tr A X z) :=
  (h.orbit.map hf hb).tr_eq (by simp [h.tr_one]) z

lemma comap (h : Φ.Core B X) (hf : W.Integral A B f) (hb : W.Neutral A) :
    Φ.Core A (f.comap X) := by
  simpa only [h.tr_one] using (h.orbit.comap hf hb).core 1

lemma tr_comap (h : Φ.Core B X) (hf : W.Integral A B f) (hb : W.Neutral A) (z) :
    Φ.tr A (f.comap X) z = f.comap (Φ.tr B X z) :=
  (h.orbit.comap hf hb).tr_eq (by simp [h.tr_one]) z

lemma len_tr (h : Φ.Core A X) (z) : len (Φ.tr A X z) = len X :=
  (h.orbit.len_eq z).trans (congrArg len h.tr_one)

lemma gap_tr (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    gap (Φ.tr A X z) (Φ.tr A Y z) = gap X Y := by
  simpa only [h.tr_one, h'.tr_one] using h.orbit.gap_eq h'.orbit z

lemma dist_tr (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    dist (Φ.tr A X z) (Φ.tr A Y z) = dist X Y := by
  simpa only [h.tr_one, h'.tr_one] using h.orbit.dist_eq h'.orbit z

lemma tr_le_tr (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    Φ.tr A X z ≤ Φ.tr A Y z ↔ X ≤ Y := by
  simpa only [h.tr_one, h'.tr_one] using h.orbit.le_iff h'.orbit z

lemma tr_eq_tr (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    Φ.tr A X z = Φ.tr A Y z ↔ X = Y := by
  rw [← dist_eq_zero, h.dist_tr h', dist_eq_zero]

lemma tr_tr_inv (h : Φ.Core A X) (z) : Φ.tr A (Φ.tr A X z) z⁻¹ = X := by
  rw [h.tr_tr, mul_inv_cancel, h.tr_one]

lemma tr_inv_tr (h : Φ.Core A X) (z) : Φ.tr A (Φ.tr A X z⁻¹) z = X := by
  rw [h.tr_tr, inv_mul_cancel, h.tr_one]

lemma early (h : Φ.Core A X) (h' : W.Visible A Y) :
    Tendsto (fun z => len (Φ.tr A X z ⊓ Y)) Z.early (𝓝 (⨅ z, len (Φ.tr A X z ⊓ Y))) :=
  h.orbit.early h'

lemma late (h : Φ.Core A X) (h' : Φ.Core A Y) :
    Tendsto (fun z => len (Φ.tr A X z ⊓ Y)) Z.late (𝓝 (⨅ z, len (Φ.tr A X z ⊓ Y))) := by
  simpa only [h'.tr_one] using h.orbit.late h'.orbit

end Core

section InfSup
variable [W.Metric] {ι : Sort*} [Nonempty ι] {F : ι → W.G.Cut}

omit [W.Metric] [Nonempty ι] in
lemma bddAbove_range (h : ∀ i, Φ.Core A (F i)) : BddAbove (Set.range F) :=
  ⟨_, Set.forall_mem_range.mpr (fun i => (h i).le)⟩

lemma core_iSup (h : ∀ i, Φ.Core A (F i)) : Φ.Core A (⨆ i, F i) :=
  closed_ciSup (Φ.isClosed_core A) (fun _ _ => Core.sup) (bddAbove_range h) h

lemma core_iInf (h : ∀ i, Φ.Core A (F i)) : Φ.Core A (⨅ i, F i) :=
  closed_ciInf (Φ.isClosed_core A) (fun _ _ => Core.inf) ⟨⊥, fun _ _ => bot_le⟩ h

lemma tr_iSup (h : ∀ i, Φ.Core A (F i)) (z) :
    Φ.tr A (⨆ i, F i) z = ⨆ i, Φ.tr A (F i) z := by
  apply le_antisymm
  · have hc := core_iSup (fun i => (h i).tr z)
    rw [← hc.tr_inv_tr z, (core_iSup h).tr_le_tr (hc.tr _)]
    refine ciSup_le fun i => ?_
    rw [← (h i).tr_le_tr (hc.tr _) z, hc.tr_inv_tr]
    exact le_ciSup (bddAbove_range (fun i => (h i).tr z)) i
  · exact ciSup_le (fun i => ((h i).tr_le_tr (core_iSup h) _).mpr
      (le_ciSup (bddAbove_range h) i))

lemma tr_iInf (h : ∀ i, Φ.Core A (F i)) (z) :
    Φ.tr A (⨅ i, F i) z = ⨅ i, Φ.tr A (F i) z := by
  apply le_antisymm
  · exact le_ciInf (fun i => ((core_iInf h).tr_le_tr (h i) _).mpr
      (ciInf_le ⟨⊥, fun _ _ => bot_le⟩ i))
  · have hc := core_iInf (fun i => (h i).tr z)
    rw [← hc.tr_inv_tr z, (hc.tr _).tr_le_tr (core_iInf h)]
    refine le_ciInf fun i => ?_
    rw [← (hc.tr _).tr_le_tr (h i) z, hc.tr_inv_tr]
    exact ciInf_le ⟨⊥, fun _ _ => bot_le⟩ i

end InfSup

section Continuity

variable {ι : Type*} {l : Filter ι} {x : ι → W.G.Cut} {v : ι → Z G}

lemma Core.tendsto_tr (h : Φ.Core A X) (hc : ∀ᶠ i in l, Φ.Core A (x i))
    (hx : Tendsto x l (𝓝 X)) (hv : Tendsto v l (𝓝 z)) :
    Tendsto (fun i => Φ.tr A (x i) (v i)) l (𝓝 (Φ.tr A X z)) := by
  apply ((h.continuous.tendsto z).comp hv).congr_dist
  refine (tendsto_iff_dist_tendsto_zero.mp hx).congr' ?_
  filter_upwards [hc] with i hi
  simp only [Function.comp_apply, h.dist_tr hi, dist_comm X]

lemma core_of_tendsto [l.NeBot] (hc : ∀ᶠ i in l, Φ.Core A (x i))
    (hx : Tendsto x l (𝓝 X)) : Φ.Core A X :=
  (Φ.isClosed_core A).mem_of_tendsto hx hc

end Continuity

namespace Code

lemma neutral (h : Φ.Code A X) : W.Neutral A := h.core.neutral
lemma bundle (h : Φ.Code A X) : W.Bundle A := h.core.bundle
lemma visible (h : Φ.Code A X) : W.Visible A X := h.core.visible
lemma host (h : Φ.Code A X) : W.Host A X := h.core.host
lemma le (h : Φ.Code A X) : X ≤ (W.η.ob A).full := h.core.le

variable [Φ.Scaling]

lemma tr (h : Φ.Code A X) (z) : Φ.Code A (Φ.tr A X z) :=
  ⟨h.core.tr z, Scaling.reg h z⟩

omit [Φ.Basic] in
lemma deg_tr (h : Φ.Code A X) (z) : W.deg A (Φ.tr A X z) = z.R * W.deg A X :=
  Scaling.deg h z

end Code

lemma Core.reg_tr_iff [Φ.Scaling] (h : Φ.Core A X) (z) :
    W.Reg A (Φ.tr A X z) ↔ W.Reg A X := by
  refine ⟨fun h' => ?_, fun h' => Scaling.reg ⟨h, h'⟩ z⟩
  rw [← h.tr_tr_inv z]
  exact Scaling.reg ⟨h.tr z, h'⟩ _

end CoreAction
end OAI.NumberTheory.BSD.RADCOM
