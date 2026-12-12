module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Conn
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatibleMatrix
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatibleReg
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameCover
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatiblePrimitive
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ConstGlue
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Regularizing the wild derivative in marking

Global existence.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}
variable [DecidableEq I] {δ : CDer} {β : s.D → Mat s.n} {d : s.D} {e : C.T → Mat s.n}

/-- Good action at d: calm on regular frames. -/
def RegularizedAt (C : SNCModel V) (δ : CDer) (β : s.D → Mat s.n) (d : s.D) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {z : C.T → I → ℂ} {e : C.T → Mat s.n},
    EtaleCoord z (C.p d) → C.AF e (C.p d) →
    MatrixCompatible (z ∘ C.p) δ β 0 (C.mark e) d

omit [DecidableEq I] in
lemma isoD (hz : EtaleCoord z (C.p d)) : HolIsoAt (z ∘ C.p) d :=
  hz.holIsoAt.comp (C.holIsoAt d)

lemma calmScD {f : C.T → ℂ} (hz : EtaleCoord z (C.p d)) (hf : MorphAt f (C.p d)) (δ : CDer) :
    ScalarCompatible (z ∘ C.p) δ (f ∘ C.p) d :=
  (calm_reg hz hf δ).pull (C.holIsoAt d) hz.holIsoAt

lemma calmMD {m n : Type} [Fintype m] [Fintype n] {f : C.T → Matrix m n ℂ}
    (hz : EtaleCoord z (C.p d)) (hf : MorphAt f (C.p d)) (δ : CDer) :
    MatrixCompatible (z ∘ C.p) δ 0 0 (f ∘ C.p) d :=
  DerivationCompatible.of_entry (isoD hz) fun i j => calmScD hz (hf.entry i j) δ

omit [DecidableEq I] in
lemma ev_p {P : C.T → Prop} (h : ∀ᶠ x in znhds (C.p d), P x) :
    ∀ᶠ d' in 𝓝 d, P (C.p d') :=
  C.continuous.continuousAt.eventually (h.filter_mono (finer_zar _))

lemma regularizedAt_of (hz : EtaleCoord z (C.p d)) (he : C.AF e (C.p d))
    (h : MatrixCompatible (z ∘ C.p) δ β 0 (C.mark e) d) : C.RegularizedAt δ β d := by
  intro J _ _ w f hw hf
  apply ((h.change (isoD hz) (isoD hw) (fun i => calmScD hw (hz.morphAt.apply i) δ)).matmul
    (calmMD hw (he.ratio hf) δ) (isoD hw)).congr (isoD hw)
  filter_upwards [ev_p he.eventually] with q hq
  rw [Function.comp_apply,mark,mul_assoc,mir hq.unit,mark]

lemma RegularizedAt.shift (h : C.RegularizedAt δ β d) {b : s.D → Mat s.n} (k)
    (eq : ∀ᶠ q in 𝓝 d, b q = β q + k) : C.RegularizedAt δ b d := by
  intro I _ _ z e hz he
  have m : MatrixCompatible (z ∘ C.p) δ b β (fun _ => 1) d :=
    calm_fixed (isoD hz) _ _ k (eq.mono fun q hq => by rw [matS,ms_one,hq]; abel)
  simpa only [Matrix.one_mul] using m.matmul (h hz he) (isoD hz)

private lemma agree (B : HasHeckeForms V) {b : s.D → Mat s.n}
    (ev : ∀ᶠ q in 𝓝 d, C.RegularizedAt δ β q ∧ C.RegularizedAt δ b q) :
    ∀ᶠ q in 𝓝 d, β q - b q = β d - b d := by
  classical
  obtain ⟨I,_,z,_,hz⟩ := C.snc (C.p d)
  have h : ∀ᶠ q in 𝓝 d, MatrixCompatible (z ∘ C.p) δ β b (fun _ => 1) q := by
    filter_upwards [ev,ev_p hz.coord.eventually] with q hq hw
    obtain ⟨e,he⟩ := C.af B (C.p q)
    apply (hq.2 hw he).cancel_right (isoD hw) he.frame.mark_unit regAt_const
    simpa only [Matrix.one_mul] using hq.1 hw he
  simpa only [matS,ms_one] using fixed_of_calm (isoD hz.coord) h

omit [DecidableEq I] in
lemma chart_empty (hz : EtaleCoord z (C.p d)) : C.Chart z ∅ (C.p d) :=
  ⟨hz, (mem_range (C.p_mem d)).mono fun _ h => by simp [h]⟩

lemma ax_mark (hz : EtaleCoord z (C.p d)) (he : C.AF e (C.p d)) (i) :
    ax (z ∘ C.p) i (C.mark e) d = C.mark e d * C.conn z ∅ e i (C.p d) := by
  simpa [wheel,spoke] using he.frame.wheel_mark (chart_empty hz).sncChart i

lemma exists_regularizedAt (C : SNCModel V) (B : HasHeckeForms V) (δ : CDer) :
    ∃ β, ∀ d, C.RegularizedAt δ β d := by
  have : CManifold s.D := ⟨fun q => ⟨_,(C.holIsoAt q).hasDim_iff.mpr (hasDim_cdim _)⟩⟩
  have := CManifold.slc s.D
  refine const_glue (C.RegularizedAt δ) (fun _ _ _ k h => h.shift k) (fun _ _ _ => agree B) fun d => ?_
  classical
  obtain ⟨I,_,z,_,hz⟩ := C.snc (C.p d)
  obtain ⟨e,he⟩ := C.af B (C.p d)
  have ev := ev_p (hz.coord.eventually.and he.eventually)
  have cur : ∀ᶠ q in 𝓝 d, LocalDerivation (z ∘ C.p) δ (C.mark e) (fun i => C.conn z ∅ e i ∘ C.p) q := by
    filter_upwards [ev] with q hq
    exact ⟨isoD hq.1, hq.2.frame.mark_hol, hq.2.frame.mark_unit, ax_mark hq.1 hq.2,
      fun i => calmMD hq.1 (hq.2.conn (chart_empty hq.1) i) δ⟩
  obtain ⟨β,h⟩ := LocalDerivation.exists_calm cur
  exact ⟨β,(ev.and h).mono fun _ p => regularizedAt_of p.1.1 p.1.2 p.2⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
