module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Gate
import OAI.NumberTheory.Langlands.BlochKato.SW.Paint

/-!
# Vertical phase parameter

The base-group parameter of the vertical flag. Earnings on band
readings may be matrix-weighted according to this parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

namespace Wave
variable (W : Wave B) {p : Nat.Primes}

def hem (i) (u : W.Stage p i) := B.C.tr (W.k i) u.val.2

lemma hem_calm (p) : Calm (W.hem (p:=p)) where
  compact := ⟨Set.univ,isCompact_univ,fun _ _ => Set.mem_univ _⟩
  meas _ := ((B.C.tr _).continuous.comp
    (continuous_snd.comp continuous_subtype_val)).stronglyMeasurable

lemma preserving_hem (p i) : MeasurePreserving (W.hem i) (W.phase p i)
    (ENNReal.ofReal (logPrime p) • haarProb B.C.base.G) := by
  let G := B.C.G (W.k i)
  let T := Multiplicative.toAdd ⁻¹' Set.Ico 0 (logPrime p)
  have set : phaseSet G p = T ×ˢ Set.univ := by ext; simp [T,phaseSet]
  have m : MeasurePreserving Prod.snd ((kappa G).restrict (phaseSet G p))
      (ENNReal.ofReal (logPrime p) • haarProb G) := by
    refine ⟨measurable_snd,?_⟩
    rw [set,kappa,← Measure.prod_restrict, Measure.restrict_univ,Measure.map_snd_prod,
      Measure.restrict_apply_univ,
      preserving_toAdd.measure_preimage measurableSet_Ico.nullMeasurableSet,
      Real.volume_Ico,sub_zero]
  refine MeasurePreserving.comp (g:=B.C.tr (W.k i)) ?_
    (m.comp (measurePreserving_subtype_coe (measurableSet_phaseSet G p)))
  have w := haarProb_preserving _ (B.C.tr_surjective (W.k i))
  exact ⟨w.measurable,by rw [Measure.map_smul _ w.measurable.aemeasurable, w.map_eq]⟩

lemma integrate_hem (p i) {f : B.C.base.G → ℝ} (c : Continuous f) :
    (∫ u, f (W.hem i u) ∂W.phase p i) =
      logPrime p * ∫ v, f v ∂haarProb B.C.base.G := by
  have h := W.preserving_hem p i
  rw [← integral_map h.measurable.aemeasurable c.aestronglyMeasurable,
    h.map_eq,integral_smul_measure,ENNReal.toReal_ofReal (logPrime_pos _).le,smul_eq_mul]

def vertical (i) (z : W.Ray p i) := W.hem i z.2

lemma vertical_calm (p) : Calm (W.vertical (p:=p)) :=
  (W.hem_calm p).pull (fun _ => measurable_snd)

def spindle (w : W.Dot p) := w.eval W.vertical

lemma spindle_lim (w : W.Dot p) :
    Tendsto (fun z => W.vertical z.1 z.2) w.f (𝓝 (W.spindle w)) :=
  (W.vertical_calm p).tendsto w

end Wave

structure Bright (X : B.C.base.G → Box n) (u : ℝ) : Prop where
  continuous : Continuous X
  mean : (∫ v, X v ∂haarProb B.C.base.G) = u • 1

lemma Bright.const (u : ℝ) : Bright (B:=B) (fun _ => u • 1) u where
  continuous := continuous_const
  mean := by simp

lemma Bright.avg {X : B.C.base.G → Box n} {u} (h : Bright X u)
    (W : Wave B) (p i) (d : Box n) :
    (∫ y, tr (X (W.hem i y) * d) ∂W.phase p i) =
      logPrime p * u * tr d := by
  rw [W.integrate_hem _ _ (f:=fun v => tr (X v * d))
    (continuous_tr.comp (h.continuous.mul continuous_const)),
    through _ h.continuous (fun x => tr (x*d))
      (by intros; rw [add_mul,tr_add]) (by intros; rw [smul_mul_assoc,tr_smul,smul_eq_mul]),
    h.mean,smul_mul_assoc,one_mul,tr_smul,mul_assoc]

namespace Manifest

variable  {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]
  {p : B.C.split} {c : Clip R A}
variable (M L)

def Applies (p : B.C.split) (c : Clip R A) (b : Receivable g)
    (r : ℤ → W.Dot p → ℝ) : Prop :=
  ∃ f : Verse W p, M.Earns L c b f ∧
    ∀ j w, Tendsto (fun z => f j z.1 z.2) w.f (𝓝 (r j w))

namespace Applies

variable {M L}

lemma add {a b f r} (s : M.Applies L p c a f) (t : M.Applies L p c b r)
    (h : Window c) (hx : 0 < g.s.X) :
    M.Applies L p c (a+b) (fun j w => f j w + r j w) := by
  obtain ⟨_,e,i⟩ := s
  obtain ⟨_,y,k⟩ := t
  exact ⟨_,e.add y h hx,fun _ _ => (i ..).add (k ..)⟩

lemma lyric [NeZero n] {a f} (s : M.Applies L p c a f)
    (e : Bill.clip g p c = a) {D}
    (backs : ∀ j w, Live g c p j w → L.Backed w (D * f j w)) :
    M.Lyric L p c D := by
  subst a
  obtain ⟨_,y,k⟩ := s
  refine ⟨_,y,fun j w live => ?_⟩
  rw [w.eval_eq (k j w)]
  exact backs j w live

end Applies

variable (p)

lemma applies_fee (sc : g.s.Good d.input.J) (h : Window c)
    {f : B.C.base.G → ℝ} (cf : Continuous f)
    (eq : (∫ v, f v ∂haarProb B.C.base.G) = -(block n * c.ask.charge)) :
    M.Applies L p c (Bill.fee c) (fun _ w => f (W.spindle w)) := by
  let r : Verse W p := fun _ i z => f (W.vertical i z)
  have calm (_j) : Calm (r _j) := (W.vertical_calm _).comp cf
  refine ⟨r,⟨calm,h.calm sc.X_pos calm,?_⟩,fun j w =>
    (cf.tendsto _).comp (W.spindle_lim w)⟩
  have e : W.U.mean (W.leg p) (sing g c r) =
      g.s.L * c.length * (logPrime p * -(block n * c.ask.charge)) := by
    apply UFrame.mean_eq
    refine tendsto_const_nhds.congr fun i => ?_
    symm
    refine (h.open_side (p:=p) sc true ((W.hem_calm p).comp cf) i).trans ?_
    rw [W.integrate_hem _ _ cf,eq]
  rw [e,Bill.fee]
  convert M.pays_charge L c.charge using 1
  have := logPrime_pos p
  have := sc.L_pos
  unfold Clip.charge
  field_simp

lemma applies_flat (sc : g.s.Good d.input.J) (h : Window c) :
    M.Applies L p c (Bill.fee c) (fun _ _ => -(block n * c.ask.charge)) :=
  M.applies_fee L p sc h (continuous_const (y:=-(block n * c.ask.charge))) (by simp)

end Manifest

end OAI.NumberTheory.Langlands.BlochKato.SW
