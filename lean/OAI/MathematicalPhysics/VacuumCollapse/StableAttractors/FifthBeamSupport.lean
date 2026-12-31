module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotMixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Linear operations on traces and fields

Helpers for operations on beam inputs and cell fields (`Bounds` module)
and extracting coefficients. For example `Cell.Bounds.pcoeff`: bounds on
envelopes (an `Entry`) are stable under coefficient extraction.
Project to the LF field via `low`, or realize the high part with phases
via `wave`; both commute with extraction.

See also Beam.SafeOps and Carrier.Rules.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Ep Fifth

namespace Ep

/-! ## Inputs -/

section Feeds

variable {ι : Type} {s s' : ℋ (Finset Addr)} {m : PlotKind}
  {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] {r : ℋ 𝕜}

namespace FedEq

variable {u v u' v' : ℋ Feed}

lemma refl : FedEq s u u :=
  fun _ _ => Scale.TrSimilar.refl

lemma of_eq (h : Ev (u = v)) : FedEq s u v :=
  fun i _ => .of_eq (h.mono fun h => congrFun h i)

lemma symm (h : FedEq s u v) : FedEq s v u :=
  fun i hi => (h i hi).symm

lemma trans (h : FedEq s u v) (k : FedEq s v u') : FedEq s u u' :=
  fun i hi => (h i hi).trans (k i hi)

lemma add (hu : FedEq s u u') (hv : FedEq s v v') : FedEq s (u + v) (u' + v') :=
  fun i hi => (hu i hi).add (hv i hi)

lemma smul (hu : FedEq s u u') (hr : K.Modt r) : FedEq s (r • u) (r • u') :=
  fun i hi => (hu i hi).smul hr

lemma subset (hu : FedEq s u u') (hs : Ev (s' ⊆ s)) : FedEq s' u u' :=
  fun i hi => hu i ((hs.and hi).mono fun h => h.1 h.2)

lemma sum {u u' : ℋ (ι → Feed)} (S : Finset ι)
    (hu : ∀ i ∈ S, FedEq s (u i) (u' i)) :
    FedEq s (∑ i ∈ S, u i) (∑ i ∈ S, u' i) := by
  intro j hj
  simp only [Finset.sum_apply]
  exact Scale.TrSimilar.sum _ fun i hi => hu i hi j hj

end FedEq

namespace FedPlots

variable {u v : ℋ (ℝ → Feed)}

lemma zero : FedPlots s m (fun _ => 0) :=
  fun _ _ => Scale.TrPlots.zero

lemma add (hu : FedPlots s m u) (hv : FedPlots s m v) : FedPlots s m (fun t => u t + v t) :=
  fun i hi => (hu i hi).add (hv i hi)

lemma smul (hu : FedPlots s m u) {w : ℋ (ℝ → ℝ)} (hr : K.Plot m w) :
    FedPlots s m (fun t => w t • u t) :=
  fun i hi => (hu i hi).smul hr

lemma subset (hu : FedPlots s m u) (hs : Ev (s' ⊆ s)) : FedPlots s' m u :=
  fun i hi => hu i ((hs.and hi).mono fun h => h.1 h.2)

lemma sum {u : ℋ (ι → ℝ → Feed)} (S : Finset ι)
    (hu : ∀ i ∈ S, FedPlots s m (u i)) :
    FedPlots s m (fun t => ∑ i ∈ S, u i t) := by
  intro j hj
  simp only [Finset.sum_apply]
  exact Scale.TrPlots.sum _ fun i hi => hu i hi j hj

end FedPlots

variable [SMulCommClass ℝ 𝕜 ℂ]
variable [Epoch] {e e' c c' b : ℝ} {x : ℋ Cell}
variable {u v : ℋ Feed}

lemma FedPlots.const (h : Fed s e c u) : FedPlots s m (fun _ => u) :=
  fun i hi => .const (h i hi).pays

namespace Fed

lemma zero : Fed s e c 0 :=
  fun _ _ => Safe.zero

lemma add (hu : Fed s e c u) (hv : Fed s e c v) : Fed s e c (u + v) :=
  fun i hi => (hu i hi).add (hv i hi)

lemma smul_zero (hu : Fed s e c u) (hr : K.Bd 0 r) : Fed s e c (r • u) :=
  fun i hi => (hu i hi).smul_zero hr

lemma smul (hu : Fed s e c u) (hr : K.Bd b r) : Fed s e (c - b) (r • u) :=
  fun i hi => (hu i hi).smul hr

lemma subset (hu : Fed s e c u) (hs : Ev (s' ⊆ s)) : Fed s' e c u :=
  fun i hi => hu i ((hs.and hi).mono fun h => h.1 h.2)

lemma sum {u : ℋ (ι → Feed)} (S : Finset ι)
    (hu : ∀ i ∈ S, Fed s e c (u i)) :
    Fed s e c (∑ i ∈ S, u i) := by
  intro j hj
  simp only [Finset.sum_apply]
  exact Safe.sum _ fun i hi => hu i hi j hj

lemma mono (h : Fed s e c u) (he : e ≤ e') (hc : c' ≤ c) : Fed s e' c' u :=
  fun i hi => (h i hi).mono (sub_le_sub_right he _) hc

lemma congr (h : Fed s e c u) (hu : Ev (u = v)) : Fed s e c v :=
  fun i hi => (h i hi).congr (hu.mono fun h => congrFun h i)

lemma isDisk : K.IsDisk (V := Feed) (Fed s e c) :=
  ⟨.zero, Fed.add, fun hr hu => hu.smul_zero hr⟩

end Fed

namespace Cell.disk

lemma fed (h : disk x e u) : Fed x.inputs e (20 + duration x) u := h

lemma zero : disk x e 0 := Fed.zero

lemma smul_zero (hu : disk x e u) (hr : K.Bd 0 r) : disk x e (r • u) :=
  Fed.smul_zero hu hr

lemma sum {u : ℋ (ι → Feed)} (S : Finset ι)
    (hu : ∀ i ∈ S, disk x e (u i)) :
    disk x e (∑ i ∈ S, u i) :=
  Fed.sum S hu

end Cell.disk

end Feeds

/-! ## Component fields -/

namespace Entry

@[expose] def highLinear : Entry →ₗ[ℂ] Entry where
  toFun := high
  map_add' u v := by
    funext q
    by_cases h : q = Far.Charge.lf <;> simp [high, h]
  map_smul' r u := by funext q; simp [high]

@[expose] def lowLinear : Entry →ₗ[ℂ] CTenF where
  toFun := low
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[expose] def waveLinear [Epoch] [Cur] : Entry →ₗ[ℂ] CTenF where
  toFun := wave
  map_add' u v := by
    change carrier.realize (highLinear (u + v)) = _
    rw [map_add, Carrier.realize_add]
    rfl
  map_smul' r u := by
    change carrier.realize (highLinear (r • u)) = _
    rw [map_smul, Carrier.realize_smul]
    rfl

variable {ι : Type} (u v : Entry)

lemma high_add : high (u + v) = high u + high v := map_add highLinear u v
lemma high_sub : high (u - v) = high u - high v := map_sub highLinear u v

lemma high_rsmul (r : ℝ) : high (r • u) = r • high u :=
  map_smul (highLinear.restrictScalars ℝ) r u

lemma high_pcoeff [Cur] (m : PlotKind) (f : ℝ → Entry) (j : ℤ) :
    high (K.pcoeff m f j) = K.pcoeff m (fun t => high (f t)) j :=
  (K.pcoeff_map m j f (highLinear.restrictScalars ℝ)).symm

lemma high_mix [Cur] (f : (ι → ℝ) → Entry) (s : Finset ι) :
    high (K.mix f s) = K.mix (fun t => high (f t)) s :=
  (K.mix_map f s (highLinear.restrictScalars ℝ)).symm

lemma low_add : low (u + v) = low u + low v := map_add lowLinear u v
lemma low_sub : low (u - v) = low u - low v := map_sub lowLinear u v

lemma low_rsmul (r : ℝ) : low (r • u) = r • low u :=
  map_smul (lowLinear.restrictScalars ℝ) r u

lemma low_pcoeff [Cur] (m : PlotKind) (f : ℝ → Entry) (j : ℤ) :
    low (K.pcoeff m f j) = K.pcoeff m (fun t => low (f t)) j :=
  (K.pcoeff_map m j f (lowLinear.restrictScalars ℝ)).symm

lemma low_mix [Cur] (f : (ι → ℝ) → Entry) (s : Finset ι) :
    low (K.mix f s) = K.mix (fun t => low (f t)) s :=
  (K.mix_map f s (lowLinear.restrictScalars ℝ)).symm

variable [Epoch] [Cur]

lemma wave_add : wave (u + v) = wave u + wave v := map_add waveLinear u v
lemma wave_sub : wave (u - v) = wave u - wave v := map_sub waveLinear u v

lemma wave_rsmul (r : ℝ) : wave (r • u) = r • wave u :=
  map_smul (waveLinear.restrictScalars ℝ) r u

lemma wave_pcoeff (m : PlotKind) (f : ℝ → Entry) (j : ℤ) :
    wave (K.pcoeff m f j) = K.pcoeff m (fun t => wave (f t)) j :=
  (K.pcoeff_map m j f (waveLinear.restrictScalars ℝ)).symm

lemma wave_mix (f : (ι → ℝ) → Entry) (s : Finset ι) :
    wave (K.mix f s) = K.mix (fun t => wave (f t)) s :=
  (K.mix_map f s (waveLinear.restrictScalars ℝ)).symm

end Entry
end Ep

/-! ## Envelope bounds and component projections -/

namespace View

section

variable {K : Scale} {d d' : View K (X 4)} {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : ℋ (Carrier α)} {m : PlotKind} {f b : ℝ}

namespace EnvNull

variable {u v : ℋ (α → X 4 → E)}

lemma zero : d.EnvNull c (E := E) 0 :=
  fun _ _ => Null.zero

lemma add (hu : d.EnvNull c u) (hv : d.EnvNull c v) : d.EnvNull c (u + v) :=
  fun _ h => (hu _ h).add (hv _ h)

lemma sub (hu : d.EnvNull c u) (hv : d.EnvNull c v) : d.EnvNull c (u - v) :=
  fun _ h => (hu _ h).sub (hv _ h)

lemma congr (hu : d.EnvNull c u) (h : Ev (u = v)) : d.EnvNull c v :=
  fun q hq => (hu q hq).congr (h.mono fun h => congrFun h q)

lemma restrict (hu : d.EnvNull c u) (h : d'.Sub d) : d'.EnvNull c u :=
  fun q hq => (hu q hq).restrict h

lemma pcoeff {u : ℋ (ℝ → α → X 4 → E)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.EnvNull c (u t)) (j : ℋ ℤ) :
    d.EnvNull c (K.pcoeff m u j) := by
  intro q hq
  simp only [Scale.pcoeff_apply]
  exact Null.pcoeff (fun t ht => h t ht q hq) _

end EnvNull

lemma Env.pcoeff {u : ℋ (ℝ → α → X 4 → E)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.Env c f b (u t)) (j : ℋ ℤ) :
    d.Env c f b (K.pcoeff m u j) := by
  constructor <;> intro q hq <;> simp only [Scale.pcoeff_apply]
  · exact Band.pcoeff (fun t ht => (h t ht).band q hq) _
  · exact Null.pcoeff (fun t ht => (h t ht).support q hq) _

end

variable [Epoch] {d : View K (X 4)} {f b : ℝ} {u : ℋ Entry}

omit [Epoch] in
private lemma high_cases (q : ℋ Far.Charge) :
    (∀ u : ℋ Entry, Ev (u q = u.high q)) ∨
      (∀ u : ℋ Entry, Ev (0 = u.high q)) := by
  by_cases h : Ev (q = Far.Charge.lf)
  · right
    exact fun _ => h.mono fun h => Eq.symm (ite_eq_left h)
  · left
    exact fun _ => (Ev.not_iff.mpr h).mono fun h => Eq.symm (ite_eq_right h)

lemma Env.high (hu : d.Env carrier f b u) : d.Env carrier f b u.high := by
  constructor <;> intro q hq <;> rcases high_cases q with h | h
  · exact (hu.band q hq).congr (h u)
  · exact Band.zero.congr (h u)
  · exact (hu.support q hq).congr (h u)
  · exact Null.zero.congr (h u)

lemma EnvNull.high (hu : d.EnvNull carrier u) : d.EnvNull carrier u.high := by
  intro q hq
  rcases high_cases q with h | h
  · exact (hu q hq).congr (h u)
  · exact Null.zero.congr (h u)

variable [BeamOK]

lemma Env.low (hu : d.Env carrier f b u) : d.Band 0 f b u.low := /-impl-/
  hu.band _ (BeamOK.carrier d).low_mem

lemma Env.wave (hu : d.Env carrier f b u) (hf : f ≤ 1) : d.Band 0 1 b u.wave := /-impl-/
  hu.high.realize (BeamOK.carrier _) hf

lemma EnvNull.low (hu : d.EnvNull carrier u) : d.Null u.low := /-impl-/
  hu _ (BeamOK.carrier d).low_mem

lemma EnvNull.wave (hu : d.EnvNull carrier u) : d.Null u.wave := /-impl-/
  hu.high.realize (BeamOK.carrier _)

end View

namespace Ep

variable [Epoch]

/-! ## Projection on entry plots -/

namespace EntryPlots

variable {d : View K (X 4)} {m : PlotKind} {u v : ℋ (ℝ → Entry)}

lemma sub (hu : EntryPlots d m u) (hv : EntryPlots d m v) :
    EntryPlots d m (fun t => u t - v t) :=
  fun q hq => (hu q hq).sub (hv q hq)

lemma high (hu : EntryPlots d m u) : EntryPlots d m (fun t => (u t).high) := by
  intro q hq x hx
  rcases View.high_cases q with h | h
  · exact (hu q hq x hx).congr fun t _ => (h (u t)).mono fun h => congrFun h x
  · exact Scale.Plot.zero.congr fun t _ => (h (u t)).mono fun h => congrFun h x

variable [BeamOK]

lemma low (hu : EntryPlots d m u) : d.Plot m (fun t => (u t).low) := /-impl-/
  hu _ (BeamOK.carrier d).low_mem

lemma wave (hu : EntryPlots d m u) : d.Plot m (fun t => (u t).wave) := /-impl-/ by
  intro x hx
  unfold Entry.wave Carrier.realize
  refine Scale.Plot.hsum (BeamOK.carrier d).count fun q hq => ?_
  refine (Scale.Plot.const ?_).smul (hu.high q hq x hx)
  refine ⟨0, fun b hb => Ev.all ?_⟩
  intro
  rw [Carrier.norm_wave]
  exact Real.one_le_rpow K.one_lt.le hb.le

end EntryPlots

/-! ## LF inputs -/

variable {e : ℝ}

namespace BeamCap
open scoped Price

lemma one (h : BeamCap e) : e ≤ 1 := h.2.trans (by norm_num)
lemma eps (h : BeamCap e) : eps0 ≤ e := h.1

lemma pos (h : BeamCap e) : 0 < e := lt_of_lt_of_le (Epoch.tiny_pos _) h.1

variable [Ladder]

lemma gt_a (h : BeamCap e) : a < e := lt_of_lt_of_le (by price) h.1
lemma min : BeamCap eps0 := ⟨le_rfl, by price⟩
lemma max : BeamCap 0.051 := ⟨min.2, le_rfl⟩

end BeamCap

namespace BeamLF

variable {f : ℋ LF}

lemma zero (he : BeamCap e) : BeamLF e 0 := ⟨he, View.Band.zero⟩

lemma band [BeamOK] (hf : BeamLF e f) (c : ℋ Cell) :
    (Cell.view c).Band 0 e (-1.001) f := /-impl-/
  hf.good.restrict (Cell.view_sub c)

end BeamLF

/-! ## Bounds on a field of the cell computation -/

namespace Cell

variable {c : ℋ Cell} {k : ℝ} {m : PlotKind} {ι : Type}

namespace Bounds

lemma pcoeff {u : ℋ (ℝ → Entry)} (h : ∀ t : ℋ ℝ, K.PlotDom m t → Bounds c e k (u t))
    (j : ℋ ℤ) : Bounds c e k (K.pcoeff m u j) := by
  refine ⟨.pcoeff (fun t ht => (h t ht).env) _,
    .pcoeff (fun t ht => (h t ht).weight) _, ?_, .pcoeff (fun t ht => (h t ht).support) _⟩
  simp only [Entry.low_pcoeff]
  exact View.Band.pcoeff (fun t ht => (h t ht).low) _

lemma mix [Fintype ι] {u : ℋ ((ι → ℝ) → Entry)}
    (h : ∀ t : ℋ (ι → ℝ), K.Bd 0 t → Bounds c e k (u t)) (s : Finset ι) :
    Bounds c e k (K.mix u s) :=
  Scale.mix_of_pcoeff (K := K) (f := u) (Bounds c e k)
    (fun v hv => pcoeff (m := .arc) (u := v) hv 1) h s

end Bounds

end Cell
end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
