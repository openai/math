module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamDiagonal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstallAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierRemEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The Picard operators

Weighted estimates for the diagonal linear terms, nonlinear remainder
and leading inverse in the cell solver. Relation of the raw amplitude
fixed point equation to the physical equation.

The raw step is estimated with a granular envelope predicate: two
exponents better on displacement than low source, both for the fields
and their differences. Error estimates for the scaled jets preserve
weights, cap, and pay a gain on all charges, most importantly a
1.001 gain on harmonic charges. This is what compensates trading an
elliptic inverse for only a transport inverse. The contraction has no
cap loss even on the full range of charges. It works also on regular
subregions, with no interior cone assumption on either side of a
characteristic cutoff.

We also give existence of individual raw updates (not yet the fixed
point); only finiteness of their base exponent is needed directly
from construction. Finally we treat the low driver step, using the
elliptic division estimates on thicker domains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section
@[expose] public section

open scoped Price

open Fifth Fourth ER Filter
open Far (Charge)
open scoped Matrix.Norms.Elementwise

variable [Epoch] {d d' : View K (X 4)} {c : ℋ Cell}
    {x : ℋ (X 4)} {e b b' : ℝ}
    {q r : ℋ Charge} {u v U V : ℋ Entry}

structure Patch (d : View K (X 4)) (c : ℋ Cell) (e : ℝ) : Prop where
  sub : d.bare.Sub (view c)
  cap : BeamCap e

namespace Patch

theorem bare (P : Patch d c e) : Patch d.bare c e := ⟨P.sub, P.cap⟩

theorem full (c : ℋ Cell) (he : BeamCap e) : Patch (view c) c e :=
  ⟨View.Sub.refl, he⟩

theorem inside (P : Patch d c e) (hx : d.has x) : (view c).has x :=
  (P.sub x hx).1

theorem lt (P : Patch d c e) : e < 1 := by price only [P.cap.2]

variable [BeamOK]

theorem ambient (P : Patch d c e) : d.bare.Sub lfView :=
  P.sub.trans (view_sub _)

theorem fine (P : Patch d c e) : z ≤ e := z_cap P.cap

theorem nn (P : Patch d c e) : 0 ≤ e := pos_z.le.trans P.fine

end Patch

/-! ## Granular envelope estimates

The low charge is a residual; store granular growth exponents
based at the size of the displacement, two exponents below the low.
-/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℋ (X 4 → F)} {h : ℋ (Charge → X 4 → F)}

structure Clip (d : View K (X 4)) (q : ℋ Charge) (e b : ℝ) (f : ℋ (X 4 → F)) : Prop where
  band : d.Band 0 e b f
  off : (d.restrict (fun x => ¬On q x)).Null f

theorem env_clips (hh : d.Env carrier e b h) (hq : Mem q) :
    Clip d q e b (h q) :=
  ⟨hh.band q hq, hh.support q hq⟩

theorem by_clips (hh : ∀ q : ℋ Charge, Mem q → Clip d q e b (h q)) :
    d.Env carrier e b h :=
  ⟨fun q hq => (hh q hq).band, fun q hq => (hh q hq).off⟩

namespace Clip

theorem zero : Clip (F := F) d q e b 0 := ⟨.zero, .zero⟩

theorem add (hf : Clip d q e b f) (hg : Clip d q e b g) : Clip d q e b (f+g) :=
  ⟨hf.band.add hg.band, hf.off.add hg.off⟩

theorem sub (hf : Clip d q e b f) (hg : Clip d q e b g) : Clip d q e b (f-g) :=
  ⟨hf.band.sub hg.band, hf.off.sub hg.off⟩

theorem grow (hf : Clip d q e b f) (h : b ≤ b') : Clip d q e b' f :=
  ⟨hf.band.grow h, hf.off⟩

theorem congr (hf : Clip d q e b f) (he : Ev (f = g)) : Clip d q e b g :=
  ⟨hf.band.congr he, hf.off.congr he⟩

theorem germ (hf : Clip d q e b f)
    (he : ∀ x : ℋ (X 4), d.has x → Ev (f =ᶠ[nhds x] g)) :
    Clip d q e b g :=
  ⟨hf.band.germ he, hf.off.germ (fun x hx => he x hx.1)⟩

theorem restrict (hf : Clip d q e b f) (hs : d'.Sub d) : Clip d' q e b f :=
  ⟨hf.band.restrict hs, hf.off.restrict fun x hx =>
    ⟨⟨(hs x hx.1).1, hx.2⟩, (hs x hx.1).2⟩⟩

theorem transport (hh : Clip d q e b (h q)) (he : Ev (r = q)) : Clip d r e b (h r) := by
  refine Clip.congr ⟨hh.band, hh.off.restrict ?_⟩ (by evt [he]; rw [he])
  intro x hx
  exact ⟨⟨hx.1, fun ho => hx.2 (On.congr ho (he.mono Eq.symm))⟩, .refl⟩

variable {ι : Type} [Fintype ι] {z' : ℋ (X 4 → ι → F)}

theorem pi (hz : ∀ i, Clip d q e b (fun x => z' x i)) : Clip d q e b z' :=
  ⟨.pi (fun i => (hz i).band), .pi (fun i => (hz i).off)⟩

end Clip
end

open Classical in
def lag (q : ℋ Charge) : ℝ :=
  if Ev (q = .lf) then 2 else 0

omit [Epoch] in
theorem lag_range (q : ℋ Charge) : 0 ≤ lag q ∧ lag q ≤ 2 := by
  unfold lag; split <;> constructor <;> price

def Gran (d : View K (X 4)) (e b : ℝ) (u : ℋ Entry) : Prop :=
  ∀ q : ℋ Charge, Mem q → Clip d q e (b + lag q) (u q)

namespace Gran

theorem zero : Gran d e b 0 := fun _ _ => .zero

theorem sub (hu : Gran d e b u) (hv : Gran d e b v) : Gran d e b (u - v) :=
  fun q h => (hu q h).sub (hv q h)

theorem grow (hu : Gran d e b u) (h : b ≤ b') : Gran d e b' u :=
  fun q hq => (hu q hq).grow (add_le_add_left h _)

theorem congr (hu : Gran d e b u) (he : Ev (u = v)) : Gran d e b v :=
  fun q hq => (hu q hq).congr (he.mono (fun h => congrFun h q))

theorem restrict (hu : Gran d e b u) (hs : d'.Sub d) : Gran d' e b u :=
  fun q hq => (hu q hq).restrict hs

theorem env (hu : Gran d e b u) : d.Env carrier e (b+2) u :=
  by_clips fun q hq => (hu q hq).grow (by price only [(lag_range q).2])

theorem of_env (hu : d.Env carrier e b u) : Gran d e b u :=
  fun q hq => (env_clips hu hq).grow (by price only [(lag_range q).1])

theorem nonzero_clip (hu : Gran d e b u) (hq : Mem q) (h : Ev (q ≠ .lf)) :
    Clip d q e b (u q) := by
  simpa only [lag, ite_eq_right (Ev.not_iff.mp h), add_zero] using hu q hq

theorem high (hu : Gran d e b u) : d.Env carrier e b u.high := by
  refine by_clips fun q hq => ?_
  by_cases h : Ev (q = .lf)
  · exact Clip.zero.congr (by evt [h]; rw [Entry.high, ite_eq_left h])
  · have he := Ev.not_iff.mpr h
    exact (hu.nonzero_clip hq he).congr (by evt [he]; rw [Entry.high, ite_eq_right he])

end Gran

-- From here on we work uniformly under BeamOK; not all helpers require it.

set_option linter.unusedSectionVars false
variable [BeamOK]

theorem carOK : d.CarrierOK carrier eps0 := BeamOK.carrier d

theorem low_mem : Mem .lf := (carOK (d := lfView)).low_mem

theorem Gran.low (hu : Gran d e b u) : d.Band 0 e (b+2) u.low :=
  hu.env.band _ low_mem

/-! ## Linear terms -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℋ (X 4 → F)} {g : ℋ Scalar}

theorem Diagonal.clip_smul (P : Patch d c e) (hg : Diagonal c b g)
    (hq : Mem q) (hf : Clip d q e b' f) :
    Clip d q e (b+b') (fun x => g q x • f x) := by
  let on := d.restrict (fun x => On q x)
  have hon : on.bare.Band 0 e b (g q) :=
    ((View.band_zero_bare (d := on) pos_z.le).mpr
      (fun x hx => hg.onSupport q x (P.inside hx.1) hx.2)).widen P.fine
  have hv := (hf.band.restrict (show on.Sub d from View.restrict_sub)).smul_left hon
  let off := d.restrict (fun x => ¬On q x)
  obtain ⟨s, t, h⟩ := hg.rough
  have he : off.bare.Band 0 (max s 0) t (g q) :=
    (View.band_zero_bare (le_max_right ..)).mpr fun x hx =>
      Pin.incCap (h q hq x (P.inside hx.1)) (le_max_left ..)
  have hn := hf.off.smul_left he.cap
  refine ⟨fun n x hx => ?_, hn⟩
  by_cases ho : On q x
  · exact hv n x ⟨hx, ho⟩
  · exact hn n _ x ⟨hx, ho⟩

theorem Diagonal.env_smul (P : Patch d c e) (hg : Diagonal c b g)
    {w : ℋ (Charge → X 4 → F)} (hw : d.Env carrier e b' w) :
    d.Env carrier e (b+b') (fun q x => g q x • w q x) :=
  by_clips fun _ hq => hg.clip_smul P hq (env_clips hw hq)

end

theorem Stencil.clip (P : Patch d c e) {s : ℋ (Entry → Scalar)} (hs : Stencil c b' @s)
    (hq : Mem q) (hu : Clip d q e b (u q)) : Clip d q e (b+b') (s u q) := by
  induction hs with
  | jet w i hb =>
    refine ⟨((hu.band.pds w).eval i).grow ?_, (hu.off.pds w).eval i⟩
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (max_le P.cap.2 (by price)) (Nat.cast_nonneg _)).trans hb)
  | zero => exact .zero
  | add _ _ h k => exact h.add k
  | diag _ hg he ih =>
    exact (hg.clip_smul P hq ih).grow (by price only [he])

theorem slow_clip (P : Patch d c e) (hq : Mem q) (hu : Clip d q e b (u q)) :
    Clip d q e (b+0.11) (slow u q) :=
  .pi fun i => (stencil_slow i).clip P hq hu

theorem drift_clip (P : Patch d c e) (hq : Mem q) (hu : Clip d q e b (u q)) :
    Clip d q e (b+1.1) (drift u q) :=
  .pi fun i => (stencil_drift i).clip P hq hu

theorem principal_clip (P : Patch d c e) (hq : Mem q) (hu : Clip d q e b (u q)) :
    Clip d q e (b+2) (principalPart u q) :=
  ((diagonal_char.map (-Complex.ofRealCLM)).clip_smul P hq hu).grow (by price)

variable {p : ℋ Port} {n : ℋ ℤ}

theorem leading_env (P : Patch d c e) (hu : Gran d e b u) :
    d.Env carrier e (b+2) (leading u) := by
  refine by_clips fun q hq => ?_
  rcases split_charge q with h | ⟨p, n, h⟩ | ⟨i, w, h⟩ <;>
    refine Clip.transport ?_ h <;> have hm := hq.congr h
  · exact env_clips (h := u) hu.env hm
  · have hj := hu.nonzero_clip hm (Ev.all (by simp))
    exact ((drift_clip P hm hj).grow (by price)).add (principal_clip P hm hj)
  · exact principal_clip P hm (hu.nonzero_clip hm (Ev.all (by simp)))

theorem trailing_harm (P : Patch d c e) (hu : Gran d e b u) (hq : Mem (.harm p n)) :
    Clip d (.harm p n) e (b+0.11) (trailing u (.harm p n)) :=
  slow_clip P hq (hu.nonzero_clip hq (Ev.all (by simp)))

theorem trailing_env (P : Patch d c e) (hu : Gran d e b u) :
    d.Env carrier e (b+1.1) (trailing u) := by
  refine by_clips fun q hq => ?_
  rcases split_charge q with h | ⟨p, n, h⟩ | ⟨i, w, h⟩ <;>
    refine Clip.transport ?_ h
  · exact .zero
  · exact (trailing_harm P hu (hq.congr h)).grow (by price)
  · have hm := hq.congr h
    have hj := hu.nonzero_clip hm (Ev.all (by simp))
    exact ((slow_clip P hm hj).grow (by price)).add (drift_clip P hm hj)

theorem linear_germ (hU : d.Env carrier e b U) (hV : d.Env carrier e b' V)
    (hq : Mem q) (hx : d.has x) :
    Ev (leading (U-V) q =ᶠ[nhds x] leading U q - leading V q) ∧
    Ev (trailing (U-V) q =ᶠ[nhds x] trailing U q - trailing V q) := by
  constructor <;>
    evt [(hU.band q hq).uc x hx 2 le_top, (hV.band q hq).uc x hx 2 le_top] with h k <;>
    filter_upwards [h.ev (by simp), k.ev (by simp)] with y hy ky
  · exact (linear_sub hy ky).1
  · exact (linear_sub hy ky).2

/-! ## Scaled slots -/

variable {f : ℋ LF} {D D' : ℋ CTenF} {L t : ℝ}

namespace Patch

theorem base_slot (P : Patch d c e) (ht : e ≤ t) :
    d.bare.Band 0 e 0 (scaledJet (defl t) baseInp) :=
  ((baseInp_band (defl_below (P.fine.trans ht))).restrict P.ambient).widen P.fine

theorem den_slot (P : Patch d c e) : d.bare.Band 0 e 0 denRecip :=
  ((View.band_zero_bare pos_z.le).mpr (fun _ hx =>
    diagonal_den.onSupport .lf _ (P.inside hx) (carOK.low _ hx))).widen P.fine

theorem displacement (P : Patch d c e) (ht : e ≤ t) (hD : d.Band 0 e b D) :
    d.Band 0 e b (scaledJet (defl t) (jetC D)) :=
  jetC_band hD P.nn (defl_below ht)

theorem displacement_sub (P : Patch d c e) (ht : e ≤ t)
    (hD' : d.bare.Cap e D') (hd : d.Band 0 e b (D-D')) :
    d.Band 0 e b (scaledJet (defl t) (jetC D) - scaledJet (defl t) (jetC D')) :=
  jetC_sub_band hD'.uc hd P.nn (defl_below ht)

theorem input_slot (P : Patch d c e) (ht : e ≤ t)
    (hf : d.Band 0 e b f) (hD : d.Band 0 e b D) :
    d.Band 0 e b (scaledJet (defl t) (jetF f D)) :=
  jetF_band hf hD P.nn (defl_below ht)

theorem input_sub (P : Patch d c e) (ht : e ≤ t) (f : ℋ LF)
    (hD' : d.bare.Cap e D') (hd : d.Band 0 e b (D-D')) :
    d.Band 0 e b (scaledJet (defl t) (jetF f D) - scaledJet (defl t) (jetF f D')) := by
  simp only [jetF, scaledJet_add, add_sub_add_left_eq_sub]
  exact P.displacement_sub ht hD' hd

theorem diff (P : Patch d c e) (hu : d.Env carrier e b u) (i : Fin 4) :
    d.Env carrier e (b+1) (carrier.diff i u) :=
  hu.diff carOK P.cap.1 P.lt.le i

theorem diff_sub (P : Patch d c e)
    (hu : d.bare.Env carrier e L u) (hv : d.bare.Env carrier e L v)
    (hd : d.Env carrier e b (u-v)) (i : Fin 4) :
    d.Env carrier e (b+1) (carrier.diff i u - carrier.diff i v) := by
  refine by_clips fun q hq => (env_clips (P.diff hd i) hq).germ fun x hx => ?_
  evt [(hu.band q hq).uc x hx 1 le_top, (hv.band q hq).uc x hx 1 le_top] with h k
  filter_upwards [h.ev (by simp), k.ev (by simp)] with y hy ky
  simp only [Pi.sub_apply, Carrier.diff]
  rw [show pd i (u q - v q) y = _ from pd_sub i hy.diff1 ky.diff1, smul_sub, add_sub_add_comm]

end Patch

section
variable [Cur]

abbrev highJet (u : Entry) : Charge → X 4 → Inp ℂ :=
  fun q => scaledJet (defl 1) (jetH u.high q)

abbrev sourceJet (u : Entry) : Entry :=
  carrier.pure (defl 1 ^ 2 • u.low)

theorem highJet_slot_zero (u : Entry) (q : Charge) (hu : u.high q = 0) :
    highJet u q = 0 := by
  have hd (i) : carrier.diff i u.high q = 0 := by
    funext x
    simp [Carrier.diff, hu, pd]
  have hk (i j) : carrier.diff i (carrier.diff j u.high) q = 0 := by
    funext x
    rw [Carrier.diff, hd]
    simp [pd]
  funext x i
  cases i <;> simp [highJet, scaledJet, jetH, Inp.scale, Inp.mk, hk, hd, hu]

end

namespace Patch

theorem jet_scaled {j : ℋ (Charge → X 4 → Inp ℂ)}
    (h : ∀ i, d.Env carrier e (b+i.weight) (fun q x => j q x i)) :
    d.Env carrier e b (fun q => scaledJet (defl 1) (j q)) :=
  .pi fun i => ((h i).smul (((defl_mag 1).pow i.weight).bd)).mono (by price)

theorem high_slot (P : Patch d c e) (hu : Gran d e b u) :
    d.Env carrier e b (highJet u) := by
  have hh := hu.high
  apply jet_scaled
  rintro (i|_|_|_)
  · exact (hh.apply i).mono (by price)
  · exact ((P.diff hh _).apply _).mono (by simp only [IdI.weight]; price)
  · exact ((P.diff (P.diff hh _) _).apply _).mono (by simp only [IdI.weight]; price)
  · exact .zero

theorem high_sub (P : Patch d c e)
    (hu : Gran d.bare e L u) (hv : Gran d.bare e L v) (hd : Gran d e b (u-v)) :
    d.Env carrier e b (highJet u - highJet v) := by
  have h : d.Env carrier e b (u.high - v.high) := hd.high.congr <| by
    evt []
    funext q
    by_cases h : q = .lf <;> simp [Entry.high, h]
  have hi := P.diff_sub hu.high hv.high h
  have hij := fun i => P.diff_sub (P.bare.diff hu.high i) (P.bare.diff hv.high i) (hi i)
  refine (jet_scaled (j := jetH u.high - jetH v.high) ?_).congr ?_
  · rintro (i|_|_|_)
    · exact (h.apply i).mono (by price)
    · exact ((hi _).apply _).mono (by simp only [IdI.weight]; price)
    · exact ((hij _ _).apply _).mono (by simp only [IdI.weight]; price)
    · exact .congr .zero (Ev.all (funext fun _ => funext fun _ => (sub_self _).symm))
  · exact Ev.all (funext fun _ => funext fun _ => funext fun _ => mul_sub ..)

end Patch

theorem shrink_source {Q : ℋ CTenF} (h : d.Band 0 e (b+2) Q) :
    d.Band 0 e b (defl 1 ^ 2 • Q) :=
  (h.const_smul (defl_sq 1).bd).grow (by price)

theorem Gran.source (hu : Gran d e b u) : d.Env carrier e b (sourceJet u) :=
  .pure carOK (shrink_source hu.low)

theorem pure_sub_env {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a g : ℋ (X 4 → F)} (h : d.Band 0 e b (a-g)) :
    d.Env carrier e b (carrier.pure a - carrier.pure g) := by
  refine (View.Env.pure carOK h).congr ?_
  evt []
  funext q
  simp only [Pi.sub_apply, Carrier.pure]
  split
  · rfl
  · exact (sub_self 0).symm

theorem source_sub (hu : Gran d e b (u-v)) :
    d.Env carrier e b (sourceJet u - sourceJet v) :=
  pure_sub_env ((shrink_source hu.low).congr (Ev.all (smul_sub ..)))

/-! ## Raw nonlinear operator -/

/-- Small-data regime in which to apply the raw contraction (-10 granular).
Used with bare weights; for differences the estimates also use weighted views. -/
structure RawFit (d : View K (X 4)) (e : ℝ) (f : ℋ LF) (D : ℋ CTenF)
    (u : ℋ Entry) : Prop where
  lf : d.Band 0 e (-1.001) f
  bg : d.Band 0 e (-1.001) D
  gran : Gran d e (-10) u

namespace RawFit

theorem input (P : Patch d c e) (h : RawFit d e f D u) :
    d.Band 0 e (-1.001) (scaledJet (defl 1) (jetF f D)) :=
  P.input_slot P.lt.le h.lf h.bg

theorem pre_env (P : Patch d c e) (h : RawFit d.bare e f D u)
    (hu : Gran d e b u) :
    d.Env carrier e (b+0.999) (pre f D u) :=
  ((View.errN_env carOK P.cap.1
    (.pure carOK (P.base_slot P.lt.le)) (.pure carOK P.den_slot) (by price)
    (.pure carOK (h.input P.bare)) ((P.bare.high_slot h.gran).mono (by price))
    (h.gran.source.mono (by price)) (P.high_slot hu) hu.source).smul (defl_up 1)).mono
      (by price)

theorem pre_sub (P : Patch d c e)
    (h : RawFit d.bare e f D u) (k : RawFit d.bare e f D' v)
    (hu : Gran d e b (u-v))
    (hd : d.Band 0 e (b+2.1) (D-D')) :
    d.Env carrier e (b+0.999) (pre f D u - pre f D' v) := by
  have hh := View.errN_sub_env (e := b - 1.001) carOK P.cap.1
    (.pure carOK (P.base_slot P.lt.le)) (.pure carOK P.den_slot) (by price) (by price)
    (.pure carOK (h.input P.bare)) (P.bare.high_slot h.gran) h.gran.source
    (.pure carOK (k.input P.bare)) (P.bare.high_slot k.gran) k.gran.source
    (pure_sub_env (P.input_sub P.lt.le f k.bg.cap hd))
    (P.high_sub h.gran k.gran hu) (source_sub hu)
    (by price) (by price)
  exact ((hh.smul (defl_up 1)).mono (by price)).congr (Ev.all (smul_sub ..))

/-- Double-weighted low source bootstrap. -/
theorem pre_low (P : Patch d c e) (h : RawFit d.bare e f D u)
    (hw : ∀ x : ℋ (X 4), d.has x → ∃ s, K.Lo s (d.w x))
    (hu : Gran d e b u)
    (hl : (d.weigh (d.w ^ 2)).Band 0 e (t+2) u.low)
    (ht : 2*b ≤ b') (ht' : t - 1.001 ≤ b') :
    (d.weigh (d.w ^ 2)).Band 0 e (b'+2) (pre f D u).low := by
  have hj : Ev (highJet u carrier.lf = 0) :=
    Ev.all (highJet_slot_zero u _ (ite_eq_left rfl))
  have hq := (shrink_source hl).congr
    (show Ev (defl 1 ^ 2 • u.low = sourceJet u carrier.lf) from
      Ev.all (Carrier.pure_lf ..).symm)
  have hh := View.errN_low carOK P.cap.1 hw (P.base_slot P.lt.le) P.den_slot
    (by price) (h.input P.bare) ((P.bare.high_slot h.gran).mono (by price))
    (h.gran.source.mono (by price)) (P.high_slot hu) hu.source
    (.congr .zero (hj.mono Eq.symm)) hq ht ht'
  exact (hh.const_smul (defl_up 1)).grow (by price)

theorem forcing_env (P : Patch d c e) (h : RawFit d.bare e f D u)
    (hu : Gran d e b u) :
    d.Env carrier e (b+1.1) (forcing f D u) :=
  ((trailing_env P hu).add ((h.pre_env P hu).mono (by price))).neg

end RawFit

/-! ## Rational identity

Work at the level of value bounds; thus also cover approximate
equations. All denominator estimates apply on our small perturbation
balls. We only need the `Mag` scale of the denominator for transferring
between polynomial and rational equations, not exact inversion on
arrays.
-/

variable {H Q : ℋ CTenF}

theorem bd_scaled {a : ℝ} {s : ℋ ℂ} (hs : K.Mag a s)
    {r t : ℋ (Ten ℂ)} (he : Ev (s • r = t)) :
    K.Bd b r ↔ K.g.Dom t (K.val ^ (a+b)) := by
  rw [← Scale.bd_iff_dom]
  constructor
  · exact fun h => (hs.bd.smul h).congr he
  · intro h
    refine ((hs.lo.inv.smul h).mono (by price)).congr ?_
    evt [he, hs.lo.ne_zero] with he hn
    rw [← he, inv_smul_smul₀ hn]

theorem inp_value (hd : CanF d e f D) (hx : d.has x) :
    Ev (beamInput f D x = baseInp x + jetF f D x) := by
  evt [hd.input hx] with h
  rw [h.eq_of_nhds]
  exact add_assoc ..

theorem post_bd_iff (hd : CanF d e f D) (hi : CanF d e f (D+H))
    (hx : d.has x) :
    K.Bd b ((L0 H + Q + post (defl t) f D H Q) x) ↔
    K.Bd b ((beamF f (D+H) - beamF f D + Q) x) := by
  have hH : Ev (CAt 2 H x) := by
    evt [hi.inc.uc x hx 2 le_top, hd.inc.uc x hx 2 le_top] with h k
    simpa using! h.sub k
  have he := inp_value hd hx
  have he' : Ev (beamInput f (D+H) x = baseInp x + jetF f D x + jetC H x) := by
    evt [inp_value hi hx, hd.inc.uc x hx 2 le_top, hH] with h k l
    rw [h]
    simp only [jetF, Pi.add_apply, jetC_add k l, add_assoc]
  have hi0 := bgInverse x
  have hm := baseInp_den x
  have hden := (hd.den x hx).congr (he.mono (congrArg Inp.den))
  have hden' := (hi.den x hx).congr (he'.mono (congrArg Inp.den))
  refine (bd_scaled (defl_sq t) ?_).trans ((Scale.scaled_dom_iff
    (s := defl t) (q := defl t ^ 2 • Q x) hi0.1 hi0.2 hm hden hden').trans
      (bd_scaled (defl_sq t) ?_).symm)
  · evt [linear_jet hH, (defl_sq t).lo.ne_zero] with h hn
    simp only [Pi.add_apply, post, Pi.smul_apply, smul_add, smul_inv_smul₀ hn, h]
    rfl
  · evt [he, he']
    simp only [beamF, Pi.add_apply, Pi.sub_apply, smul_add, he, he']

/-! ## Realization of the nonlinear term -/

theorem realize_high (P : Patch d c e) (hu : Gran d e b u) (hx : d.has x) :
    Ev (carrier.realize (highJet u) x = scaledJet (defl 1) (jetC u.wave) x) := by
  have hi : Ev (∀ i, carrier.realize (carrier.diff i u.high) =ᶠ[nhds x] pd i u.wave) :=
    Filter.eventually_all.mpr fun i => hu.high.realize_diff carOK i hx
  have hij : Ev (∀ i j,
      carrier.realize (carrier.diff i (carrier.diff j u.high)) =ᶠ[nhds x]
        pd i (carrier.realize (carrier.diff j u.high))) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (P.diff hu.high j).realize_diff carOK i hx
  evt [hi, hij]
  funext k
  rw [Carrier.realize_apply]
  change carrier.realize (defl 1 ^ k.weight • (fun q y => jetH u.high q y k)) x =
    defl 1 ^ k.weight • jetC u.wave x k
  rw [Carrier.realize_smul, Pi.smul_apply]
  congr 1
  cases k with
  | g i => exact (Carrier.realize_apply _ u.high x i).symm
  | p i m =>
    exact (Carrier.realize_apply _ (carrier.diff i u.high) x m).symm.trans
      (congrFun (hi i).eq_of_nhds m)
  | q i j m =>
    exact (Carrier.realize_apply _ (carrier.diff i (carrier.diff j u.high)) x m).symm.trans
      (congrFun ((hij i j).eq_of_nhds.trans (pd_congr i (hi j))) m)
  | data i => exact congrFun (Carrier.realize_zero (E := ℂ) carrier) x

theorem RawFit.realize_pre (P : Patch d c e) (h : RawFit d.bare e f D u)
    (hx : d.has x) :
    K.Negl (carrier.realize (pre f D u) x - post (defl 1) f D u.wave u.low x) := by
  have ok : d.CarrierOK carrier eps0 := carOK
  have h0 : (-10:ℝ) ≤ 0 := by price
  have hz := View.realize_errN ok P.cap.1 P.lt.le
    (.pure carOK (P.base_slot P.lt.le)) (.pure carOK P.den_slot)
    (.pure carOK ((h.input P.bare).grow (by price))) ((P.bare.high_slot h.gran).mono h0)
    (h.gran.source.mono h0)
  intro b
  refine (((defl_up 1).smul ((hz.bd (b-2)).bare_val x hx)).mono (by price)).congr ?_
  evt [ok.realize_pure (scaledJet (defl 1) baseInp), ok.realize_pure denRecip,
    ok.realize_pure (scaledJet (defl 1) (jetF f D)), realize_high P.bare h.gran hx,
    ok.realize_pure (defl 1 ^ 2 • u.low)] with hj hr hf hu hq
  rw [hj, hr, hf, hu]
  simp only [sourceJet, hq, pre, Carrier.realize_smul, smul_sub]
  rfl

section
variable [Cur]

/-- Residual for one Picard step. -/
def gap (f : LF) (D : CTenF) (u U : Entry) : Entry :=
  leading U - forcing f D u

/-- Physical residual including the low source. -/
def physical (f : LF) (D : CTenF) (u : Entry) : CTenF :=
  beamF f (D+u.wave) - beamF f D + u.low

end

namespace RawFit

theorem realize_gap (P : Patch d c e) (h : RawFit d.bare e f D u)
    (hx : d.has x) :
    K.Negl (carrier.realize (gap f D u u) x -
      (L0 u.wave + u.low + post (defl 1) f D u.wave u.low) x) := by
  have hu : Ev (∀ q ∈ carrier.charges, CAt 2 (u q) x) :=
    Ev.forall_imp.mpr fun q hq => (h.gran.env.band q hq).uc x hx 2 le_top
  have ok : d.CarrierOK carrier eps0 := carOK
  have hp : Ev (∀ q ∈ carrier.charges, CAt 2 (carrier.phase q) x) :=
    Ev.forall_imp.mpr fun q hq => ok.phase q hq x hx 2 le_top
  refine (h.realize_pre P hx).congr ?_
  evt [hu, hp, ok.low_mem, ok.phase_lf] with hu hp hm hl
  rw [gap, forcing, sub_neg_eq_add, ← add_assoc, Carrier.realize_add, Pi.add_apply,
    linear_realize hu hp hm hl]
  exact (add_sub_add_left_eq_sub ..).symm

theorem can_lo (P : Patch d c e) (h : RawFit d.bare e f D u) :
    CanF d.bare 1 f D :=
  ⟨P.cap.1.trans P.lt.le, le_rfl, P.ambient, rfl,
   (h.lf.widen P.lt.le).grow (by price), (h.bg.widen P.lt.le).grow (by price)⟩

theorem can_hi (P : Patch d c e) (h : RawFit d.bare e f D u) :
    CanF d.bare 1 f (D+u.wave) :=
  { h.can_lo P with
    inc := (h.can_lo P).inc.add
      ((h.gran.high.realize carOK P.lt.le).grow (by price only)) }

theorem physical_cap (P : Patch d c e) (h : RawFit d.bare e f D u) :
    d.bare.Cap 1 (physical f D u) :=
  ((h.can_hi P).band.sub (h.can_lo P).band).cap.add (h.gran.low.widen P.lt.le).cap

theorem physical_bd_iff (P : Patch d c e) (h : RawFit d.bare e f D u) :
    d.bare.Bd b (physical f D u) ↔ d.bare.Bd b (carrier.realize (gap f D u u)) := by
  rw [View.bd_bare, View.bd_bare]
  unfold physical
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [← post_bd_iff (t := 1) (h.can_lo P) (h.can_hi P) hx]
  have hz := h.realize_gap P hx b
  exact ⟨fun h => (hz.add h).congr (Ev.all (sub_add_cancel ..)),
         fun h => (h.sub hz).congr (Ev.all (sub_sub_cancel ..))⟩

/-- Use carrier recovery to test an amplitude equation in
terms of just physical values (on a regular patch). -/
theorem physical_bd_env (P : Patch d c e) (hr : d.bare.Reg e)
    (h : RawFit d.bare e f D u) :
    d.bare.Bd b (physical f D u) ↔ d.bare.Env carrier e b (gap f D u u) := by
  rw [h.physical_bd_iff P]
  exact ⟨((leading_env P.bare h.gran).sub
      ((h.forcing_env P.bare h.gran).mono (by price))).recover carOK hr P.lt,
    fun hz => (hz.realize carOK P.lt.le).bd⟩

theorem physical_null (P : Patch d c e) (hr : d.bare.Reg e)
    (h : RawFit d.bare e f D u) :
    d.bare.Null (physical f D u) ↔ d.bare.EnvNull carrier (gap f D u u) := by
  constructor
  · intro hz q hq
    exact (View.null_iff_band 0 e).mpr fun b =>
      ((h.physical_bd_env P hr).mp (hz.bd b)).band q hq
  · intro hz
    exact (hr.mono P.lt.le).null (h.physical_cap P) fun _ =>
      (h.physical_bd_env P hr).mpr hz.env

end RawFit

/-! ## Leading inverse and existence of raw updates -/

def Mild (d : View K (X 4)) (e : ℝ) (u : ℋ Entry) :=
  ∃ b, d.Env carrier e b u

namespace Mild

theorem here (hu : d.Env carrier e b u) : Mild d e u := ⟨_, hu⟩

theorem add (hu : Mild d e u) (hv : Mild d e v) : Mild d e (u+v) :=
  hu.elim fun _ h => hv.elim fun _ k =>
    here ((h.mono (le_max_left ..)).add (k.mono (le_max_right ..)))

theorem sub (hu : Mild d e u) (hv : Mild d e v) : Mild d e (u-v) :=
  hu.elim fun _ h => hv.elim fun _ k =>
    here ((h.mono (le_max_left ..)).sub (k.mono (le_max_right ..)))

theorem leading_mild (P : Patch d c e) (hu : Mild d e u) : Mild d e (leading u) :=
  hu.elim fun _ h => here (leading_env P (.of_env h))

end Mild

section

variable {s : ℋ Feed} {F : ℋ Entry}

theorem forced_env (he : BeamCap e) (hF : (view c).Env carrier e b F) :
    (view c).Env carrier e (-1+b) (dmul c.forced F) :=
  diagonal_forced.env_smul (.full _ he) hF

theorem leadingSolve_mild (he : BeamCap e) (hs : Fed c.inputs e t s)
    (hF : (view c).Env carrier e b F) :
    Mild (view c) e (c.leadingSolve s F) :=
  .add (.here (diagonal_direct.env_smul (.full _ he) hF))
    (.add (.here (evolve_env (z_cap he) (forced_env he hF)))
      (.here (incoming_env (z_cap he) hs)))

theorem leading_harm_congr [Cur] {u v : Entry} {p : Port} {n : ℤ}
    (he : u (.harm p n) = v (.harm p n)) :
    leading u (.harm p n) = leading v (.harm p n) := by
  funext x; simp only [leading, Pi.add_apply, drift, principalPart, dmul, he]

theorem direct_harm [Cur] (F : Entry) (p : Port) (n : ℤ) :
    dmul direct F (.harm p n) = 0 := by
  funext x; exact zero_smul ..

theorem leadingSolve_harm (he : BeamCap e) (hs : Fed c.inputs e t s)
    (hF : (view c).Env carrier e b F)
    (hx : (view c).has x) (ho : On (.harm p n) x) :
    Ev (leading (c.leadingSolve s F) (.harm p n) x = F (.harm p n) x) := by
  have hp := ((charge hx).harmonic.mp ho).1
  have hz := z_cap he
  have hf := forced_env he hF
  have hu := ((evolve_env hz hf).band _ ho.mem).uc x hx 2 le_top
  have hv := ((incoming_env hz hs).band _ ho.mem).uc x hx 2 le_top
  evt [hp, hu, hv, leading_advect hx ho hu, leading_advect hx ho hv,
    evolve_advect hz hf hx ho, incoming_advect hz hs hx ho,
    (intensity_mag hx hp ho.mem).lo.ne_zero] with hp hu hv lu lv eu ev hn
  rw [leading_harm_congr (show c.leadingSolve s F (.harm p n) =
       (c.primitive (dmul c.forced F) + c.liftIn s) (.harm p n) from by
          rw [leadingSolve, Pi.add_apply, direct_harm, zero_add]),
    (linear_add hu hv).1, lu, lv, eu, ev]
  rw [smul_zero, add_zero, dmul, forced, ite_eq_left hp, smul_inv_smul₀ hn]

theorem leadingSolve_on (he : BeamCap e) (hs : Fed c.inputs e t s)
    (hF : (view c).Env carrier e b F) (hx : (view c).has x) (ho : On q x) :
    Ev (leading (c.leadingSolve s F) q x = F q x) := by
  rcases split_charge q with h | ⟨p, n, h⟩ | ⟨i, w, h⟩
  · evt [h]
    simp [h, leading, leadingSolve, primitive_write, lift_write, writeOut, dmul, direct]
  · evt [h, leadingSolve_harm he hs hF hx (ho.congr h)]
    rwa [h]
  · have hj := ho.congr h
    evt [h, direct_exact hx hj, (gap_char hx hj).ne_zero] with h hd hn
    simp only [h, leading, principalPart, dmul, leadingSolve, primitive_write,
      lift_write, Pi.add_apply, writeOut, Pi.zero_apply, add_zero, hd.eq_of_nhds]
    rw [Complex.ofReal_inv, neg_smul, neg_smul, smul_neg, neg_neg, smul_inv_smul₀]
    exact_mod_cast hn

theorem leadingSolve_takes (s : ℋ Feed) (F : ℋ Entry) :
    Takes c (c.leadingSolve s F) s := by
  intro p n Y hj hl
  refine .congr .zero ?_
  evt [hj.primitive, hj.lift hl, hj.grab] with hp hv hg
  have hd := launch_linear c p n Y
  rw [leadingSolve, hd.map_add, hd.map_add, hp, hv, hg, direct_harm, Pi.zero_apply,
    Matrix.mulVec_zero, zero_add, zero_add, sub_self]

theorem leadingSolve_eq (he : BeamCap e) (hs : Fed c.inputs e t s)
    (hF : (view c).Env carrier e b F) :
    (view c).EnvNull carrier (leading (c.leadingSolve s F) - F) := by
  obtain ⟨k, hk⟩ :=
    ((leadingSolve_mild he hs hF).leading_mild (.full c he)).sub (.here hF)
  intro q hq
  refine ((view_reg c).mono (a_z.trans (z_cap he))).null ((hk.band q hq).cap) fun b' =>
    (View.bd_bare (d := view c)).mpr fun x hx => ?_
  by_cases ho : On q x
  · refine Scale.Bd.zero.congr ?_
    evt [leadingSolve_on he hs hF hx ho] with h
    rw [Pi.sub_apply, Pi.sub_apply, h, sub_self]
  · exact env_off hk hq hx ho b'

theorem RawFit.update_ok (he : BeamCap e) (hs : Fed c.inputs e t s)
    (h : RawFit (view c) e f D u) :
    Mild (view c) e (c.update s f D u) ∧
    Takes c (c.update s f D u) s ∧
    (view c).EnvNull carrier (gap f D u (c.update s f D u)) := by
  have hF := h.forcing_env (.full c he) h.gran
  exact ⟨leadingSolve_mild he hs hF, leadingSolve_takes s (forcing f D u), leadingSolve_eq he hs hF⟩

end

/-! ## Reweighting -/

/-- Weight bounded below by K^(-t), at every point. -/
def Paid (d : View K (X 4)) (t : ℝ) : Prop :=
  ∀ x : ℋ (X 4), d.has x → K.Lo (-t) (d.w x)

namespace Paid

variable {F : Type} [NormedAddCommGroup F] {g : ℋ (X 4 → F)}

theorem bd (h : Paid d t) (hg : d.bare.Bd b g) :
    d.Bd (b+t) g := by
  intro x hx
  have hlo := (h x hx).mul (K.pow_mag (b+t)).lo
  rw [show -t+(b+t) = b by ring] at hlo
  refine (hg.bare_val x hx).dom.trans (hlo.dom.trans ?_)
  exact Gauge.Dom.of_le (Ev.all (by simp))

variable [NormedSpace ℝ F]

theorem low (h : Paid d t) {m} (hg : d.bare.Low m b g) :
    d.Low m (b+t) g :=
  .intro hg.uc (fun w hw => h.bd (hg.jet w hw))

theorem band (h : Paid d t) {m} (hg : d.bare.Band m e b g) :
    d.Band m e (b+t) g :=
  fun n => (h.low (hg n)).grow (by price)

theorem vanish (h : Paid d t) (hg : d.bare.Null g) : d.Null g :=
  fun m b => (h.low (hg m (b-t))).grow (by price)

theorem clip (h : Paid d t) (hg : Clip d.bare q e b g) : Clip d q e (b+t) g :=
  ⟨h.band hg.band, Paid.vanish (fun x hx => h x hx.1) hg.off⟩

theorem env (h : Paid d t) (hu : d.bare.Env carrier e b u) :
    d.Env carrier e (b+t) u :=
  by_clips fun _ hq => h.clip (env_clips hu hq)

theorem vanish_env (h : Paid d t) (hu : d.bare.EnvNull carrier u) :
    d.EnvNull carrier u :=
  fun q hq => h.vanish (hu q hq)

theorem gran (h : Paid d t) (hu : Gran d.bare e b u) : Gran d e (b+t) u :=
  fun q hq => (h.clip (hu q hq)).grow (by price)

end Paid

/-- Exponential weight on a patch. -/
def withGain (d : View K (X 4)) (c : ℋ Cell) : View K (X 4) :=
  d.weigh (viewGain c).w

namespace Patch

theorem weighted (P : Patch d c e) : Patch (withGain d c) c e := ⟨P.sub, P.cap⟩

theorem paid (P : Patch d c e) : Paid (withGain d c) (duration c) :=
  fun _ hx => viewGain_lo (P.inside hx)

theorem under (P : Patch d c e) : d.bare.Sub (withGain d c) :=
  fun x hx => ⟨hx, (view_sub_gain c x (P.inside hx)).2⟩

end Patch

/-! ## Raw contraction on subregions -/

/-- Regular comparison region. A raw step can use those rays
for which the necessary backwards segment stays in it. -/
structure Region (d : View K (X 4)) (c : ℋ Cell) (e : ℝ) : Prop extends Patch d c e where
  reg : (withGain d c).Reg e
  stable {x y : ℋ (X 4)} : d.has x → Ev (x = y) → d.has y

/-- Backward completeness for the relevant harmonics.
The second option permits an exception where the comparison
is already known to vanish. -/
structure Within (d : View K (X 4)) (c : ℋ Cell) (u : ℋ Entry) : Prop where
  back {p : ℋ Port} {n : ℋ ℤ} {t : ℋ ℝ} {y : ℋ (X 3)} :
    Passage c p t y → d.has (c.spot p t y) →
    On (.harm p n) (c.spot p t y) →
      (∀ {s : ℋ ℝ}, Shorter c t s → d.has (c.spot p s y)) ∨
      K.Negl (u (.harm p n) (c.spot p t y))

theorem Within.full : Within (view c) c u where
  back h _ _ := .inl fun hs => (h.shorter hs).at_view

/-- Growth of traces at starting spots within the region.
A value condition; launch uses the reference label normalization. -/
def Initial (d : View K (X 4)) (c : ℋ Cell) (b : ℝ) (u : ℋ Entry) : Prop :=
  ∀ {p : ℋ Port} {n : ℋ ℤ} {Y : ℋ (X 3)},
    Launch c p n Y → Loaded c p → d.has (c.spot p c.lo (c.home p Y)) →
    K.Bd b (c.launch p n Y u)

theorem Initial.grow (h : Initial d c b u) (hb : b ≤ b') : Initial d c b' u :=
  fun hl hm hx => (h hl hm hx).mono hb

/-! ### Unallowed charges -/

theorem helm_bd (hp : Ev (c.Has p)) (hx : (view c).has x) :
    K.Bd z (helm (c.tube p) ((c.tube p).back x)) := by
  have hi := (view_inside hx hp).here
  have hd := delivery hp
  have hg := hd.gen_sym hi (by price only [a_z, pos_z]) le_rfl (hd.clear.sound hi) .red
  exact .of_dom (hg.clm dye).val

theorem advect_dead (P : Patch d c e) (hp : Ev (c.Has p)) (hx : d.has x)
    {g : ℋ CTenF} (hg : d.bare.Null g) :
    K.Negl (advect (c.tube p) g x) := by
  have hv := P.inside hx
  have hd := view_inside hv hp
  have hb : K.Negl (g x) := fun b => (hg.bd b).bare_val x hx
  refine Scale.Negl.sub ?_ (negl_mv (helm_bd hp hv) hb)
  intro b
  have hj := map_emb (delivery hp) le_rfl hd.here
  have hin := hj.pull (move_sym (hg.bare_sym x hx z (b-z)) (hd.eq.mono Eq.symm))
  exact (hin.kpd 0).kval.mono (by price)

theorem tinyZ : 0 < z ∧ z ≤ 0.0001 := by
  have : Ladder := inferInstance
  constructor <;> price

theorem HereBd.of_smul {s : ℋ ℂ} {v : ℋ (Ten ℂ)}
    (hs : K.Lo t s) (h : HereBd c x b (s • v)) : HereBd c x (b-t) v := by
  refine ((hs.inv.dom.smul h).congr ?_).congr_right ?_
  · evt [hs.ne_zero] with hn
    exact inv_smul_smul₀ hn v
  · evt []; rw [sub_eq_add_neg, kpow_add]; ring

/-! ### Inverting in the weighted estimate -/

theorem initial_here (R : Region d c e) (hu : Mild d.bare e u)
    (h : Initial d c b u) {s : ℋ ℝ} {y : ℋ (X 3)} (hp : Passage c p s y)
    (hx0 : d.has (c.spot p c.lo y)) (ho : On (.harm p n) (c.spot p s y)) :
    HereBd c (c.spot p c.lo y) (b + duration c + 2*z)
      (u (.harm p n) (c.spot p c.lo y)) := by
  by_cases hl : Loaded c p
  · obtain ⟨Y, hj, he⟩ := hp.via_launch ho
    have he' := he.mono (fun h => congrArg (c.spot p c.lo) h)
    have hb := hj.bound (h hj hl (R.stable hx0 he'))
    exact .of_bd hp.start.at_view ((hb.mono (by price)).congr (by evt [he]; rw [he]))
  obtain ⟨_, hu⟩ := hu
  exact .of_negl hp.start.at_view <| off_at d hu ho.mem hx0 fun hc =>
    not_woke hp.port hl (Ev.all le_rfl) (hp.start.on_iff.mp hc).2.2

theorem advect_here (R : Region d c e) (hu : Mild d.bare e u)
    (hx : d.has x) (hp : Ev (c.Has p)) (hq : Mem (.harm p n))
    (hb : HereBd c x (b+0.999) (leading u (.harm p n) x)) :
    HereBd c x (b-0.001) (advect (c.tube p) (u (.harm p n)) x) := by
  obtain ⟨_, hu⟩ := hu
  have hv := R.inside hx
  by_cases ho : On (.harm p n) x
  · have he := leading_advect hv ho ((hu.band _ hq).uc x hx 2 le_top)
    exact (HereBd.of_smul (intensity_mag hv hp hq).lo
      (hb.congr he)).inc (by price)
  · let d' := d.restrict (fun y => ¬On (.harm p n) y)
    have P' : Patch d' c e := ⟨(show d'.Sub d from View.restrict_sub).bare.trans R.sub, R.cap⟩
    exact .of_negl hv (advect_dead P' hp ⟨hx, ho⟩ (hu.support _ hq))

/-- Critical starting growth allowed to improve from exponent b. -/
def allowance (c : ℋ Cell) (b : ℝ) : ℝ := b - duration c - 0.01

theorem harm_here (R : Region d c e) (hu : Mild d.bare e u)
    (hb : (withGain d c).Bd (b+0.999) (leading u (.harm p n)))
    (hw : Within d c u)
    (hi : Initial d c (allowance c b) u)
    (hx : d.has x) (ho : On (.harm p n) x) :
    HereBd c x (b-z) (u (.harm p n) x) := by
  obtain ⟨s, y, hp, _, he⟩ := through (R.inside hx) ho
  have hv := R.stable hx he
  have hot := ho.move he
  rcases hw.back hp hv hot with h | h
  case inr =>
    exact .of_negl (R.inside hx) (h.congr (by evt [he]; rw [he]))
  have hs := h (Ev.all Set.left_mem_uIcc)
  have hg := hp.gain (b := b-0.001) (g := u (.harm p n))
    (fun r hr => by
      have hz := h hr
      exact ⟨hu.elim (fun _ h => (h.band _ ho.mem).uc _ hz 1 le_top),
        advect_here R hu hz hp.port ho.mem (hb _ hz)⟩)
    ((initial_here R hu hi hp hs hot).inc (by dsimp only [allowance]; price only [tinyZ.2]))
  refine ((hg.inc (d := b-z) (by price only [tinyZ.2])).congr ?_).congr_right ?_ <;>
    evt [he] <;> rw [he]

theorem invert_leading (R : Region d c e) (hu : Mild d.bare e u)
    (hb : ∀ q : ℋ Charge, Mem q → (withGain d c).Bd (b+1.1) (leading u q))
    (hh : ∀ {p : ℋ Port} {n : ℋ ℤ}, Mem (.harm p n) →
      (withGain d c).Bd (b+0.999) (leading u (.harm p n)))
    (hw : Within d c u)
    (hi : Initial d c (allowance c b) u) :
    Gran (withGain d c) e (b-z) u := by
  intro q hq
  obtain ⟨_, hv⟩ := hu
  have hk := R.paid.env hv
  refine ⟨R.reg.renew_bd (hk.band q hq).cap ?_, hk.support q hq⟩
  intro x hx
  by_cases ho : On q x
  · rcases split_charge q with hl | ⟨p, n, ha⟩ | ⟨i, w, ha⟩
    · have ht : b+1.1 ≤ b-z + lag q := by
        rw [lag, ite_eq_left hl]; price only [tinyZ.2]
      refine ((hb .lf low_mem).mono ht x hx).congr ?_
      evt [hl]; rw [hl]; rfl
    · have hm := ho.congr ha
      have hg := harm_here R (.here hv) (hh hm.mem) hw hi hx hm
      refine (hg.inc (by price only [(lag_range q).1])).congr ?_
      evt [ha]; rw [ha]
    · have hm := ho.congr ha
      have hl := gap_char (R.inside hx) hm
      have hs : K.Lo 2 (fun [Cur] => (-↑(characteristic (.mixed i w) x) : ℂ)) :=
        .neg (.of_norm (hl.norm.congr (Ev.all (Complex.norm_real _).symm)))
      have hg := HereBd.of_smul (v := u (.mixed i w) x) hs (hb _ hm.mem x hx)
      refine (hg.inc (by price only [(lag_range q).1, tinyZ.2])).congr ?_
      evt [ha]; rw [ha]
  · exact HereBd.of_negl (R.inside hx) (off_at d hv hq hx ho)

/-- Raw contraction step. Old fields obey uniform RawFit.
New fields are only assumed mild, with the two equations possibly
approximate. This one estimate gives convergence, exactness of the
saturated limit and quantitative stability.
-/
theorem contract_raw (R : Region d c e)
    (hu : RawFit d.bare e f D u) (hv : RawFit d.bare e f D' v)
    (hU : Mild d.bare e U) (hV : Mild d.bare e V)
    (hw : Within d c (U-V))
    (hi : Initial d c (allowance c b) (U-V))
    (ru : (withGain d c).Env carrier e b (gap f D u U))
    (rv : (withGain d c).Env carrier e b (gap f D' v V))
    (hd : Gran (withGain d c) e b (u-v))
    (hD : (withGain d c).Band 0 e (b+2.1) (D-D')) :
    Gran (withGain d c) e (b-z) (U-V) := by
  have nonlin := hu.pre_sub R.weighted hv hd hD
  have aux {q : ℋ Charge} (hq : Mem q) {r : ℝ} (hr : b+0.999 ≤ r)
      (lin : (withGain d c).Band 0 e r (trailing (u-v) q)) :
      (withGain d c).Bd r (leading (U-V) q) := by
    obtain ⟨_, hU⟩ := hU
    obtain ⟨_, hV⟩ := hV
    intro x hx
    -- Leading = gap − (trailing + nonlinear)
    refine ((((ru.sub rv).band q hq).grow (by price only [hr])).sub
      (lin.add ((nonlin.band q hq).grow hr)) |>.bd x hx).congr ?_
    evt [(linear_germ hU hV hq hx).1, (linear_germ hu.gran.env hv.gran.env hq hx).2] with h k
    rw [h.eq_of_nhds, k.eq_of_nhds]
    simp only [gap, forcing, sub_neg_eq_add, Pi.add_apply, Pi.sub_apply]
    rw [add_sub_add_comm, add_sub_add_comm (trailing u q x), add_sub_cancel_right]
  -- Sharper price on harmonic charges lets us close even with the transport inverse.
  exact invert_leading R (hU.sub hV)
    (fun _ hq => aux hq (by price) ((trailing_env R.weighted hd).band _ hq))
    (fun hq => aux hq le_rfl ((trailing_harm R.weighted hd hq).band.grow (by price))) hw hi

theorem late (b t : ℝ) : ∀ᶠ n : ℕ in atTop, b - n*z ≤ t :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((b-t)/z))).mono
    fun _ h => sub_le_comm.mpr ((div_le_iff₀ pos_z).mp h)

/-- Iterative exponent improvement to a threshold. -/
theorem bootstrap (P : ℝ → Prop) (mono : ∀ {r s}, P r → r ≤ s → P s)
    (start : P b)
    (step : ∀ {r}, t ≤ r → P r → P (r-z)) : P t := by
  refine arch_back P pos_z b (fun _ => mono start) fun r hr h => ?_
  simpa only [add_sub_cancel_right] using step (hr.trans (le_add_of_nonneg_right pos_z.le)) h

/-- Stability given physical equations with bounded residual. -/
theorem stable_raw (R : Region d c e)
    (hu : RawFit d.bare e f D u) (hv : RawFit d.bare e f D' v)
    (hw : Within d c (u-v))
    (hi : Initial d c b (u-v))
    (ru : d.bare.Bd b (physical f D u)) (rv : d.bare.Bd b (physical f D' v))
    (hD : d.bare.Band 0 e b (D-D')) :
    Gran (withGain d c) e (b + duration c + 0.01) (u-v) := by
  refine bootstrap (fun r => Gran (withGain d c) e r (u-v))
    Gran.grow (R.paid.gran (hu.gran.sub hv.gran)) ?_
  intro r hr hd
  exact contract_raw R hu hv (.here hu.gran.env) (.here hv.gran.env)
    hw (hi.grow (by dsimp only [allowance]; price only [hr]))
    ((R.paid.env ((hu.physical_bd_env R.toPatch R.reg.bare).mp ru)).mono (by price only [hr]))
    ((R.paid.env ((hv.physical_bd_env R.toPatch R.reg.bare).mp rv)).mono (by price only [hr]))
    hd ((R.paid.band hD).grow (by price only [hr]))

theorem null_of_gran (h : ∀ t, Gran d e t u) : d.EnvNull carrier u :=
  fun q hq => (View.null_iff_band 0 e).mpr fun b =>
    ((h (b-2)).env.mono (by price)).band q hq

theorem unique_raw (R : Region d c e)
    (hu : RawFit d.bare e f D u) (hv : RawFit d.bare e f D' v)
    (hw : Within d c (u-v))
    (hi : ∀ b, Initial d c b (u-v))
    (ru : d.bare.Null (physical f D u)) (rv : d.bare.Null (physical f D' v))
    (hD : d.bare.Null (D-D')) :
    d.bare.EnvNull carrier (u-v) := by
  refine null_of_gran (e := e) fun t => ?_
  exact ((stable_raw R hu hv hw (hi (t-duration c-0.01)) (ru.bd _) (rv.bd _)
    hD.band).restrict R.under).grow (by price)

/-! ## Exact fixed residuals -/

theorem paidSq (c : ℋ Cell) : Paid (viewGainSq c) (2 * duration c) := by
  intro x hx
  exact ((viewGain_lo (c := c) hx).pow 2).mono (by price)

theorem RawFit.quadratic (he : BeamCap e)
    (h : RawFit (view c) e f D u)
    (hz : (view c).EnvNull carrier (gap f D u u))
    (hu : Gran (viewGain c) e b u) :
    (viewGainSq c).Band 0 e (2*b + 2 + z) u.low := by
  refine bootstrap (fun t => (viewGainSq c).Band 0 e t u.low)
    View.Band.grow ((paidSq c).band h.gran.low) ?_
  intro t ht hl
  have P : Patch (viewGain c) c e := (Patch.full c he).weighted
  have hn : (viewGainSq c).Band 0 e (t-z-2+2) (pre f D u).low :=
    h.pre_low P (fun x hx => ⟨_, viewGain_lo hx⟩) hu
      (t := t-2) (hl.grow (by price)) (by price only [ht]) (by price only [tinyZ.2])
  have hg := (paidSq c).vanish (hz _ low_mem)
  refine (hg.band.sub (hn.grow (by price))).congr ?_
  evt []
  simp [gap, forcing, leading, trailing, Entry.low]

theorem gap_congr (P : Patch d c e) (hU : Mild d e U) (hV : Mild d e V)
    (h : d.EnvNull carrier (U-V)) (hv : d.EnvNull carrier (gap f D u V)) :
    d.EnvNull carrier (gap f D u U) := by
  intro q hq
  have hl : d.Null (leading (U-V) q) :=
    (View.null_iff_band 0 e).mpr fun b =>
      ((leading_env P (b := b-2) (.of_env h.env)).mono (by price)).band q hq
  obtain ⟨_, hU⟩ := hU
  obtain ⟨_, hV⟩ := hV
  have hk := hl.germ fun x hx => (linear_germ hU hV hq hx).1
  refine (hk.add (hv q hq)).congr ?_
  evt []
  funext x
  simp only [gap, Pi.sub_apply]
  exact sub_add_sub_cancel ..

theorem physical_zero (f : ℋ LF) (D : ℋ CTenF) : d.Null (physical f D 0) := by
  refine .congr .zero ?_
  evt []
  have he : Entry.high 0 = 0 := by funext q; simp [Entry.high]
  simp [physical, Entry.wave, he, Entry.low]
  rfl

/-! ## Initial data -/

namespace Takes
variable {s s' : ℋ Feed}

theorem sub (h : Takes c u s) (k : Takes c v s') : Takes c (u-v) (s-s') := by
  intro p n Y hj hl
  refine ((h hj hl).sub (k hj hl)).congr ?_
  evt []
  rw [(launch_linear ..).map_sub]
  exact sub_sub_sub_comm ..

theorem zero : Takes c 0 0 := by
  intro p n Y hj hl
  refine .congr .zero ?_
  evt []
  rw [(launch_linear ..).map_zero]
  exact (sub_self _).symm

theorem initial (h : Takes c u s)
    (hv : ∀ {p : ℋ Port} {n : ℋ ℤ} {Y : ℋ (X 3)},
      Launch c p n Y → Loaded c p → d.has (c.spot p c.lo (c.home p Y)) →
        K.Bd b (s (c.slot p) n Y)) :
    Initial d c b u :=
  fun hj hl hx => ((h hj hl b).add (hv hj hl hx)).congr (Ev.all (sub_add_cancel ..))

theorem initial_eq (h : Takes c u s) (k : Takes c v s') (he : FedEq c.inputs s s') :
    Initial d c b (u-v) :=
  initial (h.sub k) fun _ hl _ => he _ hl _ _ b

theorem initial_fed (h : Takes c u s) (hs : Fed c.inputs e b s) :
    Initial d c (-b) u :=
  h.initial fun {_ n Y} _ hl _ => ((hs _ hl).rapid n).band.bd.all_val Y

theorem congr (h : Takes c v s) (hu : (view c).EnvNull carrier (u-v)) :
    Takes c u s := by
  intro p n Y hj hl
  have hn : K.Negl (c.launch p n Y (u-v)) :=
    (has_inCut hj.port).grab_negl (fun _ r =>
      View.Bd.bare_val (d := view c) ((hu _ hj.mem).bd r) _ hj.start.at_view)
  refine (hn.add (h hj hl)).congr ?_
  evt []
  rw [(launch_linear ..).map_sub, sub_add_sub_cancel]

end Takes

/-! ## Low driver

The elliptic correction and driver step work also on thick subregions.
The driver stored in a stage is in residual units like the low source,
but allowing a slightly larger exponent because its update from the low
source has a term with no gain.
-/

/-- Reach exponent for low operations. -/
def reach := Ep.e / 2

theorem reach_min : 1.1*z ≤ reach := by
  have : Ladder := inferInstance
  dsimp only [reach]
  price

theorem a_reach : a ≤ reach := by
  price only [a_z, pos_z, reach_min]

structure Room (d : View K (X 4)) (c : ℋ Cell) (e : ℝ) : Prop extends Patch d c e where
  thick {x y : ℋ (X 4)} : d.has x → K.Bd (-reach) (y-x) →
    d.has y ∧ K.g.Dom (d.w y) (d.w x)

structure Drive (d : View K (X 4)) (e b : ℝ) (δ g : ℋ CTenF) : Prop where
  delta : d.Band 0 e (b - 0.1) δ
  main : d.Band 0 e b g

section
variable [Cur]

def driverResid (c : Cell) (f : LF) (δ g : CTenF) :=
  beamF f (c.correction g) - beamF f 0 + (c.leftover g - δ)

theorem correct_sub (c : Cell) (g g' : CTenF) :
    c.correction (g-g') = c.correction g - c.correction g' :=
  map_sub (c.elPi .W) ..

theorem filtered_sub (c : Cell) (g g' : CTenF) :
    c.filtered (g-g') = c.filtered g - c.filtered g' :=
  map_sub (c.elPi .S) ..

theorem leftover_sub (c : Cell) (g g' : CTenF) :
    c.leftover (g-g') = c.leftover g - c.leftover g' := by
  unfold leftover; rw [filtered_sub, sub_sub_sub_comm]

end

variable {δ δ' g g' : ℋ CTenF}

namespace Room

theorem bare (P : Room d c e) : Room d.bare c e :=
  ⟨P.toPatch.bare, fun hx h => ⟨(P.thick hx h).1, .refl⟩⟩

theorem weighted (P : Room d c e) : Room (withGain d c) c e :=
  ⟨P.toPatch.weighted, fun hx h =>
    ⟨(P.thick hx h).1, (by_ball (h.mono (neg_le_neg a_reach))).dom _⟩⟩

private theorem el (P : Room d c e) : WeakView reach c d :=
  ⟨by price only [reach_min, pos_z], le_rfl, fun hx => P.inside hx, fun hx h => P.thick hx h⟩

theorem full (c : ℋ Cell) (he : BeamCap e) : Room (view c) c e :=
  ⟨.full c he, fun hx h => ⟨view_ball hx (h.mono (neg_le_neg a_reach)), .refl⟩⟩

theorem sq (c : ℋ Cell) (he : BeamCap e) : Room (viewGainSq c) c e :=
  ⟨⟨(Patch.full c he).sub, he⟩, fun hx h =>
    ⟨((full c he).thick hx h).1, ((by_ball (h.mono (neg_le_neg a_reach))).dom _).pow _⟩⟩

theorem enough (P : Room d c e) : reach ≤ e := by
  have : Ladder := inferInstance
  dsimp only [reach]
  price only [P.cap.1]

theorem reg (P : Room d c e) : d.Reg e :=
  (reg_of_ball d reach (fun _ _ hx h => P.thick hx h)).mono P.enough

theorem correct (P : Room d c e) (hg : d.Band 0 e b g) :
    d.Band 0 e b (c.correction g) := by
  have : Ladder := inferInstance
  exact (P.el.weak.pi_gain P.enough hg).grow (by price only)

theorem left (P : Room d c e) (hg : d.Band 0 e b g) :
    d.Band 0 e (b + z) (c.leftover g) :=
  (hg.grow (by price only [pos_z])).sub
    ((P.el.weak.pi_band .S P.enough hg).grow (by price only [pos_z]))

theorem defect_band (P : Room d c e) (hg : d.Band 0 e b g) :
    d.Band 0 e (b-z) (c.defect g) := by
  have : Ladder := inferInstance
  exact (P.el.defect P.enough hg).grow (by price only)

theorem defect_sub (P : Room d c e)
    (hg : d.bare.Band 0 e t g) (hg' : d.bare.Band 0 e t g')
    (hd : d.Band 0 e b (g-g')) :
    d.Band 0 e (b-z) (c.defect g - c.defect g') := by
  refine (P.defect_band hd).germ fun x hx => ?_
  evt [(P.bare.correct hg).uc x hx 2 le_top, (P.bare.correct hg').uc x hx 2 le_top] with h k
  filter_upwards [h.ev (by simp), k.ev (by simp)] with y hy ky
  rw [defect, correct_sub, filtered_sub, Pi.sub_apply, L0_sub hy ky, Pi.sub_apply,
    sub_sub_sub_comm]
  rfl

theorem small (P : Room d c e) : e ≤ 0.06 := by price only [P.cap.2]

end Room

namespace Drive

theorem grow (h : Drive d e b δ g) (hb : b ≤ b') : Drive d e b' δ g :=
  ⟨h.delta.grow (by price only [hb]), h.main.grow hb⟩

theorem corr_slot (P : Room d c e) (h : Drive d e b δ g) :
    d.Band 0 e b (scaledJet (defl 0.06) (jetC (c.correction g))) :=
  P.displacement P.small (P.correct h.main)

theorem source_slot (P : Room d c e) (h : Drive d e b δ g) :
    d.Band 0 e b (defl 0.06 ^ 2 • (c.leftover g - δ)) :=
  (((P.left h.main).sub
    (h.delta.grow (by price only [pos_z]))).const_smul
      (defl_sq 0.06).bd).grow (by price only [tinyZ.2])

theorem update_band (P : Room d c e) (hf : d.bare.Band 0 e (-1.001) f)
    (h : Drive d.bare e (-1.001) δ g) (hb : Drive d e b δ g) :
    d.Band 0 e (b-z) (c.updateLow f δ g) :=
  ((hb.delta.grow (by price only [tinyZ.2])).sub (P.defect_band hb.main)).sub <|
    ((View.err_band (P.base_slot P.small) P.den_slot (by price)
      (P.bare.input_slot P.small hf .zero)
      (h.corr_slot P.bare) (h.source_slot P.bare)
      (hb.corr_slot P) (hb.source_slot P)).const_smul (defl_up 0.06)).grow
        (by price only [tinyZ.2])

/-- Contraction step for low driver. -/
theorem update_sub (P : Room d c e) (hf : d.bare.Band 0 e (-1.001) f)
    (h : Drive d.bare e (-1.001) δ g) (k : Drive d.bare e (-1.001) δ' g')
    (hb : Drive d e b (δ-δ') (g-g')) :
    d.Band 0 e (b-z) (c.updateLow f δ g - c.updateLow f δ' g') := by
  have hc := P.displacement_sub P.small (P.bare.correct k.main).cap
    ((P.correct hb.main).congr (Ev.all (correct_sub ..)))
  have hs : d.Band 0 e b
      (defl 0.06 ^ 2 • (c.leftover g - δ) - defl 0.06 ^ 2 • (c.leftover g' - δ')) :=
    (hb.source_slot P).congr (by evt []; rw [leftover_sub, sub_sub_sub_comm, smul_sub])
  have hf0 := P.bare.input_slot P.small hf .zero
  have hn := View.err_sub_band (v := b)
    (P.base_slot P.small) P.den_slot le_rfl (by price)
    hf0 (h.corr_slot P.bare) (h.source_slot P.bare)
    hf0 (k.corr_slot P.bare) (k.source_slot P.bare)
    null_refl.band hc hs le_rfl le_rfl
  have hd := P.defect_sub h.main k.main hb.main
  refine (((hb.delta.grow (by price only [tinyZ.2])).sub hd).sub
    ((hn.const_smul (defl_up 0.06)).grow (by price only [tinyZ.2]))).congr ?_
  evt []
  funext x
  simp only [Pi.sub_apply]
  rw [smul_sub, sub_sub_sub_comm (δ x), sub_sub_sub_comm]
  rfl

/-- Physical driver equation iff exact low update. -/
theorem residual (P : Room d c e) (hf : d.bare.Band 0 e (-1.001) f)
    (h : Drive d.bare e (-1.001) δ g) :
    d.bare.Null (driverResid c f δ g) ↔ d.bare.Null (g - c.updateLow f δ g) := by
  have hc : CanF d.bare e f 0 :=
    ⟨P.cap.1, P.lt.le, P.ambient, rfl, hf.grow (by price), .zero⟩
  have hd : CanF d.bare e f (c.correction g) :=
    { hc with inc := (P.bare.correct h.main).grow (by price) }
  have hk := (P.bare.left h.main).cap.sub h.delta.cap
  have capResid := (hd.band.cap.sub hc.band.cap).add hk
  have capGap := h.main.cap.sub (h.update_band P.bare hf h).cap
  have he (b : ℝ) :
      d.bare.Bd b (g - c.updateLow f δ g) ↔ d.bare.Bd b (c.driverResid f δ g) := by
    rw [View.bd_bare, View.bd_bare]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    have eq : Ev (g - c.updateLow f δ g =
        L0 (c.correction g) + (c.leftover g - δ) +
        post (defl 0.06) f 0 (c.correction g) (c.leftover g - δ)) := by
      evt []
      unfold updateLow defect leftover
      abel
    have iff := post_bd_iff (t := 0.06) (H := c.correction g)
      (Q := c.leftover g - δ) (b := b) hc (by simpa only [zero_add]) hx
    simp only [zero_add] at iff
    exact Iff.trans
      ⟨fun hh => hh.congr (eq.mono fun h => congrFun h x),
       fun hh => hh.congr (eq.mono fun h => (congrFun h x).symm)⟩ iff
  exact ⟨fun hh => P.bare.reg.null capGap (fun b => (he b).mpr (hh.bd b)),
    fun hh => P.bare.reg.null capResid (fun b => (he b).mp (hh.bd b))⟩

end Drive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
