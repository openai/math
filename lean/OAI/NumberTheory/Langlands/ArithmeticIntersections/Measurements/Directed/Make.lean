module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Conditions
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Ticket
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Crew.Product

/-!
# Deck extraction and kernel imply simultaneous calibrated prices

First issue kernel on generic decks, forcing opposition. Obtain a system
of decks, issue kernel at each sample with a shared ledger, and pass the
comparison laws to the prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

open Pricing _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp

variable {I : Type}

section

variable {C : Ac.{0}} [Tensor C] {k : Kit C}
  {X Y : C}

private theorem band (h : k.good X) (c : ℝ≥0) :
    ∃ a, (Dress.leaf X c).Band k a := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, max 0 s, le_max_left .., k.fits_mono hs (le_max_right ..), le_rfl⟩

variable [QLinear C] {H : Type} [Zero H] {t : Timer I}
  {g : Gap H} {r : Ledger I H} {b : Deck I C H} {p : Price C H}

private theorem heated (hp : Issued r t g k b p) (hb : b.Law t k)
    (hx : k.good X) (hy : k.good Y) (c d : ℝ≥0) (f : Mor X Y) :
    p.score.Heated 1 c d f (b.obs.base.law (.leaf X c) (.leaf Y d) f) where
  capped := by
    have h := hb.observation.base
    obtain ⟨_, hu⟩ := k.exists_pays f
    obtain ⟨_, ha⟩ := band hx c
    obtain ⟨_, hb'⟩ := band hy d
    exact ⟨h.finite (A := .leaf X c) (B := .leaf Y d) hx hy f, _, h.ceiling ha hb' hu⟩
  cost h := by simpa using hp.pair hx hy h c d f

end

variable {R : Arith} [SlopeTensor R] [Coherent R] [BandAPI R]

structure DuelsReady (W : Set R.Place) [∀ v : W, v.val.Central] : Prop where
  gen {I : Type} {t : Timer I} {o : Observation I (R.boundCat W)} :
    o.Law t (genKit W) → (∀ j, o.read j = genScroll W) → HasDuels t (genKit W) o
  loc (v : W) {I : Type} {t : Timer I} {o : Observation I v.val.L} :
    o.Law t (localKit v.val) → (∀ j, ∃ e, o.read j = locScroll v.val e) →
    HasDuels t (localKit v.val) o

variable {W : Set R.Place} [∀ v : W, v.val.Central] {N : Type} [KernelAPI]

theorem forceOpp (hd : DuelsReady W) : OppAPI W where
  opposed := by
    intro _ _ _ t g b law wire read
    obtain ⟨_, _, h⟩ := KernelAPI.issue t g
    obtain ⟨_, hp⟩ := h law wire (hd.gen law.observation read)
    exact fun cone => hp.opposed cone

theorem makePrices [BatchAPI] [Tensor.WidthAPI] [Nontrivial N]
    (hd : DuelsReady W) (he : DeckReady W N) :
    ∃ p : System W N, p.Core 1 ∧ p.Calibration 1 := by
  obtain ⟨I, p, t, g, h⟩ := he (forceOpp hd)

  -- Shared ledger.
  obtain ⟨r, hr, issue⟩ := KernelAPI.issue t g
  obtain ⟨pg, hg⟩ := issue h.gen h.gen_wire (hd.gen h.gen.observation h.gen_read)
  choose pl hl using (fun v w => issue (h.loc v w) (h.loc_wire v w)
    (hd.loc v (h.loc v w).observation (h.loc_read v w)))
  let C : Crew p :=
    ⟨t, h.law, r, hr, pg, pl, ⟨hg.cert, hg.scoreLaw⟩, fun v w => ⟨(hl v w).cert, (hl v w).scoreLaw⟩⟩

  -- Core with comparisons.
  refine ⟨C.system, C.core hg.cheap ?_, ?_⟩
  · intro a x y
    have e := hg.cone_width (h.gen_cone a) (Set.mem_univ x.re) (Set.mem_univ y.re) x.im y.im
    rw [Real.norm_eq_abs, sq_abs] at e
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, ← sq, ← sq]
    convert e using 2
    ext
    simp [Apt.site]

  -- Two-port calibration on arithmetic arrows.
  constructor
  · intro X Y hx hy c d f
    have a := heated hg h.gen ((genKit_good _).mpr hx) ((genKit_good _).mpr hy) c d f
    rw [h.gen_base] at a
    exact a
  · intro v w X Y hx hy c d f
    have a := heated (hl v w) (h.loc v w) ((localKit_good _ _).mpr hx)
      ((localKit_good _ _).mpr hy) c d f
    rw [h.loc_base] at a
    exact a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
