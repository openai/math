module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift.Site
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Incident tape estimates

The ribbon structure (edge band and Lorenz defect) provides
exactly the component gains needed by the through-panel calculation.
We transport these gains into panel coordinates as `Light.Incident`,
still in the tape coframe. We also estimate the force contribution
`flex_signal` here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Dominance

open Ep (K)
open Warp Sheaf Set Filter Topology
open scoped Accelerate
open Opt.Frame (b)
open Ribbon Ledger
open Kit (Lens)
open ER

variable [Epoch]

@[expose] public def strand [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) : Ten ℝ :=
  (R.fields l).p (read R p l x)

/-- Incident tape matrices before the coframe transformation. -/
@[expose] public def pattern [Cur] (q : Bill) (R : Region) (p : Panel) (l : Lens) :
    Mode → Y → Mat 4
  | .side, z => taper R p l z.1 • unpack (strand R p l z.1)
  | .tone, z => (clip q p z.1 * taper R p l z.1) • unpack ((R.fields l).h (pitch R p l z))

variable {q : Bill} {R : Region} {p : ℋ Panel} {l : ℋ Lens} {x : ℋ (X 4)}

local notation "𝒯" => (tapeTest R l)
local notation "𝓈" => (Case.s (Region.roster R l))
local notation "ξ" => (read R p l)
local notation "τ" => (read R p l x 3)

namespace Aperture
variable (h : Aperture q R p l x)
include h

lemma d100 : Ev (0 < (𝓈).dt τ) ∧ K.g.Dom ((𝓈).dt τ) (p.d x ^ 100) := by
  have gd : GoodSpan K 𝓈 R.reed.R := h.test.good
  obtain ⟨hp, hd⟩ := gd.d_m (t := τ) (by dominance only [h.dp, h.depths])
  exact ⟨hp, hd.trans (by dominance only [h.dp, h.depths, Span.ev_d_pos 𝓈 τ])⟩

lemma test_taper : K.g.Dom ((𝒯).taper (ξ x 0)) 1 := by
  have ht : Ev (0 ≤ (𝒯).taper (ξ x 0) ∧ (𝒯).taper (ξ x 0) ≤ 1) := by
    evt [h.test.taper_mag, h.test.ℓ_pos] with ht hp
    exact ⟨(pow_nonneg hp.le _).trans (ht _).1, (ht _).2⟩
  dominance only [Ev.and_iff.mp ht]

lemma fee_test :
    K.g.Dom (R.reed.R ^ (10^30 : ℝ)) (q.book.loss .sharp 20) := by
  dominance only [h.tape, h.sep, q.jump 0 20]

/-! ## Edge and band gains -/

lemma pRad : K.g.Dom ((𝒯).pRad (ξ x))
    (q.book.loss .sharp 20 * stock p x .side) := by
  change K.g.Dom ((𝓈).dt τ ^ (1.6 : ℝ) * (𝓈).ℓ * ((𝒯).taper (ξ x 0))^2 *
    R.reed.R ^ (10^30 : ℝ)) (_ * (p.d x ^ 60 * p.ℓ * p.d x ^ 40))
  dominance only [h.d100, h.waist_eq, h.dp, h.test_taper, h.fee_test]

lemma band_fee (k : IdS) :
    K.g.Dom (((𝓈).W R.reed.R (ξ x))⁻¹ ^ band k)
      (q.book.loss .sharp 621 * b p x ^ band k) := by
  unfold band
  split
  · dominance only [q.book.paid .sharp 621]
  split <;> dominance only [h.W_lower, q.step 620 621, q.book.paid .sharp 621]

lemma edge_feed (k : IdS) :
    q.book.Ink 34 622 (fun z => (R.fields l).p z k) (ξ x) (addr R p l x)
      (stock p x .side * b p x ^ band k) := by
  have hs : K.g.Sym ⊤ (fun z => (R.fields l).p z k) (ξ x) ((𝓈).edge R.reed.R (ξ x))
      ((1 * (𝒯).pRad (ξ x) / (𝓈).W R.reed.R (ξ x) ^ band k) * (𝓈).rc (ξ x) ^ 0) :=
    (h.fields.p k _ h.test_in 0).curryRight (right_only _)
  refine feed hs (fun j => (h.edge_fee j).trans ((h.tape.trans ?_).mul_right _)) ?_
  · exact q.book.growth .sharp (by decide)
  · dominance only [h.pRad, h.band_fee k, q.step 20 622, q.step 621 622, q.book.paid .sharp 622]

lemma strand_slot (k : IdS) :
    q.book.Ink 34 623 (fun z => strand R p l z k) x (note p x)
      (stock p x .side * b p x ^ band k) :=
  (h.edge_feed k).comp h.address

lemma strand_raw :
    q.book.Ink 34 623 (strand R p l) x (note p x) (stock p x .side) := by
  refine Ink.pi fun i => (h.strand_slot i).mono ?_
  unfold band
  split
  · dominance only
  split <;> dominance only [h.b_small x]

lemma ang_floor (m : Mode) :
    K.g.Dom (Sheaf.span p x m) (Sheaf.ang p x m) := by
  have hs : Ev (0 < Sheaf.span p x m) ∧ K.g.Dom (Sheaf.span p x m) 1 := by
    cases m
    · exact ⟨h.b_pos x, h.b_small x⟩
    · exact ⟨h.ell, h.ell_small⟩
  unfold Sheaf.ang
  dominance only [hs, h.dp]

lemma side_slot (θ : ℋ ℝ) (i j : Fin 4) :
    q.book.Ink 34 900 (fun z => pattern q R p l .side z i j) (x, θ) (clef p x)
      (stock p x .side * b p x ^ band s(i, j)) :=
  lift_note θ (((h.taper_note.smul (h.strand_slot _)).tick (by decide)).mono (by dominance only))

lemma incident_side (θ : ℋ ℝ) :
    Light.Incident q.book (x, θ) (clef p x) (pattern q R p l .side)
      (stock p x .side) (Sheaf.ang p x .side) (Sheaf.weight p x .side) := by
  have low : K.g.Dom (b p x) (Sheaf.ang p x .side) := h.ang_floor .side
  have off (i j) (e : ¬ (i = 0 ∧ j = 0)) :
      q.book.Ink 34 900 (fun z => pattern q R p l .side z i j) (x, θ) (clef p x)
        (stock p x .side * Sheaf.ang p x .side) := by
    refine (h.side_slot θ i j).mono ?_
    unfold band
    split
    · rename_i he; exact False.elim (e (by simpa using he))
    split <;> dominance only [low, h.b_small x]
  constructor
  · have lift := lift_note θ ((h.taper_note.smul h.strand_raw).tick
      (show _ ≤ 900 by decide))
    exact Ink.pi fun i => Ink.pi fun j => (lift.apply s(i, j)).mono (by dominance only)
  · exact off
  · intro i j e; exact off i j (by omega)
  · refine (h.side_slot θ 3 3).mono ?_
    rw [show band s(3, 3) = 2 by decide]
    dominance only [low]
  · exact (off 1 1 (by decide)).add (off 2 2 (by decide))

/-! ## Carrier and polarization

The carrier has rapid `rh` decay even at the cost of extra
polarization powers (encoded by `d` = 1 for n-screen and
trace, `d` = 2 for nn). Feed it through `Tint`, taking
`d` = 0 for general components. -/

lemma carrier_rad (d : ℕ) :
    K.g.Dom ((𝒯).hRad (1.5 + d) (ξ x))
      (q.book.loss .sharp 20 * (stock p x .tone * p.ℓ ^ d)) := by
  change K.g.Dom ((𝓈).dt τ * (𝓈).ℓ ^ (1.5 + d : ℝ) * (𝒯).taper (ξ x 0) *
    R.reed.R ^ (10^30 : ℝ)) (_ * ((_ ^ 60 * (p.ℓ * Real.sqrt p.ℓ) * _ ^ 40) * _))
  dominance only [h.d100, h.waist_eq, h.dp, h.test_taper, h.fee_test, h.ell]

lemma color {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Y → E)} {a : ℝ} (hh : (𝒯).H R.reed.p (fun _ => f)
      (fun x => 1 * (𝒯).hRad a x)) (d : ℕ) (eq : a = 1.5 + d) :
    Tint q R p l x f (q.book.loss .sharp 20 * (stock p x .tone * p.ℓ ^ d)) := by
  subst a
  intro θ j
  have hs : K.g.Sym ⊤ f (ξ x, θ) (Test.ang ((𝓈).core R.reed.R))
      (1 * (𝒯).hRad (1.5+d) (ξ x) * ((𝓈).rc (ξ x) * (𝓈).rh (ξ x))^j) :=
    (hh _ h.test_in θ j).curryRight (right_only _)
  refine (hs.cost ?_).mono ?_
  · rintro (i|_)
    · exact h.core_fee i
    · exact q.book.paid .sharp 0
  · dominance only [h.rc, h.carrier_rad d]

lemma all_color : Tint q R p l x (R.fields l).h
    (q.book.loss .sharp 20 * (stock p x .tone * p.ℓ ^ 0)) :=
  h.color h.fields.h 0 (by norm_num)

lemma colored {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Y → E)}
    {d : ℕ}
    (t : Tint q R p l x f (q.book.loss .sharp 20 * (stock p x .tone * p.ℓ ^ d)))
    (θ : ℋ ℝ) :
    q.book.Ink 34 630
      (fun z => (clip q p z.1 * taper R p l z.1) • f (pitch R p l z))
      (x, θ) (clef p x) (stock p x .tone * Sheaf.ang p x .tone ^ d) := by
  simp only [mul_smul]
  refine (((h.clipped θ (fun e => (lift_note θ h.taper_note).smul (h.pitched t e θ))).pay
    (s' := stock p x .tone * Sheaf.ang p x .tone ^ d) ?_).tick (by decide))
  change K.g.Dom _ (q.book.loss .sharp 628 * _)
  have low : K.g.Dom p.ℓ (Sheaf.ang p x .tone) := h.ang_floor .tone
  dominance only [low.pow d, q.book.growth .sharp (show 20 ≤ 628 by decide)]

lemma pattern_tone (θ : ℋ ℝ) :
    q.book.Ink 34 630 (pattern q R p l .tone) (x, θ) (clef p x) (stock p x .tone) := by
  refine Ink.pi fun i => Ink.pi fun j => ?_
  exact ((h.colored h.all_color θ).apply s(i, j)).mono (by dominance only)

lemma incident_tone (θ : ℋ ℝ) :
    Light.Incident q.book (x, θ) (clef p x) (pattern q R p l .tone)
      (stock p x .tone) (Sheaf.ang p x .tone) (Sheaf.weight p x .tone) := by
  have hd (i) : q.book.Ink 34 630
      (fun z => (clip q p z.1 * taper R p l z.1) *
        defect ((R.fields l).h (pitch R p l z)) i)
      (x, θ) (clef p x) (stock p x .tone * Sheaf.ang p x .tone) :=
    ((h.colored (h.color h.fields.defect_h 1 (by norm_num)) θ).apply i).mono (by dominance only)
  have row (i) (ne : i ≠ 0) :
      q.book.Ink 34 900 (fun z => pattern q R p l .tone z 3 i)
        (x, θ) (clef p x) (stock p x .tone * Sheaf.ang p x .tone) := by
    have := hd i
    simp only [defect, ite_eq_right ne] at this
    exact this.tick (by decide)
  have all := (h.pattern_tone θ).tick (show 630 ≤ 900 by decide)
  constructor
  · exact all
  · intro i j _
    exact ((all.apply i).apply j).mono (by change K.g.Dom _ (_ * 1); dominance only)
  · rintro i j (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
    · exact row j hj
    · refine (row i hi).congr (.all (.of_forall fun z => ?_))
      simp only [pattern, Pi.smul_apply, unpack]
      rw [Sym2.eq_swap]
  · exact (h.colored (h.color h.fields.nn_h 2 (by norm_num)) θ).tick (by decide)
  · refine ((((Ink.fixed 2).mul (hd 0)).mono ?_).tick (by decide)).congr ?_
    · dominance only
    · refine .all (.of_forall fun z => ?_)
      simp only [defect, ↓reduceIte, pattern, Pi.smul_apply, unpack, smul_eq_mul]
      ring

public lemma incident (m : Mode) (θ : ℋ ℝ) :
    Light.Incident q.book (x, θ) (clef p x) (pattern q R p l m)
      (stock p x m) (Sheaf.ang p x m) (Sheaf.weight p x m) := by
  cases m
  · exact h.incident_side θ
  · exact h.incident_tone θ

end Aperture

/-- What was left off the pitched tone; actually negligible. -/
@[expose] public def remnant [Cur] (q : Bill) (R : Region) (p : Panel) (l : Lens)
    (x : X 4) : Mat 4 :=
  (1 - clip q p x) • taper R p l x • unpack ((R.fields l).h (phys R p l x))

namespace Aperture
variable (h : Aperture q R p l x)
include h

public lemma remnant_ink (e : ℝ) :
    q.book.Ink 34 628 (remnant q R p l) x (note p x) (K.val ^ e) := by
  unfold remnant
  refine h.rest (i := 627) (fun outer => Ink.pi (fun i => Ink.pi fun j => ?_))
  refine (h.taper_note.smul
    ((h.spilled h.all_color outer e).apply s(i, j))).mono ?_
  have gr : K.g.Dom (q.book.loss .sharp 20) (loss R) :=
    (q.book.growth .sharp (show 20 ≤ 990 by decide)).trans h.rates
  change K.g.Dom (1 * (q.book.loss .sharp 20 *
    (p.d x ^ 60 * (p.ℓ * Real.sqrt p.ℓ) * p.d x ^ 40 * p.ℓ ^ 0) * K.val ^ e)) _
  dominance only [gr, h.dp, h.ell, h.ell_small, h.residue, h.loss_ge]

/-! ## Force: first the edge itself

The key estimate is for the bare edge in a transverse derivative:
controlled even at exact prices, because the tape estimate on force
is. This saves us a soft fee which otherwise might swamp the
integration budget later.
-/

open Ep (shutter)

variable {c : ℋ ℝ} (hc : K.g.Dom (1 : ℋ ℝ) c)
  (hi : Ev (close R p l x) → K.g.Dom shutter⁻¹ c)
include hc hi

lemma phase_edge_pd (i) :
    K.g.Dom (pd i (R.fields l).p (ξ x)) (p.d x ^ 100 * c) := by
  by_cases near : Ev (close R p l x)
  · have force := h.tape_at.tape.force
    rw [← test_eq] at force
    have bd : K.g.Dom _ ((𝓈).d τ ^ 100 / (𝓈).r) := force.first _ h.test_in i
    have er : Ev ((𝓈).r = shutter) := Ev.all (by cases R <;> intros <;> rfl)
    exact bd.trans (by dominance only [h.depths, hi near, er])
  have far : Ev ((𝓈).ℓ ^ (0.995 : ℝ) ≤ ‖xx (ξ x)‖ ∨ shutter ^ 20 ≤ |τ|) := by
    evt [Ev.not_iff.mpr near, h.focus, h.waist_eq] with nn hf eq
    rw [← eq]; by_contra! hc
    exact nn ⟨hf, hc⟩
  have mild := h.tape_at.tape.mild (x := ξ x)
  rw [← test_eq] at mild
  have bd : K.g.Dom _ ((𝓈).d τ ^ 100 * (𝓈).B ^ (-0.1 : ℝ)) := mild h.test_in far i
  exact bd.trans (by dominance only [h.depths, h.sep, hc])

/-- Only one potentially expensive derivative for force. -/
lemma strand_pd (i) :
    K.g.Dom (pd (screen i) (strand R p l) x) (p.d x ^ 100 * c) := by
  have uc : UCAt ⊤ (R.fields l).p (ξ x) :=
    UCAt.pi fun j => (h.edge_feed j).uc
  have eq : Ev (pd (screen i) (strand R p l) x =
      ∑ j, Axes.coord j (pd (screen i) ξ x) • pd j (R.fields l).p (ξ x)) := by
    evt [uc.diff le_top, h.stripes.raw.uc.diff le_top] with hu hf
    exact (pd_comp (screen i) hu hf :)
  refine Gauge.Dom.congr ?_ (eq.mono fun e => e.symm)
  exact .sum _ (fun j _ => (((h.stripes.first i).clm (Axes.coord j)).smul
    (h.phase_edge_pd hc hi j)).trans (by dominance only))

end Aperture

/-! ## Force at exact prices -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℋ ℝ}

lemma flex_phase {f : ℋ (Y → E)} {s a : ℋ ℝ} {i : ℕ}
    (hf : q.book.Ink 34 i f (x, p.Ω*x 0) (clef p x) a)
    (hv : K.g.Dom (q.book.loss .sharp i * a) s)
    (cost : ∀ j, K.g.Dom (q.book.loss .sharp (i+1) * (a * note p x (screen j)))
      (s * (c / Real.sqrt p.ℓ))) :
    Flex p x c (fun z => f (z, p.Ω*z 0)) s := by
  refine flex ((hf.uc.lower le_top).comp (f := fun z : X 4 => (z, p.Ω*z 0))
    (UCAt.of_ev (Ev.all (by unfold CAt; fun_prop)))) (hf.val.trans hv) ?_
  intro j
  refine ((hf.pd (.inl (screen j))).val.trans (cost j)).congr ?_
  evt [hf.uc.diff le_top] with h
  let L : X 4 →L[ℝ] Y :=
    (ContinuousLinearMap.id ℝ _).prod (p.Ω • ContinuousLinearMap.proj 0)
  have zero : axis (X 4) (screen j) 0 = 0 := by fin_cases j <;> rfl
  have he : L (axis (X 4) (screen j)) = axis Y (.inl (screen j)) := by
    refine Prod.ext rfl ?_
    change p.Ω * axis (X 4) (screen j) 0 = 0
    rw [zero, mul_zero]
  unfold pd
  change _ = (fderiv ℝ (f ∘ L) x) _
  rw [fderiv_comp x (show DifferentiableAt ℝ f (L x) from h) L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply, he]
  rfl

end

namespace SpotAt
variable (h : SpotAt q R p l x)
include h

lemma fee_floor (j) :
    K.g.Dom (note p x j) (p.ℓ * p.d x)⁻¹ := by
  unfold note
  dominance only [h.fee_hi x j, h.unit_ok h.dom j, h.b_floor x, h.dpos h.dom, h.ell]

public lemma flex_tiny {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {c : ℋ ℝ} (hc : K.g.Dom (1 : ℋ ℝ) c) {i : ℕ}
    (hf : ∀ e : ℝ, q.book.Ink 34 i f x (note p x) (K.val ^ e)) :
    Flex p x c f (p.d x ^ 90 * Real.sqrt p.ℓ) := by
  obtain ⟨a, A⟩ := h.waist
  obtain ⟨b, B⟩ := h.dpay h.dom
  obtain ⟨m, M⟩ := h.moderate .sharp (i+1)
  specialize hf (-m - a - 91*b)
  refine flex_ink hf (hf.val.trans ?_) ?_
  · dominance only [M, q.book.growth .sharp (show i ≤ i+1 from Nat.le_succ _), A, B, h.ell,
      h.ell_small, h.dpos h.dom, (h.gain x h.dom).1]
  · intro j
    dominance only [hc, h.fee_floor (screen j), M, A, B, h.dpos h.dom, h.ell]

end SpotAt

namespace Aperture
variable (h : Aperture q R p l x) {c : ℋ ℝ} (hc : K.g.Dom (1 : ℋ ℝ) c)
include h hc

lemma flex_tone :
    Flex p x c (fun z => pattern q R p l .tone (z, p.Ω*z 0))
      (p.d x ^ 90 * Real.sqrt p.ℓ) := by
  refine flex_phase (h.pattern_tone _) ?_ ?_
  · change K.g.Dom (_ * (p.d x ^ 60 * (p.ℓ * Real.sqrt p.ℓ) * p.d x ^ 40)) _
    dominance only [h.tick_cheap 630, h.dp, h.ell_small, h.ell]
  · intro j; change K.g.Dom (_ * ((p.d x ^ 60 * (p.ℓ * Real.sqrt p.ℓ) * p.d x ^ 40) * _)) _
    dominance only [hc, h.tick_cheap (630+1), h.dp, h.fee_floor (screen j), h.ell]

lemma flex_side (hi : Ev (close R p l x) → K.g.Dom Ep.shutter⁻¹ c) :
    Flex p x c (fun z => pattern q R p l .side (z, p.Ω*z 0))
      (p.d x ^ 90 * Real.sqrt p.ℓ) := by
  have ft : Flex p x c (taper R p l) 1 :=
    flex_ink h.taper_base h.taper_bd (fun _ => by
      dominance only [hc, h.tick_cheap (601+1), h.ell])
  have hv : K.g.Dom (strand R p l x) (p.d x ^ 90 * Real.sqrt p.ℓ) := by
    apply h.strand_raw.val.trans
    change K.g.Dom (_ * (p.d x ^ 60 * p.ℓ * p.d x ^ 40)) _
    dominance only [h.tick_cheap 623, h.dp, h.ell]
  have fs : Flex p x c (strand R p l) (p.d x ^ 90 * Real.sqrt p.ℓ) :=
    flex (h.strand_raw.uc.lower le_top) hv
      (fun i => (h.strand_pd hc hi i).trans (by dominance only [h.dp, h.ell]))
  refine Gauge.Sym.pi fun i => Gauge.Sym.pi fun j => ?_
  exact (ft.smul (fs.clm (.proj s(i, j)))).mono (by dominance only)

end Aperture

/-- Tapered waveform read in tape frame. -/
@[expose] public def signal [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) :
    Mat 4 :=
  taper R p l x • unpack
    (strand R p l x + (R.fields l).h (phys R p l x))

public lemma split_signal [Cur] (q : Bill) (R : Region) (p : Panel) (l : Lens) (x : X 4) :
    signal R p l x =
      pattern q R p l .side (x, p.Ω*x 0) +
      pattern q R p l .tone (x, p.Ω*x 0) +
      remnant q R p l x := by
  ext i j
  simp only [signal, pattern, remnant, pitch_phys, unpack, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

public lemma Aperture.flex_signal (h : Aperture q R p l x)
    {c : ℋ ℝ} (hc : K.g.Dom (1 : ℋ ℝ) c)
    (hi : Ev (close R p l x) → K.g.Dom Ep.shutter⁻¹ c) :
    Flex p x c (signal R p l) (p.d x ^ 90 * Real.sqrt p.ℓ) :=
  (((h.flex_side hc hi).add (h.flex_tone hc)).add (h.flex_tiny hc h.remnant_ink)).congr
    (.all (.of_forall (split_signal q R p l)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift
