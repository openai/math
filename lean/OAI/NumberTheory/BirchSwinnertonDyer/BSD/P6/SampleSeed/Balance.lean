module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Sampling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic

/-!
# Arithmetic volume at a sample

Translate to zero, use acyclic center, and balance the shifts.
The calculation applies at *any* guarded entry for the sample; so
it controls any chosen restoration of the potential. By arithmetic
Euler-factor changes the resulting L-value formulas descend to
any supporting puncture set (not necessarily guarded).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory Common P4 P5 P3.Potential P4.Relative
open Filter Set MeasureTheory Real InnerProductSpace
open scoped Topology

namespace SampleSeed

open Interpolation

variable {B : Basin} {n : ℕ} {E : Euler Nat.Primes} {σ : ℝ} {P : ℂ → ℝ}
  {S : Finset Nat.Primes}

private abbrev puncture (E : Euler Nat.Primes) (n : ℕ) (S : Finset Nat.Primes) : ℝ :=
  ‖(E.without S).L n‖

private lemma puncture_pos (he : E.Good σ) (hn : σ+1 < (n:ℂ).re) (S) :
    0 < puncture E n S := norm_pos_iff.mpr ((he.without _).L_ne_zero hn)

private lemma at_sample {X Y : Primary}
    (hn : 0 < n) (r : Restores B S Y E σ P)
    (hs : Guarded S) (hy : Entry S Y) (hx : Entry S X)
    (rst : restore E (sectionPotential B S hs Y hy) S =ᵐ[volume] P)
    (hf : ∀ᵐ z ∂volume, sectionPotential B S hs X hx z =
      sectionPotential B S hs Y hy (z + n)) :
      let Q := foldZero B X S hs hx
      P3.Dyad.Acyclic Q →
      residue P n = 0 ∧
      P3.Dyad.τ Q = 2 * (log (puncture E n S) - log (ratio P E n)) := by
  intro Q ha
  have hd := r.good.DS_ne_zero
    ((lt_add_one σ).trans (r.right hn)) S
  let f : ℂ → ℂ := (· + n)
  have ht : Tendsto f (ap 0) (𝓝 (n:ℂ)) := by
    simpa using tendsto_id'.mpr (ap_le_nhds (0:ℂ)) |>.add_const (n:ℂ)
  have hv : Tendsto f (ap 0) (ae volume) :=
    ((measurePreserving_add_right volume _).quasiMeasurePreserving.tendsto_ae).mono_left (ap_le_ae _)
  have hlim : Tendsto (fun w => P w - 0 * log ‖w - n‖) (map f (ap 0))
      (𝓝 (P3.Dyad.τ Q / 2 - log ‖E.DS S n‖)) := by
    apply tendsto_map'_iff.mpr
    refine ((((sectionPotential_series B S hs X hx).ap_center ha).div_const 2).sub
      (((E.analyticAt_DS S n).continuousAt.tendsto.comp ht).norm.log
        (norm_ne_zero_iff.mpr hd))).congr' ?_
    filter_upwards [hv.eventually rst, hf.filter_mono (ap_le_ae _)] with z he he'
    simp only [Function.comp_apply, f, zero_mul, sub_zero] at he ⊢
    rw [← he, restore, he']
  obtain ⟨hz,hr⟩ := (r.atomic.at_point n).eq_of_tendsto (le_inf ht hv) hlim
  refine ⟨hz, ?_⟩
  have hl := norm_ne_zero_iff.mpr (r.good.L_ne_zero (r.right hn))
  rw [puncture, ratio, r.good.L_without (r.right hn), norm_mul,
    log_mul (norm_ne_zero_iff.mpr hd) hl, log_div hl (exp_ne_zero _), log_exp, hr]
  ring


variable {Y : SampleSeed} {m : Finset Nat.Primes → Inventory}

private lemma puncture_all (hn : Y.exponent+1 < (n:ℂ).re)
    (mv : ∀ S, Y.Supports S → ∀ q ∉ S, ∀ p : Nat.Primes,
      m (insert q S) p = m S p + padicValRat p (Y.δ n q))
    (hs : Y.Supports S) {charge} {c D}
    (h : RawComputes charge c (puncture Y.euler n S) D (m S)) :
    ∀ T, Y.Supports T → RawComputes charge c (puncture Y.euler n T) D (m T) := by
  let G T := RawComputes charge c (puncture Y.euler n T) D (m T)
  have up {T} (ht : Y.Supports T) (U) : G (T ∪ U) ↔ G T := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert q U _ ih =>
      rw [Finset.union_insert, ← ih]
      by_cases hq : q ∈ T ∪ U
      · rw [Finset.insert_eq_of_mem hq]
      have hp := Y.δ_pos n q
      refine RawComputes.divide_iff _ hp ?_ (mv _ (ht.mono Finset.subset_union_left) q hq)
      rw [puncture,puncture,Y.good.L_without hn,Y.good.L_without hn,Euler.DS_insert _ hq,
        mul_assoc,norm_mul,← Y.cast_δ,Complex.norm_ratCast,abs_of_pos (by positivity)]
  intro T ht
  by_cases e : T = S
  · exact e.symm ▸ h
  change G T
  rwa [← up ht S, Finset.union_comm, up hs T]

private lemma restore_raw {charge c ℒ D m t}
    (hc : 0 < c) (hl : 0 < ℒ) (ht : t = 2 * (log ℒ - log c))
    (h : RawComputes charge 1 (exp (t/2)) D m) :
    RawComputes charge c ℒ D m := by
  have e := h.record_add
  rw [log_one, map_zero, add_zero, log_exp] at e
  refine ⟨hc,h.D_pos,hl,?_⟩
  rw [e, ← map_add, ht]
  congr 1
  ring

variable [on : HighOn] {xs : Y.coeff.ι → Symbol (Y.obj n)}

/-- Balance at a sample, controlling the potential restored from S.
At S this is direct. At other supporting T we spell out the change
of puncture in the arithmetic formula only, not changing potential. -/
theorem Scored.balance (h : Scored B xs S) (hn : 0 < n) (here : Y.Here S) :
    HarmonicAt (regular (Y.pot B S)) n ∧ ∀ T, Y.Supports T →
      RawComputes (Y.charge B n) (ratio (Y.pot B S) Y.euler n) ‖(Y.euler.without T).L n‖
        (Y.period n xs) (Y.bill n xs T) := by
  have r := Y.restores_coeff B here (Y.primary 0) (Iso.refl _)
  obtain ⟨hs,hy,rst⟩ := r.picks
  have supp := here.2
  have hx := (Y.entry_shift_iff n S (Y.primary n) (Iso.refl _)).mpr supp
  obtain ⟨ha,raw⟩ := h hs hx
  have hfwd : ∀ᵐ z ∂volume, sectionPotential B S hs (Y.primary n) hx z =
      sectionPotential B S hs (Y.primary 0) hy (z+n) := by
    rw [sectionPotential_eq_def, sectionPotential_eq_def]
    exact Translate.shift_all on B S hs ⟨_,hy⟩ ⟨_,hx⟩ Y.low n (Iso.refl _)
  obtain ⟨hz,ht⟩ := at_sample hn r hs hy hx rst hfwd ha
  exact ⟨(r.atomic.at_point _).harmonic_regular_iff.mpr hz, puncture_all (r.right hn)
    (fun _ hS _ hq p => Y.bill_insert n xs hn hS p hq) supp
    (restore_raw (r.ratio_pos hn) (puncture_pos r.good (r.right hn) S) ht raw)⟩

end SampleSeed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
