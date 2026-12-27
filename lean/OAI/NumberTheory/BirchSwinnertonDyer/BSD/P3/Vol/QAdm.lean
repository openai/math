module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PCompact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Origin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Fubini
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

/-!
# Admissibility, dimension, and origin calculations at finite places

Apply the general finite-cost framework (`Adm` and `generator`) of
`Vol.Origin` to p-compact objects and charts.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]

attribute [local irreducible] Adic.Hat Frac.functor

open Adic

section

variable {p : ℕ} {X Y : P.RAb}

omit [P.Saturated] in
lemma finite_red_pow (h : LCFinite (Red p X)) (n : ℕ) :
    LCFinite (Red (p^n) X) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) h)
    (price_coker_power_le p X n)

omit [P.Saturated] in
lemma PCompact.of_red (hc : Complete p X) (h : LCFinite (Red p X)) :
    PCompact p X := ⟨hc, finite_red_pow h⟩

lemma PCompact.tiny (pc : PCompact p X) : Tiny p X :=
  ⟨pc.compact, pc.kernel_finite, pc.red⟩

lemma Tiny.pc (t : Tiny p X) (sep : Separated p X) : PCompact p X :=
  .of_compact t.compact sep (finite_red_pow t.finite_cokernel)

lemma PCompact.adm (pc : PCompact p X) (ht : TF p X) : Adm p X :=
  ⟨pc.tiny, (pc.chart ht).lc⟩

lemma PChart.adm {i : X ⟶ Y} (h : PChart p i) : Adm p X := h.pc.adm h.tf

lemma PChart.finiteVol {i : X ⟶ Y} (h : PChart p i) :
    FiniteVol ((⊤ : X.Part).image i) := by
  rw [← h.hull.ι_iso, Part.image_comp]
  exact (h.adm.rational.finiteVol_image _ _).mpr h.adm.finiteVol

omit [P.Saturated] in
lemma generator_of_mono [Mono (Frac.ι (some p) X)] :
    generator p X = - volR ((⊤ : X.Part).image (Frac.ι (some p) X)) := by
  rw [generator, entropy_eq_zero.mpr (isZero_kernel_of_mono _), ENNReal.toReal_zero,
    neg_zero, zero_sub]

lemma PChart.generator {i : X ⟶ Y} (h : PChart p i) :
    generator p X = logDet h.hull.iso.hom - volR ((⊤ : X.Part).image i) := by
  have := (h.pc.chart h.tf).mono
  rw [generator_of_mono]
  conv_rhs => arg 2; rw [← h.hull.ι_iso, Part.image_comp,
      h.adm.rational.volR_image _ h.adm.finiteVol]
  ring

variable {U V : P.RAb} {i : U ⟶ X} {j : V ⟶ Y}

lemma PChart.logDet_map {a : U ⟶ V} {f : X ⟶ Y} (hi : PChart p i) (hj : PChart p j)
    [IsIso f] (h : a ≫ j = i ≫ f) :
    LCFinite (cokernel a) ∧
      logDet f = volR ((⊤ : V.Part).image j) - volR ((⊤ : U.Part).image i) -
        (cokernel a).entropy.toReal := by
  have := hi.mono
  have := mono_of_mono_fac h
  have e := Frac.comp_iso hi.hull hj.hull a f h
  have : IsIso ((Frac.functor (some p)).map a ≫ hj.hull.iso.hom) := by
    rw [e]; infer_instance
  have := IsIso.of_isIso_comp_right ((Frac.functor (some p)).map a) hj.hull.iso.hom
  obtain ⟨_,fin,len⟩ := Comparable.lengths ⟨hi.adm,hj.adm,this⟩
  refine ⟨fin,?_⟩
  rw [index,hi.generator,hj.generator,entropy_eq_zero.mpr (isZero_kernel_of_mono _),
    ENNReal.toReal_zero] at len
  have d := congrArg Vol.logDet e
  rw [hi.adm.rational.logDet_comp, hi.adm.rational.logDet_comp] at d
  linarith

omit [P.Saturated] in
lemma isZero_of_red (sep : Separated p X) (h : IsZero (Red p X)) : IsZero X := by
  have : Mono (Adic.ι p X) := sep
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← cancel_mono (Adic.ι p X)]
  apply Hat.hom_ext
  intro n
  have z := price_coker_power_le p X n
  erw [entropy_eq_zero.mpr h,mul_zero,nonpos_iff_eq_zero,entropy_eq_zero] at z
  exact z.eq_of_tgt ..

omit [P.Saturated] in
lemma PBan.iso (h : PBan p X) (e : X ≅ Y) : PBan p Y := by
  obtain ⟨_, _, hi⟩ := h
  exact (hi.iso e).pban

omit [P.Saturated] in
lemma PBan.loc (h : PBan p X) : Frac.IsLocal (some p) X := by
  obtain ⟨_, _, hi⟩ := h
  exact hi.hull.loc

omit [P.Saturated] in
lemma PBan.isIso (h : PBan p X) : IsIso (p • 𝟙 X) := by
  simpa using h.loc.isIso_block 0 1

lemma PChart.logDet_nat (hi : PChart p i) :
    logDet (p • 𝟙 X) = -(Red p U).entropy.toReal := by
  have := hi.pban.isIso
  simpa only [sub_self, zero_sub] using! (hi.logDet_map hi
    (a := p • 𝟙 U) (f := p • 𝟙 X) (by simp)).2

end

def pdim (p : Nat.Primes) (X : P.RAb) : ℝ :=
  -(logDet (p.val • 𝟙 X)) / Real.log p.val

variable {p : Nat.Primes} {X Y : P.RAb}

lemma log_prime_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.2.one_lt)

omit [P.Saturated] in
lemma pdim_log (p : Nat.Primes) (X : P.RAb) :
    pdim p X * Real.log p.val = -logDet (p.val • 𝟙 X) :=
  div_mul_cancel₀ _ (log_prime_pos p).ne'

lemma PChart.pdim_eq {i : X ⟶ Y} (h : PChart p i) :
    pdim p Y = (Red p X).entropy.toReal / Real.log p.val := by
  rw [pdim,h.logDet_nat, neg_neg]

lemma PChart.entropy_red {i : X ⟶ Y} (h : PChart p i) :
    (Red p X).entropy = ENNReal.ofReal (pdim p Y * Real.log p.val) := by
  rw [pdim_log,h.logDet_nat,neg_neg, ENNReal.ofReal_toReal h.pc.red]

namespace PBan

lemma nonneg (h : PBan p X) : 0 ≤ pdim p X := by
  obtain ⟨_,_,hi⟩ := h
  rw [hi.pdim_eq]
  exact div_nonneg ENNReal.toReal_nonneg (log_prime_pos p).le

lemma pdim_eq_zero (h : PBan p X) : pdim p X = 0 ↔ IsZero X := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · obtain ⟨U,_,hi⟩ := h
    have : IsZero U := isZero_of_red hi.pc.separated (entropy_eq_zero.mp
      (by rw [hi.entropy_red,z]; simp))
    exact (IsZero.iff_id_eq_zero _).mpr (hi.hull.ext hi.hull.loc (this.eq_of_src ..))
  · rw [pdim,z.eq_of_src (p.val • 𝟙 X) (𝟙 X),h.lc.logDet_id,neg_zero, zero_div]

lemma pdim_iso (h : PBan p X) (e : X ≅ Y) : pdim p X = pdim p Y := by
  obtain ⟨_,_,hi⟩ := h
  rw [hi.pdim_eq,(hi.iso e).pdim_eq]

lemma pdim_ses {Z : P.RAb} (hX : PBan p X) (hY : PBan p Y) (hZ : PBan p Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    pdim p Y = pdim p X + pdim p Z := by
  have := hX.isIso
  have := hY.isIso
  have := hZ.isIso
  have s : ObjectProperty.SES LC f g := ⟨hX.lc,hY.lc,hZ.lc,h.zero,h.shortExact⟩
  have d := s.defect_naturality s (p.val • 𝟙 X) (p.val • 𝟙 Y) (p.val • 𝟙 Z)
    (by simp) (by simp)
  rw [← mul_left_inj' (log_prime_pos p).ne', add_mul, pdim_log, pdim_log, pdim_log]
  linarith

end PBan

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
