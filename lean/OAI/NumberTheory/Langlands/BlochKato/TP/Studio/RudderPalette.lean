module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Nano
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-!
# Quantitative palettes

Geometric specifications consumed by catalyst, regeneration and joint
transport. This file is the numerical vocabulary, not yet existence results.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K]

section

variable {I : ℕ → Type}

/-- A plateau (all colours). -/
def HS.Filled (E : HS I K) (c : HT I) (r : ℝ) (h : HB I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, ∀ z : TimeGroup K, |z.1.toAdd - reps c n i| ≤ r →
    reps h n i ≤ reps E n i z

namespace Slices

@[scoped ultra_rule] lemma reel_filled {E : HS I K} {c : HT I} {h : HB I} {r : ℝ}
    {e f g} (he : Draw E e) (hc : Draw c f) (hh : Draw h g) :
    (reel he).Filled (reel hc) r (reel hh) ↔
      ∀ᶠ n in uf.f, ∀ i, ∀ z : TimeGroup K, |z.1.toAdd - f n i| ≤ r →
        g n i ≤ e n i z := by
  change E.Filled c r h ↔ _
  unfold HS.Filled
  apply eventually_congr
  filter_upwards [he.eventually, hc.eventually, hh.eventually] with _ he hc hh
  exact forall_congr' fun i => by rw [he i, hc i, hh i]

end Slices

end

/-- Triangulated early noise. -/
def Noise {I : Batch} (Z : HS I K) : Prop :=
  ∃ c, Z.Dab c 0.13 (HB.natScale ^ 31) ∧
    -(301 * HB.logScale) ≤ c.felt ∧ c.felt ≤ -(299 * HB.logScale) ∧
    Batch.Flat I.all (rows Z) ∧ Batch.Flat I.all (rows c)

namespace Noise

variable {I : Batch} {Z : HS I K}

lemma nonneg (h : Noise Z) : 0 ≤ Z := h.choose_spec.1.nonneg
lemma short (h : Noise Z) : Z.Short := h.choose_spec.1.short
lemma flat (h : Noise Z) : Batch.Flat I.all (rows Z) := h.choose_spec.2.2.2.1

end Noise

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

section

variable {I : ℕ → Type}

@[no_expose] def sampleTime : HT I :=
  HT.mk (fun n _ => Real.log n ^ 10) (by
    have h : QP' (fun n => Real.exp |Real.log n ^ 10|) := by
      growth [huge_N]
    exact RowQP.uniform h)

lemma draw_sampleTime : Draw (sampleTime (I := I)) (fun n _ => Real.log n ^ 10) := by
  rfl

namespace Slices

@[scoped ultra_rule] lemma reel_sampleTime :
    sampleTime (I := I) = reel draw_sampleTime := rfl

end Slices

@[no_expose] def sampleHeight : HB I :=
  HB.mk (fun n _ => Real.exp (-(0.9 * Real.log n ^ 10))) (by
    have h : QP' (fun n => Real.exp (-(0.9 * Real.log n ^ 10))) := by
      growth [huge_N]
    exact RowQP.uniform h)

lemma draw_sampleHeight : Draw (sampleHeight (I := I)) (fun n _ => Real.exp (-(0.9 * Real.log n ^ 10))) := by
  rfl

namespace Slices

@[scoped ultra_rule] lemma reel_sampleHeight :
    sampleHeight (I := I) = reel draw_sampleHeight := rfl

end Slices

@[no_expose] def noiseTime : HT I :=
  HT.mk (fun n _ => -(300 * Real.log n)) (by
    have h : QP' (fun n => Real.exp |-(300 * Real.log n)|) := by
      growth [huge_N]
    exact RowQP.uniform h)

lemma draw_noiseTime : Draw (noiseTime (I := I)) (fun n _ => -(300 * Real.log n)) := by
  rfl

namespace Slices

@[scoped ultra_rule] lemma reel_noiseTime :
    noiseTime (I := I) = reel draw_noiseTime := rfl

end Slices

@[no_expose] def slimTime : HT I :=
  HT.mk (fun n _ => 5 * Real.log n) (by
    have h : QP' (fun n => Real.exp |5 * Real.log n|) := by
      growth [huge_N]
    exact RowQP.uniform h)

lemma draw_slimTime : Draw (slimTime (I := I)) (fun n _ => 5 * Real.log n) := by
  rfl

namespace Slices

@[scoped ultra_rule] lemma reel_slimTime :
    slimTime (I := I) = reel draw_slimTime := rfl

end Slices

namespace HS

/-- A dab with controlled mass and a controlled bill in its own scales. -/
structure Tinted (E : HS I K) (P : Packets K) (c : HT I) (r : ℝ) (h : HB I) : Prop where
  dab : E.Dab c r h
  left : E.mass ≪ₙ h
  right : (turn E).mass ≪ₙ c.front * h
  allows : ∃ a b, P.HAllows E a b ∧ a ≪ₙ h ∧ b ≪ₙ c.front * h

/-- Can also ask to underpay on one side (choice of side). -/
structure Stout (E : HS I K) (P : Packets K) (c : HT I) (r : ℝ) (h : HB I) : Prop
    extends E.Tinted P c r h where
  left_low : h ≪ₙ E.mass
  right_low : c.front * h ≪ₙ (turn E).mass
  rebate_left : ∃ a b, P.HAllows E a b ∧ 2 * a ≤ E.mass ∧ b ≪ₙ c.front * h
  rebate_right : ∃ a b, P.HAllows E a b ∧ a ≪ₙ h ∧ 2 * b ≤ (turn E).mass

/-- Useful as a tame leaf: a bounded deficit can be paid for bounded
cost at the root. -/
def Familiar (E : HS I K) (P : Packets K) : Prop :=
  ∃ c r h, E.Tinted P c r h ∧ c.back ≪ₙ 1 ∧ c.front * h ≪ₙ 1

variable {E : HS I K} {P : Packets K}

lemma Familiar.nonneg (h : E.Familiar P) : 0 ≤ E :=
  h.choose_spec.choose_spec.choose_spec.1.dab.nonneg

lemma Familiar.short (h : E.Familiar P) : E.Short :=
  h.choose_spec.choose_spec.choose_spec.1.dab.short

end HS

end

variable {I : Batch}

/-- Fixed-edge or skinny trial. -/
def Trial (P : Packets K) (E : HS I K) : Prop :=
  ∃ c h, E.Tinted P c 0.06 h ∧ c.back ≪ₙ 1 ∧ c.front * h ≪ₙ 1 ∧
    c.felt ≤ 100 * HB.logScale ∧
    Batch.Flat I.all (rows E) ∧ Batch.Flat I.all (rows c) ∧ Batch.Flat I.all (rows h)

/-- Strong early noise. -/
structure NoiseStrong (P : Packets K) (Z : HS I K) : Prop where
  stout : Z.Stout P noiseTime 0.02 (HB.natScale ^ 30)
  flat : Batch.Flat I.all (rows Z)

/-- Broad bridge, late with bounded thickness at the first end. -/
def Broad (P : Packets K) (E : HS I K) (c : HT I) : Prop :=
  ∃ h, E.Tinted P c 0.13 h ∧ h ≪ₙ 1 ∧ HB.logScale ^ 4 ≤ c.felt ∧
    c.felt ≤ HB.logScale ^ 200 ∧
    Batch.Flat I.all (rows E) ∧ Batch.Flat I.all (rows c) ∧ Batch.Flat I.all (rows h)

/-- A late sample, with all-colour plateau. -/
structure Sample (P : Packets K) (E : HS I K) : Prop where
  stout : E.Stout P sampleTime 0.03 sampleHeight
  filled : E.Filled sampleTime 0.02 sampleHeight
  flat : Batch.Flat I.all (rows E)

/-- A generator candidate. Only required flat within probe blocks. -/
def Pencil (π : I.Blocks) (P : Packets K) (E : HS I K) : Prop :=
  ∃ c h, E.Stout P c 0.17 h ∧ h ≤ HB.cubeFee ^ 2 ∧
    HB.natScale ^ 100 ≤ c.front * h ∧ c.felt ≤ HB.logScale ^ 300 ∧
    Batch.Flat π.ν (rows E) ∧ Batch.Flat π.ν (rows c) ∧ Batch.Flat π.ν (rows h)


variable {π : I.Blocks} {P : Packets K} {E : HS I K} {c : HT I}

lemma Trial.familiar (h : Trial P E) : E.Familiar P := by
  obtain ⟨_,_,ht,hc,hv,_⟩ := h
  exact ⟨_,_,_,ht,hc,hv⟩

lemma Broad.cue (h : Broad P E c) : Cue E c := h.choose_spec.1.dab.cue

lemma Trial.nonneg (h : Trial P E) : 0 ≤ E :=
  h.familiar.nonneg

lemma Trial.short (h : Trial P E) : E.Short :=
  h.familiar.short

lemma Trial.flat (h : Trial P E) : Batch.Flat I.all (rows E) :=
  h.choose_spec.choose_spec.2.2.2.2.1

lemma Broad.nonneg (h : Broad P E c) : 0 ≤ E :=
  h.choose_spec.1.dab.nonneg

lemma Broad.short (h : Broad P E c) : E.Short :=
  h.choose_spec.1.dab.short

lemma Broad.flat (h : Broad P E c) : Batch.Flat I.all (rows E) :=
  h.choose_spec.2.2.2.2.1

lemma Pencil.nonneg (h : Pencil π P E) : 0 ≤ E :=
  h.choose_spec.choose_spec.1.dab.nonneg

lemma Pencil.short (h : Pencil π P E) : E.Short :=
  h.choose_spec.choose_spec.1.dab.short

lemma Pencil.flat (h : Pencil π P E) : Batch.Flat π.ν (rows E) :=
  h.choose_spec.choose_spec.2.2.2.2.1

lemma Sample.nonneg (h : Sample P E) : 0 ≤ E :=
  h.stout.dab.nonneg

lemma Sample.short (h : Sample P E) : E.Short :=
  h.stout.dab.short

lemma NoiseStrong.nonneg (h : NoiseStrong P E) : 0 ≤ E :=
  h.stout.dab.nonneg

lemma NoiseStrong.short (h : NoiseStrong P E) : E.Short :=
  h.stout.dab.short

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
