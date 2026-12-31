module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set

/-! ## Strips and designated speeds -/

inductive Channel
  | main
  | fast
  | refill
  | plain
  deriving DecidableEq

/-- Angular material assigned to each strip. -/
def channel : Block → Strip → Channel
  | .core, .rc | .spin, .rc => .main
  | .spin, .pad | .cap, .pad => .fast
  | .reserve, .ld => .refill
  | _, _ => .plain

theorem channel_refill_iff {b i} :
    channel b i = .refill ↔ b = .reserve ∧ i = .ld := by
  cases b <;> cases i <;> decide

namespace AxisymmetricTransport

/-- Compact stripe. -/
abbrev banked (b : Block) (i : Strip) : Prop :=
  channel b i = .main

/-- Fast stripe. -/
abbrev padded (b : Block) (i : Strip) : Prop :=
  channel b i = .fast

variable {b : Block} {i : Strip}

theorem banked_iff : banked b i ↔ (b = .core ∨ b = .spin) ∧ i = .rc := by
  cases b <;> cases i <;> decide

theorem padded_iff : padded b i ↔ (b = .spin ∨ b = .cap) ∧ i = .pad := by
  cases b <;> cases i <;> decide

theorem not_padded (h : banked b i) : ¬ padded b i := by
  intro k
  cases Eq.trans h.symm k

theorem not_banked (h : padded b i) : ¬ banked b i := fun k => not_padded k h

end AxisymmetricTransport

noncomputable section

variable [Scale]

/-- Speeds. -/
class Layout where
  /-- Designated speed on each strip. -/
  design : Block → Strip → 𝓡 → 𝓡

export Layout (design)

class LayoutBounds [Layout] : Prop where
  reg (b s) : Regular (design b s)
  cjet (b s) {q} (hq : q ∈ qBand.dom) :
    JetBound {v | ‖v‖ ≤ 1} (design b s) q ‖design b s q‖
  low (b s) {q} (hq : q ∈ qBand.dom) : U ≤ design b s q
  high (b s) {q} (hq : q ∈ qBand.dom) : design b s q ≤ 5 * P
  fast {b s} (h : track b s = .fast) {q} (hq : q ∈ qBand.dom) :
    3.99 ≤ design b s q
  valley {b s} (h : track b s = .valley) {q} (hq : q ∈ qBand.dom) :
    0.4 ≤ design b s q ∧ design b s q ≤ 0.51
  compact {b s} (h : track b s = .compact) (q) :
    design b s q = q
  slow {b s} (h : track b s = .slow) {q} (hq : q ∈ qBand.dom) :
    design b s q ≤ 0.51
  cap (s) {q} (hq : q ∈ qBand.dom) : P / 4 ≤ design .cap s q
  pad {b} (hb : b ≠ .outer) (q) : design b .pad q = P * q
  seam (b) {s s' : Strip} (h : s.rank + 1 = s'.rank) {q : 𝓡} (hq : ‖q‖ < 1) :
    design b s (s.stop + s.sgn * q) = design b s' (s'.start + s'.sgn * q)
  start (b) {e : 𝓡} (he : ‖e‖ < 1) :
    design b .lf (1 / 2 + 1 * e) = if b = .inner then U else P / 3
  stop (b) {e : 𝓡} (he : ‖e‖ < 1) :
    design b .rf (1 / 2 + -1 * e) = if b = .outer then U else P / 3

namespace LayoutBounds

variable [Layout] [LayoutBounds]

theorem design_pos (b i) {q} (hq : q ∈ qBand.dom) : 0 < design b i q :=
  lt_of_lt_of_le (cpowN_pos _) (LayoutBounds.low b i hq)

theorem design_banked {b i} (h : AxisymmetricTransport.banked b i) (q) : design b i q = q := by
  rcases AxisymmetricTransport.banked_iff.mp h with ⟨rfl | rfl, rfl⟩ <;> exact compact rfl q

theorem design_padded {b i} (h : AxisymmetricTransport.padded b i) (q) : design b i q = P * q := by
  rcases AxisymmetricTransport.padded_iff.mp h with ⟨rfl | rfl, rfl⟩ <;> exact pad (by decide) q

end LayoutBounds

/-! ## Populations for compact speed -/

/-- Common bounds for a compact speed population. The jet is relative
to the point value; the final field is concentration, useful for L¹ bounds
with the right power gain. -/
structure CoarsePop (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  nonneg (q) : 0 ≤ f q
  cjet (q) : JetBound {v | ‖v‖ * ‖K * C‖ ≤ 1} f q ‖f q‖
  norm_le (q) : ‖f q‖ ≤ ‖K‖⁻¹ ^ 2
  centers : ∃ s : Finset 𝓡, ∀ q, ∃ c ∈ s, ‖q - c‖ * ‖f q‖ ≤ ‖hM‖

/-- K populations are localized near speed 1. -/
structure IsKPop (f : 𝓡 → 𝓡) : Prop extends CoarsePop f where
  short (q : 𝓡) : f q ≠ 0 → ‖q - 1‖ ≤ ‖D ^ 2 / K‖

/-- Plate height. -/
abbrev dHeight : 𝓡 := cpowN (-0.007) / K ^ 2

def ShortPop (q x : 𝓡) : Prop :=
  x ≠ 0 → ‖q - 1‖ ≤ ‖D ^ 2 / K‖ ∨
    ‖q - 2‖ ≤ ‖K‖⁻¹ ∧ ‖x‖ ≤ ‖dHeight‖

/-- Can be localized near speed 1 and near speed 2, with a better
pointwise bound for the latter. -/
structure IsBankPop (f : 𝓡 → 𝓡) : Prop extends CoarsePop f where
  short {q} : ShortPop q (f q)

section
variable {f : 𝓡 → 𝓡} {q : 𝓡}

theorem IsKPop.bank (hf : IsKPop f) : IsBankPop f :=
  ⟨hf.toCoarsePop, fun h => .inl (hf.short _ h)⟩

theorem IsBankPop.support (hf : IsBankPop f) (h : f q ≠ 0) : q ∈ Icc 0.99 3 := by
  have q' : q ∈ Ioo (1 - 1 / 100) (2 + 1 / 100) := by
    rcases hf.short h with h | ⟨h, -⟩
    · refine near_Icc ?_ (h.trans_lt ?_)
      · exact ⟨le_rfl, by norm_num⟩
      · rw [norm_div, norm_pow, D, K, norm_cpowN, norm_cpowN,
          sq, ← Real.exp_add, ← Real.exp_sub, Real.exp_lt_one_iff]
        norm_num [Ex.D, Ex.d0, Ex.K]
    · refine near_Icc ?_ (h.trans_lt ?_)
      · exact ⟨by norm_num, le_rfl⟩
      · rw [K, norm_cpowN, ← Real.exp_neg, Real.exp_lt_one_iff]
        norm_num [Ex.K]
  exact Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self q')

theorem IsKPop.support (hf : IsKPop f) (h : f q ≠ 0) : q ∈ Icc 0.99 3 :=
  hf.bank.support h

private theorem away (hq : ‖q - 1 / 2‖ < 1 ∨ ‖q - 4‖ < 1) : q ∉ Icc 0.99 3 := by
  intro h
  rcases hq with hq | hq
  · rw [norm_sub_rev] at hq
    exact (near_Icc h hq).1.not_ge (by norm_num)
  · rw [norm_sub_rev] at hq
    exact (near_Icc h hq).2.not_ge (by norm_num)

theorem IsBankPop.seam (hf : IsBankPop f)
    (hq : ‖q - 1 / 2‖ < 1 ∨ ‖q - 4‖ < 1) : f q = 0 :=
  not_ne_iff.mp (fun h => away hq (hf.support h))

end

/-- K population (II A7.6, A9.2): ideal densities per unit speed
restricted to the K bands (without the "plate" near speed 2). -/
class KPop where
  popK : Bank → 𝓡 → 𝓡
  /-- Auxiliary pedestal before any small amplitude factor. -/
  blanket : 𝓡 → 𝓡

export KPop (popK blanket)

class KPopBounds [KPop] : Prop where
  properties (s : Bank) : IsKPop (popK s)
  blanket_ok : IsKPop blanket
  floor (p : 𝓡) : ‖p - 1‖ ≤ ‖D / K‖ → ‖K‖⁻¹ ^ 2 / ‖D‖ ^ 100 ≤ ‖blanket p‖

/-- Secondary population for the "plate" near speed 2. -/
class DPop where
  popD : 𝓡 → 𝓡

export DPop (popD)

class DPopBounds [DPop] : Prop where
  bank : IsBankPop popD
  short (q) (hq : popD q ≠ 0) : ‖q - 2‖ ≤ ‖K‖⁻¹
  floor (q) (hq : ‖q - 2‖ < ‖K‖⁻¹) : popD q = dHeight

/-! ## Two banks -/

abbrev blanketScale : 𝓡 := cpowN (-1e31)

section Compact
variable [KPop] [DPop]

/-- Unmodulated ideal population in the compact strips. -/
def n0 : Bank → 𝓡 → 𝓡
  | .core, q => popK .core q + popD q
  | .spin, q => popK .spin q

def nLive : Bank → 𝓡 → 𝓡
  | .core, q => n0 .core q + blanketScale * KPop.blanket q
  | .spin, q => n0 .spin q

def nMax : Bank → 𝓡 → 𝓡
  | .core, q => n0 .core q + KPop.blanket q
  | .spin, q => n0 .spin q

/-- Ideal mass of one bank. -/
def nMass (b : Bank) : 𝓡 := intervalIntegral (1 / 2) 4 (n0 b)

/-- Cumulative ideal mass. -/
def nHeight : Bank → 𝓡 → 𝓡
  | .core, y => y * nMass .core
  | .spin, y => nMass .core + y * nMass .spin

/-- Reference outer area. -/
def MW : 𝓡 := 1 / 2 + (nMass .core + nMass .spin)

/-- Compact speed population of a block (on rc strips only). -/
def bankPop : Block → 𝓡 → 𝓡
  | .core => nLive .core
  | .spin => nLive .spin
  | _ => fun _ => 0

class BankPopBounds : Prop where
  is_n0 (b) : IsBankPop (n0 b)
  is_nMax (b) : IsBankPop (nMax b)
  is_bankPop (b) : IsBankPop (bankPop b)
  norm_n0_core (q) : ‖n0 .core q‖ = max ‖popK .core q‖ ‖popD q‖
  norm_nLive_core (q) : ‖nLive .core q‖ = max ‖n0 .core q‖ (‖blanketScale‖ * ‖blanket q‖)
  norm_nMax_core (q) : ‖nMax .core q‖ = max ‖n0 .core q‖ ‖blanket q‖
  n0_le_nLive (b q) : n0 b q ≤ nLive b q
  nLive_n0 (b q) : ‖nLive b q - n0 b q‖ ≤ ‖blanketScale‖ * ‖nMax b q‖
  nMass_le (b) : ‖nMass b‖ ≤ ‖hM‖
  MW_le : ‖MW - 1 / 2‖ ≤ ‖hM‖
  norm_MW : ‖MW‖ = 1
  nHeight_regular (b) : Regular (nHeight b)
  nHeight_cjet (b) {y} (hy : y ∈ yBand.dom) : JetBound {v | ‖v‖ ≤ 1} (nHeight b) y ‖hM‖

end Compact

/-! ## Padding -/

/-- Endpoint regularization for the spin pad. -/
abbrev shadeFloor : 𝓡 := cpowN (-0.01 * Ex.H)

/-- Pad profiles: q bump (second moment one);
depth singularity, regularized as 1/(1-y+shadeFloor). -/
class PadPop where
  qPad : 𝓡 → 𝓡
  shade : 𝓡 → 𝓡

export PadPop (qPad shade)

/-- Coefficient of the spin pad energy. -/
def shadeCoeff : 𝓡 := cpowN (-Ex.e) / K

/-- Energy profile in the padding lanes of a block. -/
def padEnergy [PadPop] : Block → 𝓡 → 𝓡
  | .spin, y => shadeCoeff * shade y
  | .cap, _ => S
  | _, _ => 0

/-- Fast padding population (on pad strips only). -/
def padPop [PadPop] (b : Block) (y q : 𝓡) : 𝓡 :=
  padEnergy b y / P ^ 2 * qPad q

class PadPopBounds [PadPop] : Prop where
  qPad_regular : Regular qPad
  qPad_nonneg (q) : 0 ≤ qPad q
  qPad_cjet (q) : JetBound {v | ‖v‖ ≤ 1} qPad q ‖qPad q‖
  qPad_le (q) : ‖qPad q‖ ≤ 1
  qPad_moment : intervalIntegral (1 / 2) 4 (fun q => q ^ 2 * qPad q) = 1
  qPad_support {q} (h : qPad q ≠ 0) : q ∈ Icc 1 3
  shade_eq {y} (hy : y ∈ yBand.dom) : shade y = (1 - y + shadeFloor)⁻¹
  norm_shade {y} (hy : y ∈ yBand.dom) : ‖shade y‖ = (max ‖1 - y‖ ‖shadeFloor‖)⁻¹
  padEnergy_regular (b) : Regular (padEnergy b)
  padEnergy_nonneg (b y) : 0 ≤ padEnergy b y
  padEnergy_le (b) {y} (hy : y ∈ yBand.dom) : ‖padEnergy b y‖ ≤ ‖S‖
  padEnergy_cjet (b) {y} (hy : y ∈ yBand.dom) :
    JetBound {v | ‖v‖ ≤ max ‖1 - y‖ ‖shadeFloor‖} (padEnergy b) y ‖padEnergy b y‖
  padPop_le (b) {y} (hy : y ∈ yBand.dom) (q) : ‖padPop b y q‖ ≤ ‖S / P ^ 2‖

/-! ## Combined profiles -/

variable [KPop] [DPop] [PadPop]

/-- Combined profiles across the layer (without floors). -/
def filmPop (b : Block) : Strip → 𝓡 → 𝓡 → 𝓡
  | .rc, _, q => bankPop b q
  | .pad, y, q => padPop b y q
  | _, _, _ => 0

class FilmPopBounds : Prop where
  reg (b i) : Regular (Function.uncurry (filmPop b i))
  nonneg (b i y q) : 0 ≤ filmPop b i y q
  cjet (b i) {y} (hy : y ∈ yBand.dom) (q) :
    JetBound ({v | ‖v‖ ≤ ‖shadeFloor‖} ×ˢ {v | ‖v‖ * ‖K * C‖ ≤ 1})
      (Function.uncurry (filmPop b i)) (y, q) ‖filmPop b i y q‖
  norm_le (b i) {y} (hy : y ∈ yBand.dom) (q) :
    ‖filmPop b i y q‖ ≤ ‖K‖⁻¹ ^ 2
  support {b i y q} (h : filmPop b i y q ≠ 0) : q ∈ Icc 0.99 3
  sites {b i y q} (h : filmPop b i y q ≠ 0) :
    AxisymmetricTransport.banked b i ∨ AxisymmetricTransport.padded b i

theorem FilmPopBounds.seam [FilmPopBounds] (b i y) {q}
    (hq : ‖q - 1 / 2‖ < 1 ∨ ‖q - 4‖ < 1) : filmPop b i y q = 0 :=
  not_ne_iff.mp (fun h => away hq (FilmPopBounds.support h))

end

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
