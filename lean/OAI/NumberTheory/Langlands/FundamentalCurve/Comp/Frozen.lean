module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate

/-!
# One pair, coarse charge

`u` is native age (`b.age` indexed by L times that).
`freeze` uses frequency frozen at band upper endpoint
for both the age and the vertical packet charge. Still
use true weights.

States also the geometry supplied by the high-site technique.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric

variable {C : Ac} [Abel C] {X : C}

namespace BaseGeo
variable (b : BaseGeo X)

def box (i : Strip) (u) := b.age (b.L*u) ⊓ (b.band.bin i).lit

lemma box_mono {i j} (le : i ≤ j) {u u'} (h : u ≤ u') : b.box i u ≤ b.box j u' :=
  inf_le_inf (b.mono (mul_le_mul_of_nonneg_left h b.pos.le)) (b.band.bin_mono le).1

lemma keeps_box (x i u) : (b.band.pre x).Keeps (b.box i u) :=
  (b.keeps ..).inf (b.band.bin_compat_pre ..).symm.1

lemma pos_hi {i} (hi : i ≤ b.freq) : 0 < i.hi :=
  b.positive.trans_le (hi.1.trans i.ok)

end BaseGeo

variable [Measured C] [LengthComplete C] {b : BaseGeo X}

lemma MDS.Fit.bin {a : MDS X} (k : a.Fit b) (i) : a.External (b.band.bin i) :=
  fun _ _ => b.band.keeps (fun _ => k.band ..) i

lemma MDS.Fit.box {a : MDS X} (k : a.Fit b) (i u) : a.Stable (b.box i u) :=
  (k.age _).inf (k.bin i).stable

namespace Mate
variable (m : Mate b)

def rect (i u) (P Q : Site) (y z) :=
  m.v.pkt P y ⊓ (m.h.pkt Q z ⊓ b.box i u)

abbrev tile (i u P) := m.rect i u P P

variable {i : Strip} {P Q : Site} {u y z : ℝ}

lemma rect_mono {j} (ij : i ≤ j) {u' y' z'} (hu : u ≤ u') (hy : y ≤ y') (hz : z ≤ z') :
    m.rect i u P Q y z ≤ m.rect j u' P Q y' z' :=
  inf_le_inf (m.v.mono P hy) (inf_le_inf (m.h.mono Q hz) (b.box_mono ij hu))

lemma rect_box : m.rect i u P Q y z ≤ b.box i u := inf_le_right.trans inf_le_right

lemma rect_pos (hn : m.rect i u P Q y z ≠ ⊥) : 0 < y ∧ 0 < z := by
  constructor <;> by_contra! h
  · simp [rect,m.v.bot _ h] at hn
  · simp [rect,m.h.bot _ h] at hn

lemma band_rect (x i u P Q y z) : (b.band.pre x).Keeps (m.rect i u P Q y z) :=
  (m.fv.band ..).inf ((m.fh.band ..).inf (b.keeps_box ..))

lemma rect_rank (i u P Q) (hy : y ∈ Set.Icc 0 m.v.w) (hz : z ∈ Set.Icc 0 m.h.w) :
    rk (m.rect i u P Q y z) = y/m.v.w * (z/m.h.w * rk (b.box i u)) := by
  rw [rect,((m.cross ..).inf (m.fv.box ..)).share,(m.fh.box ..).share,
    MDS.rel, MDS.rel, m.v.clip_eq hy.1 hy.2,m.h.clip_eq hz.1 hz.2]

def freeze (i : Strip) (H t : ℝ) :=
  ⨆ u ∈ Set.Icc 0 H, ⨆ P : Station, ⨆ y, ⨆ z, ⨆ (_ : i.hi*(u+y)+z < t),
    m.tile i u P.s y z

variable {t H : ℝ}

lemma freeze_le {W} (k : ∀ u ∈ Set.Icc 0 H, ∀ (P : Station) y z, i.hi*(u+y)+z < t →
    m.tile i u P.s y z ≤ W) :
    m.freeze i H t ≤ W := by simpa [freeze] using k

lemma freeze_tile (hu : u ∈ Set.Icc 0 H) (P : Station)
    (lt : i.hi*(u+y)+z < t) :
    m.tile i u P.s y z ≤ m.freeze i H t :=
  le_iSup₂_of_le u hu (le_iSup_of_le P (le_iSup_of_le y (le_iSup₂_of_le z lt le_rfl)))

lemma freeze_mono {H' t'} (le : H ≤ H') (cost : t ≤ t') :
    m.freeze i H t ≤ m.freeze i H' t' :=
  m.freeze_le fun _ hu P _ _ lt => m.freeze_tile ⟨hu.1,hu.2.trans le⟩ P (lt.trans_le cost)

lemma freeze_box : m.freeze i H t ≤ b.box i H :=
  m.freeze_le fun _ hu _ _ _ _ => m.rect_box.trans (b.box_mono le_rfl hu.2)

lemma band_freeze (x i H t) : (b.band.pre x).Keeps (m.freeze i H t) :=
  keeps_iSup fun _ => keeps_iSup fun _ => keeps_iSup fun _ => keeps_iSup fun _ =>
    keeps_iSup fun _ => keeps_iSup fun _ => m.band_rect ..

def A (i : Strip) := i.hi*m.v.w

lemma A_pos (hi : i ≤ b.freq) : 0 < m.A i := mul_pos (b.pos_hi hi) m.v.pos

def extent (i) := m.A i + m.h.w

open Filter

/-- Geometry supplied by matching: weight invariance, and how thin
a grid suffices after a given threshold (initial threshold t;
horizontal depth z₀ already affordable through H, or zero). -/
structure Sharp : Prop where
  zero : b.age 0 = ⊥
  keeps {i : Strip} {H : ℝ} : i ≤ b.freq → 0 ≤ H → ∀ p x t, (m.reel.weight p x).Keeps (m.freeze i H t)
  thin {i : Strip} {H : ℝ} : i ≤ b.freq → 0 ≤ H → ∀ {t z₀}, z₀ ∈ Set.Icc 0 m.h.w →
    (z₀ = 0 ∨ i.hi*H + z₀ < t) → ∀ {x}, 0 < x → m.extent i - 2*z₀ < x →
    ∀ᶠ n : ℕ in atTop, let d := x / i.lo / n
      ∀ T : Fin n → Station, Function.Injective T →
      ∀ U, m.freeze i H t ≤ U →
      ∀ e, (∀ j, ∀ u ∈ Set.Icc 0 H, ∀ z, i.hi*u + z < e + i.hi*d →
          m.tile i u (T j).s d z ≤ U) →
        m.freeze i H e ≤ U

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
