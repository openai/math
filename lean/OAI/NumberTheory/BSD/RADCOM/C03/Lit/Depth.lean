module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PatchOps
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Exact-depth lemma for patch -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Budget Mold Mold.Mat

variable {W : Coh} {h t : ℝ}

namespace Place
variable [W.Strict] (v : W.Place) {A : W.C.Ob}

lemma outgoing_red (p : 0 ≤ t) (le : t ≤ h) (A : W.C.Ob) :
    v.outgoing t (v.red h A) = v.shiftArr t (v.up (h-t) h A) ⊚ v.down h (h-t) A := by
  have u := sub_nonneg.mpr le
  have e := sub_le_self h p
  have k := v.up_down u e A
  rw [sub_sub_cancel] at k
  rw [v.outgoing_eq_shiftArr, ← k, v.shiftArr_comp, show h-t-h = -t by ring, shiftArr_shift_neg]
  wt

lemma ker_outgoing_red (p : 0 ≤ t) (le : t ≤ h) (a : W.Bundle A) :
    (v.outgoing t (v.red h A)).ker = (v.down h (h-t) A).ker := by
  have u := sub_nonneg.mpr le
  have e := sub_le_self h p
  have m : (v.shiftArr t (v.up (h-t) h A)).Mono := by
    rw [v.mono_shiftArr]
    exact v.mono_up u e a
  have n : (v.down h (h-t) A).tgt = (v.shiftArr t (v.up (h-t) h A)).src := by
    have : h-t-h = -t := by ring
    wt
  rw [v.outgoing_red p le]
  chase only [m,n]

end Place

variable (W) [W.Coords] {r : RP} {S : Zone r} {X Y : Mold}
variable {A : X.Mat Y} {B : Y.Mat X}

/-- If the matrix has depth t, then patch kills the kernel of down to h−t. -/
lemma ker_down_le_ker_patch (p : 0 ≤ t) (le : t ≤ h) (ha : A.Local S (-t)) :
    ((W.place r).down h (h-t) (W.lit.obj X)).ker ≤ (W.patch S h 0 A).ker := by
  rw [← (W.place r).ker_outgoing_red p le (W.lit.bundle ha.src),
    W.patch_step (p.trans le) ha (neg_nonpos.mpr p),
    Place.step_eq_outgoing, zero_sub, neg_neg,
    (W.place r).outgoing_nat t (W.patch_shift_on ..)]
  chase

/-- Partial converse. -/
lemma ker_patch_le_ker_down (p : 0 ≤ t) (le : t ≤ h)
    (ha : A.Local S 0) (hb : B.Local S t) (left : B ⊚ₘ A ≈ₘ X.id) :
    (W.patch S h 0 A).ker ⊓ (W.project S ((W.place r).red h (W.lit.obj X))).im ≤
      ((W.place r).down h (h-t) (W.lit.obj X)).ker := by
  have q := p.trans le
  have l := ((W.place r).killed_red q (W.lit.obj X)).isLocal
  have i : X.id.Local S 0 := local_id ha.src
  have m : (B ⊚ₘ A).Local S t := by simpa using hb.comp ha
  have k := W.patch_comp_zero q hb ha
  rw [W.patch_same q m left, W.patch_step q i p, W.patch_id S q ha.src,
    Place.step_eq_outgoing, sub_zero, Place.shift_zero] at k
  rw [← (W.place r).ker_outgoing_red p le (W.lit.bundle ha.src)]
  chase only [k,W.project_on S ((W.place r).red h (W.lit.obj X)), W.project_idem l S,
    W.patch_zero_on S h A, W.patch_on S h t B,
    (W.place r).outgoing_on t ((W.place r).red h (W.lit.obj X))]

/-- Exact-depth kernel test on zoned cuts. -/
lemma le_ker_patch_iff (p : 0 ≤ t) (le : t ≤ h)
    (ha : A.Local S (-t)) (hb : B.Local S t) (left : B ⊚ₘ A ≈ₘ X.id)
    {U : W.C.Cut} (u : U ≤ (W.project S ((W.place r).red h (W.lit.obj X))).im) :
    U ≤ (W.patch S h 0 A).ker ↔ U ≤ ((W.place r).down h (h-t) (W.lit.obj X)).ker :=
  ⟨fun k => (le_inf k u).trans (W.ker_patch_le_ker_down p le (ha.mono (neg_nonpos.mpr p)) hb left),
    fun k => k.trans (W.ker_down_le_ker_patch p le ha)⟩

variable {x : ℕ → KB}

lemma le_ker_patch_scalar (p : 0 ≤ t) (le : t ≤ h)
    (hx : X.Good ⊤) (b : Based ⊤ (scalar x))
    (nz : ∀ᶠ D in divFilter, x D ≠ 0)
    (l : ∀ v ∈ S, Low v (-t) (scalar x))
    (i : ∀ v ∈ S, Low v t (scalar x⁻¹))
    {U : W.C.Cut} (u : U ≤ (W.project S ((W.place r).red h (W.lit.obj X))).im) :
    U ≤ (W.patch S h 0 (x • X.id)).ker ↔ U ≤ ((W.place r).down h (h-t) (W.lit.obj X)).ker := by
  have a : X.id.Local S 0 := local_id hx
  apply W.le_ker_patch_iff (B := x⁻¹ • X.id) p le _ _ _ u
  · simpa using a.smul (local_num.mpr ⟨b,l⟩)
  · simpa using a.smul (local_num.mpr ⟨b.sc_inv,i⟩)
  · rw [smul_comp, comp_smul]
    filter_upwards [nz,hx.idem] with D nz eq
    simpa [nz]

/-- Removing a depth-t scalar from a matrix test. -/
lemma ker_patch_smul (p : 0 ≤ t) (le : t ≤ h)
    (ha : A.Local S 0) (b : Based ⊤ (scalar x))
    (nz : ∀ᶠ D in divFilter, x D ≠ 0)
    (l : ∀ v ∈ S, Low v (-t) (scalar x))
    (i : ∀ v ∈ S, Low v t (scalar x⁻¹)) :
    (W.patch S h 0 (x • A)).ker =
      (W.patch S (h-t) 0 A ⊚ (W.place r).down h (h-t) (W.lit.obj X)).ker := by
  have a : Y.id.Local S 0 := local_id ha.tgt
  have m : (x • Y.id).Local S (-t) := by simpa using a.smul (local_num.mpr ⟨b,l⟩)
  have m0 := m.mono (neg_nonpos.mpr p)
  have e : (x • Y.id) ⊚ₘ A ≈ₘ x • A := by
    rw [smul_comp]; exact ha.id_comp.smul _
  have q := p.trans le
  rw [← W.patch_same q (m0.comp0 ha) e,
    W.patch_comp_zero q m0 ha,
    W.patch_down_zero (sub_nonneg.mpr le) (sub_le_self _ p) ha]

  have f := W.project_patch q S 0 A
  rw [Place.shift_zero] at f
  have im (U : W.C.Cut) : (W.patch S h 0 A).map U ≤
      (W.project S ((W.place r).red h (W.lit.obj Y))).im := by
    rw [← f, Arr.map_comp]
    exact Arr.map_le_im ..
  rwₒ [Arr.ker_comp, Arr.ker_comp]

  apply le_antisymm
  · rwₒ [← Arr.map_le_iff_le_comap,
      ← W.le_ker_patch_scalar p le ha.tgt b nz l i (im _), Arr.map_le_iff_le_comap]
  · rwₒ [← Arr.map_le_iff_le_comap,
      W.le_ker_patch_scalar p le ha.tgt b nz l i (im _), Arr.map_le_iff_le_comap]

end OAI.NumberTheory.BSD.RADCOM.Coh
