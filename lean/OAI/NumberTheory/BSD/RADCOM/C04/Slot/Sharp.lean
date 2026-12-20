module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Local
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Coprime

/-!
# Sharp isogenies: power calculus

Compatibility of power/lattice bounds with composition and tensor ideals.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {v w : W.Place}
  {A B C D : W.C.Ob} {f g i j : W.C.Arr} {d lo hi lo' hi' : ℝ}


theorem redArr_zero_iff (v : W.Place) (d) (hf : f :ₒ A ⟶ B) :
    v.redArr d f = (v.red d A).zero (v.red d B) ↔ f.im ≤ v.power d B := by
  rwₒ [eq_zero_iff_im, v.im_redArr d hf.tgt, map_eq_bot_iff, v.ker_reduce]

theorem power_add_mul (v : W.Place) {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A B) :
    v.power (h+k) (A*B) = v.power h A * v.power k B := by
  rw [v.power_add p q, v.mul_power _ A, ← mul_assoc, v.power_one_mul]


theorem epi_redArr_criterion (v : W.Place) (d) (t : f.tgt = B) :
    (v.redArr d f).Epi ↔ v.power d B ⊔ f.im = B.full := by
  rwₒ [Epi, ← (v.epi_reduce d B).comap_inj, comap_full, v.im_redArr d t, comap_map,
    inf_of_le_left, v.ker_reduce, v.src_reduce]

namespace Sharp

variable (hf : v.Sharp A B f lo hi)

theorem of_iso (v : W.Place) (on : f :ₒ A ⟶ B) (a : W.Bundle A) (h : f.Iso) :
    v.Sharp A B f 0 0 :=
  ⟨.of_iso on a h, le_rfl, le_rfl, by rw [h.epi.im, on.tgt, power_zero],
    by rw [h.epi.im, on.tgt, power_zero]⟩

attribute [wt_fwd] Sharp.toIsogeny

theorem id (v : W.Place) (a : W.Bundle A) : v.Sharp A A A.id 0 0 :=
  of_iso v (by wt) a (iso_id A)

include hf

theorem lower_le (p : 0 ≤ d) (l : d ≤ lo) : f.im ≤ v.power d B :=
  hf.lower.trans (v.power_anti p l B)

theorem upper_le (u : hi ≤ d) : v.power d B ≤ f.im :=
  (v.power_anti hf.hi_nonneg u B).trans hf.upper

theorem weaken (p : 0 ≤ lo') (l : lo' ≤ lo) (u : hi ≤ hi') :
    v.Sharp A B f lo' hi' :=
  ⟨hf.toIsogeny, p, l.trans (hf.le.trans u), hf.lower_le p l, hf.upper_le u⟩

theorem redArr_zero (p : 0 ≤ d) (l : d ≤ lo) :
    v.redArr d f = (v.red d A).zero (v.red d B) :=
  (v.redArr_zero_iff d hf.on).mpr (hf.lower_le p l)

theorem plus (hg : v.Sharp C D g lo hi) :
    v.Sharp (A ⊞ C) (B ⊞ D) (f ⊞ g) lo hi := by
  refine ⟨hf.toIsogeny.plus hg.toIsogeny, hf.nonneg, hf.le, ?_, ?_⟩ <;>
    rw [im_plus, hf.on.tgt, hg.on.tgt, power_plus]
  · exact box_mono _ _ hf.lower hg.lower
  · exact box_mono _ _ hf.upper hg.upper

theorem comp (hg : v.Sharp C A g lo' hi') :
    v.Sharp C B (f ⊚ g) (lo'+lo) (hi'+hi) := by
  refine ⟨hf.toIsogeny.comp hg.toIsogeny, add_nonneg hg.nonneg hf.nonneg,
    add_le_add hg.le hf.le, ?_, ?_⟩
  · rw [im_comp, v.power_add hg.nonneg hf.nonneg]
    refine (f.map_mono hg.lower).trans ?_
    rw [v.map_power _ hf.on.src]
    exact mul_le_mul' le_rfl hf.lower
  · rw [im_comp, v.power_add hg.hi_nonneg hf.hi_nonneg]
    refine le_trans ?_ (f.map_mono hg.upper)
    rw [v.map_power _ hf.on.src]
    exact mul_le_mul' le_rfl hf.upper

theorem mul (hg : v.Sharp C D g lo' hi') :
    v.Sharp (A*C) (B*D) (f*g) (lo+lo') (hi+hi') := by
  refine ⟨hf.toIsogeny.mul hg.toIsogeny, add_nonneg hf.nonneg hg.nonneg,
    add_le_add hf.le hg.le, ?_, ?_⟩
  · rw [im_mul, v.power_add_mul hf.nonneg hg.nonneg]
    exact mul_le_mul' hf.lower hg.lower
  · rw [im_mul, v.power_add_mul hf.hi_nonneg hg.hi_nonneg]
    exact mul_le_mul' hf.upper hg.upper

theorem mul_id (c : W.Bundle C) :
    v.Sharp (A*C) (B*C) (f*C.id) lo hi := by
  simpa only [add_zero] using hf.mul (Sharp.id _ c)

theorem id_mul (c : W.Bundle C) :
    v.Sharp (C*A) (C*B) (C.id*f) lo hi := by
  simpa only [zero_add] using (Sharp.id _ c).mul hf

theorem localIso (c : w.Coprime v) : w.LocalIso f := by
  refine LocalEpi.localIso hf.on hf.source hf.target ?_ hf.toIsogeny.r_eq.le
  intro d p
  rw [w.epi_redArr_criterion d hf.on.tgt]
  exact le_antisymm (sup_le (by wt) (by wt))
    ((c.sup p hf.hi_nonneg B).ge.trans (sup_le_sup_left hf.upper _))

theorem iso_of_hi_zero (e : hi = 0) : f.Iso := by
  refine ⟨hf.mono, le_antisymm (by wt) ?_⟩
  simpa only [hf.on.tgt, power_zero] using hf.upper_le e.le

theorem iso_of_localIso (h : v.LocalIso f) : f.Iso := by
  have := (h hi hf.hi_nonneg).epi
  rw [v.epi_redArr_criterion hi hf.on.tgt, sup_of_le_right hf.upper] at this
  exact ⟨hf.mono, by rwa [Epi, hf.on.tgt]⟩

omit hf

/-- Cancel the left (postcomposed) factor. -/
theorem of_comp_left (h : v.Sharp A C (g ⊚ f) lo hi)
    (hg : W.Isogeny B C g) (on : f :ₒ A ⟶ B) :
    v.Sharp A B f 0 hi := by
  refine ⟨hg.of_comp_left on h.toIsogeny, le_rfl, h.hi_nonneg,
    by rw [power_zero]; wt, ?_⟩
  apply (hg.mono.map_le_map_iff (by wt)).mp
  rw [← im_comp]
  exact (v.map_power_le _ hg.on).trans h.upper

/-- Cancel the right (precomposed) factor. -/
theorem of_comp_right (h : v.Sharp A C (g ⊚ f) lo hi)
    (h₁ : W.Isogeny A B f) (on : g :ₒ B ⟶ C) :
    v.Sharp B C g 0 hi :=
  ⟨h₁.of_comp_right on h.toIsogeny, le_rfl, h.hi_nonneg,
    by rw [power_zero]; wt, h.upper.trans (im_comp_le_im ..)⟩

end Sharp

namespace IsSharp
variable (hf : v.IsSharp A B f)
include hf

theorem isogeny : W.Isogeny A B f := by
  obtain ⟨_,_,h⟩ := hf; exact h.toIsogeny

attribute [wt_fwd] isogeny

theorem comp (hg : v.IsSharp C A g) : v.IsSharp C B (f ⊚ g) := by
  obtain ⟨_,_,h⟩ := hf; obtain ⟨_,_,k⟩ := hg
  exact (h.comp k).isSharp

theorem plus (hg : v.IsSharp C D g) : v.IsSharp (A ⊞ C) (B ⊞ D) (f ⊞ g) := by
  obtain ⟨_,hi,h⟩ := hf; obtain ⟨_,hi',k⟩ := hg
  exact ((h.weaken le_rfl h.nonneg (le_max_left _ hi')).plus
    (k.weaken le_rfl k.nonneg (le_max_right hi _))).isSharp

theorem mul (hg : v.IsSharp C D g) : v.IsSharp (A*C) (B*D) (f*g) := by
  obtain ⟨_,_,h⟩ := hf; obtain ⟨_,_,k⟩ := hg
  exact (h.mul k).isSharp

theorem localIso (c : w.Coprime v) : w.LocalIso f := by
  obtain ⟨_,_,h⟩ := hf; exact h.localIso c

theorem iso_of_localIso (k : v.LocalIso f) : f.Iso := by
  obtain ⟨_,_,h⟩ := hf; exact h.iso_of_localIso k

theorem iso_of_coprime (c : v.Coprime w) (k : w.IsSharp A B f) : f.Iso :=
  hf.iso_of_localIso (k.localIso c)

end IsSharp
end OAI.NumberTheory.BSD.RADCOM.Coh.Place
