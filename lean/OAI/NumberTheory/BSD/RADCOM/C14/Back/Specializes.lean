module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Wt

/-!
# Arrow specialization on the back

Hypotheses in terms of the original (front) arrow. E.g.
`bar_back_ker_eq` assumes the reduced arrow is mono.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [BackAPI] [W.Strict] {A B : W.C.Ob} {f : W.G.Arr}

namespace Place.Specializes

variable {v : W.Place} {h : ℝ} {g : W.C.Arr}
variable (s : v.Specializes h A B f g) (e : v.Extended)
include s e

lemma map_bar_back_le (Y) :
    g.back.map (v.bar h B Y) ≤ v.bar h A (f.back.map Y) := by
  rw [bar, bar, ← s.on'.perp_comap, s.on.orth_map]
  exact Ob.perp_anti _ (s.spec_comap_le e (Ob.orth_le ..))

lemma bar_back_comap_le (X) :
    v.bar h B (f.back.comap X) ≤ g.back.comap (v.bar h A X) := by
  rw [bar, bar, ← s.on'.perp_map, s.on.orth_comap]
  exact Ob.perp_anti _ (s.map_spec_le e (Ob.orth_le ..))

lemma bar_back_ker :
    v.bar h B f.back.ker ≤ g.back.ker := by
  rw [bar, ← s.on'.perp_im, s.on.orth_ker]
  exact Ob.perp_anti _ (s.im_le_spec e)

lemma back_im_le_bar :
    g.back.im ≤ v.bar h A f.back.im := by
  rw [bar, ← s.on'.perp_ker, s.on.orth_im]
  exact Ob.perp_anti _ (s.spec_ker_le e)

lemma bar_back_map (hg : g.Epi) (Y) :
    v.bar h A (f.back.map Y) = g.back.map (v.bar h B Y) := by
  rw [bar, bar, ← s.on'.perp_comap, s.on.orth_map, s.spec_comap_of_epi e hg (Ob.orth_le ..)]

lemma bar_back_comap (hg : g.Mono) (X) :
    v.bar h B (f.back.comap X) = g.back.comap (v.bar h A X) := by
  rw [bar, bar, ← s.on'.perp_map, s.on.orth_comap, s.spec_map_of_mono e hg (Ob.orth_le ..)]

lemma bar_back_ker_eq (hg : g.Mono) :
    v.bar h B f.back.ker = g.back.ker := by
  have j := s.spec_map_of_mono e hg le_rfl
  rwₒ [Arr.map_full, v.spec_full s.nonneg s.left, Arr.map_full] at j
  rw [bar, ← s.on'.perp_im, s.on.orth_ker, j]

lemma bar_back_im_eq (hg : g.Epi) :
    v.bar h A f.back.im = g.back.im := by
  have j := s.spec_comap_of_epi e hg bot_le
  rw [Arr.comap_bot, v.spec_bot s.nonneg s.right, Arr.comap_bot] at j
  rw [bar, ← s.on'.perp_ker, s.on.orth_im, j]

end Place.Specializes

variable {ι : Sort*} {vs : ι → W.Place}

lemma SpecIso.bar_back_map (s : W.SpecIso vs A B f)
    (i : ι) (e : (vs i).Extended) {h} (p : 0 ≤ h) (Y) :
    (vs i).bar h A (f.back.map Y) =
      ((vs i).shadow h A B f).back.map ((vs i).bar h B Y) :=
  (s.specializes i p).bar_back_map e (s.shadow_iso i p).epi Y

lemma SpecIso.bar_back_comap (s : W.SpecIso vs A B f)
    (i : ι) (e : (vs i).Extended) {h} (p : 0 ≤ h) (X) :
    (vs i).bar h B (f.back.comap X) =
      ((vs i).shadow h A B f).back.comap ((vs i).bar h A X) :=
  (s.specializes i p).bar_back_comap e (s.shadow_iso i p).mono X

end OAI.NumberTheory.BSD.RADCOM.Coh
