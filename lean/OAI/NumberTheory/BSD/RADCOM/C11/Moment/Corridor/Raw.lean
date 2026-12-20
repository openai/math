module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.RibbonRP
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Transport

/-!
# Raw relations from a ribbon

Take the middle object itself as auxiliary:
positive relations come from the image of (a,f), negative relations
from the kernel of b-g. These will be graded with the *modified*
filtration on the middle object.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Ribbon
variable {C : Sheet}

def positive {F : Type 1} (R : Ribbon C F) (p : Bool) : C.Cut :=
  ((R.a p).pair (R.f p)).im

def negative {F : Type 1} (R : Ribbon C F) (n : Bool) : C.Cut :=
  ((R.b n).copair (-R.g n)).ker

namespace Exact
variable {S : Shell C} {R : Ribbon C S.F} {d : Chart S ℝ}
  (h : R.Exact d) (p n : Bool)
include h

local notation "Y" => S.η R.Y
local notation "P" => S.η (R.P p)
local notation "N" => S.η (R.N n)

theorem fst_positive : (Ob.fst P Y).map (R.positive p) = (R.a p).im := by
  rw [positive, ← Arr.im_comp, Arr.fst_comp_pair (h.tight_a p).on.tgt (h.tight_f p).on.tgt]

theorem ran_positive : Lace.ran P Y (R.positive p) = (Y).full := by
  have ha := (h.tight_a p).on
  have hf := (h.tight_f p).on
  rw [Lace.ran, positive, ← Arr.im_comp,
    Arr.snd_comp_pair ha.tgt hf.tgt (ha.src.trans hf.src.symm),
    (h.epi_f p).im, hf.tgt]

theorem link : Lace.Link Y (R.c p n) (R.positive p) (R.negative n) := by
  have ha := (h.tight_a p).on
  have hf := (h.tight_f p).on
  have hb := (h.tight_b n).on
  have hg := (h.tight_g n).on
  have hc := h.on_c p n
  rw [Lace.Link, positive, ← Arr.im_comp, negative,
    Arr.plus_pair (ha.tgt.trans hc.src.symm) hf.tgt, Arr.id_comp hf.tgt]
  apply (Arr.map_eq_bot_iff _).mp
  · rw [← Arr.im_comp, Arr.copair_pair, Arr.neg_comp, ← h.eq, Arr.add_neg_arr]
    · simp
    · simp [hc.tgt, hb.src]
    · simp [hf.tgt, hg.src]
  · simpa [hc.tgt,hf.tgt,hb.src,hg.src] using
      (((R.c p n ⊚ R.a p).pair (R.f p)).im_le_full)

variable [C.Length]

theorem pos : Lace.Pos P Y (R.a p).im (R.positive p) := by
  have ha := (h.tight_a p).on
  have hf := (h.tight_f p).on
  exact ⟨(ha.pair hf).tgt ▸ Arr.im_le_full _, (h.fst_positive p).le,
    ((h.mono_a p).pair_left _).len_eq.trans (h.mono_a p).len_eq.symm⟩

theorem ker_positive [C.Ranked] : Lace.ker P Y (R.positive p) = ⊥ := by
  have hp := h.pos p
  have e := Lace.len_right hp.host
  rw [h.fst_positive, hp.len, add_eq_right] at e
  exact Cut.len_eq_zero.mp e

theorem neg : Lace.Neg N Y (R.b n).ker (R.negative n) := by
  have hb := (h.tight_b n).on
  have hg := (h.tight_g n).on
  have hk := hb.copair hg.neg
  have he := h.epi_b n
  unfold negative
  refine ⟨hk.src ▸ Arr.ker_le_full _, ?_, ?_⟩
  · rw [Arr.map_le_iff_le_comap, ← Arr.ker_comp, Arr.copair_inl hb.src hg.neg.src]
    · exact hk.src.symm
    · exact (show (R.b n).ker ≤ (N).full from hb.src ▸ Arr.ker_le_full _)
  · have l₁ := (R.b n).len_add_ker
    have l₂ := ((R.b n).copair (-R.g n)).len_add_ker
    rw [he.len_eq, hb.src, hb.tgt] at l₁
    rw [(he.copair_left _).len_eq, hk.tgt, hk.src, Ob.rk_plus] at l₂
    linarith

theorem patch (hd : d.Law) (h0 : ∀ A, d.d A = 0) :
    R.Patch d R.Y R.positive R.negative := by
  have hp j := (h.tight_a j).toIntegral.pair hd (h.tight_f j).toIntegral
  have hn j := (h.tight_b j).toIntegral.copair hd ((h.tight_g j).toIntegral.neg hd)
  refine ⟨hd,h,(h.tight_f false).ok_tgt,rfl,(fun j => h.pos j),(fun j => h.neg j),h.link,
    fun j => (hp j).im hd, fun j => (hn j).ker hd, fun j => ?_, fun j => ?_⟩
  · rw [← h0 (R.S j)]
    exact (hp j).deg_im_mono hd ((h.mono_a j).pair_left _)
  · have w := (hn j).deg_ker_im_ge hd
    rw [((h.epi_b j).copair_left _).im, (hn j).on.tgt,
      ← Chart.d, h0, h0, add_zero] at w
    exact w

end Exact
end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
