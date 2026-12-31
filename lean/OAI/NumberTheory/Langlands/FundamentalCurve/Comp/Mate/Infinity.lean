module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate.Compression

/-!
# Including the site at infinity for true charge
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
namespace Mate
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)

variable {p : Palette} {i : Strip} {H y z u t x : ℝ}

private lemma narrow_infinity (k : m.Sharp) (hi : i ≤ b.freq)
    (nn : 0 ≤ u) (gx : 0 ≤ x) (lt : i.hi*u+x < t)
    (fee : i.width*m.v.w + i.lo*y + z < x) :
    m.tile i u .infinity y z ≤ m.freeze i u t := by
  rcases le_total (m.limit i) x with l|l
  · exact m.rect_box.trans (m.saturated hi nn ((add_le_add le_rfl l).trans_lt lt)).ge
  let q := Station.zero
  let w := i.lo*(m.v.w-y)+(m.h.w-z)
  let a := m.reel.weight q w
  have high : m.tile i u .infinity y z ≤ a.dim := by
    refine le_trans ?_ (m.reel.tail_dim q (b.positive.le.trans hi.1)
      (le_refl (i.lo*(m.v.w-y)+(m.h.w-z))))
    change _ ≤ m.v.pkt .infinity (m.v.w-(m.v.w-y)) ⊓
      m.h.pkt .infinity (m.h.w-(m.h.w-z)) ⊓ _
    rw [sub_sub_cancel,sub_sub_cancel]
    exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (m.rect_box.trans (inf_le_right.trans inf_le_right))
  have low : m.h.pkt q.s (m.h.w-x) ⊓ b.box i u ≤ a.lit := by
    have cost : i.hi*m.v.w+(m.h.w-x) < w := by
      unfold w
      unfold Strip.width at fee
      linarith only [fee]
    refine le_trans ?_ (m.reel.head_weight q m.v.pos.le cost)
    rw [Reel.head_lit]
    exact le_inf (le_inf (le_top.trans (m.v.top _ le_rfl).ge) inf_le_left)
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
  rw [←cast_eq_of_le (a:=aᶜ) high]
  refine (aᶜ.cast_mono (m.rect_box.trans (m.supplement hi nn ⟨gx,l⟩ lt))).trans ?_
  rw [cast_sup,(cast_eq_bot (a:=aᶜ)).mpr low,sup_bot_eq]
  exact (k.keeps hi nn q w t).compl

/-- For true charge we can include infinity. -/
theorem diagonal_tile (k : m.Sharp) (hi : i ≤ b.freq)
    (hu : u ∈ Set.Icc 0 H) (ok : p.allows i t) (lt : i.hi*(u+y)+z < t) (P) :
    m.tile i u P y z ≤ m.diagonal p H := by
  by_cases ne : P ≠ .infinity
  · exact (m.freeze_tile hu ⟨P,ne⟩ lt).trans (m.le_diagonal p hi ok)
  obtain rfl := not_not.mp ne
  by_cases hn : m.tile i u .infinity y z = ⊥
  · exact hn.le.trans bot_le
  obtain ⟨gy,gz⟩ := m.rect_pos hn
  obtain ⟨x,lo,high⟩ := exists_between
    (show i.hi*y+z < t-i.hi*u by linarith only [lt])
  have gx := (add_pos (mul_pos (b.pos_hi hi) gy) gz).trans lo
  suffices b.part i (m.tile i u .infinity y z) ≤ m.diagonal p H by
    rwa [m.part_rect le_rfl] at this
  refine b.band.narrow_inf (div_pos (sub_pos.mpr lo) m.v.pos)
    (fun _ => m.band_rect ..) (fun j le width => ?_)
  rw [←BaseGeo.part,m.part_rect le]
  have hj := le.trans hi
  apply le_trans _ ((m.le_diagonal p hj (p.narrow ok le)).trans (m.diagonal_mono p hu.2))
  refine m.narrow_infinity k hj hu.1 gx.le ?_ ?_
  · linarith only [high,mul_le_mul_of_nonneg_right le.2 hu.1]
  · linarith only [(lt_div_iff₀ m.v.pos).mp width,
      mul_le_mul_of_nonneg_right (j.ok.trans le.2) gy.le]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
