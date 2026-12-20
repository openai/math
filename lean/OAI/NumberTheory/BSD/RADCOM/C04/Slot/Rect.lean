module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Scene
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Bin
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Rectangles in the scene

They respect inclusions by subbox and duration, and all available
crossings between packets. Horizontal splitting is direct sum.
Their radix images obey a prefix bound from lower depth; the loss
of length is exactly a shortfall, hence subject to two bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Overlap.Scene

open Sheet Table Arr Coh
variable {W : Coh} [W.Here] (s : Scene W)

/-- Full-duration crossing available (if in the upgrade,
require subbox inclusion). -/
def Sees (B : Box) : Prop :=
  B ≤ s.M ∨ (s.F.WeakRF s.P ∧ Box.Cross s.p s.D s.M B)

theorem sees_self : s.Sees s.M := .inl le_rfl

def readout (B : Box) (d w : ℝ) : W.C.Arr :=
  s.F.cross s.p d s.M B w ⊚ s.pl.down s.D d (s.F.S s.M w)

@[wt] theorem src_readout (B d w) : (s.readout B d w).src = s.room w := by
  unfold readout; wt

@[wt] theorem tgt_readout (B d w) : (s.readout B d w).tgt = s.pl.red d (s.F.S B w) := by
  unfold readout; wt

def rect (B : Box) (d w : ℝ) : s.L w :=
  L.of (s.readout B d w).ker (by wt)

abbrev pref (d w : ℝ) : s.L w := s.rect s.M d w

theorem cut_rect (B d w) : (s.rect B d w).cut = (s.readout B d w).ker := rfl

variable {s} {B A : Box} {d e : ℝ}

theorem cut_pref (p : 0 ≤ d) (h : d ≤ s.D) (w) :
    (s.pref d w).cut = s.pl.power d (s.room w) := by
  rwₒ [pref, cut_rect, readout, s.ok.cross_self s.good p, id_comp, s.pl.ker_down]

theorem pref_mono (p : 0 ≤ d) (de : d ≤ e) (h : e ≤ s.D) (w) :
    s.pref d w ≤ s.pref e w := by
  rw [L.le_iff, cut_pref p (de.trans h), cut_pref (p.trans de) h]
  exact s.pl.power_anti p de _

@[simp] theorem pref_zero (s : Scene W) (w) : s.pref 0 w = ⊥ :=
  L.ext (by rw [cut_pref le_rfl s.nn, s.pl.power_zero, L.cut_bot])


theorem eq_of_ge {s : Scene W} {w} {x y : s.L w}
    (le : x ≤ y) (ge : s.wtL y ≤ s.wtL x) : x = y :=
  by_contra fun ne ↦ (s.strict (le.lt_of_ne ne)).not_ge ge

namespace Sees
variable (b : s.Sees B)
include b

theorem mono (ha : A ≤ B) : s.Sees A :=
  b.elim (fun le ↦ .inl (ha.trans le))
    (fun h ↦ .inr ⟨h.1,h.2.right ha⟩)

variable (p : 0 ≤ d) (le : d ≤ s.D)
include p le

private theorem seen :
    s.F.IsCross s.p d s.M B (s.F.cross s.p d s.M B) ∧
    ∀ w, (s.F.cross s.p d s.M B w).Epi := by
  rcases b with h|⟨g,h⟩
  · rw [s.ok.cross_unique s.good p (s.ok.isCross_res _ _ h)]
    exact ⟨s.ok.isCross_res _ _ h, fun w ↦ s.ok.localEpi_res s.good h w d p⟩
  exact ⟨g.isCross s.good p (h.mono le), g.epi_cross s.good p (h.mono le)⟩

theorem epi_readout (w) : (s.readout B d w).Epi :=
  ((b.seen p le).2 w).comp (s.pl.epi_down ..) (by wt)

/-- Prefix slicing. -/
theorem rect_eq (w) : s.rect B d w = s.rect B s.D w ⊓ s.pref d w := by
  have h := (b.seen s.nn le_rfl)
  have red := congrFun (s.ok.cross_unique s.good p (h.1.red s.valid p le)) w
  apply L.ext
  rwₒ [L.cut_inf, cut_pref p le, cut_rect, cut_rect, readout, readout,
    s.pl.down_self, comp_id, red,
    ← s.pl.down_nat d (s.F.cross_on ..), ker_comp, s.pl.ker_down,
    ← s.pl.map_power_of_epi d (s.F.cross_on ..) (h.2 w), comap_map,
    inf_of_le_left]

theorem wtL_rect (w) : s.wtL (s.rect B d w) = s.F.ρ * B.mass * d := by
  rw [s.wtL_of_ker (s.src_readout ..) (s.cut_rect ..), (b.epi_readout p le w).im,
    tgt_readout, W.charge_full, s.pl.d_red p (s.ok.bundle_S ..),
    W.place_weight, s.ok.rank_S]
  ring

private theorem readout_comp {m} (h : s.F.IsCross s.p d B A m) (w) :
    s.readout A d w = m w ⊚ s.readout B d w := by
  rw [readout, readout, congrFun (s.ok.cross_unique s.good p
    (h.comp (b.seen p le).1)) w, comp_assoc]

theorem rect_nest (ha : A ≤ B) (w) : s.rect A d w ≤ s.rect B d w := by
  rw [L.le_iff, cut_rect, cut_rect,
    b.readout_comp p le (s.ok.isCross_res _ _ ha)]
  exact ker_le_ker_comp ..

theorem rect_cross (g : s.F.WeakRF s.P) (ha : Box.Cross s.p d B A) (w) :
    s.rect A d w ≤ s.rect B d w := by
  rw [L.le_iff, cut_rect, cut_rect,
    b.readout_comp p le (g.isCross s.good p ha)]
  exact ker_le_ker_comp ..

omit p le in
theorem rect_longer (pd : 0 ≤ d) (de : d ≤ e) (le : e ≤ s.D) (w) :
    s.rect B d w ≤ s.rect B e w := by
  rw [b.rect_eq pd (de.trans le), b.rect_eq (pd.trans de) le]
  exact inf_le_inf le_rfl (pref_mono pd de le w)

omit p le in
theorem rect_mono (ha : A ≤ B) (pd : 0 ≤ d) (de : d ≤ e) (le : e ≤ s.D) (w) :
    s.rect A d w ≤ s.rect B e w :=
  (b.rect_nest pd (de.trans le) ha w).trans (b.rect_longer pd de le w)

theorem rect_bin {X Y} (bin : B.Bin X Y) (w) :
    s.rect B d w = s.rect X d w ⊔ s.rect Y d w ∧
    s.rect X d w ⊓ s.rect Y d w = ⊥ := by
  have ker0 : (s.pl.redArr d (s.F.res B X w)).ker ⊓
      (s.pl.redArr d (s.F.res B Y w)).ker = ⊥ := by
    unfold Coh.Place.redArr
    rwₒ [← Ob.ker_mul_pair]
    exact (s.ok.localIso_res_pair s.good bin w d p).mono.ker
  have split : s.rect B d w = s.rect X d w ⊔ s.rect Y d w := by
    apply L.ext
    rwₒ [L.cut_sup, cut_rect, cut_rect, cut_rect,
      b.readout_comp p le (s.ok.isCross_res _ _ bin.left),
      b.readout_comp p le (s.ok.isCross_res _ _ bin.right),
      ker_comp, ker_comp, ← comap_inf, ker0, comap_bot]
  refine ⟨split, (eq_of_ge bot_le ?_).symm⟩
  have k := s.wtL_val (s.rect X d w) (s.rect Y d w)
  rw [← split, b.wtL_rect p le, (b.mono bin.left).wtL_rect p le,
    (b.mono bin.right).wtL_rect p le, bin.mass] at k
  rw [wtL_bot]
  linarith only [k]

private theorem readout_slope (u v) :
    s.readout B d v ⊚ s.slopeArr u v =
      s.pl.redArr d ((s.F.slot B).rad s.p u v) ⊚ s.readout B d u := by
  rw [readout, readout, slopeArr, comp_assoc,
    s.pl.down_redArr p le ((s.valid.slot _).rad ..),
    ← comp_assoc, (b.seen p le).1.rad, comp_assoc]

theorem cut_move_rect (u v) :
    (s.move u (s.rect B d v)).cut =
      (s.pl.redArr d ((s.F.slot B).rad s.p u v) ⊚ s.readout B d u).ker := by
  rwₒ [cut_move, cut_rect, ← ker_comp, b.readout_slope p le]

theorem drop_rect (u v) :
    s.wtL (s.rect B d v) - s.wtL (s.move u (s.rect B d v)) =
      s.pl.shortfall d ((s.F.slot B).rad s.p u v) := by
  rwₒ [s.wtL_of_ker _ (b.cut_move_rect p le u v), (b.epi_readout p le u).im_comp,
    s.wtL_of_ker (s.src_readout ..) (s.cut_rect ..), (b.epi_readout p le v).im,
    tgt_readout, W.charge_full, s.pl.shortfall_eq ((s.valid.slot _).rad ..).tgt]

theorem move_rect (u v) : s.move u (s.rect B d v) ≤ s.rect B d u := by
  rw [L.le_iff, b.cut_move_rect p le, cut_rect]
  exact ker_le_ker_comp ..

theorem move_rect_pref {u v} (uv : u ≤ v) (q : 0 ≤ e) (eD : e ≤ s.D)
    (depth : d-e ≤ B.lowDepth s.p (v-u)) :
    s.move u (s.rect B d v) ≤ s.pref e u := by
  rcases le_total d e with de|ed
  · apply (b.move_rect p le ..).trans
    rw [b.rect_eq p le]
    exact inf_le_right.trans (pref_mono p de eD u)
  have pow := s.pl.im_up (sub_nonneg.mpr ed) (sub_le_self d q) (s.F.S B u)
  rw [sub_sub_cancel] at pow
  rwₒ [L.le_iff, cut_pref q eD, b.cut_move_rect p le, ker_comp, ← Arr.map_le_iff_le_comap,
    s.pl.map_power_of_epi e ⟨s.src_readout .., s.tgt_readout ..⟩ (b.epi_readout p le u), ← pow,
    ← Arr.map_eq_bot_iff, ← im_comp, ← s.pl.up_redArr _ _ ((s.valid.slot B).rad ..),
    s.lower.red_zero s.valid uv (sub_nonneg.mpr ed) depth, s.pl.shiftArr_zero_arr, comp_zero,
    Ob.im_zero]

end Sees
end OAI.NumberTheory.BSD.RADCOM.C04.Overlap.Scene
