module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-! Functoriality of both HN cut systems. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Cut} {s t : ℝ}

namespace Bundle
variable (h : W.Bundle A)
include h

theorem reg_hi (t) : W.Reg A (W.hi A t) := h.good.hi_reg t

theorem reg_lo (t) : W.Reg A (W.lo A t) := h.good.lo_reg t

theorem hi_le_full (t) : W.hi A t ≤ (W.η.ob A).full := (h.reg_hi t).le

theorem lo_le_full (t) : W.lo A t ≤ (W.η.ob A).full := (h.reg_lo t).le

theorem slope_Ici (t) : (W.slope A).μ.real (Set.Ici t) = len (W.hi A t) := h.fullOn.Ici t

theorem slope_Ioi (t) : (W.slope A).μ.real (Set.Ioi t) = len (W.lo A t) := h.fullOn.Ioi t

theorem lower_iff_hi : (W.slope A).Lower t ↔ W.hi A t = (W.η.ob A).full :=
  h.fullOn.lower_iff_hi

theorem upper_iff_lo : (W.slope A).Upper t ↔ W.lo A t = ⊥ :=
  h.fullOn.upper_iff_lo

end Bundle

namespace Integral
variable {f : W.G.Arr} (i : W.Integral A B f)
include i

omit [W.Metric] in
theorem score_le (hx : W.Reg A X) (hy : W.Reg B Y) (t) :
    (W.D A).score t X + (W.D B).score t Y ≤
      (W.D A).score t (X ⊓ f.comap Y) + (W.D B).score t (Y ⊔ f.map X) := by
  have e := f.gap_map ((show X ≤ f.src.full by rw [i.on.src]; exact hx.le)) Y
  rw [gap_eq_sup, sup_comm, gap_eq] at e
  obtain ⟨g,hg,rfl⟩ := i.lift
  simp only [Deg.score, D_deg]
  linear_combination W.map_supermod hg hx hy + t * e

theorem opt (hx : (W.D A).Opt t X) (hy : (W.D B).Opt t Y) :
    (W.D A).Opt t (X ⊓ f.comap Y) ∧ (W.D B).Opt t (Y ⊔ f.map X) := by
  have x : W.Reg A X := hx.1
  have y : W.Reg B Y := hy.1
  have p := i.score_le x y t
  rw [hx.2, hy.2] at p
  obtain ⟨g,hg,rfl⟩ := i.lift
  have k := x.inf (y.comap i.left hg)
  have l := y.sup (x.map i.right hg)
  have p1 := i.left.good.score_le_H t k
  have p2 := i.right.good.score_le_H t l
  exact ⟨⟨k, by linarith⟩,⟨l, by linarith⟩⟩

theorem map_hi (t) : f.map (W.hi A t) ≤ W.hi B t :=
  le_sup_right.trans (i.right.good.le_hi
    (i.opt (i.left.good.hi_opt t) (i.right.good.hi_opt t)).2)

theorem lo_le_comap (t) : W.lo A t ≤ f.comap (W.lo B t) :=
  (i.left.good.lo_le
    (i.opt (i.left.good.lo_opt t) (i.right.good.lo_opt t)).1).trans inf_le_right

theorem map_lo (t) : f.map (W.lo A t) ≤ W.lo B t :=
  Arr.map_le_iff_inf_le_comap.mpr (inf_le_left.trans (i.lo_le_comap t))

theorem tailLE (m : f.Mono) : (W.slope A).TailLE (W.slope B) := by
  intro t
  rw [i.left.slope_Ici, i.right.slope_Ici, ← m.len_map]
  · exact len_mono (i.map_hi t)
  · rw [i.on.src]; exact i.left.hi_le_full t

theorem upper (m : f.Mono) (h : (W.slope B).Upper t) : (W.slope A).Upper t := by
  rw [i.right.upper_iff_lo] at h
  rw [i.left.upper_iff_lo]
  have k := i.lo_le_comap t
  rwa [h, Arr.comap_bot, m.ker, le_bot_iff] at k

theorem lower (e : f.Epi) (h : (W.slope A).Lower t) : (W.slope B).Lower t := by
  rw [i.left.lower_iff_hi] at h
  rw [i.right.lower_iff_hi]
  have k := i.map_hi t
  rw [h, Arr.map_full i.on.src, e.im, i.on.tgt] at k
  exact le_antisymm (i.right.hi_le_full t) k

theorem zero (ha : (W.slope A).Lower t) (hb : (W.slope B).Upper s) (lt : s < t) :
    f = (W.η.ob A).zero (W.η.ob B) := by
  have k := (i.map_hi t).trans (i.right.good.lo_hi lt)
  change f.map (W.hi A t) ≤ W.lo B s at k
  rw [i.left.lower_iff_hi.mp ha, i.right.upper_iff_lo.mp hb, Arr.map_full i.on.src] at k
  exact (Arr.eq_zero_iff_im i.on).mpr (le_bot_iff.mp k)

end Integral

variable (W) in
theorem bundle_arr_zero (h : W.Bundle A) (k : W.Bundle B)
    (ha : (W.slope A).Lower t) (hb : (W.slope B).Upper s) (lt : s < t)
    {f} (hf : f :ₒ A ⟶ B) : f = A.zero B := by
  apply k.ext hf (by wt)
  rw [W.η.arr_zeroT]
  exact (W.integral_eta h k hf).zero ha hb lt

theorem Below.hi (h : W.Below A B) (t) : W.hi A t ≤ W.hi B t := by
  have p := h.map_hi t
  rwa [Ob.map_id, inf_eq_left.mpr (h.left.hi_le_full t)] at p

theorem Below.lo (h : W.Below A B) (t) : W.lo A t ≤ W.lo B t := by
  have p := h.map_lo t
  rwa [Ob.map_id, inf_eq_left.mpr (h.left.lo_le_full t)] at p

theorem Below.tailLE (h : W.Below A B) : (W.slope A).TailLE (W.slope B) :=
  h.toIntegral.tailLE (by wt)

namespace Isom
variable {f : W.G.Arr} (i : W.Isom A B f)
include i

theorem slope_eq : W.slope A = W.slope B :=
  (i.tailLE i.iso.mono).antisymm (i.inv.tailLE i.inv.iso.mono)

theorem map_hi_eq (t) : f.map (W.hi A t) = W.hi B t := by
  apply eq_of_len_eq (i.map_hi t)
  rw [i.iso.mono.len_map, ← i.left.slope_Ici, ← i.right.slope_Ici, i.slope_eq]
  rw [i.on.src]; exact i.left.hi_le_full t

theorem map_lo_eq (t) : f.map (W.lo A t) = W.lo B t := by
  apply eq_of_len_eq (i.map_lo t)
  rw [i.iso.mono.len_map, ← i.left.slope_Ioi, ← i.right.slope_Ioi, i.slope_eq]
  rw [i.on.src]; exact i.left.lo_le_full t

end Isom

variable (W) in
theorem slope_iso (h : W.Bundle A) {f} (hf : f :ₒ A ⟶ B) (i : f.Iso) :
    W.slope A = W.slope B :=
  (W.isom_eta h hf i).slope_eq

variable [W.Strict]

omit [W.Metric] in
private theorem plus_cut (P : W.C.Ob → W.G.Cut)
    (hle : ∀ {A}, W.Bundle A → P A ≤ (W.η.ob A).full)
    (mono : ∀ {A B f}, W.Integral A B f → f.map (P A) ≤ P B)
    (ha : W.Bundle A) (hb : W.Bundle B) :
    P (A ⊞ B) = (W.η.ob A).box (W.η.ob B) (P A) (P B) := by
  have k := ha.plus hb
  have aux {A B} (h : W.Bundle A) (l : W.Bundle B) {f}
      (hf : f :ₒ A ⟶ B) : (W.η.arr f).map (P A) ≤ P B :=
    mono (W.integral_eta h l hf)
  apply le_antisymm
  · apply (Ob.le_box_iff (by rw [← W.η.ob_plusT]; exact hle k)).mpr
    rw [← W.η.arr_fstT, ← W.η.arr_sndT]
    exact ⟨aux k ha (by wt), aux k hb (by wt)⟩
  · rw [Ob.box, ← W.η.arr_inlT, ← W.η.arr_inrT]
    exact sup_le (aux ha k (by wt)) (aux hb k (by wt))

variable (W)

theorem hi_plus (ha : W.Bundle A) (hb : W.Bundle B) (t) :
    W.hi (A ⊞ B) t = (W.η.ob A).box (W.η.ob B) (W.hi A t) (W.hi B t) :=
  plus_cut (fun A => W.hi A t) (fun h => h.hi_le_full t) (fun i => i.map_hi t) ha hb

theorem lo_plus (ha : W.Bundle A) (hb : W.Bundle B) (t) :
    W.lo (A ⊞ B) t = (W.η.ob A).box (W.η.ob B) (W.lo A t) (W.lo B t) :=
  plus_cut (fun A => W.lo A t) (fun h => h.lo_le_full t) (fun i => i.map_lo t) ha hb

theorem slope_plus (ha : W.Bundle A) (hb : W.Bundle B) :
    W.slope (A ⊞ B) = W.slope A + W.slope B := by
  have h (t) : (W.slope (A ⊞ B)).μ.real (Set.Ici t) =
      (W.slope A + W.slope B).μ.real (Set.Ici t) := by
    rw [(ha.plus hb).slope_Ici, W.hi_plus ha hb, SLaw.μ_add, MeasureTheory.measureReal_add_apply,
      ha.slope_Ici, hb.slope_Ici]
    exact Ob.len_box (ha.hi_le_full t) (hb.hi_le_full t)
  exact SLaw.TailLE.antisymm (fun t => (h t).le) (fun t => (h t).ge)

end OAI.NumberTheory.BSD.RADCOM.Coh
