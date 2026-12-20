module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Action
public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Degree
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-!
# Slopes and degrees along line pencils

* Moving forward one pencil step carries lower bounds; moving
  backward carries upper bounds and controls calls (factor two).
* Degrees satisfy `LinePencilDegree`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
open Sheet Arr Ob AG

variable {W : Coh} {X : Space KB}

theorem col_on (F : W.LineAction X) (l D s t) :
    F.col l D s t :ₒ F.obj l ⟶ F.obj (l+D) ⊞ F.obj (l+D) := by
  constructor <;> simp [col]

theorem row_on (F : W.LineAction X) (l D s t) :
    F.row l D s t :ₒ F.obj (l+D) ⊞ F.obj (l+D) ⟶ F.obj (l+D+D) := by
  constructor <;> simp [row]

namespace Ex

variable {F : W.LineAction X} (h : F.Ex) {l m D : AG.Line X}
include h

theorem map_iso {s} (hs : s ∈ (m-l).sects) (u : IsUnit s) :
    (F.map l m s).Iso := by
  obtain ⟨u, rfl⟩ := u
  have t := Line.inv_mem hs
  rw [neg_sub] at t
  constructor
  · apply mono_of_left_inv (g := F.map m l ↑(u⁻¹))
    rw [h.map_comp l m l hs t, Units.inv_mul, h.map_one, F.src_map]
  · apply epi_of_right_inv (g := F.map m l ↑(u⁻¹))
    rw [h.map_comp m l m t hs, Units.mul_inv, h.map_one, F.tgt_map]

theorem d_congr (e : l.pic = m.pic) : W.d (F.obj l) = W.d (F.obj m) := by
  obtain ⟨s,hs,u⟩ := Line.pic_eq.mp e
  exact W.d_iso (F.map_on ..) (h.map_iso hs u)

variable [W.Metric]

theorem slope_congr (e : l.pic = m.pic) : W.slope (F.obj l) = W.slope (F.obj m) := by
  obtain ⟨s,hs,u⟩ := Line.pic_eq.mp e
  exact W.slope_iso (h.bundle l) (F.map_on ..) (h.map_iso hs u)

variable [W.Strict]

theorem call_le (p : D.HasPencil) (l) (t : ℝ) :
    (W.slope (F.obj l)).call t ≤ 2 * (W.slope (F.obj (l+D))).call t := by
  obtain ⟨s,hs,u,hu,b⟩ := p
  have a := h.bundle (l+D)
  rw [two_mul, ← SLaw.call_add, ← W.slope_plus a a]
  exact ((W.integral_eta (h.bundle l) (a.plus a) (F.col_on ..)).tailLE
    (W.η.mono_arrT (h.shortExact l D hs hu b).mono)).callLE t

theorem upper (p : D.HasPencil) {t} (k : (W.slope (F.obj (l+D))).Upper t) :
    (W.slope (F.obj l)).Upper t := by
  have a := h.call_le p l t
  rw [k.call, mul_zero] at a
  exact (SLaw.upper_iff ..).mpr (a.antisymm (SLaw.call_nonneg ..))

theorem lower (p : D.HasPencil) {t} (k : (W.slope (F.obj l)).Lower t) :
    (W.slope (F.obj (l+D))).Lower t := by
  obtain ⟨s,hs,u,hu,b⟩ := p
  have r := F.row_on (l-D) D s u
  rw [sub_add_cancel] at r
  have a := h.bundle l
  apply (W.integral_eta (a.plus a) (h.bundle _) r).lower
    (W.η.epi_arrT (h.shortExact _ D hs hu b).epi)
  rw [W.slope_plus a a, SLaw.lower_add_iff]
  exact ⟨k,k⟩

theorem pencilDegree : LinePencilDegree (fun l => W.d (F.obj l)) where
  iso := h.d_congr
  affine l D p := by
    obtain ⟨s,hs,t,ht,b⟩ := p
    have e := W.d_shortExact (h.shortExact l D hs ht b)
    rw [(F.col_on ..).src, (F.col_on ..).tgt, (F.row_on ..).tgt, W.d_plus] at e
    rw [two_mul, e]
  backward l := by
    refine ⟨2 * (W.slope (F.obj l)).call 0, fun D p => ?_⟩
    have a := h.call_le p (l-D) 0
    rw [sub_add_cancel] at a
    rw [← (h.bundle _).slope_moment, SLaw.moment_eq]
    exact (sub_le_self _ (SLaw.put_nonneg ..)).trans a

end Ex
end OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
