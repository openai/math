module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Range
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD

/-! Common widths and literal packets -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

variable {n d : ℕ} {p : Fin d → Post n} {a c : ℚ}

lemma vw_dp (ha : 0 < a) : (vw d a).DP (Y d) :=
  yWidth_dp fun _ => ha

lemma vw_diag (a : ℚ) {i} (hi : i ∈ Y d) : (vw d a).diagonal i = a := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
  exact diagonal_yWidth _ _

lemma z_valid (p : Fin d → Post n) : (zFrame p).Valid :=
  (apart_frames p).left

variable (hp : Spread p)
include hp

lemma card_zs : (zs p).card = d := by
  rw [zs, ← mate_image, Finset.card_image_iff.mpr (mate_inj hp), card_Y]

lemma hw_dp (hc : 0 < c) : (hw p c).DP (zs p) :=
  zWidth_dp hp fun _ => hc

lemma hw_eq (c : ℚ) : hw p c = c • HMat.diagId (zs p) := by
  rw [zs, ← marks_Zs]
  exact diagWidth_const (marks_valid hp).z c

lemma hw_diag (c : ℚ) {i} (hi : i ∈ zs p) : (hw p c).diagonal i = c := by
  obtain ⟨j,hj,rfl⟩ := (mate_bij hp).surjOn hi
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
  exact diagonal_zWidth hp _ _

variable {T : Tower} [T.CoreBridge] {D : Coh} [D.Coords] (M : Mix T D n) [M.Core]

omit hp in
lemma literal (p : Fin d → Post n) (c : ℚ) :
    M.obj (zFrame p) (hw p c) = D.horiz T.E (hw p c) :=
  M.obj_marker (z_valid p) rfl _

variable [T.Laws] [M.Energy] [M.Transfer] [MarkerAPI]

lemma literal_packet (hc : 0 < c) {i} (hi : i ∈ zs p) :
    M.hpacket (zFrame p) (hw p c) i = D.hdy T.E .E (hw p c) i :=
  M.hpacket_marker (z_valid p) rfl (hw_dp hp hc) hi

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
