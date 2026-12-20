module

public import OAI.NumberTheory.BSD.C03.Tiles.Maps
public import OAI.NumberTheory.BSD.C03.Form.LatTensor
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
public import OAI.NumberTheory.BSD.Prob.Flags.Rect
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.Prob.Flags.Tensor

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC
variable {A : AC} [A.Tensor] {B D : A.Bundle}
  {x : F B.Cut} {y : F D.Cut} {X : B.Cut} {Y : D.Cut} {Z : (B ⊗ᵦ D).Cut}

open BarePlace.Lat in
private theorem tensor_aux {v : A.BarePlace} [v.IsMonoidal]
    {S : B.Cut → ℝ → v.Lat B} {P : B.Cut → Prop}
    {T : D.Cut → ℝ → v.Lat D} {Q : D.Cut → Prop}
    {R : (B ⊗ᵦ D).Cut → ℝ → v.Lat (B ⊗ᵦ D)}
    {W : (B ⊗ᵦ D).Cut → Prop}
    (hx : ValidLaminate S P x) (hy : ValidLaminate T Q y)
    (hz : ValidLaminate R W ((B.fiber.rect D.fiber).tensor x y))
    (step : ∀ {X Y Z}, P X → Q Y → W Z → X ⊗ₛ Y ≤ Z →
      ∀ (s t) {u : ℝ}, 0 ≤ u →
      (tile S (s-u) s X).tens (tile T (t-u) t Y) ≤ tile R (s+t-u) (s+t) Z) :
    laminate R ((B.fiber.rect D.fiber).tensor x y) =
      (laminate S x).tens (laminate T y) := by
  let z := (B.fiber.rect D.fiber).tensor x y
  symm
  apply eq_of_len_eq _ (by rw [len_tens, hx.len, hy.len, hz.len, BSD.Rect.len_tensor]; rfl)
  obtain ⟨_, b, -, hb⟩ := hx.bounded
  obtain ⟨_, d, -, hd⟩ := hy.bounded
  obtain ⟨l, _, hl, -⟩ := hz.bounded
  let u := max (b+d-l) 0
  refine hx.induct_le hb (fun L => L.tens (laminate T y) ≤ laminate R z)
    (fun h e => (tens_mono h le_rfl).trans e) ?_ ?_ ?_
  · intro _ _ h k; rw [sup_tens]; exact sup_le h k
  · intro h
    simp only [tens_shift_left] at h
    exact v.le_of_shift_forall_pos h
  intro s hs
  refine ⟨s-u, ?_⟩
  refine hy.induct_le hd (fun M => (tile S (s-u) s (cut x s)).tens M ≤ laminate R z)
    (fun h e => (tens_mono le_rfl h).trans e) ?_ ?_ ?_
  · intro _ _ h k; rw [tens_sup]; exact sup_le h k
  · intro h
    simp only [tens_shift_right] at h
    exact v.le_of_shift_forall_pos h
  intro t ht
  have hu : s+t-u ≤ l :=
    sub_le_comm.mp ((sub_le_sub_right (add_le_add hs ht) l).trans (le_max_left ..))
  exact ⟨t-u, (step (hx.good s) (hy.good t) (hz.good (s+t))
    ((B.fiber.rect D.fiber).box_le_cut_tensor ..) s t (le_max_right ..)).trans
      (hz.tile_le ((anchor_mono hu).trans hl) _)⟩

namespace BarePlace
variable (v : A.BarePlace) [v.IsMonoidal]

public theorem tens_rtile_le (hx : B.Good X) (hy : D.Good Y)
    (hz : (B ⊗ᵦ D).Good Z) (h : X ⊗ₛ Y ≤ Z)
    (s t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (v.rtile B (s-u) s X).tens (v.rtile D (t-u) t Y) ≤ v.rtile (B ⊗ᵦ D) (s+t-u) (s+t) Z := by
  simp only [rtile_eq_of_le _ _ (sub_le_self _ hu)]
  rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel]
  rw [← BarePlace.Lat.shift_tens, shift_le_shift_iff]
  refine (v.tens_embed_le ..).trans (v.embed_mono _ _ ?_)
  rw [← v.sp_cyl u B D hx, ← v.sp_cyl' u B D hy, ← v.sp_rect u B D hx hy,
    tensRight_cut, tensLeft_cut, ← Cut.tens_eq_inf]
  exact v.sp_mono u hz h

public theorem rflag_tensor (hx : v.ValidRFlag B x) (hy : v.ValidRFlag D y)
    (hz : v.ValidRFlag (B ⊗ᵦ D) ((B.fiber.rect D.fiber).tensor x y)) :
    v.rflag (B ⊗ᵦ D) ((B.fiber.rect D.fiber).tensor x y) =
      (v.rflag B x).tens (v.rflag D y) :=
  tensor_aux hx hy hz (fun hX hY hZ => v.tens_rtile_le hX hY hZ)

end BarePlace

namespace Place
variable (v : A.Place)

public theorem tens_tile_le (h : X ⊗ₛ Y ≤ Z)
    (s t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (v.tile B (s-u) s X).tens (v.tile D (t-u) t Y) ≤ v.tile (B ⊗ᵦ D) (s+t-u) (s+t) Z := by
  simp only [tile_eq_of_le _ _ (sub_le_self _ hu)]
  rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel]
  rw [← BarePlace.Lat.shift_tens, shift_le_shift_iff]
  refine (v.tens_embed_le ..).trans (v.embed_mono _ _ ?_)
  rw [← v.spec_cyl, ← v.spec_cyl', ← v.spec_rect,
    tensRight_cut, tensLeft_cut, ← Cut.tens_eq_inf]
  exact v.spec_mono u _ h

public theorem flag_tensor (hx : v.ValidFlag B x) (hy : v.ValidFlag D y)
    (hz : v.ValidFlag (B ⊗ᵦ D) ((B.fiber.rect D.fiber).tensor x y)) :
    v.flag (B ⊗ᵦ D) ((B.fiber.rect D.fiber).tensor x y) =
      (v.flag B x).tens (v.flag D y) :=
  tensor_aux hx hy hz (fun _ _ _ => v.tens_tile_le)

public theorem validFlag_tensor [A.TorsionComplete] (hx : v.ValidFlag B x)
    (hy : v.ValidFlag D y) :
    v.ValidFlag (B ⊗ᵦ D) ((B.fiber.rect D.fiber).tensor x y) :=
  v.validFlag (BSD.Rect.capped_tensor _ hx.bounded hy.bounded)

public theorem flag_tensor' [A.TorsionComplete] (hx : v.ValidFlag B x)
    (hy : v.ValidFlag D y) :
    v.flag (B ⊗ᵦ D) ((B.fiber.rect D.fiber).tensor x y) =
      (v.flag B x).tens (v.flag D y) :=
  v.flag_tensor hx hy (v.validFlag_tensor hx hy)

end Place
end OAI.NumberTheory.BSD.AC
