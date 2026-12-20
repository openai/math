module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Chart

/-!
# Seeing cuts on the atlas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Atlas
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} {M : Type 1} [RankLat M]
  (D : Atlas base M)

def paint (s : Finset α) (x : W.G.Back.Cut) : M :=
  D.hor.inc s ((W.H (D.box s)).nc x)

def see (e : Chart W α) (x : W.G.Back.Cut) : M :=
  D.paint e.supp ((W.Harr e.arr).map x)

variable {x y : W.G.Back.Cut}

section
variable {s t : Finset α}

theorem paint_val (x : D.Cell s) : D.paint s x.val = D.hor.inc s x := by
  rw [paint, nc_val]

theorem paint_inf (s : Finset α) (x y : W.G.Back.Cut) :
    D.paint s (x ⊓ y) = D.paint s x ⊓ D.paint s y := by
  rw [paint, paint, paint, ← (D.hor.embed s).inf]
  congr 1
  exact NC.ext (by simp [Ob.nc, inf_inf_inf_comm])

theorem paint_up (h : s ⊆ t) (hx : x ≤ (W.H (D.box s)).full) :
    D.paint t (x * (W.H (D.box (t \ s))).full) = D.paint s x := by
  rw [show D.paint s x = D.hor.inc s ((W.H _).nc x) by rfl,
    ← D.hor.up h, ← paint_val]
  rw [show D.dir.up = D.up by rfl, D.val_up h, val_nc hx]

theorem paint_right (dj : Disjoint s t) (hx : x ≤ (W.H (D.box s)).full) :
    D.paint (s ∪ t) (x * (W.H (D.box t)).full) = D.paint s x := by
  rw [← D.paint_up (t := s ∪ t) Finset.subset_union_left hx,
    Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint dj.symm]

theorem paint_left (dj : Disjoint s t) (hy : y ≤ (W.H (D.box t)).full) :
    D.paint (s ∪ t) ((W.H (D.box s)).full * y) = D.paint t y := by
  have ap := W.apart_H (D.apart dj)
  rw [Finset.union_comm, (ap.commute_cut le_rfl hy).eq, D.paint_right dj.symm hy]

theorem paint_mul (dj : Disjoint s t) (hx : x ≤ (W.H (D.box s)).full)
    (hy : y ≤ (W.H (D.box t)).full) :
    D.paint (s ∪ t) (x * y) = D.paint s x ⊓ D.paint t y := by
  rw [← PureRects.exchange hx hy, paint_inf, D.paint_right dj hx, D.paint_left dj hy]

theorem see_std (hx : x ≤ (W.H (D.box s)).full) :
    D.see (D.std s) x = D.paint s x := by
  dsimp only [see, std]
  rw [W.Harr_id, Ob.map_id, inf_eq_left.mpr hx]

end

theorem indep {s t} (dj : Disjoint s t) (x : D.Cell s) (y : D.Cell t) :
    len (D.hor.inc s x ⊓ D.hor.inc t y) = len (D.hor.inc s x) * len (D.hor.inc t y) := by
  have h : W.H (D.box s) * W.H (D.box t) = W.H (D.box (s ∪ t)) := by
    rw [D.union dj, W.H_mul]
  have eq : D.hor.inc _ (NC.rect h x y) = D.hor.inc s x ⊓ D.hor.inc t y := by
    rw [← paint_val, NC.val_rect, D.paint_mul dj x.le y.le, paint_val, paint_val]
  rw [← eq, (D.hor.embed _).len_eq, (D.hor.embed _).len_eq, (D.hor.embed _).len_eq,
    (NC.isRect h).len]
  simp only [one_mul]

namespace Loc
open Arr

variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}
  (he : D.Loc s A e)
include he

theorem see_pre (hu : u.tgt = A.back) (x) :
    D.see (e.pre u) x = D.see e ((W.Harr u).map x) := by
  dsimp only [see, Chart.pre]
  rwₒ [W.Harr_comp, map_comp]

theorem see_mul (hd : D.Loc t B d) (dj : Disjoint s t)
    (hx : x ≤ (W.H A).full) (hy : y ≤ (W.H B).full) :
    D.see (e * d) (x * y) = D.see e x ⊓ D.see d y := by
  unfold see
  rwₒ [Chart.supp_mul, Chart.arr_mul, he.supp, hd.supp, W.Harr_mul,
    map_mul_cut, D.paint_mul dj]

theorem embed : Embed 1 (fun x : NC (W.H A) => D.see e x.val) := by
  have lem {X Y : W.G.Back.Ob} {f : W.G.Back.Arr} (on : f :ₒ X ⟶ Y)
      (i : f.Iso) : Embed 1 (fun x : NC X => Y.nc (f.map x.val)) := by
    rw [← on.src, ← on.tgt]
    convert i.ncEmbed using 1
    exact funext fun _ => NC.ext (val_nc (by wt))
  unfold see paint
  rw [he.supp]
  exact one_mul (1:ℝ) ▸ (D.hor.embed s).comp (lem (W.Harr_on he.on) (by wt))

theorem see_full : D.see e (W.H A).full = ⊤ := he.embed.top

theorem see_right (hd : D.Loc t B d) (dj : Disjoint s t)
    (hx : x ≤ (W.H A).full) :
    D.see (e * d) (x * (W.H B).full) = D.see e x := by
  rw [he.see_mul hd dj hx le_rfl, hd.see_full, inf_top_eq]

theorem see_left (hd : D.Loc t B d) (dj : Disjoint s t)
    (hy : y ≤ (W.H B).full) :
    D.see (e * d) ((W.H A).full * y) = D.see d y := by
  rw [he.see_mul hd dj le_rfl hy, he.see_full, top_inf_eq]

theorem see_mem (x) : D.see e x ∈ Set.range (D.hor.inc s) := by
  unfold see paint
  rw [he.supp]
  exact Set.mem_range_self _

theorem onto (x : D.Cell s) :
    ∃ y : NC (W.H A), D.see e y.val = D.hor.inc s x := by
  obtain ⟨u, on, -, eq⟩ := (D.loc_std s).bridge he
  rw [← paint_val, ← D.see_std x.le, eq, he.see_pre on.tgt]
  exact ⟨⟨(W.Harr u).map x.val, by wt⟩, rfl⟩

end Loc
end OAI.NumberTheory.BSD.RADCOM.C14.Atlas
