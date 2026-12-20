module

public import OAI.NumberTheory.BSD.C05.Grid.Sect.Limit
public import OAI.NumberTheory.BSD.C05.Grid.Sect.DTest
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Topology
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.C05.Grid.Sect.TestTransfer

public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Function Filter Topology

namespace OAI.NumberTheory.BSD.C05

/-- A finite test approximation of section volumes. -/
structure SectionTower {ι : Bool → Type} [∀ b, Finite (ι b)] (f : DFace ι) where
  test : ℕ → DTest ι
  c : ℝ
  c_pos : 0 < c
  deg : ℕ
  tendsto_vol {M : MarkAlg} {C : Stage} [C.Full] {k : C.Scalars Kalg}
      {d : GDiag M ι C} {m : ℝ} (hd : d.Grid k m) (W : DWidth ι) :
    Tendsto (fun n => (test n).vol d W) atTop (𝓝 (d.vol f W))
  le_test {M : MarkAlg} {C : Stage} [C.Full] {k : C.Scalars Kalg}
      {d : GDiag M ι C} {m : ℝ} (hd : d.Grid k m)
      {n : ℕ} {W : DWidth ι} (hle : ‖W‖ ≤ n) :
    d.vol f W ≤ (test n).vol d W
  bound {M : MarkAlg} {C : Stage} [C.Full] {k : C.Scalars Kalg}
      {d : GDiag M ι C} {m : ℝ} (hd : d.Grid k m) (n : ℕ) (W : DWidth ι) :
    (test n).vol d W ≤ m * (c * (1 + ‖W‖)^deg)

class SectionAPI : Prop where
  has {ι : Bool → Type} [∀ b, Finite (ι b)] {M : MarkAlg} {C : Stage}
      [C.Full] {k : C.Scalars Kalg} {d : GDiag M ι C} {m : ℝ}
      (hd : d.Grid k m) : d.HasSections
  eval {ι : Bool → Type} [∀ b, Finite (ι b)] {M : MarkAlg} {C : Stage}
      [C.Full] {k : C.Scalars Kalg} {d : GDiag M ι C} {m : ℝ}
      (hd : d.Grid k m) {f p : DFace ι} {W} (hp : f.Large W p) :
    Injective (d.seval ⟨p, hp.point.tiny⟩ hp.le W)
  exists_tower {ι : Bool → Type} [∀ b, Finite (ι b)]
      (f : DFace ι) : Nonempty (SectionTower f)

variable {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg} {m : ℝ}
variable {f g p : DFace ι} {W : DWidth ι}

def DFace.tower [SectionAPI] (f : DFace ι) : SectionTower f :=
  (SectionAPI.exists_tower f).some

namespace Rep

-- As in ShaFiniteness.Bundle.Stage.Transport.
private theorem surj [C.Strict] {X Y : C.Obj} {a : X ⟶ₒ Y} (hi : Injective a)
    (he : X.vol = Y.vol) : Surjective a := by
  refine Obj.Hom.range_eq_top.mp (HeckeWeil.AR.eq_of_len_eq le_top ?_)
  rw [← Obj.Hom.map_top, Obj.Hom.len_map_of_injective hi]
  exact he

section

variable {ok : DFace ι → Prop} {d : Diagram M ι ok C}
variable (hd : d.Grid k m)

include hd

theorem Grid.subsingleton_cell [C.Strict]
    (f : {f // ok f}) (hz : f.val.cap W = 0) :
    Subsingleton (d.cell f W) :=
  Obj.vol_eq_zero.mp (by rw [hd.vol, hz, mul_zero])

theorem Grid.res_injective_of_cut [C.Strict] (f g : {f // ok f}) {w t}
    (hc : f.val.Cuts g.val w t)
    (hz : f.val.cap (W - t • w.cost) = 0) :
    Injective (d.res (f := f) (g := g) hc.le W) := by
  rw [← Obj.Hom.ker_eq_bot, ← (hd.cut f g hc (sub_add_cancel W _)).exact.range]
  refine le_bot_iff.mp (Obj.Hom.map_le.mpr fun x _ => Obj.Cut.mem_bot.mpr ?_)
  rw [(hd.subsingleton_cell f hz).allEq x 0, map_zero]

end

section

variable {D : FDiag M ι C} (hd : D.Grid k m)

include hd

/-- Restriction to tiny faces is a grid. -/
theorem Grid.grid_tiny : D.tiny.Grid k m :=
  hd.restrictFaces _

local notation "⟪" f "⟫" => Subtype.mk (p := fun _ => True) f trivial

/-- On a grid with cells at all faces, restriction to a large point is monic. -/
theorem Grid.res_injective_large [C.Strict] (hp : f.Large W p) :
    Injective (D.res (f := ⟪f⟫) (g := ⟪p⟫) hp.le W) := by
  let P (g) := ∃ h : ⟪g⟫ ≤ ⟪p⟫, Injective (D.res h W)
  refine (hp.descend P ⟨le_rfl, ?_⟩ ?_).choose_spec
  · rw [res_refl]
    exact injective_id
  rintro f g w t hc hz ⟨hle, hi⟩
  have h : ⟪f⟫ ≤ ⟪g⟫ := hc.le
  refine ⟨h.trans hle, ?_⟩
  rw [D.res_trans h hle]
  exact hi.comp (hd.res_injective_of_cut _ _ hc hz)

end

variable {d : GDiag M ι C}

theorem rvol_nonneg (d : GDiag M ι C) (f W) : 0 ≤ d.rvol f W :=
  div_nonneg (d.vol_nonneg f W) (f.cap_nonneg W)

namespace Grid

variable [SectionAPI] [C.Full]

section

variable (hd : d.Grid k m)
include hd

theorem hasSections : d.HasSections :=
  SectionAPI.has hd

theorem fullAt_tiny (hf : f.Tiny) : d.FullAt m f :=
  hd.hasSections.fullAt_tiny hd hf

theorem eval_injective (hp : f.Large W p) :
    Injective (d.seval ⟨p, hp.point.tiny⟩ hp.le W) :=
  SectionAPI.eval hd hp

theorem vol_le (f W) : d.vol f W ≤ m * f.cap W := by
  refine DFace.le_mul_cap_of_large hd.nonneg fun p hp => ?_
  refine (Obj.Hom.vol_le_of_injective (hd.eval_injective hp)).trans_eq ?_
  rw [hd.vol, hp.point.cap]

theorem deficit_nonneg (f W) : 0 ≤ d.deficit m f W :=
  sub_nonneg.mpr (hd.vol_le f W)

theorem vol_zero (h : f.cap W = 0) : d.vol f W = 0 :=
  le_antisymm (by simpa only [h, mul_zero] using hd.vol_le f W) (d.vol_nonneg f W)

theorem subsingleton_sect_of_zero (h : f.cap W = 0) :
    Subsingleton (d.sect f W) :=
  Obj.vol_eq_zero.mp (hd.vol_zero h)

theorem rvol_mul_cap (f W) : d.rvol f W * f.cap W = d.vol f W := by
  by_cases hz : f.cap W = 0
  · rw [hz, mul_zero, hd.vol_zero hz]
  · exact div_mul_cancel₀ _ hz

theorem rvol_le (f W) : d.rvol f W ≤ m := by
  rcases (f.cap_nonneg W).eq_or_lt with hz | hp
  · rw [Rep.rvol, ← hz, div_zero]
    exact hd.nonneg
  · exact (div_le_iff₀ hp).mpr (hd.vol_le f W)

/-- At a critical completion, evaluation bijective iff no deficit. -/
theorem eval_bijective_iff (hp : f.Critical W p) :
    Bijective (d.seval ⟨p, hp.point.tiny⟩ hp.le W) ↔ d.vol f W = m * f.cap W := by
  rw [hp.cap_eq, ← hd.vol ⟨p, hp.point.tiny⟩ W]
  have hi := hd.eval_injective hp.large
  exact ⟨Obj.Hom.vol_eq, fun he => ⟨hi, surj hi he⟩⟩

theorem eval_bijective (hp : f.Critical W p) (hf : d.FullAt m f) :
    Bijective (d.seval ⟨p, hp.point.tiny⟩ hp.le W) :=
  (hd.eval_bijective_iff hp).mpr (hf W)

/-- Monicity of restriction between section objects, through a large point. -/
theorem sections_res_injective {f g : {_x : DFace ι // True}}
    (h : f ≤ g) (hp : f.val.Large W p) (hg : g.val ≤ p) :
    Injective (d.sections.res h W) := by
  intro x y he
  apply hd.eval_injective hp
  rw [← d.eval_res_apply h _ hg W, ← d.eval_res_apply h _ hg W, he]

end

/-! ## Fullness -/

section

variable {D : FDiag M ι C} (hd : D.Grid k m)
include hd

theorem injective_lift_id :
    (hd.grid_tiny.hasSections.lift D.tiny.id).Injective := by
  rintro ⟨f, W⟩ x y he
  obtain ⟨p, hp⟩ := f.val.exists_large W
  apply hd.res_injective_large hp
  have h := congrArg (D.tiny.seval ⟨p, hp.point.tiny⟩ hp.le W) he
  rwa [HasSections.eval_lift_apply _ _ f, HasSections.eval_lift_apply _ _ f] at h

/-- An all-faces grid gives a tiny-faces grid full at every face. -/
theorem fullAt (f) : D.tiny.FullAt m f := by
  intro W
  refine (hd.grid_tiny.vol_le f W).antisymm ?_
  rw [← hd.vol ⟨f,trivial⟩ W]
  exact Obj.Hom.vol_le_of_injective (hd.injective_lift_id ⟨⟨f,trivial⟩,W⟩)

theorem bijective_lift_id :
    (hd.grid_tiny.hasSections.lift D.tiny.id).Bijective := by
  intro i
  exact ⟨hd.injective_lift_id i, surj
    (hd.injective_lift_id i)
    ((hd.vol i.face i.width).trans (hd.fullAt i.face.val i.width).symm)⟩

end

/-! ## Postcomposition -/

variable {D : Stage} [D.Full] {F : AddFun C D} [F.Exact] {s m' : ℝ} {k' : D.Scalars Kalg}
variable (hd : d.Grid k m) (hp : (d.post F).Grid k' m')

include hd hp

theorem vol_post_of_scales (hs : F.Scales s) (f W) :
    (d.post F).vol f W = s * d.vol f W :=
  tendsto_nhds_unique (f.tower.tendsto_vol hp W)
    (((f.tower.tendsto_vol hd W).const_mul s).congr (fun n =>
      ((f.tower.test n).vol_post_of_scales d W F hs).symm))

theorem vol_post [F.Vol] (f W) :
    (d.post F).vol f W = d.vol f W :=
  tendsto_nhds_unique (f.tower.tendsto_vol hp W)
    ((f.tower.tendsto_vol hd W).congr (fun n =>
      ((f.tower.test n).vol_post d W F).symm))

theorem postSect_bijective [F.Scaling] : (d.postSect F hp.hasSections).Bijective := by
  obtain ⟨s, hs⟩ := F.exists_scales
  rintro ⟨f,W⟩
  obtain ⟨p, h⟩ := f.val.exists_large W
  have hi := d.postSect_injective F hp.hasSections (hd.eval_injective h)
  exact ⟨hi, surj hi ((hs.vol_obj _).trans
    (hd.vol_post_of_scales hp hs f.val W).symm)⟩

end Grid

end Rep
end OAI.NumberTheory.BSD.C05
