module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Central
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence

/-!
# Patching the short histories

Paper II A16. Given agreement in the belt we produce global fields.
Use an internal smooth cutoff to preserve the representability
of fields. Check markings and local laws on a cover.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ThroughLayer.Segment
open Analysis.AsymptoticField FiberEquations ChamberSolution
open scoped FastPack FastEnds

variable [Scale]

/-! ## Exact fields -/

section
variable [EmissionCurve] (s : Segment)

public def paste (a b : s.Tale) : s.Tale :=
  let w := s.weaken s.switch
  Story.ofParts (fun j => a.base j + w * (b.base j - a.base j))
    (fun j => a.cell j + s.page.lift w * (b.cell j - a.cell j))

public theorem paste_disc {a b : 𝓡 → s.Tale} (h : Disc a) (k : Disc b) :
    Disc (fun z => s.paste (a z) (b z)) := by
  obtain ⟨hc, hb⟩ := Story.disc_iff.mp h
  obtain ⟨kc, kb⟩ := Story.disc_iff.mp k
  rw [Story.disc_iff]
  simp only [paste, Story.cell_ofParts, Story.base_ofParts]
  exact ⟨fun j => (hc j).add ((Disc.const _).mul ((kc j).sub (hc j))),
    fun j => (hb j).add ((Disc.const _).mul ((kb j).sub (hb j)))⟩

theorem ev_switch {x} (hx : x ∈ s.skin.dom) :
    s.page.ev x (s.weaken s.switch) = s.switch x := weaken_apply _ hx

public structure Pasted (t a b : s.Tale) : Prop where
  mid : s.Seq (s.zone Mid) t a
  ends : s.Seq (s.zone Ends) t b

variable [Params] [EmissionCurve.Props] [FarApart]

theorem rule {R : Type} [CommRing R] {f : R →+* 𝓒} {w a b : R} {x}
    (hx : x ∈ s.skin.dom) (hw : f w = s.switch x)
    (h : x ∈ s.zone Belt → f a = f b) :
    (Mid x.1.2 → f (a + w * (b - a)) = f a) ∧
    (Ends x.1.2 → f (a + w * (b - a)) = f b) := by
  rw [map_add, map_mul, map_sub, hw]
  by_cases m : Mid x.1.2
  · by_cases t : Ends x.1.2
    · rw [h ⟨hx, m, t⟩, sub_self, mul_zero, add_zero]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [s.switch_zero hx t, zero_mul, add_zero]
      exact ⟨fun _ => rfl, fun e => (t e).elim⟩
  · rw [s.switch_one hx m, one_mul, add_sub_cancel]
    exact ⟨fun e => (m e).elim, fun _ => rfl⟩

public theorem pasted [PagesTheory] {a b} (h : s.Seq (s.zone Belt) a b) :
    s.Pasted (s.paste a b) a b := by
  refine ⟨.of_all ?cell ?base, .of_all ?cell' ?base'⟩
  case' cell | cell' =>
    intro j x hx B i y hy q hq
    rw [paste, Story.cell_ofParts]
    have r := s.rule hx.1
      ((Page.lev_lift _ B i hx.1 hy hq).trans (s.ev_switch hx.1))
      (fun e => h.cell j x e B i y hy q hq)
  case' base | base' =>
    intro j x hx
    rw [paste, Story.base_ofParts]
    have r := s.rule hx.1 (s.ev_switch hx.1) (h.base j x)
  case cell | base => exact r.1 hx.2
  case cell' | base' => exact r.2 hx.2

end

/-! ## Local transfer of markings -/

section
variable [EmissionCurve] [Skyline] {s : Segment}

/-- Match to a marked piece, respecting copies in periodic variables. -/
structure Match (t : s.Tale) (x : Face) where
  story : s.Tale
  mark : s.Markings story
  zone : Set Face
  op : IsOpen zone
  mem : x ∈ zone
  full {y} : y ∈ s.skin.dom → bar y.1.2 = bar x.1.2 → y ∈ zone
  same : SameStory zone t story

variable {t : s.Tale}

theorem Match.cell {x} (w : Match t x) {y} (j b i)
    (hy : y ∈ s.flimsy.qSlab.dom) (e : bar y.1.1.1.2 = bar x.1.2) :
    t.cell j b i y = w.story.cell j b i y :=
  w.same.cell j _ (w.full hy.1.1 e) b i _ hy.1.2 _ hy.2

section
variable (h : ∀ x ∈ s.skin.dom, Nonempty (Match t x))
include h

theorem cell_bound {M : ℝ} (hM : 0 ≤ M) (j)
    (bnd : ∀ a, s.Markings a → ‖a.cell j‖ ≤ M) : ‖t.cell j‖ ≤ M := by
  rw [bulk_bound hM]
  intro b i x hx
  obtain ⟨w⟩ := h _ hx.1.1
  rw [w.cell j b i hx rfl]
  exact (bulk_bound hM).mp (bnd _ w.mark) _ _ _ hx

theorem poised [Params] [EmissionCurve.Props] (j b i) :
    Scroll.Poised (t.cell j b i) where
  real := TrigonometricField.ext fun x hx => by
    obtain ⟨w⟩ := h _ hx.1.1
    rw [TrigonometricField.star_apply, w.cell j b i hx rfl, ← TrigonometricField.star_apply,
      (w.mark.poised.cell j b i).real]
  periodic := by
    intro x hx hy
    obtain ⟨w⟩ := h _ hx.1.1
    rw [w.cell j b i hx rfl, w.cell j b i hy]
    · exact (w.mark.poised.cell j b i).periodic hx hy
    · change bar (Frame.z (x + EmissionCurve.per • Frame.ez)) = _
      rw [map_add, map_smul, Frame.z_ez, smul_eq_mul, mul_one, bar,
        cbar_periodic EmissionCurve.per_pos.le]
      rfl
  angular := by
    intro x hx hy
    obtain ⟨w⟩ := h _ hx.1.1
    rw [w.cell j b i hx rfl, w.cell j b i hy]
    · exact (w.mark.poised.cell j b i).angular hx hy
    · change bar (x.1.1.1.2 + 0) = _
      rw [add_zero]

theorem size : ‖t‖ ≤ scalePowerNorm 100 := by
  rw [Story.norm_le_iff]
  refine ⟨fun j => cell_bound h (Real.exp_pos _).le j
    (fun a m => (a.norm_cell j).trans m.size), fun j => TrigonometricField.norm_le (fun x hx => ?_)⟩
  obtain ⟨w⟩ := h _ hx
  rw [w.same.base j _ w.mem]
  exact (TrigonometricField.norm_apply_le ..).trans ((w.story.norm_base j).trans w.mark.size)

theorem transfer [Params] [EmissionCurve.Props] : s.Markings t where
  poised := .of_all (poised h) (fun j => TrigonometricField.ext fun x hx => by
    obtain ⟨w⟩ := h _ hx
    rw [TrigonometricField.star_apply,
      w.same.base j _ w.mem, ← TrigonometricField.star_apply, w.mark.poised.base])
  size := size h
  narrow := cell_bound h (Real.exp_pos _).le .h (fun _ m => m.narrow)
  rim i x hx := by
    obtain ⟨w⟩ := h _ hx
    refine (w.mark.rim i x hx).congr ?_
    filter_upwards [w.op.mem_nhds w.mem]
    exact w.same.base (.h i)
  quiet b i _ hx := by
    obtain ⟨w⟩ := h _ hx.1.1
    exact fun r => (w.cell .w b i hx rfl).trans (w.mark.quiet b i hx r)
  marker b i _ hx := by
    obtain ⟨w⟩ := h _ hx.1.1
    exact fun r u => (w.cell .w b i hx rfl).trans (w.mark.marker b i hx r u)

end

public theorem Pasted.markings [Params] [EmissionCurve.Props] {a b} (h : s.Pasted t a b)
    (ha : s.Markings a) (hb : s.Markings b) : s.Markings t := by
  refine transfer ?_
  intro x hx
  rcases mid_or_ends x.1.2 with e | e
  · refine ⟨⟨a, ha, _, s.open_mid, ⟨hx, e⟩, ?_, fld_storyEq_iff.mp h.mid⟩⟩
    exact fun hy k => ⟨hy, by rw [Mid, k]; exact e⟩
  · refine ⟨⟨b, hb, _, s.open_ends, ⟨hx, e⟩, ?_, fld_storyEq_iff.mp h.ends⟩⟩
    exact fun hy k => ⟨hy, by rw [Ends, k]; exact e⟩

end

/-! ## Exact gluing of the film laws -/

section
variable [EmissionCurve] {s : Segment}

theorem cover : s.skin.dom ⊆ s.zone Mid ∪ s.zone Ends :=
  fun _ hx => (mid_or_ends _).imp (fun e => ⟨hx, e⟩) (fun e => ⟨hx, e⟩)

variable {a b t : s.Tale}

public theorem Pasted.seam {seed} (h : s.Pasted t a b)
    (ha : s.Seq (s.zone Mid ∩ s.overlap) a seed)
    (hb : s.Seq (s.zone Ends ∩ s.overlap) b seed) : s.Seq s.overlap t seed :=
  (((h.mid.mono Set.inter_subset_left).trans ha).union
    ((h.ends.mono Set.inter_subset_left).trans hb)).mono fun _ hx =>
      (cover hx.1).imp (fun e => ⟨e, hx⟩) (fun e => ⟨e, hx⟩)

theorem patch_mid : s.page.Patch (s.zone Mid) := ⟨s.open_mid, fun _ hx => hx.1⟩

theorem patch_ends : s.page.Patch (s.zone Ends) := ⟨s.open_ends, fun _ hx => hx.1⟩

variable [PagesTheory]

public theorem Pasted.plays {wire} (h : s.Pasted t a b)
    (ha : s.Plays (s.zone Mid) wire a) (hb : s.Plays (s.zone Ends) wire b) :
    s.Plays s.skin.dom wire t :=
  ((ha.congr patch_mid .refl .refl h.mid.symm).union
    (hb.congr patch_ends .refl .refl h.ends.symm)).mono cover

theorem touch_congr {z m n i} (ha : s.Touch z a m i)
    (hz : s.page.Patch z) (la : s.Low a) (lt : s.Low t)
    (h : s.Seq z a t) (e : s.Aeq z m n) : s.Touch z t n i :=
  Column.traces_congr hz .refl (la.rim i) (lt.rim i) (h.rim i)
    (weaken_airEq hz.sub (e i)) ha

public theorem Pasted.touch {m n i} (h : s.Pasted t a b)
    (cross : s.Crossed a m b n) (la : s.Low a) (lb : s.Low b) (lt : s.Low t)
    (ha : s.Touch (s.zone Mid) a m i) :
    s.Touch s.skin.dom t n i :=
  ((touch_congr ha patch_mid la lt h.mid.symm cross.mid).union
    (touch_congr (cross.ends i) patch_ends lb lt h.ends.symm (fun _ => .refl))).mono cover

end

/-! ## The markings at the ends -/

namespace EndBounds
variable {s : Segment}

theorem use_lane {D M f} {A : ℝ}
    (h : s.OnLane s.skin.dom D f M) (hA : 0 ≤ A) (e : ∀ x, M x ≤ A) :
    ‖f‖ ≤ A :=
  (bulk_bound hA).mpr fun b i _ hx =>
    (h _ hx.1.1 b i _ hx.1.2 _ hx.2).norm.trans (e _)

variable [EmissionCurve]

theorem poised {f : ∀ s : Segment, TrigonometricField s.flimsy.qSlab}
    (h : Chord Lane.ea f) : Scroll.Poised (f s) :=
  ⟨h.real s, h.periodic s, (h.trig s).turn (by simp [Lane.ea, Face.ea])⟩

variable [Params] [EmissionCurve.Props] [FarApart]

theorem of_scaled [PagesTheory] {k : s.Bulk}
    (h : ‖s.page.lift s.weakSurface.R * k‖ ≤ scalePowerNorm 100) : ‖k‖ ≤ scalePowerNorm 100 := by
  rw [bulk_bound (by tfast)] at h ⊢
  rintro b i ⟨⟨x, y⟩, q⟩ hx
  specialize h b i _ hx
  change ‖s.page.lev x b i y q (s.page.lift s.weakSurface.R * k)‖ ≤ _ at h
  have e : s.page.ev x s.weakSurface.R = (EmissionCurve.r x.1.2 : 𝓒) :=
    (EmissionCurve.stamp_R _).apply hx.1.1
  rw [map_mul, norm_mul, Page.lev_lift _ _ _ hx.1.1 hx.1.2 hx.2, e,
    norm_algebraMap, norm_one, mul_one] at h
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (EmissionCurve.one_le_r _)) h

variable [Layout] [LayoutBounds] [PagesTheory]

theorem size {t} (h : s.EndBounds t) : ‖t‖ ≤ scalePowerNorm 100 := by
  have a : 0 ≤ scalePowerNorm 100 := by tfast
  have b (x : Face) : cost (-0.4) / tide x ≤ scalePowerNorm 100 :=
    le_trans (div_le_self (by tfast) floor_one) (by tfast)
  have unit : ‖(1 : s.Bulk)‖ ≤ scalePowerNorm 100 := by rw [norm_one]; tfast
  suffices m : Storywise (fun f => ‖f‖ ≤ scalePowerNorm 100)
    (fun f => ‖f‖ ≤ scalePowerNorm 100) t from
    Story.norm_le_iff.mpr ⟨m.cell, m.base⟩
  exact {
    u := um_pass (use_lane h.u a b) (cruise_norm.trans (by tfast))
    v := use_lane h.v a fun x =>
      (div_le_self (div_nonneg (by tfast) floor_pos.le) (EmissionCurve.one_le_r _)).trans (b x)
    w := h.w.symm ▸ norm_zero.trans_le a
    m := use_lane h.m a (by intro; tfast)
    h := use_lane h.h a (by intro; tfast)
    pressure := h.pressure.trans (by tfast)
    wx := use_lane h.wx a (by intro; tfast)
    wa := um_pass (use_lane h.wa a (by intro; tfast)) unit
    wq := h.wq.symm ▸ norm_zero.trans_le a
    k := of_scaled (um_pass (use_lane h.k a (by intro; tfast)) unit)
    rimH i := TrigonometricField.norm_le fun x hx => (h.height i x hx).norm.trans (by tfast)
    rimP i := (h.rimPressure i).trans (by tfast) }

public theorem markings [Skyline] {u : History} (h : s.EndBounds (u s)) (hu : Sung u) :
    s.Markings (u s) where
  poised := .of_all (fun j b i => poised (hu.cell j b i)) (fun j => (hu.base j).real s)
  size := size h
  narrow := use_lane h.h (Real.exp_pos _).le (by intro; tfast)
  rim i x hx := ((h.height i x hx).mono_set (far_cap hx)).mono (by tfast)
  quiet _ _ _ _ _ := by rw [h.w]; exact TrigonometricField.zero_apply _
  marker _ _ _ _ _ _ := by rw [h.w]; exact TrigonometricField.zero_apply _

end EndBounds
end HarmonicTransfer.ThroughLayer.Segment

end

end OAI.MathematicalPhysics.NavierStokes
