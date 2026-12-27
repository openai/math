module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential

/-!
# Isometries and ball lifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol.Ban

open Probe Probe.RAb

open Limits

variable {𝕜 : Type} [RCLike 𝕜] {P : Probe} {X Y Z : Ban 𝕜 P}

def Isometric (f : X ⟶ Y) : Prop :=
  ∀ r, (Y.ball r).preimage f.hom = X.ball r

namespace Isometric

variable {f : X ⟶ Y}

theorem id (X : Ban 𝕜 P) : Isometric (𝟙 X) :=
  fun _ => Part.preimage_id _

theorem comp {g : Y ⟶ Z} (hf : Isometric f) (hg : Isometric g) : Isometric (f ≫ g) := by
  intro r; rw [comp_hom, Part.preimage_comp, hg r, hf r]

theorem iff (hf : Isometric f) {U : P.C} {r : ℝ} {x : X.obj U} :
    Y.ball r (f.hom x) ↔ X.ball r x := by
  rw [← hf r]; rfl

theorem mono_hom (hf : Isometric f) : Mono f.hom := by
  rw [RAb.mono_iff]
  intro U x y h
  exact sub_eq_zero.mp (X.gauge.eq_zero fun r _ => hf.iff.mp (by simp [h]))

variable [P.Saturated]

theorem mono (hf : Isometric f) : Mono f := (mono_hom_iff _).mp hf.mono_hom

theorem ocost_comp (hf : Isometric f) (g : Z ⟶ X) (t : ℝ) :
    ocost (g ≫ f) t = ocost g t := by
  rw [ocost_preimage, ocost_preimage, comp_hom, Part.preimage_comp, hf _]

theorem ocost (hf : Isometric f) : ocost f 0 = 0 := by
  simpa [ocost_id _ le_rfl] using hf.ocost_comp (𝟙 X) 0

theorem closed (hf : Isometric f) : Y.gauge.IsClosed (imageSubobject f.hom) := by
  rw [Balls.IsClosed, Subobject.part_image]
  let := hf.mono_hom
  intro U y hy
  rw [Balls.cl_apply] at hy
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n) : 0 < r n := by unfold r; positivity
  have hs : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h (n : ℕ) : Loc (fun a => ∃ x, Y.ball (r n) (Y.obj.res a y - f.hom x)) := by
    refine ((Part.add_apply ..).mp (hy _ (hr n))).mono ?_
    rintro V a ⟨z,w,hz,hw,e⟩
    obtain ⟨x,_,rfl⟩ := (Part.image_apply_of_mono ..).mp hz
    exact ⟨x, by simpa [← e]⟩
  rw [Part.image_apply]
  refine (Loc.all h).mono ?_
  intro V a hx
  choose x hx using hx
  have lim : Y.gauge.HasLim (fun n => f.hom (x n)) (Y.obj.res a y) := by
    intro t ht
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds ht)] with n hn
    exact Y.gauge.mono_mem hn.le (hx n)
  obtain ⟨z,hz⟩ := X.gauge.complete.exists_hasLim x (fun n => r n + r (n+1))
    (fun _ => add_nonneg (hr _).le (hr _).le) (hs.add ((summable_nat_add_iff 1).mpr hs))
    (fun n => hf.iff.mp (by
      simpa using Y.gauge.sub_mem (hr _).le (hr _).le (hx n) (hx (n+1))))
  exact ⟨z, trivial, (continuous f.hom).hasLim hz lim⟩

theorem range_sub (hf : Isometric f) :
    (range f).sub = imageSubobject f.hom :=
  hf.closed.closure_eq

theorem exists_lift (hf : Isometric f) (g : Z ⟶ Y) (h : range g ≤ range f) :
    ∃ l : Z ⟶ X, l ≫ f = g := by
  have := hf.mono_hom
  rw [range_le, hf.range_sub, imageSubobject_mono f.hom, Subobject.image_le_iff,
    Subobject.mk_factors_iff] at h
  obtain ⟨l, (e : l ≫ f.hom = g.hom)⟩ := h
  exact ⟨⟨l, f.linear.cancel_mono (e.symm ▸ g.linear)⟩, hom_ext e⟩

end Isometric

theorem Space.isometric_ι (S : X.Space) : Isometric S.ι :=
  fun _ => rfl

section

variable [P.Saturated] {f : X ⟶ Y}

theorem Isometric.push_sub (hf : Isometric f) (S : X.Space) :
    (S.push f).sub = S.sub.push f.hom := by
  rw [← Space.range_ι_comp, (S.isometric_ι.comp hf).range_sub, comp_hom,
    Subobject.image_comp, Space.ι_hom, Subobject.image_arrow]

theorem Isometric.pull_push (hf : Isometric f) (S : X.Space) :
    (S.push f).pull f = S := by
  have := hf.mono_hom
  apply Space.ext
  rw [Space.sub_pull, hf.push_sub, Subobject.pull_push_of_mono]

theorem Isometric.push_pull (hf : Isometric f) {T : Y.Space} (h : T ≤ range f) :
    (T.pull f).push f = T := by
  apply Space.ext
  rw [hf.push_sub, Space.sub_pull, Subobject.push_pull, ← hf.range_sub]
  exact inf_eq_right.mpr h

end

/-- Fill balls with any slack greater than the specified factor. -/
def Fills (f : X ⟶ Y) (c : ℝ) : Prop :=
  ∀ ⦃r s⦄, 0 < r → r*c < s → Y.ball r ≤ (X.ball s).image f.hom

namespace Fills

variable {f : X ⟶ Y} {c d : ℝ}

theorem mono (h : Fills f c) (le : c ≤ d) : Fills f d :=
  fun _ _ hr hs => h hr ((mul_le_mul_of_nonneg_left le hr.le).trans_lt hs)

theorem id (X : Ban 𝕜 P) : Fills (𝟙 X) 1 := by
  intro r s hr hs
  rw [id_hom, Part.image_id]
  exact X.gauge.ball_mono (by simpa using hs.le)

theorem epi_hom (h : Fills f c) : Epi f.hom := by
  apply Subobject.image_eq_top_iff.mp
  apply Subobject.part_injective
  rw [Subobject.part_image, Subobject.part_top]
  refine top_unique (Y.gauge.exhaust.ge.trans (iSup_le fun r => ?_))
  obtain ⟨s,hs⟩ := exists_gt (max 1 r * c)
  exact (Y.gauge.ball_mono (le_max_right ..)).trans
    ((h (lt_max_of_lt_left one_pos) hs).trans (Part.image_mono _ le_top))

theorem ocost_le [P.Saturated] (h : Fills f c) (g : Y ⟶ Z) {s t : ℝ} (ht : c < Real.exp (t-s)) :
    ocost g t ≤ ocost (f ≫ g) s := by
  rw [ocost_eq, ocost_scaled _ _ (Real.exp_pos (t-s)), ← Real.exp_add, add_sub_cancel,
    comp_hom, Part.image_comp]
  exact h_mono_left (Part.image_mono _ (h one_pos (by simpa))) _

end Fills

end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
