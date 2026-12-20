module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Bounce

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

def point (G : Scale) [Deep G] (j : Level) := (bins G).center (hval j)
@[legal] theorem legal_point : Legal (point G) := by unfold point; legal
theorem point_m (j) : G.Mod (point G j) := Bins.center_mod ..

abbrev level (w : Samples T) := ifst (isnd (isnd w))
abbrev notch (w : Samples T) := hval (isnd (isnd (isnd w)))

/-- Scalar per layer, at nominal bin center. -/
def pole : z.tray.lab.Ray :=
  ⟨fun w => (z.piece w).obj.const _ (point_m (G:=G) (level w)), by unfold level; legal⟩

@[labEval] theorem pole_val (w) :
    z.pole w = (z.piece w).obj.const _ (point_m (G:=G) (level w)) := rfl

theorem pole_near : z.cast full ≈ᵣ[pearl G] z.pole := by
  apply (z.bounce_near (z.trim_near.mono (by rtrop))).trans
  have h : (z.bounce z.trim).d2 z.pole ≤ (bins G).ht * (bins G).ht := by
    rw [← mul_one ((bins G).ht * _)]
    pilot z.tray.lab; intro w
    let X := (z.piece w).see ((bins G).trim (z.X full (ifst w)))
    have e : X.Within (point G (level w) - tread) (point G (level w) + tread) := by
      unfold X Bins.trim Sector.see; rw [CutMap.map_clamp]
      exact (bins G).within _ _ _
    unfold Bins.ht
    stage X X [e]; intros; xtrop
  rtrop only [h]

theorem cast_opp (r) : z.cast r + z.cast (oppSet r) ≈ᵣ[pearl G] z.pole := by
  have h : Rect r full (oppSet r) ∅ := by simpa [full] using rect_oppSet r full
  have k := (z.cast_thin h).near
  rw [cast_empty,Ray.plus_zero] at k
  exact k.trans z.pole_near

def jog (k : ℕˢ) := min ((k:ℝˢ) / skips) 1 / K
@[legal] theorem legal_jog : Legal jog := by unfold jog; legal

@[scoped trop_trigger jog] theorem jog_range (k) :
    0 ≤ jog k ∧ jog k ≤ K⁻¹ := by unfold jog; xtrop

theorem jog_step (k : Jog) :
    K * jog (hval k + 1) = K * jog (hval k) + (skips:ℝˢ)⁻¹ := by
  have : (hval k : ℝˢ) + 1 ≤ skips := by standardize; exact_mod_cast k.isLt
  unfold jog; push_cast
  rw [min_eq_left ((div_le_one (by trop)).mpr this),
      min_eq_left ((div_le_one (by trop)).mpr (by trop))]
  field_simp [show K ≠ 0 by trop]

open Classical in
/-- Scalar shift: jog for plus; `-center - jog` for minus. -/
def offset (G : Scale) [Deep G] (s : Bit) (j k) :=
  if s = plus then jog k else -(point G j + jog k)
@[legal] theorem legal_offset : Legal (offset G) := by unfold offset; legal
theorem offset_m (s j k) : G.Mod (offset G s j k) := by
  unfold offset; split <;> trop [point_m (G:=G) j]

def stepRay (s : Bit) : z.tray.lab.Ray :=
  ⟨fun w => (z.piece w).obj.const _ (offset_m (G:=G) s (level w) (notch w)),
    by unfold level notch; legal⟩

@[legal] theorem legal_stepRay : Legal z.stepRay := by unfold stepRay level notch; legal

@[labEval] theorem step_val (s w) :
    z.stepRay s w = (z.piece w).obj.const _ (offset_m (G:=G) s (level w) (notch w)) := rfl

theorem step_mild (s) : (z.stepRay s).Mild (pearl G) := by
  have a : (z.cast full).Mild (pearl G) := by rtrop only [z.cast_mild full]
  have h : (z.stepRay s).energy ≤ 2 * (z.pole.energy + 1) := by
    pilot z.tray.lab; intro w
    stage (z.cast full w) (z.cast full w)
    intros; unfold offset; split
    · xtrop
    · nlinarith only [sq_nonneg (point G (level w) - jog (notch w)),
        show jog (notch w)^2 ≤ 1 by trop]
  trop only [h,a.near z.pole_near]

variable (U V : z.tray.lab.Ray)

theorem step_pair (s) : U.pair (V + z.stepRay s) =
    U.pair V + U.pair (z.stepRay s) := by
  pilot z.tray.lab; intro w; stage (U w) (V w); intros; ring

theorem step_pair' (s) : (V + z.stepRay s).pair U =
    V.pair U + (z.stepRay s).pair U := by
  pilot z.tray.lab; intro w; stage (U w) (V w); intros; ring

theorem step_add (s) : (z.stepRay s).pair (U + V) =
    (z.stepRay s).pair U + (z.stepRay s).pair V := by
  pilot z.tray.lab; intro w; stage (U w) (V w); intros; ring

theorem step_cancel (s) :
    U.pair (z.stepRay s) + U.pair (z.stepRay (rev s)) = -U.pair z.pole := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  pilot z.tray.lab; intro w; stage (U w) (U w)
  intros; rcases signs s with rfl|rfl <;> simp [offset] <;> ring

def launch (r : Reads) (s : Bit) := z.cast r + z.stepRay s

@[legal] theorem legal_launch : Legal z.launch := by unfold launch; legal

theorem launch_mild (r s) : (z.launch r s).Mild (pearl G) :=
  Ray.Mild.add (by rtrop only [z.cast_mild r]) (z.step_mild s)

/-- Pairing linearity from quad flatness at antipodes
(`Thin.pair`); scalar shifts are central. -/
theorem launch_pair (t u r) :
    (z.launch t u).pair (z.cast r) + (z.launch t u).pair (z.cast (oppSet r))
      =ₐ[pearl G] (z.launch t u).pair z.pole := by
  have p := (z.cast_thin (rect_oppSet r t)).pair
  have h := (z.cast_opp r).pair_r (z.launch_mild t u)
  simp only [launch,step_pair',step_add] at h ⊢
  trop only [p,h]

/-- Seed splitting (`stepRay` shifts both signs sum to minus pole). -/
theorem launch_split (t u r s) :
    Ray.Splits (pearl G) (z.launch t u) (z.launch r s) (z.launch (oppSet r) (rev s)) := by
  change Ray.Splits _ (z.launch t u) (z.cast r + z.stepRay s) (z.cast (oppSet r) + z.stepRay (rev s))
  rw [Ray.Splits,step_pair,step_pair]
  trop only [z.step_cancel (z.launch t u) s,z.launch_pair t u r]

/-- Pre-quantization bay. -/
def launchBay : Bay z.tray.lab (pearl G) where
  seed x y := ∃ r s, z.launch r s = x ∧ z.launch (oppSet r) (rev s) = y
  symm := by
    rintro _ _ ⟨r,s,rfl,rfl⟩
    exact ⟨_,_,rfl,by simp⟩
  mild := by
    rintro _ _ ⟨r,s,rfl,rfl⟩
    exact z.launch_mild ..
  splits := by
    rintro _ _ _ _ ⟨t,u,rfl,rfl⟩ ⟨r,s,rfl,rfl⟩
    exact z.launch_split t u r s

theorem launch_beam (r s) :
    z.launchBay.Beam (z.launch r s) (z.launch (oppSet r) (rev s)) :=
  z.launchBay.beam ⟨_,_,rfl,rfl⟩
