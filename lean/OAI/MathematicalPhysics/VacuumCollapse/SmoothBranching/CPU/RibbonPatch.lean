module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Patches for face charts

Basic API for sharp charts (coordinates, jet bounds, halo bi-Lipschitz),
gaps (jet error) and soft charts. All estimates available on a patch,
i.e., a ball of positive year-standard radius. Use `.halo` etc. from
`Ultra.Patch` to consume them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section

open scoped FilterAll Ultra.Grow
open Ultra Param Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed

local notation "yc" => Budget.level YY
local notation "gap" => giant 1600

/-! ### Norm and jet helpers for face estimates -/

namespace FacePatch

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : Hy E} {b : Budget} {a : Hy ℝ} {k : Hy ℕ} {n : ℕ}

lemma small_self (x : Hy E) : ‖x - x‖ ≺[b] 1 := by
  simp only [sub_self, norm_zero]
  ugrow []

lemma small_symm (h : ‖x - y‖ ≺[b] a) : ‖y - x‖ ≺[b] a := by
  simpa only [norm_sub_rev] using h

lemma small_trans (h : ‖x - y‖ ≺[b] a) (g : ‖y - z‖ ≺[b] a) : ‖x - z‖ ≺[b] a := by
  have ht : Ev (‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  have hp : Ev (0 ≤ ‖x - z‖) := .of_forall (norm_nonneg _)
  ugrow [h,g,ht,hp]

lemma lim_symm (h : ‖x - y‖ ≲[b] a) : ‖y - x‖ ≲[b] a := by
  simpa only [norm_sub_rev] using h

lemma lim_trans (h : ‖x - y‖ ≲[b] a) (g : ‖y - z‖ ≲[b] a) : ‖x - z‖ ≲[b] a := by
  have ht : Ev (‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  have hp : Ev (0 ≤ ‖x - z‖) := .of_forall (norm_nonneg _)
  ugrow [h,g,ht,hp]

lemma norm_sp (x : Hy (V (n+1))) : ‖sp x‖ ≲[b] ‖x‖ :=
  b.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le x)))

lemma small_sp {x : Hy (V (n+1))} (h : ‖x‖ ≺[b] a) : ‖sp x‖ ≺[b] a :=
  fun hn => h (hn.trans (norm_sp _))

lemma small_sp_sub {x y : Hy (V (n+1))} (h : ‖x - y‖ ≺[b] a) : ‖sp x - sp y‖ ≺[b] a :=
  small_sp (x := x - y) h

lemma small_tx {t : Hy ℝ} {x : Hy (V n)} (ht : t ≺[b] a) (hx : ‖x‖ ≺[b] a) :
    ‖tx t x‖ ≺[b] a := by
  have ht' : Ev (‖tx t x‖ ≤ |t| + ‖x‖) := .of_forall (by
    intro
    rw [norm_tx, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  have hp : Ev (0 ≤ ‖tx t x‖) := .of_forall (norm_nonneg _)
  ugrow [ht,hx,ht',hp]

lemma lim_congr {s t : Hy ℝ} (h : s ≲[b] a) (he : Ev (s = t)) : t ≲[b] a := by
  ugrow [h,he]

lemma small_congr {s t : Hy ℝ} (h : s ≺[b] a) (he : Ev (s = t)) : t ≺[b] a := by
  ugrow [h,he]

lemma patch_congr {k : ℕ} {p : Hy E → Prop} (h : OnPatch k x p) (he : Ev (x = y)) :
    OnPatch k y p :=
  h.of_close (small_congr (small_self x) (he.mono fun e => by rw [e]))

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {f g : Hy (E → F)}

lemma jet_congr (h : JetAt b k a f x) (he : Ev (f = g)) : JetAt b k a g x :=
  h.congr (he.mono fun e => e ▸ EventuallyEq.refl _ _)

lemma jet_offset (h : ‖x - y‖ ≲[b] 1) :
    JetAt b k 1 (fun z => z - y) x := by
  simp only [sub_eq_neg_add] at h ⊢
  exact JetAt.comp_add_left (-y) (f := fun z => z) (JetAt.id h)

lemma jet_tx {f : Hy (E → ℝ)} {g : Hy (E → V n)}
    (hf : JetAt b k a f x) (hg : JetAt b k a g x) :
    JetAt b k a (fun z => tx (f z) (g z)) x :=
  (hf.prodMk hg).map (txCLE n).toContinuousLinearMap

lemma jet_comp_sp {x : Hy (V (n+1))} {f : Hy (V n → F)}
    (hf : JetAt b k a f (sp x)) (hk : b.PowClosed k) :
    JetAt b k a (fun z => f (sp z)) x :=
  hf.comp_centered (f := sp)
    ((jet_offset (small_self x).bound).map (spCLM n)) hk

lemma patch_comp_sp {x : Hy (V (n+1))} {f : Hy (V n → F)}
    (hf : OnPatch YY (sp x) (fun y => JetAt b k a f y)) (hk : b.PowClosed k) :
    OnPatch YY x (fun y => JetAt b k a (fun z => f (sp z)) y) :=
  (hf.pull (f := sp) (fun _ h => small_sp_sub h)).mono fun _ hy => jet_comp_sp hy hk

lemma jet_diff_symm (h : JetAt b k a (f - g) x) : JetAt b k a (g - f) x :=
  by simpa only [Pi.sub_apply, neg_sub] using! h.neg

lemma jet_diff_trans {u : Hy (E → F)} (h : JetAt b k a (f - g) x)
    (h' : JetAt b k a (g - u) x) : JetAt b k a (f - u) x := by
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! h.add h'

end

lemma one_le_J : Ev (1 ≤ J) := .of_forall (giant_pos _)

lemma J_std : Std YY J := (std_giant (by decide)).mono (by decide)

lemma gap_std : Std YY gap := (std_giant (by decide)).mono (by decide)

lemma J_closed : (yc).PowClosed J := Budget.level_powers _ J_std

lemma gap_closed [Scale] : sub.PowClosed gap := sub_powers gap_std

lemma gap_lt_J : Ev (gap < J) := (std_giant (by decide)).lt_giant (by decide)

end FacePatch
open FacePatch

/-! ### Face coordinates -/

namespace Face
variable (f : Face)

lemma time_chart (x : V 4) : f.chart x 0 = x 0 - f.center 0 := tx_zero ..
lemma sp_chart (x : V 4) : sp (f.chart x) = f.uv x := sp_tx ..
lemma fst_uv (x : V 4) : f.uv x 0 = f.phase x := tx_zero ..
lemma sp_uv (x : V 4) : sp (f.uv x) = f.side (sp x) := sp_tx ..

lemma time_loc (z : V 4) : f.loc z 0 = f.center 0 + z 0 := tx_zero ..
lemma sp_loc (z : V 4) : sp (f.loc z) = f.pos (z 0) (sp z) := sp_tx ..
lemma sp_shift (z : V 4) :
    sp (f.shift z) = f.pos (z 0) (sp z) - sp f.center := by
  rw [shift, sp_sub, sp_loc]
lemma loc_tx (s : ℝ) (y : V 3) : f.loc (tx s y) = tx (f.center 0 + s) (f.pos s y) := by
  rw [loc, tx_zero, sp_tx]
lemma chart_tx (t : ℝ) (y : V 3) :
    f.chart (tx t y) = tx (t - f.center 0) (f.uv (tx t y)) := by
  rw [chart, tx_zero]
lemma loc_unshift (z : V 4) : f.shift z + f.center = f.loc z :=
  sub_add_cancel _ _

lemma loc_cd {k : ℕ∞ω} {z : V 4} (h : ContDiffAt ℝ k f.shift z) :
    ContDiffAt ℝ k f.loc z := by
  simpa only [loc_unshift] using h.add (contDiffAt_const (c := f.center))

end Face

/-! ### Sharp faces -/

variable {f g : Hy Face} {x y : Hy (V 4)}

namespace Face
variable {b : Budget} {k : Hy ℕ}

lemma jet_uv (hk : b.PowClosed k) (hp : JetAt b k 1 f.phase x)
    (hs : JetAt b k 1 f.side (sp x)) : JetAt b k 1 f.uv x :=
  jet_tx hp (jet_comp_sp hs hk)

lemma jet_chart (hk : b.PowClosed k) (hp : JetAt b k 1 f.phase x)
    (hs : JetAt b k 1 f.side (sp x)) (hx : ‖x - f.center‖ ≲[b] 1) :
    JetAt b k 1 f.chart x :=
  jet_tx ((jet_offset hx).apply 0) (jet_uv hk hp hs)

lemma small_chart_center (hp : f.phase f.center ≺[b] 1)
    (hs : Ev (f.side (sp f.center) = 0)) :
    ‖f.chart f.center‖ ≺[b] 1 := by
  have hs' : Ev (‖f.side (sp f.center)‖ = 0) := hs.mono fun e => norm_eq_zero.mpr e
  simp only [Face.chart, Face.uv, sub_self]
  exact small_tx (by ugrow []) (small_tx hp (by ugrow [hs']))

lemma jet_pos (hc : ‖sp f.center‖ ≲[b] 1) (hs : JetAt b k 1 f.shift x) :
    JetAt b k 1 (fun z => f.pos (z 0) (sp z)) x := by
  have h : JetAt b k 1 (fun z => sp (f.shift z) + sp f.center) x :=
    (hs.map (spCLM 3)).add (JetAt.const hc)
  simpa only [sp_shift, sub_add_cancel] using h

end Face

namespace SharpFace

lemma mk
    (center : ‖sp f.center‖ ≲[yc] 1)
    (phase_center : f.phase f.center ≺[yc] 1)
    (side_center : Ev (f.side (sp f.center) = 0))
    (shift_zero : ‖f.shift 0‖ ≺[yc] 1)
    (left : OnPatch YY f.center (fun x : Hy (V 4) => Ev (f.loc (f.chart x) = x)))
    (right : OnPatch YY 0 (fun x : Hy (V 4) => Ev (f.chart (f.loc x) = x)))
    (phase : OnPatch YY f.center (fun x : Hy (V 4) => JetAt yc J 1 f.phase x))
    (side : OnPatch YY (sp f.center) (fun x : Hy (V 3) => JetAt yc J 1 f.side x))
    (shift : OnPatch YY 0 (fun x : Hy (V 4) => JetAt yc J 1 f.shift x)) :
    SharpFace f := by
  obtain ⟨r, hr, hp, left, right, phase, side, shift⟩ :=
    (left.radius.and (right.radius_zero.and (phase.radius.and (side.radius.and shift.radius_zero)))).out
  exact ⟨r, hr, hp, center, phase_center, side_center, shift_zero, left, right, phase, side, shift⟩

variable (h : SharpFace f)
include h

lemma center : ‖sp f.center‖ ≲[yc] 1 :=
  let ⟨_, _, _, H⟩ := h
  H.center

lemma phase_center : f.phase f.center ≺[yc] 1 :=
  let ⟨_, _, _, H⟩ := h
  H.phase_center

lemma side_center : Ev (f.side (sp f.center) = 0) :=
  let ⟨_, _, _, H⟩ := h
  H.side_center

lemma shift_zero : ‖f.shift 0‖ ≺[yc] 1 :=
  let ⟨_, _, _, H⟩ := h
  H.shift_zero

lemma left : OnPatch YY f.center (fun x : Hy (V 4) => Ev (f.loc (f.chart x) = x)) :=
  let ⟨r, hr, hp, H⟩ := h
  ⟨r, hr, hp, H.left⟩

lemma right : OnPatch YY 0 (fun x : Hy (V 4) => Ev (f.chart (f.loc x) = x)) :=
  let ⟨r, hr, hp, H⟩ := h
  ⟨r, hr, hp, fun x hx => H.right x (by simpa only [sub_zero] using hx)⟩

lemma phase : OnPatch YY f.center (fun x : Hy (V 4) => JetAt yc J 1 f.phase x) :=
  let ⟨r, hr, hp, H⟩ := h
  ⟨r, hr, hp, H.phase⟩

lemma side : OnPatch YY (sp f.center) (fun x : Hy (V 3) => JetAt yc J 1 f.side x) :=
  let ⟨r, hr, hp, H⟩ := h
  ⟨r, hr, hp, H.side⟩

lemma shift : OnPatch YY 0 (fun x : Hy (V 4) => JetAt yc J 1 f.shift x) :=
  let ⟨r, hr, hp, H⟩ := h
  ⟨r, hr, hp, fun x hx => H.shift x (by simpa only [sub_zero] using hx)⟩

lemma loc_cd : OnPatch YY 0 (fun z : Hy (V 4) => Ev (ContDiffAt ℝ J f.loc z)) :=
  h.shift.mono fun _ hz => hz.cd.mono (fun hd => f.loc_cd hd)

lemma pos : OnPatch YY 0 (fun z : Hy (V 4) => JetAt yc J 1 (fun x => f.pos (x 0) (sp x)) z) :=
  h.shift.mono fun _ => Face.jet_pos h.center

lemma uv : OnPatch YY f.center (fun x => JetAt yc J 1 f.uv x) :=
  (h.phase.and (patch_comp_sp h.side J_closed)).mono
    fun _ hx => jet_tx hx.1 hx.2

lemma chart : OnPatch YY f.center (fun x => JetAt yc J 1 f.chart x) :=
  (h.uv.and OnPatch.lim).mono fun _ hx => jet_tx ((jet_offset hx.2).apply 0) hx.1

lemma chart_center : ‖f.chart f.center‖ ≺[yc] 1 :=
  Face.small_chart_center h.phase_center h.side_center

lemma chart_small (hx : ‖x - f.center‖ ≺[yc] 1) : ‖f.chart x‖ ≺[yc] 1 := by
  simpa only [sub_zero] using halo_map_jet (f := f.chart) (z := 0)
    (fun _ hw => (h.chart.halo hw).of_le one_le_J)
    (by simpa only [sub_zero] using h.chart_center) hx

lemma loc_small (hx : ‖x‖ ≺[yc] 1) : ‖f.loc x - f.center‖ ≺[yc] 1 := by
  change ‖f.shift x‖ ≺[yc] 1
  simpa only [sub_zero] using halo_map_jet (f := f.shift) (z := 0) (y := x) (x := 0)
    (fun _ hw => (h.shift.halo hw).of_le one_le_J)
    (by simpa only [sub_zero] using h.shift_zero) (by simpa only [sub_zero] using hx)

lemma chart_lip (hx : ‖x - f.center‖ ≺[yc] 1) (hy : ‖y - f.center‖ ≺[yc] 1) :
    ‖f.chart x - f.chart y‖ ≲[yc] ‖x - y‖ :=
  halo_lipschitz (fun _ hw => (h.chart.halo hw).of_le one_le_J) hx hy

lemma loc_lip (hx : ‖x‖ ≺[yc] 1) (hy : ‖y‖ ≺[yc] 1) :
    ‖f.loc x - f.loc y‖ ≲[yc] ‖x - y‖ := by
  have hs : ‖f.shift x - f.shift y‖ ≲[yc] ‖x - y‖ :=
    halo_lipschitz (x := 0) (k := YY) (fun _ hw => (h.shift.halo hw).of_le one_le_J)
      (by simpa only [sub_zero] using hx) (by simpa only [sub_zero] using hy)
  simpa only [Face.shift, sub_sub_sub_cancel_right] using hs

lemma chart_gap (hx : ‖x - f.center‖ ≺[yc] 1) (hy : ‖y - f.center‖ ≺[yc] 1) :
    ‖f.chart x - f.chart y‖ ≐[yc] ‖x - y‖ :=
  ⟨h.chart_lip hx hy,
    lim_congr (h.loc_lip (h.chart_small hx) (h.chart_small hy))
      (filter_all _ => by rw [¡(h.left.halo hx), ¡(h.left.halo hy)])⟩

lemma loc_gap (hx : ‖x‖ ≺[yc] 1) (hy : ‖y‖ ≺[yc] 1) :
    ‖f.loc x - f.loc y‖ ≐[yc] ‖x - y‖ :=
  ⟨h.loc_lip hx hy,
    lim_congr (h.chart_lip (h.loc_small hx) (h.loc_small hy))
      (filter_all _ => by rw [¡(h.right.halo_zero hx), ¡(h.right.halo_zero hy)])⟩

lemma pos_small {s : Hy ℝ} {z : Hy (V 3)} (hs : s ≺[yc] 1) (hz : ‖z‖ ≺[yc] 1) :
    ‖f.pos s z - sp f.center‖ ≺[yc] 1 := by
  simpa only [Face.sp_loc, tx_zero, sp_tx] using small_sp_sub (h.loc_small (small_tx hs hz))

lemma left_sp : OnPatch YY f.center (fun x =>
    Ev (f.pos (x 0 - f.center 0) (f.uv x) = sp x)) :=
  h.left.mono fun _ hx => hx.mono fun he => by
    simpa only [Face.sp_loc, Face.time_chart, Face.sp_chart] using congrArg sp he

lemma right_sp : OnPatch YY 0 (fun z : Hy (V 4) =>
    Ev (f.uv (tx (f.center 0 + z 0) (f.pos (z 0) (sp z))) = sp z)) :=
  h.right.mono fun _ hz => hz.mono fun he => (f.sp_chart _).symm.trans (congrArg sp he)

lemma pos_inj : ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧
    Ev (∀ s, |s| ≤ r → Set.InjOn (f.pos s) (Metric.closedBall 0 r)) := by
  obtain ⟨r, hr, hp, ht⟩ := h.right_sp.radius_zero.out
  refine ⟨r, hr, hp, ?_⟩
  have hu : Ev (∀ z : V 4, ‖z‖ ≤ r →
      f.uv (tx (f.center 0 + z 0) (f.pos (z 0) (sp z))) = sp z) :=
    ev_forall.mpr fun z => ev_imp.mpr (ht z)
  filter_upwards [hu] with i ht s hs
  have he (z : V 3) (hz : z ∈ Metric.closedBall 0 r) :
      f.uv (tx (f.center 0 + s) (f.pos s z)) = z := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz' : ‖tx s z‖ ≤ r := by rw [norm_tx]; exact max_le hs hz
    simpa only [tx_zero, sp_tx] using ht _ hz'
  exact Set.LeftInvOn.injOn (f₁' := fun x => f.uv (tx (f.center 0 + s) x)) (fun _ hz => he _ hz)

lemma congr (he : Ev (f = g)) : SharpFace g := by
  have hc : Ev (f.center = g.center) := he.mono fun e => congrArg Face.center e
  refine mk (lim_congr h.center (he.mono fun e => by rw [e]))
    (small_congr h.phase_center (he.mono fun e => by rw [e]))
    (filter_all _ => by rw [← ¡he, ¡(h.side_center)])
    (small_congr h.shift_zero (he.mono fun e => by rw [e])) ?_ ?_ ?_ ?_ ?_
  · exact (patch_congr h.left hc).mono fun _ hx =>
      filter_all _ => by rw [← ¡he, ¡hx]
  · exact h.right.mono fun _ hx => filter_all _ => by rw [← ¡he, ¡hx]
  · exact (patch_congr h.phase hc).mono fun _ hx => jet_congr hx (he.mono fun e => by rw [e])
  · exact (patch_congr h.side (hc.mono fun e => congrArg sp e)).mono
      fun _ hx => jet_congr hx (he.mono fun e => by rw [e])
  · exact h.shift.mono fun _ hx => jet_congr hx (he.mono fun e => by rw [e])

end SharpFace

/-! ### Soft faces -/

variable [Scale]

namespace FacePatch
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] {x : Hy E}
  {f g : Hy (E → F)} {p a : Hy ℝ}

lemma soft_congr (h : Ev (ContDiffAt ℝ ∞ f x) ∧ Typed p a f x) (he : Ev (f = g)) :
    Ev (ContDiffAt ℝ ∞ g x) ∧ Typed p a g x := by
  have hd : Ev (ContDiffAt ℝ ∞ g x) := filter_all _ => by rw [← ¡he]; exact ¡(h.1)
  exact ⟨hd, fun k hk => ⟨filter_all _ => by dsimp only; rw [← ¡he]; exact ¡((h.2 k hk).1),
    fun j hj => lim_congr ((h.2 k hk).2 j hj)
      (he.mono fun e => congrArg (fun u => ‖iteratedFDeriv ℝ j u x‖) e)⟩⟩

end FacePatch

namespace SoftFace

lemma mk' (hs : SharpFace f)
    (phase : OnPatch YY f.center (fun x : Hy (V 4) =>
      Ev (ContDiffAt ℝ ∞ f.phase x) ∧ Typed (b0/10) 0 f.phase x))
    (side : OnPatch YY (sp f.center) (fun x : Hy (V 3) =>
      Ev (ContDiffAt ℝ ∞ f.side x) ∧ Typed (b0/10) 0 f.side x))
    (shift : OnPatch YY 0 (fun x : Hy (V 4) =>
      Ev (ContDiffAt ℝ ∞ f.shift x) ∧ Typed (b0/10) 0 f.shift x)) :
    SoftFace f := by
  obtain ⟨r, hr, hp, phase, side, shift⟩ :=
    (phase.radius.and (side.radius.and shift.radius_zero)).out
  exact ⟨hs, r, hr, hp, phase, side, shift⟩

variable (h : SoftFace f)
include h

lemma phase : OnPatch YY f.center (fun x : Hy (V 4) =>
    Ev (ContDiffAt ℝ ∞ f.phase x) ∧ Typed (b0/10) 0 f.phase x) :=
  let ⟨r, hr, hp, H⟩ := h.soft
  ⟨r, hr, hp, H.phase⟩

lemma side : OnPatch YY (sp f.center) (fun x : Hy (V 3) =>
    Ev (ContDiffAt ℝ ∞ f.side x) ∧ Typed (b0/10) 0 f.side x) :=
  let ⟨r, hr, hp, H⟩ := h.soft
  ⟨r, hr, hp, H.side⟩

lemma shift : OnPatch YY 0 (fun x : Hy (V 4) =>
    Ev (ContDiffAt ℝ ∞ f.shift x) ∧ Typed (b0/10) 0 f.shift x) :=
  let ⟨r, hr, hp, H⟩ := h.soft
  ⟨r, hr, hp, fun x hx => H.shift x (by simpa only [sub_zero] using hx)⟩

lemma loc_cd : OnPatch YY 0 (fun z : Hy (V 4) => Ev (ContDiffAt ℝ ∞ f.loc z)) :=
  h.shift.mono fun _ hz => hz.1.mono (fun hd => f.loc_cd hd)

lemma congr (he : Ev (f = g)) : SoftFace g := by
  have hc : Ev (f.center = g.center) := he.mono fun e => congrArg Face.center e
  exact mk' (h.sharp.congr he)
    ((patch_congr h.phase hc).mono fun _ hx => soft_congr hx (he.mono fun e => by rw [e]))
    ((patch_congr h.side (hc.mono fun e => congrArg sp e)).mono fun _ hx =>
      soft_congr hx (he.mono fun e => by rw [e]))
    (h.shift.mono fun _ hx => soft_congr hx (he.mono fun e => by rw [e]))

end SoftFace

/-! ### Near faces -/

variable {a : Hy ℝ}

namespace NearFace

lemma mk
    (center : ‖f.center - g.center‖ ≲[sub] hh ^ a)
    (phase : OnPatch YY f.center (fun x : Hy (V 4) => JetAt sub gap (hh ^ a) (f.phase - g.phase) x))
    (side : OnPatch YY (sp f.center) (fun x : Hy (V 3) => JetAt sub gap (hh ^ a) (f.side - g.side) x))
    (loc : OnPatch YY 0 (fun x : Hy (V 4) => JetAt sub gap (hh ^ a) (f.loc - g.loc) x)) :
    NearFace f g a := by
  obtain ⟨r, hr, hp, phase, side, loc⟩ :=
    (phase.radius.and (side.radius.and loc.radius_zero)).out
  exact ⟨r, hr, hp, center, phase, side, loc⟩

variable (h : NearFace f g a)
include h

lemma center : ‖f.center - g.center‖ ≲[sub] hh ^ a :=
  let ⟨_, _, _, H⟩ := h
  H.center

lemma phase : OnPatch YY f.center (fun x : Hy (V 4) => JetAt sub gap (hh ^ a) (f.phase - g.phase) x) :=
  let ⟨r, hr, hp, H⟩ := h
  ⟨r, hr, hp, H.phase⟩

lemma side : OnPatch YY (sp f.center) (fun x : Hy (V 3) => JetAt sub gap (hh ^ a) (f.side - g.side) x) :=
  let ⟨r, hr, hp, H⟩ := h
  ⟨r, hr, hp, H.side⟩

lemma loc : OnPatch YY 0 (fun x : Hy (V 4) => JetAt sub gap (hh ^ a) (f.loc - g.loc) x) :=
  let ⟨r, hr, hp, H⟩ := h
  ⟨r, hr, hp, fun x hx => H.loc x (by simpa only [sub_zero] using hx)⟩

lemma congr {f' g' : Hy Face} (hf : Ev (f = f')) (hg : Ev (g = g')) : NearFace f' g' a := by
  have hc : Ev (f.center = f'.center) := hf.mono fun e => congrArg Face.center e
  exact mk (lim_congr h.center (filter_all _ => by rw [¡hf, ¡hg]))
    ((patch_congr h.phase hc).mono fun _ hx =>
      jet_congr hx (filter_all _ => by rw [¡hf, ¡hg]))
    ((patch_congr h.side (hc.mono fun e => congrArg sp e)).mono fun _ hx =>
      jet_congr hx (filter_all _ => by rw [¡hf, ¡hg]))
    (h.loc.mono fun _ hx => jet_congr hx (filter_all _ => by rw [¡hf, ¡hg]))

lemma mono {a' : Hy ℝ} (ha : hh ^ a ≲[sub] hh ^ a') : NearFace f g a' :=
  mk (h.center.trans ha) (h.phase.mono fun _ hx => hx.mono ha)
    (h.side.mono fun _ hx => hx.mono ha) (h.loc.mono fun _ hx => hx.mono ha)

lemma center_small (ha : hh ^ a ≺[sub] 1) : ‖f.center - g.center‖ ≺[yc] 1 :=
  fun hn => ha ((hn.mono level_le_sub).trans h.center)

omit h in
lemma refl (f : Hy Face) (a : Hy ℝ) : NearFace f f a :=
  ⟨1, Std.const _, .of_forall one_pos, by simp only [sub_self, norm_zero]; ugrow [],
    fun _ _ => by simp only [sub_self]; exact JetAt.zero,
    fun _ _ => by simp only [sub_self]; exact JetAt.zero,
    fun _ _ => by simp only [sub_self]; exact JetAt.zero⟩

lemma symm_of_close (hc : ‖f.center - g.center‖ ≺[yc] 1) : NearFace g f a :=
  mk (lim_symm h.center)
    ((h.phase.of_close (small_symm hc)).mono fun _ hx => jet_diff_symm hx)
    ((h.side.of_close (small_sp_sub (small_symm hc))).mono fun _ hx => jet_diff_symm hx)
    (h.loc.mono fun _ hx => jet_diff_symm hx)

lemma symm (ha : hh ^ a ≺[sub] 1) : NearFace g f a :=
  h.symm_of_close (h.center_small ha)

lemma trans_of_close {u : Hy Face} (h' : NearFace g u a) (hc : ‖f.center - g.center‖ ≺[yc] 1) :
    NearFace f u a :=
  mk (lim_trans h.center h'.center)
    ((h.phase.and (h'.phase.of_close hc)).mono fun _ hx => jet_diff_trans hx.1 hx.2)
    ((h.side.and (h'.side.of_close (small_sp_sub hc))).mono fun _ hx => jet_diff_trans hx.1 hx.2)
    ((h.loc.and h'.loc).mono fun _ hx => jet_diff_trans hx.1 hx.2)

lemma trans {u : Hy Face} (h' : NearFace g u a) (ha : hh ^ a ≺[sub] 1) : NearFace f u a :=
  h.trans_of_close h' (h.center_small ha)

lemma shift : OnPatch YY 0 (fun z : Hy (V 4) =>
    JetAt sub gap (hh ^ a) (f.shift - g.shift) z) :=
  h.loc.mono fun _ hx => jet_congr (hx.sub (JetAt.const h.center)) <| .of_forall <| by
    intro
    funext z
    exact sub_sub_sub_comm ..

lemma pos : OnPatch YY 0 (fun z : Hy (V 4) =>
    JetAt sub gap (hh ^ a) (fun x => f.pos (x 0) (sp x) - g.pos (x 0) (sp x)) z) :=
  h.loc.mono fun _ hx => jet_congr (hx.map (spCLM 3)) <| .of_forall <| by
    intro
    funext z
    rw [spCLM_apply, Pi.sub_apply, sp_sub, Face.sp_loc, Face.sp_loc]

omit h in
lemma uv_of
    (hp : OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) (f.phase - g.phase) x))
    (hs : OnPatch YY (sp f.center) (fun x => JetAt sub gap (hh ^ a) (f.side - g.side) x)) :
    OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) (f.uv - g.uv) x) :=
  (hp.and (patch_comp_sp hs gap_closed)).mono fun _ hx =>
    jet_congr (jet_tx hx.1 hx.2) (.of_forall (funext fun _ => tx_sub ..))

omit h in
lemma chart_of (hc : ‖f.center - g.center‖ ≲[sub] hh ^ a)
    (hu : OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) (f.uv - g.uv) x)) :
    OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) (f.chart - g.chart) x) :=
  hu.mono fun _ hx =>
    jet_congr (jet_tx ((JetAt.const (lim_symm hc)).apply 0) hx) <| .of_forall <| by
      intro
      funext z
      simp only [Pi.sub_apply]
      rw [Face.chart, Face.chart, ← tx_sub, sub_sub_sub_cancel_left]

lemma uv : OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) (f.uv - g.uv) x) :=
  uv_of h.phase h.side

lemma chart : OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) (f.chart - g.chart) x) :=
  chart_of h.center h.uv

end NearFace

namespace SharpFace
variable {p : Hy (V 4) → Prop} (h : SharpFace f)
include h
omit [Scale]

lemma pull_chart (hp : OnPatch YY 0 p) : OnPatch YY f.center (fun x => p (f.chart x)) :=
  hp.pull (f := f.chart) fun _ hx => by simpa only [sub_zero] using h.chart_small hx

lemma pull_loc (hp : OnPatch YY f.center p) : OnPatch YY 0 (fun x => p (f.loc x)) :=
  hp.pull (f := f.loc) fun _ hx => h.loc_small (by simpa only [sub_zero] using hx)

lemma loc_centered : OnPatch YY 0 (fun x : Hy (V 4) =>
    JetAt yc J 1 (fun y => f.loc y - f.loc x) x) :=
  h.shift.mono fun _ hx => by
    simpa only [Face.shift, sub_sub_sub_cancel_right] using hx.sub (JetAt.const hx.val)

end SharpFace

/-! ### Loc gap from chart gap -/

namespace FacePatch

lemma to_gap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Hy E} {f : Hy (E → F)} (hf : JetAt yc J a f x) :
    JetAt sub gap a f x :=
  (hf.mono_budget level_le_sub).of_le (gap_lt_J.mono le_of_lt)

end FacePatch

namespace NearFace

/-- Gap for inverse charts on a common patch. Uses a segment in the target patch. -/
lemma loc_of_chart (hf : SharpFace f) (hg : SharpFace g) (hc : ‖f.center - g.center‖ ≺[yc] 1)
    (hu : OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) (f.chart - g.chart) x)) :
    OnPatch YY 0 (fun x => JetAt sub gap (hh ^ a) (f.loc - g.loc) x) := by
  let e : Hy (V 4 → V 4) := fun x => g.shift (g.chart x) - g.shift (f.chart x)
  have hs := hg.shift.pull_segment (z := f.center) (f := g.chart) (g := f.chart)
    (fun _ hx => by simpa only [sub_zero] using hg.chart_small (small_trans hx hc))
    (fun _ hx => by simpa only [sub_zero] using hf.chart_small hx)
  have h : OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) e x) := by
    refine (hu.and ((hg.chart.of_close hc).and (hf.chart.and hs))).mono ?_
    rintro x ⟨hx, hg, hf, hs⟩
    simpa only [one_mul] using JetAt.comp_sub (h := g.shift) (B := 1)
      (jet_diff_symm hx) (to_gap hg) (to_gap hf)
      (fun z hz => ((hs z hz).mono_budget level_le_sub).of_le gap_lt_J) gap_closed
  have ht := OnPatch.germ (k := YY) (x := 0)
    (p := fun z : V 4 => (f.loc - g.loc) z = e (f.loc z)) <|
    (hf.right.and (hf.pull_loc (hg.left.of_close hc))).mono fun _ hz =>
      filter_all _ => by
        dsimp only [Pi.sub_apply, e, Face.shift]
        rw [sub_sub_sub_cancel_right, ¡(hz.2), ¡(hz.1)]
  exact ((hf.pull_loc h).and (hf.loc_centered.and ht)).mono fun _ hx =>
    (hx.1.comp_centered (f := f.loc) (to_gap hx.2.1) gap_closed).congr hx.2.2

/-- It suffices to give center, phase and side gaps (for a small factor). -/
lemma mk_of_phase (hf : SharpFace f) (hg : SharpFace g) (ha : hh ^ a ≺[sub] 1)
    (hc : ‖f.center - g.center‖ ≲[sub] hh ^ a)
    (hp : OnPatch YY f.center (fun x => JetAt sub gap (hh ^ a) (f.phase - g.phase) x))
    (hs : OnPatch YY (sp f.center) (fun x => JetAt sub gap (hh ^ a) (f.side - g.side) x)) :
    NearFace f g a :=
  mk hc hp hs (loc_of_chart hf hg (fun hn => ha ((hn.mono level_le_sub).trans hc))
    (chart_of hc (uv_of hp hs)))

end NearFace

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
