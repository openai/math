module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Geo.Patch

/-!
# The patched lift

Balance areas at inner collars. Patch two maps to realize the folding step
by a lift with the right center germs, and the right Jacobian away from the
outer vacancy.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Geo.Rack

open Analysis.AsymptoticField Meridian Pricing Long Settings Set
open scoped FastNormed FastCol FastAv Topology

variable [Scale]


section

open Density in
/-- The disk-average formula for a composite when the outer map's Jacobian
is constant along a homotopy of the boundary circle. -/
lemma disk_chain {g m : Plane → Plane} (hg : Regular g) (hm : Regular m) {x : Plane} (hx : x ≠ 0)
    (c : 𝓡)
    (h : ∀ y, rsq y = rsq x → ∀ z ∈ Icc (0 : 𝓡) 1, jac m ((1 - z) • y + z • g y) = c) :
    diskAvg (jac (fun y => m (g y))) x - c * diskAvg (jac g) x =
    diskAvg (jac m) x - c := by
  let w (p : Plane) := (1 - p.1) • rot p.2 x + p.1 • g (rot p.2 x)
  have hw : Regular w := by unfold w; fun_prop
  have e := action_homotopy hw hm (by simp [w, rot]) c (fun _ hz _ _ =>
    h _ (rsq_rot ..) _ (by simpa using hz))
  simp [w] at e
  rw [action_rot (hm.after hg), action_rot hg, action_rot hm,
    action_rot RegularOn.id, funext jac_id, diskAvg_const] at e
  apply mul_left_cancel₀ (mul_pos (mul_pos two_pos cpi_pos) (rsq_pos.mpr hx)).ne'
  linear_combination e

open Density in
/-- Disk-average compatibility criterion for `l` and `m ∘ g`, before clipping. -/
lemma disk_balance {l g m : Plane → Plane} (hl : Regular l) (hg : Regular g) (hm : Regular m)
    {x : Plane} (hx : x ≠ 0) (a b c : 𝓡) (hb : b ≠ 0)
    (h : ∀ y, rsq y ≤ rsq x →
      a * jac l y + c = b * jac m y + c * jac g y)
    (k : ∀ y, rsq y = rsq x → ∀ z ∈ Icc (0 : 𝓡) 1,
      b * jac m ((1 - z) • y + z • g y) = c) :
    a * diskAvg (jac l) x = b * diskAvg (jac (fun y => m (g y))) x := by
  have link := disk_chain hg hm hx (c / b) (fun _ hy _ hz =>
    (eq_div_iff hb).mpr ((mul_comm ..).trans (k _ hy _ hz)))
  have avg := diskAvg_congr h
  rw [diskAvg_add x ((RegularOn.const _).mul (regular_jac hl)) (.const _),
    diskAvg_add x ((RegularOn.const _).mul (regular_jac hm))
      ((RegularOn.const _).mul (regular_jac hg)),
    diskAvg_mul (regular_jac hl), diskAvg_const, diskAvg_mul (regular_jac hm),
    diskAvg_mul (regular_jac hg)] at avg
  linear_combination (norm := (field_simp; ring)) avg - b * link

lemma jac_even {f : Plane → Plane} (hf : Function.Odd f) (x) : jac f (-x) = jac f x := by
  have h : fderiv 𝓡 f (-x) = fderiv 𝓡 f x := by
    simpa [hf _, fderiv_fun_neg] using (fderiv_comp_smul (f := f) (x := x) (-1 : 𝓡)).symm
  rw [jac, jac, h]

lemma regular_recenter {f : Plane → Plane} (hf : Regular f) (p) : Regular (recenter f p) :=
  (hf.after (by fun_prop)).sub (.const _)

variable [Settings] {t : 𝓡} {x : Plane}

/-- Desired target in the ticket realization (before clipping). -/
def Y (t : 𝓡) (x : Plane) := S (t - 1) (G t x)

lemma S_leg_paid : Paid (tab 200) steps S :=
  S_paid.sub leg_node

lemma Y_paid : Paid (tab 400) steps Y := by
  have hp : Paid (tab 200) steps (fun t => S (t - 1)) :=
    S_paid.reindex prev_tempo leg_prev
  exact (hp.chain G_paid).raise (by ctrop)

lemma Y_cov (t) : Cov B (Y t) := (S_cov _).left (G_cov t)

lemma Leg.jacY (h : Leg t) (x) :
    jac (Y t) x = jac (S (t - 1)) (G t x) * jac (G t) x :=
  jac_comp (S_paid.diff h.prev _) (G_paid.diff h x)

/-- Jacobian matching outside all small cores. -/
lemma Leg.compat (h : Leg t) (hx : Far x) :
    R t * jac (S t) x = R (t - 1) * jac (Y t) x := by
  have hy := (h.safe_expanded hx).weaken (b' := 1) (by norm_num)
  rw [h.node.jacS, charge_zero _ hx, h.jacY, ← mul_assoc,
    h.prev.jacS_out hy, h.jacG, charge_zero _ hx, mul_zero, mul_zero]

/-! ## Clipping the maps at each site -/

def Sclip (i t) := Clip.cut (recenter (S t) (post i)) 1

def Yclip (i t) := Clip.cut (recenter (Y t) (post i)) B

lemma S_clip (i) : Clipped steps (fun t => recenter (S t) (post i)) (Sclip i) :=
  Clip.clipped ((S_leg_paid.raise (by ctrop)).recenter (.const _))
    (fun _ => (S_tri _).recenter _) (fun _ => (S_cov _).recenter_odd (post_center i))
    le_rfl (by ctrop)

lemma Y_clip (i) : Clipped steps (fun t => recenter (Y t) (post i)) (Yclip i) :=
  Clip.clipped (Y_paid.recenter (.const _))
    (fun _ => (show Tri B (Y _) by intro x; rw [Y, S_tri, one_mul, G_tri]).recenter _)
    (fun _ => (Y_cov _).recenter_odd (post_center i)) B_one B_upper

/-! ## The action identities at a site -/

abbrev ringSet : Set 𝓡 := Icc (8 * inner / 2) (2 * (8 * inner))

namespace Leg
variable (h : Leg t) {i : Fin 3} {p : Plane} (hp : Site (some i) p)

include h hp

/-- Exact balance on the disk, before composing. -/
lemma split (hx : rad x < 1 / 4) :
    R t * jac (recenter (S t) p) x + lam (t - 1) =
      R (t - 1) * jac (recenter (S (t - 1)) (G t p)) x +
        lam (t - 1) * jac (recenter (G t) p) x := by
  rw [jac_recenter, jac_recenter, jac_recenter, h.node.jacS, h.prev.jacS, h.jacG,
    charge_inner_local hp hx, charge_inner_local ((G_cov t).site hp) hx,
    charge_local (Finset.mem_univ _) hp hx, r, alpha_step t]
  ring

/-- Interpolating between the identity and `G` in relative coordinates. -/
lemma along (hx : rad x ∈ ringSet)
    {z} (hz : z ∈ Icc (0 : 𝓡) 1)
    (w : Plane) (hw : w = (1 - z) • x + z • recenter (G t) p x) :
    R (t - 1) * jac (recenter (S (t - 1)) (G t p)) w = lam (t - 1) := by
  have hwid : 4 * inner ≤ rad x := by linear_combination hx.1
  have lo : 2 * inner ≤ rad w := hw.symm ▸ h.homotopy hp hwid hz
  have hi : rad w < 1 / 4 := by
    rw [hw, recenter]
    have hd := (h.rad_lip (p + x) p).1
    rw [add_sub_cancel_left] at hd
    ptrop [hz.1, hz.2, hd, hx.2, L_pos, L_big]
  rw [jac_recenter, h.prev.jacS, charge_zero _
    (far ((G_cov t).site hp) hi lo), mul_zero, add_zero]

open Density in
lemma balance (hx : rad x ∈ ringSet) :
    R t * diskAvg (jac (recenter (S t) p)) x =
      R (t - 1) * diskAvg (jac (recenter (Y t) p)) x := by
  have ey : recenter (Y t) p =
      fun y => recenter (S (t - 1)) (G t p) (recenter (G t) p y) := by
    funext y
    rw [recenter, recenter, recenter, add_sub_cancel]
    rfl
  rw [ey]
  have hn : x ≠ 0 := rad_pos.mp (by ctrop [hx.1, L_pos])
  refine disk_balance (regular_recenter (S_paid.reg h.node) _)
    (regular_recenter (G_paid.reg h) _) (regular_recenter (S_paid.reg h.prev) _)
    hn _ _ (lam (t - 1)) h.prev.R_pos.ne' (fun y hy => h.split hp ?_)
    (fun y hy _ hz => h.along hp ?_ hz _ rfl)
  · have : rad y ≤ rad x := le_of_sq_le_sq (by rwa [sq_rad, sq_rad]) (rad_nonneg _)
    ptrop [this, hx.2, L_pos, L_big]
  · rwa [rad, hy]

end Leg

/-! ## The two clipped densities match on the annulus -/

def ρ (i t x) := R t * jac (Sclip i t) x

def η (i t x) := R (t - 1) * jac (Yclip i t) x

lemma dyeρ (i) : Dye ((tab 20000) ^ 2) steps (ρ i) :=
  ((S_clip i).dye).factor (R_tempo.mono leg_node)
    (fun _ h => (Leg.node h).R_pos)
    (fun _ h => by ctrop [(Leg.node h).R_pos, (Leg.node h).R_upper])
    (fun _ h => by ctrop [(Leg.node h).R_lower])

lemma dyeη (i) : Dye ((tab 20000) ^ 2) steps (η i) :=
  ((Y_clip i).dye).factor (R_tempo.comp prev_tempo leg_prev)
    (fun _ h => (Leg.prev h).R_pos)
    (fun _ h => by ctrop [(Leg.prev h).R_pos, (Leg.prev h).R_upper])
    (fun _ h => by ctrop [(Leg.prev h).R_lower])

lemma Leg.ρ_neg (h : Leg t) (i x) : ρ i t (-x) = ρ i t x := by
  rw [ρ, ρ, jac_even ((S_clip i).odd h)]

lemma Leg.η_neg (h : Leg t) (i x) : η i t (-x) = η i t x := by
  rw [η, η, jac_even ((Y_clip i).odd h)]

open Density in
lemma Leg.annulus (h : Leg t) {i : Fin 3}
    (hx : rad x ∈ ringSet) :
    Density.map (ρ (some i) t) x = Density.map (η (some i) t) x := by
  let j := some i
  have wide : 2 * inner < rad x := by linear_combination hx.1 + 2 * inner_pos
  have hn := rad_pos.mp ((mul_pos zero_lt_two inner_pos).trans wide)
  have away (y) (hy : rsq y = rsq x) : (tab 100)⁻¹ ≼ₐ rad y := by
    ptrop [hy, wide, L_pos, L_le]
  apply Density.map_congr
  · intro y hy
    have hi : rad y < 1 / 4 := by ptrop [hx.2, hy, L_pos, L_big]
    have lo : 2 * inner < rad y := by rwa [rad, hy]
    have ev : ∀ᶠ z in 𝓝 y, (tab 100)⁻¹ ≼ₐ rad z := by
      filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds lo)] with z hz
      scales [hz]
    rw [ρ, η, jac_congr (ev.mono ((S_clip j).outer h)),
      jac_congr (ev.mono ((Y_clip j).outer h)), jac_recenter, jac_recenter]
    exact h.compat (far (post_site j) hi lo.le)
  · unfold ρ η
    rw [diskAvg_mul (regular_jac ((S_clip j).reg h)),
      diskAvg_mul (regular_jac ((Y_clip j).reg h)),
      diskAvg_jac_eq_of_sphere ((S_clip j).reg h)
        (regular_recenter (S_paid.reg h.node) _) hn
        (fun y hy => (S_clip j).outer h y (away y hy)),
      diskAvg_jac_eq_of_sphere ((Y_clip j).reg h)
        (regular_recenter (Y_paid.reg h) _) hn
        (fun y hy => (Y_clip j).outer h y (away y hy))]
    exact h.balance (post_site j) hx

lemma thread_inner (i : Fin 3) :
    Thread ((tab 20000) ^ 2) steps (8 * inner) (ρ (some i)) (η (some i)) where
  left := dyeρ _
  right := dyeη _
  pos := by scales []
  limited := by scales []
  annulus h _ := Leg.annulus h

/-! ## Linear action in a tiny core -/

/-- Disk radius at a node. -/
def rim (t) := csqrt (R t)

/-- Ratio between pillow scales. -/
def ratio (t) := rim t / rim (t - 1)

lemma Node.rim_pos (h : Node t) : 0 < rim t := csqrt_pos.mpr h.R_pos

lemma Node.rim_sq (h : Node t) : rim t ^ 2 = R t := sq_csqrt h.R_pos.le

lemma Node.rim_lo (h : Node t) : 1 ≼ₐ rim t := by ctrop [h.rim_sq, h.R_lower]

lemma Node.rim_hi (h : Node t) : rim t ≼ₐ 1 := by ctrop [h.rim_sq, h.R_upper, h.R_pos]

lemma Leg.ratio_pos (h : Leg t) : 0 < ratio t :=
  div_pos h.node.rim_pos h.prev.rim_pos

lemma Leg.ratio_lo (h : Leg t) : 1 ≼ₐ ratio t := by
  unfold ratio; ctrop [h.node.rim_lo, h.prev.rim_pos, h.prev.rim_hi]

lemma Leg.ratio_hi (h : Leg t) : ratio t ≼ₐ 1 := by
  unfold ratio; ctrop [h.node.rim_hi, h.prev.rim_lo]

lemma Leg.ratio_sq (h : Leg t) : ratio t ^ 2 = R t / R (t - 1) := by
  rw [ratio, div_pow, h.node.rim_sq, h.prev.rim_sq]

lemma rim_tempo : Tempo nodes rim := R_tempo.csqrt (fun _ => Node.R_pos)

lemma ratio_tempo : Tempo steps ratio :=
  (rim_tempo.mono leg_node).div (rim_tempo.comp prev_tempo leg_prev)
    (fun _ h => (Leg.prev h).rim_pos.ne')

omit [Settings] in
lemma near_tiny {a : 𝓡} (ha : 0 < a) (hx : cmag x ≺ₐ a) :
    ∀ᶠ y in 𝓝 x, cmag y ≺ₐ a := by
  have hc : ContinuousAt (fun y => rad (y - x)) x :=
    (continuous_rad.comp (continuous_id.sub continuous_const)).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds
    (show rad (x - x) < a / clogN by rw [sub_self]; ptrop [ha]))] with y hy
  ptrop [hy, ha, hx]

lemma scale_core {f : Plane → Plane} (h : Node t)
    (hf : ∀ y, cmag y ≺ₐ (tab 20000)⁻¹ → f y = sigma • y)
    (hx : cmag x ≺ₐ (tab 20000)⁻¹) :
    Density.map (fun y => R t * jac f y) x = (rim t * sigma) • x := by
  rw [Density.map_of_const ((rim t * sigma) ^ 2), csqrt_sq_eq_abs,
    abs_of_pos (by ctrop [h.rim_pos])]
  intro y hy
  have hy' : cmag y ≺ₐ (tab 20000)⁻¹ := by ptrop [hx, hy]
  rw [jac_congr ((near_tiny (by ctrop) hy').mono hf), jac_smul, mul_pow, h.rim_sq]

/-- The change in domain used for correcting the inner density. -/
def adapt (i : Fin 3) (t : 𝓡) := sew (8 * inner) (ρ (some i) t) (η (some i) t)

lemma Leg.adapt_core (h : Leg t) (i : Fin 3) (hx : cmag x ≺ₐ (tab 20000)⁻¹) :
    adapt i t x = ratio t • x := by
  have hy : cmag (ratio t • x) ≺ₐ (tab 20000)⁻¹ := by ptrop [hx, h.ratio_hi]
  have hx' : rad x ≤ 2 * (8 * inner) := by ptrop [hx, L_pos, L_le]
  let d := thread_inner i
  rw [adapt, d.inner h hx']
  apply (d.right.ink h).bij.1
  rw [d.apply h]
  unfold ρ η
  rw [scale_core h.node ((S_clip _).inner h) hx,
    scale_core h.prev ((Y_clip _).inner h) hy, smul_smul, ratio]
  congr 1
  field_simp [h.prev.rim_pos.ne']

end

/-!
## Lift taking `S t` to `Y t` off the holes

Patch the two maps in the disks around the branch sites to special
germs. Then take `Y'` after inverse `S'`,
obtaining a global lift `F`
with constant Jacobian except near outer.
-/

/-- Patch zone. The maps are modified strictly within this radius. -/
abbrev zone (i) := 8 * r i

lemma zone_lower (i) : 2 * r i ≤ zone i := by linear_combination 6 * r_pos i
lemma zone_small (i) : zone i < 1 / 4 := by ctrop [r_tiny i]
lemma zone_away {i x} (hx : zone i ≤ rad x) : (tab 100)⁻¹ ≼ₐ rad x := by
  ctrop [hx, r_price i, r_pos i]

variable [Settings] {t : 𝓡}

lemma Safe.zone {x} (hx : Safe t 1 x) : Away zone x := by
  intro i p hp
  exact le_trans (by kst [r_pos i, e_lower i t, two8]) (hx i p hp)

/-- Local patch piece for `Y`. -/
def Ypiece : Corner → 𝓡 → Plane → Plane
| none => Yclip none
| some i => fun t x => Yclip (some i) t (adapt i t x)

/-- Patch `S` around sites via `Sclip`. -/
def S' (t) := patch (S t) (fun i => Sclip i t)

/-- Patch `Y` around sites via `Yclip` and the inner density correction `adapt`. -/
def Y' (t) := patch (Y t) (fun i => Ypiece i t)

lemma S_work : Patchwork (tab 20000) steps 1 zone S Sclip where
  base := S_leg_paid.raise (by ctrop)
  pieces i := (S_clip i).toTrain
  patches h := ⟨zone_small, S_cov _, fun i => (S_clip i).odd h,
    fun i _ hx => (S_clip i).outer h _ (zone_away hx)⟩

lemma Y_work : Patchwork (tab 2000000) steps B zone Y Ypiece where
  base := Y_paid.raise (by ctrop)
  pieces
  | none => (Y_clip none).raise (by ctrop)
  | some i => ((Y_clip (some i)).chain (thread_inner i).paid).raise (by ctrop)
  patches h := by
    refine ⟨zone_small, Y_cov _, ?_, ?_⟩
    · intro i x
      cases i with
      | none => exact (Y_clip none).odd h x
      | some i =>
        simp only [Ypiece, adapt]
        rw [(thread_inner i).odd h (Leg.ρ_neg h _) (Leg.η_neg h _), (Y_clip _).odd h]
    · intro i x hx
      rw [← (Y_clip i).outer h _ (zone_away hx)]
      cases i with
      | none => rfl
      | some i =>
        simp only [Ypiece, adapt]
        rw [(thread_inner i).outer h
          ((half_le_self (thread_inner i).pos.le).trans hx)]

lemma S'_paid : Paid (tab 20000) steps S' := S_work.paid
lemma Y'_paid : Paid (tab 2000000) steps Y' := Y_work.paid

/-- The patched lift `Y'` after inverse `S'`. -/
def F (t) (x) := Y' t (undo (S' t) x)

lemma F_paid : Paid (tab 3000000) steps F :=
  (Y'_paid.chain S'_paid.inv).raise (by ctrop)

namespace Leg

variable (h : Leg t)
include h

lemma F_cov : Cov B (F t) :=
  (Y_work.patches h).patch_cov.right
    ((S_work.patches h).patch_cov.inv_one (S'_paid.bij h))

lemma F_S' (x) : F t (S' t x) = Y' t x := by rw [F, S'_paid.undo_apply h]

lemma F_move {x} (hx : Safe t 1 x) : F t (S t x) = Y t x :=
  calc
    _ = F t (S' t x) := congrArg _ ((S_work.patches h).exterior hx.zone).symm
    _ = Y' t x := h.F_S' _
    _ = _ := (Y_work.patches h).exterior hx.zone

lemma inner_match {i : Fin 3} {p x} (hp : Site (some i) p)
    (hx : rad x ≤ zone (some i)) :
    R t * jac (S' t) (p + x) = R (t - 1) * jac (Y' t) (p + x) := by
  have hd : rad x < 1 / 4 := hx.trans_lt (zone_small _)
  rw [S', Y', (S_work.patches h).jac_near hp hd, (Y_work.patches h).jac_near hp hd]
  simp only [Ypiece, adapt]
  rw [jac_comp ((Y_clip _).diff h _) ((thread_inner i).paid.diff h _), ← mul_assoc]
  exact ((thread_inner i).jacobian h hx).symm

lemma weighted {x} (hx : ∀ p, Site none p → zone none < rad (x - p)) :
    R t * jac (S' t) x = R (t - 1) * jac (Y' t) x := by
  by_cases hc : ∀ i p, Site i p → zone i < rad (x - p)
  · rw [S', Y', jac_congr ((S_work.patches h).exterior_germ hc),
      jac_congr ((Y_work.patches h).exterior_germ hc)]
    exact h.compat (fun i p hp => (zone_lower i).trans (hc i p hp).le)
  push Not at hc
  obtain ⟨i, p, hp, hd⟩ := hc
  cases i with
  | none => exact False.elim ((hx p hp).not_ge hd)
  | some i => simpa using h.inner_match hp hd

/-- Image bound for the potential exceptional disk. -/
lemma outer_image {p x} (hp : Site none p) (hx : rad (x - p) ≤ zone none) :
    rad (S' t x - p) ≤ 9 * outer := by
  obtain ⟨y, hy⟩ := (S_paid.bij h.node).2 (S' t x)
  have hb : rad (y - p) ≤ zone none := by
    by_contra! hy'
    have hw := S_work.patches h
    rw [← hw.shift_back hp hy'.le, S', hw.around hp (hx.trans_lt (hw.small _))] at hy
    exact hy'.not_ge (((S_clip none).bij h).1 (add_left_cancel hy) ▸ hx)
  have hm : rad (S t y - y) ≤ outer := by
    ctrop [h.node.shift y, outer_pos]
  change _ ≤ 8 * outer at hb
  rw [← hy, ← sub_add_sub_cancel _ y p]
  exact (rad_add_le ..).trans (by linear_combination hb + hm)

lemma jacF {x} (hx : ∀ p, Deck p → 9 * outer < rad (x - p)) :
    R (t - 1) * jac (F t) x = R t := by
  obtain ⟨y, rfl⟩ := (S'_paid.bij h).2 x
  apply mul_right_cancel₀ (S'_paid.fare h y).pos.ne'
  rw [mul_assoc, ← jac_comp (F_paid.diff h _) (S'_paid.diff h y), funext (h.F_S')]
  exact (h.weighted (fun p hp => lt_of_not_ge (fun hy =>
    (hx p (site_none.mp hp)).not_ge (h.outer_image hp hy)))).symm

end Leg

/-! ## The core action, linear relative to each site -/

abbrev coreSize := (tab 30000)⁻¹

abbrev InCore (x : Plane) := cmag x ≺ₐ coreSize

def stretchSite (t : 𝓡) : Corner → 𝓡
| none => 1
| some _ => ratio t

namespace Leg

variable (h : Leg t)
include h

lemma stretch_lo : ∀ i, 1 ≼ₐ stretchSite t i
| none => by rw [stretchSite]; ctrop
| some _ => h.ratio_lo

lemma Ypiece_core {x} (hx : cmag x ≺ₐ (tab 20000)⁻¹) :
    ∀ i, Ypiece i t x = stretchSite t i • sigma • x
| none => by rw [stretchSite, one_smul]; exact (Y_clip none).inner h _ hx
| some i => by
    simp only [Ypiece, stretchSite, h.adapt_core i hx]
    rw [(Y_clip _).inner h _ (by ptrop [hx, h.ratio_hi]), smul_comm]

lemma core {x p : Plane} {i} (hp : Site i p) (hx : InCore x) :
    F t (p + x) = F t p + stretchSite t i • x := by
  let y := sigma⁻¹ • x
  have sy : sigma • y = x := smul_inv_smul₀ (by ctrop) x
  have hy : cmag y ≺ₐ (tab 20000)⁻¹ := by ptrop [hx]
  have hd : rad y < 1 / 4 := by ptrop [hy]
  have hS : S' t (p + y) = p + x := by
    rw [S', (S_work.patches h).near hp hd, (S_cov t).center hp.center, expand_one,
      (S_clip _).inner h _ hy, sy]
  rw [← hS, h.F_S', Y', (Y_work.patches h).near hp hd, (Y_cov t).center hp.center,
    h.F_cov.center hp.center, h.Ypiece_core hy, sy]

lemma outer_core {x} (hx : InCore x) : F t x = x := by
  have := h.core (site_none.mpr deck_zero) hx
  rwa [zero_add, h.F_cov.center center_zero, map_zero, stretchSite, one_smul, zero_add] at this

end Leg

/-- Outside all cores. -/
def OffCore (x : Plane) : Prop := ∀ p, Center p → ¬ InCore (x - p)

lemma Leg.offCore (h : Leg t) {x} (hx : OffCore x) : OffCore (F t x) := by
  intro q hq hc
  obtain ⟨i, hi⟩ := center_site hq
  obtain ⟨p, hp, rfl⟩ := h.F_cov.site_lift hi
  let y := (stretchSite t i)⁻¹ • (F t x - F t p)
  have hy : InCore y := by ptrop [hc, h.stretch_lo i]
  have e : x = p + y := by
    apply (F_paid.bij h).1
    rw [h.core hp hy, smul_inv_smul₀ (by ctrop [h.stretch_lo i]), add_sub_cancel]
  apply hx p hp.center
  rwa [e, add_sub_cancel_left]

/-! ## Controlling the Jacobian error by depth in the pillow -/

/-- Disk of sufficient depth, in unit pillow coordinates. -/
def Deep (y) := K ^ 3 * outer ^ 2 ≤ 1 - rsq y

lemma Deep.move {y z} (hy : Deep y) (he : rsq z ≤ rsq y) : Deep z :=
  le_trans hy (sub_le_sub_left he _)

lemma Deep.away {x} (hd : Deep (pillow.proj x)) (hx : ¬ Deck x)
    (p) (hp : Deck p) : 9 * outer < rad (x - p) := by
  by_contra! he
  have hy : rad (x - p) < 1 / 4 := by
    ptrop [he, L_pos, L_big]
  have hm : cmag (x - p) ≤ 1 / 2 := (cmag_le_rad _).trans (hy.le.trans (by norm_num))
  have hn : x - p ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ hp))
  rw [← sub_add_cancel x p, pillow_good.deck _ hp, Deep] at hd
  have h9 : (9 : 𝓡) ≤ 2 ^ 4 := by norm_num
  ptrop (mode := sharp) [large, hd, he, h9, L_pos, (depth _ hm hn).1]

lemma Node.clear_S {x} (h : Node t) (hx : Safe t 1 x) : PClear (S t x) :=
  h.S_pclear (hx.pclear (by norm_num))

lemma Node.deep (h : Node t) {x} (hx : Safe t 1 x) :
    Deep (pillow.proj (S t x)) := by
  obtain ⟨p, hp, hm⟩ := deck_reduce (S t x)
  have hw : PClear (S t x - p) := by rw [sub_eq_add_neg]; exact (h.clear_S hx).add hp.center.neg
  rw [← sub_add_cancel (S t x) p, pillow_good.deck _ hp, Deep]
  have hsep : K ^ 4 * outer ≤ rad (x - p) :=
    (e_lower none t).trans (by simpa using hx none p (site_none.mpr hp))
  have hs : rad (S t x - x) ≤ outer := by
    ctrop [h.shift x, outer_pos]
  have ht := rad_triangle x (S t x) p
  rw [rad_sub_rev x (S t x)] at ht
  have hn : 0 < 1 - rsq (pillow.proj (S t x - p)) :=
    sub_pos.mpr (pillow_good.inside (fun hd => hw.not_center hd.center))
  ptrop (mode := sharp) [large, hn, ht, hs, hsep, L_pos,
    (depth _ hm (fun e => hw.not_center (e.symm ▸ center_zero))).2]

end HarmonicTransfer.FoldingLayer.Geo.Rack

end

end OAI.MathematicalPhysics.NavierStokes
