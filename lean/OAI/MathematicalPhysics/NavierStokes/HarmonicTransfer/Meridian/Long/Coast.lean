module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Foot

/-!
# The model on the cover

Patch the two branch dynamics into the covering-plane cat map. We
obtain a cooperative equivariant map with strictly positive derivative
entries (in one fixed frame), uniformly controlled one-step expansion,
and an escape weight ensuring slow variation past centers. It has two
scales of regularity: ordinary (on regions well clear of centers)
and polylogarithmic (everywhere). Choice of slowdown exponents 3,4
and cutoff scales is to tolerate perturbations later on.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology

variable [Scale]

/-- Good return-map dynamics, aimed at robust iteration on the cover.
κ controls one-step expansion (`advance κ` in a fixed max norm). -/
structure Return (F : Plane → Plane) (w : Plane → 𝓡) (κ : 𝓡) : Prop where
  reg : Regular F
  inverse : ∃ G, Regular G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F
  odd (x) : F (-x) = - F x
  deck (x) {d} : Deck d → F (x + d) = F x + cat 1 d
  area (x) : jac F x = 1
  poly (x) : PolyJet F x
  sun (x) : Sunlit (jacD F x) (w x) κ

/-- Compatibility with escape weight. -/
structure Ride (F : Plane → Plane) (w : Plane → 𝓡) (κ : 𝓡) : Prop extends Return F w κ where
  change (x) : Limited (w (F x) - w x)

lemma clock_one : 1 ≼ₐ clogN := by ptrop

namespace Return

variable {F G : Plane → Plane} {w : Plane → 𝓡} {κ : 𝓡}
variable (h : Return F w κ)

include h

lemma center {x} (hx : Center x) : F x = cat 1 x := by
  have e := h.deck (-x) hx
  rw [map_add, h.odd, neg_add_cancel_left] at e
  apply smul_right_injective _ (two_ne_zero' 𝓡)
  simp only [two_smul]
  exact (eq_neg_add_iff_add_eq.mp e)

lemma deriv_bound (x v) : cmag (fderiv 𝓡 F x v) ≤ (4 * advance κ) * cmag v := by
  have hw := world_cmag (jacD F x (diag v))
  rw [jacD_world, world_diag] at hw
  calc
    _ ≤ _ := hw
    _ ≤ 2 * (advance κ * cmag (diag v)) :=
        mul_le_mul_of_nonneg_left ((h.sun x).upper _) zero_le_two
    _ ≤ 2 * (advance κ * (2 * cmag v)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (diag_cmag _) (cexp_nonneg _)) zero_le_two
    _ = _ := by ring

lemma deriv_inv_bound (hG : Regular G) (he : Function.RightInverse G F) (y v) :
    cmag (fderiv 𝓡 G y v) ≤ (16 * advance κ) * cmag v := by
  have e : fderiv 𝓡 F (G y) (fderiv 𝓡 G y v) = v := by
    have hf := fderiv_comp y ((h.reg.regAt (x := G y) univ_mem).diff)
      ((hG.regAt univ_mem).diff)
    rw [show F ∘ G = id from funext he, fderiv_id] at hf
    exact DFunLike.congr_fun hf.symm v
  refine (lower_lip (h.area (G y)) (h.deriv_bound _) _).trans_eq ?_
  rw [e]; ring

lemma distance (ha : Limited (advance κ)) (x y) :
    Like (rad (F x - F y)) (rad (x - y)) := by
  obtain ⟨G, hG, hl, hr⟩ := h.inverse
  have he := regular_lip hG (h.deriv_inv_bound hG hr) (F x) (F y)
  rw [hl, hl] at he
  exact ⟨by ptrop [ha, regular_lip h.reg h.deriv_bound x y], by ptrop [ha, he]⟩

lemma clear (ha : Limited (advance κ)) {x} (hx : Clear x) : Clear (F x) := by
  intro c hc
  obtain ⟨y, rfl⟩ := (cat_bij clock_one).2 c
  have hy := (cat_center_iff clock_one cInt.one_mem _).mp hc
  rw [← h.center hy]
  ptrop [hx y hy, (h.distance ha x y).2]

end Return

/-! ## Construction -/

/-- Escape weight. -/
def weight : Plane → 𝓡 :=
  put fun i _ v => i.wait v

/-- Patch modifications of the identity at centers. -/
def modify (f : Corner → Plane → Plane) : Plane → Plane :=
  put fun i c v => c + f i v

def kick (i : Corner) := cat (-1) ∘ i.foot
def unkick (i : Corner) := i.back ∘ cat 1

/-- Model map on the covering plane. -/
def coast := cat 1 ∘ modify kick

variable {i : Corner} {x y c : Plane}

lemma weight_core (s : Site i c) (r : rad x < 3 / 8) : weight (c + x) = i.wait x :=
  put_eq (f := fun i _ v => i.wait v) (g := fun _ => 1)
    (fun j _ _ _ b _ => j.wait_outer ((by unfold radius; norm_num : radius ≤ 1 / 8).trans b.le)) s r

lemma one_weight (x) : 1 ≤ weight x := by
  obtain ⟨i, c, v, s, r, rfl⟩ := presentation x
  rw [weight_core s r]
  exact i.one_wait v

lemma weight_pos (x) : 0 < weight x := zero_lt_one.trans_le (one_weight x)

lemma weight_periodic : LatticePeriodic weight := by
  intro d h x
  obtain ⟨i, c, v, s, r, rfl⟩ := presentation x
  rw [add_right_comm, weight_core (s.add h) r, weight_core s r]

lemma weight_even (x) : weight (-x) = weight x := by
  obtain ⟨i, c, v, s, r, rfl⟩ := presentation x
  rw [neg_add, weight_core s.neg (by rwa [rad_neg]), weight_core s r, i.wait_even]

lemma Orb.weight_eq (o : Orb x y) : weight x = weight y := by
  rcases o with h | h
  · rw [← weight_periodic _ h y, add_sub_cancel]
  · rw [← weight_even y, ← weight_periodic _ h (-y), add_comm x y, neg_add_cancel_left]

private lemma off_reg' (i) : RegularOn (off i) (univ ∩ {x | gap i x < 3 / 8}) :=
  (off_reg i).mono fun _ h => lt_trans h.2 (by norm_num)

lemma weight_regular : Regular weight :=
  slot_reg .univ .id fun i =>
    (i.regular_wait.comp (off_reg' i) (mapsTo_univ ..)).congr fun x h => by
      simpa using weight_core (off_site i x) (x := off i x) h.2

lemma weight_continuous : Continuous weight :=
  continuousOn_univ.mp weight_regular.continuousOn

lemma weight_like (hc : Site i c) (hx : rad (x - c) < 3 / 8) :
    Like (weight x) ((max mesh (rad (x - c))) ^ degree i)⁻¹ := by
  have e := weight_core hc hx
  rw [add_sub_cancel] at e
  rw [e, Corner.wait]
  obtain ⟨h, k⟩ : Like (i.gain (x - c)) (size (x - c) ^ degree i) := i.like
    ⟨mesh_size _, max_le (by ptrop [mesh_tiny]) (le_of_lt (hx.trans (by norm_num)))⟩
  unfold size at h k
  have hp := (i.gain_mem (x - c)).1
  exact ⟨by ptrop [hp, k, h], by ptrop [hp, h]⟩

lemma limited_weight (hx : Clear x) : Limited (weight x) := by
  obtain ⟨i, c, s, r⟩ := slot x
  have e := (weight_like s r).1
  have h := hx c s.center
  have m := le_max_right mesh (rad (x - c))
  cases i <;> simp only [degree] at e <;> ptrop [h, e, m]

section

def Trim (f : Corner → Plane → Plane) := ∀ i x, 1 / 8 < rad x → f i x = x

variable {f g : Corner → Plane → Plane}

lemma modify_core (hf : Trim f) (s : Site i c) (r : rad x < 3 / 8) :
    modify f (c + x) = c + f i x :=
  put_eq (f := fun i c v => c + f i v) (g := id)
    (fun j _ _ _ b _ => by rw [hf j _ b]; rfl) s r

lemma modify_regular (hf : Trim f) (h : ∀ i, Regular (f i)) : Regular (modify f) :=
  slot_reg .univ .id fun i =>
    ((RegularOn.id.sub (off_reg' i)).add ((h i).comp (off_reg' i) (mapsTo_univ ..))).congr
      fun x s => by simpa using modify_core hf (off_site i x) (x := off i x) s.2

lemma modify_inverse (hf : Trim f) (hg : Trim g)
    (e : ∀ i x, g i (f i x) = x) (x) : modify g (modify f x) = x := by
  obtain ⟨i, c, v, s, r, rfl⟩ := presentation x
  rw [modify_core hf s r, modify_core hg s, e]
  by_contra! t
  have z := hg i (f i v) (lt_of_lt_of_le (by norm_num) t)
  rw [e] at z
  exact r.not_ge (z.symm ▸ t)

end

lemma kick_trim : Trim kick := by
  intro i x h
  have e := i.foot_outer (lt_trans (by unfold radius; norm_num) h)
  rw [kick, Function.comp_apply, e, cat_neg_cat _ clock_one]

lemma coast_regular : Regular coast := by
  have h i : Regular (kick i) := i.foot_regular.clm _
  exact (modify_regular kick_trim h).clm _

lemma coast_inverse :
    ∃ G, Regular G ∧ Function.LeftInverse G coast ∧ Function.RightInverse G coast := by
  have e₁ i x : unkick i (kick i x) = x := by
    simp only [unkick, kick, Function.comp_apply, cat_cat_neg _ clock_one, Corner.back_foot]
  have e₂ i x : kick i (unkick i x) = x := by
    simp only [unkick, kick, Function.comp_apply, Corner.foot_back, cat_neg_cat _ clock_one]
  have ht : Trim unkick := by
    intro i x h
    have e := e₁ i x
    rwa [kick_trim i x h] at e
  have hr i : Regular (unkick i) := i.back_regular.comp (by fun_prop) (mapsTo_univ ..)
  refine ⟨modify unkick ∘ cat (-1),
    (modify_regular ht hr).comp (by fun_prop) (mapsTo_univ ..), fun x => ?_, fun x => ?_⟩
  · simp only [coast, Function.comp_apply, cat_neg_cat _ clock_one,
      modify_inverse kick_trim ht e₁]
  · simp only [coast, Function.comp_apply, modify_inverse ht kick_trim e₂, cat_cat_neg _ clock_one]

lemma coast_core (s : Site i c) (r : rad x < 3 / 8) :
    coast (c + x) = cat 1 c + i.foot x := by
  rw [coast, Function.comp_apply, modify_core kick_trim s r, map_add, kick,
    Function.comp_apply, cat_cat_neg _ clock_one]

lemma coast_odd (x) : coast (-x) = -coast x := by
  obtain ⟨i, c, v, s, r, rfl⟩ := presentation x
  rw [neg_add, coast_core s.neg (by rwa [rad_neg]), coast_core s r, map_neg, i.foot_neg, neg_add]

lemma coast_deck (x) {d} (hd : Deck d) :
    coast (x + d) = coast x + cat 1 d := by
  obtain ⟨i, c, v, s, r, rfl⟩ := presentation x
  rw [add_right_comm, coast_core (s.add hd) r, coast_core s r, map_add, add_right_comm]

lemma site_nhds (r : rad (x - c) < 3 / 8) :
    ∀ᶠ y in 𝓝 x, rad (y - c) < 3 / 8 :=
  (continuous_rad.comp (continuous_id.sub continuous_const)).continuousAt.eventually
    (gt_mem_nhds r)

lemma coast_chart (s : Site i c) (r : rad (x - c) < 3 / 8) :
    coast =ᶠ[𝓝 x] fun y => cat 1 c + i.foot (y - c) :=
  (site_nhds r).mono fun _ ry => by simpa using coast_core s ry

lemma coast_return : Return coast weight rate := by
  have f (x) : Sunlit (jacD coast x) (weight x) rate ∧ jac coast x = 1 ∧ PolyJet coast x := by
    obtain ⟨i, c, s, r⟩ := slot x
    have e := coast_chart s r
    have w := weight_core s r
    rw [add_sub_cancel] at w
    rw [w]
    exact ⟨(i.chart e).1, (i.chart e).2, i.chart_poly e⟩
  exact ⟨coast_regular, coast_inverse, coast_odd, coast_deck,
    fun x => (f x).2.1, fun x => (f x).2.2, fun x => (f x).1⟩

lemma coast_clear (hx : Clear x) : Clear (coast x) :=
  coast_return.clear rate_factor.limited hx

lemma coast_ride : Ride coast weight rate := by
  refine ⟨coast_return, fun x => ?_⟩
  by_cases hx : Clear x
  · exact (limited_weight (coast_clear hx)).sub (limited_weight hx)
  obtain ⟨i, c, v, s, r, rfl⟩ := presentation x
  have t := s.move (cat_center clock_one cInt.one_mem s.center)
  have n := (anear_iff_rad _ _).mp (s.near (by rwa [add_sub_cancel_left]) hx)
  rw [add_sub_cancel_left] at n
  rw [coast_core s r, weight_core t (by ptrop [n, (i.foot_like v).1]), weight_core s r]
  exact i.foot_wait_change v

lemma coast_av (hx : Clear x) : AvMapAt coast x := by
  refine ⟨⟨_, univ_mem, coast_regular⟩, ?_⟩
  filter_upwards [clear_eventually hx] with y hy
  obtain ⟨i, c, s, r⟩ := slot y
  exact (i.chart_arch (coast_chart s r) (hy c s.center)).map

/-! ## Fuse scales

Safe zone (`Safe`: weight up to logarithmic scale) for actual iterations
and exact projection formulas. The perturbations can be cut off at a
slightly larger threshold, the fuse. `Hot` is the zone where they may be
active; it allows ordinary factors, so is stable under short journeys.
An even looser cap `limitW` gives room for a compactness argument.
These thresholds are all chosen strictly within the mesh regime. -/

def fuse : 𝓡 := crpow clogN (103 / 100)
def limitW : 𝓡 := crpow clogN (21 / 20)

def Safe (x) := weight x ≼ₐ clogN
def Hot (x) := weight x ≼ₐ fuse

lemma clear_safe (hx : Clear x) : Safe x := by unfold Safe; ptrop [limited_weight hx]

lemma Safe.transfer (h : Safe x) (e : Limited (weight y - weight x)) : Safe y := by
  unfold Safe at *; ptrop [h, e]

lemma fuse_pos : 0 < fuse := crpow_pos clogN_pos.ne' _
lemma clock_fuse : clogN ≺ₐ fuse := by unfold fuse; ptrop
lemma one_fuse : 1 ≺ₐ fuse := by unfold fuse; ptrop

lemma Safe.low (h : Safe x) : weight x ≺ₐ fuse := by
  ptrop [show weight x ≼ₐ clogN from h, clock_fuse]

lemma Safe.hot (h : Safe x) : Hot x := by unfold Hot; ptrop [h.low]

lemma low_hot (h : weight x ≤ 2 * fuse) : Hot x := by
  unfold Hot; ptrop [weight_pos x, h]

lemma Hot.transfer (h : Hot x) (k : Limited (weight y - weight x)) : Hot y := by
  unfold Hot at *; ptrop [one_fuse, k, h]

lemma Hot.below (h : Hot x) : weight x < limitW := by
  unfold Hot fuse at h; unfold limitW; ptrop [h]

lemma below_clearance (b : weight x ≤ limitW) (h : Center c) :
    mesh ≺ₐ rad (x - c) := by
  rcases lt_or_ge (rad (x - c)) (3 / 8) with r | r
  · obtain ⟨i, s⟩ := center_site h
    have e := (weight_like s r).2
    unfold limitW at b
    cases i <;> simp only [degree, mesh] at * <;> ptrop [b, e, weight_pos x]
  · ptrop [r, mesh_tiny]

lemma below_pclear (b : weight x ≤ limitW) : PClear x :=
  fun _ h => by ptrop [below_clearance b h, mesh_poly]

lemma Hot.pclear (h : Hot x) : PClear x := below_pclear h.below.le
lemma Safe.pclear (h : Safe x) : PClear x := h.hot.pclear

lemma Hot.not_deck (h : Hot x) : ¬ Deck x := fun d => h.pclear.not_center d.center

lemma Safe.clearance (h : Safe x) (c' : Center c) : clogN⁻¹ ≤ rad (x - c) := by
  change mesh ≤ _
  ptrop [below_clearance h.hot.below.le c']

/-! ## Perturbation scales -/

/-- Cutoff family with variable threshold (parameter = inverse threshold),
so margins calibrated for this family can be used also at lesser scales. -/
def wick (a : 𝓡) (x) := cstep (2 - a * weight x)

/-- Actual perturbation cutoff. -/
def shade := wick fuse⁻¹

lemma wick_bundle_regular : Regular (Function.uncurry wick) :=
  ((RegularOn.const _).sub (RegularOn.id.fst.mul
    (weight_regular.comp RegularOn.id.snd (mapsTo_univ ..)))).cstep

lemma shade_regular : Regular shade :=
  ((RegularOn.const 2).sub ((RegularOn.const fuse⁻¹).mul weight_regular)).cstep

lemma shade_one (h : weight x ≤ fuse) : shade x = 1 :=
  cstep_one_of_one_le (by rw [le_sub_comm, inv_mul_le_iff₀ fuse_pos]; linear_combination h)

lemma shade_zero (h : 2 * fuse ≤ weight x) : shade x = 0 :=
  cstep_zero_of_nonpos (by rw [sub_nonpos, le_inv_mul_iff₀ fuse_pos, mul_comm]; exact h)

lemma wick_jet {s} (h : AJ s weight x (weight x)) (a : 𝓡) : AJ s (wick a) x 1 := by
  rcases le_or_gt a 0 with n | n
  · exact VJet.one.congr (Eventually.of_forall fun y =>
      cstep_one_of_one_le (by
        have := mul_nonpos_of_nonpos_of_nonneg n (weight_pos y).le
        linear_combination this))
  rcases le_or_gt (a * weight x) 2 with u | u
  · exact ((VJetOffset.const _).sub
      ((((VJet.const (A := a) (by ptrop)).mul h).mono
        (by ptrop [n, u, weight_pos x])).offset)).cstep

  · refine (VJet.const (show cmag (0 : 𝓡) ≼ₐ 1 by ptrop)).congr ?_
    have e : Continuous (fun y => a * weight y) := continuous_const.mul weight_continuous
    filter_upwards [e.continuousAt.eventually (lt_mem_nhds u)] with y b
    exact cstep_zero_of_nonpos (sub_nonpos.mpr b.le)

lemma weight_jet (m : Site i c) (r : rad (x - c) < 3 / 8) :
    AJ (rad (x - c)) weight x (weight x) := by
  have e : weight =ᶠ[𝓝 x] fun y => i.wait (y - c) :=
    (site_nhds r).mono fun _ k => by simpa using weight_core m k
  have sh := (shift_jet x c).mono (B := size (x - c)) (by ptrop [rad_size (x - c)])
  rw [e.self_of_nhds]
  exact ((i.wait_jet _).comp (f := fun y => y - c) sh.map).congr e

def Pillow.seed (p : Pillow) : Corner → Plane
  | none => 0
  | some j => p.mark j

/-- Ledger for pricing jets in a slot, up to the loose cap.

Input steps at scale s: distance to center. Projection steps
at d: O(s) for inner corners, O(1) for outer. Depth scale g:
unit, except at outer corner O(s²).

* `rate` matches the slowdowns s³ inner / s⁴ outer with
  respectively quintic pin taper / cubic boundary taper: paying
  two derivatives and still obtaining the slowdown.
* `tiny` for the secondary, inverse-frequency-squared correction.
  Here, g doesn't enter; inner corners get just a linear saving.
  Up through the fuse scale, this suffices (little-o). -/
structure Readout (p : Pillow) (x : Plane) (i : Corner) (s d g : 𝓡) : Prop where
  slot : ∃ c, Site i c ∧ rad (x - c) < 3 / 8 ∧ s = rad (x - c)
  radius : 0 < s
  poly : 1 ≼ₚ s
  d_lim : Limited d
  g_lim : Limited g
  p_lim : Limited (p.proj x)
  brim : i = none → d = 1
  weight_jet : AJ s weight x (weight x)
  proj_jet : AO s p.proj x d
  touch : cmag (p.proj x - p.seed i) ≼ₐ d
  depth : AJ s (fun y => Disk.q (p.proj y)) x g
  rate : weight x * g ^ 3 * d ^ 5 ≼ₐ s ^ 2
  tiny : weight x * d ≺ₐ s ^ 2 * crpow clogN (5 / 3)
lemma Readout.projection {p : Pillow} {s d g} (h : Readout p x i s d g) :
    AJ s p.proj x 1 :=
  (h.proj_jet.mono (by ptrop [h.d_lim])).vjet h.p_lim

namespace Pillow.Good
variable {p : Pillow} (h : p.Good)
include h

lemma seed_limited (i) : Limited (p.seed i) := by
  cases i
  · exact limited_zero
  · exact h.mark_limited _

lemma readout (b : weight x ≤ limitW) : ∃ i s d g, Readout p x i s d g := by
  obtain ⟨i, c, m, r⟩ := slot x
  have k := below_pclear b
  have n : x ≠ c := fun e => k.not_center (e.symm ▸ m.center)
  have sp := rad_pos.mpr (sub_ne_zero.mpr n)
  have a := k c m.center
  have u : ∃ z, Site i z ∧ rad (x - z) < 3 / 8 ∧ rad (x - c) = rad (x - z) := ⟨c, m, r, rfl⟩
  have j := weight_jet m r
  have lim := h.proj_limited m r n

  -- On this regime the weight is comparable to s^(-degree).
  have e := weight_like m r
  rw [max_eq_right (by ptrop [sp, below_clearance b m.center])] at e
  have w := weight_pos x
  unfold limitW at b
  cases i <;> simp only [degree] at e
  · obtain ⟨f, g⟩ := h.outer m r n
    exact ⟨_, _, _, _, u, sp, a, limited_one, by ptrop [r], lim,
      fun _ => rfl, j, f.offset,
      by rw [seed, sub_zero]; exact lim, g, by ptrop [e.1], by ptrop [e.2, b, w, sp]⟩
  · obtain ⟨f, t⟩ := h.inner m r n
    have l : Limited (rad (x - c)) := by ptrop [r]
    have g := Asymptotic.VJet.rsq ((f.mono (B := 1) (by ptrop [l])).vjet lim)
    exact ⟨_, _, _, _, u, sp, a, l, limited_one, lim,
      by simp, j, f, t, (g.mono (by ptrop)).sub .one,
      by ptrop [e.1], by ptrop [e.2, b, w, sp]⟩

end Pillow.Good
end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
