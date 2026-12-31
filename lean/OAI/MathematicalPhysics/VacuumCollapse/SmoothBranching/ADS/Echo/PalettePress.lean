module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteTiles

/-!
# Differentiation of palettes

Part of the echo palette construction (ADS qecho). To check differentiation
in the bulk (including all rim slices), we sample with very small **inward**
steps. We show these shifted samples preserve the palette, then appeal to closure
under limits.

In a patch chart, this means a quiet shift entirely within regularity width;
we can freeze the shift for WF testing. On a rim edge we parametrize the
normal shift by a (scaled, signed) square, so every frozen evaluation stays
on the physical half and samples (a translate of) a full edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Rays Box

/-! ## Disk radii -/

namespace PaletteMap

variable [Zoom] {x y : KESU} {a : ℝ}

theorem tube_iff {x : KV 4} : x ∈ kTube ↔ krad (ksp x) ≤ 1 := by
  rw [← sq_le_one_iff₀ (krad_nonneg _), krad_sq]; rfl

theorem tube_price {x : KV 4} (hx : x ∈ kTube) : Price 0 (ksp x) :=
  price_krad_iff.mp (Price.one.of_le (krad_nonneg _) (tube_iff.mp hx))

theorem half_iff : x ∈ KESU.half ↔ χ x ≤ K.pi/2 := by
  rw [← K.strictAntiOn_cos.le_iff_ge K.pi_div_two_mem_Icc ⟨χ_nonneg _, χ_le_pi _⟩,
    cos_χ, K.cos_pi_div_two]
  rfl

def radius (x : KESU) := krad (ksp (KESU.stereo x))

theorem radius_nonneg (x) : 0 ≤ radius x := krad_nonneg _

theorem radius_price (hx : x ∈ KESU.half) : Price 0 (radius x) :=
  (tube_price (KESU.mapsTo_stereo hx)).krad

theorem radius_exact (hx : x ∈ KESU.half) :
    ExactPrice a (radius x) ↔ ExactPrice a (Rays.s x) :=
  exactPrice_krad_iff.trans (Plan.exact_stereo hx)

theorem radius_mul (hx : x ∈ KESU.half) : radius x * (1 + KESU.z x) = Rays.s x := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (show 0 ≤ KESU.z x from hx)
  rw [radius, stereo_space, krad_smul, abs_inv, abs_of_pos hp, ← s_eq,
    mul_right_comm, inv_mul_cancel₀ hp.ne', one_mul]

theorem radius_s (hx : x ∈ KESU.half) : Rays.s x * radius x = 1 - KESU.z x := by
  apply mul_right_cancel₀ (stereo_unit hx).ne_zero
  rw [mul_assoc, radius_mul hx]
  linear_combination sq_s_add_sq_z x

theorem sin_radius (hx : x ∈ KESU.half) (hy : y ∈ KESU.half) :
    ∃ c, 0 < c ∧ ExactPrice 0 c ∧
      K.sin (χ x - χ y) = (radius x - radius y) * c := by
  have hp := mul_nonneg (s_nonneg x) (s_nonneg y)
  have h := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hx)
    (add_pos_of_pos_of_nonneg zero_lt_one hy)
  have e : ExactPrice 0 ((1 + KESU.z x) * (1 + KESU.z y)) := by
    simpa only [add_zero] using (stereo_unit hx).mul (stereo_unit hy)
  refine ⟨_, half_pos (add_pos_of_pos_of_nonneg h hp), ?_, ?_⟩
  · rw [← sub_zero (0:ℝ)]
    refine ExactPrice.div ⟨e.price.add (((price_s x).mul (price_s y)).mono (add_zero _).ge),
      e.low.of_abs_le ?_⟩ exactPrice_two
    rw [abs_of_pos h]
    exact (le_add_of_nonneg_right hp).trans (le_abs_self _)
  · rw [K.sin_sub, cos_χ, cos_χ]
    change Rays.s x * _ - _ * Rays.s y = _
    linear_combination -(1 + KESU.z y)/2 * radius_mul hx +
      (1 + KESU.z x)/2 * radius_mul hy - (Rays.s y)/2 * radius_s hx +
      (Rays.s x)/2 * radius_s hy

theorem price_radius (hx : x ∈ KESU.half) (hy : y ∈ KESU.half) :
    Price a (radius x - radius y) ↔ Price a (χ x - χ y) := by
  obtain ⟨c, _, hc, e⟩ := sin_radius hx hy
  rw [(eq_div_iff hc.ne_zero).mpr e.symm, hc.div_price_iff, add_zero]
  exact ⟨Price.of_sin (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (χ_nonneg y)).trans (half_iff.mp hx),
     (sub_le_self _ (χ_nonneg x)).trans (half_iff.mp hy)⟩), Price.sin_of⟩

theorem high_radius (hx : x ∈ KESU.half) (hy : y ∈ KESU.half) :
    High a (radius x - radius y) ↔ High a (χ x - χ y) :=
  exists_congr fun _ => and_congr_right fun _ => price_radius hx hy

theorem χ_lt (hx : x ∈ KESU.half) (hy : y ∈ KESU.half)
    (hlt : radius x < radius y) : χ x < χ y := by
  obtain ⟨c, hp, _, e⟩ := sin_radius hx hy
  apply lt_of_not_ge
  intro he
  exact (K.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr he)
    ((sub_le_self _ (χ_nonneg y)).trans (χ_le_pi x))).not_gt
      (e.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hp))

variable {A S : Type} [Reps A S] {D : Set A}

theorem lifts_ktx {f : A → K} {g : A → KV 3} (hf : LiftsOn f D) (hg : LiftsOn g D) :
    LiftsOn (fun x => ktx (f x) (g x)) D := by
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact hf
  | succ i =>
    simp only [ktx_succ]
    exact hg.apply i

theorem lifts_ksp {f : A → KV 4} (hf : LiftsOn f D) :
    LiftsOn (fun x => ksp (f x)) D :=
  .pi (fun i => hf.apply i.succ)

end PaletteMap

/-! ## Presses -/

open PaletteMap

/-- Data for an inward press: `mon q` is its size.
`b` is a bias for sampling directional derivatives. -/
structure Press [Zoom] where
  q : ℝ
  b : KV 4
  pos : 0 < q
  bias : High 0 b

namespace Press

section

variable [Zoom] (M : Press)

def dir (x : KV 4) : KV 4 := M.b - ktx 0 (ksp x)

def push (x : KV 4) : KV 4 := x + mon M.q • M.dir x

theorem push_tick (d x) : M.push (tick d x) = tick d (M.push x) := by
  simp only [push, dir, tick_ksp]
  apply ktx_ext
  · rw [Pi.add_apply, tick_zero, tick_zero, Pi.add_apply, add_right_comm]
  · rw [ksp_add, tick_ksp, tick_ksp, ksp_add]

theorem tight : TightZ M.push where
  lifts := .add .id (.smul (.const _) (.sub (.const _) (lifts_ktx (.const _) (lifts_ksp .id))))
  hol _ ha _ := ha.add (.smul (.const _) (.sub (.const _) (.ktx (.const _) ha.ksp)))
  mapsTo_thick := by
    rintro r _ x _ y ⟨p, hp, hab⟩
    change Price p (y - x) at hab
    refine ⟨p, hp, show Price p (M.push y - M.push x) from ?_⟩
    rw [push, push, add_sub_add_comm, ← smul_sub]
    refine hab.add (((Price.mon _).smul ?_).mono (le_add_of_nonneg_left M.pos.le))
    rw [dir, dir, sub_sub_sub_cancel_left, ← ktx_sub, ← ksp_sub]
    exact Price.ktx (Price.zero.sub .zero) hab.sub_symm.ksp

theorem price_dir {x} (hx : x ∈ kTube) : Price 0 (M.dir x) :=
  M.bias.price.sub (.ktx .zero (tube_price hx))

theorem step {x} (hx : x ∈ kTube) : Price M.q (M.push x - x) := by
  rw [push, add_sub_cancel_left]
  exact ((Price.mon _).smul (M.price_dir hx)).mono (add_zero _).ge

theorem small : 0 ≤ 1 - mon M.q :=
  sub_nonneg.mpr (by simpa only [mon_zero, abs_of_pos (mon_pos _)] using
    ((Price.mon _).high M.pos).abs_lt_mon.le)

theorem inward (x) :
    High M.q (krad (ksp (M.push x)) - (1 - mon M.q) * krad (ksp x)) := by
  obtain ⟨q, hq, he⟩ := M.bias
  rw [← abs_of_nonneg M.small, ← krad_smul]
  refine ⟨_, lt_add_of_pos_right _ hq, Price.krad_sub ?_⟩
  have e : ksp (M.push x) - (1 - mon M.q) • ksp x = mon M.q • ksp M.b := by
    rw [push, ksp_add, ksp_smul, dir, ksp_sub, ksp_ktx, sub_smul, one_smul, smul_sub]
    abel
  rw [e]
  exact (Price.mon _).smul he.ksp

theorem maps : Set.MapsTo M.push kTube kTube := by
  intro x hx
  rw [tube_iff] at hx ⊢
  calc
    _ ≤ mon M.q + (1 - mon M.q) * krad (ksp x) :=
      sub_le_iff_le_add.mp (lt_of_abs_lt (M.inward x).abs_lt_mon).le
    _ ≤ mon M.q + (1 - mon M.q) :=
      add_le_add le_rfl (mul_le_of_le_one_right M.small hx)
    _ = 1 := add_sub_cancel _ _

abbrev move := PaletteMap.lift M.push

theorem move_half : Set.MapsTo M.move KESU.half KESU.half :=
  KESU.mapsTo_unstereo.comp (M.maps.comp KESU.mapsTo_stereo)

theorem move_tight [KGeom] : TightZ M.move KESU.half :=
  tightZ_kesu_unstereo.comp (M.tight.comp_univ tightZ_kesu_stereo)
    (M.maps.comp KESU.mapsTo_stereo)

theorem move_normal {x} (hx : x ∈ KESU.half) (hs : ExactPrice 0 (Rays.s x)) :
    χ (M.move x) < χ x ∧ ExactPrice M.q (χ (M.move x) - χ x) := by
  have hy := M.move_half hx
  have hd : High M.q (radius (M.move x) - radius x + mon M.q * radius x) := by
    simpa only [radius, move, PaletteMap.lift, KESU.stereo_unstereo,
      sub_mul, one_mul, sub_sub_eq_add_sub, sub_add_eq_add_sub] using M.inward (KESU.stereo x)
  have hc : ExactPrice M.q (mon M.q * radius x) := by
    simpa only [add_zero] using (ExactPrice.mon _).mul ((radius_exact hx).mpr hs)
  have ep := hc.neg.add hd
  rw [add_left_comm, neg_add_cancel, add_zero] at ep
  have e := hd.abs_lt hc.low
  rw [abs_of_nonneg (mul_nonneg (mon_pos _).le (radius_nonneg _))] at e
  have lt := sub_neg.mp (neg_of_add_lt_left (lt_of_abs_lt e))
  exact ⟨χ_lt hy hx lt, (price_radius hy hx).mp ep.price,
    (not_congr (high_radius hy hx)).mp ep.low⟩

def down (v : Patch) : Patch := (-v.1^2, v.2)
def up (v : Patch) : Patch := (K.sqrt (-v.1), v.2)

theorem down_quiet : Quiet down :=
  ⟨((LiftsOn.id.fst.pow 2).neg).pair LiftsOn.id.snd,
   ((Hol.id.fst.pow 2).neg).pair Hol.id.snd⟩

theorem down_tile : Set.MapsTo down (tile Patch) (tile Patch) :=
  fun v hv => ⟨by
    simpa only [down, mul_zero] using (hv.1.pow 2).neg, hv.2⟩

theorem up_quiet [ElemTheory] {f : Vec → Patch} {a : ℝ} (hf : Quiet f)
    (he : ∀ v ∈ tile Vec, ExactPrice a (f v).1) : Quiet (fun v => up (f v)) :=
  ⟨hf.lifts.fst.neg.sqrt.pair hf.lifts.snd,
   (show Hol (fun v => K.sqrt (-(f v).1)) _ from fun _ ha hm =>
     let g := he _ (hm zero_mem_delta)
     (hf.hol.fst.neg ha hm).sqrt g.neg.low
       (fun _ ht => (he _ (hm ht)).neg.price.sub g.neg.price)).pair hf.hol.snd⟩

theorem up_tile : Set.MapsTo up (tile Patch) (tile Patch) :=
  fun v hv => ⟨by simpa only [up, zero_div] using hv.1.neg.sqrt, hv.2⟩

theorem down_up {v : Patch} (h : v.1 ≤ 0) : down (up v) = v := by
  simp only [down, up, K.sq_sqrt (neg_nonneg.mpr h), neg_neg, Prod.mk.eta]

theorem scaled_tile {v : Patch} (hv : v ∈ tile Patch) : mon 20 • v ∈ tile Patch :=
  ((Price.mon _).smul (mem_tile.mp hv)).mono (by norm_num)

theorem slide_tile {u v : Patch} (hu : u ∈ tile Patch) (hv : v ∈ tile Patch) :
    mon 20 • v + u ∈ tile Patch :=
  (mem_tile.mp (scaled_tile hv)).add hu

end

/-! ## Chart translations -/

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k : ℝ} {x : KESU}

local notation "C" => chart P.s.L P.p x

/-- Normalized displacement in patch coordinates. -/
def disp (M : Press) (P : Plan) (x : KESU) (u : Patch) : Patch :=
  (mon 20)⁻¹ • (inChart P.s.L P.p x (M.move (chart P.s.L P.p x u)) - u)

variable [ChartTheory]
variable {A S : Type} [Prices A] [Arcs A] [Reps A S]

section

variable (M : Press) (h : P.Valid k) (hx : x ∈ KESU.half)
variable (hr : Rim P.s.L P.p x)
include h hx hr

theorem rim_half {u} (hu : u ∈ tile Patch) (hd : u.1 ≤ 0) : C u ∈ KESU.half := by
  rw [half_iff, chart_rim h.width h.pos hr,
    χ_rimMap h.width h.pos hr (tile_large h.pos hu)]
  exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (mon_pos _) (h.width.pos _)).le hd)) (half_iff.mp hx)

theorem disp_normal : ∃ a, ∀ v ∈ tile Vec,
    (M.disp P x (0,v)).1 ≤ 0 ∧ ExactPrice a (M.disp P x (0,v)).1 := by
  obtain ⟨q, hm⟩ := h.width.exactAt (mid x)
  refine ⟨-20 + (M.q - (P.p + q)), ?_⟩
  intro v hv
  have ha := TileSlice.edge_maps h.width h.pos hr hv
  obtain ⟨lt, he⟩ := M.move_normal (h.tile_half hx ha)
    (((ha.1.rim_iff h.width h.pos).mp hr).exact_s h.width h.pos)
  rw [ha.2 hr] at lt he
  simp only [disp, inChart_rim h.width h.pos hr, rimIn, Prod.smul_fst,
    Prod.fst_sub, sub_zero, smul_eq_mul]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (mon_pos _)).le
    (div_nonpos_of_nonpos_of_nonneg (sub_neg.mpr lt).le
      (mul_pos (mon_pos _) (h.width.pos _)).le),
    (ExactPrice.mon _).inv.mul (he.div ((ExactPrice.mon _).mul hm))⟩

end

section

variable [KGeom]
variable (M : Press) (h : P.Valid k) (hq : 2*k < M.q)
include h hq

theorem strict_move (hx : x ∈ KESU.half) :
    M.move x ∈ strict P.s.L (20 + P.p) x := by
  have he := (M.step (KESU.mapsTo_stereo hx)).high hq
  have hb : M.move x ∈ kBall (2*k) x := by
    rw [← Plan.stereo_ball h.thick_nonneg hx (M.move_half hx),
      move, PaletteMap.lift, KESU.stereo_unstereo]
    exact he
  exact ball_strict h.width (by have := h.pos; positivity) h.strip.floor
    (kBall_anti (by linarith only [h.tier_aux.1, h.lower, Plan.twenty_le_Jj]) hb)

theorem adj_move (hx : x ∈ KESU.half) : Adj P.s.L P.p x (M.move x) :=
  adj_mono (strict_adj (M.strict_move h hq hx)) (le_add_of_nonneg_left (by norm_num))

theorem patch_move {u} (hu : u ∈ tile Patch) (hh : C u ∈ KESU.half) :
    M.move (C u) ∈ patchSet P.s.L P.p x :=
  (adj_chart h.width h.pos hu).trans h.width h.pos (M.adj_move h hq hh)

theorem disp_eq {u} (hu : u ∈ tile Patch) (hh : C u ∈ KESU.half) :
    C (mon 20 • M.disp P x u + u) = M.move (C u) := by
  rw [disp, smul_inv_smul₀ (mon_pos _).ne', sub_add_cancel]
  exact (h.paletteLens x).right_patch (M.patch_move h hq hu hh)

theorem disp_mem {u} (hu : u ∈ tile Patch) (hh : C u ∈ KESU.half) :
    M.disp P x u ∈ tile Patch := by
  have e := h.paletteLens x
  have he := e.maps_strict (show 0 ≤ 20 + P.p by have := h.pos; positivity)
    (e.maps (tile_large h.pos hu)) (M.strict_move h hq hh)
  rw [add_sub_cancel_right, e.left_tile hu] at he
  rw [disp, mem_tile, (ExactPrice.mon _).inv_smul_price_iff, zero_add]
  exact High.price he

theorem disp_quiet {e : A → Patch} (he : Quiet e)
    (hm : Set.MapsTo e (tile A) (tile Patch))
    (hh : ∀ a ∈ tile A, C (e a) ∈ KESU.half) :
    Quiet (fun a => M.disp P x (e a)) := by
  have hl := h.paletteLens x
  have hh' : Set.MapsTo (fun a => C (e a)) (tile A) (kThick 0 KESU.half) :=
    fun _ ha => subset_kThick (hh _ ha)
  have hp : Set.MapsTo (fun a => M.move (C (e a))) (tile A) (patchSet P.s.L P.p x) :=
    fun _ ha => M.patch_move h hq (hm ha) (hh _ ha)
  constructor
  · have ht := hl.lifts_patch.comp
      (M.move_tight.lifts.comp (hl.quiet.lifts.comp he.lifts hm) hh') hp
    exact .smul (.const _) (ht.sub he.lifts)
  · have ht := hl.hol_patch.comp
      (M.move_tight.hol.comp (hl.quiet.hol.comp he.hol hm) hh') hp
    exact .smul (.const _) (ht.sub he.hol)

end

/-! ## Freezing a shift within regularity width -/

variable [BasicPaletteTheory]

theorem slide_iso (h : P.Valid k) {u v : Patch}
    (hu : u ∈ tile Patch) (hv : v ∈ tile Patch)
    (hh : C u ∈ KESU.half) (hh' : C (mon 20 • v + u) ∈ KESU.half) :
    C (mon 20 • v + u) ∈ P.isoDisc (C u) := by
  refine ⟨(h.paletteLens x).maps_disc (h.pos.le.trans (h.rate_lower hh))
    (tile_large h.pos hu) ?_, hh'⟩
  change High _ (_ - _)
  rw [add_sub_cancel_right]
  exact ((Price.mon _).smul (mem_tile.mp hv)).high (by linarith only [h.rate_upper hh, h.pos])

variable [KGeom] [LocalTheory] {ν : Phase} {u : KESU → KC}
variable (M : Press) (h : P.Valid k) (hq : 2*k < M.q)
variable (hu : P.Paint ν u) (hl : LiftsOn u KESU.half)
include h hq hu hl

section

variable [AddCommGroup A] [Module K A] [Cart A]
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]

/-- If we see a frequency after moving, we see it with a *fixed*
translation in patch coordinates. `e` parametrizes the slice,
`d` allows the translations. -/
theorem freeze {e : A → Patch} {ξ : A}
    (hw : WF (fun a => u (M.move (C (e a)))) ξ)
    (he : LiftsOn e (tile A)) (hem : Set.MapsTo e (tile A) (tile Patch))
    (heh : ∀ a ∈ tile A, C (e a) ∈ KESU.half)
    {d : Patch → Patch} (hd : Quiet d) (hdm : Set.MapsTo d (tile Patch) (tile Patch))
    (hh : ∀ a ∈ tile A, ∀ v ∈ tile Patch, C (mon 20 • d v + e a) ∈ KESU.half)
    {g : A → Patch} (hg : Quiet g) (hgm : Set.MapsTo g (tile A) (tile Patch))
    (heq : ∀ a ∈ tile A, d (g a) = M.disp P x (e a)) :
    ∃ v ∈ tile Patch, WF (fun a => u (C (mon 20 • d v + e a))) ξ := by
  let f := fun t : A × Patch => u (C (mon 20 • d t.2 + e t.1))
  have c := (h.paletteLens x).quiet
  refine WF.of_eval (f := f) (hw.congr ?_) ?_ ?_ hg hgm
  · intro a ha
    dsimp only [f]
    rw [heq _ ha, M.disp_eq h hq (hem ha) (heh _ ha)]
  · exact hl.comp (c.lifts.comp
      (.add (.smul (.const _) (hd.lifts.comp (.snd .id) (fun _ h => h.2)))
        (he.comp (.fst .id) (fun _ h => h.1)))
      (fun _ h => slide_tile (hem h.1) (hdm h.2)))
      (fun _ h => hh _ h.1 _ h.2)
  · intro a ha
    exact (hu.hol_isoDisc h hl (heh _ ha)).comp (c.hol.comp
      (.add (.smul (.const _) hd.hol) (.const (e a)))
      (fun _ hv => slide_tile (hem ha) (hdm hv)))
      (fun _ hv => slide_iso h (hem ha) (hdm hv) (heh _ ha) (hh _ ha _ hv))

end

theorem sample_interior (hx : x ∈ KESU.half) (hc : ¬ Core P.s.L x)
    (hr : ¬ Rim P.s.L P.p x) : P.Sample x ν (fun y => u (M.move y)) := by
  intro η he
  rw [saw_not_rim hr] at he
  have hh (a) (ha : a ∈ tile Patch) : C a ∈ KESU.half :=
    h.tile_half hx (TileSlice.chart_maps h.width h.pos hr ha)
  obtain ⟨v, hv, hw⟩ := M.freeze h hq hu hl he LiftsOn.id (fun _ => id) hh
    ⟨LiftsOn.id, Hol.id⟩ (fun _ => id)
    (fun _ ha _ hv => hh _ (slide_tile ha hv))
    (M.disp_quiet h hq ⟨.id, .id⟩ (fun _ => id) hh)
    (fun _ ha => M.disp_mem h hq ha (hh _ ha)) (fun _ _ => rfl)
  exact hu.allow x hx hc η ((saw_not_rim hr).mpr
    (WF.of_translate hw (TileSlice.lifts_chart h.width h.pos hr
      (hl.mono (h.tile_half hx))) (scaled_tile hv)))

variable [ElemTheory]

theorem freeze_edge (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
    {ξ} (hw : WF (fun v => u (M.move (edge P.s.L P.p x v))) ξ) :
    ∃ b ∈ tile Patch, b.1 ≤ 0 ∧ WF (fun v => u (C (b + (0,v)))) ξ := by
  obtain ⟨q, hq'⟩ := M.disp_normal h hx hr
  let e := fun v : Vec => ((0,v) : Patch)
  have he : Quiet e :=
    ⟨(LiftsOn.const 0).pair .id, (Hol.const 0).pair .id⟩
  have hem : Set.MapsTo e (tile Vec) (tile Patch) := fun _ hv => ⟨.zero, hv⟩
  have hh (a) (ha : a ∈ tile Vec) : C (e a) ∈ KESU.half :=
    rim_half h hx hr (hem ha) le_rfl
  have hd (v : Patch) : (mon 20 • down v).1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mon_pos _).le
      (neg_nonpos.mpr (sq_nonneg v.1))
  obtain ⟨v, hv, w⟩ := M.freeze h hq hu hl hw he.lifts hem hh down_quiet down_tile
    (fun _ ha _ hv => rim_half h hx hr (slide_tile (hem ha) (down_tile hv))
      (add_nonpos (hd _) le_rfl))
    (up_quiet (M.disp_quiet h hq he hem hh) (fun _ ha => (hq' _ ha).2))
    (fun _ ha => up_tile (M.disp_mem h hq (hem ha) (hh _ ha)))
    (fun _ ha => down_up (hq' _ ha).1)
  exact ⟨_, scaled_tile (down_tile hv), hd _, w⟩

variable [Rays.Theory]

theorem sample_rim (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x) :
    P.Sample x ν (fun y => u (M.move y)) := by
  intro η he
  obtain ⟨he, hew⟩ := (saw_rim hr).mp he
  obtain ⟨⟨a,b⟩, ⟨ha, hb⟩, hd, w⟩ := M.freeze_edge h hq hu hl hx hr hew
  have hy := rim_half h hx hr (u := (a,0)) ⟨ha, .zero⟩ hd
  have had := adj_chart h.width h.pos (x := x) (u := (a,0)) ⟨ha, .zero⟩
  have hyr := (had.rim_iff h.width h.pos).mp hr
  have w' : WF (fun v => u (edge P.s.L P.p (C (a,0)) (b+v))) η.2 := by
    simpa only [rim_edge h.width h.pos hr ha, Prod.mk_add_mk, add_zero] using w
  have saw := (saw_rim hyr).mpr ⟨he, WF.of_translate w'
    (TileSlice.lifts_edge h.width h.pos hyr (hl.mono (h.tile_half hy))) hb⟩
  have g := hu.allow _ hy (hyr.not_core h.width h.pos) η saw
  rw [rim_dual h.width h.pos hr ha] at g
  exact g.adj h (had.symm h.width h.pos)

theorem paint : P.Paint ν (fun y => u (M.move y)) := by
  have mv (x) (hx : x ∈ KESU.half) : M.move x ∈ P.isoDisc x :=
    ⟨strict_mono (by linarith only [h.rate_upper hx, h.pos])
      (M.strict_move h hq hx), M.move_half hx⟩
  have hh := M.move_tight.hol.mono subset_kThick
  exact {
    neutral := fun _ hx hc => hu.neutral _ (M.move_half hx)
      (((M.adj_move h hq hx).core_iff h.width h.pos).mp hc)
    core := fun _ hx hc => (hu.core _ hx hc).comp (hh.mono (fun _ hy => hy.1))
      (fun y hy => by
        rw [← h.coreDisc_eq hx hc hy]
        exact h.isoDisc_core hy.1 (((h.coreDisc_adj hc hy).core_iff h.width h.pos).mp hc)
          (mv y hy.1))
    rim := fun _ hx hr => (hu.rim _ hx hr).comp (hh.mono (fun _ hy => hy.1))
      (fun y hy => by
        rw [← h.rimDisc_eq hx hr hy]
        exact h.isoDisc_rim hy.1 (((h.rimDisc_adj hx hr hy).rim_iff h.width h.pos).mp hr)
          (mv y hy.1))
    allow := fun x hx hc => by
      by_cases hr : Rim P.s.L P.p x
      · exact M.sample_rim h hq hu hl hx hr
      · exact M.sample_interior h hq hu hl hx hc hr }

end Press

/-! ## Pressed samples in the bulk -/

section

variable [Request] [Design] [Block] [Loom]
variable [KGeom] [KSee] [ArcTheory] [ElemTheory]
variable [ChartTheory] [LocalTheory] [StepTheory] [Rays.Theory]
variable [BasicPaletteTheory] [PhasePaletteTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {X S : Type} [Reps X S] {F : Family X} {w : ℝ} {u : X → TField A}

theorem Family.Bulk.press (hu : F.Bulk w u) (h : F.Valid)
    (M : Press) (hq : 2*F.k < M.q) :
    F.Bulk w (fun a θ x => u a θ (M.push x)) := by
  refine hu.pull_lab h (M.tight.mono (Set.subset_univ _)) M.maps M.push_tick
    (fun a ha _ _ e l => M.paint (h.plan a ha) hq e l) ?_
  intro μ f hp θ x hx
  have hf := (h.slide hp).step.walk
  exact hu.arc_thick' h hp hx (M.tight.arc (hf.arc_turnT (subset_kThick hx)))
    (fun _ ht => (M.step ((hf.ok ht).turnT_tube.mpr hx)).high hq) θ

end

/-! ## Passage to derivatives -/

namespace Family

variable [Request] [Design] [Block] [Loom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {X S : Type} [Reps X S] {F : Family X} {w : ℝ} {u : X → TField A}
variable (hu : F.Bulk w u)
include hu

theorem Bulk.hol_thick {a} (ha : a ∈ F.dom) (θ)
    {x} (hx : x ∈ kThick (2*F.k) kTube) : Hol (u a θ) (disc (2*F.k) x) :=
  let ⟨_, hy, hx⟩ := hx
  ((hu.bulk _ ha).hol_thickness hy θ).mono (disc_subset hx)

theorem Bulk.holAt_thick {a} (ha : a ∈ F.dom) (θ)
    {x} (hx : x ∈ kThick (2*F.k) kTube) : HolAt (u a θ) x :=
  ⟨_, hu.hol_thick ha θ hx⟩

variable [ArcTheory] [PhasePaletteTheory]
variable (h : F.Valid)
include h

theorem Bulk.slope_thick {a} (ha : a ∈ F.dom) (θ)
    {x} (hx : x ∈ kThick (2*F.k) kTube) {v} (hv : Price (2*F.k) v) :
    Arc (slopeZ (u a θ) x v) ∧ ∀ t ∈ delta, Price w (slopeZ (u a θ) x v t) := by
  rw [slopeZ_eq_shiftZ]
  have e := (hu.hol_thick ha θ hx).line hv
  refine ⟨e.shift, e.price_shift fun t ht => hu.price_thick h _ ha _ _ ?_⟩
  obtain ⟨y, hy, hx⟩ := hx
  exact ⟨_, hy, disc_subset hx (mapsTo_line_disc x hv ht)⟩

theorem Bulk.sample_derivative {v : KV 4 → KV 4}
    (hv : ∀ x ∈ kThick (2*F.k) kTube, Price (2*F.k) (v x))
    (hs : ∀ q : ℝ, 0 < q → F.Bulk w (fun a θ x => u a θ (x + mon q • v x))) :
    F.Bulk w (fun a θ x => difZ (u a θ) x (v x)) := by
  refine Bulk.limit h fun p => ?_
  obtain ⟨q, he⟩ := exists_gt (max 0 (p-w))
  obtain ⟨hq, hq'⟩ := max_lt_iff.mp he
  have ht := (Price.mon _).high hq
  refine ⟨fun a θ x => slopeZ (u a θ) x (v x) (mon q), ?_, ?_⟩
  · have hb : F.Bulk (-q+w) _ :=
      ((hs q hq).sub hu).const_smul (ExactPrice.mon q).inv.price
    have hb' : F.Bulk (-q+w) (fun a θ x => slopeZ (u a θ) x (v x) (mon q)) := by
      simpa only [slopeZ_of_ne _ _ _ (mon_pos q).ne']
    exact hb'.reprice (fun _ ha θ _ hx =>
      (hu.slope_thick h ha θ (subset_kThick hx) (hv _ (subset_kThick hx))).2 _ ht)
  · intro a ha θ x hx
    rw [← slopeZ_zero]
    obtain ⟨ha, hp⟩ := hu.slope_thick h ha θ hx (hv _ hx)
    exact (ha.price_sub hp ht zero_mem_delta
      (by rw [sub_zero]; exact Price.mon q)).mono (by linarith only [hq'])

variable [KGeom] [KSee] [ElemTheory]
variable [ChartTheory] [LocalTheory] [StepTheory] [Rays.Theory] [BasicPaletteTheory]

theorem Bulk.inward {b} (hb : High 0 b) :
    F.Bulk w (fun a θ x => difZ (u a θ) x
      (mon (2*F.k) • (b - ktx 0 (ksp x)))) := by
  refine hu.sample_derivative h ?_ ?_
  · rintro x ⟨y, hy, p, hp, hxy⟩
    have hd : Price 0 (ksp x - ksp y) := by
      rw [← ksp_sub]
      exact Price.ksp (Price.mono hxy (h.thick_nonneg.trans hp.le))
    exact ((Price.mon _).smul (hb.price.sub (.ktx .zero ((tube_price hy).also hd)))).mono
      (add_zero _).ge
  · intro q hq
    simpa only [Press.push, Press.dir, mon_add, mul_smul] using
      hu.press h ⟨_, b, add_pos_of_pos_of_nonneg hq h.thick_nonneg, hb⟩
        (lt_add_of_pos_left _ hq)

theorem Bulk.directional {v} (hv : Price 0 v) :
    F.Bulk (w - 2*F.k) (fun a θ x => difZ (u a θ) x v) := by
  have hb : High 0 (mon 1 • v) :=
    ((Price.mon 1).smul hv).high (by norm_num)
  have hc := ((ExactPrice.mon (2*F.k)).mul (ExactPrice.mon 1)).inv.price
  refine ((((hu.inward h hb).sub (hu.inward h .zero)).const_smul hc).congr h ?_).reprice ?_
  · intro a ha θ x hx
    have g := hu.holAt_thick ha θ hx
    rw [← g.difZ_dir_sub, ← smul_sub, sub_sub_sub_cancel_right, sub_zero, ← mul_smul,
      g.difZ_dir_smul, inv_smul_smul₀ (mul_pos (mon_pos _) (mon_pos _)).ne']
  · intro a ha θ x hx
    simpa only [add_zero] using
      (hu.hol_thick ha θ (subset_kThick hx)).price_difZ_disc
        (fun _ hy => hu.price_thick h _ ha _ _ ⟨_, hx, hy⟩) mem_kBall hv

theorem Bulk.deriv' (i) : F.Bulk (w - 2*F.k) (fun a θ => ADS.kDderiv i (u a θ)) := by
  apply hu.directional h
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

end Family

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
