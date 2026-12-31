module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PalettePress

/-!
# Collars for palette fields

For echo palettes (ADS qecho). Two cutoffs near the wall and extensions
by radial compression. The narrow cutoff (`fringe`) is just inside the
wall-adjacent tiles. We check it and also its complement divided by
the defining function, used later in peeling.

We localize at a broader collar first, a unit-scale band. After that we
check the cutoffs with a common depth analysis through the width, along
box slices, and along motion. For compression, points on a rim slice are
moved to another slice in the same tile; thus the frequency rule there
travels unchanged (before multiplying by the cutoff).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Rays Box PaletteMap

/-! ## Band localization -/

namespace PaletteMap

section

variable [Zoom] {x y : KV 4}

theorem kZ_eq (x) : kZ x = 2 / (1 + krad (ksp x)^2) - 1 := by
  rw [krad_sq]; rfl

theorem kZ_tick (d x) : kZ (tick d x) = kZ x := by
  rw [kZ_eq, tick_ksp, ← kZ_eq]

theorem lifts_kZ : Lifts kZ :=
  ((show Lifts (KSph.factor (n := 3)) from
    ⟨_, fun _ _ _ h => h.factor⟩).comp (lifts_ksp .id) (Set.mapsTo_univ ..)).sub (.const _)

theorem split_disk {D : Set (KV 4)} : TightZ (fun x => (x 0, ksp x)) D where
  lifts := (LiftsOn.id.apply 0).pair (lifts_ksp .id)
  hol _ ha _ := (ha.apply 0).pair ha.ksp
  mapsTo_thick _ _ x _ y hy := by
    rw [kBall_prod]
    exact Plan.mem_tubeBall.mp hy

theorem eighth : Low 0 (1/8 : K) := by
  simpa only [map_div₀, map_one, map_ofNat] using
    (ExactPrice.real (by norm_num : (1/8 : ℝ) ≠ 0)).low

theorem band_radius (hx : kZ x ^ 2 ≤ 1/2) : ExactPrice 0 (ksp x) := by
  have hd := krad_nonneg (ksp x)
  have hl : (1:K)/4 ≤ 1 + kZ x := by nlinarith only [hx]
  have hu : 1 + kZ x ≤ 7/4 := by nlinarith only [hx]
  rw [kZ_eq, add_sub_cancel] at hl hu
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_le_iff₀ (by positivity)] at hu
  refine exactPrice_krad_iff.mp ⟨(Price.ofNat 4).of_le hd ?_, eighth.of_abs_le ?_⟩
  · nlinarith only [hl]
  · rw [abs_of_nonneg hd, abs_of_pos (by norm_num)]
    nlinarith only [hd, hu]

theorem apron_support (h : apron x ≠ 0) : kZ x ^ 2 ≤ 1/4 := by
  by_contra! h'
  exact h (K.smoothTransition.zero_of_nonpos (by linarith only [h']))

variable {A B R S : Type} [Reps A R] [Reps B S] [Zero B]
variable {f : A → B} {g : A → KV 4} {D : Set A}

theorem band_lifts (hg : LiftsOn g D)
    (hs : ∀ a ∈ D, f a ≠ 0 → kZ (g a) ^ 2 ≤ 1/4)
    (hf : LiftsOn f {a ∈ D | kZ (g a) ^ 2 ≤ 3/8}) : LiftsOn f D :=
  have h := (lifts_kZ.comp hg (Set.mapsTo_univ ..)).pow 2
  LiftsOn.glue₂ (DetectOn.lt h (.const _)) (DetectOn.lt (.const _) h)
    (fun _ _ => or_iff_not_imp_left.mpr fun he => lt_of_lt_of_le (by norm_num) (not_lt.mp he))
    (hf.mono fun _ ha => ⟨ha.1, ha.2.le⟩)
    ((LiftsOn.const 0).congr fun a ha =>
      (not_ne_iff.mp fun hn => ha.2.not_ge (hs a ha.1 hn)).symm)

variable [KGeom]

theorem band_margin (hy : kZ y ^ 2 ≤ 3/8) (he : y ∈ kBall 0 x) : kZ x ^ 2 ≤ 1/2 := by
  have hw := band_radius (hy.trans (by norm_num))
  have hz : High 0 (kZ x - kZ y) := by
    rw [kZ, kZ, sub_sub_sub_cancel_right]
    exact (tightZ_factor _).mapsTo le_rfl _ hw.price (Plan.mem_tubeBall.mp (kBall_symm he)).2
  have hlt := ((price_kZ x).add (price_kZ y)).mul_high hz
  rw [zero_add, ← sq_sub_sq] at hlt
  have hg := (le_abs_self _).trans_lt (hlt.abs_lt eighth)
  rw [abs_of_pos (by norm_num)] at hg
  linarith only [hg, hy]

variable [Arcs A] [KClose A] [Arcs B]

theorem band_regular (hg : TightZ g D) {r} (hr : 0 ≤ r)
    (hs : ∀ a, f a ≠ 0 → kZ (g a) ^ 2 ≤ 1/4)
    (hf : RegularZ r f {a ∈ D | kZ (g a) ^ 2 ≤ 1/2}) :
    RegularZ r f D where
  lifts := band_lifts (hg.regularZ hr).lifts (fun a _ => hs a)
    (hf.lifts.mono fun _ ⟨⟨a, ha, he⟩, hb⟩ =>
      ⟨a, ⟨ha, band_margin hb (kBall_anti hr (hg.mapsTo hr a ha he))⟩, he⟩)
  hol a ha := by
    by_cases hb : kZ (g a) ^ 2 ≤ 1/2
    · exact hf.hol a ⟨ha, hb⟩
    · exact (Hol.const 0).congr fun b he =>
        (not_ne_iff.mp fun hn => hb (band_margin ((hs b hn).trans (by norm_num))
          (kBall_anti hr (hg.mapsTo hr a ha he)))).symm

variable [ElemTheory]

theorem apron_reg : RegularZ 0 apron Set.univ := by
  refine band_regular .id le_rfl (fun _ => apron_support) ?_
  refine ⟨?_, ?_⟩
  · exact ((LiftsOn.const _).sub ((LiftsOn.const _).mul
      ((lifts_kZ.mono (Set.subset_univ _)).pow _))).smoothTransition
  intro x hx b hb hm
  have hz : Arc (fun t => kZ (b t)) :=
    ((tightZ_factor _).hol hb.ksp fun _ ht =>
      ⟨_, (band_radius hx.2).price, (Plan.mem_tubeBall.mp (hm ht)).2⟩).sub (.const _)
  have hp (y) : Price 0 (1 - 4 * kZ y ^ 2) :=
    Price.one.sub (by simpa only [mul_zero, add_zero] using
      (Price.ofNat 4).mul ((price_kZ y).pow 2))
  exact ((Arc.const _).sub ((Arc.const _).mul (hz.pow _))).smoothTransition
    (fun _ _ => (hp _).sub (hp _))

end

variable [Request] [Design] [Block] {x : KV 4}

theorem brim_tick (d x) : brim (tick d x) = (x 0 + d, (brim x).2) := by
  change (_, KSph.toSph (ksp (tick d x))) = _
  rw [tick_zero, tick_ksp]
  rfl

theorem gap_price (hx : x ∈ kTube) : Price 0 (x - kCylMap (brim x)) := by
  have he : x - kCylMap (brim x) =
      ktx 0 (ksp x - ksp (kCylMap (brim x))) := by
    apply ktx_ext
    · exact sub_self _
    · rw [ksp_sub, ksp_ktx]
  rw [he]
  exact .ktx .zero ((tube_price hx).sub (tube_price (wall_tube _)))

variable [KGeom]

theorem brim_tight' {D} (hd : ∀ x ∈ D, kZ x ^ 2 ≤ 1/2) : TightZ brim D :=
  split_disk.fst.pair ((tightZ_toSph _).comp split_disk.snd fun _ hx => band_radius (hd _ hx))

theorem brim_tight : TightZ brim band := brim_tight' (fun _ hx => hx.2)

theorem flap_reg [ElemTheory] : RegularZ 0 flap Set.univ := by
  refine band_regular .id le_rfl (fun _ hx => apron_support (left_ne_zero_of_smul hx)) ?_
  exact (apron_reg.mono (Set.subset_univ _)).smul (((tightZ_kCylMap.comp_univ
    (brim_tight' (fun _ hx => hx.2))).regularZ le_rfl).sub (TightZ.id.regularZ le_rfl))

theorem compress_tight :
    TightZ (Function.uncurry compress) (Set.Icc 0 1 ×ˢ band) := by
  let D := Set.Icc (0:K) 1 ×ˢ band
  let v (p : K × KV 4) := kCylMap (brim p.2)
  have hv : TightZ v D := tightZ_kCylMap.comp_univ
    (brim_tight.comp TightZ.id.snd (fun _ hx => hx.2))
  refine ⟨hv.lifts.add (LiftsOn.id.fst.smul (LiftsOn.id.snd.sub hv.lifts)), ?_, ?_⟩
  · intro a ha hm
    exact (hv.hol ha hm).add (ha.fst.smul (ha.snd.sub (hv.hol ha hm)))
  intro r hr x hx y he
  have hv' : High r (v y - v x) := hv.mapsTo_thick hr _ hx he
  obtain ⟨z, hz, hz'⟩ := hx
  have hxv : High 0 (v x - v z) := hv.mapsTo le_rfl _ hz hz'
  rw [kBall_prod, Set.mem_prod] at he hz'
  change High r (y.1 - x.1) ∧ High r (y.2 - x.2) at he
  change High 0 (x.1 - z.1) ∧ High 0 (x.2 - z.2) at hz'
  change High r (v y + y.1 • (y.2 - v y) - (v x + x.1 • (x.2 - v x)))
  rw [add_sub_add_comm, ← sub_add_sub_cancel _ (y.1 • (x.2 - v x)) (x.1 • _),
    ← smul_sub, sub_sub_sub_comm, ← sub_smul]
  have hg : Price 0 (x.2 - v x) := by
    apply (show Price 0 (z.2 - v z) from gap_price hz.2.1).also
    rw [sub_sub_sub_comm]
    exact (hz'.2.sub hxv).price
  have hp := ((Price.one.of_le hz.1.1 hz.1.2).also hz'.1.price).also (he.1.price.mono hr)
  exact hv'.add (((hp.smul_high (he.2.sub hv')).mono (zero_add r).ge).add
    ((he.1.smul_price hg).mono (add_zero r).ge))

end PaletteMap

variable [Request] [Design] [Block] [Loom]

theorem per_plain {A : Type} {u : KV 4 → A} {D}
    (h : ∀ x ∈ D, ∀ j, IntK j → u (tick (2*K.pi*j) x) = u x) :
    PerT (fun _ => u) D :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ hx j hj => tick_ktx .. ▸ h _ hx j hj⟩

namespace Family.Valid

variable [ArcTheory] [ElemTheory] [KGeom] [StepTheory]
variable [ChartTheory] [LocalTheory] [TorusTheory] [PhasePaletteTheory]
variable {X R : Type} [Reps X R] {F : Family X}

theorem unit_apron' {A S : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {w} {u : KV 4 → A} (h : F.Valid) (hp : PerT (fun _ => u) band)
    (hr : RegularZ 0 u band) (hw : ∀ x ∈ band, Price w (u x)) :
    F.Bulk w (fun _ _ x => apron x • u x) := by
  have hb {x} (hx : x ∈ kTube) (ha : apron x ≠ 0) : x ∈ band :=
    ⟨hx, (apron_support ha).trans (by norm_num)⟩
  refine h.unit_scale' (per_plain ?_) (band_regular .id le_rfl
    (fun _ hn => apron_support (left_ne_zero_of_smul hn))
    ((apron_reg.mono (Set.subset_univ _)).smul hr)) ?_
  · intro x hx j hj
    rw [apron, kZ_tick, ← apron]
    by_cases ha : apron x = 0
    · rw [ha, zero_smul, zero_smul]
    rw [per_tick hp 0 (hb hx ha) hj]
  intro x hx
  by_cases ha : apron x = 0
  · rw [ha, zero_smul]
    exact .zero
  exact ((Price.smoothTransition _).smul (hw x (hb hx ha))).mono (zero_add w).ge

theorem flap' (h : F.Valid) : F.Bulk 0 (fun _ _ => Echo.flap) := by
  refine h.unit_apron' (per_plain ?_)
    (((tightZ_kCylMap.comp_univ brim_tight).regularZ le_rfl).sub (TightZ.id.regularZ le_rfl))
    (fun _ hx => (gap_price hx.1).sub_symm)
  intro x _ j _
  apply ktx_ext
  · exact (sub_self _).trans (sub_self _).symm
  · rw [ksp_sub, ksp_sub, wall_ksp, wall_ksp, brim_tick, tick_ksp]

end Family.Valid

/-! ## The fringe and divided fringe -/

end

section

open ZoomCalc Wave Wave.Lab Rays Box PaletteMap

variable [Request] [Design] [Block]

namespace Strip

/-- Outside the fringe. -/
def tail (s : Strip) (x : KV 4) : K := (1 - s.fringe x) / kZ x

def cut (s : Strip) : Bool → KV 4 → K
  | false => s.fringe
  | true => s.tail

variable {s : Strip} {x : KV 4} {k a : ℝ}

theorem fringe_price (s : Strip) (x) : Price 0 (s.fringe x) :=
  Price.smoothTransition _

theorem Collar.tail_zero (hc : s.Collar x) : s.tail x = 0 := by
  rw [tail, hc.fringe_eq_one, sub_self, zero_div]

theorem OK.tail_price (h : s.OK k) (x) : Price (-(k+1.2)) (s.tail x) := by
  by_cases hc : High (k+1.2) (kZ x)
  · rw [(h.collar_of_high hc).tail_zero]
    exact .zero
  simpa only [zero_sub, tail] using (Price.one.sub (s.fringe_price x)).div hc

theorem OK.fringe_tick (h : s.OK k) {j} (hj : IntK j) (x) :
    s.fringe (tick (2*K.pi*j) x) = s.fringe x := by
  rw [fringe, fringe, kZ_tick, tick_zero, add_sub_right_comm,
    h.width.add_of_sin_zero _ (by rw [mul_comm _ j, K.sin_int_mul_two_pi hj])]

theorem OK.cut_tick (h : s.OK k) {j} (hj : IntK j) (i x) :
    s.cut i (tick (2*K.pi*j) x) = s.cut i x := by
  cases i
  · exact h.fringe_tick hj _
  · rw [cut, tail, tail, kZ_tick, h.fringe_tick hj]

def lead (s : Strip) (x : KV 4) := s.L (x 0 - K.pi/2)

theorem lifts_cut {X R : Type} [Reps X R] {D : Set X} {c : X → Strip} {u : X → KV 4}
    (hok : ∀ t ∈ D, (c t).OK k) (hu : LiftsOn u D)
    (hl : LiftsOn (fun t => (c t).lead (u t)) D) (i) :
    LiftsOn (fun t => (c t).cut i (u t)) D := by
  have hz := lifts_kZ.comp hu (Set.mapsTo_univ ..)
  have hf : LiftsOn (fun t => (c t).fringe (u t)) D :=
    ((LiftsOn.const _).sub (((hz.div hl (fun _ ht => ((hok _ ht).pos _).ne')).div
      (.const _) (fun _ _ => (mon_pos _).ne')).pow _)).smoothTransition
  cases i
  · exact hf
  refine LiftsOn.glue₂ (.high hz (k+1.2)) (.ne hz (.const 0)) (fun _ _ =>
    or_iff_not_imp_left.mpr fun h e => h (by rw [e]; exact .zero)) ?_ ?_
  · exact (LiftsOn.const 0).congr fun _ ht =>
      ((hok _ ht.1).collar_of_high ht.2).tail_zero.symm
  · exact (((LiftsOn.const 1).sub hf).mono (fun _ ht => ht.1)).div
      (hz.mono (fun _ ht => ht.1)) (fun _ ht => ht.2)

theorem OK.lifts_cut (h : s.OK k) (i) : Lifts (s.cut i) :=
  Strip.lifts_cut (fun _ _ => h) .id
    (h.liftL.comp ((LiftsOn.id.apply 0).sub (.const _)) (Set.mapsTo_univ ..)) i

variable [ArcTheory] {c : K → Strip} {u : K → KV 4}

theorem arc_cut_out (hz : Arc (fun t => kZ (u t)))
    (he : ∀ t ∈ delta, ExactPrice a (kZ (u t)))
    (ho : ∀ t ∈ delta, (c t).fringe (u t) = 0) (i) :
    Arc (fun t => (c t).cut i (u t)) := by
  have h : Arc (fun t => (c t).fringe (u t)) :=
    (Arc.const 0).congr fun _ ht => (ho _ ht).symm
  cases i
  · exact h
  · exact ((Arc.const 1).sub h).div hz (fun _ ht => (he _ ht).price) (he _ zero_mem_delta).low

variable [ElemTheory]

theorem arc_cut_in (hz : Arc (fun t => kZ (u t)))
    (hw : ∀ t ∈ delta, ExactPrice a ((c t).lead (u t)))
    (hl : Arc (fun t => (c t).lead (u t)))
    (hp : ∀ t ∈ delta, Price (1.2 + a) (kZ (u t))) (i) :
    Arc (fun t => (c t).cut i (u t)) := by
  let g (t) := 1 - (kZ (u t) / (c t).lead (u t) / mon 1.2)^2
  have ha : Arc g := (Arc.const _).sub (((hz.div hl (fun _ ht => (hw _ ht).price)
    (hw _ zero_mem_delta).low).div (.const _) (fun _ _ => Price.mon _)
      (ExactPrice.mon _).low).pow 2)
  have pg (t) (ht : t ∈ delta) : Price 0 (g t) := Price.one.sub (by
    rw [sq]
    have h := (ExactPrice.mon _).div_price_zero_iff.mpr
      ((hw t ht).div_price_iff.mpr (hp t ht))
    simpa only [zero_add] using h.mul h)
  have h : Arc (fun t => (c t).fringe (u t)) :=
    ha.smoothTransition fun t ht => (pg t ht).sub (pg 0 zero_mem_delta)
  cases i
  · exact h
  by_cases hc : High (1.2 + a) (kZ (u 0))
  · exact (Arc.const 0).congr fun _ ht =>
      (Collar.tail_zero ((hw _ ht).div_high_iff.mpr
        (hc.also (hz.high_sub hp ht zero_mem_delta)))).symm
  · exact ((Arc.const 1).sub h).div hz hp hc

variable [StepTheory]

/-- Static neighborhood at a known value of the strip width.
Required control on depth changes over at exponent 1.2;
farther in, it only asks for strict control relative to depth. -/
def pocket (a : ℝ) (x : KV 4) : Set (KV 4) :=
  {y | High a (y 0 - x 0) ∧ ∀ b ≤ 1.2 + a,
    Price b (kZ x) → High b (kZ y - kZ x)}

theorem OK.arc_pocket (h : s.OK k) (he : ExactPrice a (s.lead x)) (hu : Arc u)
    (hz : Arc (fun t => kZ (u t))) (hm : Set.MapsTo u delta (pocket a x))
    (i) : Arc (fun t => s.cut i (u t)) := by
  unfold lead at he
  have hc (t) (ht : t ∈ delta) :
      High a (u t 0 - K.pi/2 - (x 0 - K.pi/2)) := by
    rw [sub_sub_sub_cancel_right]
    exact (hm ht).1
  have hw (t) (ht : t ∈ delta) := h.width.exact_of_sub he (hc t ht)
  by_cases hp : Price (1.2+a) (kZ x)
  · exact arc_cut_in hz hw
      (h.hol_width _ ((hu.apply 0).sub (.const _))
        (fun _ ht => he.div_high_zero_iff.mpr (hc _ ht)))
      (fun _ ht => hp.also ((hm ht).2 _ le_rfl hp).price) i
  obtain ⟨b, hb⟩ := exists_exact (show kZ x ≠ 0 from fun e => hp (e ▸ Price.zero))
  have hl := not_le.mp (mt hb.price_iff.mpr hp)
  have hy (t) (ht : t ∈ delta) := hb.also ((hm ht).2 _ hl.le hb.price)
  exact arc_cut_out hz hy (fun t ht => not_ne_iff.mp fun hn =>
    hl.not_ge ((hy t ht).price_iff.mp ((hw t ht).div_price_iff.mp (of_fringe_ne_zero hn)))) i

end Strip

theorem PaletteMap.kZ_stereo {x} (hx : x ∈ KESU.half) : kZ (KESU.stereo x) = KESU.z x := by
  rw [← KESU.z_unstereo, Plan.stereo_left hx]

variable [Loom]

namespace Plan.Valid

variable {P : Plan} {k a : ℝ} {x y : KESU}
variable (h : P.Valid k)
include h

theorem fringe_rim (hx : x ∈ KESU.half)
    (hn : P.s.fringe (KESU.stereo x) ≠ 0) : Rim P.s.L 1.2 x := by
  rw [rim_iff_z h.width, ← kZ_stereo hx]
  exact Strip.of_fringe_ne_zero hn

theorem rim_lo (hr : Rim P.s.L 1.2 x) : Rim P.s.L P.p x :=
  hr.mono h.tier_aux.1.le

theorem fringe_out (hx : x ∈ KESU.half) (hr : ¬ Rim P.s.L 1.2 x) :
    P.s.fringe (KESU.stereo x) = 0 :=
  not_ne_iff.mp (mt (h.fringe_rim hx) hr)

theorem rimDisc_pocket (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
    (hm : ExactPrice a (P.s.L (mid x))) (hy : y ∈ P.rimDisc x) :
    KESU.stereo y ∈ Strip.pocket a (KESU.stereo x) := by
  obtain ⟨hy, ht, -, q, hq, hd⟩ := (h.mem_rimDisc_iff hx hr hm).mp hy
  have ht' : a ≤ _ := le_add_of_nonneg_left (h.pos.le.trans (h.rimWidth_lower x))
  refine ⟨High.mono ht ht', fun b hb => ?_⟩
  rw [kZ_stereo hx, kZ_stereo hy]
  intro hp
  refine (price_z_sub hd).high (lt_of_le_of_lt ?_ hq)
  by_cases hi : ∃ i, Hit P x i
  · rw [h.rate_hit hx hr hi]
    exact hb.trans (add_le_add h.tier_aux.2.1.le le_rfl)
  · exact (h.rate_miss hx hr hi hm).mpr ⟨hp,hb⟩

theorem rimDisc_rim (hx : x ∈ KESU.half) (hr : Rim P.s.L 1.2 x)
    (hy : y ∈ P.rimDisc x) : Rim P.s.L 1.2 y := by
  obtain ⟨a, hm⟩ := h.width.exactAt (mid x)
  have hp := (h.rimDisc_pocket hx (h.rim_lo hr) hm hy).2 _ le_rfl
  rw [kZ_stereo hx, kZ_stereo hy.1] at hp
  rw [rim_iff_z h.width,
    ((h.rimDisc_adj hx (h.rim_lo hr) hy).exact_mid h.width h.pos (h.rim_lo hr) hm).div_price_iff]
  exact (hr.price_z hm).also (hp (hr.price_z hm)).price

theorem tile_pocket (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
    (hm : ExactPrice a (P.s.L (mid x))) (hy : y ∈ tileSlice P.s.L P.p x) :
    KESU.stereo y ∈ Strip.pocket a (KESU.stereo x) := by
  have ht := hm.div_price_iff.mp (hy.1.price_mid h.width h.pos hr)
  rw [mid, mid, sub_sub_sub_cancel_right] at ht
  refine ⟨ht.high (lt_add_of_pos_left _ h.pos), fun _ _ _ => ?_⟩
  rw [kZ_stereo hx, kZ_stereo (h.tile_half hx hy), z_tileSlice hr hy, sub_self]
  exact High.zero

variable [ArcTheory] [KGeom] [ElemTheory] [StepTheory]

theorem regular_cut (i) : RegularZ (2*k) (P.s.cut i) kTube where
  lifts := (h.strip.lifts_cut i).mono (Set.subset_univ _)
  hol x hx u hu hm := by
    obtain ⟨a, he⟩ := h.width.exactAt (x 0 - K.pi/2)
    refine h.strip.arc_pocket (x := x) he hu
      ((tightZ_kZ.regularZ h.thick_nonneg).hol x hx hu hm) ?_ i
    intro t ht
    have hl := h.width_budget he
    refine ⟨High.mono (mem_tubeBall.mp (hm ht)).1 ?_,
      fun b hb _ => High.mono (tightZ_kZ.mapsTo h.thick_nonneg x hx (hm ht)) ?_⟩
    · linarith only [h.budget, hl]
    · linarith only [h.budget, hl, hb]

theorem hol_cut_pocket (he : ExactPrice a (P.s.L (mid x))) {D : Set KESU}
    (hd : D ⊆ KESU.half)
    (hp : ∀ y ∈ D, KESU.stereo y ∈ Strip.pocket a (KESU.stereo x)) (i) :
    Hol (fun y => (P.s.cut i (KESU.stereo y) : KC)) D := by
  intro u hu hm
  have hb := tightZ_kesu_stereo.hol hu (fun _ ht => subset_kThick (hd (hm ht)))
  exact (h.strip.arc_pocket (x := KESU.stereo x) he hb
    (tightZ_kZ.hol hb (fun _ ht => subset_kThick (KESU.mapsTo_stereo (hd (hm ht)))))
    (fun _ ht => hp _ (hm ht)) i).ofK

theorem hol_cut_tile (hx : x ∈ KESU.half) (i) :
    Hol (fun y => (P.s.cut i (KESU.stereo y) : KC)) (tileSlice P.s.L P.p x) := by
  by_cases hr : Rim P.s.L P.p x
  · obtain ⟨a, he⟩ := h.width.exactAt (mid x)
    exact h.hol_cut_pocket he (h.tile_half hx) (fun _ => h.tile_pocket hx hr he) i
  intro u hu hm
  obtain ⟨a, he⟩ := exists_exact (z_ne hr)
  have hh (t) (ht : t ∈ delta) := h.tile_half hx (hm ht)
  have hb := tightZ_kesu_stereo.hol hu (fun t ht => subset_kThick (hh t ht))
  refine (Strip.arc_cut_out (a := a)
    (tightZ_kZ.hol hb (fun t ht => subset_kThick (KESU.mapsTo_stereo (hh t ht)))) ?_
    (fun t ht => h.fringe_out (hh t ht) (fun hy =>
      hr (((hm ht).1.rim_iff h.width h.pos).mpr (h.rim_lo hy)))) i).ofK
  intro t ht
  rw [kZ_stereo (hh t ht)]
  exact he.also ((hm ht).1.high_z h.width h.pos hr he)

variable [LocalTheory] [ChartTheory]

theorem paint_cut (i) : P.Paint 0 (fun y => (P.s.cut i (KESU.stereo y) : KC)) where
  neutral _ _ _ _ := rfl
  core _ hx hc := (h.hol_cut_tile hx i).mono fun _ hy =>
    ⟨h.coreDisc_adj hc hy, fun hr => (h.core_not_rim hc hr).elim⟩
  allow _ hx _ := Sample.of_through h ((h.strip.lifts_cut i).ofK.comp
    (tightZ_kesu_stereo.lifts.mono fun _ hy => subset_kThick (h.tile_half hx hy))
    (Set.mapsTo_univ ..)) (fun _ _ => (h.hol_cut_tile hx i).mono Set.inter_subset_right)
  rim x hx hr :=
    let ⟨_, he⟩ := h.width.exactAt (mid x)
    h.hol_cut_pocket he (fun _ hy => hy.1) (fun _ => h.rimDisc_pocket hx hr he) i

theorem bulk_cut [TorusTheory] [PhasePaletteTheory] (i) :
    P.Bulk k (fun _ => P.s.cut i) :=
  Bulk.of_neutral h (per_plain fun _ _ _ hj => h.strip.cut_tick hj _ _)
    (h.regular_cut i) (fun _ => h.paint_cut i)

end Plan.Valid

namespace Family.Valid

variable {X R : Type} [Reps X R] {F : Family X}
variable {μ : K → X} {f : K → K → K} {x : KESU}
variable (h : F.Valid)
include h

theorem joint_cut (i) : JointT (fun a _ => (F.strip a).cut i) F.dom kTube :=
  Strip.lifts_cut (fun _ hp => (h.plan _ hp.1).strip) LiftsOn.id.snd.snd
    (h.joint.L.comp (LiftsOn.id.fst.pair ((LiftsOn.id.snd.snd.apply 0).sub (.const _)))
      (fun _ hp => hp.1)) i

variable [StepTheory]

section

variable (hp : F.paths μ f)
include hp

theorem turn_half {t} (ht : t ∈ delta) (hx : x ∈ KESU.half) :
    turn (f t) x ∈ KESU.half :=
  ((h.slide hp).step.ok ht |>.z_turn_nonneg x).mpr hx

theorem turn_fringe {t} (ht : t ∈ delta) :
    Rim (F.strip (μ t)).L 1.2 (turn (f t) x) ↔ Rim (F.strip (μ 0)).L 1.2 x :=
  ((h.slide hp).step.ok ht).rim_turn
    (h.plan_path hp zero_mem_delta).width (h.plan_path hp ht).width
    ((h.slide hp).width_exact ht) (by norm_num) x

theorem fringe_turn_out {t} (ht : t ∈ delta) (hx : x ∈ KESU.half)
    (hr : ¬ Rim (F.strip (μ 0)).L 1.2 x) :
    (F.strip (μ t)).fringe (KESU.stereo (turn (f t) x)) = 0 :=
  (h.plan_path hp ht).fringe_out (h.turn_half hp ht hx) (mt (h.turn_fringe hp ht).mp hr)

section

variable (hr : Rim (F.strip (μ 0)).L 1.2 x) {a : ℝ}
variable (he : ExactPrice a ((F.strip (μ 0)).L (mid x)))
include hr he

theorem turn_mid_high {t} (ht : t ∈ delta) :
    High a (mid (turn (f t) x) - f t (mid x)) :=
  (((h.slide hp).step.ok ht).price_mid_turn (hr.price_z he)).high (by linarith only)

theorem turn_mid_exact {t} (ht : t ∈ delta) :
    ExactPrice a ((F.strip (μ t)).L (mid (turn (f t) x))) :=
  (h.plan_path hp ht).width.exact_of_sub
    (he.div_exact_zero_iff.mp ((h.slide hp).width_exact ht (mid x)))
    (h.turn_mid_high hp hr he ht)

end

variable [ArcTheory] [ElemTheory] [KGeom]

theorem arc_cut (hx : x ∈ KESU.half) (i) :
    Arc (fun t => (F.strip (μ t)).cut i (KESU.stereo (turn (f t) x))) := by
  have hs := h.slide hp
  have ha := hs.step.walk.arc_turn x
  have hh (t) (ht : t ∈ delta) := h.turn_half hp ht hx
  have hb := tightZ_kesu_stereo.hol ha (fun t ht => subset_kThick (hh t ht))
  have hz := tightZ_kZ.hol hb (fun t ht => subset_kThick (KESU.mapsTo_stereo (hh t ht)))
  by_cases hr : Rim (F.strip (μ 0)).L 1.2 x
  · obtain ⟨a, he⟩ := (h.plan_path hp zero_mem_delta).width.exactAt (mid x)
    have hw (t) (ht : t ∈ delta) := h.turn_mid_exact hp hr he ht
    refine Strip.arc_cut_in hz hw ?_ ?_ i
    · exact hs.arcL_small (fun _ ht => (h.plan_path hp ht).strip)
        (fun _ ht => he.div_high_zero_iff.mpr (h.turn_mid_high hp hr he ht))
        (ha.fst.sub (.const _))
    · intro t ht
      rw [kZ_stereo (hh t ht)]
      exact ((h.turn_fringe hp ht).mpr hr).price_z (hw t ht)
  obtain ⟨a, he⟩ := exists_exact (z_ne hr)
  refine Strip.arc_cut_out (a := a) hz ?_ (fun _ ht => h.fringe_turn_out hp ht hx hr) i
  intro t ht
  rw [kZ_stereo (hh t ht)]
  exact he.also (((hs.step.ok ht).price_z_turn he.price).high (by linarith only))

end

variable [ArcTheory] [ElemTheory] [KGeom]
variable [ChartTheory] [LocalTheory] [TorusTheory] [PhasePaletteTheory]

theorem bulk_cut (i) {w} (hw : ∀ a ∈ F.dom, ∀ x, Price w ((F.strip a).cut i x)) :
    F.Bulk w (fun a _ => (F.strip a).cut i) :=
  .mk (fun a ha => (h.plan a ha).bulk_cut i)
    (fun a ha _ x _ => hw a ha x) (h.joint_cut i)
    (fun hp _ _ hx => h.arc_cut hp (KESU.mapsTo_unstereo hx) i)

theorem fringe' : F.Bulk 0 (fun a _ => (F.strip a).fringe) :=
  h.bulk_cut false (fun _ _ => Strip.fringe_price _)

theorem fringeTail : F.Bulk (-(2 * F.k)) (fun a _ => (F.strip a).tail) :=
  h.bulk_cut true (fun a ha x =>
    ((h.plan a ha).strip.tail_price x).mono (by linarith only [(h.plan a ha).budget]))

end Family.Valid

end

open ZoomCalc Wave Wave.Lab Rays Box PaletteMap

/-! ## Radial geometry for compression -/

variable [Request] [Design] [Block]

namespace PaletteMap

/-- Cylinder form of the radial compression. -/
def pin (b : K) : KESU → KESU := lift (compress b)

theorem pin_fst (b x) : (pin b x).1 = x.1 :=
  compress_zero_coord b _

theorem pin_mid (b x) : mid (pin b x) = mid x := by
  rw [mid, pin_fst]; rfl

theorem stereo_pin (b x) :
    KESU.stereo (pin b x) = compress b (KESU.stereo x) :=
  KESU.stereo_unstereo _

theorem pin_zero (x) : pin 0 x = Plan.embed (brim (KESU.stereo x)) := by
  rw [pin, lift, compress, zero_smul, add_zero, Plan.unstereo_cyl]

theorem pin_wall (x) : KESU.z (pin 0 x) = 0 := by
  rw [pin_zero, Plan.z_embed]

theorem trace_pin (x) : Plan.traceAt (pin 0 x) = brim (KESU.stereo x) := by
  rw [pin_zero, Plan.trace_embed]

variable {b : K} {x y : KESU} {p : ℝ}

theorem price_depth (hx : x ∈ KESU.half) :
    Price p (KESU.z x) ↔ Price p (1 - radius x) := by
  have hh : pin 0 x ∈ KESU.half := (pin_wall x).ge
  have hr : radius (pin 0 x) = 1 := by
    rw [pin_zero, radius, Plan.stereo_embed, wall_ksp, KSph.krad_val]
  have hc : χ (pin 0 x) = K.pi/2 :=
    (KS3.z_eq_zero_iff _).mp (pin_wall x)
  rw [price_z_iff, ← hr, price_radius hh hx, hc]
  exact ⟨Price.sub_symm, Price.sub_symm⟩

theorem radius_inj (hx : x ∈ KESU.half) (hy : y ∈ KESU.half) :
    radius x = radius y ↔ χ x = χ y := by
  constructor <;> intro h
  · by_contra! e
    obtain ⟨p, he⟩ := exists_exact (sub_ne_zero.mpr e)
    exact he.low ((high_radius hx hy).mp (by rw [h, sub_self]; exact .zero))
  · exact le_antisymm
      (le_of_not_gt fun g => (χ_lt hy hx g).ne' h)
      (le_of_not_gt fun g => (χ_lt hx hy g).ne h)

theorem radius_n (hx : x ∈ KESU.half) :
    radius x • n x = ksp (KESU.stereo x) := by
  rw [stereo_space, ← s_smul_n, ← radius_mul hx, ← mul_smul,
    mul_comm (radius x), inv_mul_cancel_left₀ (stereo_unit hx).ne_zero]

variable (hb : b ∈ Set.Icc 0 1)
include hb

theorem pin_half (hx : x ∈ KESU.half) : pin b x ∈ KESU.half :=
  KESU.mapsTo_unstereo (mapsTo_compress hb (KESU.mapsTo_stereo hx))

theorem pin_rad (hx : x ∈ KESU.half) : radius (pin b x) = 1 - b * (1 - radius x) := by
  rw [radius, stereo_pin, ksp_compress, krad_smul, KSph.krad_val, mul_one]
  exact abs_of_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_left
    (sub_nonneg.mpr (tube_iff.mp (KESU.mapsTo_stereo hx))) hb.2).trans (sub_le_self _ (krad_nonneg _))))

theorem pin_delta (hx : x ∈ KESU.half) (hy : y ∈ KESU.half) :
    radius (pin b x) - radius (pin b y) = b * (radius x - radius y) := by
  rw [pin_rad hb hx, pin_rad hb hy, sub_sub_sub_cancel_left,
    ← mul_sub, sub_sub_sub_cancel_left]

theorem pin_level (hx : x ∈ KESU.half) (hy : y ∈ KESU.half) (h : χ x = χ y) :
    χ (pin b x) = χ (pin b y) := by
  rw [← radius_inj (pin_half hb hx) (pin_half hb hy), ← sub_eq_zero, pin_delta hb hx hy,
    (radius_inj hx hy).mpr h, sub_self, mul_zero]

theorem pin_price (hx : x ∈ KESU.half) (hp : Price p (KESU.z x)) :
    Price p (KESU.z (pin b x)) := by
  rw [price_depth (pin_half hb hx), pin_rad hb hx, sub_sub_cancel]
  exact ((Price.one.of_le hb.1 hb.2).mul ((price_depth hx).mp hp)).mono (zero_add p).ge

section

variable {L : K → K} (hL : Width L) (hx : x ∈ KESU.half) (hr : Rim L p x)
include hL hx hr

theorem pin_rim : Rim L p (pin b x) := by
  obtain ⟨a, hm⟩ := hL.exactAt (mid x)
  rw [rim_iff_z hL, pin_mid, hm.div_price_iff]
  exact pin_price hb hx (hr.price_z hm)

variable (hp : 0 < p)
include hp

theorem pin_n : n (pin b x) = n x := by
  have rx := ((radius_exact hx).mpr (hr.exact_s hL hp)).ne_zero
  have hy := pin_half hb hx
  have ry := ((radius_exact hy).mpr ((pin_rim hb hL hx hr).exact_s hL hp)).ne_zero
  have e : n x = (brim (KESU.stereo x)).2.1 :=
    smul_right_injective _ rx ((radius_n hx).trans (KSph.krad_smul_toSph _).symm)
  apply smul_right_injective _ ry
  dsimp only
  rw [radius_n hy, stereo_pin, ksp_compress, e, pin_rad hb hx]
  rfl

theorem pin_adj : Adj L p x (pin b x) := by
  obtain ⟨a, hm⟩ := hL.exactAt (mid x)
  have hy := pin_rim hb hL hx hr
  rw [Adj.rim_at_iff hL hp hr hm, pin_fst, pin_n hb hL hx hr hp, sub_self, sub_self]
  exact ⟨.zero, (hy.price_χ (by rwa [pin_mid])).sub_trans (hr.price_χ hm).sub_symm, .zero⟩

theorem pin_dual (η) : dual L p (pin b x) η = dual L p x η := by
  have hy := pin_rim hb hL hx hr
  simp only [dual, ite_eq_right (hr.not_core hL hp), ite_eq_right (hy.not_core hL hp),
    ite_eq_left hr, ite_eq_left hy, pin_n hb hL hx hr hp]

theorem pin_edge [ChartTheory] {v} (hv : v ∈ tile Vec) :
    pin b (edge L p x v) = edge L p (pin b x) v := by
  let y := edge L p x v
  have hy' := TileSlice.edge_maps hL hp hr hv
  have hy : y ∈ KESU.half := TileSlice.half hL hp hx hy'
  have ha : Adj L p x y := hy'.1
  have e : χ y = χ x := hy'.2 hr
  have ry := ha.rim_right hL hp hr
  have ec : inChart L p (pin b x) (pin b y) = (0,v) := by
    refine Eq.trans (b := inChart L p x y) ?_
      ((chart_lens hL hp x).left (tile_large hp (show (0,v) ∈ tile Patch from ⟨.zero,hv⟩)))
    rw [inChart_rim hL hp (pin_rim hb hL hx hr), inChart_rim hL hp hr, rimIn, rimIn,
      pin_mid, pin_fst, pin_fst, pin_n hb hL hx hr hp, pin_n hb hL hy ry hp,
      pin_level hb hy hx e, e, sub_self, sub_self]
  change pin b y = chart L p (pin b x) (0,v)
  rw [← ec]
  refine ((chart_lens hL hp _).right ?_).symm
  exact ⟨p, hp, ((pin_adj hb hL hx hr hp).symm hL hp).trans hL hp
    (ha.trans hL hp (pin_adj hb hL hy ry hp))⟩

end

omit hb in
theorem rim_band {L} (hL : Width L) (hp : 0 < p) (hx : x ∈ KESU.half)
    (hr : Rim L p x) : KESU.stereo x ∈ band := by
  refine ⟨KESU.mapsTo_stereo hx, le_trans (apron_support ?_) (by norm_num)⟩
  have hz : High 0 (kZ (KESU.stereo x)) := by
    rw [kZ_stereo hx]
    exact (hr.price_z_base hL).high hp
  rw [apron_one hz]
  exact one_ne_zero

variable [KGeom]

theorem compress_at : TightZ (compress b) band :=
  compress_tight.comp ((TightZ.const b).pair .id) (fun _ hx => ⟨hb,hx⟩)

theorem pin_tight {D} (hd : Set.MapsTo KESU.stereo D band) (hh : D ⊆ KESU.half) :
    TightZ (pin b) D :=
  tightZ_kesu_unstereo.comp ((compress_at hb).comp (tightZ_kesu_stereo.mono hh) hd)
    (fun _ hx => mapsTo_compress hb (hd hx).1)

end PaletteMap

variable [Loom]

namespace Plan.Valid

variable {P : Plan} {k : ℝ} {x : KESU}
variable (h : P.Valid k)
include h

theorem tile_band (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x) :
    Set.MapsTo KESU.stereo (tileSlice P.s.L P.p x) band :=
  fun _ hy => rim_band h.width h.pos (h.tile_half hx hy) (hy.1.rim_right h.width h.pos hr)

theorem rimDisc_band (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x) :
    Set.MapsTo KESU.stereo (P.rimDisc x) band :=
  fun _ hy => rim_band h.width h.pos hy.1 ((h.rimDisc_adj hx hr hy).rim_right h.width h.pos hr)

theorem no_hit_fringe (hx : x ∈ KESU.half) (hr : Rim P.s.L 1.2 x)
    (hn : ¬ ∃ i, Hit P x i) : P.rate x = 1.2 :=
  let ⟨_, hm⟩ := h.width.exactAt (mid x)
  (h.rate_le_miss hx (h.rim_lo hr) hn).antisymm (le_of_add_le_add_right
    ((h.rate_miss hx (h.rim_lo hr) hn hm).mpr ⟨hr.price_z hm, le_rfl⟩))

variable [Rays.Theory]

theorem fringe_rate (hx : x ∈ KESU.half) (hr : Rim P.s.L 1.2 x)
    {y} (hy : y ∈ KESU.half) (hs : Rim P.s.L 1.2 y)
    (ha : Adj P.s.L P.p x y) : P.rate y = P.rate x := by
  by_cases hi : ∃ i, Hit P x i
  · rw [h.rate_hit hx (h.rim_lo hr) hi,
      h.rate_hit hy (h.rim_lo hs) ((h.hit_eq ha).mp hi)]
  · rw [h.no_hit_fringe hx hr hi, h.no_hit_fringe hy hs (mt (h.hit_eq ha).mpr hi)]

theorem pin_disc {b} (hb : b ∈ Set.Icc 0 1)
    (hx : x ∈ KESU.half) (hr : Rim P.s.L 1.2 x) :
    Set.MapsTo (pin b) (P.rimDisc x) (P.rimDisc (pin b x)) := by
  obtain ⟨a, hm⟩ := h.width.exactAt (mid x)
  have hm' : ExactPrice a (P.s.L (mid (pin b x))) := by rwa [pin_mid]
  have hu := pin_half hb hx
  have hr' := pin_rim hb h.width hx hr
  have hl := h.rim_lo hr
  have ha := pin_adj hb h.width hx hl h.pos
  intro y hy
  have hs := (h.rimDisc_adj hx hl hy).rim_right h.width h.pos hl
  obtain ⟨hv, ht, hn, hd⟩ := (h.mem_rimDisc_iff hx hl hm).mp hy
  rw [h.mem_rimDisc_iff hu (h.rim_lo hr') hm', h.rimWidth_eq' ha,
    h.fringe_rate hx hr hu hr' ha, pin_fst, pin_fst,
    pin_n hb h.width hx hl h.pos, pin_n hb h.width hv hs h.pos]
  refine ⟨pin_half hb hv, ht, hn, ?_⟩
  rw [mem_disc, ← high_radius (pin_half hb hv) hu, pin_delta hb hv hx]
  exact ((Price.one.of_le hb.1 hb.2).mul_high
    ((high_radius hv hx).mpr hd)).mono (zero_add _).ge

end Plan.Valid

/-! ## Single charge, bulk or wall -/

namespace Plan.Valid

variable [ChartTheory] [Rays.Theory]
variable {P : Plan} {k : ℝ} {x : KESU} {u : KESU → KC} {ν : Phase}
variable (h : P.Valid k)
include h

omit [ChartTheory] [Rays.Theory] in
theorem fringe_off (hx : x ∈ KESU.half) (hr : ¬ Rim P.s.L P.p x) :
    P.s.fringe (KESU.stereo x) = 0 :=
  h.fringe_out hx (mt h.rim_lo hr)

variable {b : K} (hb : b ∈ Set.Icc 0 1)
include hb

theorem sample_pin (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
    (hs : P.Sample (pin b x) ν u) : P.Sample x ν (fun y => u (pin b y)) := by
  intro η he
  have ha := pin_adj hb h.width hx hr h.pos
  obtain ⟨h0, hw⟩ := (saw_rim hr).mp he
  rw [← pin_dual hb h.width hx hr h.pos]
  refine (hs η ((saw_rim (pin_rim hb h.width hx hr)).mpr ⟨h0,?_⟩)).adj h
    (ha.symm h.width h.pos)
  exact hw.congr (fun _ hv => congrArg u (pin_edge hb h.width hx hr h.pos hv))

variable [ArcTheory] [ElemTheory] [KGeom] [LocalTheory] [StepTheory]

theorem paint_pin {D} (hm : Set.MapsTo (pin b) KESU.half D) (hl : LiftsOn u D)
    (hs : ∀ x ∈ KESU.half, Rim P.s.L P.p x → x ∈ D → P.Sample x ν u)
    (hh : ∀ x ∈ KESU.half, Rim P.s.L P.p x → x ∈ D → Hol u (P.rimDisc x ∩ D)) :
    P.Paint ν (fun x => (P.s.fringe (KESU.stereo x) : KC) * u (pin b x)) where
  neutral x hx hc := by
    rw [h.fringe_off hx (h.core_not_rim hc), KC.ofK_zero, zero_mul]
    exact fun hn => (hn rfl).elim
  core _ _ hc := (Hol.const 0).congr fun y hy => by
    rw [h.fringe_off hy.1 (mt ((h.coreDisc_adj hc hy).rim_iff h.width h.pos).mpr
      (h.core_not_rim hc)), KC.ofK_zero, zero_mul]
  allow x hx hc := by
    by_cases hr : Rim P.s.L P.p x
    · have h0 : P.Sample x 0 (fun y => (P.s.fringe (KESU.stereo y) : KC)) :=
        (h.paint_cut false).allow x hx hc
      rw [← zero_add ν]
      exact h0.mul (h.sample_pin hb hx hr (hs _ (pin_half hb hx) (pin_rim hb h.width hx hr)
        (hm hx))) h ((h.strip.lifts_cut false).ofK.comp (tightZ_kesu_stereo.lifts.mono
        (fun _ hy => subset_kThick (h.tile_half hx hy))) (Set.mapsTo_univ ..))
        (hl.comp (((pin_tight hb (h.tile_band hx hr) (h.tile_half hx)).lifts.mono
          subset_kThick)) (fun _ hy => hm (h.tile_half hx hy)))
    · refine Sample.zero.congr h fun y hy => ?_
      rw [h.fringe_off (h.tile_half hx hy) (mt (hy.1.rim_iff h.width h.pos).mpr hr),
        KC.ofK_zero, zero_mul]
  rim x hx hr := by
    by_cases hr' : Rim P.s.L 1.2 x
    · exact ((h.paint_cut false).rim x hx hr).mul
        ((hh _ (pin_half hb hx) (pin_rim hb h.width hx hr) (hm hx)).comp
          ((pin_tight hb (h.rimDisc_band hx hr) (fun _ hy => hy.1)).hol.mono subset_kThick)
          (fun _ hy => ⟨h.pin_disc hb hx hr' hy, hm hy.1⟩))
    · refine (Hol.const 0).congr fun y hy => ?_
      rw [h.fringe_out hy.1 _, KC.ofK_zero, zero_mul]
      intro hz
      refine hr' (h.rimDisc_rim hy.1 hz ?_)
      rw [h.rimDisc_eq' hx hr hy]
      exact h.isoDisc_rim' hx hr (mem_isoDisc hx)

theorem paint_compress (hu : P.Paint ν u) (hl : LiftsOn u KESU.half) :
    P.Paint ν (fun x => (P.s.fringe (KESU.stereo x) : KC) * u (pin b x)) :=
  h.paint_pin hb (fun _ hx => pin_half hb hx) hl
    (fun x hx hr _ => hu.allow x hx (hr.not_core h.width h.pos))
    (fun x hx hr _ => (hu.rim x hx hr).mono Set.inter_subset_left)

omit hb

theorem paint_brim {v} (hv : P.Brush ν v) (hl : Lifts v) :
    P.Paint ν (fun x => (P.s.fringe (KESU.stereo x) : KC) * v (brim (KESU.stereo x))) := by
  simp only [← trace_pin]
  refine h.paint_pin (u := fun x => v (traceAt x)) ⟨le_rfl, zero_le_one⟩
    (D := {x | KESU.z x = 0}) (fun x _ => pin_wall x) ?_
    (fun _ _ _ hx => hv.sample hx)
    (fun _ hx hr he => (hv.hol_wall' h hl he).mono (fun _ hy =>
      ⟨h.rimDisc_strict' hx hr hy.1,hy.2⟩))
  exact hl.comp (tightZ_traceAt.lifts.mono fun _ hx =>
    subset_kThick ((rim_of_zero hx).exact_s h.width h.pos)) (Set.mapsTo_univ ..)

end Plan.Valid

/-! ## Compatibility with the motion -/

namespace Family.Valid

variable [StepTheory]
variable {X R : Type} [Reps X R] {F : Family X} {μ f}
variable (h : F.Valid) (hp : F.paths μ f)
include h hp

variable {x : KESU} (hx : x ∈ KESU.half) (hr : Rim (F.strip (μ 0)).L 1.2 x)
include hx hr

theorem pin_turn {b} (hb : b ∈ Set.Icc 0 1) {t} (ht : t ∈ delta) :
    pin b (turn (f t) x) ∈
      strict (F.strip (μ t)).L 17 (turn (f t) (pin b x)) := by
  have pos : (0:ℝ) < 1.2 := by norm_num
  have h₀ := (h.plan_path hp zero_mem_delta).width
  have h₁ : Width (F.strip (μ t)).L := (h.plan_path hp ht).width
  have hs := (h.slide hp).step.ok ht
  have hh := h.turn_half hp ht hx
  have he := (h.turn_fringe hp ht).mpr hr
  have hx' := pin_half hb hx
  have hr' := pin_rim hb h₀ hx hr
  obtain ⟨a, hm⟩ := h₀.exactAt (mid x)
  have hm' : ExactPrice a ((F.strip (μ 0)).L (mid (pin b x))) := by
    rw [pin_mid]; exact hm
  have hm₁ := h.turn_mid_exact hp hr' hm' ht
  rw [strict_rim_iff h₁ pos ((h.turn_fringe hp ht).mpr hr'), hm₁.div_high_iff,
    hm₁.div_high_iff, pin_fst, pin_n hb h₁ hh he pos, hs.n_turn, hs.n_turn,
    pin_n hb h₀ hx hr pos, sub_self]
  have hz := hr.price_z hm
  have hz' := hr'.price_z hm'
  refine ⟨?_, ?_, High.zero⟩
  · have e' := hs.price_mid_turn hz'
    rw [pin_mid] at e'
    have e := (hs.price_mid_turn hz).sub_trans e'.sub_symm
    rw [mid, mid, sub_sub_sub_cancel_right] at e
    exact e.high (by linarith only)
  · have e := hs.price_χ_turn ((price_s _).mul hz)
    have e' := hs.price_χ_turn ((price_s _).mul hz')
    have e'' := (price_radius hh hx).mpr e
    refine Price.high (Price.sub_trans ?_ e'.sub_symm) (by linarith only)
    rw [← price_radius (pin_half hb hh) hx', pin_delta hb hh hx]
    exact ((Price.one.of_le hb.1 hb.2).mul e'').mono (zero_add _).ge

theorem pin_arc [KGeom] {b} (hb : b ∈ Set.Icc 0 1) :
    Arc (fun t => pin b (turn (f t) x)) :=
  (pin_tight hb (D := {y ∈ KESU.half | KESU.stereo y ∈ band})
    (fun _ hy => hy.2) (fun _ hy => hy.1)).hol
      ((h.slide hp).step.walk.arc_turn x) (fun _ ht =>
        have hh := h.turn_half hp ht hx
        subset_kThick ⟨hh, rim_band (h.plan_path hp ht).width (by norm_num) hh
          ((h.turn_fringe hp ht).mpr hr)⟩)

end Family.Valid

/-! ## Family assembly -/

omit [Loom] in
theorem strip_band_support {s : Strip} {k} (h : s.OK k) {x} (hx : s.fringe x ≠ 0) :
    kZ x ^ 2 ≤ 1/4 :=
  apron_support (by rw [h.apron_one hx]; exact one_ne_zero)

theorem coeff_scale (c : K) (u : Phase → K) (ν) :
    Phase.coeff (fun θ => ((c * u θ : K) : KC)) ν =
      (c : KC) * Phase.coeff (fun θ => (u θ : KC)) ν := by
  simp only [KC.ofK_mul]
  exact Phase.coeff_smul (c : KC) (fun θ => (u θ : KC)) ν

omit [Loom] in
theorem compress_tick (b d x) : compress b (tick d x) = tick d (compress b x) := by
  apply ktx_ext
  · rw [compress_zero_coord, tick_zero, tick_zero, compress_zero_coord]
  · rw [ksp_compress, tick_ksp, brim_tick, tick_ksp, ksp_compress]

namespace Family

variable [KGeom] [ArcTheory] [ElemTheory] [StepTheory]
variable {X R : Type} [Reps X R] {F : Family X} {w : ℝ}

theorem Valid.mask (h : F.Valid) {u : X → TField K}
    (hp : ∀ a ∈ F.dom, PerT (u a) kTube)
    (hr : ∀ a ∈ F.dom, RegularZ (2*F.k) (Function.uncurry (u a)) (Set.univ ×ˢ band))
    (ho : ∀ a ∈ F.dom, ∀ x ∈ kTube, Phase.Order 2 (fun θ => u a θ x))
    (hc : ∀ a ∈ F.dom, ∀ ν, Phase.Label ν →
      (F.plan a).Paint ν (fun x => ((F.strip a).fringe (KESU.stereo x) : KC) *
        Phase.coeff (fun θ => (u a θ (KESU.stereo x) : KC)) ν))
    (hw : ∀ a ∈ F.dom, ∀ θ x, x ∈ kTube → Price w (u a θ x))
    (hj : JointT u F.dom band)
    (ha : ∀ {μ f}, F.paths μ f → ∀ θ, ∀ x ∈ KESU.half,
      Rim (F.strip (μ 0)).L 1.2 x → Arc (fun t => u (μ t) θ (KESU.stereo (turn (f t) x)))) :
    F.BulkScalar w (fun a θ x => (F.strip a).fringe x * u a θ x) where
  bulk a he := {
    perT := {
      phase := fun x hx θ ν hν => congrArg _ ((hp a he).phase x hx θ ν hν)
      time := by
        intro θ t x hx j hj
        rw [(hp a he).time θ t x hx j hj, ← tick_ktx, strip, (h.plan a he).strip.fringe_tick hj]
    }
    regular := by
      have hv := h.plan a he
      refine band_regular TightZ.id.snd h.thick_nonneg (fun _ hn =>
        strip_band_support hv.strip (left_ne_zero_of_mul hn)) ?_
      exact ((hv.regular_cut false).pre TightZ.id.snd h.thick_nonneg
        (fun _ hx => hx.1.2)).mul ((hr a he).mono fun _ hx =>
          ⟨hx.1.1, hx.1.2, hx.2⟩)
    order := fun x hx => (Phase.Order.const 0 _).mul (ho a he x hx)
    paint := fun ν hν => by
      simp only [coeff_scale]
      exact hc a he ν hν
  }
  price a he θ x hx := (((F.strip a).fringe_price x).mul (hw a he θ x hx)).mono (zero_add w).ge
  joint := band_lifts LiftsOn.id.snd.snd
    (fun _ he hn => strip_band_support (h.plan _ he.1).strip (left_ne_zero_of_mul hn))
    (((h.joint_cut false).mono (fun _ he => he.1)).mul
      (hj.mono fun _ he => ⟨he.1.1, he.1.2.1, he.1.2.2, he.2.trans (by norm_num)⟩))
  arc {μ f} hm θ x hx := by
    unfold turnT
    have hy := KESU.mapsTo_unstereo hx
    by_cases hi : Rim (F.strip (μ 0)).L 1.2 (KESU.unstereo x)
    · exact (h.arc_cut hm hy false).mul (ha hm θ _ hy hi)
    · refine (Arc.const 0).congr fun t ht => ?_
      rw [h.fringe_turn_out hm ht hy hi, zero_mul]

variable [ChartTheory] [LocalTheory] [Rays.Theory] [BasicPaletteTheory] [PhasePaletteTheory]

theorem FaceScalar.brim' {u : X → WField K} (hu : F.FaceScalar w u) (h : F.Valid) :
    F.BulkScalar w (fun a θ x => (F.strip a).fringe x * u a θ (brim x)) := by
  refine h.mask ?_ ?_ (fun a he _ _ => (hu.face a he).order _) ?_
    (fun a he θ _ _ => hu.price a he θ _) ?_ ?_
  · intro a he
    have hp := (hu.face a he).perW
    refine ⟨fun _ _ => hp.phase _, ?_⟩
    intro θ t x _ j hj
    rw [← tick_ktx, brim_tick]
    exact hp.time θ _ _ j hj
  · exact fun a he => (hu.face a he).regular.pre
      (TightZ.id.fst.pair (brim_tight.comp TightZ.id.snd (fun _ hp => hp.2)))
      h.thick_nonneg (Set.mapsTo_univ ..)
  · intro a he ν hν
    have hv := hu.face a he
    exact (h.plan a he).paint_brim (hv.brush ν hν) (hv.toFace.lifts_coeff' () ν)
  · exact hu.joint.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
      (brim_tight.lifts.comp LiftsOn.id.snd.snd (fun _ hp => subset_kThick hp.2.2))))
      (fun _ hp => ⟨hp.1, Set.mem_univ _⟩)
  · intro μ f hp θ x hx hr
    have hb : (0:K) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    simp only [← trace_pin]
    exact hu.toFace.arc_wall h hp (pin_wall x) (h.pin_arc hp hx hr hb)
      (fun _ ht => ⟨h.pin_turn hp hx hr hb ht, pin_wall _⟩) θ

theorem BulkScalar.compress' {u : X → TField K} (hu : F.BulkScalar w u) (h : F.Valid)
    {b : X → K} (hb : Set.MapsTo b F.dom (Set.Icc 0 1)) (hl : LiftsOn b F.dom)
    (hc : ∀ {μ f}, F.paths μ f → ∀ t ∈ delta, b (μ t) = b (μ 0)) :
    F.BulkScalar w (fun a θ x => (F.strip a).fringe x * u a θ (compress (b a) x)) := by
  have hm {a} (he : a ∈ F.dom) := mapsTo_compress (hb he)
  refine h.mask ?_ ?_ (fun a he _ hx => (hu.bulk a he).order _ (hm he hx)) ?_
    (fun a he θ _ hx => hu.price a he θ _ (hm he hx)) ?_ ?_
  · intro a he
    have hp := (hu.bulk a he).perT
    refine ⟨fun _ hx => hp.phase _ (hm he hx), ?_⟩
    intro θ t x hx j hj
    rw [← tick_ktx, compress_tick]
    exact per_tick hp θ (hm he hx) hj
  · exact fun a he => (hu.bulk a he).regular.pre
      (TightZ.id.fst.pair ((compress_at (hb he)).comp TightZ.id.snd (fun _ hp => hp.2)))
      h.thick_nonneg (fun _ hp => ⟨hp.1, hm he hp.2.1⟩)
  · intro a he ν hν
    have hv := hu.bulk a he
    simp only [← stereo_pin]
    exact (h.plan a he).paint_compress (hb he) (hv.paint ν hν)
      (hv.toBulk.lifts_coeff_half () ν)
  · exact hu.joint.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
      (compress_tight.lifts.comp
        ((hl.comp LiftsOn.id.fst (fun _ hp => hp.1)).pair LiftsOn.id.snd.snd)
        (fun _ hp => subset_kThick ⟨hb hp.1, hp.2.2⟩))))
      (fun _ hp => ⟨hp.1,hp.2.1,hm hp.1 hp.2.2.1⟩)
  · intro μ f hp θ x hx hr
    have hb' := hb (h.mapsTo hp zero_mem_delta)
    refine (hu.toBulk.arc_near' h hp (pin_half hb' hx) (h.pin_arc hp hx hr hb')
      (fun _ ht => ⟨h.pin_turn hp hx hr hb' ht, pin_half hb' (h.turn_half hp ht hx)⟩) θ).congr ?_
    intro t ht
    dsimp only
    rw [stereo_pin, hc hp t ht]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem Face.brim' {u : X → WField A} (hu : F.Face w u) (h : F.Valid) :
    F.Bulk w (fun a θ x => (F.strip a).fringe x • u a θ (Echo.brim x)) := by
  intro i
  simp only [map_smul]
  exact (hu i).brim' h

theorem Bulk.compress' {u : X → TField A} (hu : F.Bulk w u) (h : F.Valid)
    {b : X → K} (hb : Set.MapsTo b F.dom (Set.Icc 0 1)) (hl : LiftsOn b F.dom)
    (hc : ∀ {μ f}, F.paths μ f → ∀ t ∈ delta, b (μ t) = b (μ 0)) :
    F.Bulk w (fun a θ x => (F.strip a).fringe x • u a θ (Echo.compress (b a) x)) := by
  intro i
  simp only [map_smul]
  exact (hu i).compress' h hb hl hc

end Family

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
