module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteCollar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Symm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKStripAPI

/-!
# Proof of the palette operations

Peeling by radial FTC (ADS qecho); also palette symmetries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Rays Box PaletteMap

/-! ## Peeling -/

variable [Request] [Design] [Block]

namespace PaletteMap

theorem brim_wall (x) : brim (kCylMap x) = x := by
  refine Prod.ext rfl ?_
  change KSph.toSph (ksp _) = _
  rw [wall_ksp, KSph.toSph_val_self]

theorem kZ_wall (x) : kZ (kCylMap x) = 0 := by
  rw [kZ_eq, wall_ksp, krad_sq, x.2.2]
  norm_num

theorem fringe_wall (s : Strip) (x) : s.fringe (kCylMap x) = 1 := by
  apply Strip.Collar.fringe_eq_one
  rw [Strip.Collar, kZ_wall, zero_div]
  exact .zero

/-- `x - wall`, divided by the defining function. -/
def spindle (x : KV 4) : KV 4 :=
  let r := krad (ksp x)
  (- (1+r^2) / (1+r)) • kCylMap (0, (brim x).2)

theorem spindle_spec (x) : kZ x • spindle x = x - kCylMap (brim x) := by
  let r := krad (ksp x)
  have hr : 0 ≤ r := krad_nonneg _
  have e : kZ x * (- (1+r^2) / (1+r)) = r - 1 := by
    rw [kZ_eq]
    change (2 / (1+r^2) - 1) * _ = _
    field_simp
    ring
  simp only [spindle, ← mul_smul]
  rw [e]
  apply ktx_ext
  · change (r-1) • (0 : K) = x 0 - x 0
    rw [sub_self, smul_zero]
  · rw [ksp_smul, ksp_sub, wall_ksp, wall_ksp, sub_smul, one_smul]
    exact congrArg (· - _) (KSph.krad_smul_toSph _)

theorem low_rad (x : KV 4) : Low 0 (1+krad (ksp x)) :=
  fun ⟨_, h, he⟩ => ExactPrice.one.low
    ⟨_, h, he.of_le zero_le_one (le_add_of_nonneg_right (krad_nonneg _))⟩

theorem spindle_tick (d x) : spindle (tick d x) = spindle x := by
  rw [spindle, tick_ksp, brim_tick]
  rfl

theorem spindle_price {x} (hx : x ∈ kTube) : Price 0 (spindle x) := by
  have he : Price 0 (krad (ksp x)^2) := by
    simpa only [mul_zero] using (tube_price hx).krad.pow 2
  have hn : Price 0 (kCylMap (0, (brim x).2)) := by
    intro i
    refine Fin.cases ?_ (fun j => tube_price (wall_tube _) j) i
    exact .zero
  exact (((Price.one.add he).neg.div (low_rad x)).smul hn).mono (by norm_num)

theorem spindle_regular [KGeom] [ArcTheory] : RegularZ 0 spindle band := by
  have h := (tightZ_krad 3).comp split_disk.snd
    (fun _ (hx : _ ∈ band) => band_radius hx.2)
  have hr := h.regularZ le_rfl
  refine ((((RegularZ.const _).add (hr.pow 2)).neg.div ((RegularZ.const _).add hr) (p:=0)
    ?_).smul ((tightZ_kCylMap.comp_univ ((TightZ.const _).pair brim_tight.snd)).regularZ le_rfl))
  rintro y ⟨x, hx, hy⟩
  exact ⟨.add .one ((tube_price hx.1).krad.also (High.price (h.mapsTo le_rfl _ hx hy))),
    low_rad y⟩

def needle (s : Strip) (u : KV 4 → K) (b : K) (x : KV 4) : K :=
  ∑ i, (apron x • spindle x i) • (s.fringe x • kDderiv i u (compress b x))

variable {s : Strip} {k : ℝ} {u : KV 4 → K} {x : KV 4}

theorem deriv_compress (x b) :
    HasDifZ (fun t => compress t x) b 1 (x - kCylMap (brim x)) := by
  simpa only [compress, one_smul, smul_zero, add_zero, zero_add] using
    (HasDifZ.const (kCylMap (brim x))).add
      ((HasDifZ.id (x := b) (v := 1)).smul (.const (x - kCylMap (brim x))))

variable [ArcTheory]

theorem dif_expansion (h : HolAt u x) (v) :
    difZ u x v = ∑ i, v i • kDderiv i u x := by
  have e : ∑ i, v i • (Pi.single i 1 : KV 4) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← e]
  simp only [h.difZ_dir_sum, h.difZ_dir_smul]
  rfl

theorem deriv_needle (hs : s.OK k) {b} (h : HolAt u (compress b x)) :
    HasDifZ (fun t => s.fringe x • u (compress t x)) b 1 (kZ x • needle s u b x) := by
  have hd := (HasDifZ.const (s.fringe x)).smul ((deriv_compress x b).comp h)
  rw [zero_smul, zero_add, ← spindle_spec x, h.difZ_dir_smul, dif_expansion h,
    Finset.smul_sum, Finset.smul_sum] at hd
  rw [needle, Finset.smul_sum]
  convert! hd using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : s.fringe x = 0
  · rw [e, zero_smul, zero_smul, smul_zero, smul_zero]
  rw [hs.apron_one e, one_smul, smul_comm (spindle x i), smul_comm (kZ x)]

def division (s : Strip) (u : KV 4 → K) (x : KV 4) : K :=
  s.tail x • u x + integralZ unitZ (fun b => needle s u b x)

variable [IntegrationTheory]

theorem division_spec (hs : s.OK k) (hz : ∀ y, kZ y = 0 → u y = 0)
    (hl : LiftsOn u kTube) (hu : ∀ y ∈ kTube, HolAt u y) (hx : x ∈ kTube)
    (hn : LiftsOn (fun b => needle s u b x) (Set.Icc 0 1)) :
    kZ x • division s u x = u x := by
  by_cases h : kZ x = 0
  · rw [h, zero_smul, hz _ h]
  have e : integralZ unitZ (fun b => kZ x • needle s u b x) =
      s.fringe x • u (compress 1 x) - s.fringe x • u (compress 0 x) := by
    refine integralZ_eq_sub (b := 1) (f := fun b => s.fringe x • u (compress b x)) ?_ ?_ ?_
    · rw [Set.uIcc_of_le zero_le_one]
      exact (LiftsOn.const _).smul (hl.comp ((LiftsOn.const _).add
        (LiftsOn.id.smul (.const _))) fun _ hb => mapsTo_compress hb hx)
    · rw [Set.uIcc_of_le zero_le_one]
      exact (LiftsOn.const _).smul hn
    · rw [Set.uIoo_of_le zero_le_one]
      exact fun _ hb => deriv_needle hs (hu _ (mapsTo_compress (Set.Ioo_subset_Icc_self hb) hx))
  rw [division, smul_add, ← integralZ_smul, e, compress, one_smul, add_sub_cancel,
    compress, zero_smul, add_zero, hz _ (kZ_wall _), smul_zero, sub_zero, ← mul_smul, Strip.tail,
    mul_div_cancel₀ _ h, sub_smul, one_smul, sub_add_cancel]

end PaletteMap

variable [Loom]

namespace Family

theorem fiber_lifts {X R : Type} [Reps X R] {D : Set X} {V : Set K}
    {u : X × K → TField K} (h : JointT u (D ×ˢ V) kTube)
    {a} (ha : a ∈ D) (θ) {x} (hx : x ∈ kTube) :
    LiftsOn (fun b => u (a,b) θ x) V :=
  h.comp (((LiftsOn.const a).pair .id).pair (.const (θ, x)))
    (fun _ hb => ⟨⟨ha, hb⟩, Set.mem_univ _, hx⟩)

variable [ArcTheory] [ElemTheory] [KmanTheory]
variable [StepTheory] [ChartTheory] [LocalTheory] [TorusTheory]
variable [Rays.Theory] [BasicPaletteTheory] [PhasePaletteTheory]
variable {X R : Type} [Reps X R] {F : Family X} {w : ℝ}

section

variable {u : X → TField K}

theorem Bulk.bulk_needle (hu : F.Bulk w u) (h : F.Valid) :
    (F.over (Set.Icc 0 1)).Bulk (w - 2 * F.k)
      (fun a θ => needle (F.strip a.1) (u a.1 θ) a.2) := by
  unfold needle
  refine Bulk.sum fun i _ => ?_
  have hs : F.Bulk 0 (fun _ _ x => apron x • spindle x i) :=
    h.unit_apron' (per_plain fun _ _ _ _ => congrFun (spindle_tick ..) i)
      (spindle_regular.apply i) (fun _ hx => spindle_price hx.1 i)
  rw [← zero_add (w - _)]
  refine (hs.over _).smul ?_ (h.over _)
  refine ((hu.deriv' h i).over _).compress' (h.over _) (fun _ ha => ha.2) LiftsOn.id.snd ?_
  rintro _ _ ⟨_, _, _, _, rfl⟩ _ _
  exact rfl

variable [IntegrationTheory]

theorem Bulk.divides_scalar (hu : F.Bulk w u) (h : F.Valid)
    (hz : ∀ a ∈ F.dom, ∀ θ x, kZ x = 0 → u a θ x = 0) :
    ∃ v, F.Bulk (w - 2 * F.k) v ∧ ∀ a ∈ F.dom, ∀ θ x, x ∈ kTube →
      kZ x • v a θ x = u a θ x := by
  refine ⟨(fun a θ => division (F.strip a) (u a θ)), ?_, ?_⟩
  · unfold division
    refine Bulk.add ?_ ?_
    · rw [sub_eq_neg_add]
      exact h.fringeTail.smul hu h
    rw [← zero_add (w - _)]
    refine Bulk.integralZ h ?_ ?_ ?_
    · rw [unitZ_set_k]
      exact fun _ hb => (hu.bulk_needle h).fiber hb
    · rw [unitZ_set_k]
      exact (hu.bulk_needle h).joint
    · rw [unitZ_mass]
      exact .one
  intro a ha θ x hx
  refine division_spec (h.plan _ ha).strip (hz a ha θ) ?_
    (fun _ hy => hu.holAt_thick ha θ (subset_kThick hy)) hx ?_
  · exact hu.joint.comp ((LiftsOn.const a).pair ((LiftsOn.const θ).pair .id))
      (fun _ hy => ⟨ha, Set.mem_univ _, hy⟩)
  exact fiber_lifts (D := F.dom) (hu.bulk_needle h).joint ha θ hx

end

variable [IntegrationTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {u : X → TField A}

theorem Bulk.divides (hu : F.Bulk w u) (h : F.Valid)
    (hz : ∀ a ∈ F.dom, ∀ θ x, kZ x = 0 → u a θ x = 0) :
    ∃ v : X → TField A, F.Bulk (w - 2 * F.k) v ∧ ∀ a ∈ F.dom, ∀ θ x, x ∈ kTube →
      kZ x • v a θ x = u a θ x := by
  choose v hv he using fun i => (hu.coord i).divides_scalar h (by
    intro a ha θ x hx
    rw [hz a ha θ x hx, map_zero]
    rfl)
  refine ⟨fun a θ x => Cart.coord.symm (fun i => v i a θ x),
    Bulk.of_coord (fun i => ?_), ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply] using hv i
  · intro a ha θ x hx
    apply Cart.coord.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact funext fun i => he i _ ha θ _ hx

theorem Bulk.peel' (hu : F.Bulk w u) (h : F.Valid)
    (hz : ∀ a ∈ F.dom, ∀ θ x, kZ x = 0 → u a θ x = 0) :
    F.Bulk (w - 2 * F.k) (fun a θ => ADS.kPeel (u a θ)) := by
  obtain ⟨v, hv, he⟩ := hu.divides h hz
  refine hv.congr h ?_
  rintro a ha θ _ ⟨x, hx, hy⟩
  have hg := (hv.bulk _ ha).hol_thickness hx θ
  have hr := h.thick_nonneg
  have hz := (tightZ_kZ.regularZ hr).hol x hx
  refine (kPeel_unique hr hx hg ?_ hy).symm
  intro z hm
  exact ((throughSet_tube hr).through _ hx).unique (hz.smul hg)
    ((hu.bulk _ ha).hol_thickness hx θ)
    (fun _ hb => he a ha θ _ hb.2) hm

theorem Bulk.strip' [Cal.ZoomTheory] [Ward.KStripTheory]
    {v : X → TField K} (hv : F.Bulk w v) (h : F.Valid) {n}
    (hz : ∀ a ∈ F.dom, ∀ θ t (ω : KS2), FG.Vanish n (v a θ) t ω.1) :
    F.Bulk (w - 2*n*F.k) (fun a θ => FG.strip n (v a θ)) := by
  have hn a (ha : a ∈ F.dom) θ x (hx : kZ x = 0) : Cal.nice (v a θ) x :=
    hv.holAt_thick ha θ (subset_kThick ((kTube_iff x).mpr hx.ge))
  have hb (j : ℕ) (hj : j ≤ n) :
      F.Bulk (w - 2*j*F.k) (fun a θ => ADS.kPeel^[j] (v a θ)) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
      exact hv
    | succ j ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_mul, ← sub_sub]
      simp only [Function.iterate_succ_apply']
      exact (ih (Nat.le_of_succ_le hj)).peel' h
        (fun a ha θ => Ward.peel_wall (hn a ha θ) (hz a ha θ) j hj)
  exact (hb n le_rfl).congr h fun a ha θ x _ =>
    congrFun (Ward.strip_iterate (hn a ha θ) (hz a ha θ)).symm x

end Family
end

section

open ZoomCalc Wave Wave.Lab Rays Box PaletteMap

/-! ## Inversion and time shifts -/

variable [Request] [Design] [Block] [Loom]

namespace Plan

variable {P : Plan} {k : ℝ} {x y : KESU}

theorem coreWidth_eq_of (hl : P.s.L y.1 = P.s.L x.1) (hs : Rays.s y = Rays.s x) :
    P.coreWidth y = P.coreWidth x := by
  rw [coreWidth, coreWidth]
  cases P.heat
  · simp only [spanAt, hl]
  · dsimp only
    rw [hl, hs]

theorem rim_eq_of (hl : P.s.L (mid y) = P.s.L (mid x)) (hz : KESU.z y = KESU.z x)
    (hh : ∀ i, Hit P y i ↔ Hit P x i) :
    P.rimWidth y = P.rimWidth x ∧ P.rimDepth y = P.rimDepth x := by
  classical
  unfold rimWidth rimDepth
  simp only [hh, hz, hl, and_self]

theorem core_invert : Set.MapsTo KESU.inversion (P.coreDisc x) (P.coreDisc x.inversion) := by
  intro z hz
  refine ⟨hz.1, hz.2.1, ?_⟩
  rw [coreWidth_eq_of _ (s_inversion x)]
  · change High 0 (_ • (inversionVec z.2.1 - inversionVec x.2.1))
    rw [← map_sub, ← map_smul]
    obtain ⟨_, h, he⟩ := hz.2.2
    exact ⟨_, h, Price.packQ he.imQ.neg he.reQ⟩
  · exact rfl

theorem Valid.rim_invert (h : P.Valid k) :
    Set.MapsTo KESU.inversion (P.rimDisc x) (P.rimDisc x.inversion) := by
  have hh i : Hit P x.inversion i ↔ Hit P x i :=
    ⟨fun g => inversion_twice x ▸ g.inversion h, fun g => g.inversion h⟩
  obtain ⟨hw, hd⟩ := rim_eq_of (x := x) (y := x.inversion) rfl rfl hh
  intro z hz
  refine ⟨hz.1, by rw [hw]; exact hz.2.1, ?_, ?_⟩
  · rw [hw, n_inversion, n_inversion, neg_sub_neg]
    exact hz.2.2.1.sub_symm
  · rw [hd, χ_inversion, χ_inversion]
    exact hz.2.2.2

variable {a : K}

omit [Loom] in
theorem unshift (a x) : KESU.shift (-a) (KESU.shift a x) = x :=
  Prod.ext (add_neg_cancel_right ..) rfl

omit [Loom] in
theorem sin_neg_zero (ha : K.sin a = 0) : K.sin (-a) = 0 := by
  rw [K.sin_neg, ha, neg_zero]

theorem Valid.core_translate (h : P.Valid k) (ha : K.sin a = 0) :
    Set.MapsTo (KESU.shift a) (P.coreDisc x) (P.coreDisc (x.shift a)) := by
  have hl : P.s.L (x.shift a).1 = P.s.L x.1 := h.width.add_of_sin_zero _ ha
  intro z hz
  refine ⟨hz.1, ?_, ?_⟩
  · rw [hl, show (z.shift a).1 - (x.shift a).1 = z.1 - x.1 from add_sub_add_right_eq_sub ..]
    exact hz.2.1
  · rw [coreWidth_eq_of hl rfl]
    exact hz.2.2

theorem Valid.rim_translate (h : P.Valid k) (ha : K.sin a = 0) :
    Set.MapsTo (KESU.shift a) (P.rimDisc x) (P.rimDisc (x.shift a)) := by
  have hl : P.s.L (mid (x.shift a)) = P.s.L (mid x) := by
    rw [mid_shift, h.width.add_of_sin_zero _ ha]
  have hh i : Hit P (x.shift a) i ↔ Hit P x i :=
    ⟨fun g => unshift a x ▸ g.shift h (sin_neg_zero ha), fun g => g.shift h ha⟩
  obtain ⟨hw, hd⟩ := rim_eq_of hl rfl hh
  intro z hz
  refine ⟨hz.1, ?_, by rw [hw]; exact hz.2.2.1, by rw [hd]; exact hz.2.2.2⟩
  rw [hw, hl, show (z.shift a).1 - (x.shift a).1 = z.1 - x.1 from add_sub_add_right_eq_sub ..]
  exact hz.2.1

variable [SymmTheory] {u : KESU → KC} {ν : Phase}

theorem Paint.match_pull (hu : P.Paint ν u) (h : P.Valid k) (hl : LiftsOn u KESU.half)
    {g : KESU → KESU} {m : KESU → Patch → Patch} {c v}
    (hg : TightZ g) (ht : Set.MapsTo g KESU.half KESU.half)
    (hc : ∀ x, Set.MapsTo g (P.coreDisc x) (P.coreDisc (g x)))
    (hr : ∀ x, Set.MapsTo g (P.rimDisc x) (P.rimDisc (g x)))
    (hm : ∀ x, Match P.s.L P.p x g (m x) c v)
    (ha : ∀ x w, Allow P (g x) ν (v w) → Allow P x ν w) :
    P.Paint ν (fun x => u (g x)) where
  neutral x hx hxc := hu.neutral _ (ht hx) ((hm x).core_iff.mpr hxc)
  core x hx hxc := (hu.core _ (ht hx) ((hm x).core_iff.mpr hxc)).comp
    (hg.hol_univ.mono (Set.subset_univ _)) (hc x)
  rim x hx hxr := (hu.rim _ (ht hx) ((hm x).rim_iff.mpr hxr)).comp
    (hg.hol_univ.mono (Set.subset_univ _)) (hr x)
  allow x hx hxc η hs := by
    apply ha
    rw [← (hm x).dual_eq]
    exact hu.allow _ (ht hx) (mt (hm x).core_iff.mp hxc) _
      (((hm x).saw_iff (hl.mono (h.tile_half (ht hx))) _).mp hs)

variable [KGeom]

theorem Paint.inversion' (hu : P.Paint ν u) (h : P.Valid k) (hl : LiftsOn u KESU.half) :
    P.Paint ν (fun x => u x.inversion) :=
  hu.match_pull h hl tightZ_kesu_inversion (fun _ hx => hx)
    (fun _ => core_invert) (fun _ => h.rim_invert) (match_inversion h.width h.pos)
    (fun _ _ ha => by simpa only [inversion_twice, inversionView_twice] using ha.inversion h)

omit [Loom] [SymmTheory] in
theorem translate_tight (a : K) : TightZ (KESU.shift a) :=
  tightZ_kesu_shift.comp_univ ((TightZ.const _).pair .id)

theorem Paint.shift_time' (hu : P.Paint ν u) (h : P.Valid k)
    (hl : LiftsOn u KESU.half) (ha : K.sin a = 0) :
    P.Paint ν (fun x => u (x.shift a)) :=
  hu.match_pull h hl (translate_tight _) (fun _ hx => hx)
    (fun _ => h.core_translate ha) (fun _ => h.rim_translate ha)
    (match_shift h.width h.pos ha)
    (fun x _ hg => unshift a x ▸ hg.shift h (sin_neg_zero ha))

end Plan

namespace Family

variable [KGeom] [PhasePaletteTheory] [BasicPaletteTheory]
variable {X R : Type} [Reps X R] {F : Family X}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {w : ℝ} {u : X → TField A}

theorem Bulk.symmetry_pull (hu : F.Bulk w u) (h : F.Valid)
    {g : KESU → KESU} (hg : TightZ g) (ht : Set.MapsTo g KESU.half KESU.half)
    (hp : ∀ {P : Plan} {k ν v}, P.Paint ν v → P.Valid k → LiftsOn v KESU.half →
      P.Paint ν (fun x => v (g x)))
    (ha : ∀ {f}, Step f → ∀ x, g (turn f x) = turn f (g x))
    {b : KV 4 → KV 4} (hb : ∀ x, b (KESU.stereo x) = KESU.stereo (g x))
    (he : ∀ d x, b (tick d x) = tick d (b x)) :
    F.Bulk w (fun a θ x => u a θ (b x)) := by
  have bd x : b x = KESU.stereo (g (KESU.unstereo x)) := by
    rw [← hb, KESU.stereo_unstereo]
  have hm := ht.comp KESU.mapsTo_unstereo
  have hbt : Set.MapsTo b kTube kTube := by
    rw [funext bd]
    exact KESU.mapsTo_stereo.comp hm
  refine hu.pull_lab h ?_ hbt he ?_ ?_
  · rw [funext bd]
    exact tightZ_kesu_stereo.comp (hg.comp_univ tightZ_kesu_unstereo) hm
  · intro a hx ν v hv hl
    refine (hp hv (h.plan _ hx) hl).congr_half (h.plan _ hx) ?_
    intro y hy
    dsimp only [PaletteMap.lift]
    rw [hb, Plan.stereo_left (ht hy)]
  · intro μ f hp θ x hx
    refine (hu.arc hp θ _ (hbt hx)).congr ?_
    intro t hδ
    dsimp only [turnT]
    rw [hb, ha ((h.slide hp).step.ok hδ), bd x, Plan.stereo_left (ht (KESU.mapsTo_unstereo hx))]

variable [StepTheory] [SymmTheory]

theorem Bulk.inversion' (hu : F.Bulk w u) (h : F.Valid) :
    F.Bulk w (fun a θ x => u a θ (ktx (x 0) (-ksp x))) := by
  refine hu.symmetry_pull h tightZ_kesu_inversion (fun _ hx => hx)
    Plan.Paint.inversion' (fun hs => hs.inversion_turn) (b := fun x => ktx (x 0) (-ksp x)) ?_ ?_
  · intro x
    refine ktx_ext rfl ?_
    have e : x.inversion.2.xyz = -x.2.xyz := im_inversion _
    rw [ksp_ktx, stereo_space, stereo_space, e, smul_neg]
    rfl
  · intro d x
    rw [tick_zero, tick_ksp, tick_ktx]

theorem Bulk.shift_time' (hu : F.Bulk w u) (h : F.Valid) {b} (hb : K.sin b = 0) :
    F.Bulk w (fun a θ x => u a θ (ktx (x 0 + b) (ksp x))) := by
  refine hu.symmetry_pull h (Plan.translate_tight b) (fun _ hx => hx)
    (fun hv h hl => hv.shift_time' h hl hb) (fun hs => hs.shift_turn hb) (b := tick b) ?_ ?_
  · intro x
    refine ktx_ext rfl ?_
    rw [tick_ksp, stereo_space, stereo_space]
    rfl
  · intro d x
    apply ktx_ext
    · exact add_right_comm ..
    · rw [tick_ksp, tick_ksp, tick_ksp, tick_ksp]

variable [ArcTheory] [ElemTheory] [ChartTheory] [LocalTheory] [Rays.Theory]
variable {v : X → WField A}

theorem Face.inversion' (hv : F.Face w v) (h : F.Valid) :
    F.Face w (fun a θ x => v a θ (x.1, -x.2)) := by
  refine (((hv.brim' h).inversion' h).wall' h).congr h ?_
  intro a _ θ x
  have e : ktx (kCylMap x 0) (-ksp (kCylMap x)) = kCylMap (x.1, -x.2) := by
    rw [wall_ksp]
    symm
    exact wall_ktx _
  rw [e, brim_wall, fringe_wall, one_smul]

theorem Face.shift_time' (hv : F.Face w v) (h : F.Valid) {b} (hb : K.sin b = 0) :
    F.Face w (fun a θ x => v a θ (x.1 + b, x.2)) := by
  refine (((hv.brim' h).shift_time' h hb).wall' h).congr h ?_
  intro a _ θ x
  have e : ktx (kCylMap x 0 + b) (ksp (kCylMap x)) = kCylMap (x.1 + b, x.2) := by
    rw [wall_ksp]
    symm
    exact wall_ktx _
  rw [e, brim_wall, fringe_wall, one_smul]

end Family

/-! ## Assembly -/

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [KmanTheory]
variable [StepTheory] [ChartTheory] [LocalTheory] [TorusTheory]
variable [Rays.Theory] [BasicPaletteTheory] [PhasePaletteTheory]
variable [SymmTheory] [Cal.ZoomTheory] [Ward.KStripTheory]

theorem paletteTheory : PaletteTheory where
  tightZ_brim := brim_tight
  tightZ_compress := compress_tight
  regularZ_apron := apron_reg
  regularZ_flap := flap_reg
  ball_rect h := h.ball_rect'
  radial_ball_rect h := h.radial_ball_rect'
  rect_eq h := h.rect_eq'
  central_rect h := h.central_rect'
  paint_inversion := Plan.Paint.inversion'
  paint_shift_time := Plan.Paint.shift_time'
  paint_refine := Plan.Paint.refine'
  brush_refine := Plan.Brush.refine'
  to_singleton := Plan.Bulk.to_singleton'
  bulk_refine hu h := hu.refine' h
  hol_isoDisc hu h := hu.hol_isoDisc' h
  neutral_core hu h := hu.neutral_core' h
  hol_rect hu h := hu.hol_rect' h
  of_rect := Plan.Bulk.of_rect'
  of_core := Plan.Bulk.of_core'
  unit_bulk := Plan.Bulk.unit_scale'
  face_to_singleton := Plan.Face.to_singleton'
  face_refine hu h := hu.refine' h
  unit_face := Plan.Face.unit_scale'
  arc_core_iff := Family.Valid.arc_core_iff'
  unit_scale h := h.unit_scale'
  face_unit_scale h := h.face_unit_scale'
  unit_apron := Family.Valid.unit_apron'
  valid_flap := Family.Valid.flap'
  fringe h := h.fringe'
  arc_thick hu h hp := hu.arc_thick' h hp
  arc_near hu h hp := hu.arc_near' h hp
  arc_near_before hu h hp := hu.arc_near_before' h hp
  arc_angular := Family.Bulk.arc_angular'
  family_of_rect := Family.Bulk.of_rect'
  family_of_core := Family.Bulk.of_core'
  inversion := Family.Bulk.inversion'
  shift_time hu h := hu.shift_time' h
  wall := Family.Bulk.wall'
  bulk_compress hu h := hu.compress' h
  deriv hu h := hu.deriv' h
  peel := Family.Bulk.peel'
  strip hu h := hu.strip' h
  face_inversion := Family.Face.inversion'
  face_shift_time hu h := hu.shift_time' h
  face_brim := Family.Face.brim'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.paletteTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
