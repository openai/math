module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Cert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Goods
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Depth

/-!
# Triangle tests

Define membership modulo a depth in the Laurent extension by tests on
sufficiently large finite windows. The key point is that any window with
low enough starts and extending through the triangle of interest suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSDSpec.Timepiece.Comb
open scoped Classical

open FM Filter BSD.P3.Radial
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {W : C}
  {G : Grid (End W)} {P : G.Pair} {V : WSys C} (c : Carrier P V)

namespace Carrier

/-- Regularity certificate for building a slot of width `r`. -/
abbrev Regular (_c : Carrier P V) (I : V.Ink) (r : ℝ) : Prop :=
  V.Strong (density len P) I r

variable {R S : Quad} {I : V.Ink} {i : Bool} {a b r s t : ℝ} {u v : Series Bool W}

/-! ### The finite radial cut in coordinates -/

lemma F_eq (R : Quad) (t : ℝ) :
    V.F R t = imageSubobject (c.shade R (high total t)) := by
  apply le_antisymm
  · refine WSys.F_le fun S h lt ↦ FM.le_iff.mpr fun {x} hx ↦ ?_
    obtain ⟨x, rfl⟩ := (mem_imageSubobject ..).mp hx
    rw [mem_shade, roll_arr]
    refine Eventually.filter_mono (P.geo.supp_cut_le ..) ?_
    filter_upwards [c.roll_ortho S x] with z hz
    rw [mem_high, total_pair z false]
    exact lt.le.trans (add_le_add (hz false) (hz true))
  · rw [c.exact.F_eq]
    refine le_iInf fun S ↦ le_iInf fun h ↦ le_iInf fun le ↦ FM.le_iff.mpr fun {x} hx ↦ ?_
    rw [mem_shade] at hx
    rw [mem_kernelSubobject, c.arr_eq, crop_eq_zero]
    filter_upwards [hx] with z hz
    rw [mem_high, total_pair z false] at hz
    intro hin
    have := mem_rect.mp hin
    exact (add_lt_add (this false).2 (this true).2).not_ge (le.trans hz)

lemma mem_F {x} : x ∈ V.F R t ↔ P.geo.Depth (c.roll R x) t := by
  rw [c.F_eq, mem_shade]
  rfl

lemma crop_mem_F (R : Quad) (h : P.geo.Depth u t) : c.crop R u ∈ V.F R t := by
  rw [c.mem_F, roll_crop]
  exact h.filter_mono (P.geo.supp_cut_le ..)

lemma crop_mem_F_iff (ht : R.Tria t) (hu : Ortho P R.lo u) :
    c.crop R u ∈ V.F R t ↔ P.geo.Depth u t := by
  refine ⟨fun hx ↦ ?_, c.crop_mem_F _⟩
  have hv := hu.sub (c.roll_ortho R (c.crop R u))
  have hd := depth_of_zero_crop c ht hv (by rw [map_sub, crop_roll, sub_self])
  simpa using hd.add (c.mem_F.mp hx)

/-! ### Band complement -/

lemma arr_mem_band (h : S ≤ R) {x} (hx : x ∈ c.band R i a b) :
    ap (V.arr h) x ∈ c.band S i a b := by
  rw [c.arr_eq]
  exact c.crop_mem_band S (c.mem_band.mp hx)

/-- If an earlier rectangle is just a band inside the current, projection
to it is bijective from this band. -/
private lemma band_compl (h : S ≤ R)
    (hs : ∀ z, z ∈ S.box ↔ z ∈ R.box ∧ z i ∈ Set.Ico a b) :
    IsCompl (c.band R i a b) (kernelSubobject (V.arr h)) := by
  have le : S.box ≤ R.box := fun z hz ↦ ((hs z).mp hz).1
  constructor
  · rw [disjoint_iff, ← le_bot_iff, FM.le_iff]
    intro x hx
    rw [mem_inf, mem_kernelSubobject, mem_band] at hx
    have hin : ∀ᶠ z in P.geo.supp (c.roll R x), z ∈ S.box := by
      filter_upwards [c.roll_box R x, hx.1] with z hz hz' using (hs z).mpr ⟨hz, hz'⟩
    rw [FM.mem_bot]
    apply c.roll_injective
    rw [← P.geo.zone.mp hin, ← c.roll_arr h, hx.2, map_zero, map_zero]
  · rw [codisjoint_iff, ← top_le_iff, FM.le_iff]
    intro x _
    let y := ap (V.arr h) x
    let w := c.crop R (c.roll S y)
    refine mem_sup.mpr ⟨w, c.crop_mem_band _ ?_, x - w, ?_, by abel⟩
    · exact (c.roll_box S y).mono fun z hz ↦ ((hs z).mp hz).2
    · rw [mem_kernelSubobject, map_sub, sub_eq_zero]
      have hin := (c.roll_box S y).mono (q := (· ∈ R.box)) (fun _ hz ↦ le hz)
      change y = ap _ (c.crop R _)
      rw [c.arr_eq h, roll_crop, P.geo.zone.mp hin, crop_roll]

lemma push_band_le (h : S ≤ R) (i a b) :
    (c.band R i a b).push (V.arr h) ≤ c.band S i a b :=
  FM.le_iff.mpr fun hx ↦ by
    obtain ⟨x, hx', rfl⟩ := (mem_push ..).mp hx
    exact c.arr_mem_band h hx'

variable {Y Z : Seg}

private lemma shelf_y (h : Z.Pre Y) : V.Shelf Y Z
    (fun X ↦ c.band ⟨X, Y⟩ true Z.lo Z.hi) where
  pre := h
  compl X := c.band_compl _ fun z ↦ by
    simp only [Quad.box, mem_rect, Bool.forall_bool, Quad.lo_false, Quad.hi_false,
      Quad.lo_true, Quad.hi_true]
    constructor
    · rintro ⟨hx, hz⟩
      exact ⟨⟨hx, h.1 ▸ hz.1, hz.2.trans_le h.2⟩, hz⟩
    · exact fun p ↦ ⟨p.1.1, p.2⟩
  push_le k := c.push_band_le (Quad.leX _ k) ..

private lemma shelf_x (h : Z.Pre Y) : V.swap.Shelf Y Z
    (fun X ↦ c.band ⟨Y, X⟩ false Z.lo Z.hi) where
  pre := h
  compl X := c.band_compl (Quad.preX X h).le fun z ↦ by
    simp only [Quad.box, mem_rect, Bool.forall_bool, Quad.lo_false, Quad.hi_false,
      Quad.lo_true, Quad.hi_true]
    constructor
    · rintro ⟨hz, hx⟩
      exact ⟨⟨⟨h.1 ▸ hz.1, hz.2.trans_le h.2⟩, hx⟩, hz⟩
    · exact fun p ↦ ⟨p.2, p.1.2⟩
  push_le k := c.push_band_le (Quad.leY _ k) ..

private lemma band_low (hi : c.Regular I r) (hl : R.Long i r) :
    IsCompl (c.band R i (R.lo i) (R.lo i + r)) (I R) ∧
    ∀ t, c.band R i (R.lo i) (R.lo i + r) ⊓ (I R ⊔ V.F R t) =
      c.band R i (R.lo i) (R.lo i + r) ⊓ V.F R t := by
  let Z : Seg := ⟨R.lo i, R.lo i + r, le_add_of_nonneg_right hi.nonneg⟩
  have p : Z.Pre (R.ax i) :=
    ⟨rfl, by
      change (R.ax i).lo + r ≤ (R.ax i).hi
      change _ < (R.ax i).hi - (R.ax i).lo at hl
      linarith [(R.ax (!i)).w_nonneg]⟩
  have w : Z.w = r := by simp [Z, Seg.w]
  cases i
  · refine ⟨hi.swapDeep.shelf c.exact.swap (c.shelf_x p) w (X := R.y) hl, fun t ↦ ?_⟩
    have := hi.swapDeep.shelf_inf c.exact.swap (c.shelf_x p) w (X := R.y) hl t
    rw [WSys.swap_F] at this
    exact this
  · exact ⟨hi.shelf c.exact (c.shelf_y p) w (X := R.x) hl,
      hi.shelf_inf c.exact (c.shelf_y p) w (X := R.x) hl⟩

theorem isCompl (hi : c.Regular I r) (hl : R.Long i r) :
    IsCompl (c.band R i (R.lo i) (R.lo i + r)) (I R) :=
  (c.band_low hi hl).1

private lemma band_rep (hi : c.Regular I r) (hl : R.Long i r) (u) :
    ∃ v, InStrip P i (R.lo i) (R.lo i + r) v ∧ Ortho P R.lo v ∧
      c.crop R (u - v) ∈ I R := by
  have h : c.crop R u ∈ c.band R i (R.lo i) (R.lo i + r) ⊔ I R := by
    rw [(c.isCompl hi hl).sup_eq_top]
    exact FM.mem_top _
  obtain ⟨x, hx, y, hy, he⟩ := mem_sup.mp h
  refine ⟨c.roll R x, c.mem_band.mp hx, c.roll_ortho .., ?_⟩
  rwa [map_sub, crop_roll, ← he, add_sub_cancel_left]

lemma crop_mem_down (hi : c.Regular I r) (h : S ≤ R) (hu : Ortho P R.lo u)
    (hx : c.crop R u ∈ I R) : c.crop S u ∈ I S :=
  FM.mem_of_le (hi.push_le h) ((mem_push ..).mpr ⟨_, hx, c.arr_crop h hu⟩)

/-! ### The triangle test -/

private lemma test_extend (hi : c.Regular I r) (ha : R.lo = S.lo) (hb : S.hi ≤ R.hi)
    (ht : S.Tria t) (hu : Ortho P S.lo u) (hx : c.crop S u ∈ I S ⊔ V.F S t) :
    c.crop R u ∈ I R ⊔ V.F R t := by
  have hp := Quad.pre_of_corners ha.symm hb
  rw [← hi.pre hp, ← c.exact.pre_F hp, ← Subobject.push_sup, mem_push] at hx
  obtain ⟨x, hx, e⟩ := hx
  -- difference from `x` disappears in the triangle
  have hor : Ortho P S.lo (c.roll R x) := ha ▸ c.roll_ortho ..
  rw [c.arr_eq] at e
  have hd := depth_of_zero_crop c ht (hu.sub hor) (by rw [map_sub, e, sub_self])
  have hm := c.crop_mem_F R hd
  rw [map_sub, crop_roll] at hm
  simpa using (I R ⊔ V.F R t).add_mem (FM.mem_of_le le_sup_right hm) hx

private lemma test_strip (hi : c.Regular I r) (ht : R.Tria t) (hu : Ortho P R.lo u)
    (hs : InStrip P i (R.lo i) (R.lo i + r) u)
    (hx : c.crop R u ∈ I R ⊔ V.F R t) : P.geo.Depth u t := by
  -- can test on a long window
  obtain ⟨S, ha, hb, ht', hl⟩ := Quad.exists_long R.lo R.hi t i r
  have h := mem_inf.mpr ⟨c.crop_mem_band S hs, c.test_extend hi ha hb ht hu hx⟩
  rw [← ha, (c.band_low hi hl).2, mem_inf] at h
  exact (c.crop_mem_F_iff ht' (ha.symm ▸ hu)).mp h.2

private lemma test_slide (hi : c.Regular I r) (ht : R.Tria t) (hu : Ortho P R.lo u)
    (hs : Ortho P S.lo u) (he : R.lo i = S.lo i)
    (hx : c.crop R u ∈ I R ⊔ V.F R t) : c.crop S u ∈ I S ⊔ V.F S t := by
  obtain ⟨T, ha, hb, -, hl⟩ := Quad.exists_long (R.lo ⊔ S.lo) (R.hi ⊔ S.hi) t i r
  rw [sup_le_iff] at hb
  have rt : R ≤ T := Quad.le_iff_corners.mpr ⟨ha.symm ▸ le_sup_left, hb.1⟩
  have st : S ≤ T := Quad.le_iff_corners.mpr ⟨ha.symm ▸ le_sup_right, hb.2⟩
  have oti : T.lo i = R.lo i := by simp [ha, he]
  have otu : Ortho P T.lo u :=
    ha.symm ▸ ((show ∀ᶠ z in P.geo.supp u, R.lo ≤ z from hu).and hs).mono
      fun _ h ↦ sup_le h.1 h.2
  obtain ⟨v, strip, ov, hm⟩ := c.band_rep hi hl u
  have mr := c.crop_mem_down hi rt (otu.sub ov) hm
  have ms := c.crop_mem_down hi st (otu.sub ov) hm
  rw [oti] at strip
  have hd : P.geo.Depth v t := by
    apply c.test_strip hi ht (ov.mono (Quad.le_iff_corners.mp rt).1) strip
    rw [map_sub] at mr
    simpa using (I R ⊔ V.F R t).sub_mem hx (FM.mem_of_le le_sup_left mr)
  simpa using (I S ⊔ V.F S t).add_mem (FM.mem_of_le le_sup_left ms)
    (FM.mem_of_le le_sup_right (c.crop_mem_F S hd))

private lemma test_move (hi : c.Regular I r) (ht : R.Tria t) (hu : Ortho P R.lo u)
    (hs : Ortho P S.lo u) (hx : c.crop R u ∈ I R ⊔ V.F R t) :
    c.crop S u ∈ I S ⊔ V.F S t := by
  let f : Bool → ℝ := fun j ↦ if j then R.lo j else S.lo j
  obtain ⟨T, ha, -, tr⟩ := Quad.exists_tria f f t
  have ot : Ortho P T.lo u := by
    rw [ha, Ortho]
    filter_upwards [hu, hs] with z h k
    intro j
    dsimp [f]
    split
    · exact h j
    · exact k j
  apply c.test_slide (i := false) hi tr ot hs (congrFun ha false)
  exact c.test_slide (i := true) hi ht hu ot (congrFun ha true).symm hx

/-- Membership modulo depth `t` in the Laurent extension of the ideal `I`. -/
def near (I : V.Ink) (t : ℝ) : Submodule (FM.R C) (Series Bool W) where
  carrier := {u | ∀ᶠ R in Quad.huge, c.crop R u ∈ I R ⊔ V.F R t}
  zero_mem' := by
    rw [_root_.Set.mem_ofPred]
    exact Eventually.of_forall fun R ↦ by rw [map_zero]; exact Subobject.zero_mem _
  add_mem' := by
    simp only [_root_.Set.mem_ofPred]
    intro u v hu hv
    refine (hu.and hv).mono fun R h ↦ ?_
    rw [map_add]
    exact Subobject.add_mem _ h.1 h.2
  smul_mem' := by
    simp only [_root_.Set.mem_ofPred]
    intro z u hu
    refine hu.mono fun R h ↦ ?_
    rw [map_smul]; exact Subobject.smul_mem _ _ h

lemma near_def : u ∈ c.near I t ↔ ∀ᶠ R in Quad.huge, c.crop R u ∈ I R ⊔ V.F R t := .rfl

lemma near_le {J : V.Ink} (h : I ≤ J) (t : ℝ) : c.near I t ≤ c.near J t := by
  intro u hu
  rw [near_def] at hu ⊢
  exact hu.mono fun R ↦ FM.mem_of_le (sup_le_sup_right (h R) _)

lemma near_anti (I : V.Ink) : Antitone (c.near I) := by
  intro s t le u hu
  rw [near_def] at hu ⊢
  exact hu.mono fun R ↦ FM.mem_of_le (sup_le_sup_left (V.F_anti R le) _)

lemma near_of_depth (I : V.Ink) (h : P.geo.Depth u t) : u ∈ c.near I t := by
  rw [near_def]
  exact Eventually.of_forall fun R ↦ FM.mem_of_le le_sup_right (c.crop_mem_F R h)

lemma test_of_near (hi : c.Regular I r) (hu : Ortho P R.lo u) (hn : u ∈ c.near I t) :
    c.crop R u ∈ I R ⊔ V.F R t := by
  obtain ⟨S, hx, ht, hs⟩ := ((c.near_def.mp hn).and
    ((Quad.eventually_tria t).and (eventually_ortho P u))).exists
  exact c.test_move hi ht hs hu hx

lemma near_iff (hi : c.Regular I r) (ht : R.Tria t) (hu : Ortho P R.lo u) :
    u ∈ c.near I t ↔ c.crop R u ∈ I R ⊔ V.F R t := by
  refine ⟨c.test_of_near hi hu, fun hx ↦ c.near_def.mpr ?_⟩
  exact (eventually_ortho P u).mono fun _ hs ↦ c.test_move hi ht hu hs hx

/-- The actual ideal, intersecting the tests over all depths. -/
def kernel (I : V.Ink) : Submodule (FM.R C) (Series Bool W) := ⨅ t, c.near I t

lemma kernel_def : u ∈ c.kernel I ↔ ∀ t, u ∈ c.near I t := Submodule.mem_iInf _

lemma kernel_le {J : V.Ink} (h : I ≤ J) : c.kernel I ≤ c.kernel J :=
  iInf_mono (c.near_le h)

lemma kernel_iff (hi : c.Regular I r) :
    u ∈ c.kernel I ↔ ∀ R : Quad, Ortho P R.lo u → c.crop R u ∈ I R := by
  rw [kernel_def]
  constructor
  · intro hn R hu
    let t := R.x.hi + R.y.hi
    have hx := c.test_of_near hi hu (hn t)
    have e : V.F R t ≤ kernelSubobject (V.arr (le_refl R)) := by
      rw [c.exact.F_eq]
      exact iInf_le_of_le R (iInf_le_of_le (.refl R) (iInf_le_of_le le_rfl le_rfl))
    rw [WSys.arr_id] at e
    have : V.F R t ≤ ⊥ := e.trans (FM.le_iff.mpr (by simp))
    rwa [le_bot_iff.mp this, sup_bot_eq] at hx
  · intro h t
    exact c.near_def.mpr ((eventually_ortho P u).mono fun R hu ↦ FM.mem_of_le le_sup_left (h R hu))

lemma depth_of_near (hi : c.Regular I r) (hs : InStrip P i a (a + r) u)
    (hn : u ∈ c.near I t) : P.geo.Depth u t := by
  obtain ⟨f, hf⟩ := exists_ortho P u
  obtain ⟨R, ha, -, ht⟩ := Quad.exists_tria (Function.update f i a) f t
  have hu : Ortho P R.lo u := by
    rw [ha, Ortho]
    filter_upwards [hs, hf] with z hz hz'
    intro j
    by_cases e : j = i
    · subst j; rw [Function.update_self]; exact hz.1
    · rw [Function.update_of_ne e]; exact hz' j
  exact c.test_strip (i := i) hi ht hu (by rw [ha, Function.update_self]; exact hs)
    (c.test_of_near hi hu hn)

lemma zero_of_kernel (hi : c.Regular I r) (hs : InStrip P i a (a + r) u)
    (hn : u ∈ c.kernel I) : u = 0 :=
  P.geo.zero_of_depth fun t ↦ c.depth_of_near hi hs (c.kernel_def.mp hn t)

lemma local_rep (hi : c.Regular I r) (i t) {f} (hu : Ortho P f u) :
    ∃ v, Ortho P f v ∧ InStrip P i (f i) (f i + r) v ∧ u - v ∈ c.near I t := by
  obtain ⟨R, rfl, -, ht, hl⟩ := Quad.exists_long f f t i r
  obtain ⟨v, hs, ov, hm⟩ := c.band_rep hi hl u
  exact ⟨v, ov, hs, (c.near_iff hi ht (hu.sub ov)).mpr (FM.mem_of_le le_sup_left hm)⟩

/-- Every class is representable in a band at an arbitrary start. -/
lemma near_rep (hi : c.Regular I r) (i a t u) :
    ∃ v, InStrip P i a (a + r) v ∧ u - v ∈ c.near I t := by
  -- first represent it in a band very far back on the other axis
  obtain ⟨f, hf⟩ := exists_ortho P u
  obtain ⟨s, hst, hs⟩ : ∃ s ≤ t, P.geo.Depth u s := by
    obtain ⟨s, hs⟩ := P.geo.exists_depth u
    exact ⟨_, min_le_left t s, hs.mono (min_le_right ..)⟩
  let g j := min (f j) (s - a - r)
  obtain ⟨w, -, hw, hm⟩ := c.local_rep hi (!i) t
    (hf.mono (f := f) (g := g) (fun _ ↦ min_le_left ..))
  have hd := c.depth_of_near (t := s) hi hw (by
    simpa using (c.near I s).sub_mem (c.near_of_depth I hs) (c.near_anti I hst hm))
  have hor : Ortho P (Function.update g i a) w :=
    hw.other hd _ (by simp) (by
      rw [Bool.not_not, Function.update_self]
      have : g (!i) ≤ s - a - r := min_le_right ..
      linarith)
  obtain ⟨v, -, hv, hm'⟩ := c.local_rep hi i t hor
  rw [Function.update_self] at hv
  exact ⟨v, hv, by simpa using (c.near I t).add_mem hm hm'⟩

end Carrier

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
