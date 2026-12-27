module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Along

/-!
# Window coordinates

Identify a carrier window with the rectangle piece of the Laurent series.
The dimension argument is that the cut rectangular piece, of the same
mass by volume, injects into the window. This permits free use of support
geometry for all subobject calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSDSpec.Timepiece.Comb
open scoped Classical

open FM Filter BSD.P3.Radial
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {W : C}
  {G : Grid (End W)} {P : G.Pair} {V : WSys C} (c : Carrier P V)

/-- Exponent region of a window. -/
def Quad.box (R : Quad) : Zone Bool := rect R.lo R.hi

lemma proj_slab (P : G.Pair) (m i a b) :
    P.geo.proj m (slab (ax i) a b) = (P.track i).part (m i) a b := by
  rw [Geometry.proj, ← P.strip_eq, Grid.Frame.strip, LM.entry_diagonal, _root_.ite_eq_left rfl]

lemma proj_box (R : Quad) (P : G.Pair) (m) :
    P.geo.proj m R.box = R.patch P m := by
  have : R.box = slab (ax false) R.x.lo R.x.hi ⊓ slab (ax true) R.y.lo R.y.hi := by
    apply SetLike.ext; intro x; simp [Quad.box]
  rw [this, P.geo.proj_inf, proj_slab, proj_slab, Quad.patch]

namespace Carrier
variable {R S : Quad}

def cellsOf (P : G.Pair) (R : Quad) : Finset (Cell Bool) :=
  (finite_cells P.geo.pos (bdd_rect R.lo R.hi)).toFinset

@[simp] lemma mem_cellsOf (P : G.Pair) (m) : m ∈ cellsOf P R ↔ m ∈ cells P.geo.c R.box :=
  Set.Finite.mem_toFinset _

private theorem patch_zero {m} (h : m ∉ cellsOf P R) : R.patch P m = 0 := by
  rw [mem_cellsOf] at h
  have he : R.box ⊓ cell P.geo.c m = ⊥ :=
    bot_unique (fun x hx ↦ (h ⟨x, hx.1, hx.2⟩).elim)
  rw [← proj_box, ← P.geo.proj_local, he, P.geo.proj_bot]

/-- Restrict a Laurent series to a window. -/
def crop (R : Quad) : Series Bool W →ₗ[FM.R C] El (V.obj R) :=
  ∑ m ∈ cellsOf P R, ap (c.send R m) ∘ₗ Series.eval m

lemma crop_def (R : Quad) (u) : c.crop R u = ∑ m ∈ cellsOf P R, ap (c.send R m) (u m) := by
  simp [crop, LinearMap.sum_apply]

private theorem read_arr_crop (h : S ≤ R) (u m) :
    ap (c.read S m) (ap (V.arr h) (c.crop R u)) =
      ((P.geo.cut S.box).act ((P.geo.cut R.box).act u)) m := by
  rw [P.geo.act_cut, P.geo.act_cut, proj_box, proj_box, crop_def]
  simp only [map_sum, ← ap_comp, Category.assoc, c.eqn]
  rw [Finset.sum_eq_single m]
  · rw [_root_.ite_eq_left rfl]
  · intro i _ hi; simp [hi]
  · intro hm; simp [patch_zero hm]

theorem read_crop (R : Quad) (u m) :
    ap (c.read R m) (c.crop R u) = ((P.geo.cut R.box).act u) m := by
  simpa only [← LM.act_mul, P.geo.cut_idem, V.arr_id, ap_id]
    using c.read_arr_crop (le_refl R) u m

private theorem read_crop_of_mem
    {u} (hu : u ∈ LinearMap.range (P.geo.cut R.box).act) (m) :
    ap (c.read R m) (c.crop R u) = u m := by
  obtain ⟨_, rfl⟩ := hu
  rw [read_crop, ← LM.act_mul, P.geo.cut_idem]

private theorem enough_crop (R : Quad) (x : El (V.obj R)) :
    ∃ u ∈ LinearMap.range (P.geo.cut R.box).act, c.crop R u = x := by
  have rank : RankEq (P.geo.cut R.box).act (len (V.obj R)) := by
    have h : R.lo ≤ R.hi := fun i ↦ (R.ax i).le
    rw [c.exact.length, ← P.geo.density_eq P P.scale_track, mul_assoc]
    simpa [Quad.box, Seg.w, mul_comm] using P.geo.rank_rect_of_le h
  let f := (c.crop R).domRestrict (LinearMap.range (P.geo.cut R.box).act)
  have hi : Function.Injective f := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    change c.crop R u = c.crop R v at h
    ext m
    rw [← c.read_crop_of_mem hu, h, c.read_crop_of_mem hv]
  obtain ⟨u, hu⟩ := rank.nice.surjective (Nice.el _) f hi (by rw [rank.eq, mass_el]) x
  exact ⟨u, u.prop, hu⟩

/-- Extend by zero from a window. -/
def roll (R : Quad) : El (V.obj R) →ₗ[FM.R C] Series Bool W where
  toFun x :=
    { coeff := fun m ↦ ap (c.read R m) x
      orthant := by
        obtain ⟨u, hu, rfl⟩ := c.enough_crop R x
        simpa only [c.read_crop_of_mem hu] using u.orthant }
  map_add' x y := Series.ext (fun _ ↦ map_add ..)
  map_smul' t x := Series.ext (fun _ ↦ map_smul ..)

@[simp] lemma roll_apply (R : Quad) (x m) : c.roll R x m = ap (c.read R m) x := rfl

lemma roll_crop (R : Quad) (u) : c.roll R (c.crop R u) = (P.geo.cut R.box).act u :=
  Series.ext (c.read_crop R u)

@[simp] lemma crop_roll (R : Quad) (x) : c.crop R (c.roll R x) = x := by
  obtain ⟨u, hu, rfl⟩ := c.enough_crop R x
  exact congrArg _ (Series.ext (c.read_crop_of_mem hu))

lemma roll_injective (R : Quad) : Function.Injective (c.roll R) :=
  Function.LeftInverse.injective (c.crop_roll R)

lemma crop_surjective (R : Quad) : Function.Surjective (c.crop R) :=
  Function.RightInverse.surjective (c.crop_roll R)

lemma arr_eq (h : S ≤ R) (x) : ap (V.arr h) x = c.crop S (c.roll R x) := by
  obtain ⟨u, rfl⟩ := c.crop_surjective R x
  apply c.roll_injective
  rw [roll_crop, roll_crop]
  exact Series.ext (c.read_arr_crop h u)

lemma roll_arr (h : S ≤ R) (x) :
    c.roll S (ap (V.arr h) x) = (P.geo.cut S.box).act (c.roll R x) := by
  rw [c.arr_eq, roll_crop]

lemma roll_box (R : Quad) (x) : ∀ᶠ z in P.geo.supp (c.roll R x), z ∈ R.box := by
  rw [P.geo.zone, ← roll_crop c, crop_roll]

lemma crop_eq_zero {u} : c.crop R u = 0 ↔ ∀ᶠ z in P.geo.supp u, z ∉ R.box := by
  rw [← (c.roll_injective R).eq_iff, roll_crop, map_zero, P.geo.outside]

lemma send_read (R : Quad) (m n) :
    c.send R m ≫ c.read R n = if m = n then End.coeHom (R.patch P m) else 0 := by
  have := c.eqn (le_refl R) m n
  rw [V.arr_id, Category.id_comp] at this
  rw [this]
  split
  · subst n
    rw [← End.coeHom_mul, ← proj_box, ← P.geo.proj_inf, inf_idem]
  · rfl

lemma crop_single (R : Quad) (m x) : c.crop R (Series.single m x) = ap (c.send R m) x := by
  apply c.roll_injective
  ext n
  rw [roll_apply, read_crop, P.geo.act_cut, Series.single_apply, proj_box, roll_apply,
    ← ap_comp, send_read]
  by_cases h : m = n
  · subst n; rw [_root_.ite_eq_left rfl, _root_.ite_eq_left rfl]
  · rw [_root_.ite_eq_right h, _root_.ite_eq_right (Ne.symm h), map_zero, ap_zero]

lemma read_ext {X : C} {f g : X ⟶ V.obj R}
    (h : ∀ m, f ≫ c.read R m = g ≫ c.read R m) : f = g := by
  apply ap_ext
  intro x
  apply c.roll_injective
  ext m
  rw [roll_apply, roll_apply, ← ap_comp, h, ap_comp]

lemma send_ext {X : C} {f g : V.obj R ⟶ X}
    (h : ∀ m, c.send R m ≫ f = c.send R m ≫ g) : f = g := by
  apply ap_ext
  intro x
  obtain ⟨u, rfl⟩ := c.crop_surjective R x
  rw [crop_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [← ap_comp, h, ap_comp]

/-! ### Masks within a window -/

/-- Mask to a zone. -/
def shade (R : Quad) (s : Zone Bool) : V.obj R ⟶ V.obj R :=
  ofEl (c.crop R ∘ₗ (P.geo.cut s).act ∘ₗ c.roll R)

lemma roll_shade (R : Quad) (s : Zone Bool) (x) :
    c.roll R (ap (c.shade R s) x) = (P.geo.cut s).act (c.roll R x) := by
  simp only [shade, ap_ofEl, LinearMap.comp_apply, roll_crop]
  rw [← LM.act_mul, (P.geo.commute _ s).eq, LM.act_mul,
    P.geo.zone.mp (c.roll_box ..)]

lemma shade_read (R : Quad) (s : Zone Bool) (m) :
    c.shade R s ≫ c.read R m = c.read R m ≫ End.coeHom (P.geo.proj m s) := by
  apply ap_ext
  intro x
  rw [ap_comp, ap_comp, ← roll_apply, roll_shade, P.geo.act_cut, roll_apply]

lemma arr_shade (h : S ≤ R) (s : Zone Bool) :
    V.arr h ≫ c.shade S s = c.shade R s ≫ V.arr h := by
  apply ap_ext
  intro x
  apply c.roll_injective
  rw [ap_comp, ap_comp, roll_shade, roll_arr, roll_arr, roll_shade,
    ← LM.act_mul, (P.geo.commute ..).eq, LM.act_mul]

lemma mem_shade {s : Zone Bool} {x} : x ∈ imageSubobject (c.shade R s) ↔
    ∀ᶠ z in P.geo.supp (c.roll R x), z ∈ s := by
  rw [mem_imageSubobject]
  constructor
  · rintro ⟨x, rfl⟩
    rw [roll_shade]
    exact P.geo.supp_cut ..
  · intro h
    refine ⟨x, c.roll_injective R ?_⟩
    rw [roll_shade, P.geo.zone.mp h]

/-- Mask to an axis band. -/
def mask (R : Quad) (i : Bool) (a b : ℝ) : V.obj R ⟶ V.obj R :=
  c.shade R (slab (ax i) a b)

def band (R : Quad) (i : Bool) (a b : ℝ) : Subobject (V.obj R) :=
  imageSubobject (c.mask R i a b)

lemma mask_read (R : Quad) (i a b m) :
    c.mask R i a b ≫ c.read R m =
      c.read R m ≫ End.coeHom ((P.track i).part (m i) a b) := by
  rw [mask, shade_read, proj_slab]

end Carrier

/-- Exponent lower bounds on the two axes. -/
def Ortho (P : G.Pair) (a : Bool → ℝ) (u : Series Bool W) : Prop :=
  ∀ᶠ z in P.geo.supp u, a ≤ z

/-- Series supported in the band on axis `i`. -/
def InStrip (P : G.Pair) (i : Bool) (a b : ℝ) (u : Series Bool W) : Prop :=
  ∀ᶠ z in P.geo.supp u, z i ∈ Set.Ico a b

variable {R S : Quad} {i : Bool} {a b : ℝ} {u v : Series Bool W}

lemma strip_exp : InStrip P i a b u ↔ ∀ᶠ z in P.geo.supp u, z ∈ slab (ax i) a b := by
  simp [InStrip]

lemma inStrip_iff : InStrip P i a b u ↔ (P.strip i a b).act u = u := by
  rw [strip_exp, P.geo.zone, P.strip_eq]

lemma inStrip_strip (P : G.Pair) (i a b u) : InStrip P i a b ((P.strip i a b).act u) := by
  rw [strip_exp, P.strip_eq]
  exact P.geo.supp_cut ..

namespace Carrier

lemma mem_band {x} : x ∈ c.band R i a b ↔ InStrip P i a b (c.roll R x) := by
  unfold band mask
  rw [mem_shade, strip_exp]

lemma roll_strip (R : Quad) (i x) : InStrip P i (R.lo i) (R.hi i) (c.roll R x) :=
  (c.roll_box R x).mono fun _ h ↦ mem_rect.mp h i

lemma roll_ortho (R : Quad) (x) : Ortho P R.lo (c.roll R x) :=
  (c.roll_box R x).mono fun _ h i ↦ (mem_rect.mp h i).1

lemma crop_mem_band (R : Quad) (h : InStrip P i a b u) : c.crop R u ∈ c.band R i a b := by
  rw [mem_band, roll_crop]
  exact h.filter_mono (P.geo.supp_cut_le _ _)

lemma crop_cut_outside (R : Quad) (u) :
    ∀ᶠ z in P.geo.supp (u - c.roll R (c.crop R u)), z ∉ R.box := by
  rw [← c.crop_eq_zero, map_sub, crop_roll, sub_self]

lemma supp_crop_cut_le (R : Quad) (u) :
    P.geo.supp (u - c.roll R (c.crop R u)) ≤ P.geo.supp u := by
  simpa [roll_crop, P.geo.cut_compl] using P.geo.supp_cut_le R.boxᶜ u

lemma arr_crop (h : S ≤ R) (hu : Ortho P R.lo u) :
    ap (V.arr h) (c.crop R u) = c.crop S u := by
  rw [c.arr_eq, eq_comm, ← sub_eq_zero, ← map_sub, c.crop_eq_zero]
  filter_upwards [c.crop_cut_outside R u, hu.filter_mono (c.supp_crop_cut_le R u)] with z hout hz
  intro hin
  exact hout (mem_rect.mpr fun i ↦ ⟨hz i, ((mem_rect.mp hin) i).2.trans_le
    ((Quad.le_iff_corners.mp h).2 i)⟩)

end Carrier

lemma InStrip.add (hu : InStrip P i a b u) (hv : InStrip P i a b v) :
    InStrip P i a b (u + v) := P.geo.ev_add hu hv

lemma InStrip.sub (hu : InStrip P i a b u) (hv : InStrip P i a b v) :
    InStrip P i a b (u - v) := P.geo.ev_sub hu hv

lemma InStrip.smul (hu : InStrip P i a b u) (z : FM.R C) :
    InStrip P i a b (z • u) := P.geo.ev_smul z hu

lemma Ortho.mono {f g : Bool → ℝ} (h : Ortho P f u) (le : g ≤ f) :
    Ortho P g u := Filter.Eventually.mono h fun _ hx ↦ le.trans hx

lemma Ortho.sub {f} (hu : Ortho P f u) (hv : Ortho P f v) :
    Ortho P f (u - v) := P.geo.ev_sub hu hv

lemma exists_ortho (P : G.Pair) (u) : ∃ f, Ortho P f u := P.geo.lower u

lemma eventually_ortho (P : G.Pair) (u) : ∀ᶠ R in Quad.huge, Ortho P R.lo u := by
  obtain ⟨f, h⟩ := exists_ortho P u
  exact (Quad.eventually_lo_le f).mono fun _ hR ↦ h.mono hR

lemma total_pair (z : Bool → ℝ) (i : Bool) : total z = z i + z (!i) := by
  cases i <;> simp [total_apply, add_comm]

lemma InStrip.other {t} (hu : InStrip P i a b u) (hd : P.geo.Depth u t) (f : Bool → ℝ)
    (hs : f i ≤ a) (hb : f (!i) ≤ t - b) : Ortho P f u := by
  unfold Ortho
  filter_upwards [hu, hd] with z hz hd
  intro j
  rcases show j = i ∨ j = !i by cases j <;> cases i <;> simp with h | h
  · rw [h]; exact hs.trans hz.1
  rw [h]
  rw [total_pair z i] at hd
  linarith [hz.2]

lemma depth_of_zero_crop {t} (ht : R.Tria t) (hu : Ortho P R.lo u) (hc : c.crop R u = 0) :
    P.geo.Depth u t := by
  unfold Geometry.Depth
  filter_upwards [hu, c.crop_eq_zero.mp hc] with z hz hout
  by_contra! h
  apply hout
  refine mem_rect.mpr fun i ↦ ⟨hz i, ?_⟩
  rw [total_pair z i] at h
  linarith [hz (!i), ht i]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
