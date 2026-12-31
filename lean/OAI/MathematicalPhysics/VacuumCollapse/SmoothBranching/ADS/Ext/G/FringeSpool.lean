module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Patch

/-!
# Conormal rates and radial primitives

On a radial aperture we have the mesh `Mesh.cord r f S` of
tangential rate r with radial loss capped by the rate f. We put
`w = mon f`. Depth is measured by `|z| + w`. Within a hood we
require a positive-price gain over rate r in the coordinates and
also a positive-price gain *relative to the depth* for the
variation of z. Thus a radial loss becomes allowable below
`mon r` from the wall. On the last few widths w, the cost for a
normal derivative has reached f.

For any well-formed such aperture (`Belt`), radial integration acts
on profiles; it even gains the small width in a collar. This allows
elementary Cauchy solvers (when lower-order terms are perturbative)
and retarded transport in ruling coordinates.

There is also API for the particular apertures `Ice`, `Yard` and
`Sea` of `Patch`. The geometric facts at this cut are collected
in `SpoolTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set
open AxK
open scoped FastAdd

namespace FastOrder

-- Optional instance shortcuts for K inequalities (together with FastAdd).

variable [Zoom]
@[reducible] scoped instance (priority := 1001) : PartialOrder K := by infer_instance
scoped instance (priority := 1001) : AddLeftMono K := by infer_instance
scoped instance (priority := 1001) : AddRightMono K := by infer_instance
scoped instance (priority := 1001) : AddLeftStrictMono K := by infer_instance
scoped instance (priority := 1001) : AddRightStrictMono K := by infer_instance
scoped instance (priority := 1001) : PosMulMono K := by infer_instance
scoped instance (priority := 1001) : MulPosMono K := by infer_instance
scoped instance (priority := 1001) : PosMulStrictMono K := by infer_instance
scoped instance (priority := 1001) : MulPosStrictMono K := by infer_instance
end FastOrder

open scoped FastOrder

section
variable [Zoom]

def cordDepth (f : ℝ) (x : KV 4) : K := |z x| + mon f

/-- A radial aperture for the conormal rate machinery. For the
`lower` condition: we stay on one side of the wall except within
a few width units, so that integrals from an anchor can maintain
conormal control (`Belt.map_sweep`): there can't be a crossing where
depth drops by cancellation. -/
structure Belt (r f : ℝ) (S : Set (KV 4)) : Prop where
  rate : r ∈ Icc 0 f
  cozy : (Mesh.cord r f S).Cozy
  exact_srad {x} : x ∈ S → ExactPrice 0 (srad x)
  lower {x} : x ∈ S → -(10 * mon f) ≤ z x
  fill {x y t} : x ∈ S → y ∈ S → t ∈ uIcc (z x) (z y) → setZ t x ∈ S

def mixZ (c t b : K) : K := c + t * (b-c)

/-- Sweep from anchor z=c to x; the radial integration path. -/
def sweep (c t : K) (x : KV 4) : KV 4 :=
  setZ (mixZ c t (z x)) x

/-- Primitive for the derivative along -dr (direction of increasing z).
Initial value zero at z=c. -/
def draw {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (c : K) (g : KV 4 → B) (x : KV 4) : B :=
  ∫ᶻ t in c..z x, g (setZ t x)

/-- A support region closed away from an anchor: if a point along
the sweep can belong to it then so can the endpoint. -/
def DrawSupport {A : Type} (P : Pad A) (S : Set (KV 4)) (c : K) (T : Set (A × KV 4)) : Prop :=
  ∀ ⦃a x⦄, a ∈ P.s → x ∈ S → ∀ ⦃t⦄, t ∈ uIcc c (z x) →
    (a, setZ t x) ∈ T → (a,x) ∈ T

end

/-- Radial geometry of apertures. -/
class SpoolTheory : Prop where
  z_price_sub : ∀ [Zoom] {p : ℝ} {x y : KV 4}, Price p (y-x) → Price p (z y - z x)

  srad_pos_of_exact : ∀ [Zoom] {x : KV 4}, ExactPrice 0 (srad x) → 0 < srad x
  z_setZ : ∀ [Zoom] {x t}, 0 < srad x → t < K.pi/2 → z (setZ t x) = t
  dr_setZ : ∀ [Zoom] {x t}, 0 < srad x → t < K.pi/2 → dr (setZ t x) = dr x

  cozy_cord : ∀ [Zoom] {r f}, r ≤ f → (Mesh.cord r f univ).Cozy
  sat_yard : ∀ [Zoom] {r f S}, (Mesh.cord r f S).Sat (YardAt f)
  sat_foam : ∀ [Zoom] {r h S}, Price 0 h → (Mesh.wall r S).Sat (Foam h)

  anchor_yard : ∀ [Zoom] {f : ℝ}, 0 < f → ∀ {a}, |a| ≤ 8 → a * mon f ∈ z '' YardAt f
  belt_yard : ∀ [Zoom] {r f}, 0 < f → r ∈ Icc 0 f → Belt r f (YardAt f)

  sat_ice : ∀ [Zoom] {b : Ticks K}, b.Good → b.Frugal 0 → ∀ {r}, r ∈ Icc 0 wallFee →
    ∀ {e}, e ∈ Icc (-1) 1 → ∀ {S}, (Mesh.wall r S).Sat (b.Ice e)
  sat_sea_in_ice : ∀ [Zoom] {b : Ticks K}, b.Good → b.Frugal 0 → ∀ {r}, r ∈ Icc 0 wallFee →
    ∀ {e}, e ∈ Icc (-1) 1 → (Mesh.wall r (b.Ice e)).Sat (b.Sea e)

  belt_ice : ∀ [Zoom] {b : Ticks K}, b.Good → b.Frugal 0 → ∀ {r}, r ∈ Icc 0 wallFee →
    ∀ {e}, e ∈ Icc (-1) 1 → Belt r wallFee (b.Ice e)
  belt_sea : ∀ [Zoom] {b : Ticks K}, b.Good → b.Frugal 0 → ∀ {r}, r ∈ Icc 0 wallFee →
    ∀ {e}, e ∈ Icc (-1) 1 → Belt r wallFee (b.Sea e)

  ice_disc_dom : ∀ [Zoom] {b : Ticks K}, b.Good → b.Frugal 0 → ∀ {e}, e ∈ Icc (-1) 1 →
    ∀ {x}, x ∈ b.Ice e → ∀ {d}, d ≤ 1 → disc 0 x ⊆ b.Dom d

  fringe_srad : ∀ [Zoom], Fringe (Mesh.disc 0 {x | ExactPrice 0 (srad x)}).pad 0 srad
  fringe_dr : ∀ [Zoom], Fringe (Mesh.disc 0 {x | ExactPrice 0 (srad x)}).pad 0 dr

  omega_lower : ∀ [Zoom] {x}, 0 ≤ z x → z x / 2 ≤ omega x
  locked_z_sea : ∀ [Zoom] {b : Ticks K} {e r},
    (Mesh.wall r (b.Sea e)).pad.Locked wallFee z
  locked_omega_sea : ∀ [Zoom] {b : Ticks K} {e r},
    (Mesh.wall r (b.Sea e)).pad.Locked wallFee omega

  price_difZ_tangent : ∀ [Zoom] {r f S} (_ : Belt r f S)
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {g : KV 4 → B} {p q : ℝ} {x v},
    x ∈ S → Hol g ((Mesh.cord r f S).hood x) →
    (∀ y ∈ (Mesh.cord r f S).hood x, Price p (g y)) → Price q v →
    Price (p+q-r) (difZ g x (tangent x v))

  map_sweep : ∀ [Zoom] {r f S} (_ : Belt r f S) {c}, c ∈ z '' S →
    let M := Mesh.cord r f S
    (M.pad.prod (.loose (Icc 0 1))).Map M.pad (fun xt => sweep c xt.2 xt.1)

export SpoolTheory (z_price_sub srad_pos_of_exact z_setZ dr_setZ cozy_cord sat_yard sat_foam
  anchor_yard belt_yard sat_ice sat_sea_in_ice belt_ice belt_sea ice_disc_dom
  fringe_srad fringe_dr omega_lower locked_z_sea locked_omega_sea)
namespace Belt
export SpoolTheory (price_difZ_tangent map_sweep)
end Belt

/-! ## Depth and hood membership -/

variable [Zoom]
variable {f p q r : ℝ} {S : Set (KV 4)} {x y : KV 4}

theorem cordDepth_pos (f) (x) : 0 < cordDepth f x :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (mon_pos _)

theorem low_cordDepth (f) (x) : Low f (cordDepth f x) :=
  (ExactPrice.mon f).low.of_abs_le (by
    rw [abs_of_pos (mon_pos f), abs_of_pos (cordDepth_pos ..)]
    exact le_add_of_nonneg_left (abs_nonneg _))

theorem price_cordDepth : Price p (cordDepth f x) ↔ Price p (z x) ∧ p ≤ f := by
  have h : |z x| ≤ |cordDepth f x| := by
    rw [abs_of_pos (cordDepth_pos ..)]
    exact le_add_of_nonneg_right (mon_pos _).le
  exact ⟨fun a => ⟨a.of_abs_le h,a.le (low_cordDepth _ _)⟩,
    fun a => a.1.abs.add ((Price.mon _).mono a.2)⟩

theorem exists_exact_cordDepth (f) (x) : ∃ p, ExactPrice p (cordDepth f x) :=
  exists_exact (cordDepth_pos ..).ne'

theorem cord_high (h : y ∈ (Mesh.cord r f S).hood x)
    (a : Price p (cordDepth f x)) : High p (z y - z x) := by
  have j : High 0 ((z y - z x) / cordDepth f x) := h.2
  simpa only [zero_add, div_mul_cancel₀ _ (cordDepth_pos ..).ne'] using j.mul_price a

theorem cord_mem (a : Low p (cordDepth f x)) (g : High r (y-x)) (h : High p (z y - z x)) :
    y ∈ (Mesh.cord r f S).hood x :=
  ⟨g,(h.div a).mono (sub_self _).ge⟩

theorem cord_mem_iff (a : ExactPrice p (cordDepth f x)) :
    y ∈ (Mesh.cord r f S).hood x ↔ High r (y-x) ∧ High p (z y - z x) :=
  ⟨fun h => ⟨h.1,cord_high h a.price⟩,fun h => cord_mem a.low h.1 h.2⟩

theorem cord_exact (h : y ∈ (Mesh.cord r f S).hood x)
    (a : ExactPrice p (cordDepth f x)) : ExactPrice p (cordDepth f y) := by
  have d := (cord_high h a.price).of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)
  have d' : High p (cordDepth f y - cordDepth f x) := by
    unfold cordDepth
    rw [add_sub_add_right_eq_sub]
    exact d
  simpa only [add_sub_cancel] using a.add d'

theorem Mesh.cord_le_disc : cord r f S ≤ disc r S :=
  ⟨.rfl, fun _ _ _ h => h.1⟩

theorem Mesh.cord_mono {f' r'} {S' : Set (KV 4)}
    (a : r ≤ r') (b : f ≤ f') (s : S' ⊆ S) :
    cord r' f' S' ≤ cord r f S := by
  refine ⟨s,fun x _ y h => ?_⟩
  obtain ⟨p,d⟩ := exists_exact_cordDepth f x
  obtain ⟨hp,hf⟩ := price_cordDepth.mp d.price
  exact cord_mem d.low (h.1.mono a) (cord_high h (price_cordDepth.mpr ⟨hp,hf.trans b⟩))

theorem Mesh.cord_set {S' : Set (KV 4)} (s : S' ⊆ S) :
    cord r f S' ≤ cord r f S :=
  ⟨s,fun _ _ => .rfl⟩

omit [Zoom] in
theorem Mesh.eq {X : Type} {M N : Mesh X} (s : M.s = N.s) (h : M.hood = N.hood)
    (c : M.cost = N.cost) : M = N := by
  cases M
  cases N
  cases s; cases h; cases c
  rfl

section
variable [SpoolTheory]

theorem z_high_sub (h : High p (y-x)) : High p (z y - z x) :=
  let ⟨_,d,hq⟩ := h
  (z_price_sub hq).high d

theorem disc_subset_cord (a : r ≤ q) (b : Low q (cordDepth f x)) :
    disc q x ⊆ (Mesh.cord r f S).hood x :=
  fun _ hy => cord_mem b ((mem_disc.mp hy).mono a) (z_high_sub hy)

theorem Mesh.cord_self (r) (S : Set (KV 4)) :
    cord r r S = disc r S :=
  eq rfl (funext fun x => Subset.antisymm (fun _ y => y.1)
    (disc_subset_cord le_rfl (low_cordDepth r x))) rfl

theorem Mesh.cozy_of_sat (a : r ≤ f) (s : (cord r f univ).Sat S) :
    (cord r f S).Cozy := by
  have k := SpoolTheory.cozy_cord a
  exact ⟨fun hx _ hy => (s trivial hy).mpr hx, fun _ => k.eq trivial,
    fun _ => k.disc trivial⟩

end

/-! ## Belt geometry -/

theorem omega_eq (x : KV 4) : omega x = K.sin (z x) := by
  simp [omega, z, sub_eq_add_neg, K.sin_add]

theorem setZ_self (x : KV 4) : setZ (z x) x = x := by
  rw [setZ, sub_self, zero_smul, add_zero]

theorem setZ_add (x : KV 4) (s t : K) :
    setZ (s+t) x = setZ s x + t • -dr x := by
  rw [setZ, ← sub_sub, sub_smul, smul_neg, ← add_sub_assoc, ← sub_eq_add_neg]
  rfl

theorem setZ_line (x : KV 4) (t : K) :
    setZ (z x + t) x = x + t • -dr x := by
  rw [setZ_add, setZ_self]

theorem sweep_zero (c : K) (x : KV 4) : sweep c 0 x = setZ c x := by
  rw [sweep, mixZ, zero_mul, add_zero]

theorem sweep_one (c : K) (x : KV 4) : sweep c 1 x = x := by
  rw [sweep, mixZ, one_mul, add_sub_cancel, setZ_self]

variable {c t : K}

theorem mixZ_mem (a b) (ht : t ∈ Icc 0 1) : mixZ a t b ∈ uIcc a b := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h]
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h)),
      (le_sub_iff_add_le'.mp (mul_le_of_le_one_left (sub_nonneg.mpr h) ht.2))⟩
  · rw [uIcc_of_ge h]
    have d := mul_le_mul_of_nonpos_right ht.2 (sub_nonpos.mpr h)
    rw [one_mul] at d
    exact ⟨sub_le_iff_le_add'.mp d,
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr h))⟩

namespace Belt

theorem setZ_mem (h : Belt r f S) (hx : x ∈ S) (hc : c ∈ z '' S) :
    setZ c x ∈ S := by
  obtain ⟨y,hy,rfl⟩ := hc
  exact h.fill hx hy right_mem_uIcc

theorem cord_le (h : Belt r f S) :
    Mesh.cord r f S ≤ Mesh.disc 0 {x | ExactPrice 0 (srad x)} :=
  Mesh.cord_le_disc.trans (Mesh.disc_mono h.rate.1 (fun _ => h.exact_srad))

variable [SpoolTheory]

theorem pos (h : Belt r f S) (hx : x ∈ S) : 0 < srad x :=
  srad_pos_of_exact (h.exact_srad hx)

theorem lt (h : Belt r f S) (hc : c ∈ z '' S) : c < K.pi/2 :=
  let ⟨_,hy,e⟩ := hc
  e ▸ sub_lt_self _ (h.pos hy)

theorem z_set (h : Belt r f S) (hx : x ∈ S) (hc : c ∈ z '' S) :
    z (setZ c x) = c :=
  z_setZ (h.pos hx) (h.lt hc)

theorem dr_set (h : Belt r f S) (hx : x ∈ S) (hc : c ∈ z '' S) :
    dr (setZ c x) = dr x :=
  dr_setZ (h.pos hx) (h.lt hc)

theorem seg (h : Belt r f S) {a b} (ha : a ∈ z '' S) (hb : b ∈ z '' S) :
    uIcc a b ⊆ z '' S := by
  have la := h.lt ha
  have lb := h.lt hb
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact fun _ ht => ⟨_, h.fill hx hy ht, z_setZ (h.pos hx) (ht.2.trans_lt (max_lt la lb))⟩

theorem setZ_set (h : Belt r f S) (hx : x ∈ S) (hc : c ∈ z '' S) (t : K) :
    setZ t (setZ c x) = setZ t x := by
  rw [setZ, h.z_set hx hc, h.dr_set hx hc, setZ, add_assoc,
    ← add_smul, sub_add_sub_cancel]
  rfl

theorem fringe_srad (h : Belt r f S) : Fringe (Mesh.cord r f S).pad 0 srad :=
  SpoolTheory.fringe_srad.restrict (Mesh.pad_mono h.cord_le)

theorem fringe_dr (h : Belt r f S) : Fringe (Mesh.cord r f S).pad 0 dr :=
  SpoolTheory.fringe_dr.restrict (Mesh.pad_mono h.cord_le)

theorem fringe_z (h : Belt r f S) : Fringe (Mesh.cord r f S).pad 0 z :=
  (Fringe.const (show Price 0 (K.pi/2) by
    have ht : ExactPrice 0 (2 : K) := by
      simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (2 : ℝ) ≠ 0))
    simpa only [sub_zero] using Price.pi_const.div ht.low)).sub h.fringe_srad

theorem fringe_omega [ArcTheory] [ElemTheory] (h : Belt r f S) :
    Fringe (Mesh.cord r f S).pad 0 omega :=
  h.fringe_srad.cos

theorem disc_image (h : Belt r f S) (hx : x ∈ S) :
    disc f (z x) ⊆ z '' S := by
  intro t ht
  have a := mem_disc.mp ht
  have b : t < K.pi/2 := by
    have d := (a.mono (h.rate.1.trans h.rate.2)).abs_lt (h.exact_srad hx).low
    rw [abs_of_pos (h.pos hx)] at d
    have k := sub_lt_iff_lt_add'.mp (abs_lt.mp d).2
    rwa [z, sub_add_cancel] at k
  refine ⟨_, h.cozy.sub hx (h.cozy.disc hx (mem_disc.mpr ?_)), z_setZ (h.pos hx) b⟩
  rw [setZ, add_sub_cancel_left]
  exact (a.sub_symm.smul_price (h.fringe_dr.price hx)).mono (add_zero f).ge

theorem map_setZ (h : Belt r f S) (hc : c ∈ z '' S) :
    (Mesh.cord r f S).pad.Map (Mesh.cord r f S).pad (setZ c) :=
  ((h.map_sweep hc).comp (.pair .id (.const (show (0 : K) ∈ Icc 0 1 from
    ⟨le_rfl,zero_le_one⟩)))).congr fun _ _ => sweep_zero ..

end Belt

/-! ## Primitives -/

section Draw

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {g : KV 4 → B}

theorem draw_zero (h : ∀ t ∈ uIcc c (z x), g (setZ t x) = 0) :
    draw c g x = 0 :=
  (integralZ_congr (boxZ_set_k c (z x) ▸ (show EqOn _ _ (uIcc c (z x)) from h))).trans
    (integralZ_zero _)

variable {B₀ : Type} [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

namespace Belt

omit [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀] in
theorem lift_set (h : Belt r f S) (hx : x ∈ S) (l : LiftsOn g S) :
    LiftsOn (fun t => g (setZ t x)) (z '' S) :=
  l.comp ((LiftsOn.const x).add (((LiftsOn.const (z x)).sub .id).smul (.const _)))
    (fun _ => h.setZ_mem hx)

variable [SpoolTheory] [IntegrationTheory]

theorem hasDifZ_draw (h : Belt r f S) (hc : c ∈ z '' S) (hx : x ∈ S)
    (l : LiftsOn g S) :
    HasDifZ (draw c g) x (-dr x) (g x) := by
  have d := hasDifZ_primitive (h.lift_set hx l)
    (h.seg hc (mem_image_of_mem z hx)) ⟨_,h.disc_image hx⟩
  rw [setZ_self] at d
  refine d.congr_line (Filter.eventually_of_mem (disc_mem_nhdsZ f) (fun t ht => ?_))
  have hs : z x + t ∈ z '' S := h.disc_image hx (mem_disc.mpr (by
    simpa only [add_sub_cancel_left, sub_zero] using mem_disc.mp ht))
  rw [smul_eq_mul, mul_one, ← setZ_line, draw, h.z_set hx hs]
  exact integralZ_congr fun _ _ => congrArg _ (h.setZ_set hx hs _).symm

theorem draw_of_eq (h : Belt r f S) (hc : c ∈ z '' S) (hx : x ∈ S)
    {g' : KV 4 → B} (l : LiftsOn g S) (l' : LiftsOn g' S)
    (e : ∀ y ∈ S, HasDifZ g y (-dr y) (g' y)) :
    draw c g' x = g x - g (setZ c x) := by
  have j := h.seg hc (mem_image_of_mem z hx)
  have d : ∀ t ∈ uIoo c (z x),
      HasDifZ (fun s => g (setZ s x)) t 1 (g' (setZ t x)) := by
    intro t ht
    have hs := j (uIoo_subset_uIcc_self ht)
    refine (e _ (h.setZ_mem hx hs)).congr_line (.of_forall (fun _ => ?_))
    rw [smul_eq_mul, mul_one, setZ_add, h.dr_set hx hs]
  have w := integralZ_eq_sub ((h.lift_set hx l).mono j) ((h.lift_set hx l').mono j) d
  rw [setZ_self] at w
  exact w

theorem draw_sweep (h : Belt r f S) (hc : c ∈ z '' S) (hx : x ∈ S)
    (l : LiftsOn g S) :
    draw c g x = (z x - c) • ∫ᶻ t, g (sweep c t x) ∂unitZ := by
  have j := h.seg hc (mem_image_of_mem z hx)
  rw [draw, boxZ_eq_unitZ ((h.lift_set hx l).mono ((boxZ_set_k c (z x)).symm ▸ j)),
    Cart.content_k]
  suffices e : Cart.boxMap c (z x) = (fun t => mixZ c t (z x)) by
    rw [e]; rfl
  funext t
  show c + (z x - c) * t = mixZ c t (z x)
  rw [mul_comm, mixZ]

theorem draw_at (h : Belt r f S) (hc : c ∈ z '' S) (hx : x ∈ S)
    (l : LiftsOn g S) :
    draw c g (setZ c x) = 0 := by
  rw [h.draw_sweep hc (h.setZ_mem hx hc) l, h.z_set hx hc, sub_self, zero_smul]

end Belt

variable [SpoolTheory] [IntegrationTheory]

theorem Fringe.difZ_draw (k : Fringe (Mesh.cord r f S).pad p g)
    (h : Belt r f S) (hc : c ∈ z '' S) (hx : x ∈ S) :
    difZ (draw c g) x (-dr x) = g x :=
  (h.hasDifZ_draw hc hx k.lift).difZ

theorem Fringe.draw_difZ [ArcTheory] (k : Fringe (Mesh.cord r f S).pad p g)
    (h : Belt r f S) (hc : c ∈ z '' S) (hx : x ∈ S) :
    draw c (fun y => difZ g y (-dr y)) x = g x - g (setZ c x) :=
  h.draw_of_eq hc hx k.lift (k.diff_var h.cozy h.fringe_dr.neg).lift
    (fun _ hy => (k.holAt h.cozy hy).hasDifZ _)

variable [GenericTheory] {A A₀ : Type} [Reps A A₀] {P : Pad A}

/-- A family of integrals with moving endpoints. For the joint
estimate it's enough to have it upon evaluation along the sweep.
(The one-by-one lift assumption just justifies changing variables
in each integral.) -/
theorem Fringe.draw_of_sweep (h : Belt r f S) (hc : c ∈ z '' S) {y : A → KV 4}
    (hy : P.Map (Mesh.cord r f S).pad y)
    (d : ∀ a ∈ P.s, Price q (z (y a) - c))
    {g : A → KV 4 → B} (l : ∀ a ∈ P.s, LiftsOn (g a) S)
    (k : Fringe (P.prod (.loose (Icc 0 1))) p (fun b => g b.1 (sweep c b.2 (y b.1)))) :
    Fringe P (p+q) (fun a => draw c (g a) (y a)) := by
  have pc' : Price 0 c :=
    let ⟨_,hx,e⟩ := hc
    e ▸ h.fringe_z.price hx
  have b := ((h.fringe_z.comp hy).sub (.const pc')).reprice d
  rw [add_comm]
  rw [← unitZ_set_k] at k
  exact (b.smul k.integral_unit).congr fun a ha =>
    (h.draw_sweep hc (hy.maps ha) (l a ha)).symm

theorem Fringe.draw_gain (k : Fringe (Mesh.cord r f S).pad p g)
    (h : Belt r f S) (hc : c ∈ z '' S) (d : ∀ x ∈ S, Price q (z x - c)) :
    Fringe (Mesh.cord r f S).pad (p+q) (draw c g) :=
  .draw_of_sweep h hc .id d (fun _ _ => k.lift) (k.comp (h.map_sweep hc))

variable {j : A × KV 4 → B} {T : Set (A × KV 4)}

theorem Fringe.draw_right_gain (k : Fringe (P.prod (Mesh.cord r f S).pad) p j)
    (h : Belt r f S) (hc : c ∈ z '' S) (d : ∀ x ∈ S, Price q (z x - c)) :
    Fringe (P.prod (Mesh.cord r f S).pad) (p+q)
      (fun b => draw c (fun x => j (b.1,x)) b.2) :=
  .draw_of_sweep h hc .right (fun _ hb => d _ hb.2) (fun _ hb => (k.fixLeft hb.1).lift)
    (k.comp (.pair (.fst .left) ((h.map_sweep hc).comp (.pair (.snd .left) .right))))

theorem Hem.draw_right_gain (k : Hem (P.prod (Mesh.cord r f S).pad) T p j)
    (h : Belt r f S) (hc : c ∈ z '' S) (d : ∀ x ∈ S, Price q (z x - c))
    (v : DrawSupport P S c T) :
    Hem (P.prod (Mesh.cord r f S).pad) T (p+q)
      (fun b => draw c (fun x => j (b.1,x)) b.2) :=
  ⟨k.toFringe.draw_right_gain h hc d, by
    intro b hb hn
    exact draw_zero fun _ ht => k.vanish
      ⟨hb.1,h.setZ_mem hb.2 (h.seg hc (mem_image_of_mem z hb.2) ht)⟩
      (mt (v hb.1 hb.2 ht) hn)⟩

end Draw

section
variable [SpoolTheory]

theorem Belt.diff_price (h : Belt r f S) (hc : c ∈ z '' S) :
    ∀ x ∈ S, Price 0 (z x - c) := by
  obtain ⟨_,hy,rfl⟩ := hc
  exact fun _ hx => (h.fringe_z.price hx).sub (h.fringe_z.price hy)

end

/-! ## Tangential cost -/

section Tangential
variable [SpoolTheory] {A A₀ : Type} [Reps A A₀] {P : Pad A}

theorem Fringe.tang (h : Belt r f S)
    {x v} (hX : P.Map (Mesh.cord r f S).pad x)
    (hv : Fringe P q v) :
    Fringe P q (fun a => tangent (x a) (v a)) :=
  let d := h.fringe_dr.comp hX
  hv.sub (((d.dot hv).smul d).mono (by rw [zero_add, add_zero]))

variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] {g : KV 4 → B}

namespace Fringe

theorem price_diff_tang (k : Fringe (Mesh.cord r f S).pad p g)
    (h : Belt r f S) (hx : x ∈ S) {v} (hv : Price q v) :
    Price (p+q-r) (difZ g x (tangent x v)) :=
  h.price_difZ_tangent hx (k.hol h.cozy hx)
    (fun _ hy => k.price (h.cozy.sub hx hy)) hv

variable [ArcTheory] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem diff_tang (k : Fringe (Mesh.cord r f S).pad p g)
    (h : Belt r f S) {v} (hv : Price 0 v) :
    Fringe (Mesh.cord r f S).pad (p-r) (fun x => difZ g x (tangent x v)) :=
  (k.diff_var h.cozy (.tang h .id (.const hv))).reprice fun _ hx => by
    simpa only [add_zero] using k.price_diff_tang h hx hv

end Fringe

variable [ArcTheory] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {j : A × KV 4 → B} {T : Set (A × KV 4)}

theorem Fringe.diff_right_tang (k : Fringe (P.prod (Mesh.cord r f S).pad) p j)
    (h : Belt r f S) {v} (hv : Price 0 v) :
    Fringe (P.prod (Mesh.cord r f S).pad) (p-r)
      (fun b => difZ (fun x => j (b.1,x)) b.2 (tangent b.2 v)) :=
  (k.diff_right_var h.cozy (.tang h .right (.const hv))).reprice fun _ hb =>
    ((k.fixLeft hb.1).diff_tang h hv).price hb.2

theorem Hem.diff_right_tang (k : Hem (P.prod (Mesh.cord r f S).pad) T p j)
    (h : Belt r f S) (l : (Mesh.cord r f S).Lined P T)
    {v} (hv : Price 0 v) :
    Hem (P.prod (Mesh.cord r f S).pad) T (p-r)
      (fun b => difZ (fun x => j (b.1,x)) b.2 (tangent b.2 v)) :=
  ⟨k.toFringe.diff_right_tang h hv, fun hb hn =>
    (k.fixLeft hb.1).difZ_vanish h.cozy (l.sat hb.1) hb.2 hn _⟩

end Tangential

/-! ## Particular apertures -/

variable {b : Ticks K} {e : K}

omit [Zoom] in
theorem wallFee_pos : 0 < wallFee :=
  mul_pos (by norm_num) sigma_pos

theorem wallUnit_pos : 0 < wallUnit :=
  mon_pos _

theorem wallUnit_exact : ExactPrice wallFee wallUnit :=
  ExactPrice.mon _

theorem mem_yard (h : |z x| ≤ 8 * mon f) : x ∈ YardAt f :=
  ⟨0,.zero,by rwa [add_zero]⟩

theorem mem_foam {a} (h : z x ≤ a * wallUnit) : x ∈ Foam a :=
  ⟨0,.zero,by rwa [add_zero]⟩

theorem yard_subset_ice : Yard ⊆ b.Ice e :=
  subset_union_right

theorem lane_subset_ice : b.Lane e ⊆ b.Ice e :=
  fun _ hx => .inl ⟨0,.zero,by rwa [sub_zero]⟩

theorem sea_subset_ice : b.Sea e ⊆ b.Ice e :=
  inter_subset_left

theorem mem_sea (hx : x ∈ b.Ice e) (h : 1/8 * wallUnit ≤ z x) : x ∈ b.Sea e :=
  ⟨hx,0,.zero,by rwa [sub_zero]⟩

theorem ice_mem_yard (hx : x ∈ b.Ice e) (a : z x ≤ 8 * wallUnit) : x ∈ Yard := by
  rcases hx with ⟨_,_,lo,hi⟩|h
  · have hz : 0 ≤ z x := sub_nonneg.mpr hi
    exact mem_yard (by rwa [abs_of_nonneg hz])
  · exact h

theorem ice_eq_union : b.Ice e = Yard ∪ b.Sea e := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset yard_subset_ice sea_subset_ice)
  rcases le_total (z x) (1/8 * wallUnit) with h|h
  · exact .inl (ice_mem_yard hx (h.trans
      (mul_le_mul_of_nonneg_right (by norm_num) wallUnit_pos.le)))
  · exact .inr (mem_sea hx h)

theorem ice_foam_yard : b.Ice e ∩ Foam 8 ⊆ Yard := by
  intro x hx
  rcases hx with ⟨hx,δ,hδ,h⟩
  rcases hx with ⟨_,_,lo,hi⟩|m
  · have hz : 0 ≤ z x := sub_nonneg.mpr hi
    exact ⟨δ,hδ,by rwa [abs_of_nonneg hz]⟩
  · exact m

theorem foam_mono {a b : K} (h : a ≤ b) : Foam a ⊆ Foam b :=
  fun _ ⟨δ,hδ,k⟩ => ⟨δ,hδ,k.trans
    (mul_le_mul_of_nonneg_right (add_le_add_left h _) wallUnit_pos.le)⟩

theorem yard_subset_foam : Yard ⊆ Foam 8 :=
  fun _ ⟨δ,hδ,k⟩ => ⟨δ,hδ,(le_abs_self _).trans k⟩

theorem ice_mono (bG : b.Good) {d} (h : d ≤ e) : b.Ice e ⊆ b.Ice d := by
  intro x hx
  rcases hx with ⟨δ,hδ,lo,hi⟩|m
  · refine .inl ⟨δ,hδ,?_,hi⟩
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (add_le_add_right (sub_le_sub_right h δ) _) bG.gap_pos.le) _) bG.m_pos.le) lo
  · exact .inr m

theorem sea_mono (bG : b.Good) {d} (h : d ≤ e) : b.Sea e ⊆ b.Sea d :=
  inter_subset_inter (ice_mono bG h) .rfl

theorem yard_bound (hx : x ∈ YardAt f) : |z x| < 9 * mon f := by
  obtain ⟨δ,hδ,h⟩ := hx
  have hd : δ < 1 := by simpa only [mon_zero] using (abs_lt.mp hδ.abs_lt_mon).2
  have : 8 + δ < 9 := lt_of_lt_of_le (add_lt_add_right hd _) (by norm_num)
  exact h.trans_lt (mul_lt_mul_of_pos_right this (mon_pos _))

theorem price_z_yard (hx : x ∈ YardAt f) : Price f (z x) :=
  (((Price.ofNat 9).mul (Price.mon f)).mono (zero_add _).ge).of_abs_le
    ((yard_bound hx).le.trans (le_abs_self _))

theorem sea_bound (hx : x ∈ b.Sea e) : 1/9 * wallUnit < z x := by
  obtain ⟨δ,hδ,h⟩ := hx.2
  have k : ExactPrice 0 (1/8-1/9 : K) := by
    simpa only [map_sub, map_div₀, map_ofNat, map_one] using
      ExactPrice.real (by norm_num : (1/8-1/9 : ℝ) ≠ 0)
  have d := hδ.abs_lt k.low
  rw [abs_of_pos (show 0 < (1/8-1/9 : K) by norm_num)] at d
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (lt_sub_comm.mp (abs_lt.mp d).2) wallUnit_pos) h

theorem sea_pos (hx : x ∈ b.Sea e) : 0 < z x :=
  (mul_pos (by norm_num) wallUnit_pos).trans (sea_bound hx)

section

variable [SpoolTheory]

theorem anchor_zero (hf : 0 < f) : 0 ∈ z '' YardAt f := by
  simpa only [zero_mul] using anchor_yard (a := 0) hf (by norm_num)

theorem anchor_sea {a : K} (ha : a ∈ Icc (1/8) 8) :
    a * wallUnit ∈ z '' b.Sea e := by
  have h₀ : 0 ≤ a := le_trans (by norm_num) ha.1
  obtain ⟨x,hx,he⟩ := anchor_yard wallFee_pos (a := a) (by rw [abs_of_nonneg h₀]; exact ha.2)
  exact ⟨x,mem_sea (yard_subset_ice hx)
    ((mul_le_mul_of_nonneg_right ha.1 wallUnit_pos.le).trans_eq he.symm), he⟩

theorem omega_pos_sea (hx : x ∈ b.Sea e) : 0 < omega x :=
  (half_pos (sea_pos hx)).trans_le (omega_lower (sea_pos hx).le)

omit [SpoolTheory] in
theorem cord_yard_iff (hx : x ∈ YardAt f) :
    y ∈ (Mesh.cord r f S).hood x ↔ High r (y-x) ∧ High f (z y - z x) :=
  cord_mem_iff ⟨price_cordDepth.mpr ⟨price_z_yard hx,le_rfl⟩, low_cordDepth _ _⟩

theorem fringe_z_yard (hf : 0 < f) (hr : r ∈ Icc 0 f) :
    Fringe (Mesh.cord r f (YardAt f)).pad f z :=
  (belt_yard hf hr).fringe_z.reprice fun _ => price_z_yard

theorem fringe_omega_yard [ArcTheory] [ElemTheory]
    (hf : 0 < f) (hr : r ∈ Icc 0 f) :
    Fringe (Mesh.cord r f (YardAt f)).pad f omega :=
  (belt_yard hf hr).fringe_omega.reprice fun _ hx => by
    rw [omega_eq]
    simpa only [K.sin_zero, sub_zero] using ((price_z_yard hx).sub Price.zero).sin_sub

theorem Belt.fringe_z_inv_sea [ArcTheory] (h : Belt r wallFee (b.Sea e)) :
    Fringe (Mesh.wall r (b.Sea e)).pad (-wallFee) (fun x => (z x)⁻¹) :=
  h.fringe_z.inv_locked locked_z_sea

theorem Belt.fringe_omega_inv_sea [ArcTheory] [ElemTheory]
    (h : Belt r wallFee (b.Sea e)) :
    Fringe (Mesh.wall r (b.Sea e)).pad (-wallFee) (fun x => (omega x)⁻¹) :=
  h.fringe_omega.inv_locked locked_omega_sea

theorem map_atWall (hf : 0 < f) (hr : r ∈ Icc 0 f) :
    (Mesh.cord r f (YardAt f)).pad.Map (Mesh.cord r f (YardAt f)).pad atWall :=
  (belt_yard hf hr).map_setZ (anchor_zero hf)

omit [SpoolTheory] in
theorem yard_width (x) (hx : x ∈ YardAt f) : Price f (z x - 0) := by
  rw [sub_zero]; exact price_z_yard hx

end

/-! ## Gluing apertures

To glue from `Yard` and `Sea` it's not necessary to detect either
membership condition. For lifts use the tighter detectable cover
by strict inequalities; for paths use hood stability.
-/

section Glue

variable {A A₀ B B₀ : Type} [Reps A A₀] [Reps B B₀]

theorem lifts_srad {U : Set A} {y : A → KV 4} (h : LiftsOn y U) :
    LiftsOn (fun a => srad (y a)) U :=
  .sqrt (.sum fun i _ => (h.apply i.succ).mul (h.apply i.succ))

theorem lifts_z {U : Set A} {y : A → KV 4} (h : LiftsOn y U) :
    LiftsOn (fun a => z (y a)) U :=
  (LiftsOn.const _).sub (lifts_srad h)

variable [Prices B] [Arcs B] {P : Pad A}

namespace Fringe

/-- Glue across a path-stable left patch L and a right patch R, with
a detectable overlap: some scalar measurement is high on the complement
of L and low on the complement of R. -/
theorem glue_split {L R} {m : A → K} {c d} (s : P.Still L) (l : LiftsOn m P.s) (e : c < d)
    (u : ∀ a ∈ P.s, m a < d → a ∈ L) (v : ∀ a ∈ P.s, c < m a → a ∈ R)
    {g : A → B} (h : Fringe (P.cut L) p g) (k : Fringe (P.cut R) p g) :
    Fringe P p g := by
  have t : ∀ a, m a < d ∨ c < m a :=
    fun _ => (lt_or_ge _ _).imp_right e.trans_le
  have cover a (ha : a ∈ P.s) : a ∈ L ∨ a ∈ R := (t a).imp (u a ha) (v a ha)
  have lift := LiftsOn.glue₂ (.lt l (.const d)) (.lt (.const c) l) (fun _ _ => t _)
    (h.lift.mono (fun _ ha => ⟨ha.1,u _ ha.1 ha.2⟩))
    (k.lift.mono (fun _ ha => ⟨ha.1,v _ ha.1 ha.2⟩))
  refine ⟨lift, fun ha => (cover _ ha).elim
    (fun hy => h.price ⟨ha,hy⟩) (fun hy => k.price ⟨ha,hy⟩), ?_⟩
  intro j hj
  by_cases w : j 0 ∈ L
  · exact h.arc (s.cut hj w)
  · exact k.arc (hj.cut (fun _ ht => (cover _ (hj.maps ht)).resolve_left (mt (s hj ht).mp w)))

variable [SpoolTheory]

theorem glue_foam {d : K} (hd : 1/8 < d) (dp : Price 0 d)
    {y : A → KV 4} {g : A → B} (m : P.Map (Mesh.wall r (b.Ice e)).pad y)
    (h : Fringe (P.cut (y ⁻¹' Foam d)) p g) (k : Fringe (P.cut (y ⁻¹' b.Sea e)) p g) :
    Fringe P p g :=
  glue_split ((sat_foam dp).still.preimage m) (lifts_z m.lift)
    (mul_lt_mul_of_pos_right hd wallUnit_pos) (fun _ _ w => mem_foam w.le)
    (fun _ ha w => mem_sea (m.maps ha) w.le) h k

theorem glue_yard {d : K} (hd : d < 8)
    {y : A → KV 4} {g : A → B} (m : P.Map (Mesh.wall r (b.Ice e)).pad y)
    (h : Fringe (P.cut (y ⁻¹' Yard)) p g)
    (k : Fringe (P.cut {a | d * wallUnit < z (y a)}) p g) :
    Fringe P p g :=
  glue_split (sat_yard.still.preimage m) (lifts_z m.lift)
    (mul_lt_mul_of_pos_right hd wallUnit_pos)
    (fun _ ha w => ice_mem_yard (m.maps ha) w.le) (fun _ _ => id) h k

theorem glue_ice {y : A → KV 4} {g : A → B}
    (m : P.Map (Mesh.wall r (b.Ice e)).pad y)
    (h : Fringe (P.cut (y ⁻¹' Yard)) p g) (k : Fringe (P.cut (y ⁻¹' b.Sea e)) p g) :
    Fringe P p g :=
  glue_foam (d := 8) (by norm_num) (.ofNat _) m
    (h.restrict (Pad.le_cut Pad.cut_le
      (fun _ ha => ice_foam_yard ⟨m.maps ha.1,ha.2⟩))) k

theorem of_yard_sea {g : A × KV 4 → B}
    (h : Fringe (P.prod (Mesh.wall r Yard).pad) p g)
    (k : Fringe (P.prod (Mesh.wall r (b.Sea e)).pad) p g) :
    Fringe (P.prod (Mesh.wall r (b.Ice e)).pad) p g :=
  .glue_ice .right
    (h.restrict fun _ hj => ⟨hj.plot,fun _ ht => ⟨(hj.maps ht).1.1,(hj.maps ht).2⟩⟩)
    (k.restrict fun _ hj => ⟨hj.plot,fun _ ht => ⟨(hj.maps ht).1.1,(hj.maps ht).2⟩⟩)

end Fringe

end Glue

theorem Hem.of_cut_lift
    {A A₀ B B₀ : Type} [Reps A A₀] [Reps B B₀]
    [AddCommGroup B] [Prices B] [PriceGroup B] [Arcs B]
    {P : Pad A} {T : Set A} {g : A → B}
    (h : Fringe (P.cut T) p g) (hs : P.Still T)
    (v : ∀ a ∈ P.s, a ∉ T → g a = 0)
    (l : LiftsOn g P.s) : Hem P T p g where
  lift := l
  price {a} ha := by
    by_cases hn : a ∈ T
    · exact h.price ⟨ha,hn⟩
    · exact (v a ha hn).symm ▸ Price.zero
  arc {j} hj := by
    by_cases hn : j 0 ∈ T
    · exact h.arc (hs.cut hj hn)
    · exact (Arc.const 0).congr fun _ ht => (v _ (hj.maps ht) (mt (hs hj ht).mp hn)).symm
  vanish := v _

/-! ## Passing between global storage and Fringes -/

section

variable {A A₀ B B₀ : Type} [Reps A A₀] [Reps B B₀]
  [Deck A] [AddCommGroup A] [Prices A] [Arcs A] [PriceGroup A]
  [Prices B] [Arcs B] {d : A} {g : A → B}

theorem Stored.fringe_disc (h : Stored p r d g) :
    Fringe (Mesh.disc r univ).pad p g :=
  .mesh h.lift (fun x _ => h.price x) (fun x _ => h.hol x)

theorem Fringe.toStored (h : Fringe (Mesh.disc r univ).pad p g) (t : Tiles d g) :
    Stored p r d g :=
  ⟨fun _ => h.price trivial, fun _ => h.hol Mesh.cozy_disc_univ trivial, t, h.lift⟩

theorem Stored.fringe_cord {d : KV 4} {g : KV 4 → B}
    (h : Stored p q d g) (k : q ≤ r) :
    Fringe (Mesh.cord r f S).pad p g :=
  h.fringe_disc.restrict (Mesh.pad_mono
    (Mesh.cord_le_disc.trans (Mesh.disc_mono k (subset_univ _))))

end

/-! ## A wall cutoff -/

/-- One in the wall's first two widths (including halo);
zero beyond three widths. -/
def yardCurtain (x : KV 4) : K :=
  K.smoothTransition (3 - z x / wallUnit)

theorem yardCurtain_one (hx : x ∈ Foam 2) : yardCurtain x = 1 := by
  obtain ⟨δ,hδ,h⟩ := hx
  have j := (div_le_iff₀ wallUnit_pos).mpr h
  rcases le_total 1 (3 - z x / wallUnit) with l|l
  · exact K.smoothTransition.one_of_one_le l
  · apply K.smoothTransition.one_of_small
    apply hδ.of_abs_le
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    apply le_trans _ (le_abs_self δ)
    linarith only [j]

theorem yardCurtain_zero (h : 3 * wallUnit ≤ z x) : yardCurtain x = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ wallUnit_pos).mpr h))

theorem fringe_yard_ratio [SpoolTheory] [ArcTheory] (hr : r ∈ Icc 0 wallFee) :
    Fringe (Mesh.wall r Yard).pad 0 (fun x => z x / wallUnit) :=
  ((fringe_z_yard wallFee_pos hr).div (.const wallUnit_exact.price)
    (fun _ _ => wallUnit_exact.low)).mono (sub_self _).ge

theorem hem_yardCurtain [SpoolTheory] [ArcTheory] [ElemTheory]
    (hr : r ∈ Icc 0 wallFee) :
    Hem (Mesh.wall r (b.Ice e)).pad Yard 0 yardCurtain := by
  have zc := fringe_yard_ratio hr
  have h : Fringe (Mesh.wall r Yard).pad 0 yardCurtain :=
    ((Fringe.const (.ofNat _)).sub zc).smoothTransition
  have hd : (3 : K) < 8 := by norm_num
  refine ⟨.glue_yard hd .id
    (h.restrict fun _ hi => ⟨hi.plot,fun _ ht => (hi.maps ht).2⟩)
    (.congr .zero (fun _ hx => (yardCurtain_zero hx.2.le).symm)), ?_⟩
  intro x hx hn
  exact yardCurtain_zero ((mul_lt_mul_of_pos_right hd wallUnit_pos).le.trans
    (not_lt.mp fun w => hn (ice_mem_yard hx w.le)))

/-! ## Halo inequalities -/

/-- Less than or equal, up to errors of higher price. -/
def Haze (p : ℝ) (u v : K) : Prop := u ≤ v ∨ High p (u-v)

namespace Haze

variable {u v w : K}

theorem err {δ} (hδ : High p δ) (h : u ≤ v + δ) : Haze p u v := by
  rcases le_total u v with h'|h'
  · exact .inl h'
  exact .inr (hδ.of_abs_le (by
    rw [abs_of_nonneg (sub_nonneg.mpr h')]
    exact (sub_le_iff_le_add'.mpr h).trans (le_abs_self _)))

theorem exists_err (h : Haze p u v) : ∃ δ, High p δ ∧ u ≤ v + δ :=
  h.elim (fun a => ⟨0,.zero,by rwa [add_zero]⟩)
    (fun a => ⟨_,a,by rw [add_sub_cancel]⟩)

theorem trans (h : Haze p u v) (g : Haze p v w) : Haze p u w :=
  let ⟨_,a,b⟩ := h.exists_err
  let ⟨_,c,d⟩ := g.exists_err
  err (c.add a) (by rw [← add_assoc]; exact b.trans (add_le_add_left d _))

theorem mono (h : Haze p u v) (e : q ≤ p) : Haze q u v :=
  h.imp_right fun d => d.mono e

theorem neg (h : Haze p u v) : Haze p (-v) (-u) :=
  h.imp neg_le_neg fun d => by rwa [neg_sub_neg]

theorem le (h : Haze p u v) (l : Low p (u-v)) : u ≤ v :=
  h.resolve_right l

theorem lt (h : Haze p u v) (g : v < w) (l : Low p (w-v)) : u < w := by
  rcases h with h|h
  · exact h.trans_lt g
  have d := (abs_lt.mp (h.abs_lt l)).2
  rwa [abs_of_pos (sub_pos.mpr g), sub_lt_sub_iff_right] at d

theorem abs : Haze p |u| v ↔ Haze p (-v) u ∧ Haze p u v := by
  constructor
  · intro h
    exact ⟨h.neg.trans (.inl (neg_abs_le _)),trans (.inl (le_abs_self _)) h⟩
  · rintro ⟨h,g⟩
    rcases le_total 0 u with d|d
    · rwa [abs_of_nonneg d]
    · rw [abs_of_nonpos d]
      simpa only [neg_neg] using h.neg

/-- Scaling the halo. -/
theorem scale (d : ExactPrice p w) :
    Haze p u v ↔ ∃ δ, High 0 δ ∧ u ≤ v + δ * w := by
  constructor
  · intro h
    obtain ⟨δ,hδ,k⟩ := h.exists_err
    exact ⟨_,(hδ.div d.low).mono (sub_self _).ge,by rwa [div_mul_cancel₀ _ d.ne_zero]⟩
  · rintro ⟨δ,hδ,k⟩
    exact err ((hδ.mul_price d.price).mono (zero_add _).ge) k

end Haze

theorem yard_haze :
    x ∈ YardAt f ↔ Haze f (-(8 * mon f)) (z x) ∧ Haze f (z x) (8 * mon f) := by
  rw [← Haze.abs, Haze.scale (ExactPrice.mon _)]
  simp only [YardAt, mem_ofPred_eq, add_mul]

theorem foam_haze {h} : x ∈ Foam h ↔ Haze wallFee (z x) (h * wallUnit) := by
  rw [Haze.scale wallUnit_exact]
  simp only [Foam, mem_ofPred_eq, add_mul]

theorem sea_haze :
    x ∈ b.Sea e ↔ x ∈ b.Ice e ∧ Haze wallFee (1/8 * wallUnit) (z x) := by
  rw [Haze.scale wallUnit_exact]
  simp only [Ticks.Sea, mem_inter_iff, mem_ofPred_eq, sub_mul, sub_le_iff_le_add]

theorem piHalf_mem : K.pi/2 ∈ Icc 1 2 := by
  constructor
  · rw [le_div_iff₀ zero_lt_two, one_mul]
    simpa only [K.pi,map_ofNat] using K.real_strictMono.monotone Real.two_le_pi
  · rw [div_le_iff₀ zero_lt_two, show (2:K)*2=4 by norm_num]
    simpa only [K.pi,map_ofNat] using K.real_strictMono.monotone Real.pi_le_four

theorem srad_yard (hf : 0 < f) (hx : x ∈ YardAt f) : srad x ∈ Icc (1/2) 3 := by
  have h := price_z_yard hx
  have l : ExactPrice 0 (1/2 : K) := by
    simpa only [map_div₀, map_one, map_ofNat] using ExactPrice.real (by norm_num : (1/2 : ℝ) ≠ 0)
  have d := (h.high hf).abs_lt l.low
  rw [abs_of_pos (show (0:K) < 1/2 by norm_num), abs_lt, z] at d
  constructor
  · have e := sub_le_sub_right piHalf_mem.1 (1/2)
    exact le_trans (by norm_num) (e.trans (sub_le_comm.mp d.2.le))
  · have e := sub_le_sub_right piHalf_mem.2 (-(1/2))
    exact (le_sub_comm.mp d.1.le).trans (e.trans (by norm_num))

theorem srad_ice_le (hx : x ∈ b.Ice e) : srad x ≤ 3 := by
  rcases hx with ⟨_,_,_,h⟩|hy
  · exact h.trans (piHalf_mem.2.trans (by norm_num))
  · exact (srad_yard wallFee_pos hy).2

theorem abs_coord_srad (x : KV 4) (i : Fin 3) : |x i.succ| ≤ srad x := by
  have nn (j : Fin 3) (_ : j ∈ Finset.univ) : 0 ≤ ksp x j * ksp x j :=
    mul_self_nonneg _
  refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
  rw [sq_abs, srad, dotProduct, K.sq_sqrt (Finset.sum_nonneg nn), sq]
  exact Finset.single_le_sum nn (Finset.mem_univ i)

/-- In the identity range of the fold. -/
theorem abs_ice_coord (hx : x ∈ b.Ice e) : ∀ i, i ≠ 0 → |x i| ≤ 10000 :=
  Fin.cases (fun h => (h rfl).elim) fun i _ =>
    (abs_coord_srad x i).trans ((srad_ice_le hx).trans (by norm_num))

/-- Lower bound for the spatial radius in a lane. -/
def Ticks.laneLow (b : Ticks K) (e : K) : K := b.m * (3 + (10+e) * b.gap)

theorem laneLow_sub (b : Ticks K) (u v) :
    b.laneLow u - b.laneLow v = (u-v) * (b.m * b.gap) := by
  rw [Ticks.laneLow, Ticks.laneLow, ← mul_sub, add_sub_add_left_eq_sub,
    ← sub_mul, add_sub_add_left_eq_sub, mul_left_comm]

section

variable (bG : b.Good) (bF : b.Frugal 0) (he : e ∈ Icc (-1) 1)

include bG he

theorem laneLow_mem : b.laneLow e ∈ Icc b.m (1/2) := by
  have lo : 0 ≤ 10 + e := le_trans (by norm_num) (add_le_add_right he.1 10)
  have hi : 10 + e ≤ 11 := (add_le_add_right he.2 10).trans (by norm_num)
  have lo' : 1 ≤ 3 + (10+e) * b.gap := le_trans (by norm_num)
    (le_add_of_nonneg_right (mul_nonneg lo bG.gap_pos.le))
  have hi' := add_le_add_right (mul_le_mul hi bG.gap_le bG.gap_pos.le (by norm_num)) 3
  exact ⟨le_mul_of_one_le_right bG.m_pos.le lo',
    (mul_le_mul bG.m_le hi' (zero_le_one.trans lo') (by norm_num)).trans (by norm_num)⟩

theorem price_laneLow : Price 0 (b.laneLow e) :=
  let h := laneLow_mem bG he
  Price.one.of_abs_le (by
    rw [abs_one, abs_of_pos (bG.m_pos.trans_le h.1)]
    exact h.2.trans (by norm_num))

include bF
omit he

omit bG bF in
private theorem low_price_inv {w : K} (h : 0 < w) (g : Price 0 w⁻¹) : Low 0 w := by
  simpa only [neg_zero, inv_inv] using g.inv (inv_ne_zero h.ne')

theorem exact_lane_m : ExactPrice 0 b.m :=
  ⟨bF.data.apply 0, low_price_inv bG.m_pos bF.m⟩

theorem exact_lane_halo : ExactPrice 0 b.halo :=
  ⟨bF.data.apply 6, low_price_inv bG.halo_pos bF.halo⟩

theorem exact_lane_gap : ExactPrice 0 (b.m * b.gap) := by
  have g : ExactPrice 0 b.gap := ⟨bF.data.apply 3, low_price_inv bG.gap_pos bF.gap⟩
  simpa only [zero_add] using (exact_lane_m bG bF).mul g

include he

theorem ice_haze :
    x ∈ b.Ice e ↔ Haze 0 (b.laneLow e) (srad x) ∧ Haze wallFee (-(8*wallUnit)) (z x) := by
  have hp : 0 ≤ 8 * wallUnit := mul_nonneg (by norm_num) wallUnit_pos.le
  have aux (δ) : b.laneLow e ≤ srad x + δ * (b.m * b.gap) ↔
      b.laneLow (e-δ) ≤ srad x := by
    have d := laneLow_sub b e (e-δ)
    rw [sub_sub_cancel] at d
    rw [← d, ← sub_le_iff_le_add, sub_sub_cancel]
  constructor
  · rintro (⟨δ,hδ,lo,hi⟩ | h)
    · exact ⟨(Haze.scale (exact_lane_gap bG bF)).mpr ⟨_,hδ,(aux δ).mpr lo⟩,
        .inl ((neg_nonpos.mpr hp).trans (sub_nonneg.mpr hi))⟩
    · exact ⟨.inl ((laneLow_mem bG he).2.trans (srad_yard wallFee_pos h).1),
        (yard_haze.mp h).1⟩
  · rintro ⟨lo,w⟩
    rcases le_total (z x) 0 with h|h
    · exact .inr (yard_haze.mpr ⟨w,.inl (h.trans hp)⟩)
    · obtain ⟨δ,hδ,g⟩ := (Haze.scale (exact_lane_gap bG bF)).mp lo
      exact .inl ⟨δ,hδ,(aux δ).mp g, sub_nonneg.mp h⟩

end

/-! ## Retreat cutoffs -/

/-- Retreat cutoff at the inner end only; can be used up to the outer
edge of the wall collar. -/
def Ticks.iceGate (b : Ticks K) (i j : K) (x : KV 4) : K :=
  K.smoothTransition ((srad x - b.laneLow i) / (b.laneLow j - b.laneLow i))

/-- Retreat cutoff combined with an outer cutoff, for global extension
before folding. -/
def Ticks.iceTaper (b : Ticks K) (i j : K) (x : KV 4) : K :=
  b.iceGate i j x * K.smoothTransition (2 + z x / wallUnit)

section

private theorem fringe_outer [SpoolTheory] [ArcTheory] [ElemTheory]
    (hr : r ∈ Icc 0 wallFee) :
    Fringe (Mesh.wall r (b.Ice e)).pad 0 (fun x => K.smoothTransition (2 + z x/wallUnit)) := by
  refine .glue_yard (d := 0) (by norm_num) .id
    ((((Fringe.const (.ofNat _)).add (fringe_yard_ratio hr)).smoothTransition).restrict
      (fun _ hi => ⟨hi.plot,fun _ ht => (hi.maps ht).2⟩))
    ((Fringe.const Price.one).congr fun x hx => (K.smoothTransition.one_of_one_le ?_).symm)
  exact le_trans (by norm_num) (le_add_of_nonneg_right ((le_div_iff₀ wallUnit_pos).mpr hx.2.le))

variable {i j : K}
  (bG : b.Good) (bF : b.Frugal 0)
  (hi : i ∈ Icc (-1) 1) (hj : j ∈ Icc (-1) 1)
  (h : i < j) (g : Low 0 (j-i))
  (hr : r ∈ Icc 0 wallFee)

include bG h

theorem laneLow_lt : b.laneLow i < b.laneLow j := by
  rw [← sub_pos, laneLow_sub]
  exact mul_pos (sub_pos.mpr h) (mul_pos bG.m_pos bG.gap_pos)

omit h in
include bF g in
theorem low_laneLow_sub : Low 0 (b.laneLow j - b.laneLow i) := by
  rw [laneLow_sub]
  simpa only [zero_add] using g.mul (exact_lane_gap bG bF).low

theorem iceGate_zero (w : srad x ≤ b.laneLow i) : b.iceGate i j x = 0 :=
  K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr w) (sub_nonneg.mpr (laneLow_lt bG h).le))

include bF hj g

theorem iceGate_one (hx : x ∈ b.Ice j) : b.iceGate i j x = 1 := by
  have d := sub_pos.mpr (laneLow_lt bG h)
  rcases ((ice_haze bG bF hj).mp hx).1 with w|w
  · exact K.smoothTransition.one_of_one_le
      ((one_le_div d).mpr (sub_le_sub_right w _))
  · apply K.smoothTransition.one_of_small
    rw [one_sub_div d.ne', sub_sub_sub_cancel_right]
    exact (w.div (low_laneLow_sub bG bF g)).mono (sub_self _).ge

theorem iceTaper_one (hx : x ∈ b.Ice j) (zlo : -wallUnit ≤ z x) :
    b.iceTaper i j x = 1 := by
  rw [Ticks.iceTaper, iceGate_one bG bF hj h g hx, one_mul]
  have l : -1 ≤ z x / wallUnit :=
    (le_div_iff₀ wallUnit_pos).mpr (by rwa [neg_one_mul])
  exact K.smoothTransition.one_of_one_le (le_trans (by norm_num) (add_le_add_right l 2))

omit hj g in
include hi in
theorem iceTaper_zero (hx : x ∉ b.Ice i) : b.iceTaper i j x = 0 := by
  rcases le_total (srad x) (b.laneLow i) with a|a
  · rw [Ticks.iceTaper, iceGate_zero bG h a, zero_mul]
  have l : z x < -(8 * wallUnit) :=
    not_le.mp fun w => hx ((ice_haze bG bF hi).mpr ⟨.inl a,.inl w⟩)
  have d : 2 + z x / wallUnit ≤ 0 := by
    rw [← neg_mul, ← div_lt_iff₀ wallUnit_pos] at l
    exact (add_le_add_right l.le _).trans (by norm_num)
  rw [Ticks.iceTaper,K.smoothTransition.zero_of_nonpos d,mul_zero]

variable [SpoolTheory] [ArcTheory] [ElemTheory]
include hi hr

theorem hem_iceGate (he : e ∈ Icc (-1) 1) :
    Hem (Mesh.wall r (b.Ice e)).pad (b.Ice i) 0 (b.iceGate i j) := by
  have d := ((belt_ice bG bF hr he).fringe_srad.sub (.const (price_laneLow bG hi))).div
    (.const ((price_laneLow bG hj).sub (price_laneLow bG hi))) (fun _ _ =>
      low_laneLow_sub bG bF g)
  refine ⟨(d.mono (sub_self _).ge).smoothTransition,fun hx hn => iceGate_zero bG h ?_⟩
  exact not_lt.mp fun w => hn ((ice_haze bG bF hi).mpr
    ⟨.inl w.le,((ice_haze bG bF he).mp hx).2⟩)

theorem hem_iceTaper :
    Hem (Mesh.wall r univ).pad (b.Ice i) 0 (b.iceTaper i j) := by
  have d := (hem_iceGate bG bF hi hj h g hr hi).toFringe.mul (fringe_outer hr)
  refine .of_cut_lift ((d.mono (zero_add _).ge).restrict
    (fun _ hi => ⟨hi.plot,fun _ ht => (hi.maps ht).2⟩))
    (sat_ice bG bF hr hi).still (fun _ _ => iceTaper_zero bG bF hi h) ?_
  exact ((((lifts_srad .id).sub (.const _)).div (.const _) (fun _ _ =>
    (sub_pos.mpr (laneLow_lt bG h)).ne')).smoothTransition).mul
    (((LiftsOn.const _).add
      ((lifts_z .id).div (.const _) (fun _ _ => wallUnit_pos.ne'))).smoothTransition)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
