module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.SolutionsFromReducedData
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.PrimitiveFormOfEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DirectionalDerivative


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gauge.Read

open Analysis.AsymptoticField Set ThroughLayer FiberEquations ExteriorPotential
open ContinuationToEmission
open scoped FastPack FastEnds
variable [Scale]

variable (s : Segment)

section Cache

variable {s}

-- Stack superclass shortcut in calculations.
scoped instance [PagesTheory] : (page s).Sound := inferInstance

end Cache

local macro "P" : term => `(page s)

section
section
variable (f g : Sheet s.tile)

lemma play_one : play s 1 = 1 := by
  simp only [play, ContinuousLinearMap.comp_apply, Deck.play_one, TrigonometricField.pull_one]

lemma play_mul : play s (f * g) = play s f * play s g := by
  simp only [play, ContinuousLinearMap.comp_apply, Deck.play_mul, TrigonometricField.pull_mul]

lemma play_star : play s (star f) = star (play s f) := by
  simp only [play, ContinuousLinearMap.comp_apply, Deck.play_star, TrigonometricField.pull_star]

lemma play_sq : play s (f ^ 2) = (play s f) ^ 2 := by simp only [sq, play_mul]

lemma play_two_mul : play s (2 * f) = 2 * play s f := by simp only [two_mul, map_add]

lemma norm_play : ‖play s f‖ ≤ ‖f‖ :=
  (TrigonometricField.norm_pull_le (plain_maps s) _).trans (Deck.norm_play_le ..)

private lemma pd_base (v : Face) :
    TrigonometricField.pd v (play s f) = TrigonometricField.pull (plain_maps s)
      (TrigonometricField.pd (v, 0) (s.tile.deckS.play f)) :=
  TrigonometricField.pd_pull _ _ _ (plain v) (fun _ _ => (HasRegularDerivAlongAt.id.clm plain).eqn)

lemma dx_play : (P).dx (play s f) = play s (Packet.dz f) := by
  refine (pd_base s f Face.ex).trans (congrArg _ ?_)
  exact (Deck.play_pd _ rfl rfl rfl _).symm

lemma da_play : (P).da (play s f) = play s (Packet.da f) := by
  refine (pd_base s f Face.ea).trans (congrArg _ ?_)
  exact (Deck.play_da _ rfl rfl rfl _).symm

lemma dt_play : (P).dt (play s f) = play s (Packet.dt f + U • Packet.dz f) := by
  have eq : ((1 : 𝓡), U) = Frame.et + U • (Frame.ez : 𝓡 × 𝓡) := by
    change (_, _) = (1, 0) + U • ((0, 1) : 𝓡 × 𝓡)
    ext <;> simp
  have e : Packet.pd (1, U) f = Packet.dt f + U • Packet.dz f := by
    rw [eq, Packet.pd_add_dir, Packet.pd_smul_dir]
  rw [← e]
  refine (pd_base s f et).trans (congrArg _ ?_)
  exact (Deck.play_pd _ rfl rfl rfl _).symm

end

abbrev Volume := s.tile.physS.FVol

variable (f g : Volume s)

lemma trim_one : trim s 1 = 1 := funext fun _ => funext fun _ => TrigonometricField.pull_one _

lemma trim_mul : trim s (f * g) = trim s f * trim s g :=
  funext fun _ => funext fun _ => TrigonometricField.pull_mul ..

lemma trim_add : trim s (f + g) = trim s f + trim s g :=
  funext fun _ => funext fun _ => map_add (TrigonometricField.pull (plainQ_maps s)) _ _

lemma trim_sub : trim s (f - g) = trim s f - trim s g :=
  funext fun _ => funext fun _ => map_sub (TrigonometricField.pull (plainQ_maps s)) _ _

lemma trim_neg : trim s (-f) = -(trim s f) :=
  funext fun _ => funext fun _ => map_neg (TrigonometricField.pull (plainQ_maps s)) _

lemma trim_two_mul : trim s (2 * f) = 2 * trim s f := by simp only [two_mul, trim_add]

lemma trim_add' : trim s (fun b i => f b i + g b i) = trim s f + trim s g :=
  trim_add ..

lemma trim_sub' : trim s (fun b i => f b i - g b i) = trim s f - trim s g :=
  trim_sub ..

lemma trim_mul' : trim s (fun b i => f b i * g b i) = trim s f * trim s g :=
  trim_mul ..

lemma trim_sq' : trim s (fun b i => f b i ^ 2) = trim s f ^ 2 := by
  simp only [sq, trim_mul']

lemma trim_one' : trim s (fun _ _ => 1) = 1 := trim_one s

lemma trim_two' : trim s (fun _ _ => 2) = 2 := by
  simp only [← one_add_one_eq_two, trim_add', trim_one']

private lemma pd_trim (b i) (v : Lane) :
    TrigonometricField.pd v (trim s f b i) =
      TrigonometricField.pull (plainQ_maps s) (TrigonometricField.pd (plainQ v) (f b i)) :=
  TrigonometricField.pd_pull _ _ _ (plainQ v) (fun _ _ => (HasRegularDerivAlongAt.id.clm plainQ).eqn)

lemma trim_dz : trim s (fun b i => TrigonometricField.dz (f b i)) = (P).dxL (trim s f) := by
  funext b i
  rw [page, fld_dxL, pd_trim]
  rfl

lemma trim_da : trim s (fun b i => Motion.da (f b i)) = (P).daL (trim s f) := by
  funext b i
  rw [page, fld_daL, pd_trim]
  rfl

lemma trim_dq : trim s (fun b i => Motion.dq (f b i)) = (P).dq (trim s f) := by
  funext b i
  rw [page, fld_dq, pd_trim]
  rfl

lemma trim_dt : trim s (fun b i => TrigonometricField.dt (f b i)) =
    (P).dtL (trim s f) - (U • 1) * (P).dxL (trim s f) := by
  have eq : ((et, 0), 0) = Frame.et + U • (Frame.ez : Lane) := by
    change (_, _) = ((((1, 0), 0), 0), 0) + U • (((((0, 1), 0), 0), 0) : Lane)
    ext <;> simp
  rw [eq_sub_iff_add_eq]
  funext b i
  simp only [Pi.add_apply, Pi.smul_apply, smul_mul_assoc, one_mul]
  rw [page, fld_dtL, eq, TrigonometricField.pd_add_dir,
    TrigonometricField.pd_smul_dir, fld_dxL, pd_trim _ _ _ _ Frame.et]
  rfl

lemma trim_eqF {x} (hx : x ∈ s.flimsy.dom) :
    OverCell.EqF x (plain x) (trim s f) f :=
  fun b i _ hy _ hq => trim_apply s f b i ⟨⟨hx, hy⟩, hq⟩

lemma trim_mount : trim s (mountF f) = (P).mount (trim s f) := by
  funext b i
  apply TrigonometricField.ext
  rintro ⟨⟨x, y⟩, q⟩ h
  rw [trim_apply s _ b i h]
  exact ((trim_eqF s f h.1.1).mountF h.1.1 ((plain_maps s).mapsTo h.1.1) b i _ h.1.2 _ h.2).symm

lemma pull_total :
    TrigonometricField.pull (plain_maps s) (totalF f) = (P).total (trim s f) :=
  TrigonometricField.ext fun _ h => (TrigonometricField.pull_apply _ _ h).trans
    ((trim_eqF s f h).totalF h ((plain_maps s).mapsTo h)).symm

lemma trim_lift (k) :
    trim s (liftF k) = (P).lift (TrigonometricField.pull (plain_maps s) k) := by
  funext b i
  apply TrigonometricField.ext
  rintro ⟨⟨x, y⟩, q⟩ h
  rw [trim_apply s _ b i h]
  have t : plainQ ((x, y), q) ∈ s.tile.physS.qSlab.dom :=
    ⟨⟨⟨h.1.1, trivial⟩, h.1.2⟩, h.2⟩
  change _ = liftF _ _ _ _
  simp only [liftF_apply, TrigonometricField.fst_apply _ t, TrigonometricField.fst_apply _ t.1,
    TrigonometricField.fst_apply _ h, TrigonometricField.fst_apply _ h.1,
      TrigonometricField.pull_apply _ _ h.1.1]
  rfl

lemma ev (x) (k) : (P).ev x k = k x := TrigonometricField.ev_apply ..

lemma lev (x b i y q) (k) : (P).lev x b i y q k = k b i ((x, y), q) :=
  (fld_lev ..).trans (TrigonometricField.ev_apply ..)

variable (r : Set (𝓡 × 𝓡))

lemma subset_dom : over s r ⊆ (P).dom := fun _ h => h.1

lemma hidden : (∀ b i, Hidden r (f b i)) ↔ (P).Layer (over s r) (trim s f) 0 := by
  constructor
  · intro h x hx b i y hy q hq
    rw [map_zero, lev, trim_apply (x := ((x, y), q)) s _ b i ⟨⟨hx.1, hy⟩, hq⟩]
    exact h b i _ hx.1.1 hx.2 _ _ hy _ hq
  · intro h b i x hx hr θ y hy q hq
    have d : (x, θ) ∈ over s r := ⟨⟨hx, trivial⟩, hr⟩
    specialize h _ d b i _ hy _ hq
    rw [map_zero, lev, trim_apply (x := (((x, θ), y), q)) s _ b i ⟨⟨d.1, hy⟩, hq⟩] at h
    exact h

lemma invisible (k : Sheet s.tile) :
    Invisible r k ↔ (P).Base (over s r) (play s k) 0 := by
  constructor
  · intro h x hx
    rw [map_zero, ev, play_apply s _ hx.1]
    exact h _ hx.1.1 hx.2 _
  · intro h x hx hr θ
    have d : (x, θ) ∈ over s r := ⟨⟨hx, trivial⟩, hr⟩
    specialize h _ d
    rw [map_zero, ev, play_apply s _ d.1] at h
    exact h

end

/-!
## Cylindrical wall

Near the focus the axial coordinate really is `z - U t`.
-/

section

open HarmonicTransfer.Frame

lemma surface_Z {x} (hx : x ∈ s.flimsy.dom) (hz : ‖x.1.2‖ ≤ scalePowerNorm 0.2) :
    (surface s).Z x = ((x.1.2 - U * x.1.1 : 𝓡) : 𝓒) := by
  have hp : 0 < ns 1 := cpowN_pos _
  let L := (z - U • t : Face →L[𝓡] 𝓡)
  have m : |L x| ≤ 3 * ns 1 / 8 := by
    refine (col_abs_lt (by positivity) ?_).le
    have ht := Segment.norm_le (s := s) hx.1.1
    exact (um_sub hz ((norm_mul_le ..).trans
      ((mul_le_mul_of_nonneg_left ht (norm_nonneg U)).trans (by tfast)))).trans_lt (by tfast)
  refine (TrigonometricField.build_apply (f := fun y => csaw (ns 1) (L y)) ⟨?_, ‖ns 1‖, ?_⟩ hx).trans
    (congrArg _ (csaw_eq hp m))
  · exact ((regular_csaw hp).after (RegularOn.id.clm L)).ofReal
  · intro y _
    refine ((cjet_csaw hp _).comp_linear L (fun v hv => ?_)).ofReal
    exact um_sub (hv.1.2.width.trans (by tfast)) ((norm_mul_le ..).trans
      ((mul_le_mul_of_nonneg_left hv.1.1.width (norm_nonneg U)).trans (by tfast)))

structure Straight (r : Set (𝓡 × 𝓡)) : Prop where
  dt : (page s).Base (over s r) ((page s).dt (surface s).Z) 0
  dx : (page s).Base (over s r) ((page s).dx (surface s).Z) 1
  da : (page s).Base (over s r) ((page s).da (surface s).Z) 0

section
variable {s} {c : State s.tile} {a q times r} [Vacuum]

lemma straight (bg : Background s c a q times r) : Straight s r := by
  have pd (v : Face) (x) (hx : x ∈ over s r) :
      (page s).ev x (TrigonometricField.pd v (surface s).Z) = ((v.1.2 - U * v.1.1 : 𝓡) : 𝓒) := by
    rw [ev, TrigonometricField.pd_apply _ _ hx.1]
    let L := (z - U • t : Face →L[𝓡] 𝓡)
    have eq : EqOn (surface s).Z (fun y => (L y : 𝓒)) (over s r) :=
      fun _ h => surface_Z s h.1 (bg.near h)
    exact (dirDerivWithin_congr_open bg.patch hx eq v).trans
      (HasRegularDerivAlongAt.id.clm L).ofReal.eqn
  constructor
  · intro x hx
    rw [map_zero]
    refine (pd et x hx).trans ?_
    simp
  · intro x hx
    rw [map_one]
    refine (pd Face.ex x hx).trans ?_
    simp
  · intro x hx
    rw [map_zero]
    refine (pd Face.ea x hx).trans ?_
    simp

lemma patch (bg : Background s c a q times r) : (page s).Patch (over s r) :=
  ⟨bg.patch, subset_dom ..⟩
end

end

variable (r : Set (𝓡 × 𝓡))

local macro "W" : term => `(surface s)
local macro "L" : term => `(Page.Layer (page s) (over s r))
local macro "B" : term => `(Page.Base (page s) (over s r))

section

lemma surface_R : (W).R = 1 := rfl
lemma surface_nr : (W).nr = 1 := rfl
lemma surface_nz : (W).nz = 0 := rfl

lemma base_r (h) : (W).r h = 1 + h := congrArg _ (mul_one _)

lemma base_z (h) : (W).z h = (W).Z := by
  simp only [Wall.z, surface_nz, mul_zero, add_zero]

variable [PagesTheory]

lemma layer_wall : (P).wall W = .mk 1 ((P).lift (W).Z) 1 0 := by
  simp only [Page.wall, Wall.via, surface_R,
    surface_nr, surface_nz, Page.lift_one, map_zero]

lemma layer_r (h) : (P).r W h = 1 + h := by
  rw [Page.r, layer_wall]
  change 1 + h * 1 = _
  rw [mul_one]

lemma layer_z (h) : (P).z W h = (P).lift (W).Z := by
  rw [Page.z, layer_wall]
  change _ + h * 0 = _
  rw [mul_zero, add_zero]

variable {s r}

lemma Straight.round (h : Straight s r) : (P).Round (over s r) W where
  R := .of_eq (P).da_one
  Z := h.da
  nr := .of_eq (P).da_one
  nz := .of_eq (map_zero _)

lemma Straight.zx (h : Straight s r) (d) : L ((P).dxL ((P).z W d)) 1 := by
  simp only [layer_z, Page.dxL_lift]
  exact (h.dx.lift (subset_dom ..)).right (P).lift_one

lemma Straight.zt (h : Straight s r) (d) : L ((P).dtL ((P).z W d)) 0 := by
  simp only [layer_z, Page.dtL_lift]
  exact (h.dt.lift (subset_dom ..)).right (map_zero _)

lemma Straight.za (h : Straight s r) (d) : L ((P).daL ((P).z W d)) 0 := by
  simp only [layer_z, Page.daL_lift]
  exact (h.da.lift (subset_dom ..)).right (map_zero _)

lemma zq (s : Segment) (d) :
    (page s).dq ((page s).z (surface s) d) = 0 := by
  rw [layer_z]
  exact (page s).dq_lift _

lemma Straight.jac (h : Straight s r) (d) :
    L (((P).wall W).jac (P).dxL d) (1 + d) := by
  rw [Wall.jac, ← Page.r, layer_r]
  suffices g : L (((P).wall W).g (P).dxL d) 1 from
    (Page.Layer.refl.mul g).right (mul_one _)
  rw [layer_wall]
  change L (1 * ((P).dxL ((P).lift (W).Z) + d * (P).dxL 0) - 0 * _) 1
  simp only [map_zero, mul_zero, add_zero, one_mul, zero_mul, sub_zero, ← layer_z s d]
  exact h.zx d

end

/-!
## Volume coordinate and height

On the cylinder, volume is computed using body area
$(1+h)^2/2$. This is also uniqueness in the reverse
direction from volume and the outer height.
-/

variable {s r} {c : State s.tile} {a : Base s.tile} {q : Side → TracePair s.tile}
  {times : Set 𝓡}

lemma two_y (h : c.Valid a) (e) :
    ‖2 * c.wall.y a e - 1‖ ≤ Real.exp (-0.30) := by
  rw [← ExteriorPotential.two_mul_half, ← mul_sub, two_mul]
  exact um_add (h.wall e) (h.wall e)

omit [Scale] in
lemma rim_lt : Real.exp (-0.30) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
omit [Scale] in
lemma height_lt : Real.exp (-0.20) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

lemma rad_sq (h : c.Valid a) (e) : (rad s c a e) ^ 2 = 2 * c.wall.y a e :=
  Cub.sq_sqrt ((two_y h e).trans_lt rim_lt)

lemma rad_sub_one (h : c.Valid a) (e) :
    ‖rad s c a e - 1‖ ≤ Real.exp (-0.30) :=
  (Cub.norm_sqrt_sub_one ((two_y h e).trans_lt rim_lt)).trans (two_y h e)

lemma two_Y (h : c.Valid a) :
    ‖2 * trim s c.Y - 1‖ ≤ Real.exp (-0.20) := by
  rw [← trim_two_mul, ← trim_one s, ← trim_sub]
  refine norm_le_of_strip fun b i => ?_
  exact (TrigonometricField.norm_pull_le (plainQ_maps s) _).trans (h.layer b i)

lemma square (h : c.Valid a) : (1 + height s c) ^ 2 = 2 * trim s c.Y := by
  rw [height, add_sub_cancel]
  exact Cub.sq_sqrt ((two_Y h).trans_lt height_lt)

lemma small (h : c.Valid a) : ‖height s c‖ ≤ Real.exp (-0.20) :=
  (Cub.norm_sqrt_sub_one ((two_Y h).trans_lt height_lt)).trans (two_Y h)

variable [Vacuum]

lemma rim_small (h : c.Valid a) (q e) :
    ‖(rim s c a q e).h‖ ≤ Real.exp (-0.30) :=
  (norm_play s _).trans (rad_sub_one h e)

lemma rim_r (s : Segment) (c : State s.tile) (a q e) :
    1 + (rim s c a q e).h = play s (rad s c a e) := by
  change 1 + play s (_ - 1) = _
  simp only [map_sub, play_one, add_sub_cancel]

lemma rim_sq (h : c.Valid a) (q e) :
    (1 + (rim s c a q e).h) ^ 2 = play s (2 * c.wall.y a e) := by
  simp only [rim_r, ← play_sq, rad_sq h]

variable (bg : Background s c a q times r)
include bg

lemma N : play s c.wall.N = (P).total (trim s c.m) := by
  rw [← pull_total, ← bg.moments.N]; rfl

lemma J : play s c.wall.J = (P).total (trim s c.j) := by
  rw [← pull_total, ← bg.moments.J]; rfl

lemma G : play s c.wall.G = (P).total (trim s c.g) := by
  rw [← pull_total, ← bg.moments.G]; rfl

lemma y_inner : play s (c.wall.y a .inner) =
    play s (c.wall.y a .outer) - (P).total (trim s c.m) := by
  rw [← N bg, ← map_sub]
  rfl

lemma body_Y :
    trim s c.Y = (P).lift (play s (c.wall.y a .inner)) + (P).mount (trim s c.m) := by
  rw [bg.Y, ContinuationToEmission.area, trim_add,
    trim_lift, map_sub, pull_total, trim_mount, y_inner bg]
  rfl

variable [PagesTheory]

/-- Derivative of area along the fiber. -/
lemma dq_Y : (P).dq (trim s c.Y) = (P).pitch * trim s c.m := by
  rw [body_Y bg, Page.dq_primitive]

lemma joins_sq :
    (P).Joins (over s r) ((1 + (rim s c a q .inner).h) ^ 2)
      ((1 + height s c) ^ 2) ((1 + (rim s c a q .outer).h) ^ 2) := by
  have j := Page.joins_primitive (subset_dom s r) (play s (c.wall.y a .inner)) (trim s c.m)
  rw [← body_Y bg, y_inner bg, sub_add_cancel, ← y_inner bg] at j
  simp only [rim_sq bg.valid, square bg.valid, play_two_mul]
  simpa only [two_mul] using j.add j

lemma short :
    (P).Short (over s r) (rim s c a q .inner).h (height s c) (rim s c a q .outer).h :=
  Page.short_of_norm ((rim_small bg.valid ..).trans_lt rim_lt)
    ((small bg.valid).trans_lt height_lt)
    ((rim_small bg.valid ..).trans_lt rim_lt)

omit bg [Vacuum] [PagesTheory] in
private lemma sq_inj {A : Type} [Ring A] {x y : A} {f g : A →+* 𝓒}
    (hx : ‖f x‖ < 1) (hy : ‖g y‖ < 1)
    (eq : f ((1 + x) ^ 2) = g ((1 + y) ^ 2)) : f x = g y :=
  Cub.sq_inj hx hy (by simpa only [map_pow, map_add, map_one] using eq)

lemma joins :
    (P).Joins (over s r) (rim s c a q .inner).h (height s c) (rim s c a q .outer).h :=
  Page.joins_of_link fun _ hx u v l =>
    sq_inj ((short bg).site hx u) ((short bg).site hx v) ((joins_sq bg).link hx l)

omit bg [Vacuum] [PagesTheory] in
/-- Chain rule between area and radius. -/
lemma area_derivative {A : Type} [NormedCommRing A] [NormedAlgebra 𝓒 A]
    {x y : A} (eq : x ^ 2 = 2 * y) (d : A →L[𝓒] A)
    (leib : ∀ f g, d (f * g) = d f * g + f * d g) :
    d y = x * d x := by
  apply smul_right_injective A (by norm_num : (2 : 𝓒) ≠ 0)
  beta_reduce
  rw [two_smul, ← map_add, ← two_mul, ← eq, sq, leib, two_smul, mul_comm (d x)]

lemma volume :
    L (((P).wall W).jac (P).dxL (height s c) * (P).dq (height s c))
      ((P).pitch * trim s c.m) := by
  have j := (straight bg).jac (height s c)
  rw [← dq_Y bg, area_derivative (square bg.valid) (P).dq (P).dq_mul,
    map_add, Page.dq_one, zero_add]
  exact j.mul .refl

omit bg [Vacuum] in
private lemma unique_outer {i j f g o}
    (h : (P).Joins (over s r) i f o)
    (k : (P).Joins (over s r) j g o)
    (d : L ((P).dq f) ((P).dq g)) :
    L f g := by
  have k' := k.add (Page.joins_lift (subset_dom s r) (i - j))
  rw [add_sub_cancel] at k'
  obtain ⟨l, b⟩ := h.unique (subset_dom ..) k' (by
    simp only [map_add, Page.dq_lift, add_zero]
    exact d)
  have e := b.symm.sub (show B o o from .refl)
  rw [add_sub_cancel_left, sub_self] at e
  exact (l.trans (Page.Layer.refl.add (e.lift (subset_dom ..)))).right (by rw [map_zero, add_zero])

variable {S : s.Tale} (kn : Known s c a q r S)
include kn

private lemma same_square :
    L ((1 + S.film.h) ^ 2) ((1 + height s c) ^ 2) := by
  have e : B _ _ := kn.outer.right (rim_sq bg.valid q .outer).symm
  refine unique_outer (((Page.Joins.one.add kn.laws.mech.height).pow 2).congr .refl .refl e)
    (joins_sq bg) ?_
  rw [square bg.valid, two_mul, map_add, dq_Y bg, sq, Page.dq_mul, map_add, Page.dq_one,
    zero_add, mul_comm ((P).dq _)]
  have v := kn.laws.mech.vol.trans (Page.Layer.refl.mul kn.m)
  have u := (((straight bg).jac S.film.h).symm.mul Page.Layer.refl).trans v
  exact u.add u

lemma same_height : L S.film.h (height s c) := by
  intro x hx b i y hy z hz
  refine sq_inj ?_ ?_ (same_square bg kn x hx b i y hy z hz)
  · rw [lev]; exact (kn.branch hx b i _ hy _ hz).1
  · exact ((P).norm_lev_le ..).trans_lt ((small bg.valid).trans_lt height_lt)

lemma same_rim (e) : B (S.rim e).h (rim s c a q e).h := by
  have j := kn.laws.mech.height.congr .refl (same_height bg kn) .refl
  cases e
  · exact j.inner (joins bg)
  · exact j.outer (joins bg)

lemma same_v : L S.film.v (trim s (c.field .v)) := by
  have e := (Page.Layer.mul (same_square bg kn).symm .refl).trans kn.angular
  rw [trim_mul, trim_two_mul, square bg.valid] at e
  have u := near_unit ((two_Y bg.valid).trans_lt height_lt)
  intro x hx b i y hy z hz
  specialize e x hx b i y hy z hz
  simp only [map_mul] at e
  exact mul_left_cancel₀ (u.map ((P).lev x b i y z)).ne_zero e

end HarmonicTransfer.Gauge.Read

end

end OAI.MathematicalPhysics.NavierStokes
