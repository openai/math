module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Tune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Helm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Twin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The boost

Reflecting proof (ADS G-end), monophonic response.
In this file: internal transport geometry and its estimates, in
preparation for inverting waves on legs. We work with Euler-scaled
derivatives along the optical rays. We find frames in which:

* the connection along Euler (`bank`) is tiny;
* also, after a radial rescaling, the divergence term in transport
  is eliminated up to a tiny error (`foam`).

Thus for the covariant wave transport in either tensor rank needed,
we can precondition in the graded algebra to get just Euler derivative
plus a tiny coefficient. See `Bearing`. This does not require having
good metric derivative bounds in the exterior.

The key input, among the optical rules for the `Wire`, is control
of the normalized screen Gram including one Euler derivative. To
exploit this we boost the frame very far in the null direction: then
the connection off the screen is tiny by crude estimates and
exact null relations.

# Covariant calculation on a null ray

Reflecting proof (ADS G-end). The optical Hessian and a screen
basis. Pointwise lemma: the screen connection along rays is controlled
by the Euler derivative of screen Gram. Also needed is the corresponding
formula for optical Hessian itself (to control divergence).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Filter
open scoped Matrix
open scoped FastAdd

open EE.Spot
variable [Zoom]

abbrev Table := Matrix (Fin 4) (Fin 4) K

/-- Christoffel, one derivative index fixed. -/
def tooth (g : X → Table) (x : X) (i : Fin 4) : Table :=
  Matrix.of fun j k => christ g x j i k

/-- Connection on vectors, along v. -/
def hub (g : X → Table) (x v : X) : Table :=
  ∑ i, v i • tooth g x i

/-- Covariant derivative. -/
def adv (g : X → Table) (x v : X) (w : X → X) : X :=
  difZ w x v + hub g x v *ᵥ w x

/-- Hessian if m is the gradient. -/
def shape (g : X → Table) (m : X → X) (x : X) : Table :=
  Matrix.of (nablaCov g m x)

variable {x : X} {g : X → Table} {m w : X → X}

theorem hub_smul (g : X → Table) (x : X) (a : K) (v : X) :
    hub g x (a • v) = a • hub g x v := by simp [hub, Finset.smul_sum, smul_smul]

variable [ArcTheory]

section
variable {R : Type} [AddCommGroup R] [Module K R] [Prices R] [Arcs R] [Cart R]
variable {ι κ : Type} [Finite ι] [Finite κ]

theorem dv_eq {f : X → ι → R} (hf : HolAt f x) (i : Fin 4) :
    dv f x i = difZ f x (Pi.single i 1) :=
  funext fun j => hf.difZ_linear (LinearMap.proj j) _

theorem dm_eq {f : X → Matrix ι κ R} (hf : HolAt f x) (i : Fin 4) :
    dm f x i = difZ f x (Pi.single i 1) :=
  Matrix.ext fun j k => hf.difZ_linear (Matrix.entryLinearMap K R j k) _

end

theorem adv_scale {f : X → K} (hf : HolAt f x) (hw : HolAt w x) (v : X) :
    adv g x v (fun y => f y • w y) =
      difZ f x v • w x + f x • adv g x v w := by
  unfold adv
  rw [hf.difZ_smul hw, Matrix.mulVec_smul, add_assoc, smul_add]

theorem adv_smul (hw : HolAt w x) (a : K) (v : X) :
    adv g x (a • v) w = a • adv g x v w := by
  unfold adv
  rw [hw.difZ_dir_smul, hub_smul, Matrix.smul_mulVec, smul_add]

theorem shape_dir (hm : HolAt m x) (v : X) :
    v ᵥ* shape g m x =
      difZ m x v - (hub g x v)ᵀ *ᵥ m x := by
  rw [Matrix.vecMul_eq_sum, dif_sum hm, hub, Matrix.transpose_sum,
    Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.transpose_smul, Matrix.smul_mulVec, ← smul_sub, ← dv_eq hm]
  rfl

/-- Metric hypotheses near a point. -/
structure Hull (g : X → Table) (x : X) : Prop where
  hol : HolAt g x
  symm : ∀ᶠ y in nhdsZ x, (g y).IsSymm
  inv : IsUnit (g x).det

namespace Hull

variable (h : Hull g x)
include h

omit [ArcTheory] in
theorem metric : EE.IsMetric (g x) := ⟨mem_of_mem_nhdsZ (S:={y|(g y).IsSymm}) h.symm, h.inv⟩

omit [ArcTheory] in
theorem swap (v w : X) : v ⬝ᵥ g x *ᵥ w = w ⬝ᵥ g x *ᵥ v :=
  swap_pair h.metric.isSymm v w

omit [ArcTheory] in
theorem dm_symm (i) : (dm g x i).IsSymm :=
  Matrix.ext fun j k => difZ_congr (h.symm.mono fun _ hs => hs.apply j k) _

omit [ArcTheory] in
theorem torsion (u v : X) : hub g x u *ᵥ v = hub g x v *ᵥ u := by
  funext i
  simp only [hub, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply]
  simp only [smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]

  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  simp only [tooth, Matrix.of_apply, christ]
  rw [EE.christ_symm _ h.dm_symm]
  ring

theorem compat (v : X) :
    difZ g x v = (hub g x v)ᵀ * g x + g x * hub g x v := by
  rw [dif_sum h.hol, hub, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← dm_eq h.hol, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  ext j k
  rw [h.metric.eq_sum_christ h.dm_symm, Finset.sum_add_distrib, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  simp only [tooth, Matrix.transpose_apply, Matrix.of_apply, christ]
  simp only [mul_comm]

theorem lower (hm : HolAt m x) (v : X) :
    HasDifZ (fun y => g y *ᵥ m y) x v
      ((hub g x v)ᵀ *ᵥ (g x *ᵥ m x) + g x *ᵥ adv g x v m) := by
  refine ((h.hol.hasDifZ v).bilinear (hm.hasDifZ v) (Matrix.mulVecBilin K K)).congr_value ?_
  change difZ g x v *ᵥ _ + g x *ᵥ _ = _
  rw [h.compat, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    adv, Matrix.mulVec_add]
  abel

theorem rule (hm : HolAt m x) (hw : HolAt w x) (v : X) :
    difZ (fun y => m y ⬝ᵥ g y *ᵥ w y) x v =
      m x ⬝ᵥ g x *ᵥ adv g x v w + w x ⬝ᵥ g x *ᵥ adv g x v m := by
  refine ((hm.hasDifZ v).bilinear (h.lower hw v) (dotProductBilin K K)).difZ.trans ?_
  change difZ m x v ⬝ᵥ _ + m x ⬝ᵥ (_ + _) = _
  rw [dotProduct_add, Matrix.dotProduct_mulVec (m x) (_ᵀ), Matrix.vecMul_transpose,
    h.swap (w x)]
  unfold adv
  rw [add_dotProduct]
  abel

theorem sym_shape {u : X → K} (hu : HolAt u x) :
    (shape g (ds u) x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, shape, Matrix.of_apply, nablaCov, EE.nablaCov, christ]

  congr 1
  · exact hu.difZ_comm _ _
  · simp_rw [EE.christ_symm _ h.dm_symm _ j i]

end Hull

/-- Data along a ray, hypotheses at x. Here b scales Euler vector
to give the optical gradient w. -/
structure Canal (g : X → Table) (m w e : X → X) (b : X → K) (x : X) : Prop where
  hull : Hull g x
  shape_symm : (shape g m x).IsSymm
  slope : HolAt m x
  ray : HolAt w x
  euler : HolAt e x
  base : HolAt b x
  ne : b x ≠ 0
  scale : ∀ᶠ y in nhdsZ x, w y = b y • e y
  lower : ∀ᶠ y in nhdsZ x, g y *ᵥ w y = m y
  null : ∀ᶠ y in nhdsZ x, w y ⬝ᵥ g y *ᵥ w y = 0

omit [ArcTheory] in
theorem hereZ {P : X → Prop} (h : ∀ᶠ y in nhdsZ x, P y) : P x :=
  mem_of_mem_nhdsZ (S:={y|P y}) h

namespace Canal

variable {e : X → X} {b : X → K} (h : Canal g m w e b x)
include h

theorem shape_mv (v : X) :
    shape g m x *ᵥ v = g x *ᵥ adv g x v w := by
  rw [← Matrix.vecMul_transpose, h.shape_symm.eq, shape_dir h.slope]
  rw [((h.hull.lower h.ray v).congr h.lower).difZ, hereZ h.lower, add_sub_cancel_left]

theorem shape_ray : shape g m x *ᵥ w x = 0 := by
  have z (v : X) : v ⬝ᵥ shape g m x *ᵥ w x = 0 := by
    rw [swap_pair h.shape_symm, h.shape_mv]
    have r := h.hull.rule h.ray h.ray v
    rw [difZ_congr (g:=fun _ => 0) h.null, difZ_const] at r
    linear_combination -r / 2
  funext i; simpa using z (Pi.single i 1)

theorem geodesic : adv g x (e x) w = 0 := by
  have z := h.shape_ray
  rw [h.shape_mv, hereZ h.scale, adv_smul h.ray, Matrix.mulVec_smul,
    smul_eq_zero_iff_right h.ne] at z
  have r := congrArg ((g x)⁻¹ *ᵥ ·) z
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h.hull.inv,
    Matrix.one_mulVec, Matrix.mulVec_zero] at r

/-- In particular applies to a null partner of constant pairing,
or a screen vector. -/
theorem orthogonal {s : X → X} (hs : HolAt s x)
    {q} (hsw : ∀ᶠ y in nhdsZ x, s y ⬝ᵥ g y *ᵥ w y = q) :
    w x ⬝ᵥ g x *ᵥ adv g x (e x) s = 0 := by
  have r := h.hull.rule hs h.ray (e x)
  rwa [difZ_congr (g:=fun _ => q) hsw, difZ_const, h.geodesic,
    Matrix.mulVec_zero, dotProduct_zero, zero_add, eq_comm] at r

theorem adv_ray (v : X) :
    adv g x v w = difZ b x v • e x + b x • adv g x v e := by
  rw [← adv_scale h.base h.euler]
  unfold adv; rw [hereZ h.scale, difZ_congr h.scale]

end Canal

/-- Hypotheses on a screen vector, with r the normalizing radius. -/
structure FinRay (g : X → Table) (w e : X → X) (r : X → K) (x : X)
    (s : X → X) : Prop where
  hol : HolAt s x
  radial : HolAt r x
  ne : r x ≠ 0
  perp : ∀ᶠ y in nhdsZ x, s y ⬝ᵥ g y *ᵥ w y = 0
  bracket : difZ (fun y => r y • s y) x (e x) = difZ e x (r x • s x)

namespace Canal

def beta (e : X → X) (r : X → K) (x : X) : K :=
  (r x)⁻¹ * difZ r x (e x)

variable {e s t : X → X} {b r : X → K}
  (h : Canal g m w e b x)
  (hs : FinRay g w e r x s) (ht : FinRay g w e r x t)
include h hs

omit [ArcTheory] in
theorem perp : s x ⬝ᵥ g x *ᵥ e x = 0 := by
  have z := hereZ hs.perp
  rwa [hereZ h.scale, Matrix.mulVec_smul, dotProduct_smul, smul_eq_zero_iff_right h.ne] at z

theorem commute :
    adv g x (s x) e = beta e r x • s x + adv g x (e x) s := by
  apply smul_right_injective _ hs.ne
  dsimp only
  rw [← adv_smul h.euler, smul_add, smul_smul, beta, ← mul_assoc,
    mul_inv_cancel₀ hs.ne, one_mul, ← adv_scale hs.radial hs.hol]
  unfold adv; rw [h.hull.torsion, hs.bracket]

include ht

/-- Optical Hessian on screen. -/
theorem shape_screen :
    (b x)⁻¹ * (s x ⬝ᵥ shape g m x *ᵥ t x) =
      beta e r x * (s x ⬝ᵥ g x *ᵥ t x) + s x ⬝ᵥ g x *ᵥ adv g x (e x) t := by
  rw [h.shape_mv, h.adv_ray, h.commute ht]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul, h.perp hs, mul_zero, zero_add, inv_mul_cancel_left₀ h.ne]

theorem swap_adv :
    s x ⬝ᵥ g x *ᵥ adv g x (e x) t = t x ⬝ᵥ g x *ᵥ adv g x (e x) s := by
  have z := h.shape_screen hs ht
  rwa [swap_pair h.shape_symm, h.shape_screen ht hs, h.hull.swap (t x) (s x),
    add_right_inj, eq_comm] at z

/-- Connection on screen. -/
theorem screen :
    s x ⬝ᵥ g x *ᵥ adv g x (e x) t =
      (2:K)⁻¹ * difZ (fun y => s y ⬝ᵥ g y *ᵥ t y) x (e x) := by
  rw [h.hull.rule hs.hol ht.hol, h.swap_adv ht hs]; ring

end Canal

theorem dif_along {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : X → A} {u v : X} (hf : HolAt f x) (hm : HasDifZ m x v u) :
    difZ (fun y => difZ f y (m y)) x v =
      difZ f x u + difZ (fun y => difZ f y (m x)) x v := by
  have h := HasDifZ.sum (s:=Finset.univ) (fun i _ => (hm.apply i).smul
    ((hf.holAt_difZ_const (Pi.single i 1)).hasDifZ v))
  refine ((h.congr (hf.eventually.mono fun y hy => (dif_sum hy (m y)).symm)).difZ).trans ?_
  rw [Finset.sum_add_distrib, ← dif_sum hf, hf.difZ_comm v (m x),
    dif_sum (hf.holAt_difZ_const v) (m x)]
  simp_rw [hf.difZ_comm v _]

/-- Push forward two commuting vectors. -/
theorem bracket_push {f a b : X → X} {c}
    (hf : HolAt f x) (hm : HolAt m (f x)) (hw : HolAt w (f x))
    (ha : ∀ᶠ y in nhdsZ x, m (f y) = difZ f y (a y))
    (hb : ∀ᶠ y in nhdsZ x, w (f y) = difZ f y (b y))
    (da : HasDifZ a x (b x) c) (db : HasDifZ b x (a x) c) :
    difZ m (f x) (w (f x)) = difZ w (f x) (m (f x)) := by
  rw [hereZ ha, hereZ hb, ← hm.difZ_comp hf, ← hw.difZ_comp hf,
    difZ_congr ha, difZ_congr hb, dif_along hf da, dif_along hf db, hf.difZ_comm]

end

/-!
# Meromorphic fields

Reflecting proof (ADS G-end). The physical calculation will be away
from the wall, but involves singular coefficients. On this smaller open
set use an algebra of fields with at worst poles along the wall, i.e. which
after multiplication by some power of wall depth extend to the leg algebra.

We now work in two scopes, one full leg and one away from the wall,
with compact or physical metric respectively. In both we prepare
the screen calculations.

-/

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {z : Bobbin} {x : X}

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : Plant Bobbin A}

def away (σ : Bool) (z : Bobbin) (x : X) : Prop :=
  (leg σ).patch z x ∧ Low (s 861) (kZ x)

def Clears (σ : Bool) (f : Plant Bobbin A) (n : ℕ) : Prop :=
  ∃ g, (leg σ).Rich g ∧ ∀ {z x}, away σ z x → g z x = kZ x ^ n • f z x

def Fraction (σ : Bool) (f : Plant Bobbin A) : Prop :=
  ∃ n, Clears σ f n

theorem extend_leg (h : (leg σ).Rich f) : Fraction σ f :=
  ⟨0,f,h,fun _ => by rw [pow_zero, one_smul]⟩

private theorem power (n : ℕ) : (leg σ).Rich (fun _ x => kZ x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.smul depth_crop.rich

theorem Clears.mono {m n : ℕ} (h : Clears σ f m) (le : m ≤ n) : Clears σ f n := by
  obtain ⟨_,hg,e⟩ := h
  exact ⟨_, (power (n-m)).smul hg, fun hx => by
    rw [e hx, smul_smul, ← pow_add, Nat.sub_add_cancel le]⟩

private theorem smaller : disc (s 862) x ⊆ disc (s 840) x :=
  disc_anti (by price [])

theorem depth_diff (hx : (leg σ).patch z x) {y} (hy : y ∈ disc (s 862) x) :
    High (s 861) (kZ y - kZ x) :=
  ((depth_crop.hol hx).price_sub_disc (fun _ ht => depth_crop.price ((leg σ).width hx ht))
    (smaller hy) mem_disc_self (mem_disc.mp hy).price).high (by rw [row_rate]; price [])

theorem away.width (hx : away σ z x) {y} (hy : y ∈ disc (s 862) x) :
    away σ z y :=
  ⟨(leg σ).width hx.1 (smaller hy), by
   simpa using hx.2.add (depth_diff hx.1 hy)⟩

namespace Fraction

theorem hol (h : Fraction σ f) (hx : away σ z x) :
    Hol (f z) (disc (s 862) x) := by
  obtain ⟨n,g,hg,e⟩ := h
  obtain ⟨p,hp⟩ := exists_exact hx.2.ne_zero
  have le : p ≤ s 861 := by zprice [hp,hx.2]
  have hh : Hol (fun y => (kZ y)⁻¹) (disc (s 862) x) :=
    ((depth_crop.hol hx.1).mono smaller).inv (p:=p) fun y hy => by
      simpa using hp.add ((depth_diff hx.1 hy).mono le)
  refine ((hh.pow n).smul ((hg.hol hx.1).mono smaller)).congr (fun y hy => ?_)
  dsimp only
  rw [e (hx.width hy), inv_pow, inv_smul_smul₀ (pow_ne_zero _ (hx.width hy).2.ne_zero)]

theorem add (h : Fraction σ f) (k : Fraction σ g) :
    Fraction σ (fun z x => f z x + g z x) :=
  let ⟨m,hm⟩ := h
  let ⟨n,hn⟩ := k
  let ⟨_,hu,e⟩ := hm.mono (le_max_left m n)
  let ⟨_,hv,d⟩ := hn.mono (le_max_right m n)
  ⟨_,_,hu.add hv, fun hx => by rw [e hx, d hx, smul_add]⟩

theorem coord :
    Fraction σ f ↔ ∀ i, Fraction σ (fun z x => Cart.coord (f z x) i) := by
  constructor
  · rintro ⟨n,g,hg,e⟩ i
    exact ⟨n,_,hg.coord i, fun hx => by rw [e hx, map_smul]; rfl⟩
  intro h
  choose n hn using h
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  choose g hg e using fun i => (hn i).mono (hm (Set.mem_range_self i))
  refine ⟨m,fun z x => Cart.coord.symm (fun i => g i z x),
    Rich.of_coord (fun i => ?_), fun hx => ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply] using hg i
  · apply Cart.coord.injective
    rw [LinearEquiv.apply_symm_apply, map_smul]
    exact funext (fun i => e i hx)

variable {a b : Plant Bobbin K}

theorem mul (ha : Fraction σ a) (hb : Fraction σ b) :
    Fraction σ (fun z x => a z x * b z x) :=
  let ⟨m,_,hu,e⟩ := ha
  let ⟨n,_,hv,d⟩ := hb
  ⟨m+n,_,hu.smul hv,fun hx => by
    rw [e hx, d hx, pow_add]
    simp only [smul_eq_mul]
    ring⟩

theorem dif (ha : Fraction σ a) (v : X) :
    Fraction σ (fun z x => difZ (a z) x v) := by
  obtain ⟨m,u,hu,e⟩ := id ha
  refine ⟨m+m,_, ((power m).smul (hu.dif v)).sub (((power m).dif v).smul hu),
    fun {z x} hx => ?_⟩
  have hh : HolAt (a z) x := ⟨_,ha.hol hx⟩
  have he : u z =ᶠ[nhdsZ x] (fun y => kZ y ^ m • a z y) :=
    mem_of_superset (disc_mem_nhdsZ _) (fun _ hy => e (hx.width hy))
  rw [difZ_congr he, ((power m).holAt hx.1).difZ_smul hh, e hx, pow_add]
  simp only [smul_eq_mul]
  ring

end Fraction

def verge (σ : Bool) : Garden Bobbin where
  patch := away σ
  rate := s 862
  width hx := fun _ hy => away.width hx hy
  Rich := Fraction σ
  hol h := Fraction.hol h
  rich_congr h d :=
    let ⟨m,_,hg,e⟩ := h
    ⟨m,_,hg,fun hx => (d hx) ▸ e hx⟩
  rich_const a := extend_leg (.const a)
  rich_coord := Fraction.coord
  rich_add := Fraction.add
  rich_mul := Fraction.mul
  rich_dif := Fraction.dif

theorem Garden.Crop.verge {p} (hf : (leg σ).Crop p f) : (verge σ).Crop p f :=
  ⟨extend_leg hf.rich,fun hx => hf.price hx.1⟩

theorem depth_inv_crop : (verge σ).Crop (-(s 861 : ℝ)) (fun _ x => (kZ x)⁻¹) :=
  ⟨⟨1,_, Rich.const 1, fun hx => by rw [pow_one, smul_eq_mul, mul_inv_cancel₀ hx.2.ne_zero]⟩,
    fun hx => hx.2.inv⟩

/-- Compact (full leg) and physical (away) calculations. -/
def scope (σ phys : Bool) : Garden Bobbin :=
  bif phys then verge σ else leg σ

def weight (phys : Bool) (x : X) : K := bif phys then kZ x else 1

variable {phys : Bool}

theorem Garden.Crop.scope {p} (hf : (leg σ).Crop p f) : (scope σ phys).Crop p f := by
  cases phys; exact hf; exact hf.verge

theorem Garden.patch.in_leg (hx : (scope σ phys).patch z x) :
    (leg σ).patch z x := by
  cases phys; exact hx; exact hx.1

theorem scope_rate : (scope σ phys).rate ≤ (s 862 : ℝ) := by
  cases phys; exact (show (s 840 : ℝ) ≤ _ by price []); exact le_rfl

theorem weight_crop : (scope σ phys).Crop 0 (fun _ => weight phys) := by
  cases phys; exact .const .one; exact depth_crop.verge

theorem weight_inv_crop :
    (scope σ phys).Crop (-(s 861 : ℝ)) (fun _ x => (weight phys x)⁻¹) := by
  cases phys
  · simp only [weight, Bool.cond_false, inv_one]
    exact .const (Price.one.mono (by price []))
  · exact depth_inv_crop

/-! ## Both metrics and optical vectors -/

def coat (phys : Bool) : Plant Bobbin Table :=
  fun z x => (weight phys x ^ 2)⁻¹ • fabric z x

def runner (σ phys : Bool) : Plant Bobbin X :=
  fun z x => weight phys x ^ 2 • ray σ z x

def lead (σ phys : Bool) : Plant Bobbin K :=
  fun z x => weight phys x ^ 2 * rateU σ z x

theorem coat_crop :
    (scope σ phys).Crop (-(s 862 : ℝ)) (coat phys) := by
  unfold coat
  simp only [mul_inv_rev, sq]
  exact ((weight_inv_crop.mul weight_inv_crop).smul fabric_crop.scope).mono (by price [])

theorem runner_crop :
    (scope σ phys).Crop 0 (runner σ phys) := by
  unfold runner
  simp only [sq]
  exact ((weight_crop.mul weight_crop).smul ray_crop.scope).mono (by simp)

theorem lead_crop :
    (scope σ phys).Crop (-(s 800 : ℝ)) (lead σ phys) := by
  unfold lead
  simp only [sq]
  exact ((weight_crop.mul weight_crop).mul rate_crop.scope).mono (by simp)

theorem lead_inv_crop :
    (scope σ phys).Crop (-(s 862 : ℝ)) (fun z x => (lead σ phys z x)⁻¹) := by
  simp only [lead, sq, mul_inv_rev]
  exact (rate_inv_crop.scope.mul (weight_inv_crop.mul weight_inv_crop)).mono (by price [])

namespace Garden.patch

variable (hx : (scope σ phys).patch z x)
include hx

theorem weight_ne : weight phys x ≠ 0 := by
  cases phys; exact one_ne_zero; exact hx.2.ne_zero

theorem lead_ne : lead σ phys z x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hx.weight_ne) hx.in_leg.rate_ne

theorem coat_symm : (coat phys z x).IsSymm := hx.in_leg.symm.smul _

theorem coat_det : IsUnit (coat phys z x).det := by
  rw [coat, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hx.weight_ne))) hx.in_leg.det

theorem coat_inv : (coat phys z x)⁻¹ = weight phys x ^ 2 • (fabric z x)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [coat, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (pow_ne_zero _ hx.weight_ne),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.in_leg.det)]

theorem runner_low : coat phys z x *ᵥ runner σ phys z x = slope σ z x := by
  rw [coat, runner, Matrix.smul_mulVec, Matrix.mulVec_smul,
    inv_smul_smul₀ (pow_ne_zero _ hx.weight_ne), hx.in_leg.ray_eq]

theorem runner_scale : runner σ phys z x = lead σ phys z x • drive σ z x := by
  rw [runner, hx.in_leg.ray_drive, smul_smul, lead]

theorem runner_null :
    runner σ phys z x ⬝ᵥ coat phys z x *ᵥ runner σ phys z x = 0 := by
  rw [hx.runner_low, runner, dotProduct_comm, dotProduct_smul, hx.in_leg.null, smul_zero]

theorem hull : Hull (coat phys z) x :=
  ⟨coat_crop.holAt hx, (patch_near hx).mono (fun _ hy => hy.coat_symm), hx.coat_det⟩

theorem canal :
    Canal (coat phys z) (slope σ z) (runner σ phys z)
      (drive σ z) (lead σ phys z) x where
  hull := hx.hull
  shape_symm := hx.hull.sym_shape (lens_crop.holAt hx.in_leg)
  slope := slope_crop.holAt hx.in_leg
  ray := runner_crop.holAt hx
  euler := drive_crop.holAt hx.in_leg
  base := lead_crop.holAt hx
  ne := hx.lead_ne
  scale := (patch_near hx).mono fun _ hy => hy.runner_scale
  lower := (patch_near hx).mono fun _ hy => hy.runner_low
  null := (patch_near hx).mono fun _ hy => hy.runner_null

end Garden.patch

theorem coat_inv_crop : (scope σ phys).Crop 0 (fun z x => (coat phys z x)⁻¹) :=
  ((((weight_crop.mul weight_crop).smul inv_crop.scope).mono (by simp)).congr
    (fun hx => by rw [hx.coat_inv, sq]))

theorem coat_basic (z : Bobbin) : coat false z = fabric z := by
  funext x; simp [coat, weight]

/-! ## Screen radius -/

/-- Normalizing radius. -/
def scale (phys : Bool) (x : X) : K :=
  srad x * KSph.factor (ksp x) * (weight phys x)⁻¹

/-- Euler expansion factor. -/
def swell (σ phys : Bool) : Plant Bobbin K :=
  fun z => Canal.beta (drive σ z) (scale phys)

theorem scale_crop :
    (scope σ phys).Crop (-(s 861 : ℝ)) (fun _ => scale phys) :=
  ((radius_crop.scope.mul factor_crop.scope).mul weight_inv_crop).mono (by simp)

theorem scale_inv_crop :
    (scope σ phys).Crop (-(s 800 : ℝ)) (fun _ x => (scale phys x)⁻¹) := by
  simp only [scale, mul_inv_rev, inv_inv]
  exact (weight_crop.mul (factor_inv_crop.scope.mul radius_inv_crop.scope)).mono (by simp)

theorem swell_crop :
    (scope σ phys).Crop (-(s 864 : ℝ)) (swell σ phys) :=
  (scale_inv_crop.mul (scale_crop.along drive_crop.scope)).mono
    (by price [scope_rate (σ:=σ) (phys:=phys)])

namespace Garden.patch

theorem scale_ne (hx : (scope σ phys).patch z x) : scale phys x ≠ 0 :=
  mul_ne_zero (mul_ne_zero hx.in_leg.pos.ne' hx.in_leg.factor_price.ne_zero)
    (inv_ne_zero hx.weight_ne)

/-- Radial formula independent of angle. -/
theorem factor_eq (hx : (row σ k).patch z x) :
    KSph.factor (ksp x) = 2 * (1 + srad x ^ 2)⁻¹ := by
  rw [hx.rad_sq, ← div_eq_mul_inv]; rfl

theorem factor_spun (hx : (row σ k).patch z x) :
    KSph.factor (ksp (spin σ k z x)) = KSph.factor (ksp x) := by
  rw [hx.spun.factor_eq, hx.factor_eq, hx.rot_radius]

variable (hx : (leg σ).patch z x)
include hx

theorem radius_drive : HasDifZ srad x (drive σ z x) (srad x) := by
  refine ((radius_crop.holAt hx).hasDifZ _).congr_value ?_
  rw [difZ_congr ((patch_near hx).mono (fun _ hy => hy.rot_radius.symm)),
    (radius_crop.holAt hx.spun).difZ_comp (spin_rich.holAt hx)]
  erw [dir_drive hx]
  exact hx.spun.radial_radius.difZ.trans hx.rot_radius

theorem compact_swell : swell σ false z x = kZ x := by
  have h := hx.radius_drive
  have ne : 1 + srad x * srad x ≠ 0 := by rw [← sq]; positivity
  have hu := h.mul ((HasDifZ.const (2:K)).mul (((HasDifZ.const (1:K)).add (h.mul h)).inv ne))
  have hd := hu.congr (g:=scale false) ((patch_near hx).mono (fun y hy => by
    simp only [scale, weight, Bool.cond_false, inv_one, mul_one, hy.factor_eq, sq]))
  change _ = KSph.factor (ksp x) - 1
  rw [swell, Canal.beta, hd.difZ, scale, hx.factor_eq, sq]
  simp only [weight, Bool.cond_false, inv_one, mul_one]
  field_simp [ne, hx.pos.ne']
  ring

end Garden.patch

/-! ## Screen vectors -/

/-- Spatial direction in label coordinates, embedded as a spacetime vector. -/
def axis (a : X) : X := ktx 0 (sdir a)

/-- Tangential part of v at the label. -/
def project (a v : X) : X :=
  v - (dt ⬝ᵥ v) • dt - (axis a ⬝ᵥ v) • axis a

/-- The normalized screen displacement. -/
def fin (σ phys : Bool) (v : X) : Plant Bobbin X :=
  fun z x =>
    let a := readout σ z x
    weight phys x •
      ((KSph.factor (ksp a))⁻¹ • difZ (rise σ z) a (project a v))

theorem dot_dt (v : X) : dt ⬝ᵥ v = v 0 := by simp [dt_single]

theorem dt_unit : dt ⬝ᵥ dt = 1 := by simp [dt_single]

theorem axis_perp (a : X) : dt ⬝ᵥ axis a = 0 := by rw [dot_dt, axis, ktx_zero]

theorem project_time (a v : X) : project a v 0 = 0 := by
  simp [project, axis, dt_single]

theorem dot_space (u : KV 3) (v : X) :
    ktx 0 u ⬝ᵥ v = u ⬝ᵥ ksp v := by
  unfold dotProduct; rw [Fin.sum_univ_succ]
  simp only [ktx_zero, ktx_succ, ksp, zero_mul, zero_add]

theorem project_space (a v : X) :
    project a v = ktx 0 (Wire.tang a (ksp v)) := by
  funext i
  refine Fin.cases (by rw [project_time, ktx_zero]) (fun j => ?_) i
  rw [project, axis, dot_space, dotProduct_comm (sdir a), dt_single]
  simp [Wire.tang, ksp, Fin.succ_ne_zero]

theorem Garden.patch.axis_unit (hx : (row σ k).patch z x) :
    axis x ⬝ᵥ axis x = 1 := by
  rw [axis, dot_space, ksp_ktx, ← hx.ray_val]; exact (rayUnit x).2

theorem project_pair (a v w : X) (ha : axis a ⬝ᵥ axis a = 1) :
    project a v ⬝ᵥ project a w = v ⬝ᵥ project a w := by
  have h : axis a ⬝ᵥ dt = 0 := by rw [dotProduct_comm, axis_perp]
  unfold project
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, axis_perp, h, dt_unit, ha]
  ring

theorem axis_crop : (row σ k).Crop 0 (fun _ => axis) :=
  Crop.zero.ktx sdir_crop

variable {v w : X}

theorem project_crop (hv : Price 0 v) :
    (row σ k).Crop 0 (fun _ a => project a v) :=
  (((Crop.const hv).subm (((Crop.const dt_price).dot (.const hv)).smul (.const dt_price))).subm
    ((axis_crop.dot (.const hv)).smul axis_crop)).mono (by simp)

theorem fin_crop (hv : Price 0 v) :
    (scope σ phys).Crop (-(s 840 : ℝ)) (fin σ phys v) :=
  (weight_crop.smul ((factor_inv_crop.smul (spin_crop.along (project_crop hv))).pull true).scope).mono
    (by rw [row_rate]; simp)

/-- Axis at readout label. -/
def mast (σ : Bool) : Plant Bobbin X :=
  fun z x => axis (readout σ z x)

theorem mast_crop : (leg σ).Crop 0 (mast σ) :=
  axis_crop.pull true

def angleVec (v a : X) : X :=
  srad a • project a v

namespace Garden.patch

section
variable (hx : (tag σ).patch z x)
include hx

theorem axis_radial : HasDifZ axis x (dialRad x) 0 := by
  let L : KV 3 →ₗ[K] X := {
    toFun := ktx 0
    map_add' := fun _ _ => by rw [← ktx_add, add_zero]
    map_smul' := fun _ _ => by rw [← ktx_smul, mul_zero]; rfl }
  exact (hx.radial_direction.linear L).congr_value (map_zero L)

theorem angle_radial (v : X) : HasDifZ (angleVec v) x (dialRad x) (angleVec v x) := by
  let L := (dotProductBilin K K).flip v
  have h : HasDifZ (fun y => axis y ⬝ᵥ v) x (dialRad x) 0 :=
    (hx.axis_radial.linear L).congr_value (map_zero L)
  have u : HasDifZ (fun y => project y v) x (dialRad x) 0 := by
    refine ((HasDifZ.const _).sub (h.smul hx.axis_radial)).congr_value ?_
    simp
  exact (hx.radial_radius.smul u).congr_value (by rw [smul_zero, add_zero]; rfl)

theorem dial_angular (v : X) :
    HasDifZ dialRad x (angleVec v x) (angleVec v x) := by
  let L : X →ₗ[K] X := {
    toFun := fun y => ktx 0 (ksp y)
    map_add' := fun _ _ => by rw [← ktx_add, add_zero]; rfl
    map_smul' := fun _ _ => by rw [← ktx_smul, mul_zero]; rfl }
  refine (((HasDifZ.id.linear L).congr ((patch_near hx).mono fun _ hy =>
    (rad_eq hy.pos.ne').symm))).congr_value ?_
  have h : angleVec v x 0 = 0 := by rw [angleVec, Pi.smul_apply, project_time, smul_zero]
  simpa only [h] using! ktx_ksp (angleVec v x)

end

theorem read_twice (hx : (tag σ).patch z x) : readout σ z (rise σ z x) = x := hx.twice

theorem roll_mast (hx : (leg σ).patch z x) : rollD σ (mast σ) z x = 0 :=
  (rollD_read axis_crop.rich hx).trans hx.spun.axis_radial.difZ

variable (hx : (scope σ phys).patch z x)
include hx

theorem fin_angle (v : X) :
    scale phys x • fin σ phys v z x =
      difZ (rise σ z) (readout σ z x) (angleVec v (readout σ z x)) := by
  erw [angleVec, (spin_rich.holAt hx.in_leg.spun).difZ_dir_smul,
    hx.in_leg.rot_radius, fin]
  rw [smul_smul, smul_smul, scale, hx.in_leg.factor_spun]
  field_simp [hx.weight_ne, hx.in_leg.factor_price.ne_zero]; rfl

theorem fin_perp (v : X) :
    fin σ phys v z x ⬝ᵥ coat phys z x *ᵥ runner σ phys z x = 0 := by
  rw [hx.runner_low, dotProduct_comm]
  apply (smul_eq_zero_iff_right hx.scale_ne).mp
  have h := spin_dif_inv hx.in_leg.spun (angleVec v (readout σ z x))
  rw [hx.in_leg.twice] at h
  rw [← dotProduct_smul, hx.fin_angle, hx.in_leg.slope_read]
  erw [h, angleVec, Pi.smul_apply, project_time, smul_zero, mul_zero]

theorem has_label :
    ∃ a, (tag σ).patch z a ∧ rise σ z a = x :=
  ⟨_, hx.in_leg.spun, hx.in_leg.twice⟩

theorem fin_ray (hv : Price 0 v) :
    FinRay (coat phys z) (runner σ phys z) (drive σ z)
      (scale phys) x (fin σ phys v z) where
  hol := (fin_crop hv).holAt hx
  radial := scale_crop.holAt hx
  ne := hx.scale_ne
  perp := (patch_near hx).mono fun _ hy => hy.fin_perp v
  bracket := by
    obtain ⟨a,ha,rfl⟩ := hx.has_label
    refine bracket_push (spin_rich.holAt ha)
      ((scale_crop.smul (fin_crop hv)).holAt hx)
      (drive_crop.holAt hx.in_leg) ?_ ?_
      (ha.angle_radial v) (ha.dial_angular v)
    · filter_upwards [(spin_rich.holAt ha).contAtZ.tendsto.eventually (patch_near hx),
        patch_near ha] with b hy hb
      have he := fin_angle hy v
      rw [hb.read_twice] at he
      exact he
    · filter_upwards [patch_near ha] with b hb
      rw [drive, hb.read_twice]

theorem fin_wire (v : X) :
    fin σ phys v z x =
      weight phys x • Wire.screen σ (ksp v) z.dial z.angle (readout σ z x) := by
  rw [fin, project_space]; rfl

theorem fin_pair (v w : X) :
    fin σ phys v z x ⬝ᵥ coat phys z x *ᵥ fin σ phys w z x =
      Wire.gram σ (ksp v) (ksp w) z.dial z.angle (readout σ z x) := by
  rw [hx.fin_wire, hx.fin_wire, coat, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_smul, smul_smul,
    show weight phys x * _ * weight phys x = 1 by field_simp [hx.weight_ne], one_smul]
  change _ = _ ⬝ᵥ fabric z (rise σ z (readout σ z x)) *ᵥ _
  rw [show rise σ z _ = x from hx.in_leg.twice]

/-- Screen gram near-round. -/
theorem screen_round (hv : Price 0 v) (hw : Price 0 w) :
    Price 1000 (fin σ phys v z x ⬝ᵥ coat phys z x *ᵥ fin σ phys w z x -
      v ⬝ᵥ project (readout σ z x) w) := by
  have ha : (tag σ).patch z (readout σ z x) := hx.in_leg.spun
  rw [hx.fin_pair, ← project_pair _ _ _ ha.axis_unit, project_space, project_space,
    dot_space, ksp_ktx]
  exact ha.iris.gram ha.mem (fun i => hv i.succ) (fun i => hw i.succ)

/-- Connection on screen tiny. -/
theorem screen_adv (hv : Price 0 v) (hw : Price 0 w) :
    Price 1000 (fin σ phys v z x ⬝ᵥ coat phys z x *ᵥ
      adv (coat phys z) x (drive σ z x) (fin σ phys w z)) := by
  rw [hx.canal.screen (hx.fin_ray hv) (hx.fin_ray hw)]
  refine ((show Price 0 (2:K)⁻¹ by zprice []).mul (q:=1000) ?_).mono (by simp)
  obtain ⟨a,ha,rfl⟩ := hx.has_label
  have h := ((fin_crop hv).dot (coat_crop.mulVec (fin_crop hw))).holAt hx
  rw [drive, ha.read_twice, ← h.difZ_comp (spin_rich.holAt ha)]
  have e : (fun b => fin σ phys v z (rise σ z b) ⬝ᵥ coat phys z (rise σ z b) *ᵥ
      fin σ phys w z (rise σ z b)) =ᶠ[nhdsZ a]
      Wire.gram σ (ksp v) (ksp w) z.dial z.angle := by
    filter_upwards [(spin_rich.holAt ha).contAtZ.tendsto.eventually (patch_near hx),
      patch_near ha] with b hy hb
    rw [hy.fin_pair, hb.read_twice]
  rw [difZ_congr e]
  exact ha.iris.gram_euler ha.mem (fun i => hv i.succ) (fun i => hw i.succ)

end Garden.patch

end

/-!
# Matrix fields for the boost

Reflecting proof (ADS G-end). Some matrix algebra, also for fields
in a garden. We take spacetime tables with frame vectors as columns.

-/

section

open ZoomCalc Filter
open scoped Matrix
open scoped FastAdd

open Garden EE.Spot
variable [Zoom] {Z : Type} {D : Garden Z} {p q r : ℝ}
variable {A B : Table}

def unitX (i : Fin 4) : X := Pi.single i 1

theorem unit_price (i) : Price 0 (unitX i) := by
  intro j
  rw [unitX, Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem unit_entry (A : Table) (i j) :
    unitX i ⬝ᵥ A *ᵥ unitX j = A i j := by simp [unitX]

theorem triple_entry (A B C : Table) (i j) :
    (Aᵀ * B * C) i j = (A *ᵥ unitX i) ⬝ᵥ B *ᵥ (C *ᵥ unitX j) := by
  rw [← unit_entry (Aᵀ * B * C), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Square outer product. -/
def dyad (v : X) : Table := Matrix.vecMulVec v v

theorem dyad_mv (v w : X) : dyad v *ᵥ w = (v ⬝ᵥ w) • v := by
  rw [dyad, Matrix.vecMulVec_mulVec]
  exact (op_smul_eq_smul ..)

theorem Garden.Crop.dyad {f : Plant Z X} (hf : D.Crop p f) :
    D.Crop (p+p) (fun z x => dyad (f z x)) :=
  .matrix fun i j => (hf.node i).mul (hf.node j)

/-- Table by action on inputs (intended linear). -/
def columns (f : X → X) : Table :=
  Matrix.of fun i j => f (unitX j) i

theorem columns_unit (f : X → X) (i) : columns f *ᵥ unitX i = f (unitX i) :=
  Matrix.mulVec_single_one _ _

theorem columns_mv {f : X → X} (hf : IsLinearMap K f) (v : X) :
    columns f *ᵥ v = f v := by
  suffices h : (columns f).mulVecLin = hf.mk' f from LinearMap.congr_fun h v
  ext i j
  exact congrFun (columns_unit f i) j

theorem price_dot {v w : X} (hv : Price p v) (hw : Price q w) :
    Price (p+q) (v ⬝ᵥ w) :=
  .sum fun i _ => (hv i).mul (hw i)

theorem price_trace (ha : Price p A) : Price p A.trace :=
  .sum fun i _ => ha i i

theorem Garden.Crop.trace {f : Plant Z Table} (hf : D.Crop p f) :
    D.Crop p (fun z x => (f z x).trace) :=
  .total fun i => hf.at₂ i i

/-- Price of inverse from a bounded approximate inverse. -/
theorem price_inverse (hA : IsUnit A.det) (hB : Price 0 B)
    (hp : 0 < p) (he : Price p (1 - A*B)) : Price 0 A⁻¹ := by
  by_cases h : A⁻¹ = 0
  · rw [h]; exact .zero
  obtain ⟨q,hq⟩ := exists_exact h
  rcases le_or_gt 0 q with hq0|hq0
  · exact hq.price.mono hq0
  have u : High q (A⁻¹ - B) := by
    rw [show A⁻¹ - B = A⁻¹ * (1 - A*B) by
      rw [mul_sub, mul_one, ← mul_assoc, Matrix.nonsing_inv_mul _ hA, one_mul]]
    exact (hq.price.mul he).high (lt_add_of_pos_right _ hp)
  apply False.elim (hq.low ?_)
  simpa only [sub_add_cancel] using u.add (hB.high hq0)

variable [ArcTheory] {g : Plant Z Table} {v m : Plant Z X}

omit [ArcTheory] in
theorem price_half : Price 0 (EE.half : K) := by
  unfold EE.half
  rw [map_inv₀, map_ofNat]
  zprice []

namespace Garden.Crop

theorem tooth
    (hg : D.Crop p g) (hu : D.Crop q (fun z x => (g z x)⁻¹)) (i : Fin 4) :
    D.Crop (q + (p-D.rate)) (fun z x => tooth (g z) x i) := by
  have hd (a b c : Fin 4) : D.Crop (p-D.rate)
      (fun z x => dm (g z) x a b c) :=
    (hg.at₂ b c).der a
  exact .matrix fun j k =>
    ((Crop.const price_half).mul (Crop.total (fun a =>
      (hu.at₂ j a).mul (((hd i k a).add (hd k i a)).sub (hd a i k))))).mono
        (zero_add _).ge

theorem hub (hg : D.Crop p g) (hu : D.Crop q (fun z x => (g z x)⁻¹)) (hv : D.Crop r v) :
    D.Crop (r + (q + (p-D.rate))) (fun z x => hub (g z) x (v z x)) :=
  .total fun i => (hv.node i).smul (hg.tooth hu i)

theorem shape (hg : D.Crop p g) (hu : D.Crop q (fun z x => (g z x)⁻¹)) (hm : D.Crop r m) :
    D.Crop (min (r-D.rate) ((q + (p-D.rate)) + r)) (fun z => shape (g z) (m z)) :=
  .matrix fun i j => ((hm.node j).der i).subm
    (.total (fun a => ((hg.tooth hu i).at₂ a j).mul (hm.node a)))

end Garden.Crop

/-- Covariant derivative on columns of the table. -/
def stroke (g : X → Table) (x d : X) (F : X → Table) : Table :=
  difZ F x d + hub g x d * F x

theorem stroke_mv {g F : X → Table} {x d v : X} {w : X → X} (hf : HolAt F x)
    (e : ∀ᶠ y in nhdsZ x, F y *ᵥ v = w y) :
    stroke g x d F *ᵥ v = adv g x d w := by
  rw [stroke, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hereZ e, adv,
    ← difZ_congr e d]
  congr 1
  exact (hf.difZ_linear ((Matrix.mulVecBilin K K).flip v) d).symm

section
omit [ArcTheory]

variable {g F H P : Table}

/-- If the Gram has an inverse, so does the frame, with the dual formula. -/
theorem dual_frame (e : A * (Fᵀ * g * F) = 1) :
    IsUnit F.det ∧ F⁻¹ = A * Fᵀ * g := by
  rw [← mul_assoc, ← mul_assoc] at e
  exact ⟨Matrix.isUnit_det_of_left_inverse e, Matrix.inv_eq_left_inv e⟩

/-- Pass price through the metric via the bounded Gram inverse. -/
theorem price_dual (hd : IsUnit (Fᵀ * g * F).det)
    (h : Price 0 (Fᵀ * g * F)⁻¹)
    (ha : Price p (Fᵀ * g * A)) : Price p (F⁻¹ * A) := by
  rw [(dual_frame (Matrix.nonsing_inv_mul _ hd)).2]
  simp only [mul_assoc] at h ha ⊢
  exact (h.mul ha).mono (zero_add _).ge

/-- Trace comparison in the frame. -/
theorem price_trace_defect (hg : IsUnit g.det) (hd : IsUnit (Fᵀ * g * F).det)
    (h : Price 0 (Fᵀ * g * F)⁻¹) (c d : K)
    (ha : Price p (c • (Fᵀ * H * F) - d • (Fᵀ * g * (F * P)))) :
    Price p (c * (g⁻¹ * H).trace - d * P.trace) := by
  have k : Price p (F⁻¹ * (c • (g⁻¹ * H * F) - d • (F * P))) := by
    apply price_dual hd h
    rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_assoc Fᵀ g (_ * F),
      ← mul_assoc g _ F, ← mul_assoc g g⁻¹, Matrix.mul_nonsing_inv _ hg,
      one_mul, ← mul_assoc]
    exact ha
  have hf := (dual_frame (Matrix.nonsing_inv_mul _ hd)).1
  rw [mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc F⁻¹ F,
    Matrix.nonsing_inv_mul _ hf, one_mul] at k
  have t := price_trace k
  rwa [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_cycle,
    Matrix.mul_nonsing_inv _ hf, one_mul] at t

end

end

/-!
# Boosted frames on a leg

Reflecting proof (ADS G-end). We choose a redundant screen, so
there is no need to choose angular basis patches. We combine the three
screen vectors with a fourth vector dual to the optical gradient k,
boosting toward k and adding a multiple of k in the missing (radial)
slot of the redundant screen. This gives four columns. Gram is always
close to a reflection determined by the wall-label angle. All this both
for the compact metric, and, off-wall, the physical metric.

Here we define the frame and prove the price and derivative estimates
in pairings on it. We intentionally use large boosts, so that some
errors become negligible by scaling alone; this works due to exact
geometric identities for k, and to control of precisely the screen
connection.
-/

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {z : Bobbin} {x : X}

variable {phys : Bool} {v w : X}

/-- Boost parameter. -/
def nu : K := mon (s 870)

theorem nu_price : ExactPrice (s 870) nu := .mon _

/-- Small dual part, same for both metrics. -/
def tail (σ : Bool) (v : X) : Plant Bobbin X :=
  fun z x => (nu * (dt ⬝ᵥ v) * (slope σ z x 0)⁻¹) • dt

def bow (σ phys : Bool) (v : X) : Plant Bobbin X :=
  fin σ phys v + tail σ v

def biasK (σ : Bool) (v : X) : Plant Bobbin K :=
  fun z x => nu⁻¹ * (mast σ z x ⬝ᵥ v)

def sail (σ phys : Bool) (v : X) : Plant Bobbin X :=
  fun z x => bow σ phys v z x + biasK σ v z x • runner σ phys z x

/-- The frame. -/
def helm (σ phys : Bool) : Plant Bobbin Table :=
  fun z x => columns (fun v => sail σ phys v z x)

theorem tail_crop (hv : Price 0 v) : (leg σ).Crop (s 870) (tail σ v) :=
  (((Crop.const (nu_price.price.mul (price_dot dt_price hv))).mul time_inv_crop).smul
    (.const dt_price)).mono (by simp)

theorem bow_crop (hv : Price 0 v) :
    (scope σ phys).Crop (-(s 840 : ℝ)) (bow σ phys v) :=
  ((fin_crop hv).addm (tail_crop hv).scope).mono (by price [])

theorem bias_crop (hv : Price 0 v) :
    (leg σ).Crop (-(s 870 : ℝ)) (biasK σ v) :=
  ((Crop.const nu_price.inv.price).mul (mast_crop.dot (.const hv))).mono (by simp)

theorem sail_crop (hv : Price 0 v) :
    (scope σ phys).Crop (-(s 870 : ℝ)) (sail σ phys v) :=
  ((bow_crop hv).addm ((bias_crop hv).scope.smul runner_crop)).mono (by price [])

theorem helm_crop : (scope σ phys).Crop (-(s 870 : ℝ)) (helm σ phys) :=
  .matrix fun i j => (sail_crop (unit_price j)).node i

def rotor (σ phys : Bool) : Plant Bobbin Table :=
  fun z x => hub (coat phys z) x (drive σ z x)

def shear (σ phys : Bool) : Plant Bobbin Table :=
  fun z => shape (coat phys z) (slope σ z)

theorem rotor_crop : (scope σ phys).Crop (-(s 864 : ℝ)) (rotor σ phys) :=
  (coat_crop.hub coat_inv_crop drive_crop.scope).mono
    (by price [scope_rate (σ:=σ) (phys:=phys)])

theorem shear_crop : (scope σ phys).Crop (-(s 864 : ℝ)) (shear σ phys) :=
  (coat_crop.shape coat_inv_crop slope_crop.scope).mono
    (by price [scope_rate (σ:=σ) (phys:=phys)])

def advD (σ phys : Bool) (f : Plant Bobbin X) : Plant Bobbin X :=
  fun z x => adv (coat phys z) x (drive σ z x) (f z)

theorem Garden.Crop.advD {p} {f} (hf : (Unary.scope σ phys).Crop p f) :
    (Unary.scope σ phys).Crop (p - s 864) (Unary.advD σ phys f) :=
  ((hf.along drive_crop.scope).addm (rotor_crop.mulVec hf)).mono
    (by price [scope_rate (σ:=σ) (phys:=phys)])

theorem adv_add {f g g' : X → X} {m : X → Table} {d : X}
    (hf : HolAt f x) (hg : HolAt g x) (e : g' = fun y => f y + g y) :
    adv m x d g' = adv m x d f + adv m x d g := by
  rw [e]
  unfold adv
  rw [hf.difZ_add hg, Matrix.mulVec_add]
  abel

/-- Two inputs in a pairing calculation that are interchangeable for
our estimates (before the final boost part). -/
structure Close (a b : X) : Prop where
  size : Price (-(s 865 : ℝ)) b
  diff : Price (s 868) (a-b)

theorem Close.refl (hv : Price (-(s 865 : ℝ)) v) : Close v v :=
  ⟨hv, by rw [sub_self]; exact .zero⟩

theorem Close.other (hv : Close v w) : Price (-(s 865 : ℝ)) v := by
  simpa using (hv.diff.mono (by price [])).add hv.size

theorem Close.pair {a b c d : X} {m : Table} (h : Close a c) (k : Close b d)
    (hm : Price (-(s 864 : ℝ)) m) :
    Price (s 867) (a ⬝ᵥ m *ᵥ b - c ⬝ᵥ m *ᵥ d) := by
  rw [← sub_add_sub_cancel (a ⬝ᵥ m *ᵥ b) (c ⬝ᵥ m *ᵥ b),
    ← sub_dotProduct, ← dotProduct_sub, ← Matrix.mulVec_sub]
  exact ((price_dot h.diff (hm.mulVec k.other)).mono (by price [])).add
    ((price_dot h.size (hm.mulVec k.diff)).mono (by price []))

namespace Garden.patch

variable (hx : (scope σ phys).patch z x)
include hx

theorem bow_close (hv : Price 0 v) :
    Close (bow σ phys v z x) (fin σ phys v z x) := by
  refine ⟨((fin_crop hv).price hx).mono (by price []), ?_⟩
  rw [bow, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
  exact ((tail_crop hv).price hx.in_leg).mono (by price [])

theorem coarse_coat : Price (-(s 864 : ℝ)) (coat phys z x) :=
  (coat_crop.price hx).mono (by price [])

theorem bow_dual (v : X) :
    bow σ phys v z x ⬝ᵥ coat phys z x *ᵥ runner σ phys z x = nu * (dt ⬝ᵥ v) := by
  rw [bow, Pi.add_apply, Pi.add_apply, add_dotProduct, hx.fin_perp, zero_add,
    hx.runner_low, tail, smul_dotProduct, dot_dt (slope σ z x), smul_eq_mul, mul_assoc,
    inv_mul_cancel₀ hx.in_leg.time_price.ne_zero, mul_one]

theorem sail_gram (v w : X) :
    sail σ phys v z x ⬝ᵥ coat phys z x *ᵥ sail σ phys w z x =
    bow σ phys v z x ⬝ᵥ coat phys z x *ᵥ bow σ phys w z x +
      (dt ⬝ᵥ v) * (mast σ z x ⬝ᵥ w) + (dt ⬝ᵥ w) * (mast σ z x ⬝ᵥ v) := by
  rw [sail, sail, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    hx.runner_null, smul_zero, add_zero, hx.hull.swap (runner σ phys z x),
    hx.bow_dual, hx.bow_dual, biasK, biasK, smul_eq_mul, smul_eq_mul]
  field_simp [nu_price.ne_zero]

theorem bias_drive (v : X) : rollD σ (biasK σ v) z x = 0 := by
  let L := nu⁻¹ • (dotProductBilin K K).flip v
  exact ((mast_crop.holAt hx.in_leg).difZ_linear L _).trans
    ((congrArg L hx.in_leg.roll_mast).trans (map_zero L))

theorem sail_adv (hv : Price 0 v) :
    advD σ phys (sail σ phys v) z x = advD σ phys (bow σ phys v) z x := by
  have b := (bias_crop hv).scope (phys:=phys) (σ:=σ)
  unfold advD
  rw [adv_add (g':=sail σ phys v z) ((bow_crop hv).holAt hx) ((b.smul runner_crop).holAt hx) rfl,
    adv_scale (b.holAt hx) (runner_crop.holAt hx), hx.canal.geodesic]
  have e := hx.bias_drive v
  unfold rollD at e
  rw [e, smul_zero, zero_smul, add_zero, add_zero]

theorem adv_close (hv : Price 0 v) :
    Close (advD σ phys (sail σ phys v) z x) (advD σ phys (fin σ phys v) z x) := by
  refine ⟨(((fin_crop hv).advD).price hx).mono (by price []), ?_⟩
  rw [hx.sail_adv hv]
  unfold advD
  rw [adv_add (g':=bow σ phys v z) ((fin_crop hv).holAt hx) ((tail_crop hv).holAt hx.in_leg) rfl,
    add_sub_cancel_left]
  exact ((tail_crop hv).scope.advD.price hx).mono (by price [])

/-- Small connection in pairings. -/
theorem conn_pair (hv : Price 0 v) (hw : Price 0 w) :
    Price 1000
      (sail σ phys v z x ⬝ᵥ coat phys z x *ᵥ advD σ phys (sail σ phys w) z x) := by
  have hz : runner σ phys z x ⬝ᵥ coat phys z x *ᵥ advD σ phys (sail σ phys w) z x = 0 := by
    rw [hx.sail_adv hw]
    exact hx.canal.orthogonal ((bow_crop hw).holAt hx)
      ((patch_near hx).mono fun _ hy => hy.bow_dual w)
  rw [sail, add_dotProduct, smul_dotProduct, hz, smul_zero, add_zero]
  have h := ((hx.bow_close hv).pair (hx.adv_close hw) hx.coarse_coat).mono
    (show (1000:ℝ) ≤ s 867 by price [])
  have h' := h.add (hx.screen_adv hv hw)
  unfold advD at h'
  rw [sub_add_cancel] at h'
  exact h'

theorem sail_shear (v w : X) :
    sail σ phys v z x ⬝ᵥ shear σ phys z x *ᵥ sail σ phys w z x =
    bow σ phys v z x ⬝ᵥ shear σ phys z x *ᵥ bow σ phys w z x := by
  rw [sail, sail, shear, Matrix.mulVec_add, Matrix.mulVec_smul, hx.canal.shape_ray,
    smul_zero, add_zero, add_dotProduct, smul_dotProduct,
    swap_pair hx.canal.shape_symm (runner σ phys z x), hx.canal.shape_ray, dotProduct_zero,
    smul_zero, add_zero]

theorem sail_fin (v w : X) :
    sail σ phys v z x ⬝ᵥ coat phys z x *ᵥ fin σ phys w z x =
    bow σ phys v z x ⬝ᵥ coat phys z x *ᵥ fin σ phys w z x := by
  rw [sail, add_dotProduct, smul_dotProduct, hx.hull.swap (runner σ phys z x),
    hx.fin_perp, smul_zero, add_zero]

/-- In frame pairings, Hessian equals the screen Gram times
the rate and expansion factor, with small relative-to-rate
(not just relative-to-expansion) error. -/
theorem shear_pair (hv : Price 0 v) (hw : Price 0 w) :
    Price 1000 ((lead σ phys z x)⁻¹ *
        (sail σ phys v z x ⬝ᵥ shear σ phys z x *ᵥ sail σ phys w z x) -
      swell σ phys z x * (sail σ phys v z x ⬝ᵥ coat phys z x *ᵥ fin σ phys w z x)) := by
  rw [hx.sail_shear, hx.sail_fin]
  have aux {a b c d t r e : K}
      (he : t*b = r*d + e) (hp : Price 1000 e)
      (h : Price 1000 (t*(a-b))) (k : Price 1000 (r*(c-d))) :
      Price 1000 (t*a-r*c) := by
    rw [show t*a-r*c = e + t*(a-b) - r*(c-d) by rw [mul_sub, he]; ring]
    exact (hp.add h).sub k
  exact aux (hx.canal.shape_screen (hx.fin_ray hv) (hx.fin_ray hw)) (hx.screen_adv hv hw)
    (((lead_inv_crop.price hx).mul
      ((hx.bow_close hv).pair (hx.bow_close hw) (shear_crop.price hx))).mono (by price []))
    (((swell_crop.price hx).mul
      ((hx.bow_close hv).pair (.refl (hx.bow_close hw).size) hx.coarse_coat)).mono (by price []))

end Garden.patch

/-! ## Reflection -/

def mirror (σ : Bool) : Plant Bobbin Table :=
  fun z x => 1 - dyad (mast σ z x - dt)

theorem mirror_crop : (leg σ).Crop 0 (mirror σ) :=
  ((Crop.const .one).subm (mast_crop.sub (.const dt_price)).dyad).mono (by simp)

theorem mirror_view (σ : Bool) (z : Bobbin) (x v : X) :
    mirror σ z x *ᵥ v = project (readout σ z x) v +
      (dt ⬝ᵥ v) • mast σ z x + (mast σ z x ⬝ᵥ v) • dt := by
  rw [mirror, Matrix.sub_mulVec, Matrix.one_mulVec, dyad_mv, sub_dotProduct,
    smul_sub, sub_smul, sub_smul, mast, project]
  abel

def soundboard (σ phys : Bool) : Plant Bobbin Table :=
  fun z x => (helm σ phys z x)ᵀ * coat phys z x * helm σ phys z x

namespace Garden.patch

theorem mast_unit (hx : (leg σ).patch z x) : mast σ z x ⬝ᵥ mast σ z x = 1 :=
  hx.spun.axis_unit

theorem mirror_square (hx : (leg σ).patch z x) :
    mirror σ z x * mirror σ z x = 1 := by
  have hp : dt ⬝ᵥ mast σ z x = 0 := axis_perp _
  have hn : (mast σ z x - dt) ⬝ᵥ (mast σ z x - dt) = 2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hx.mast_unit, hp, dt_unit,
      dotProduct_comm, hp]
    ring
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, mirror, Matrix.sub_mulVec, Matrix.sub_mulVec]
  simp only [Matrix.one_mulVec, dyad_mv]
  rw [dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_two,
    ← sub_sub, sub_self, zero_sub, neg_smul]
  abel

variable (hx : (scope σ phys).patch z x)
include hx

theorem gram_pair (hv : Price 0 v) (hw : Price 0 w) :
    Price 1000 (sail σ phys v z x ⬝ᵥ coat phys z x *ᵥ sail σ phys w z x -
      v ⬝ᵥ mirror σ z x *ᵥ w) := by
  have h := ((hx.bow_close hv).pair (hx.bow_close hw) hx.coarse_coat).mono
    (show (1000:ℝ) ≤ s 867 by price [])
  have t := h.add (hx.screen_round hv hw)
  rw [sub_add_sub_cancel] at t
  rw [hx.sail_gram, mirror_view, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_comm v dt, dotProduct_comm v (mast σ z x),
    smul_eq_mul, smul_eq_mul, mul_comm (dt ⬝ᵥ v),
    add_right_comm _ ((dt ⬝ᵥ w) * _) _, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact t

theorem soundboard_near :
    Price 1000 (soundboard σ phys z x - mirror σ z x) := by
  intro i j
  rw [Matrix.sub_apply, ← unit_entry (mirror σ z x), soundboard,
    triple_entry, helm, columns_unit, columns_unit]
  exact hx.gram_pair (unit_price _) (unit_price _)

theorem soundboard_approx :
    Price 1000 (1 - soundboard σ phys z x * mirror σ z x) := by
  rw [← hx.in_leg.mirror_square, ← sub_mul]
  exact (hx.soundboard_near.sub_symm.mul (mirror_crop.price hx.in_leg)).mono (by simp)

end Garden.patch

theorem soundboard_crop :
    (scope σ phys).Crop 0 (soundboard σ phys) := by
  refine ⟨((helm_crop.transpose.mm coat_crop).mm helm_crop).rich, fun hx => ?_⟩
  simpa using (hx.soundboard_near.mono (by norm_num)).add (mirror_crop.price hx.in_leg)

/-- In the compact scope we can immediately invert the Gram
by completeness. -/
theorem compact_dual (σ : Bool) :
    ∃ u, (leg σ).Crop 0 u ∧ ∀ {z x}, (leg σ).patch z x → soundboard σ false z x * u z x = 1 :=
  row_complete.inverse (a:=soundboard σ false) .one mirror_crop
    ⟨(Rich.const 1).sub ((soundboard_crop (phys:=false)).mm mirror_crop).rich, fun hx =>
      Garden.patch.soundboard_approx hx⟩
    (show (0:ℝ) < 1000 by norm_num)

/-! ## Displaying the screen through the frame -/

def plate (σ : Bool) : Plant Bobbin Table :=
  fun z x => 1 - dyad dt - dyad (mast σ z x)

theorem plate_crop : (leg σ).Crop 0 (plate σ) :=
  (((Crop.const .one).subm (Crop.const dt_price).dyad).subm mast_crop.dyad).mono (by simp)

theorem plate_mv (σ : Bool) (z : Bobbin) (x v : X) :
    plate σ z x *ᵥ v = project (readout σ z x) v := by
  rw [plate, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dyad_mv, dyad_mv]; rfl

namespace Garden.patch

theorem plate_trace (hx : (leg σ).patch z x) :
    (plate σ z x).trace = 2 := by
  simp [plate, dyad, Matrix.trace_vecMulVec, dt_unit, hx.mast_unit]
  norm_num

variable (hx : (scope σ phys).patch z x)
include hx

/-- Frame action, linearity by construction. -/
theorem helm_mv (v : X) : helm σ phys z x *ᵥ v = sail σ phys v z x := by
  -- First screen dependence via projection
  let e := (spin_rich.holAt hx.in_leg.spun).difZLinear
  let base := nu * (slope σ z x 0)⁻¹
  let a := readout σ z x
  let L : X →ₗ[K] X :=
    weight phys x • (KSph.factor (ksp a))⁻¹ •
        (e.comp (plate σ z x).mulVecLin) +
    ((base • (dotProductBilin K K dt)).smulRight dt) +
    ((nu⁻¹ • dotProductBilin K K (mast σ z x)).smulRight (runner σ phys z x))
  have le : (fun w => sail σ phys w z x) = ⇑L := by
    funext w
    rw [sail, bow, Pi.add_apply, Pi.add_apply, fin, tail, ← plate_mv, mul_right_comm]
    rfl
  exact columns_mv (show IsLinearMap K (fun w => sail σ phys w z x) by
    rw [le]; exact L.isLinear) v

theorem mast_perp : dt ⬝ᵥ mast σ z x = 0 := axis_perp _

theorem helm_plate (v : X) :
    helm σ phys z x *ᵥ (plate σ z x *ᵥ v) = fin σ phys v z x := by
  have h₁ : dt ⬝ᵥ (plate σ z x *ᵥ v) = 0 := by rw [plate_mv, dot_dt, project_time]
  have h₂ : mast σ z x ⬝ᵥ (plate σ z x *ᵥ v) = 0 := by
    rw [plate_mv, project, show axis _ = mast σ z x from rfl, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hx.in_leg.mast_unit, dotProduct_comm _ dt, hx.mast_perp]
    simp
  have e : project (readout σ z x) (plate σ z x *ᵥ v) = project (readout σ z x) v := by
    rw [project, h₁, show axis _ = mast σ z x from rfl, h₂, zero_smul, zero_smul,
      sub_zero, sub_zero, plate_mv]
  rw [hx.helm_mv, sail, biasK, h₂, bow, Pi.add_apply, Pi.add_apply, tail, h₁]
  simp only [mul_zero, zero_mul, zero_smul, add_zero]
  rw [fin, fin, e]

theorem helm_mast :
    helm σ phys z x *ᵥ mast σ z x = nu⁻¹ • runner σ phys z x := by
  have e : project (readout σ z x) (mast σ z x) = 0 := by
    rw [project, hx.mast_perp, show axis _ = mast σ z x from rfl,
      hx.in_leg.mast_unit, zero_smul, sub_zero, one_smul, sub_self]
  have d : difZ (rise σ z) (readout σ z x) 0 = 0 :=
    map_zero (spin_rich.holAt hx.in_leg.spun).difZLinear
  rw [hx.helm_mv, sail, biasK, hx.in_leg.mast_unit, bow, Pi.add_apply, Pi.add_apply,
    tail, hx.mast_perp, fin, e, d]; simp

end Garden.patch

/-! ## Inverse by scaling -/

def resize (σ phys : Bool) : Plant Bobbin Table :=
  fun z x =>
    1 + ((weight phys x)⁻¹ - 1) • plate σ z x +
        ((weight phys x ^ 2)⁻¹ - 1) • dyad (mast σ z x)

theorem resize_crop :
    (scope σ phys).Crop (-(s 862 : ℝ)) (resize σ phys) := by
  unfold resize
  simp only [sq, mul_inv_rev]
  exact (((Crop.const .one).addm ((weight_inv_crop.subm (.const .one)).smul plate_crop.scope)).addm
    (((weight_inv_crop.mul weight_inv_crop).subm (.const .one)).smul mast_crop.scope.dyad)).mono
      (by price [])

theorem Garden.patch.resized (hx : (scope σ phys).patch z x) :
    helm σ phys z x * resize σ phys z x = helm σ false z x := by
  apply Matrix.mulVec_injective
  funext v
  have hy : (scope σ false).patch z x := hx.in_leg
  rw [← Matrix.mulVec_mulVec, resize, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dyad_mv,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hx.helm_plate, hx.helm_mast, hx.helm_mv, hy.helm_mv]
  have e :
      (mast σ z x ⬝ᵥ v) • nu⁻¹ • runner σ phys z x =
      biasK σ v z x • runner σ phys z x := by rw [smul_smul, mul_comm, biasK]
  have w : weight false x = 1 := rfl
  rw [e, sub_smul, sub_smul, one_smul, one_smul]
  have ef : (weight phys x)⁻¹ • fin σ phys v z x = fin σ false v z x := by
    rw [fin, fin, inv_smul_smul₀ hx.weight_ne, w, one_smul]
  have er : (weight phys x ^ 2)⁻¹ • runner σ phys z x = runner σ false z x := by
    rw [runner, runner, inv_smul_smul₀ (pow_ne_zero _ hx.weight_ne), w, one_pow, one_smul]
  rw [ef, smul_comm _ (biasK σ v z x), er]
  simp only [sail, bow, Pi.add_apply]
  abel

private theorem basis_compact (σ : Bool) :
    ∃ v, (scope σ false).Crop (-(s 871 : ℝ)) v ∧
      ∀ {z x}, (leg σ).patch z x → helm σ false z x * v z x = 1 := by
  obtain ⟨u,hu,e⟩ := compact_dual σ
  change (scope σ false).Crop 0 u at hu
  refine ⟨_, ((hu.mm helm_crop.transpose).mm coat_crop).mono (by price []), fun hx => ?_⟩
  have h := e hx
  rw [mul_eq_one_comm] at h ⊢
  simpa only [soundboard, mul_assoc] using h

private theorem basis_scope (σ phys : Bool) :
    ∃ v, (scope σ phys).Crop (-(s 872 : ℝ)) v ∧
      ∀ {z x}, (scope σ phys).patch z x → helm σ phys z x * v z x = 1 := by
  obtain ⟨u,hu,e⟩ := basis_compact σ
  change (leg σ).Crop _ _ at hu
  exact ⟨_,(resize_crop.mm hu.scope).mono (by price []), fun hx => by
    rw [← mul_assoc, hx.resized, e hx.in_leg]⟩

theorem Garden.patch.helm_det (hx : (scope σ phys).patch z x) :
    IsUnit (helm σ phys z x).det :=
  let ⟨_,_,e⟩ := basis_scope σ phys
  Matrix.isUnit_det_of_right_inverse (e hx)

theorem helm_inv_crop :
    (scope σ phys).Crop (-(s 872 : ℝ)) (fun z x => (helm σ phys z x)⁻¹) :=
  let ⟨_,hv,e⟩ := basis_scope σ phys
  hv.congr fun hx => (Matrix.inv_eq_right_inv (e hx)).symm

theorem Garden.patch.sound_det (hx : (scope σ phys).patch z x) :
    IsUnit (soundboard σ phys z x).det := by
  rw [soundboard, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact (hx.helm_det.mul hx.coat_det).mul hx.helm_det

theorem Garden.patch.sound_low (hx : (scope σ phys).patch z x) :
    Price 0 (soundboard σ phys z x)⁻¹ :=
  price_inverse hx.sound_det (mirror_crop.price hx.in_leg) (by norm_num) hx.soundboard_approx

/-! ## Transport estimates -/

/-- Connection in boosted frame along Euler. -/
def bank (σ phys : Bool) : Plant Bobbin Table :=
  fun z x => (helm σ phys z x)⁻¹ *
    stroke (coat phys z) x (drive σ z x) (helm σ phys z)

/-- Divergence of optical gradient. -/
def spread (σ phys : Bool) : Plant Bobbin K :=
  fun z x => ((coat phys z x)⁻¹ * shear σ phys z x).trace

/-- Defect in expansion law. -/
def foam (σ phys : Bool) : Plant Bobbin K :=
  fun z x => (lead σ phys z x)⁻¹ * spread σ phys z x - swell σ phys z x * 2

theorem spread_crop :
    (scope σ phys).Crop (-(s 864 : ℝ)) (spread σ phys) :=
  (coat_inv_crop.mm shear_crop).trace.mono (by simp)

theorem bank_crop :
    (scope σ phys).Crop 1000 (bank σ phys) := by
  refine ⟨(helm_inv_crop.mm ((helm_crop.along drive_crop.scope).addm (rotor_crop.mm helm_crop))).rich,
    fun {z x} hx => ?_⟩
  apply price_dual hx.sound_det hx.sound_low
  intro i j
  rw [triple_entry, hx.helm_mv]
  rw [stroke_mv (w:=sail σ phys (unitX j) z) (v:=unitX j)
    (helm_crop.holAt hx) ((patch_near hx).mono fun _ hy => hy.helm_mv _)]
  exact hx.conn_pair (unit_price _) (unit_price _)

theorem foam_crop :
    (scope σ phys).Crop 1000 (foam σ phys) := by
  refine ⟨((lead_inv_crop.mul spread_crop).rich.sub
      ((Rich.smul swell_crop.rich (Rich.const 2)))), fun {z x} hx => ?_⟩
  rw [foam, ← hx.in_leg.plate_trace]
  apply price_trace_defect hx.coat_det hx.sound_det hx.sound_low
  intro i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    triple_entry, triple_entry, ← Matrix.mulVec_mulVec (unitX j),
    hx.helm_plate, hx.helm_mv, hx.helm_mv]
  exact hx.shear_pair (unit_price _) (unit_price _)

theorem Garden.patch.bank_eq (hx : (scope σ phys).patch z x) :
    helm σ phys z x * bank σ phys z x =
      difZ (helm σ phys z) x (drive σ z x) + rotor σ phys z x * helm σ phys z x := by
  rw [bank, ← mul_assoc, Matrix.mul_nonsing_inv _ hx.helm_det, one_mul]; rfl

/-- In compact scope we have a particularly simple expansion factor. -/
theorem Garden.patch.spread_price (hx : (leg σ).patch z x) :
    Price 0 ((rateU σ z x)⁻¹ * spread σ false z x) := by
  have h := foam_crop.price (show (scope σ false).patch z x from hx)
  rw [foam, lead, show weight false x = 1 from rfl, one_pow, one_mul, hx.compact_swell] at h
  zprice [h,depth_crop.price hx]

end

/-!
# Transport in boosted frame

Reflecting proof (ADS G-end). Write the exterior transport operators
in the moving frame, on the new unknown given by frame components
times screen radius. Up to small zeroth-order terms, just the Euler
derivative is left. This applies both to covectors and covariant
two-tensors. We also record the divergence and the leading transport
term for the collar waves in core coordinates.
-/

open ZoomCalc Filter
open scoped Matrix
open scoped FastAdd

open Garden EE.Spot
abbrev Cord [Zoom] := Waves.V
open Tint (wash)
abbrev Quad [Zoom] := Waves.M

section
variable [Zoom]

section Wash
variable {A E : Type} [AddCommGroup A] [Module K A] [AddCommGroup E] [Module K E]
variable [Hue A E] [Tint E A] [Tint.Plus E A] [Tint.Via K E A]

def washL : A →ₗ[K] E where
  toFun := wash
  map_add' x y := by apply Tint.ext <;> simp
  map_smul' k x := by apply Tint.ext <;> simp [Tint.re_smul, Tint.im_smul]

theorem Garden.Crop.wash {Z : Type} {D : Garden Z} {p}
    [Prices A] [Arcs A] [Cart A] [Prices E] [Arcs E] [Cart E] [Tint.Priced E A]
    {f : Plant Z A} (hf : D.Crop p f) :
    D.Crop p (fun z x => wash (f z x)) :=
  hf.linear washL fun a ha => Tint.price_iff.mpr (show Price p (Tint.re (Tint.wash a)) ∧ _ from
    ⟨by simpa, by change Price p (Tint.im (Tint.wash a)); rw [Tint.im_wash]; exact .zero⟩)

end Wash

theorem wash_multiply (A B : Table) : wash (A * B) = wash A * wash B := by
  rw [Waves.washM, Waves.washM, Waves.washM]; exact Matrix.map_mul

theorem wash_identity : wash (1 : Table) = 1 := by
  rw [Waves.washM]; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem wash_ij (A : Table) (i j) : wash A i j = (A i j : KC) := Waves.washK _

theorem wash_i (v : X) (i) : wash v i = (v i : KC) := Waves.washK _

variable [Cal.ZoomTheory] {x : X} {g : X → Table} {m : X → X}

theorem nabla_wash (hg : HolAt g x) (hm : HolAt m x) (i j) :
    nablaCov (wash g) (wash m) x i j = ((nablaCov g m x i j : K) : KC) := by
  have mg := Cal.niceM_zoom.mpr hg
  have mm := Cal.niceV_zoom.mpr hm
  have e : dv (wash m) x i j = ((dv m x i j : K) : KC) := by
    change Cal.D i (fun y => wash (m y) j) x = _
    simp_rw [wash_i]
    exact Cal.D_map (mm j) i
  rw [nablaCov, nablaCov, EE.nablaCov, EE.nablaCov, e,
    KC.ofK_sub, KC.ofK_sum, show wash m x = wash (m x) from rfl]
  simp only [Waves.christ_wash mg, wash_i, KC.ofK_mul]

theorem expand_wash (hg : HolAt g x) (hs : (g x).IsSymm) (hm : HolAt m x) :
    Waves.expand (wash g) (wash m) x =
      ((((g x)⁻¹ * shape g m x).trace : K) : KC) := by
  change (∑ i, ∑ j, (wash (g x))⁻¹ i j * _) = _
  rw [← Waves.wash_inv, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, shape, Matrix.of_apply, KC.ofK_sum,
    KC.ofK_mul, wash_ij, nabla_wash hg hm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hs.inv.apply i j]

omit [Cal.ZoomTheory] in
theorem contract_wash {A : Type} [AddCommGroup A] [Module K A] [Module KC A] [IsScalarTower K KC A]
    {G : Table} {w d : X} {b : K} (hs : G.IsSymm) (hb : G *ᵥ w = b • d)
    (f : Fin 4 → A) :
    (∑ i, ∑ j, (wash G i j * wash w i) • f j) = b • ∑ j, d j • f j := by
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have r : ∑ i, G i j * w i = b * d j := by
    simp_rw [hs.apply j]
    exact congrFun hb j
  simp only [wash_ij, wash_i, ← KC.ofK_mul]
  rw [← Finset.sum_smul, ← KC.ofK_sum, r, smul_smul]
  exact algebraMap_smul KC _ _

variable [ArcTheory]

theorem cov_wash (hg : HolAt g x) {w : X → Cord} (hw : HolAt w x) (i) :
    nablaCov (wash g) w x i =
      difZ w x (unitX i) - (wash (tooth g x i))ᵀ *ᵥ w x := by
  funext j
  rw [nablaCov, EE.nablaCov, dv_eq hw, Pi.sub_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, wash_ij, tooth, Matrix.of_apply,
    Waves.christ_wash (Cal.niceM_zoom.mpr hg), unitX]

theorem cov2_wash (hg : HolAt g x) {w : X → Quad} (hw : HolAt w x) (i) :
    nabla (wash g) w x i =
      difZ w x (unitX i) - ((wash (tooth g x i))ᵀ * w x + w x * wash (tooth g x i)) := by
  ext j k : 1
  rw [nabla, EE.nabla, Matrix.of_apply, dm_eq hw, Matrix.sub_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  simp only [Matrix.transpose_apply, wash_ij, tooth, Matrix.of_apply,
    Waves.christ_wash (Cal.niceM_zoom.mpr hg), unitX]
  simp only [mul_comm]

omit [Cal.ZoomTheory] [ArcTheory] in
theorem wash_hub (g : X → Table) (x d : X) :
    wash (hub g x d) = ∑ i, d i • wash (tooth g x i) := by
  change washL (∑ i, _) = _
  simp only [map_sum, map_smul]; rfl

theorem cov_direction (hg : HolAt g x) {w : X → Cord} (hw : HolAt w x) (d : X) :
    ∑ i, d i • nablaCov (wash g) w x i =
      difZ w x d - (wash (hub g x d))ᵀ *ᵥ w x := by
  rw [dif_sum hw, wash_hub, Matrix.transpose_sum, Matrix.sum_mulVec,
    ← Finset.sum_sub_distrib]
  simp only [cov_wash hg hw, smul_sub, Matrix.transpose_smul, Matrix.smul_mulVec, unitX]

theorem cov2_direction (hg : HolAt g x) {w : X → Quad} (hw : HolAt w x) (d : X) :
    ∑ i, d i • nabla (wash g) w x i =
      difZ w x d - ((wash (hub g x d))ᵀ * w x + w x * wash (hub g x d)) := by
  rw [dif_sum hw, wash_hub, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [cov2_wash hg hw, smul_sub, smul_add, Matrix.transpose_smul,
    smul_mul_assoc, mul_smul_comm, unitX]

end

section
variable [Zoom]

/-- Normalizing the transport formula to unit Euler coefficient. -/
private theorem tr_norm {A : Type} [AddCommGroup A] [Module K A]
    [Module KC A] [IsScalarTower K KC A] {b : K} (hb : b ≠ 0)
    (s : K) (a c : A) :
    (b⁻¹ * (2:K)⁻¹) • ((s:KC) • a + (2:KC) • b • c) =
      c + (b⁻¹ * s * (2:K)⁻¹) • a := by
  rw [two_smul KC, ← two_smul K, show (s:KC) • a = _ from algebraMap_smul KC s a]
  rw [smul_add, smul_smul, smul_smul, smul_smul,
    show b⁻¹ * 2⁻¹ * 2 * b = 1 by field_simp, one_smul, mul_right_comm, add_comm]

end

section
variable [Zoom]

/-- Frame change on tensors. `load` is the infinitesimal action,
as used in covariant derivatives. -/
structure Bearing (A : Type) [AddCommGroup A] [Module K A] [Module KC A] [Prices A] [Arcs A] [Cart A] where
  turn : Quad → A →ₗ[KC] A
  load : Quad → A →ₗ[KC] A
  turn_crop {Z} {D : Garden Z} {p q} {f : Plant Z Quad} {a : Plant Z A}
    (hf : D.Crop p f) (ha : D.Crop q a) :
    D.Crop (q + min p (p+p)) (fun z x => turn (f z x) (a z x))
  load_crop {Z} {D : Garden Z} {p q} {f : Plant Z Quad} {a : Plant Z A}
    (hf : D.Crop p f) (ha : D.Crop q a) :
    D.Crop (p+q) (fun z x => load (f z x) (a z x))
  cancel {f g} (h : f*g = 1) (a : A) : turn g (turn f a) = a
  diff {x d : X} {f : X → Quad} {r b : Quad} {a : X → A} {t : A}
    (hf : HasDifZ f x d (f x * b - r * f x))
    (ha : HasDifZ a x d t) :
    HasDifZ (fun y => turn (f y) (a y)) x d
      (turn (f x) (t - load r (a x)) + load b (turn (f x) (a x)))

theorem hasTranspose {x d : X} {f : X → Quad} {r} (hf : HasDifZ f x d r) :
    HasDifZ (fun y => (f y)ᵀ) x d rᵀ :=
  hf.linear (Matrix.transposeLinearEquiv _ _ K KC).toLinearMap

def bearingV : Bearing Cord where
  turn f := fᵀ.mulVecLin
  load f := fᵀ.mulVecLin
  turn_crop hf ha := (hf.transpose.mulVec ha).mono (by price [])
  load_crop hf ha := hf.transpose.mulVec ha
  cancel {f g} h a := by
    change gᵀ *ᵥ (fᵀ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h, Matrix.transpose_one, Matrix.one_mulVec]
  diff {x d f r b a t} hf ha := by
    refine ((hasTranspose hf).bilinear ha (Matrix.mulVecBilin K K)).congr_value ?_
    change (_ - _ : Quad)ᵀ *ᵥ _ + (f x)ᵀ *ᵥ _ =
      (f x)ᵀ *ᵥ (_ - rᵀ *ᵥ _) + bᵀ *ᵥ ((f x)ᵀ *ᵥ _)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel

def bearingM : Bearing Quad where
  turn f :=
    { (LinearMap.mulRight KC f).comp (LinearMap.mulLeft KC fᵀ) with toFun := fun x => fᵀ * x * f }
  load f :=
    { LinearMap.mulLeft KC fᵀ + LinearMap.mulRight KC f with toFun := fun x => fᵀ * x + x * f }
  turn_crop hf ha := ((hf.transpose.mm ha).mm hf).mono (by price [])
  load_crop hf ha := (hf.transpose.mm ha).add ((ha.mm hf).mono (add_comm ..).le)

  cancel {f g} h a := by
    change gᵀ * (fᵀ * a * f) * g = a
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, h, Matrix.transpose_one, one_mul,
      mul_assoc, h, mul_one]
  diff {x d f r b a t} hf ha := by
    refine (((hasTranspose hf).mul ha).mul hf).congr_value ?_
    change _ =
      (f x)ᵀ * (t - (rᵀ * a x + a x * r)) * f x +
      (bᵀ * ((f x)ᵀ * a x * f x) + (f x)ᵀ * a x * f x * b)
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, mul_sub, sub_mul, mul_add,
      add_mul, mul_assoc]
    abel

end

open Wave Wave.Pr Screen

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {z : Bobbin} {x : X}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Module KC A] [IsScalarTower K KC A]
variable {phys : Bool} {p : ℝ}

namespace Bearing

variable (B : Bearing A)

/-- Framing transform including the radial factor. -/
def hoist (σ phys : Bool) : Plant Bobbin (A →ₗ[KC] A) :=
  fun z x => scale phys x • B.turn (wash (helm σ phys z x))

def lower (σ phys : Bool) : Plant Bobbin (A →ₗ[KC] A) :=
  fun z x => (scale phys x)⁻¹ • B.turn (wash (helm σ phys z x)⁻¹)

/-- Small zeroth order term in normalized transport. -/
def slip (σ phys : Bool) : Plant Bobbin (A →ₗ[KC] A) :=
  fun z x => (foam σ phys z x * (2:K)⁻¹) • LinearMap.id -
    B.load (wash (bank σ phys z x))

variable {a : Plant Bobbin A}

theorem hoist_crop (ha : (scope σ phys).Crop p a) :
    (scope σ phys).Crop (p - s 874) (fun z x => B.hoist σ phys z x (a z x)) :=
  (scale_crop.smul (B.turn_crop helm_crop.wash ha)).mono (by price [])

theorem lower_crop (ha : (scope σ phys).Crop p a) :
    (scope σ phys).Crop (p - s 874) (fun z x => B.lower σ phys z x (a z x)) :=
  (scale_inv_crop.smul (B.turn_crop helm_inv_crop.wash ha)).mono (by price [])

theorem slip_crop (ha : (scope σ phys).Crop p a) :
    (scope σ phys).Crop (1000 + p) (fun z x => B.slip σ phys z x (a z x)) :=
  (((foam_crop.mul (.const (show Price 0 (2:K)⁻¹ by zprice []))).smul ha).mono (by simp)).sub
    (B.load_crop bank_crop.wash ha)

theorem hoist_lower (hx : (scope σ phys).patch z x) (a : A) :
    B.hoist σ phys z x (B.lower σ phys z x a) = a := by
  simp only [hoist, lower, LinearMap.smul_apply]
  rw [LinearMap.map_smul_of_tower, smul_inv_smul₀ hx.scale_ne]
  exact B.cancel (by rw [← wash_multiply, Matrix.nonsing_inv_mul _ hx.helm_det, wash_identity]) a

theorem lower_hoist (hx : (scope σ phys).patch z x) (a : A) :
    B.lower σ phys z x (B.hoist σ phys z x a) = a := by
  simp only [hoist, lower, LinearMap.smul_apply]
  rw [LinearMap.map_smul_of_tower, inv_smul_smul₀ hx.scale_ne]
  exact B.cancel (by rw [← wash_multiply, Matrix.mul_nonsing_inv _ hx.helm_det, wash_identity]) a

/-- Normalized transport in initial representation. -/
def cross (σ phys : Bool) (z : Bobbin) (f : X → A) (x : X) : A :=
  (difZ f x (drive σ z x) - B.load (wash (rotor σ phys z x)) (f x)) +
  ((lead σ phys z x)⁻¹ * spread σ phys z x * 2⁻¹) • f x

private theorem helm_diff (hx : (scope σ phys).patch z x) :
    HasDifZ (fun y => wash (helm σ phys z y)) x (drive σ z x)
      (wash (helm σ phys z x) * wash (bank σ phys z x) -
       wash (rotor σ phys z x) * wash (helm σ phys z x)) := by
  rw [← wash_multiply, ← wash_multiply, hx.bank_eq]
  change HasDifZ (fun y => washL (helm σ phys z y)) _ _
    (washL (_ + _) - washL _ : Quad)
  rw [map_add, add_sub_cancel_right]
  exact ((helm_crop.holAt hx).hasDifZ _).linear washL

private theorem cross_alg (a p : A) (F L : A →ₗ[KC] A) (r dr c : K) (hr : r ≠ 0) :
    r • F (p + (c * 2⁻¹) • a) =
      dr • F a + r • (F p + L (F a)) +
        (((c - r⁻¹ * dr * 2) * 2⁻¹) • r • F a - L (r • F a)) := by
  rw [map_add, LinearMap.map_smul_of_tower, smul_add, smul_smul, smul_add,
    LinearMap.map_smul_of_tower, smul_smul,
    show (c - r⁻¹ * dr * 2) * 2⁻¹ * r = r * (c * 2⁻¹) - dr by field_simp, sub_smul]
  abel

theorem pass (hx : (scope σ phys).patch z x) {f : X → A} (hf : HolAt f x) :
    B.hoist σ phys z x (B.cross σ phys z f x) =
      difZ (fun y => B.hoist σ phys z y (f y)) x (drive σ z x) +
        B.slip σ phys z x (B.hoist σ phys z x (f x)) := by
  have h := (((scale_crop.holAt hx).hasDifZ _).smul
    (B.diff (helm_diff hx) (hf.hasDifZ _))).difZ
  simp only [hoist, cross, slip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [h]
  exact cross_alg _ _ _ _ _ _ _ hx.scale_ne

end Bearing

variable [Cal.ZoomTheory]

/-- Complex background. -/
def net (phys : Bool) : Plant Bobbin Quad :=
  fun z => wash (coat phys z)

/-- Complex optical gradient. -/
def spokeCov (σ : Bool) : Plant Bobbin Cord :=
  fun z => wash (slope σ z)

/-- Transport normalization. -/
def slowBy (σ phys : Bool) : Plant Bobbin K :=
  fun z x => (lead σ phys z x)⁻¹ * 2⁻¹

theorem Garden.patch.expand (hx : (scope σ phys).patch z x) :
    Waves.expand (net phys z) (spokeCov σ z) x = spread σ phys z x :=
  expand_wash hx.hull.hol hx.coat_symm hx.canal.slope

theorem Garden.patch.contract (hx : (scope σ phys).patch z x) (f : Fin 4 → A) :
    (∑ i, ∑ j, ((net phys z x)⁻¹ i j * spokeCov σ z x i) • f j) =
      lead σ phys z x • ∑ j, drive σ z x j • f j := by
  rw [show net phys z x = wash (coat phys z x) from rfl, ← Waves.wash_inv]
  refine contract_wash hx.coat_symm.inv (w:=slope σ z x) ?_ f
  rw [← hx.runner_low, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hx.coat_det,
    Matrix.one_mulVec, hx.runner_scale]

theorem trV_cross (hx : (scope σ phys).patch z x) {w : X → Cord} (hw : HolAt w x) :
    slowBy σ phys z x • Waves.trV (net phys z) (spokeCov σ z) w x =
    bearingV.cross σ phys z w x := by
  rw [Waves.trV, hx.expand, hx.contract, slowBy, tr_norm hx.lead_ne, net,
    cov_direction hx.hull.hol hw]
  rfl

theorem trM_cross (hx : (scope σ phys).patch z x) {w : X → Quad} (hw : HolAt w x) :
    slowBy σ phys z x • Waves.trM (net phys z) (spokeCov σ z) w x =
    bearingM.cross σ phys z w x := by
  rw [Waves.trM, hx.expand, hx.contract, slowBy, tr_norm hx.lead_ne, net,
    cov2_direction hx.hull.hol hw]
  rfl

theorem net_crop :
    (scope σ phys).Crop (-(s 862 : ℝ)) (net phys) :=
  coat_crop.wash

theorem spoke_crop : (leg σ).Crop 0 (spokeCov σ) :=
  slope_crop.wash

def grid (phys : Bool) : Plant Bobbin Quad :=
  fun z x => (net phys z x)⁻¹

theorem grid_crop : (scope σ phys).Crop 0 (grid phys) :=
  coat_inv_crop.wash.congr fun _ => Waves.wash_inv _

theorem slowBy_crop : (scope σ phys).Crop (-(s 862 : ℝ)) (slowBy σ phys) :=
  (lead_inv_crop.mul (.const (show Price 0 (2:K)⁻¹ by zprice []))).mono (by simp)

theorem Garden.patch.slow_ne (hx : (scope σ phys).patch z x) :
    slowBy σ phys z x ≠ 0 :=
  mul_ne_zero (inv_ne_zero hx.lead_ne) (inv_ne_zero two_ne_zero)

theorem Garden.patch.net_symm (hx : (scope σ phys).patch z x) :
    (net phys z x).IsSymm :=
  Matrix.ext fun i j => show wash (coat phys z x) j i = _ from
    show wash (coat phys z x j i) = wash (coat phys z x i j) from
      congrArg wash (hx.coat_symm.apply i j)

theorem Garden.patch.net_det (hx : (scope σ phys).patch z x) :
    (net phys z x).det ≠ 0 := by
  change (wash (coat phys z x)).det ≠ 0
  apply isUnit_iff_ne_zero.mp
  apply Matrix.isUnit_det_of_right_inverse (B:=wash (coat phys z x)⁻¹)
  rw [← wash_multiply, Matrix.mul_nonsing_inv _ hx.coat_det, wash_identity]

theorem net_sea : Waves.Sea {y | (scope σ phys).patch z y} (net phys z) :=
  ⟨fun _ => net_crop.holAt, fun _ => Garden.patch.net_symm, fun _ => Garden.patch.net_det⟩

/-! ## Collar transport -/

theorem Garden.patch.walk [Bins A] [Binned A]
    (hx : (scope σ phys).patch z x) {f : X → A} (hf : HolAt f x) :
    slowBy σ phys z x • Waves.walkY (grid phys z) (spokeCov σ z) f x =
      difZ f x (drive σ z x) := by
  apply bin_ext
  intro i
  let g y := bin i (f y)
  let L := G.binL i
  have hg : HolAt g x := hf.linear L
  have h := hx.contract (fun j => Cal.D j g x)
  change _ = _ • (∑ j, _ • difZ g x (Pi.single j 1)) at h
  rw [← dif_sum hg] at h
  rw [Waves.walkY, bin_smulk, Bins.bin_rebin]
  change slowBy _ _ _ _ • (2 * (∑ i, ∑ j, ((net phys z x)⁻¹ i j *
    spokeCov σ z x i) • Cal.D j g x)) = _
  rw [h, two_mul, ← two_smul K, slowBy, smul_smul, smul_smul,
    mul_assoc _ _ (2:K), inv_mul_cancel₀ two_ne_zero]
  rw [mul_one, inv_mul_cancel₀ hx.lead_ne, one_smul]
  exact hf.difZ_linear L _

namespace Garden.patch

variable (hx : (leg σ).patch z x)
include hx

theorem slow_price : Price 0 (slowBy σ false z x) := by
  rw [slowBy, lead, show weight false x = 1 from rfl, one_pow, one_mul]
  zprice [rate_inv_crop.price hx]

/-- Here phase-bend coefficient means with optical gradient;
not the high-frequency perturbation. -/
theorem bend_price (hp : p ≤ 0) (hd : Price p (dm (fabric z) x)) :
    Price p (slowBy σ false z x •
      Waves.bendY (grid false z) (spokeCov σ z) x) := by
  have hy : (scope σ false).patch z x := hx
  have christ_r (i j k) : Price p (christ (fabric z) x i j k) := by
    have s : Price (0+p) (∑ a, (fabric z x)⁻¹ i a *
        (dm (fabric z) x j k a + dm (fabric z) x k j a - dm (fabric z) x a j k)) :=
      .sum fun a _ => (hx.fabric_inv_price i a).mul (((hd j k a).add (hd k j a)).sub (hd a j k))
    exact (price_half.mul s).mono (by simp)
  have christ_c (i j k) : Price p (christ (net false z) x i j k) := by
    rw [net, coat_basic, Waves.christ_wash
      (Cal.niceM_zoom.mpr (fabric_crop.holAt hx))]
    exact (christ_r i j k).ofK
  have e : Waves.bendY (grid false z) (spokeCov σ z) x =
      Waves.expand (net false z) (spokeCov σ z) x +
      ∑ i, ∑ j, grid false z x i j *
        (∑ a, christ (net false z) x a i j * spokeCov σ z x a) := by
    rw [Waves.expand, ← Finset.sum_add_distrib, Waves.bendY]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [grid, ← mul_add, nablaCov, EE.nablaCov, sub_add_cancel]
    rfl
  rw [e, smul_add, hy.expand]
  apply Price.add
  · have h := (hx.spread_price.mul (show Price 0 (2:K)⁻¹ by zprice [])).ofK
    rw [slowBy, lead, show weight false x = 1 from rfl, one_pow, one_mul,
      ← algebraMap_smul KC]
    rw [mul_right_comm, KC.ofK_mul] at h
    exact h.mono (by simpa)
  · exact (hx.slow_price.smul (.sum fun i _ => .sum fun j _ =>
      (grid_crop.price hy i j).mul (.sum fun a _ =>
        (christ_c a i j).mul (spoke_crop.price hx a)))).mono (by simp)

end Garden.patch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
