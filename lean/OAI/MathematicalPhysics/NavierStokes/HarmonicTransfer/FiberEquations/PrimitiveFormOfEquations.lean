module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic

/-!
# The primitive form of the equations

Paper II, A14 "The pressure on a closed layer." Volume compatibility
and pressure integration are encoded equivalently by local q derivatives
and matching throughout all virtual strips, or by actual primitive formulas.
See `Page.volume` and `Page.pressure`. Here the stack primitive, accounting
for pitch and many-cell blocks, is abstracted via `Page.Stack`.
Also basic identities for area (volume coordinate) including inversion,
and `Page.Static.kin` relating its time derivative to kinematics.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

namespace Page

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
  {p : Page X B L E} {s t : Set X}

/-! ## The global primitive in abstract form -/

/-- Primitive starting at i, and its value up to the outer edge. -/
def Rises (p : Page X B L E) (s : Set X) (i : B) (f : L) (o : B) (g : L) : Prop :=
  p.Layer s f (p.lift i + p.mount g) ∧ p.Base s o (i + p.total g)

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Stack]
  {i o : B} {f g : L}

lemma joins_primitive (hs : s ⊆ p.dom) (i g) :
    p.Joins s i (p.lift i + p.mount g) (i + p.total g) := by
  simpa only [add_zero] using (joins_lift hs i).add ((p.joins_mount g).mono hs)

lemma dq_primitive (i g) : p.dq (p.lift i + p.mount g) = p.pitch * g := by
  rw [map_add, dq_lift, dq_mount, zero_add]

lemma Joins.unique (h : p.Joins s i f o) (hs : s ⊆ p.dom) {k o'}
    (h' : p.Joins s i k o') (hd : p.Layer s (p.dq f) (p.dq k)) :
    p.Layer s f k ∧ p.Base s o o' := by
  have j := h.sub h'
  rw [sub_self] at j
  rw [← Layer.sub_zero, ← Base.sub_zero]
  exact join_unique hs j (by rwa [map_sub, Layer.sub_zero])

lemma Rises.joins (h : p.Rises s i f o g) (hs : s ⊆ p.dom) : p.Joins s i f o :=
  (joins_primitive hs i g).congr .refl h.1.symm h.2.symm

lemma Rises.dq (h : p.Rises s i f o g) (hs : s ⊆ p.dom) :
    p.Layer s (p.dq f) (p.pitch * g) :=
  (h.1.dq hs).right (dq_primitive ..)

lemma Joins.rises (h : p.Joins s i f o) (hs : s ⊆ p.dom)
    (hd : p.Layer s (p.dq f) (p.pitch * g)) : p.Rises s i f o g :=
  h.unique hs (joins_primitive hs i g) (hd.right (dq_primitive ..).symm)

lemma rises_iff (hs : s ⊆ p.dom) :
    p.Rises s i f o g ↔ p.Joins s i f o ∧ p.Layer s (p.dq f) (p.pitch * g) :=
  ⟨fun h => ⟨h.joins hs, h.dq hs⟩, fun h => h.1.rises hs h.2⟩

lemma Joins.mount (h : p.Joins s 0 f o) (hs : s ⊆ p.dom)
    (hd : p.Layer s (p.dq f) (p.pitch * g)) :
    p.Layer s (p.mount g) f ∧ p.Base s (p.total g) o :=
  ((joins_mount g).mono hs).unique hs h (hd.symm.left (dq_mount g).symm)

lemma mount_eq (h : p.Joins p.dom 0 f o) (hd : p.dq f = p.pitch * g) :
    p.mount g = f ∧ p.total g = o := by
  have a := h.mount Set.Subset.rfl (.of_eq hd)
  exact ⟨p.extL a.1, p.extB a.2⟩

lemma Layer.mount_total (h : p.Layer s f g) (hs : s ⊆ p.dom) :
    p.Layer s (p.mount f) (p.mount g) ∧ p.Base s (p.total f) (p.total g) :=
  ((joins_mount g).mono hs).mount hs (by rw [dq_mount]; exact Layer.refl.mul h.symm)

lemma Layer.mount (h : p.Layer s f g) (hs : s ⊆ p.dom) :
    p.Layer s (p.mount f) (p.mount g) := (h.mount_total hs).1

lemma Layer.total (h : p.Layer s f g) (hs : s ⊆ p.dom) :
    p.Base s (p.total f) (p.total g) := (h.mount_total hs).2

variable (p)

lemma mount_dh_eq (a f) :
    p.mount (p.dhL a f) = p.dhL a (p.mount f) ∧
      p.total (p.dhL a f) = p.dh a (p.total f) := by
  apply mount_eq
  · have h := (p.joins_mount f).dh p.patch_dom a
    rwa [map_zero] at h
  · rw [dq_dhL, dq_mount, dhL_mul, dhL_pitch, zero_mul, zero_add]

lemma dtL_mount (f) : p.dtL (p.mount f) = p.mount (p.dtL f) :=
  (p.mount_dh_eq .time f).1.symm

lemma dt_total (f) : p.dt (p.total f) = p.total (p.dtL f) :=
  (p.mount_dh_eq .time f).2.symm

lemma dxL_mount (f) : p.dxL (p.mount f) = p.mount (p.dxL f) :=
  (p.mount_dh_eq .space f).1.symm

lemma dx_total (f) : p.dx (p.total f) = p.total (p.dxL f) :=
  (p.mount_dh_eq .space f).2.symm

lemma daL_mount (f) : p.daL (p.mount f) = p.mount (p.daL f) :=
  (p.mount_dh_eq .angle f).1.symm

lemma da_total (f) : p.da (p.total f) = p.total (p.daL f) :=
  (p.mount_dh_eq .angle f).2.symm

lemma mount_total_lift_mul (i f) :
    p.mount (p.lift i * f) = p.lift i * p.mount f ∧ p.total (p.lift i * f) = i * p.total f := by
  apply mount_eq
  · have h := (joins_lift Set.Subset.rfl i).mul (p.joins_mount f)
    rwa [mul_zero] at h
  · rw [dq_mul, dq_lift, zero_mul, zero_add, dq_mount, mul_left_comm]

lemma mount_lift_mul (i f) : p.mount (p.lift i * f) = p.lift i * p.mount f :=
  (p.mount_total_lift_mul i f).1

lemma total_lift_mul (i f) : p.total (p.lift i * f) = i * p.total f :=
  (p.mount_total_lift_mul i f).2

variable {p}

omit [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Stack] in
lemma Quiet.mul_left (h : p.Quiet s f) (g) : p.Quiet s (g * f) :=
  fun x hx b j y hy q hq cq => by rw [map_mul, h x hx b j y hy q hq cq, mul_zero]

omit [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Stack] in
lemma Quiet.joins (h : p.Quiet s f) : p.Joins s 0 f 0 := by
  intro x hx
  have z (r : LayerCharging.Face) (hy : r.y ∈ yBand.dom) :
      p.lev x r.block r.strip r.y r.q f = 0 :=
    h x hx _ _ _ hy _ r.q_mem (by
      unfold LayerCharging.Face.q Strip.stop Strip.start
      split_ifs <;> first | exact qBand.lo_rim | exact qBand.hi_rim)
  rw [map_zero]
  exact {
    inner := z .first zero_mem_yBand
    outer := z .last zero_mem_yBand
    kiss k := (z _ k.y_left).trans (z _ k.y_right).symm
  }

lemma Quiet.mount (h : p.Quiet s f) (hs : s ⊆ p.dom) :
    p.Layer s (p.mount (p.dq f)) (p.pitch * f) ∧ p.Base s (p.total (p.dq f)) 0 :=
  (h.mul_left _).joins.mount hs (by rw [dq_mul, dq_pitch, zero_mul, zero_add]; exact .refl)

/-- Integrated continuity (vertical flux vanishes thanks to zero vertical
drift in the collars). -/
lemma mass_total (hs : s ⊆ p.dom) {l : Film L}
    (hm : p.Layer s (p.continuity l) 0) (hq : p.Quiet s l.w) :
    p.Base s (p.dt (p.total l.m) + p.dx (p.total (l.m * l.u)) +
      p.da (p.total (l.m * l.v))) 0 := by
  have h := hm.total hs
  rw [continuity, map_add, map_add, map_add, ← dt_total, ← dx_total,
    ← da_total, map_zero] at h
  exact ((Base.refl.add ((hq.mul_left l.m).mount hs).2.symm).trans h).left (add_zero _)

end Page

/-! ## Volume coordinate -/

namespace Wall
variable [Scale]
variable {A : Type} [NormedCommRing A] [NormedAlgebra 𝓒 A]
  (w : Wall A) (dx : A → A)

def q : A := (2⁻¹ : 𝓒) • (w.nr * w.g dx 0 + w.R * w.gSlope dx)

def c : A := (3⁻¹ : 𝓒) • (w.nr * w.gSlope dx)

lemma area_cubic (h) :
    w.area dx h = w.jac dx 0 * h + w.q dx * h ^ 2 + w.c dx * h ^ 3 := by
  rw [area, jac, r, zero_mul, add_zero, q, c, smul_mul_assoc, smul_mul_assoc]

omit [Scale] [NormedAlgebra 𝓒 A] in
lemma g_affine (h) : w.g dx h = w.g dx 0 + w.gSlope dx * h := by
  unfold g er ez gSlope
  ring

lemma two_mul_q : 2 * w.q dx = w.nr * w.g dx 0 + w.R * w.gSlope dx := by
  rw [← map_ofNat (algebraMap 𝓒 A) 2, ← Algebra.smul_def, q,
    smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

lemma three_mul_c : 3 * w.c dx = w.nr * w.gSlope dx := by
  rw [← map_ofNat (algebraMap 𝓒 A) 3, ← Algebra.smul_def, c,
    smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

lemma jac_quad (h) :
    w.jac dx h = w.jac dx 0 + 2 * w.q dx * h + 3 * w.c dx * h ^ 2 := by
  rw [two_mul_q, three_mul_c, jac, g_affine, jac, r, r]
  ring

/-- Chain rule for area. -/
lemma d_area (d : A →L[𝓒] A) (hd : ∀ a b, d (a * b) = d a * b + a * d b) (h) :
    d (w.area dx h) = w.jac dx h * d h +
      d (w.jac dx 0) * h + d (w.q dx) * h ^ 2 + d (w.c dx) * h ^ 3 := by
  rw [area_cubic, map_add, map_add, hd, hd, hd,
    Leibniz.pow hd, Leibniz.pow hd, w.jac_quad dx h]
  push_cast
  ring

/-- Inverse to area. `b` should be the reciprocal of the reference Jacobian. -/
def lower (b y : A) : A := Cub.root (b * y) (-(b * w.q dx)) (-(b * w.c dx))

variable [IsUltrametricDist A]

section
omit [Scale] [NormedAlgebra 𝓒 A]

lemma cubic_inj {b j q c x y : A} (hj : b * j = 1) (hq : ‖b * q‖ ≤ 1) (hc : ‖b * c‖ ≤ 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (h : j * x + q * x ^ 2 + c * x ^ 3 = j * y + q * y ^ 2 + c * y ^ 3) : x = y := by
  apply Cub.unique (b := -(b * q)) (c := -(b * c)) _ _ hx hy
  · linear_combination b * h - (x - y) * hj
  · rwa [norm_neg]
  · rwa [norm_neg]

end

variable {w dx} {b y : A}

variable [CompleteSpace A] (hq : ‖b * w.q dx‖ ≤ 1) (hc : ‖b * w.c dx‖ ≤ 1)
  (hy : ‖b * y‖ < 1)
include hq hc hy

lemma norm_lower : ‖w.lower dx b y‖ ≤ ‖b * y‖ :=
  Cub.norm_root hy (by rwa [norm_neg]) (by rwa [norm_neg])

lemma area_lower_sub :
    let h := w.lower dx b y
    w.area dx h - y = (b * w.jac dx 0 - 1) * (y - w.q dx * h ^ 2 - w.c dx * h ^ 3) := by
  intro h
  have e : h = b * y + -(b * w.q dx) * h ^ 2 + -(b * w.c dx) * h ^ 3 :=
    Cub.root_eq hy (by rwa [norm_neg]) (by rwa [norm_neg])
  rw [area_cubic]
  linear_combination w.jac dx 0 * e

lemma area_lower (hj : b * w.jac dx 0 = 1) : w.area dx (w.lower dx b y) = y :=
  sub_eq_zero.mp <| (area_lower_sub hq hc hy).trans (by rw [hj, sub_self, zero_mul])

end Wall

namespace Page

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
  {p : Page X B L E} {s t : Set X}

/-- Pointwise non-degeneracy and coefficient bounds, with inverse
reference Jacobian b. -/
structure Shape (p : Page X B L E) (s : Set X) (w : Wall B) (b : B) : Prop where
  jac : p.Base s (b * w.jac p.dx 0) 1
  q : ∀ x ∈ s, ‖p.ev x (b * w.q p.dx)‖ ≤ 1
  c : ∀ x ∈ s, ‖p.ev x (b * w.c p.dx)‖ ≤ 1

structure Short (p : Page X B L E) (s : Set X) (i : B) (h : L) (o : B) : Prop where
  inner : ∀ x ∈ s, ‖p.ev x i‖ < 1
  layer : ∀ x ∈ s, ∀ b j, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    ‖p.lev x b j y q h‖ < 1
  outer : ∀ x ∈ s, ‖p.ev x o‖ < 1

variable {i o b : B} {h : L} {w : Wall B}

lemma Short.site (hs : p.Short s i h o) {x} (hx : x ∈ s) (a) :
    ‖p.site x a (i, h, o)‖ < 1 := by
  cases a with
  | inner => exact hs.inner x hx
  | outer => exact hs.outer x hx
  | layer _ _ _ hy _ hq => exact hs.layer x hx _ _ _ hy _ hq

lemma Shape.cubic_inj [IsUltrametricDist E] (hs : p.Shape s w b) {x} (hx : x ∈ s) {u v : E}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    let A (t : E) := p.ev x (w.jac p.dx 0) * t + p.ev x (w.q p.dx) * t ^ 2 +
      p.ev x (w.c p.dx) * t ^ 3
    A u = A v → u = v :=
  Wall.cubic_inj (b := p.ev x b)
    (by rw [← map_mul, hs.jac x hx, map_one])
    (by rw [← map_mul]; exact hs.q x hx)
    (by rw [← map_mul]; exact hs.c x hx)
    hu hv

lemma Shape.area_inj [IsUltrametricDist E] (hs : p.Shape s w b)
    (hi : ∀ x ∈ s, ‖p.ev x i‖ < 1) (ho : ∀ x ∈ s, ‖p.ev x o‖ < 1)
    (ha : p.Base s (w.area p.dx i) (w.area p.dx o)) : p.Base s i o :=
  fun x hx => hs.cubic_inj hx (hi _ hx) (ho _ hx) (by
    simpa only [Wall.area_cubic, map_add, map_mul, map_pow] using ha x hx)

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E]
section
variable [p.Sound]

lemma short_of_norm (hi : ‖i‖ < 1) (hh : ‖h‖ < 1) (ho : ‖o‖ < 1) : p.Short s i h o where
  inner x _ := (p.norm_ev_le x i).trans_lt hi
  layer x _ b j y _ q _ := (p.norm_lev_le x b j y q h).trans_lt hh
  outer x _ := (p.norm_ev_le x o).trans_lt ho

lemma shape_of_norm (hj : p.Base s (b * w.jac p.dx 0) 1)
    (hq : ‖b * w.q p.dx‖ ≤ 1) (hc : ‖b * w.c p.dx‖ ≤ 1) :
    p.Shape s w b where
  jac := hj
  q x _ := (p.norm_ev_le x _).trans hq
  c x _ := (p.norm_ev_le x _).trans hc

variable (p w)

lemma lift_g (i) : p.lift (w.g p.dx i) = (p.wall w).g p.dxL (p.lift i) := by
  simp only [Wall.g, Wall.er, Wall.ez, map_sub, lift_mul, map_add, ← dxL_lift]
  rfl

lemma lift_gSlope : p.lift (w.gSlope p.dx) = (p.wall w).gSlope p.dxL := by
  simp only [Wall.gSlope, map_sub, lift_mul, ← dxL_lift]
  rfl

lemma lift_jac (i) : p.lift (w.jac p.dx i) = (p.wall w).jac p.dxL (p.lift i) := by
  rw [Wall.jac, Wall.jac, lift_mul, lift_g, Wall.r, map_add, lift_mul]
  rfl

lemma lift_jac_zero : p.lift (w.jac p.dx 0) = (p.wall w).jac p.dxL 0 := by
  rw [lift_jac, map_zero]

lemma lift_q : p.lift (w.q p.dx) = (p.wall w).q p.dxL := by
  rw [Wall.q, map_smul, map_add, lift_mul, lift_mul, lift_g, map_zero, lift_gSlope]
  rfl

lemma lift_c : p.lift (w.c p.dx) = (p.wall w).c p.dxL := by
  rw [Wall.c, map_smul, lift_mul, lift_gSlope]
  rfl

lemma area_layer (h) :
    (p.wall w).area p.dxL h = p.lift (w.jac p.dx 0) * h +
      p.lift (w.q p.dx) * h ^ 2 + p.lift (w.c p.dx) * h ^ 3 := by
  rw [Wall.area_cubic, lift_jac_zero, lift_q, lift_c]

lemma dq_area (h) : p.dq ((p.wall w).area p.dxL h) = (p.wall w).jac p.dxL h * p.dq h := by
  rw [Wall.d_area _ _ _ p.dq_mul, ← lift_jac_zero, ← lift_q, ← lift_c]
  simp only [dq_lift, zero_mul, add_zero]

lemma site_area {x} (hx : x ∈ p.dom) (a) :
    p.site x a (w.area p.dx i, (p.wall w).area p.dxL h, w.area p.dx o) =
      p.ev x (w.jac p.dx 0) * p.site x a (i, h, o) +
      p.ev x (w.q p.dx) * p.site x a (i, h, o) ^ 2 +
      p.ev x (w.c p.dx) * p.site x a (i, h, o) ^ 3 := by
  rw [area_layer, Wall.area_cubic, w.area_cubic _ o,
    ← site_lift hx a, ← site_lift hx a, ← site_lift hx a]
  simp only [← map_mul, ← map_pow, ← map_add]
  rfl

variable {p w}

lemma Joins.area (hh : p.Joins s i h o) (hs : s ⊆ p.dom) (w : Wall B) :
    p.Joins s (w.area p.dx i) ((p.wall w).area p.dxL h) (w.area p.dx o) :=
  joins_of_link fun _ hx a b l => by
    rw [site_area _ _ (hs hx), site_area _ _ (hs hx), hh.link hx l]

variable [IsUltrametricDist E]

lemma Shape.joins_area (hw : p.Shape s w b) (hs : s ⊆ p.dom) (hh : p.Short s i h o) :
    p.Joins s (w.area p.dx i) ((p.wall w).area p.dxL h) (w.area p.dx o) ↔
      p.Joins s i h o := by
  refine ⟨fun hj => joins_of_link fun x hx a b l => ?_, fun hj => hj.area hs w⟩
  have e := hj.link hx l
  rw [site_area _ _ (hs hx), site_area _ _ (hs hx)] at e
  exact hw.cubic_inj hx (hh.site hx a) (hh.site hx b) e

lemma Shape.area_layer_inj (hw : p.Shape s w b) (hs : s ⊆ p.dom) {k : L}
    (hh : ∀ x ∈ s, ∀ c j, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom, ‖p.lev x c j y q h‖ < 1)
    (hk : ∀ x ∈ s, ∀ c j, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom, ‖p.lev x c j y q k‖ < 1)
    (ha : p.Layer s ((p.wall w).area p.dxL h) ((p.wall w).area p.dxL k)) : p.Layer s h k := by
  intro x hx c j y hy q hq
  apply hw.cubic_inj hx (hh x hx c j y hy q hq) (hk x hx c j y hy q hq)
  simpa only [area_layer, map_add, map_mul, map_pow, lev_lift _ _ _ (hs hx) hy hq]
    using ha x hx c j y hy q hq

end

section Volume

variable [p.Stack] {m : L}

lemma Joins.volume (hh : p.Joins s i h o) (hs : s ⊆ p.dom)
    (hv : p.Layer s ((p.wall w).jac p.dxL h * p.dq h) (p.pitch * m)) :
    p.Rises s (w.area p.dx i) ((p.wall w).area p.dxL h) (w.area p.dx o) m :=
  (hh.area hs w).rises hs (by rw [dq_area]; exact hv)

/-- Height is a primitive of the layer density in volume coordinates. -/
lemma volume [IsUltrametricDist E] (hs : s ⊆ p.dom)
    (hw : p.Shape s w b) (hh : p.Short s i h o) :
    (p.Joins s i h o ∧ p.Layer s ((p.wall w).jac p.dxL h * p.dq h) (p.pitch * m)) ↔
      p.Rises s (w.area p.dx i) ((p.wall w).area p.dxL h) (w.area p.dx o) m := by
  rw [rises_iff hs, dq_area, hw.joins_area hs hh]

end Volume

/-! ## Pressure -/

omit [Scale] in
lemma jac_cancel {A : Type*} [NormedCommRing A] [IsUltrametricDist A] {b j q c h x y : A}
    (hj : b * j = 1) (hq : ‖b * q‖ ≤ 1) (hc : ‖b * c‖ ≤ 1) (hh : ‖h‖ < 1) :
    (j + 2 * q * h + 3 * c * h ^ 2) * x = (j + 2 * q * h + 3 * c * h ^ 2) * y → x = y := by
  intro e
  have hs := delta_small hq hc hh
  have e' : (2 * (b * q) * h + 3 * (b * c) * h ^ 2) * (x - y) = -(x - y) := by
    linear_combination b * e - (x - y) * hj
  by_contra hxy
  have := (norm_mul_le ..).trans_lt (mul_lt_of_lt_one_left
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hs)
  rw [e', norm_neg] at this
  exact lt_irrefl _ this

variable {m f g : L} {a : Trip L}

section
variable [p.Sound]

lemma Shape.jac_cancel [IsUltrametricDist E]
    (hw : p.Shape s w b) (hs : s ⊆ p.dom)
    (hh : ∀ x ∈ s, ∀ c j, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom, ‖p.lev x c j y q h‖ < 1)
    (hv : p.Layer s ((p.wall w).jac p.dxL h * f) ((p.wall w).jac p.dxL h * g)) :
    p.Layer s f g := by
  intro x hx c j y hy q hq
  apply Page.jac_cancel
    (show p.ev x b * p.ev x (w.jac p.dx 0) = 1 by rw [← map_mul, hw.jac x hx, map_one])
    (show ‖p.ev x b * p.ev x (w.q p.dx)‖ ≤ 1 by rw [← map_mul]; exact hw.q x hx)
    (show ‖p.ev x b * p.ev x (w.c p.dx)‖ ≤ 1 by rw [← map_mul]; exact hw.c x hx)
    (hh x hx c j y hy q hq)
  rw [Wall.jac_quad, ← lift_jac_zero, ← lift_q, ← lift_c] at hv
  simpa only [map_mul, map_add, map_pow, map_ofNat, lev_lift _ _ _ (hs hx) hy hq]
    using hv x hx c j y hy q hq

variable (p w)

lemma dq_r (h) : p.dq (p.r w h) = p.dq h * p.lift w.nr := by
  change p.dq (p.lift w.R + h * p.lift w.nr) = _
  rw [map_add, dq_mul, dq_lift, dq_lift, mul_zero, add_zero, zero_add]

lemma dq_z (h) : p.dq (p.z w h) = p.dq h * p.lift w.nz := by
  change p.dq (p.lift w.Z + h * p.lift w.nz) = _
  rw [map_add, dq_mul, dq_lift, dq_lift, mul_zero, add_zero, zero_add]

lemma pressure_strip (h f : L) (a : Trip L) :
    p.Layer s (p.dq f + p.dq (p.r w h) * a.r + p.dq (p.z w h) * a.z) 0 ↔
      p.Layer s (p.dq f) (p.dq h * (-(p.wall w).normal a)) := by
  have e : p.dq f + p.dq (p.r w h) * a.r + p.dq (p.z w h) * a.z =
      p.dq f - p.dq h * (-(p.wall w).normal a) := by
    rw [dq_r, dq_z, Wall.normal, mul_neg, sub_neg_eq_add, mul_add, ← add_assoc,
      ← mul_assoc, ← mul_assoc]
    rfl
  rw [e, Layer.sub_zero]

end

/-- Pressure as a primitive. Here `a` is acceleration minus force,
and `g` is the scalar integrating source, taking account of density
(relative to the meridian and angular coordinates on the fiber). -/
lemma pressure [p.Stack] [IsUltrametricDist E]
    (hs : s ⊆ p.dom) (hw : p.Shape s w b)
    (hh : ∀ x ∈ s, ∀ c j, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom, ‖p.lev x c j y q h‖ < 1)
    (hv : p.Layer s ((p.wall w).jac p.dxL h * p.dq h) (p.pitch * m))
    (hg : p.Layer s ((p.wall w).jac p.dxL h * g) (-m * (p.wall w).normal a)) :
    (p.Joins s i f o ∧
      p.Layer s (p.dq f + p.dq (p.r w h) * a.r + p.dq (p.z w h) * a.z) 0) ↔
      p.Rises s i f o g := by
  rw [pressure_strip, rises_iff hs]
  have e : p.Layer s (p.dq h * (-(p.wall w).normal a)) (p.pitch * g) := by
    apply hw.jac_cancel hs hh
    rw [mul_left_comm _ p.pitch, ← mul_assoc]
    rw [neg_mul, ← mul_neg] at hg
    exact (hv.mul .refl).trans ((Layer.refl.mul hg.symm).left (mul_assoc ..).symm)
  exact and_congr_right fun _ => ⟨fun h => h.trans e, fun h => h.trans e.symm⟩

/-! ## Static meridian -/

variable [p.Sound]

def Fixed (p : Page X B L E) (s : Set X) (f : B) : Prop := p.Base s (p.dt f) 0

namespace Fixed

variable {r z : B}

section
omit [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

lemma zero : p.Fixed s 0 := Base.of_eq (map_zero _)

lemma add (hr : p.Fixed s r) (hz : p.Fixed s z) : p.Fixed s (r + z) := by
  rw [Fixed, map_add]; exact (Base.add hr hz).right (zero_add _)

lemma sub (hr : p.Fixed s r) (hz : p.Fixed s z) : p.Fixed s (r - z) := by
  rw [Fixed, map_sub]; exact (Base.sub hr hz).right (sub_self _)

lemma smul (hr : p.Fixed s r) (y : 𝓒) : p.Fixed s (y • r) := by
  rw [Fixed, map_smul]; exact (Base.smul hr y).right (smul_zero _)

end

lemma mul (hr : p.Fixed s r) (hz : p.Fixed s z) : p.Fixed s (r * z) := by
  rw [Fixed, dt_mul]
  exact ((Base.mul hr .refl).add (Base.refl.mul hz)).right (by rw [zero_mul, mul_zero, zero_add])

lemma dx (hr : p.Fixed s r) (hs : p.Patch s) : p.Fixed s (p.dx r) := by
  rw [Fixed, dt_dx]; exact (Base.dx hr hs).right (map_zero _)

end Fixed

omit [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound] in
lemma Base.fixed {r : B} (hr : p.Base s (p.dt r) 0) : p.Fixed s r := hr

namespace Static

variable (hw : p.Static s w)
include hw

lemma dt_area (hs : p.Patch s) (h : B) :
    p.Base s (p.dt (w.area p.dx h)) (w.jac p.dx h * p.dt h) := by
  have r := hw.R.fixed
  have z := hw.Z.fixed
  have a := hw.nr.fixed
  have b := hw.nz.fixed
  have er := (r.dx hs).add (Fixed.zero.mul (a.dx hs))
  have ez := (z.dx hs).add (Fixed.zero.mul (b.dx hs))
  have g := (a.mul ez).sub (b.mul er)
  have gs := (a.mul (b.dx hs)).sub (b.mul (a.dx hs))
  have jac : p.Fixed s (w.jac p.dx 0) := (r.add (Fixed.zero.mul a)).mul g
  have q : p.Fixed s (w.q p.dx) := ((a.mul g).add (r.mul gs)).smul _
  have c : p.Fixed s (w.c p.dx) := (a.mul gs).smul _
  rw [Wall.d_area _ _ _ p.dt_mul]
  exact (((Base.refl.add (Base.mul jac .refl)).add (Base.mul q .refl)).add
    (Base.mul c .refl)).right (by simp only [zero_mul, add_zero])

lemma dt_r (h : B) : p.Base s (p.dt (w.r h)) (p.dt h * w.nr) := by
  rw [Wall.r, map_add, dt_mul]
  exact (hw.R.add (Base.refl.add (Base.refl.mul hw.nr))).right
    (by rw [mul_zero, add_zero, zero_add])

lemma dt_z (h : B) : p.Base s (p.dt (w.z h)) (p.dt h * w.nz) := by
  rw [Wall.z, map_add, dt_mul]
  exact (hw.Z.add (Base.refl.add (Base.refl.mul hw.nz))).right
    (by rw [mul_zero, add_zero, zero_add])

lemma kin (hs : p.Patch s) (h : B) (v : Trip B) :
    p.Base s (p.kin w h v) (w.flux p.dx p.da h v - p.dt (w.area p.dx h)) := by
  apply Base.refl.sub
  have hv : p.TripBEq s (p.dt (w.r h), p.dt (w.z h), 0)
      (p.dt h * w.nr, p.dt h * w.nz, 0) :=
    ⟨hw.dt_r h, hw.dt_z h, .refl⟩
  refine (flux_congr hs .refl .refl hv).trans ((hw.dt_area hs h).right ?_).symm
  unfold Wall.jac Wall.g Wall.flux Wall.fluxH Wall.fluxX Wall.fluxA
  dsimp only [Trip.r, Trip.z, Trip.a]
  ring

end Static

end Page

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
