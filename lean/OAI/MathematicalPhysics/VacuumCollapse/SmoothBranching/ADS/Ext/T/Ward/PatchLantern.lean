module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward.PatchLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Lamp.PatchPrism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Cartesian realization

Relating sharp tensors in the atlas and in computational coordinates,
for the private restoration (ADS `tprivate`).

* `Page` lemmas including width of the view.
* `pack`, `encode`: encode a (localized) metric perturbation in
  Cartesian coordinates. Global lifting and width. Maintain symmetry,
  cost and discrete spacetime periods.
* `Fits`, `Shows`: a weathered Cartesian metric displays an atlas field.
  Given realization at zero weather, shift fibers to handle all weather.
  Shining of the Cartesian components.
* `seatDen`: given a Cartesian density, take a corresponding density
  in the chart. Use sharp regularity plus tiny period to show they are
  related by pullback.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Ell Rotate
open scoped Matrix

variable [Request] [Design] [Block]
variable {c : Space} {w : ℝ} {p : KV 4}

/-! ## View of a page -/

namespace Space

variable (c)

theorem mer_ring (p : KV 4) : c.center + rZ • c.ring p = bot2 p := by
  rw [ring, smul_inv_smul₀ (mon_pos rVal).ne', add_sub_cancel]

theorem atlas_ring (p : KV 4) : c.atlas (c.ring p) (top2 p) = p := by
  rw [atlas, mer_ring, stack2_eta]

theorem ring_hol (U : Set (KV 4)) : Hol c.ring U :=
  (Hol.const _).smul ((hol_bot2 Hol.id).sub (.const _))

theorem ring_lifts (U : Set (KV 4)) : LiftsOn c.ring U :=
  (LiftsOn.const _).smul ((lifts_bot2 LiftsOn.id).sub (.const _))

theorem ring_mem {q} (hq : q ∈ disc w p) :
    c.ring q ∈ disc (w - rVal) (c.ring p) := by
  show High (w - rVal) _
  rw [ring, ring, ← smul_sub, sub_sub_sub_cancel_right,
    show bot2 q - bot2 p = bot2 (q-p) from ext2 rfl rfl]
  simpa only [neg_add_eq_sub] using
    (ExactPrice.mon rVal).inv.price.smul_high (high_bot hq)

theorem shift_hol (U : Set (KV 2 × KV 4)) : Hol (Function.uncurry c.shift) U :=
  Hol.id.fst.add ((Hol.const _).mulVecZ (hol_top2 Hol.id.snd))

theorem shift_lifts (U : Set (KV 2 × KV 4)) : LiftsOn (Function.uncurry c.shift) U :=
  LiftsOn.id.fst.add ((LiftsOn.const _).mulVec (lifts_top2 LiftsOn.id.snd))

theorem shift_mem (hs : Price (-w) c.slope)
    {φ ψ : KV 2} {q} (hψ : ψ ∈ disc 0 φ) (hq : q ∈ disc w p) :
    c.shift ψ q ∈ disc 0 (c.shift φ p) := by
  show High 0 _
  rw [shift, shift, add_sub_add_comm, ← Matrix.mulVec_sub,
    show top2 q - top2 p = top2 (q-p) from ext2 rfl rfl]
  obtain ⟨r,hr,h⟩ := high_top hq
  exact High.add hψ ⟨-w+r, by simpa, hs.mulVec h⟩

end Space

namespace Page

variable {V R : Type} [AddCommGroup V] [Module K V] [Arcs V] [Reps V R] {f g : Sheet V}

theorem mono (hf : Page c w f) {r} (hr : w ≤ r) : Page c r f where
  lifts := hf.lifts
  reg := hf.reg
  width h ψ := (hf.width h ψ).mono (fun _ k => High.mono k (sub_le_sub_right hr _))

/-- Only wind, not other ring/chart particulars, matters.
Also permits narrowing the region. -/
theorem of (hf : Page c w f) {c' : Space} (hw : c'.wind = c.wind)
    (h : c'.region ⊆ c.region) : Page c' w f where
  lifts := hf.lifts.mono (fun _ hz => ⟨h hz.1,hz.2⟩)
  reg := by rw [hw]; exact hf.reg.mono h
  width hz := hf.width (h hz)

theorem restrict (hf : Page c w f) {D : Set (KV 2)} (h : D ⊆ c.region) :
    Page {c with region := D} w f := hf.of rfl h

theorem congr (hf : Page c w f)
    (wide : ∀ Z ∈ c.region, disc (w - rVal) Z ⊆ c.region) (e : Set.EqOn f g c.region) :
    Page c w g where
  lifts := hf.lifts.congr (fun _ hz => congrFun (e hz.1) _)
  reg := hf.reg.congr e
  width hz ψ := (hf.width hz ψ).congr (fun _ h => congrFun (e (wide _ hz h)) ψ)

theorem zero : Page c w (0 : Sheet V) := ⟨.const _, fun _ _ => .const _, .zero⟩

theorem view_lifts (hf : Page c w f) :
    LiftsOn (Function.uncurry (c.view f)) {s | c.ring s.2 ∈ c.region} :=
  hf.lifts.comp
    (((c.ring_lifts Set.univ).comp LiftsOn.id.snd (fun _ _ => trivial)).pair (c.shift_lifts _))
    (fun _ h => ⟨h,trivial⟩)

variable [Prices V] [Cart V]

theorem add [AddCommGroup R] [RepsGroup V R] (hf : Page c w f) (hg : Page c w g) :
    Page c w (f + g) :=
  ⟨hf.lifts.add hg.lifts, fun hz _ => (hf.width hz _).add (hg.width hz _), hf.reg.add hg.reg⟩

theorem sub [AddCommGroup R] [RepsGroup V R] (hf : Page c w f) (hg : Page c w g) :
    Page c w (f - g) :=
  ⟨hf.lifts.sub hg.lifts, fun hz _ => (hf.width hz _).sub (hg.width hz _), hf.reg.sub hg.reg⟩

variable [ArcTheory] [FourierTheory]

theorem joint (hf : Page c w f) {Z} (h : disc (w - rVal) Z ⊆ c.region) (ψ) :
    Hol (Function.uncurry f) (disc (w - rVal) Z ×ˢ disc 0 ψ) :=
  fun a ha ma => arc_diag (fun t u => f (a t).1 (a u).2)
    (fun _ ht => (hf.reg.trig (h (ma ht).1)).hol ψ ha.snd (fun _ hu => (ma hu).2))
    (fun _ _ => hf.width (h mem_disc_self) _ ha.fst (fun _ ht => (ma ht).1))

theorem view_joint (hf : Page c w f) (hs : Price (-w) c.slope)
    (h : disc (w - rVal) (c.ring p) ⊆ c.region) (φ) :
    Hol (Function.uncurry (c.view f)) (disc 0 φ ×ˢ disc w p) :=
  (hf.joint h (c.shift φ p)).comp
    (((c.ring_hol Set.univ).comp Hol.id.snd (fun _ _ => trivial)).pair (c.shift_hol _))
    (fun _ hx => ⟨c.ring_mem hx.2, c.shift_mem hs hx.1 hx.2⟩)

theorem view_hol (hf : Page c w f) (hs : Price (-w) c.slope)
    (h : disc (w - rVal) (c.ring p) ⊆ c.region) (φ) :
    Hol (c.view f φ) (disc w p) :=
  (hf.view_joint hs h φ).comp ((Hol.const φ).pair .id) (fun _ h => ⟨mem_disc_self,h⟩)

end Page

variable {A : KMat 2 2}

/-! ## Fiber steps -/

theorem top_step (A : KMat 2 2) (p : KV 4) (t z : K) :
    top2 (p + step A t z) = top2 p + A⁻¹ *ᵥ vec2 t z :=
  ext2 rfl rfl

theorem bot_step (A : KMat 2 2) (p : KV 4) (t z : K) :
    bot2 (p + step A t z) = bot2 p :=
  ext2 (add_zero _) (add_zero _)

theorem domain_step (A : KMat 2 2) (hp : p ∈ Atlas.domain) (t z : K) :
    p + step A t z ∈ Atlas.domain := by
  show Shadows _ _
  rw [bot_step]; exact hp

namespace Space

variable (c)

theorem ring_step (A : KMat 2 2) (p : KV 4) (t z : K) :
    c.ring (p + step A t z) = c.ring p := by
  rw [ring, bot_step]; rfl

/-- Phase increment in response to fiber step. -/
@[expose] def hop (A : KMat 2 2) (t z : K) : KV 2 :=
  c.slope *ᵥ (A⁻¹ *ᵥ vec2 t z)

theorem shift_step (A : KMat 2 2) (φ p) (t z : K) :
    c.shift φ (p + step A t z) = c.shift φ p + c.hop A t z := by
  rw [shift, top_step, Matrix.mulVec_add, ← add_assoc]; rfl

theorem view_step (A : KMat 2 2) {V : Type} (f : Sheet V) (φ p) (t z : K) :
    c.view f φ (p + step A t z) = c.view f (φ + c.hop A t z) p := by
  rw [view_eq, ring_step, shift_step, shift, add_right_comm]; rfl

theorem hop_deck {u : K} (h : CartInt (c.hop A 0 u)) {k : K} (ik : IntK k) :
    CartInt (c.hop A 0 (u*k)) := by
  rw [hop, show vec2 0 (u*k) = k • vec2 0 u from ext2 (mul_zero _).symm (mul_comm _ _),
    Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact cartInt_pi.mpr fun i => cartInt_k.mpr (ik.mul (cartInt_k.mp (cartInt_pi.mp h i)))

end Space

theorem Page.view_step {V S : Type} [AddCommGroup V] [Module K V] [Arcs V] [Reps V S]
    {f : Sheet V} (hf : Page c w f) (hp : c.ring p ∈ c.region)
    {t z} (h : CartInt (c.hop A t z)) (φ) :
    c.view f φ (p + step A t z) = c.view f φ p := by
  rw [Space.view_eq, Space.ring_step, Space.shift_step]
  exact (hf.reg.trig hp).periodic _ _ h

/-! ## Packing a metric perturbation -/

open Classical in
/-- Realize a metric perturbation in Cartesian coordinates. Arbitrary
branch inside, extend by zero outside. -/
def pack (c : Space) (A : KMat 2 2) (g : Tensor) (φ : KV 2) (x : KV 4) : KMat 4 4 :=
  if x ∈ Mer.tube then
    let p := Classical.epsilon (fun p => p ∈ Atlas.domain ∧ cart A p = x)
    (jac A p)⁻¹ᵀ * c.view g φ p * (jac A p)⁻¹
  else 0

@[expose] def encode (c : Space) (A : KMat 2 2) (g : Tensor) : KV 4 → KMat 4 4 :=
  pack c A g 0

/-- The enabling assumptions for packing. -/
structure Encodable (c : Space) (A : KMat 2 2) (w : ℝ) (g : Tensor) : Prop where
  all : c.region = Set.univ
  frame : Frame A
  nonneg : 0 ≤ w
  slope : Price (-w) c.slope
  loop : CartInt (c.slope *ᵥ (A⁻¹ *ᵥ vec2 0 (2*K.pi)))
  page : Page c w g
  small : ∃ y, Shadows y 0 ∧ ∃ q : ℝ, 0 < q ∧
    ∀ Z ψ, ¬ Price q (c.center + rZ • Z - y) → g Z ψ = 0

theorem pack_zero (c : Space) (A : KMat 2 2) (g : Tensor) (φ : KV 2)
    {x} (hx : x ∉ Mer.tube) : pack c A g φ x = 0 := by rw [pack, ite_eq_right hx]

section
variable {n : ℕ} {J G H : KMat n n}

theorem Frame.conjugate (h : Frame J) :
    G = Jᵀ * H * J ↔ H = J⁻¹ᵀ * G * J⁻¹ := by
  constructor
  · rintro rfl
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, mul_assoc,
      mul_assoc, Matrix.mul_nonsing_inv _ h.unit, Matrix.transpose_one, one_mul, mul_one]
  · rintro rfl
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, mul_assoc,
      mul_assoc, Matrix.nonsing_inv_mul _ h.unit, Matrix.transpose_one, one_mul, mul_one]

theorem Frame.cost (h : Frame J) {r} (hg : Price r G) :
    Price r (Jᵀ * G * J) := by simpa using (h.transpose.price.matMul hg).matMul h.price

end

variable {g : Tensor}

namespace Encodable

variable (h : Encodable c A w g)
include h

theorem mem (Z : KV 2) : Z ∈ c.region := by rw [h.all]; trivial

variable [Atlas.Geometry]

theorem formula (hp : p ∈ Atlas.domain) (φ) :
    pack c A g φ (cart A p) = (jac A p)⁻¹ᵀ * c.view g φ p * (jac A p)⁻¹ := by
  rw [pack, ite_eq_left (cart_maps A hp)]
  have m : ∃ q, q ∈ Atlas.domain ∧ cart A q = cart A p := ⟨p,hp,rfl⟩
  let q := Classical.epsilon (fun q => q ∈ Atlas.domain ∧ cart A q = cart A p)
  change (jac A q)⁻¹ᵀ * c.view g φ q * (jac A q)⁻¹ = _
  obtain ⟨hq,e⟩ : q ∈ Atlas.domain ∧ _ := Classical.epsilon_spec m
  obtain ⟨k,ik,hk⟩ := (h.frame.cart_eq_cart hp hq).mp e
  rw [jac_same hq hp e, hk, h.page.view_step (h.mem _) (c.hop_deck h.loop ik)]

theorem pack_cart (hp : p ∈ Atlas.domain) (φ) :
    c.view g φ p = (jac A p)ᵀ * pack c A g φ (cart A p) * jac A p :=
  (h.frame.jac_frame hp).conjugate.mpr (h.formula hp φ)

theorem encode_cart (hp : p ∈ Atlas.domain) :
    c.view g 0 p = (jac A p)ᵀ * encode c A g (cart A p) * jac A p :=
  h.pack_cart hp 0

theorem symm (hg : c.Sym g) (φ x) : (pack c A g φ x).IsSymm := by
  by_cases hx : x ∈ Mer.tube
  · obtain ⟨p,hp,rfl⟩ := h.frame.cart_surj hx
    rw [h.formula hp, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Space.view_eq, (hg (h.mem _) _).eq, mul_assoc]
  · rw [pack_zero _ _ _ _ hx, Matrix.IsSymm, Matrix.transpose_zero]

theorem cost {r} (hg : c.Cost r g) (φ x) : Price r (pack c A g φ x) := by
  by_cases hx : x ∈ Mer.tube
  · obtain ⟨p,hp,rfl⟩ := h.frame.cart_surj hx
    rw [h.formula hp]
    exact (h.frame.jac_frame hp).inv.cost (hg (h.mem _) _)
  · rw [pack_zero _ _ _ _ hx]
    exact .zero

theorem cost_sub {g'} (h' : Encodable c A w g') {r} (hg : c.Cost r (g - g')) (φ x) :
    Price r (pack c A g φ x - pack c A g' φ x) := by
  by_cases hx : x ∈ Mer.tube
  · obtain ⟨p,hp,rfl⟩ := h.frame.cart_surj hx
    rw [h.formula hp, h'.formula hp, ← sub_mul, ← mul_sub]
    exact (h.frame.jac_frame hp).inv.cost (hg (h.mem _) _)
  · rw [pack_zero _ _ _ _ hx, pack_zero _ _ _ _ hx, sub_zero]
    exact .zero

omit h in
private theorem tube_az (t z : K) {x} (hx : x ∈ Mer.tube) :
    (Iso.az t z).pos x ∈ Mer.tube := by
  rw [az_pos]
  exact Atlas.Geometry.tube_rot z (Atlas.Geometry.tube_shiftT t hx)

theorem period {t z : K} (hi : CartInt (c.slope *ᵥ (A⁻¹ *ᵥ vec2 t z))) (φ x) :
    pack c A g φ ((Iso.az t z).pos x) =
      (Iso.az t z).m * pack c A g φ x * (Iso.az t z).mᵀ := by
  by_cases hx : x ∈ Mer.tube
  · obtain ⟨p,hp,rfl⟩ := h.frame.cart_surj hx
    rw [az_pos, ← h.frame.cart_add, h.formula (domain_step _ hp _ _), h.formula hp,
      h.frame.jac_add, ← az_m t z, h.page.view_step (h.mem _) hi,
      Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (Iso.az t z).orth',
      Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [mul_assoc]
  · have hh : (Iso.az t z).pos x ∉ Mer.tube := by
      intro ht
      apply hx
      rw [← (Iso.az t z).pos_symm_pos x, Iso.symm_az]
      exact tube_az _ _ ht
    rw [pack_zero _ _ _ _ hh, pack_zero _ _ _ _ hx, mul_zero, zero_mul]

end Encodable

theorem Frame.jac_inv_lifts [Atlas.Geometry] (ha : Frame A) :
    LiftsOn (fun p => (jac A p)⁻¹) Atlas.domain :=
  ⟨fun p => ((jac_lifts A).model p)⁻¹, fun _ hp _ hx =>
    Reads.inv_mat ((jac_lifts A).models hp hx) (ha.jac_frame hp).det.ne_zero⟩

theorem Frame.jac_inv_hol [Atlas.Geometry] [ArcTheory] (ha : Frame A)
    (hp : p ∈ Atlas.domain) :
    Hol (fun q => (jac A q)⁻¹) (disc 0 p) :=
  (ha.jac_hol hp).matrix_invZ (fun _ h => (ha.jac_frame (Atlas.Geometry.domain_open hp h)).det)

namespace Encodable

variable [Atlas.Geometry] [AxK.Theory] (h : Encodable c A w g)
include h

private theorem lifts_tube : LiftsOn (Function.uncurry (pack c A g)) (Set.univ ×ˢ Mer.tube) := by
  apply h.frame.lifts_of_cart
  have j : LiftsOn (fun s => (jac A s.2)⁻¹) ((Set.univ : Set (KV 2)) ×ˢ Atlas.domain) :=
    h.frame.jac_inv_lifts.comp LiftsOn.id.snd (fun _ hs => hs.2)
  have jt : LiftsOn (fun s => (jac A s.2)⁻¹ᵀ) ((Set.univ : Set (KV 2)) ×ˢ Atlas.domain) :=
    j.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
  exact ((jt.matMul (h.page.view_lifts.mono (fun _ _ => h.mem _))).matMul j).congr
    (fun _ hs => (h.formula hs.2 _).symm)

theorem lifts : Lifts (Function.uncurry (pack c A g)) := by
  obtain ⟨y,hy,r,hr,k⟩ := h.small
  refine lifts_of_narrow h.lifts_tube hr hy ?_
  rintro ⟨φ,x⟩ hn
  have hx : x ∈ Mer.tube := by
    by_contra n
    exact hn (pack_zero _ _ _ _ n)
  refine ⟨hx, ?_⟩
  obtain ⟨p,hp,rfl⟩ := h.frame.cart_surj hx
  show Price _ (Mer.project (cart A p) - y)
  rw [project_cart _ hp, ← c.mer_ring p]
  by_contra n
  apply hn
  rw [Function.uncurry_apply_pair, h.formula hp, Space.view_eq, k _ _ n, mul_zero, zero_mul]

variable [ArcTheory] [FourierTheory]

private theorem width_cart (hp : p ∈ Atlas.domain) (φ) :
    Hol (Function.uncurry (pack c A g)) (disc w (φ, cart A p)) := by
  apply h.frame.hol_of_cart hp h.nonneg
  have j : Hol (fun s => (jac A s.2)⁻¹) (disc w (φ,p)) :=
    (h.frame.jac_inv_hol hp).comp Hol.id.snd (fun _ hs => (High.snd hs).mono h.nonneg)
  have v : Hol (Function.uncurry (c.view g)) (disc w (φ,p)) :=
    (h.page.view_joint h.slope (p:=p) (fun _ _ => h.mem _) φ).mono
      (fun _ hs => ⟨(High.fst hs).mono h.nonneg,High.snd hs⟩)
  exact ((j.transposeZ.matMulZ v).matMulZ j).congr (fun _ hs =>
    (h.formula (Atlas.Geometry.domain_open hp ((High.snd hs).mono h.nonneg)) _).symm)

theorem uniform : UniformZ w (Function.uncurry (pack c A g)) where
  lifts := h.lifts
  hol := by
    rintro ⟨φ,x⟩
    by_cases hx : x ∈ Mer.tube
    · obtain ⟨p,hp,rfl⟩ := h.frame.cart_surj hx
      exact h.width_cart hp _
    · refine (Hol.const 0).congr (fun s hs => (pack_zero c A g s.1 (x:=s.2) ?_).symm)
      intro ht
      apply hx
      have k : s.2 ∈ disc 0 x := (High.snd hs).mono h.nonneg
      exact Atlas.Geometry.tube_open ht (by rw [disc_eq k]; exact mem_disc_self)

theorem uniform_fixed (φ : KV 2) : UniformZ w (pack c A g φ) := by
  suffices ∀ f : KV 2 → KV 4 → KMat 4 4,
      UniformZ w (Function.uncurry f) → UniformZ w (f φ) from this _ h.uniform
  exact fun _ hf => ⟨hf.lifts.comp ((LiftsOn.const φ).pair .id) (fun _ _ => trivial),
    fun x => (hf.hol (φ,x)).comp ((Hol.const φ).pair .id) (fun _ hx => High.pair mem_disc_self hx)⟩

theorem uniform_encode : UniformZ w (encode c A g) := h.uniform_fixed _

end Encodable

/-! ## Realizations, weather and lamps -/

/-- Lamp matched with a chart. -/
structure Fits (l : Lamp) (c : Space) (A : KMat 2 2) : Prop where
  center : l.center = c.center
  size : l.size = rZ
  wind : l.wind = c.wind
  frame : Frame A
  phase (t z) : c.slope *ᵥ (A⁻¹ *ᵥ vec2 t z) = l.phase t z

/-- Translation realizing each spectator offset. -/
structure Key (l : Lamp) (R : KMat 2 2) : Prop where
  price : Price 0 R
  right (φ) : l.phase ((R *ᵥ φ) 0) ((R *ᵥ φ) 1) = φ

/-- Realize in all weather. -/
@[expose] def Shows (c : Space) (A : KMat 2 2) (g : Tensor)
    (G : KV 2 → KV 4 → KMat 4 4) : Prop :=
  ∀ ⦃p⦄, c.ring p ∈ c.region → ∀ φ,
    c.view g φ p = (jac A p)ᵀ * G φ (cart A p) * jac A p

variable {l : Lamp} {R : KMat 2 2}

theorem Fits.region (h : Fits l c A) (D : Set (KV 2)) :
    Fits l { c with region := D } A :=
  ⟨h.center,h.size,h.wind,h.frame,h.phase⟩

theorem Fits.hop (h : Fits l c A) (t z) : c.hop A t z = l.phase t z := h.phase t z

theorem Realizes.shows [Atlas.Geometry] {G} (hr : Realizes c A g G)
    (h : Fits l c A) (hk : Key l R) :
    Shows c A g (weatherMetric R G) := by
  intro p hp φ
  let t := (R *ᵥ φ) 0
  let z := (R *ᵥ φ) 1
  have hp' : c.ring (p + step A t z) ∈ c.region := by rwa [Space.ring_step]
  have e := hr hp'
  rw [Space.view_step, zero_add, h.hop, show l.phase t z = φ from hk.right φ,
    h.frame.jac_add, h.frame.cart_add, Matrix.transpose_mul] at e
  simp only [weatherMetric, motion, az_m, az_pos]
  rw [e]
  simp only [t, z, mul_assoc]

/-- Atlas point at given ring location and computational fiber coordinates. -/
@[expose] def focus (l : Lamp) (A : KMat 2 2) (Z : KV 2) (t z : K) : KV 4 :=
  stack2 (A⁻¹ *ᵥ vec2 t z) (l.mer Z)

/-- Jacobian there, which does not depend on time. -/
@[expose] def pane (l : Lamp) (A : KMat 2 2) (Z : KV 2) (z : K) : KMat 4 4 :=
  jac A (focus l A Z 0 z)

variable {Z : KV 2}

theorem focus_dom (A : KMat 2 2) (hz : Shadows (l.mer Z) 0) (t z) :
    focus l A Z t z ∈ Atlas.domain := by
  show Shadows _ _
  rwa [focus, bot2_stack2]

theorem Frame.cart_focus (ha : Frame A) (l : Lamp) (Z t z) :
    cart A (focus l A Z t z) = l.X Z t z := by
  rw [focus, cart, polar, top2_stack2, bot2_stack2, ha.right]
  rfl

theorem focus_add (l : Lamp) (A : KMat 2 2) (Z t z a b) :
    focus l A Z (t+a) (z+b) = focus l A Z t z + step A a b := by
  rw [focus, focus, step, show vec2 (t+a) (z+b) = vec2 t z + vec2 a b from ext2 rfl rfl,
    Matrix.mulVec_add]
  exact ext4 rfl rfl (add_zero _).symm (add_zero _).symm

theorem Frame.pane_rot [Atlas.Geometry] (ha : Frame A) (l : Lamp) (Z z b) :
    pane l A Z (z+b) = AxK.rotM b * pane l A Z z := by
  simpa only [zero_add, pane] using
    (congrArg (jac A) (focus_add l A Z 0 z 0 b)).trans (ha.jac_add ..)

theorem Frame.jac_focus [Atlas.Geometry] (ha : Frame A) (l : Lamp) (Z t z) :
    jac A (focus l A Z t z) = pane l A Z z := by
  have e := (congrArg (jac A) (focus_add l A Z 0 z t 0)).trans (ha.jac_add ..)
  rwa [← az_m 0, Iso.az_zero, Iso.m_ident, one_mul, zero_add, add_zero] at e

theorem Frame.pane_frame [Atlas.Geometry] (ha : Frame A) (hz : Shadows (l.mer Z) 0) (z) :
    Frame (pane l A Z z) := ha.jac_frame (focus_dom _ hz _ _)

@[expose] def tz (A : KMat 2 2) (p : KV 4) := A *ᵥ top2 p

namespace Fits

variable (h : Fits l c A)
include h

theorem mer (Z) : l.mer Z = c.center + rZ • Z := by rw [Lamp.mer, h.center, h.size]

theorem mer_ring (p) : l.mer (c.ring p) = bot2 p :=
  (h.mer _).trans (c.mer_ring p)

theorem focus_ring (p) :
    focus l A (c.ring p) (tz A p 0) (tz A p 1) = p := by
  rw [focus, h.mer_ring, vec2_eta, tz, h.frame.left, stack2_eta]

theorem ring_focus (Z t z) : c.ring (focus l A Z t z) = Z := by
  rw [focus, h.mer]; exact c.ring_atlas _ _

theorem view_focus {V : Type} (f : Sheet V) (φ Z t z) :
    c.view f φ (focus l A Z t z) = f Z (φ + l.phase t z) := by
  rw [Space.view_eq, h.ring_focus, Space.shift, focus, top2_stack2, h.phase]

theorem cart_X (p) :
    cart A p = l.X (c.ring p) (tz A p 0) (tz A p 1) := by
  rw [← h.frame.cart_focus, h.focus_ring]

theorem jac_pane [Atlas.Geometry] (p) :
    jac A p = pane l A (c.ring p) (tz A p 1) := by
  rw [← h.frame.jac_focus l _ (tz A p 0), h.focus_ring]

end Fits

section
variable {V : Type} [Arcs V] {f : KV 4 → V}

private theorem through_arc [ArcTheory] (ha : Frame A)
    (hf : ∀ p ∈ Atlas.domain, Hol f (disc 0 p)) (t : K)
    {z : K → KV 2} (hz : Arc z) (hm : ∀ i ∈ delta, Shadows (l.mer (z i)) 0)
    {u : K → K} {b} (hu : Arc u) (hb : Set.MapsTo u delta (disc 0 b)) :
    Arc (fun i => f (focus l A (z i) t (u i))) := by
  have m : Arc (fun i => l.mer (z i)) := (Arc.const _).add ((Arc.const _).smul hz)
  have a : Arc (fun i => A⁻¹ *ᵥ vec2 t (u i)) :=
    ((Hol.const _).mulVecZ (hol_vec2 (.const t) .id)) hu (Set.mapsTo_univ ..)
  refine hf _ (focus_dom A (hm _ zero_mem_delta) t b)
    ((hol_stack2 Hol.id.fst Hol.id.snd) (a.pair m) (Set.mapsTo_univ ..)) (fun i hi => ?_)
  have top := ha.inv.mem (w := vec2 t b) (v := vec2 t (u i)) (p := 0) (by
    show High 0 _
    refine high_pi_iff.mpr (fun j => ?_)
    fin_cases j
    · exact mem_disc_self (x:=t)
    · exact hb hi)
  have bot := m.high_sub (fun _ hi => (hm _ hi).price) hi zero_mem_delta
  change High _ _ at top ⊢
  refine high_pi_iff.mpr (fun j => ?_)
  fin_cases j
  · exact top.apply 0
  · exact top.apply 1
  · exact bot.apply 0
  · exact bot.apply 1

variable [AddCommGroup V] [Module K V] [ArcTheory] [FourierTheory] {D : Set (KV 2)}

theorem Frame.focus_glows (ha : Frame A)
    (hm : ∀ Z ∈ D, Shadows (l.mer Z) 0)
    (hf : ∀ p ∈ Atlas.domain, Hol f (disc 0 p)) (t : K) :
    Lamp.Glows l.wind D (fun Z z _ => f (focus l A Z t z)) where
  slow hz _ _ _ hu hb := through_arc ha hf t (.const _) (fun _ _ => hm _ hz) hu hb
  reg _ := .plain fun _ hz md =>
    through_arc ha hf t hz.arc (fun _ hi => hm _ (md hi)) (.const _) (fun _ _ => mem_disc_self)

theorem Frame.focus_lit {S : Type} [Reps V S] (ha : Frame A)
    (hl : l.Ready D w) (hf : ∀ p ∈ Atlas.domain, Hol f (disc 0 p))
    (h : LiftsOn f Atlas.domain) (t : K) :
    Lamp.LitUp l.wind D w (fun Z z _ => f (focus l A Z t z)) where
  toGlows := ha.focus_glows (fun _ => hl.mer) hf t
  width hz _ _ _ hu md :=
    through_arc ha hf t hu (fun _ hi => hl.mer (hl.wide hz (md hi))) (.const _)
      (fun _ _ => mem_disc_self)
  lifts := h.comp (lifts_stack2
      ((LiftsOn.const A⁻¹).mulVec (lifts_vec2 (.const t) LiftsOn.id.snd.fst))
      ((LiftsOn.const _).add ((LiftsOn.const l.size).smul LiftsOn.id.fst)))
    (fun _ hz => focus_dom _ (hl.mer hz.1) ..)

end

section

variable {G : KV 2 → KV 4 → KMat 4 4}

theorem Shows.restrict (h : Shows c A g G) {D : Set (KV 2)} (k : D ⊆ c.region) :
    Shows { c with region := D } A g G := fun _ hp => h (k hp)

theorem Shows.congr (h : Shows c A g G) {g'} (e : Set.EqOn g g' c.region) :
    Shows c A g' G := by
  intro p hp φ
  rw [← h hp, Space.view_eq, Space.view_eq, e hp]

theorem Shows.add (h : Shows c A g G) {g' G'} (h' : Shows c A g' G') :
    Shows c A (g + g') (fun φ x => G φ x + G' φ x) := by
  intro p hp φ
  change c.view g φ p + c.view g' φ p =
    (jac A p)ᵀ * (G φ _ + G' φ _) * jac A p
  rw [h hp, h' hp, mul_add, add_mul]

end

namespace Shows

variable {G : KV 2 → KV 4 → KMat 4 4} [Atlas.Geometry]

theorem at_X (hg : Shows c A g G) (h : Fits l c A) (hz : Z ∈ c.region) (t z φ) :
    g Z (φ + l.phase t z) =
      (pane l A Z z)ᵀ * G φ (l.X Z t z) * pane l A Z z := by
  rw [← h.view_focus g, hg (p:=focus l A Z t z) (by rwa [h.ring_focus]),
    h.frame.cart_focus, h.frame.jac_focus]

theorem profile (hg : Shows c A g G) (h : Fits l c A) (hz : Z ∈ c.region)
    (hm : Shadows (l.mer Z) 0) (t z ψ) :
    l.profile (Function.uncurry G) Z t z ψ =
      (pane l A Z z)⁻¹ᵀ * g Z ψ * (pane l A Z z)⁻¹ := by
  apply (h.frame.pane_frame hm z).conjugate.mp
  change _ = _ * G (ψ - _) (l.X Z t z) * _
  rw [← hg.at_X h hz, sub_add_cancel]

variable [ArcTheory] [FourierTheory]

theorem shines (hg : Shows c A g G) (h : Fits l c A)
    (hm : ∀ Z ∈ c.region, Shadows (l.mer Z) 0)
    (hr : Luma.Reg c.wind c.region g) :
    l.Shines c.region (Function.uncurry G) := by
  have a : Lamp.Glows l.wind c.region (fun Z _ => g Z) := by
    rw [h.wind]; exact .of_reg hr
  have b : Lamp.Glows l.wind c.region (fun Z z _ => (pane l A Z z)⁻¹) :=
    h.frame.focus_glows hm (fun _ => h.frame.jac_inv_hol) 0
  have bt := b.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
  exact Lamp.shines_of_glows ((bt.bilinear a (LinearMap.mul K _)).bilinear b (LinearMap.mul K _))
    (fun _ hz => hg.profile h hz (hm _ hz))

end Shows

section

variable [Atlas.Geometry] [ArcTheory] [FourierTheory]

theorem Realizes.shines {G} (hg : Realizes c A g G)
    (h : Fits l c A) (hk : Key l R)
    (hm : ∀ Z ∈ c.region, Shadows (l.mer Z) 0)
    (hr : Luma.Reg c.wind c.region g) :
    l.Shines c.region (Function.uncurry (weatherMetric R G)) :=
  (hg.shows h hk).shines h hm hr

theorem Realizes.spectrum [AxK.Theory] {G} (hg : Realizes c A g G)
    (h : Fits l c A) (hk : Key l R)
    (hm : ∀ Z ∈ c.region, Shadows (l.mer Z) 0)
    (hr : Luma.Reg c.wind c.region g)
    (hw : 0 ≤ w) (hu : UniformZ w G)
    {C : KMat 4 4} (he : ∀ x, ¬ Price 0 (AxK.srad x) → G x = C) :
    l.Spectrum c.region w (fun s => weatherMetric R G (Lamp.hue s.1) s.2) :=
  Lamp.spectrum_of_lower (uniform_weather hk.price hw hu he) (hg.shines h hk hm hr)

end

/-! ## Wall and periodicity -/

/-- Lamp image over a meridian domain. -/
@[expose] def wall (l : Lamp) (D : Set (KV 2)) : Set (KV 4) :=
  {x | ∃ Z ∈ D, ∃ t z, x = l.X Z t z}

variable {D : Set (KV 2)}

theorem X_wall (l : Lamp) (hz : Z ∈ D) (t z) : l.X Z t z ∈ wall l D :=
  ⟨Z,hz,t,z,rfl⟩

theorem wall_mono (l : Lamp) {D' : Set (KV 2)} (h : D ⊆ D') : wall l D ⊆ wall l D' := by
  rintro _ ⟨Z,hz,t,z,rfl⟩
  exact X_wall _ (h hz) t z

theorem wall_wide [AxK.Theory] [ArcTheory] [ElemTheory] (h : l.Ready D w)
    {x} (hx : x ∈ wall l D) : disc w x ⊆ wall l D := by
  obtain ⟨Z,hz,t,z,rfl⟩ := hx
  intro y hy
  obtain ⟨h₁,_,h₂⟩ := Lamp.jog_spec (h.mer hz) h.size t z h.pos.le hy
  rw [add_sub_cancel] at h₂
  exact ⟨_,h.wide hz h₁,_,_,h₂.symm⟩

namespace Fits

variable (h : Fits l c A)
include h

theorem dom (hm : ∀ Z ∈ D, Shadows (l.mer Z) 0)
    (hp : c.ring p ∈ D) : p ∈ Atlas.domain :=
  show Shadows (bot2 p) 0 from h.mer_ring p ▸ hm _ hp

theorem cart_wall (hp : c.ring p ∈ D) : cart A p ∈ wall l D := by
  rw [h.cart_X]; exact X_wall _ hp _ _

theorem wall_surj : Set.SurjOn (cart A) {p | c.ring p ∈ D} (wall l D) := by
  rintro _ ⟨Z,hz,t,z,rfl⟩
  exact ⟨focus l A Z t z, show c.ring _ ∈ D by rwa [h.ring_focus], h.frame.cart_focus ..⟩

theorem wall_tube [Atlas.Geometry] (hm : ∀ Z ∈ D, Shadows (l.mer Z) 0) :
    wall l D ⊆ Mer.tube := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := h.wall_surj hx
  exact cart_maps _ (h.dom hm hp)

theorem row (v : KV 2) :
    c.slope *ᵥ v = l.phase ((A *ᵥ v) 0) ((A *ᵥ v) 1) := by
  rw [← h.phase, vec2_eta, h.frame.left]

theorem price_slope (hl : l.Ready D w) : Price (-w) c.slope := by
  intro i j
  have v := h.frame.mv (v:=Pi.single j 1) (p:=0) (by
    intro k
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero)
  have q : Price (-w) (c.slope *ᵥ Pi.single j 1) := by
    rw [h.row, Lamp.phase]
    simpa only [zero_add] using ((v.apply 0).smul hl.freq).add ((v.apply 1).smul hl.num)
  simpa using q.apply i

end Fits

/-- Integer rotations and phase periodicity. -/
structure Strobe (l : Lamp) (mz : K) : Prop where
  int : IntK mz
  ne : mz ≠ 0
  high : High 0 mz⁻¹
  phase {t z} : Wraps mz t z → CartInt (l.phase t z)

variable {mz : K}

theorem Fits.loop (h : Fits l c A) (hs : Strobe l mz) :
    CartInt (c.slope *ᵥ (A⁻¹ *ᵥ vec2 0 (2*K.pi))) := by
  rw [h.phase]
  apply hs.phase
  exact .angle (by rw [mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne')]
                   exact hs.int)

namespace Encodable

variable [Atlas.Geometry]

theorem runs (he : Encodable c A w g) (h : Fits l c A) (hs : Strobe l mz) (φ) :
    Runs mz (pack c A g φ) := by
  rintro _ ⟨t,z,rfl,hz⟩
  apply he.period
  rw [h.phase]
  exact hs.phase hz

theorem shows (he : Encodable c A w g) (h : Fits l c A)
    (hm : ∀ Z ∈ D, Shadows (l.mer Z) 0) :
    Shows { c with region := D } A g (pack c A g) :=
  fun _ hp => he.pack_cart (h.dom hm hp)

theorem spectrum [AxK.Theory] [ArcTheory] [FourierTheory]
    (he : Encodable c A w g) (h : Fits l c A)
    (hm : ∀ Z ∈ D, Shadows (l.mer Z) 0) :
    l.Spectrum D w (fun s => pack c A g (Lamp.hue s.1) s.2) :=
  Lamp.spectrum_of_lower he.uniform ((he.shows h hm).shines (h.region D) hm
    (he.page.reg.mono (fun Z _ => he.mem Z)))

end Encodable

/-! ## Returning a density

Given a Cartesian density with the sharp regularity and periods, we
take a density in the chart via a distinguished slice. Show the
pullback formula is actually valid on the entire disk. We know
constancy along time after phase compensation, and for azimuth use
the high-valued period to force constancy as well.
-/

/-- Contravariant density on pulling back.
We will have negative Jacobian determinant. -/
@[expose] def den (J F : KMat 4 4) : KMat 4 4 :=
  (-J.det) • (J⁻¹ * F * J⁻¹ᵀ)

theorem den_sub (J F G) : den J (F - G) = den J F - den J G := by
  simp only [den, mul_sub, sub_mul, smul_sub]

theorem den_symm (J) {F} (h : Matrix.IsSymm F) : (den J F).IsSymm := by
  rw [den, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, h.eq, mul_assoc]

theorem den_rot [AxK.Theory] (z : K) (J F : KMat 4 4) :
    den (AxK.rotM z * J) (AxK.rotM z * F * (AxK.rotM z)ᵀ) = den J F := by
  have hu : (AxK.rotM z)ᵀ * AxK.rotM z = 1 := by
    rw [← az_m 0]
    exact (Iso.az 0 z).orth
  rw [den, Matrix.det_mul, AxK.det_rotM, one_mul, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv hu, Matrix.transpose_mul, Matrix.transpose_transpose, den]
  simp only [mul_assoc]
  rw [← mul_assoc (AxK.rotM z)ᵀ, hu, one_mul, ← mul_assoc (AxK.rotM z)ᵀ, hu, one_mul]

theorem den_mul (J P F) : den J (den P F) = -den (P * J) F := by
  simp only [den, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.det_mul,
    Matrix.mul_inv_rev, Matrix.transpose_mul, mul_assoc, neg_mul_neg]
  rw [mul_comm J.det, neg_smul, neg_neg]

namespace Frame

variable {J : KMat 4 4} {q : ℝ}

theorem den_inv (h : Frame J) (F) : den J⁻¹ (den J F) = F := by
  rw [den_mul, Matrix.mul_nonsing_inv _ h.unit]
  simp [den]

theorem den_price (h : Frame J) {F} (hf : Price q F) : Price q (den J F) := by
  simpa [den] using h.det.price.neg.smul
    ((h.inv.price.matMul hf).matMul h.inv.transpose.price)

theorem den_iff (h : Frame J) (F) : Price q (den J F) ↔ Price q F :=
  ⟨fun hd => (h.den_inv F) ▸ h.inv.den_price hd, h.den_price⟩

end Frame

section

local notation "State" => KV 2 × KV 4

/-- Take the density at fiber zero. -/
@[expose] def seatDen (l : Lamp) (A : KMat 2 2) (F : State → KMat 4 4) : Tensor :=
  fun Z ψ => den (pane l A Z 0) (F (ψ,l.X Z 0 0))

variable {F : State → KMat 4 4}

/-- Full profile of the density. -/
@[expose] def paneDen (l : Lamp) (A : KMat 2 2) (F : State → KMat 4 4)
    (Z : KV 2) (z : K) (ψ : KV 2) :=
  den (pane l A Z z) (l.profile F Z 0 z ψ)

theorem paneDen_zero (l : Lamp) (A : KMat 2 2) (F : State → KMat 4 4) (Z ψ) :
    paneDen l A F Z 0 ψ = seatDen l A F Z ψ := by
  simp only [paneDen, Lamp.profile, Lamp.state, Lamp.phase, zero_smul, add_zero, sub_zero, seatDen]

variable [Atlas.Geometry] [ArcTheory] [FourierTheory]

theorem Frame.lit_pane (ha : Frame A) (hl : l.Ready D w) :
    Lamp.LitUp l.wind D w (fun Z z _ => pane l A Z z) :=
  ha.focus_lit hl (fun _ => ha.jac_hol) (jac_lifts _) 0

theorem Frame.lit_pane_inv (ha : Frame A) (hl : l.Ready D w) :
    Lamp.LitUp l.wind D w (fun Z z _ => (pane l A Z z)⁻¹) :=
  ha.focus_lit hl (fun _ => ha.jac_inv_hol) ha.jac_inv_lifts 0

private theorem Frame.lit_pane_det (ha : Frame A) (hl : l.Ready D w) :
    Lamp.LitUp l.wind D w (fun Z z _ => -(pane l A Z z).det) :=
  ha.focus_lit (f:=fun p => -(jac A p).det) hl (fun _ hp => (ha.jac_hol hp).detZ.neg)
    ⟨fun p => -((jac_lifts A).model p).det, fun _ hp _ hx =>
      ((jac_lifts A).models hp hx).det.neg⟩ 0

variable [ElemTheory]

theorem Frame.lit_paneDen (ha : Frame A) (hl : l.Ready D w)
    (hf : l.Shines D F) (hu : UniformZ w F) :
    Lamp.LitUp l.wind D w (paneDen l A F) := by
  have p := hl.litUp hf hu.lifts (fun _ _ _ _ => hu.hol _)
  have i := ha.lit_pane_inv hl
  have t := i.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
  exact (ha.lit_pane_det hl).bilinear
    ((i.bilinear p (LinearMap.mul K _)).bilinear t (LinearMap.mul K _)) (LinearMap.lsmul K _)

end

section

variable {V S : Type} [AddCommGroup V] [Module K V] [Arcs V] [Reps V S]
  {f : KV 2 → K → KV 2 → V}

theorem Fits.page_lit (h : Fits l c A) (hf : Lamp.LitUp l.wind c.region w f) (z) :
    Page c w (fun Z => f Z z) where
  lifts := hf.lifts.comp (LiftsOn.id.fst.pair ((LiftsOn.const z).pair LiftsOn.id.snd))
    (fun _ hx => ⟨hx.1,trivial⟩)
  width hz := hf.width hz z
  reg := by rw [← h.wind]; exact hf.reg z

variable [Prices V] [Cart V] [AddCommGroup S] [Module ℝ S] [RepsCart V S]

/-- Remove the azimuthal argument using the discrete period.
It is enough to have the period at fixed unshifted offsets. -/
theorem Strobe.fixed [IntegrationTheory] [FourierTheory]
    (hs : Strobe l mz) (hf : Lamp.LitUp l.wind D w f)
    (hz : Z ∈ D)
    (per : ∀ z φ, f Z (z + twist mz) (φ + l.phase 0 (z + twist mz)) =
      f Z z (φ + l.phase 0 z))
    (z ψ) : f Z z ψ = f Z 0 ψ := by
  refine hf.fixed_twist (twist_high hs.high) (twist_ne hs.ne)
    (hs.phase (wraps_twist hs.ne)) hz (fun u φ => ?_) z ψ
  have e := per u (φ - l.phase 0 u)
  have e' : l.phase 0 (u + twist mz) = l.phase 0 u + l.phase 0 (twist mz) := by
    simpa using Lamp.phase_add (l:=l) 0 u 0 (twist mz)
  rwa [e', ← add_assoc, sub_add_cancel] at e

end

section

local notation "State" => KV 2 × KV 4
variable [Atlas.Geometry] [ArcTheory] [FourierTheory] [ElemTheory]
variable {F : State → KMat 4 4}

theorem Fits.page_seatDen (h : Fits l c A) (hl : l.Ready c.region w)
    (hf : l.Shines c.region F) (hu : UniformZ w F) :
    Page c w (seatDen l A F) := by
  have lit := h.frame.lit_paneDen hl hf hu
  rw [show seatDen l A F = fun Z => paneDen l A F Z 0 from
    funext fun _ => funext fun _ => (paneDen_zero ..).symm]
  exact h.page_lit lit _

variable [AxK.Theory] [IntegrationTheory]

theorem Fits.view_seatDen (h : Fits l c A) (hl : l.Ready c.region w)
    (hs : Strobe l mz) (hf : l.Shines c.region F) (hu : UniformZ w F)
    (per : ∀ φ, Runs mz (fun x => F (φ,x))) (hp : c.ring p ∈ c.region) (φ) :
    c.view (seatDen l A F) φ p = den (jac A p) (F (φ, cart A p)) := by
  let Z := c.ring p
  let t := tz A p 0
  let z := tz A p 1
  have eq : focus l A Z t z = p := h.focus_ring p
  rw [← eq, h.view_focus, h.frame.jac_focus, h.frame.cart_focus, ← paneDen_zero]
  have lit := h.frame.lit_paneDen hl hf hu
  have per' : ∀ u ψ,
      paneDen l A F Z (u + twist mz) (ψ + l.phase 0 (u + twist mz)) =
      paneDen l A F Z u (ψ + l.phase 0 u) := by
    intro u ψ
    simp only [paneDen, Lamp.profile, Lamp.state, add_sub_cancel_right]
    rw [h.frame.pane_rot, Lamp.X_yaw,
      (per ψ).axial (wraps_twist hs.ne).2, den_rot]
  have e := hf.still (Z:=Z) hp t z (φ + l.phase t z)
  rw [← hs.fixed lit hp per' z, paneDen, ← e, Lamp.profile, Lamp.state, add_sub_cancel_right]

end

section

variable {F : KV 2 × KV 4 → KMat 4 4}

theorem seatDen_symm (l : Lamp) (c : Space) (A : KMat 2 2) (hf : ∀ s, (F s).IsSymm) :
    c.Sym (seatDen l A F) := fun _ _ _ => den_symm _ (hf _)

theorem Fits.cost_seatDen [Atlas.Geometry] (h : Fits l c A)
    (hm : ∀ Z ∈ c.region, Shadows (l.mer Z) 0)
    {r} (hf : ∀ x ∈ wall l c.region, ∀ φ, Price r (F (φ,x))) :
    c.Cost r (seatDen l A F) :=
  fun _ hz _ => (h.frame.pane_frame (hm _ hz) _).den_price (hf _ (X_wall _ hz _ _) _)

theorem seatDen_sub (l : Lamp) (A : KMat 2 2) (F H : KV 2 × KV 4 → KMat 4 4) :
    seatDen l A (F - H) = seatDen l A F - seatDen l A H :=
  funext fun _ => funext fun _ => den_sub ..

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward
