module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Mask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak

/-!
# Reading an optical plate: interface

A plate has an energy and a mixed generator encoding its relation to
a comparison (target) energy. Mixed coordinates combine the position
on the reference side with momentum on the target side. Time is
passive. See `Plate` and `Plate.target`.

* `Reading`, consequences for a single plate, e.g. motion,
  equivariance, stability.
* `Works`, joint estimates for a family. Crucial for this is that
  low derivative control of the generator includes derivatives in
  the family parameter. We can preserve even a sharp width when
  passing to the target.
* Some regularity tools such as `Joint.add`, `Valid.shiftSafe`.

The contract for reading is `Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Ultra

/-! ## Rendering -/

def dpR (s : ℝ) (U : Fn ℝ) (z : Pt ℝ) (i : Fin 3) : ℝ :=
  Render.difZ s U z (0, Pi.single i 1)
def dxR (s : ℝ) (U : Fn ℝ) (z : Pt ℝ) (i : Fin 3) : ℝ :=
  Render.difZ s U z (Pi.single i.succ 1, 0)
def ofDstR (s : ℝ) (U : Fn ℝ) (z : Pt ℝ) : Pt ℝ :=
  (Render.fixed (fun x => z.1 - Fin.cons 0 (dpR s U (x, z.2))) z.1, z.2)

/-- Reading target from real models, using scale `s`. -/
def targetR (s : ℝ) (p : Plate ℝ) (z : Pt ℝ) : ℝ :=
  let m := ofDstR s p.S z
  p.H (m.1, m.2 + dxR s p.S m) + Render.difZ s p.S m (Pi.single 0 1, 0)

section
variable [Zoom]

structure Models (p : Plate K) (r : Hy (Plate ℝ)) : Prop where
  mix : ModelsOn p.S r.S band
  graph : ModelsOn p.H r.H band

/-! ## Equivariance -/

/-- Two functions agree under time translation and rotation. -/
def Like (t θ : K) (f g : Fn K) : Prop :=
  ∀ z ∈ slit, g (rigid t θ z) = f z

/-- Two plates agree under time translation and rotation. -/
structure Alike (t θ : K) (p q : Plate K) : Prop where
  mix : Like t θ p.S q.S
  graph : Like t θ p.H q.H

/-! ## Consequences of reading -/

structure Nudge (η : K) (z x : Pt K) : Prop where
  time : x.1 0 = z.1 0
  move : Cart.size (x.1 - z.1) ≤ η
  momentum : Cart.size (x.2 - z.2) ≤ η * Cart.size z.2

structure ShiftMap (w : ℝ) (f : Pt K → Pt K) : Prop where
  zoom_eq {z} : z ∈ slit → ∀ {a}, 0 < a → f (zoom a z) = zoom a (f z)
  slit_mem {z} : z ∈ slit → f z ∈ slit
  band_mem {z} : z ∈ band → f z ∈ band
  hol {z} : z ∈ band → Hol f (disc w z)
  lifts : LiftsOn f band
  preserves {z x} : z ∈ band → ∀ {b : ℝ}, 0 ≤ b → x ∈ disc b z → f x ∈ disc b (f z)

def action (z v : Pt K) : K := z.2 ⬝ᵥ (fun i : Fin 3 => v.1 i.succ)

/-- Properties of coordinates, transformations and the target. -/
structure Reading (w : ℝ) (p : Plate K) : Prop where
  src_map : ShiftMap w (src p.S)
  dst_map : ShiftMap w (dst p.S)
  ofSrc_map : ShiftMap w (ofSrc p.S)
  ofDst_map : ShiftMap w (ofDst p.S)
  pos_map : ShiftMap w p.pos
  back_map : ShiftMap w p.back
  src_ofSrc {z} : z ∈ slit → src p.S (ofSrc p.S z) = z
  dst_ofDst {z} : z ∈ slit → dst p.S (ofDst p.S z) = z
  ofSrc_src {z} : z ∈ slit → ofSrc p.S (src p.S z) = z
  ofDst_dst {z} : z ∈ slit → ofDst p.S (dst p.S z) = z
  pos_back {z} : z ∈ slit → p.pos (p.back z) = z
  back_pos {z} : z ∈ slit → p.back (p.pos z) = z
  pos_move {z η} : z ∈ slit → Neat belt η p.S → Nudge (2*η) z (p.pos z)
  back_move {z η} : z ∈ slit → Neat belt η p.S → Nudge (2*η) z (p.back z)
  ofDst_fst (z) : (ofDst p.S z).1 = (p.back z).1
  ofDst_snd {z} : z ∈ slit → (ofDst p.S z).2 = z.2
  pos_deriv_move {z η} : z ∈ slit → 1/8 ≤ Cart.size z.2 → Cart.size z.2 ≤ 8 →
    Neat belt η p.S → ∀ v, Cart.size (difZ p.pos z v - v) ≤ 10^6 * η * Cart.size v
  pos_action {z} : z ∈ slit → ∀ v,
    action (p.pos z) (difZ p.pos z v) =
      action z v + (p.target (p.pos z) - p.H z) * v.1 0
  regular : Regular w p.target
  drift_back {z} : z ∈ slit →
    difZ p.back z (charVec p.target z) = charVec p.H (p.back z)
  drift {z} {Y : Fn K} : z ∈ slit → HolAt Y (p.back z) →
    Plate.drift p.target (Y ∘ p.back) z = Plate.drift p.H Y (p.back z)
  renders {r : Hy (Plate ℝ)} {s : Hy ℝ} {σ : K} {d : ℝ} :
    Models p r → Reads σ s → ExactPrice d σ → 0 < d → w ≤ d →
    ModelsOn p.target (targetR s r) band
  equiv {t θ q w'} : Valid w' q → Alike t θ p q → Like t θ p.target q.target
  still {z} : z ∈ slit → (∀ᶠ x in nhdsZ z, p.S x = 0) →
    p.back z = z ∧ p.target z = p.H z
  local_eq {q z w'} : Valid w' q → z ∈ slit →
    (∀ᶠ x in nhdsZ (ofDst p.S z), p.S x = q.S x) →
    q.target z - p.target z = q.H (p.back z) - p.H (p.back z)
  local_price {q z e} : Valid w q → z ∈ band → 2*w < e →
    (∀ x ∈ disc w (ofDst p.S z), Price e (q.S x - p.S x)) →
    Price (e - 3*w) ((q.target z - p.target z) - (q.H (p.back z) - p.H (p.back z)))

end

/-- The plate reading theorem and smallness stability. -/
class Theory : Prop where
  reading [Zoom] {w p} : Valid w p → Reading w p
  target [Zoom] {w P} : Works w P → Joint w (fun v => (P v).target)
  valid [Zoom] {w P} : Works w P → ∀ v, Valid w (P v)
  works [Zoom] {w p} : Valid w p → Works w (fun _ => p)
  special_neat [Zoom] {w η} {F : Family K} :
    Joint w F → Neat familyBelt η (Function.uncurry F) →
    ∀ v, Neat belt η (F v)
  neat_const [Zoom] {w η} {f : Fn K} :
    Regular w f → Neat belt η f → Neat familyBelt η (fun x => f x.2)
  neat_price [Zoom] {w e η η'} {F G : Family K} :
    Joint w F → Joint w G → (∀ v, Paid e (G v - F v)) →
    (∃ d, Low d η' ∧ d < e - 2*w) → 0 < η' →
    Neat familyBelt η (Function.uncurry F) → Neat familyBelt (η+η') (Function.uncurry G)
  neat_zero [Zoom] : Neat familyBelt 0 0
  rigid_regular [Zoom] {w f} :
    Regular w f → ∀ t θ, Regular w (f ∘ rigid t θ)

section
variable [Zoom] {w e : ℝ}

theorem Neat.mono {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {U : Set A} {F : A → K} {a b : K} (h : Neat U a F) (hab : a ≤ b) : Neat U b F :=
  fun x hx n hn d hd => le_trans (h x hx n hn d hd) hab

section

/-! ## Elementary regularity -/

variable {f g : Fn K} {F G : Family K}

theorem Joint.zero (h : 0 ≤ w) : Joint w 0 :=
  ⟨h, fun _ _ _ _ _ => (mul_zero _).symm, fun _ _ => Hol.const 0,
    LiftsOn.const 0, fun _ => Paid.zero⟩

theorem Joint.regular (h : Joint w F) (v : K) : Regular w (F v) where
  nonneg := h.nonneg
  conic := h.conic _
  paid := h.paid _
  lifts := h.lifts.comp ((LiftsOn.const v).pair .id) (fun _ hx => hx)
  hol z hz := (h.hol (v,z) hz).comp ((Hol.const v).pair .id) (fun _ hx => by
    rw [disc_prod]
    exact ⟨by simp,hx⟩)

theorem Regular.joint (h : Regular w f) : Joint w (fun _ => f) where
  nonneg := h.nonneg
  conic _ := h.conic
  paid _ := h.paid
  lifts := h.lifts.comp LiftsOn.id.snd (fun _ hx => hx)
  hol x hx := (h.hol x.2 hx).comp Hol.id.snd (fun _ hy => by
    rw [disc_prod] at hy
    exact hy.2)

/-- Zero field. -/
theorem Regular.zero (h : 0 ≤ w) : Regular w 0 := (Joint.zero h).regular 0

theorem Joint.add (h : Joint w F) (k : Joint w G) : Joint w (F + G) where
  nonneg := h.nonneg
  conic v z hz r hr := by
    simp only [Pi.add_apply]
    rw [h.conic v hz hr, k.conic v hz hr, mul_add]
  paid v := (h.paid v).add (k.paid v)
  lifts := h.lifts.add k.lifts
  hol x hx := (h.hol x hx).add (k.hol x hx)

theorem Joint.neg (h : Joint w F) : Joint w (-F) where
  nonneg := h.nonneg
  conic v z hz r hr := by
    simp only [Pi.neg_apply]
    rw [h.conic v hz hr, mul_neg]
  paid v := (h.paid v).neg
  lifts := h.lifts.neg
  hol x hx := (h.hol x hx).neg

theorem Joint.sub (h : Joint w F) (k : Joint w G) : Joint w (F - G) :=
  sub_eq_add_neg F G ▸ h.add k.neg

theorem Joint.mask (h : Joint w F) (k : Joint0 w G)
    (hp : ∀ v, Paid (-w) ((G * F) v)) : Joint w (G * F) where
  nonneg := h.nonneg
  conic v z hz r hr := by
    simp only [Pi.mul_apply]
    rw [k.conic v hz hr, h.conic v hz hr, mul_left_comm]
  paid := hp
  lifts := k.lifts.mul h.lifts
  hol x hx := (k.hol x hx).mul (h.hol x hx)

theorem Regular.add (h : Regular w f) (k : Regular w g) : Regular w (f + g) :=
  (h.joint.add k.joint).regular 0

theorem Regular.neg (h : Regular w f) : Regular w (-f) := h.joint.neg.regular 0

theorem Regular.sub (h : Regular w f) (k : Regular w g) : Regular w (f - g) :=
  (h.joint.sub k.joint).regular 0

theorem Regular.mask (h : Regular w f) (k : Regular0 w g)
    (hp : Paid (-w) (g * f)) : Regular w (g * f) where
  nonneg := h.nonneg
  conic := by
    intro z hz r hr
    simp only [Pi.mul_apply]
    rw [k.conic hz hr, h.conic hz hr, mul_left_comm]
  paid := hp
  lifts := k.lifts.mul h.lifts
  hol z hz := (k.hol z hz).mul (h.hol z hz)

theorem zoom_slit {z : Pt K} {a : K} (hz : z ∈ slit) (ha : 0 < a) : zoom a z ∈ slit :=
  smul_ne_zero ha.ne' hz

theorem Joint.congr (h : Joint w F) (e : ∀ v, Set.EqOn (F v) (G v) slit) : Joint w G where
  nonneg := h.nonneg
  conic v z hz r hr := by rw [← e v (zoom_slit hz hr), ← e v hz, h.conic v hz hr]
  paid v z hz := by
    rw [← e v (band_subset_slit hz)]
    exact h.paid v z hz
  lifts := h.lifts.congr (fun _ hx => e _ (band_subset_slit hx))
  hol x hx := (h.hol x hx).congr (by
    intro y hy
    rw [disc_prod] at hy
    exact e _ (band_subset_slit (disc_subset_band hx h.nonneg hy.2)))

theorem Regular.congr (h : Regular w f) (e : Set.EqOn f g slit) : Regular w g :=
  (h.joint.congr (G := fun _ => g) (fun _ => e)).regular 0

end

/-! ## Use -/

variable [Theory] {p : Plate K} {P : Suite K}

theorem Valid.read (h : Valid w p) : Reading w p := Theory.reading h
theorem Valid.target (h : Valid w p) : Regular w p.target := h.read.regular
theorem Works.target (h : Works w P) : Joint w (fun v => (P v).target) := Theory.target h
theorem Works.valid (h : Works w P) (v) : Valid w (P v) := Theory.valid h v
theorem Valid.const (h : Valid w p) : Works w (fun _ => p) := Theory.works h

theorem Works.zero (hw : 0 ≤ w) : Works w 0 :=
  ⟨Joint.zero hw, Joint.zero hw, fun _ hη _ => Theory.neat_zero.mono (by positivity)⟩

theorem Valid.zero (hw : 0 ≤ w) : Valid w 0 := (Works.zero hw).valid 0

theorem Works.shiftSafe (h : Works w P) {F : Family K} (hf : Joint w F)
    (hp : ∀ v, Paid e (F v - (P v).S)) (he : 2*w < e) : Safe familyBelt (Function.uncurry F) := by
  intro η hη hη'
  have hl : Low 0 (η/2) := by simpa using hη'.div (Price.ofNat 2) (by norm_num)
  have hd := Theory.neat_price h.mix hf hp ⟨0,hl,sub_pos.mpr he⟩ (by positivity)
    (h.safe _ (by positivity) hl)
  exact hd.mono (by rw [add_assoc, add_halves])

theorem Valid.shiftSafe (h : Valid w p) {f : Fn K} (hf : Regular w f)
    (hp : Paid e (f - p.S)) (he : 2*w < e) : Safe belt f := by
  intro η hη hη'
  exact Theory.special_neat hf.joint (h.const.shiftSafe hf.joint (fun _ => hp) he η hη hη') 0

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
