module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTaylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Penrose chart

F §§D1–2. First half of the geometric construction.

* Eye and TC chart: `Salon`; family `Ringlet`; `readable`.
* The pen: cubic prescription `Salon.W`, and three-term Taylor estimates (`Trey`).
* Flat estimate: `Salon.Ride.flat` (calculations in TC).
* Chart and metric: `Salon.port`, `Salon.Ride.metric_eq` (calculations in pocket).
* Curvature and position: `Salon.Ride.κ_bound`, `depth`, `angle`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith
open ZoomCalc T.Glide Glass
open scoped FastAdd Matrix

variable [Zoom]

/-!
# Interior geometry at an eye

We use the given TC chart, unextended; later the Penrose map itself
will be extended by fiber translations. Here we set up the metric
germ and estimates used for the pen and the family of eyes.
-/

section

abbrev V := KV 4
abbrev Mat := KMat 4 4
abbrev I := Fin 4
abbrev e (i : I) : V := Pi.single i 1

theorem price_e (i : I) : Price 0 (e i) :=
  price_pi_iff.mpr fun j => by
    rw [e, Pi.single_apply]
    split
    · exact .one
    · exact .zero

theorem price_keta : Price 0 (keta 4) :=
  price_matrix_iff.mpr fun i j => by
    rw [keta, Matrix.diagonal_apply]
    split
    · split
      · exact Price.one.neg
      · exact .one
    · exact .zero

theorem keta_square : keta 4 * keta 4 = 1 := by
  unfold keta
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  simp; split <;> simp

theorem exact_two : ExactPrice 0 (2 : K) :=
  ⟨.ofNat _, ExactPrice.one.low.of_abs_le (by norm_num)⟩

theorem exact_of_small {x : K} (h : |x - 1| ≤ 1/2) : ExactPrice 0 x := by
  obtain ⟨hx,hX⟩ := abs_le.mp h
  refine ⟨exact_two.price.of_abs_le (abs_le.mpr ⟨?_, ?_⟩), ?_⟩
  · linarith [le_abs_self (2 : K)]
  · linarith [le_abs_self (2 : K)]
  apply (exact_two.inv.low.mono (by rarith)).of_abs_le
  rw [abs_of_pos (show 0 < (2 : K)⁻¹ by positivity)]
  linarith [le_abs_self x]

theorem price_matrix_close {A B : Mat} (hb : Price 0 B)
    (h : ∀ i j, |A i j - B i j| ≤ 1) : Price 0 A := by
  have hd : Price 0 (A - B) := price_matrix_iff.mpr fun i j =>
    Price.one.of_abs_le (by rw [abs_one]; exact h i j)
  exact sub_add_cancel A B ▸ hd.add hb

/-! ## Around the band -/

variable {b : Ann K} {w : ℝ}

theorem near (h : b.Regular w) {x : K} (hx : High (2*w) x) :
    b.Near (b.atDepth x) := by
  have hl : Low w b.quiet := by
    simpa only [neg_neg, inv_inv] using h.quiet.inv.inv (inv_ne_zero h.quiet.pos.ne')
  have hs := ((hx.mul_price h.a.inv).mono (by rarith)).abs_lt hl
  rw [abs_of_pos h.quiet.pos] at hs
  unfold Ann.atDepth Spine.Near
  rw [div_eq_mul_inv]
  have hh := abs_le.mp h.pdag
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hs
  apply abs_lt.mpr
  constructor <;> linarith [h.quiet_small]

def strip (w : ℝ) := {p : V | High (2*w) (p 2)}

theorem band (h : b.Regular w) : strip w ⊆ b.pocketBand :=
  fun _ hx => h.near_wide (near h hx)

theorem pocket_price (h : b.Regular w) {p : V} (hp : p ∈ b.pocketBand) :
    Price 0 (b.gPocket p) :=
  price_matrix_close price_keta fun i j =>
    (h.close hp i j).trans (by norm_num)

theorem strip_disc {p : V} (hp : p ∈ strip w) :
    disc (2*w) p ⊆ strip w :=
  fun q hq => show High (2*w) (q 2) from
    sub_add_cancel (q 2) (p 2) ▸ ((mem_disc.mp hq).apply 2).add hp

theorem strip_center (y : K) : center y ∈ strip w := High.zero

/-! ## TC metric -/

structure Salon where
  b : Ann K
  w : ℝ
  y : K
  tc : Touch.Chart

namespace Salon
variable (s : Salon)

abbrev u := s.tc.ratio
abbrev P := s.tc.coord
abbrev J := T.Glide.jac s.P
abbrev base := s.tc.frame
abbrev g := s.tc.metric s.b
abbrev o := center s.y
abbrev floor := disc (5*s.w) (0 : V)

structure OK : Prop where
  reg : s.b.Regular s.w
  eye : s.y ∈ eyes s.b
  fair : Touch.Fair s.b s.w s.o s.tc

namespace OK

variable {s} (h : s.OK)
include h

theorem w0 : 0 ≤ s.w := h.reg.width

theorem price_E : Price 0 s.base :=
  price_matrix_close (B := 1) .one fun i j =>
    (h.fair.frame i j).trans (by norm_num)

theorem E_diag (i) : |s.base i i - 1| ≤ 1/100 := by
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq] using h.fair.frame i i

theorem exact_diag (i) : ExactPrice 0 (s.base i i) :=
  exact_of_small ((h.E_diag i).trans (by norm_num))

theorem exact_u : ExactPrice 0 s.u :=
  exact_of_small (h.fair.ratio.trans (by norm_num))

theorem band_o : s.o ∈ s.b.pocketBand :=
  band h.reg (strip_center _)

theorem sub : s.floor ⊆ disc s.w (0 : V) :=
  disc_anti (by rarith [h.w0])

theorem hol_P : Hol s.P s.floor :=
  h.fair.hol.mono h.sub

variable [ArcTheory]

theorem hol_J0 : Hol s.J (disc s.w 0) :=
  hol_matrix_iffZ.mpr fun i j => (h.fair.hol.apply i).hol_difZ_const (.disc _ _) (e j)

theorem hol_J : Hol s.J s.floor := h.hol_J0.mono h.sub

theorem price_J0 (x) (hx : x ∈ disc s.w 0) : Price (-s.w) (s.J x) :=
  price_matrix_iff.mpr fun i j =>
    ((h.fair.hol.apply i).price_difZ_disc (fun _ hy => (h.fair.size _ hy).apply i)
      hx (price_e j)).mono (by rarith)

theorem price_J (x) (hx : x ∈ s.floor) : Price 0 (s.J x) := by
  have hp := h.hol_J0.high_sub_disc h.price_J0 (h.sub hx)
    mem_disc_self (mem_disc.mp hx)
  exact sub_add_cancel (s.J x) (s.J 0) ▸
    (hp.price.mono (by rarith [h.w0])).add h.price_E

theorem into : Set.MapsTo s.P s.floor (disc (2*s.w) s.o) := by
  intro x hx
  rw [← h.fair.origin]
  exact (h.fair.hol.high_sub_disc h.fair.size (h.sub hx)
    mem_disc_self (mem_disc.mp hx)).mono (by rarith [h.w0])

theorem into_band : Set.MapsTo s.P s.floor s.b.pocketBand :=
  fun _ hx => band h.reg (strip_disc (strip_center _) (h.into hx))

theorem hol_g : Hol s.g s.floor :=
  let hp := (h.reg.pocket_reg.hol _ h.band_o).comp h.hol_P
    (h.into.mono_right (disc_anti (by rarith [h.w0])))
  (.smul (.const _) ((h.hol_J.transposeZ.matMulZ hp).matMulZ h.hol_J))

theorem at_g : HolAt s.g 0 :=
  h.hol_g.at_disc mem_disc_self

theorem price_g (x) (hx : x ∈ s.floor) : Price 0 (s.g x) :=
  let hu := (h.exact_u.pow 2).inv.price
  let hj := h.price_J x hx
  let hp := pocket_price h.reg (h.into_band hx)
  (hu.smul ((hj.transposeZ.matMul hp).matMul hj)).mono (by rarith)

theorem symm_g {x} (hx : x ∈ s.floor) : (s.g x).IsSymm := by
  unfold Salon.g Touch.Chart.metric T.Glide.pull
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (h.reg.pocket_symm (h.into_band hx)).eq, ← Matrix.mul_assoc]

end OK
end Salon

/-! ## Handling fibers -/

theorem jac_slide [ArcTheory] {x : V} {P : V → V} {t z : K} {v : V}
    (hf : HolAt P x) (hg : HolAt P (slide t z x))
    (h : ∀ᶠ y in nhdsZ x, P (slide t z y) = P y + v) :
    T.Glide.jac P (slide t z x) = T.Glide.jac P x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_mulVec hf, jac_mulVec hg]
  have a : HasDifZ (slide t z) x (e i) (e i) := by
    unfold slide
    nth_rw 2 [← add_zero (e i)]
    exact HasDifZ.id.add (.const _)
  exact ((a.comp hg).congr h).uniq
    (by simpa only [add_zero] using (hf.hasDifZ (e i)).add (.const v))

abbrev fiber (t z : K) : V := ![t,z,0,0]

theorem smul_fiber (a t z : K) : a • fiber t z = fiber (a*t) (a*z) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact mul_zero _
  · exact mul_zero _

abbrev line (x v : V) (a : K) : V := x + a • v

theorem line_origin (x v : V) : line x v 0 = x := by simp only [line, zero_smul, add_zero]

theorem line_fiber (x : V) (t z a : K) :
    line x (fiber t z) a = slide (a*t) (a*z) x := by
  rw [line, smul_fiber]; rfl

theorem has_line (x v : V) : HasDifZ (line x v) 0 1 v := by
  simpa only [zero_add, one_smul, smul_zero, add_zero] using
    (HasDifZ.const x).add ((HasDifZ.id (x := 0) (v := 1)).smul (.const v))

namespace Salon.OK

variable [ArcTheory] {s : Salon} (h : s.OK)

omit [ArcTheory] in
theorem floor_mem {x : V} (hx : x ∈ s.floor) : s.floor ∈ nhdsZ x :=
  mem_nhdsZ.mpr ((WideZ.disc _ _).near hx)

theorem near_line {x : V} (hx : x ∈ s.floor) (v : V) :
    ∀ᶠ a in nhdsZ (0 : K), line x v a ∈ s.floor := by
  have hℓ : HolAt (line x v) 0 := .add (.const _) (.smul .id (.const _))
  exact hℓ.contAtZ.tendsto.eventually (by rw [line_origin]; exact floor_mem hx)

include h

theorem axial {x : V} (hx : x ∈ s.floor) (t z : K) :
    s.J x *ᵥ fiber t z =
      fiber (t * s.base 0 0) (t * s.base 1 0 + z * s.base 1 1) := by
  have hp := h.hol_P.at_disc hx
  rw [jac_mulVec hp]
  have ha := (has_line x (fiber t z)).comp (g := s.P) (by rw [line_origin]; exact hp)
  rw [line_origin] at ha
  apply ha.uniq
  refine (has_line (s.P x) _).congr ?_
  filter_upwards [near_line hx (fiber t z)] with a ha
  rw [line_fiber] at ha
  rw [line_fiber, line_fiber, Salon.P, h.fair.slide_eq (h.sub hx) (h.sub ha),
    mul_add, mul_assoc, mul_assoc, mul_assoc]

theorem fiber_J {x : V} (hx : x ∈ s.floor) (t z : K) :
    s.J x *ᵥ fiber t z = s.base *ᵥ fiber t z :=
  (h.axial hx t z).trans (h.axial mem_disc_self t z).symm

theorem col₀ : s.base.col 0 = fiber (s.base 0 0) (s.base 1 0) := by
  have one : Pi.single 0 1 = fiber 1 0 := by ext i; fin_cases i <;> rfl
  change (s.J 0).col 0 = _
  rw [← Matrix.mulVec_single_one, one, h.axial mem_disc_self, one_mul, one_mul, zero_mul,
    add_zero]

theorem col₁ : s.base.col 1 = fiber 0 (s.base 1 1) := by
  have one : Pi.single 1 1 = fiber 0 1 := by ext i; fin_cases i <;> rfl
  change (s.J 0).col 1 = _
  rw [← Matrix.mulVec_single_one, one, h.axial mem_disc_self, zero_mul, zero_mul, one_mul,
    zero_add]

theorem slide_J {x : V} {t z : K} (hx : x ∈ s.floor) (hs : slide t z x ∈ s.floor) :
    s.J (slide t z x) = s.J x := by
  have hh : HolAt (slide t z) x := .add .id (.const _)
  apply jac_slide (h.hol_P.at_disc hx) (h.hol_P.at_disc hs)
  filter_upwards [floor_mem hx, hh.contAtZ.tendsto (floor_mem hs)] with y hy hs'
  exact h.fair.slide_eq (h.sub hy) (h.sub hs')

variable [PocketTheory]

theorem slide_g {x : V} {t z : K} (hx : x ∈ s.floor) (hs : slide t z x ∈ s.floor) :
    s.g (slide t z x) = s.g x := by
  have e := h.slide_J hx hs
  unfold Salon.J Salon.P at e
  unfold Salon.g Touch.Chart.metric T.Glide.pull
  rw [e, h.fair.slide_eq (h.sub hx) (h.sub hs), h.reg.pocket_slide (h.into_band hx)]

theorem stationary (t z : K) : difZ s.g 0 (fiber t z) = 0 := by
  have ha := (has_line 0 (fiber t z)).comp (g := s.g) (by rw [line_origin]; exact h.at_g)
  rw [line_origin] at ha
  apply ha.uniq
  refine (HasDifZ.const (s.g 0)).congr ?_
  filter_upwards [near_line (s := s) mem_disc_self (fiber t z)] with a hx
  rw [line_fiber] at *
  exact (h.slide_g mem_disc_self hx).symm

end Salon.OK

/-! ## Reading -/

structure Ringlet where
  b : Ann K
  w : ℝ
  c : K → Touch.Chart

namespace Ringlet

variable (r : Ringlet)

abbrev s (y : K) : Salon := ⟨r.b, r.w, y, r.c y⟩
abbrev eyes := Glass.eyes r.b
abbrev discs := r.eyes ×ˢ disc (5*r.w) (0 : V)

structure OK : Prop where
  reg : r.b.Regular r.w
  at_eye : ∀ y ∈ r.eyes, (r.s y).OK
  u : LiftsOn (fun y => (r.s y).u) r.eyes
  coord : LiftsOn (fun a => (r.s a.1).P a.2) r.discs

theorem lifts_center {U : Set K} : LiftsOn center U := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact LiftsOn.const 0
  · exact LiftsOn.const 0
  · exact LiftsOn.const 0
  · exact LiftsOn.id

theorem ok_of_family {tests lam mz c} (h : b.Regular w)
    (hf : Touch.Family tests b lam mz w c) :
    OK ⟨b,w,c ∘ center⟩ :=
  let r : Ringlet := ⟨b,w,c ∘ center⟩
  have he : Set.MapsTo center r.eyes (Touch.centers r.b r.w) :=
    fun _ hy => ⟨rfl, rfl, High.zero, hy⟩
  ⟨h, fun y hy => ⟨h, hy, hf.fair _ (he hy)⟩, hf.ratio.comp lifts_center he,
    hf.coord.comp
      (((lifts_center (U := r.eyes)).comp (.fst .id) (fun _ hx => hx.1)).pair (.snd .id))
      (fun _ hx => ⟨he hx.1, disc_anti (by rarith [h.width]) hx.2⟩)⟩

namespace OK

variable [TransferTheory] [FilterTheory]
variable {r} (h : r.OK)
include h

theorem lifts_J : LiftsOn (fun a => (r.s a.1).J a.2) r.discs :=
  LiftsOn.matrix fun i j =>
    LiftsOn.difZ_family (a := Prod.snd) (v := fun _ => e j)
      (f := fun (a : K × V) x => (r.s a.1).P x i) (r := 5*r.w)
      ((h.coord.comp ((LiftsOn.id.fst.fst).pair (.snd .id))
        (fun _ hx => ⟨hx.1.1, disc_subset hx.1.2 hx.2⟩)).apply i)
      (fun _ hx => ((h.at_eye _ hx.1).hol_P.apply i).mono (disc_subset hx.2))
      (.snd .id) (.const (e j))

theorem lifts_E : LiftsOn (fun y => (r.s y).base) r.eyes :=
  h.lifts_J.comp (f := fun y => (y,0)) (.pair .id (.const 0)) (fun _ hy => ⟨hy, mem_disc_self⟩)

variable [ArcTheory]

theorem lifts_g : LiftsOn (fun a => (r.s a.1).g a.2) r.discs := by
  have hJ := h.lifts_J
  have ht : LiftsOn (fun a => ((r.s a.1).J a.2)ᵀ) r.discs := .matrix fun i j => hJ.entry j i
  have hp := h.reg.pocket_reg.lifts.comp h.coord
    (fun _ hx => (h.at_eye _ hx.1).into_band hx.2)
  have hu := (h.u.pow 2).inv (fun _ hy => pow_ne_zero _ (h.at_eye _ hy).exact_u.low.ne_zero)
  exact (hu.comp (.fst .id) (fun _ hx => hx.1)).smul ((ht.matMul hp).matMul hJ)

theorem lifts_germ (lam : K) (z : Touch.GermVar) :
    LiftsOn (fun y => (r.c y).germ r.b lam z) r.eyes := by
  rcases z with _ | ⟨⟨n,v⟩,i,j⟩
  · unfold Touch.Chart.germ
    exact (((h.u.mul (.const r.b.pocketUnit)).pow 2).mul (.const lam))
  · exact LiftsOn.iterZ_family (r := 5*r.w) (f := fun y x => (r.s y).g x i j)
      (a := fun _ => 0) (v := fun _ k => e (v k))
      (h.lifts_g.entry i j) (fun _ hy => (h.at_eye _ hy).hol_g.entryZ i j)
      (.const _) (.const _)

end OK
end Ringlet

variable [ArcTheory]

theorem Salon.OK.price_germ {s : Salon} (h : s.OK) (lam : K) (n : ℕ) (v i j) :
    Price (-100 * (n+1:ℝ) * s.w) (s.tc.germ s.b lam (some (⟨n,v⟩,i,j))) :=
  ((h.hol_g.entryZ i j).price_iterZ_disc (fun _ hx => (h.price_g _ hx).entry i j)
    mem_disc_self n (q := fun _ => 0) (v := fun k => e (v k)) (fun _ => price_e _)).mono (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rarith [h.w0, Nat.cast_nonneg (α := ℝ) n * h.w0])

theorem readable [TransferTheory] [FilterTheory] {tests lam mz c} (h : b.Regular w)
    (hf : Touch.Family tests b lam mz w c) : Readable b w lam c :=
  have hr := Ringlet.ok_of_family h hf
  ⟨hr.lifts_E, hr.lifts_germ lam, fun y hy => (hr.at_eye y hy).price_germ lam⟩

end

/-!
# Three terms of a Taylor expansion

We package coefficient calculations for controlling the Penrose Gram matrix
in a disc parameter (eventually set to D). We include a bound on that disc;
it's then free to take smaller Taylor truncations.
-/

section

variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

/-- First three terms, with a disc bound. -/
structure Trey (r : ℝ) (f : K → A) (a b c : A) : Prop where
  hol : Hol f (disc r 0)
  price : ∀ t ∈ disc r 0, Price 0 (f t)
  base : f 0 = a
  slope : difZ f 0 1 = b
  twice : difZ (fun t => difZ f t 1) 0 1 = c + c

namespace Trey

variable {r : ℝ} {f : K → A} {a b c : A}

omit [Cart A] in
theorem atZ (h : Trey r f a b c) : HolAt f 0 := h.hol.at_disc mem_disc_self

variable [ArcTheory]

theorem bilinear {g : K → B} {u v w}
    (h : Trey r f a b c) (k : Trey r g u v w)
    (L : A →ₗ[K] B →ₗ[K] C)
    (hp : ∀ {x y}, Price 0 x → Price 0 y → Price 0 (L x y)) :
    Trey r (fun t => L (f t) (g t)) (L a u)
      (L b u + L a v) (L c u + L b v + L a w) where
  hol := h.hol.bilinear k.hol L
  price _ ht := hp (h.price _ ht) (k.price _ ht)
  base := by rw [h.base, k.base]
  slope := by rw [h.atZ.difZ_bilinear k.atZ, h.base, k.base, h.slope, k.slope]
  twice := by
    have eq := (h.atZ.eventually.and k.atZ.eventually).mono
      (fun _ ⟨hf,hg⟩ => hf.difZ_bilinear hg L 1)
    have hf := h.atZ.holAt_difZ_const 1
    have hg := k.atZ.holAt_difZ_const 1
    rw [difZ_congr eq, (hf.bilinear k.atZ L).difZ_add (h.atZ.bilinear hg L),
      hf.difZ_bilinear k.atZ, h.atZ.difZ_bilinear hg, h.twice, k.twice,
      h.slope, k.slope, h.base, k.base]
    simp only [map_add, LinearMap.add_apply]
    abel

theorem follow {g : A → B}
    (h : Trey r f a b c) (ha : HolAt g a) (hg : Hol (fun t => g (f t)) (disc r 0))
    (hp : ∀ t ∈ disc r 0, Price 0 (g (f t))) :
    Trey r (fun t => g (f t)) (g a) (difZ g a b)
      (difZ g a c + (2 : K)⁻¹ • difZ (fun x => difZ g x b) a b) := by
  have ha' : HolAt g (f 0) := h.base.symm ▸ ha
  refine ⟨hg, hp, by rw [h.base], by rw [ha'.difZ_comp h.atZ, h.slope, h.base], ?_⟩
  have eq := (h.atZ.eventually.and (h.atZ.contAtZ.tendsto.eventually ha'.eventually)).mono
    (fun _ ⟨hf,hg⟩ => hg.difZ_comp hf 1)
  have hf := h.atZ.holAt_difZ_const 1
  let D : A × A → B := fun z => difZ g z.1 z.2
  have hd : HolAt D (f 0, difZ f 0 1) := ha'.holAt_difZ _
  rw [difZ_congr eq]
  change difZ (fun x => D (f x, difZ f x 1)) 0 1 = _
  rw [hd.difZ_comp (f := fun x => (f x, difZ f x 1)) (h.atZ.pair hf), h.atZ.difZ_pair hf, h.slope, h.twice, h.base]
  have hd : HolAt D (a,b) := ha.holAt_difZ _
  have fst : difZ (fun x => difZ g x b) a b = difZ D (a,b) (b,0) := by
    exact (((HasDifZ.id (x := a) (v := b)).pair (HasDifZ.const b)).comp (g := D) hd).difZ
  have snd : difZ D (a,b) (0,c+c) = difZ g a (c+c) := by
    exact (((HasDifZ.const a).pair (HasDifZ.id (x := b) (v := c+c))).comp (g := D) hd).uniq
      (HasDifZ.id.linear ha.difZLinear)
  rw [show (b,c+c) = (0,c+c)+(b,0) by simp, hd.difZ_dir_add, snd, fst, ha.difZ_dir_add]
  rw [add_add_add_comm, ← add_smul, show (2 : K)⁻¹+2⁻¹=1 by norm_num, one_smul]

theorem head (ha : Price 0 a) (hf : Hol f (disc r 0))
    (hp : ∀ t ∈ disc r 0, Price (-r) (f t)) (hb : f 0 = b) (hc : difZ f 0 1 = c) :
    Trey r (fun t => a + t • f t) a b c := by
  have hall : Hol (fun t => a + t • f t) (disc r 0) :=
    .add (.const _) (.smul .id hf)
  have eq : ∀ t ∈ disc r 0, difZ (fun t => a + t • f t) t 1 = f t + t • difZ f t 1 := by
    intro t ht
    have h := hf.at_disc ht
    rw [(HolAt.const a).difZ_add (.smul .id h), HolAt.id.difZ_smul h,
      difZ_id, difZ_const, zero_add, one_smul]
  refine ⟨hall, ?_, by rw [zero_smul, add_zero], ?_, ?_⟩
  · intro t ht
    have ht' := mem_disc.mp ht
    rw [sub_zero] at ht'
    exact ha.add ((ht'.price.smul (hp _ ht)).mono (by rarith))
  · rw [eq 0 mem_disc_self, zero_smul, add_zero, hb]
  have e : ∀ᶠ t in nhdsZ (0 : K), difZ (fun t => a + t • f t) t 1 = f t + t • difZ f t 1 :=
    Filter.eventually_of_mem (disc_mem_nhdsZ r) (fun _ => eq _)
  have h := hf.at_disc mem_disc_self
  rw [difZ_congr e, h.difZ_add (.smul .id (h.holAt_difZ_const 1)),
    HolAt.id.difZ_smul (h.holAt_difZ_const 1), difZ_id, zero_smul, add_zero, one_smul, hc]

theorem cubic {d : A} (hr : 0 ≤ r) (ha : Price 0 a)
    (hb : Price (-r) b) (hc : Price (-r) c) (hd : Price (-r) d) :
    Trey r (fun t => a + t • (b + t • (c + t • d))) a b c := by
  have hd' : Hol (fun t => c + t • d) (disc r (0 : K)) :=
    .add (.const _) (.smul .id (.const _))
  refine head ha (.add (.const _) (.smul .id hd')) ?_ (by simp) ?_
  · intro t ht
    have ht' := mem_disc.mp ht
    rw [sub_zero] at ht'
    have p := hc.add ((ht'.price.smul hd).mono (by rarith [hr]))
    exact hb.add ((ht'.price.smul p).mono (by rarith [hr]))
  have h := hd'.at_disc mem_disc_self
  rw [(HolAt.const b).difZ_add (.smul .id h), HolAt.id.difZ_smul h,
    difZ_const, zero_add, difZ_id, one_smul, zero_smul, zero_smul, add_zero, add_zero]

theorem quadratic (hr : 0 ≤ r) (ha : Price 0 a)
    (hb : Price (-r) b) (hc : Price (-r) c) :
    Trey r (fun t => a + t • (b + t • c)) a b c := by
  simpa only [smul_zero, add_zero] using cubic (d := 0) hr ha hb hc .zero

theorem affine (hr : 0 ≤ r) (ha : Price 0 a) (hb : Price (-r) b) :
    Trey r (fun t => a + t • b) a b 0 := by
  simpa only [smul_zero, add_zero] using quadratic (c := 0) hr ha hb .zero

theorem const (hr : 0 ≤ r) (ha : Price 0 a) : Trey r (fun _ => a) a 0 0 := by
  simpa only [smul_zero, add_zero] using affine (b := 0) hr ha .zero

variable {p : ℝ} {t : K}

theorem err1 (h : Trey r f a b c) (hp : r < p) (ht : Price p t) :
    Price (p-r) (f t - a) := by
  simpa only [Finset.sum_range_one, pow_zero, one_smul, coeffZ_zero, h.base,
    zero_add, Nat.cast_one, one_mul] using h.hol.price_sub_sum_range h.price hp ht 1

theorem err2 (h : Trey r f a b c) (hp : r < p) (ht : Price p t) :
    Price (2*(p-r)) (f t - (a + t • b)) := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_smul, pow_one,
    coeffZ_zero, coeffZ_one, h.base, h.slope, zero_add, Nat.cast_ofNat] using
    h.hol.price_sub_sum_range h.price hp ht 2

theorem err3 (h : Trey r f a b c) (hp : r < p) (ht : Price p t) :
    Price (3*(p-r)) (f t - (a + t • b + t^2 • c)) := by
  have hc : coeffZ f 2 = c := by
    change ((↑(Nat.factorial 2) : K))⁻¹ • difZ (fun t => difZ f t 1) 0 1 = c
    rw [h.twice, ← two_smul K]
    norm_num [Nat.factorial, smul_smul]
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_smul, pow_one,
    coeffZ_zero, coeffZ_one, h.base, h.slope, hc, zero_add, Nat.cast_ofNat] using
    h.hol.price_sub_sum_range h.price hp ht 3

theorem gram {g : K → Mat} {x y : K → V} {g₀ g₁ g₂ x₀ x₁ x₂ y₀ y₁ y₂}
    (hg : Trey r g g₀ g₁ g₂) (hx : Trey r x x₀ x₁ x₂) (hy : Trey r y y₀ y₁ y₂) :
    Trey r (fun t => T.Glide.pair (g t) (x t) (y t))
      (T.Glide.pair g₀ x₀ y₀)
      (T.Glide.pair g₀ x₁ y₀ + (T.Glide.pair g₁ x₀ y₀ + T.Glide.pair g₀ x₀ y₁))
      (T.Glide.pair g₀ x₂ y₀ + (T.Glide.pair g₁ x₁ y₀ + T.Glide.pair g₀ x₁ y₁) +
        (T.Glide.pair g₂ x₀ y₀ + T.Glide.pair g₁ x₀ y₁ + T.Glide.pair g₀ x₀ y₂)) := by
  have hgy := hg.bilinear hy (Matrix.mulVecBilin K K) (fun h k => (h.mulVec k).mono (by rarith))
  have h := hx.bilinear hgy (dotProductBilin K K) (fun h k => (h.dotZ k).mono (by rarith))
  simp only [map_add] at h
  exact h

end Trey

end

/-!
# Cubic Penrose prescription

At a TC chart around an eye. The central ray uses geodesic acceleration in
these coordinates; cubic corrections are in the time direction. Here we set
up coefficients, some price estimates and widths.
-/

section

def D₅ (t : K) := t^5
def pitch (t : K) := t^2
def yaw (t : K) := K.sqrt (1 - pitch t^2)
def ray (t : K) : V := ![1, -pitch t, 0, yaw t]
def screen (t : K) : V := fiber (-pitch t) 1

abbrev η := keta 4

/-- Half Hessian on one vector. -/
def half {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (g : V → A) (v : V) : A :=
  (2 : K)⁻¹ • difZ (fun x => difZ g x v) 0 v

namespace Salon
variable (s : Salon) (t : K)

def acc := (- (2 : K)⁻¹) • connection s.g 0 (ray t)

def cross := pair (difZ s.g 0 (e 2)) (ray t) (ray t) / 2

def cube : K :=
  let v := ray t
  let a := s.acc t
  let g₁ := difZ s.g 0 v
  let g₂ := difZ s.g 0 a + half s.g v
  (pair g₂ v v + 2 * (pair g₁ v a + pair g₁ a v) + 4 * pair η a a) / 6

variable (q : V)

def W₂ := q 3 ^ 2 • s.acc t + q 2 • e 2
def W₃ := (q 3 * q 2 * s.cross t + q 3 ^ 3 * s.cube t) • e 0

/-- Penrose map in TC coordinates at U=Z=0. -/
def W (ρ : K) := ρ • (q 3 • ray t + ρ • (s.W₂ t q + ρ • s.W₃ t q))

def lateral := (q 3 * s.cross t) • e 0
def head := (2*q 3) • s.acc t
def tip := (q 2 * s.cross t + 3 * q 3 ^ 2 * s.cube t) • e 0

/-- Normalized columns of the full Jacobian, in TC coordinates. -/
def Y (ρ : K) : I → V :=
  ![e 0, screen t, e 2 + ρ • s.lateral t q,
    ray t + ρ • (s.head t q + ρ • s.tip t q)]

def gram (i j : I) (ρ : K) :=
  pair (s.g (s.W t q ρ)) (s.Y t q ρ i) (s.Y t q ρ j)

/-- Jacobian normalization relative to metric scaling.
The i'th Jacobian column uses ρ² times this factor. -/
def factor (ρ : K) : V := ![ρ, 1, 1, ρ⁻¹]

/-- Penrose metric (in patch units). -/
def paper : Mat := Matrix.of fun i j =>
  factor (D₅ t) i * factor (D₅ t) j * s.gram t q i j (D₅ t)

end Salon

/-! ## Rates -/

structure Speed (w : ℝ) (t : K) (d : ℝ) : Prop where
  width : 0 ≤ w
  fast : 50000 * w < d
  exact : ExactPrice (d/5) t

theorem price_four {p : ℝ} {a b c d : K} (ha : Price p a) (hb : Price p b) (hc : Price p c)
    (hd : Price p d) : Price p (![a,b,c,d] : V) :=
  price_pi_iff.mpr fun i => by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd

namespace Speed

variable {w : ℝ} {t : K} {d : ℝ} (h : Speed w t d)
include h

theorem pos : 0 < d := by rarith [h.width, h.fast]

theorem exact_D : ExactPrice d (D₅ t) := by
  have hh := h.exact.pow 5
  rw [show ((5 : ℕ) : ℝ)*(d/5) = d by push_cast; rarith] at hh
  exact hh

theorem price_pitch : Price (2*d/5) (pitch t) :=
  (h.exact.price.pow 2).mono (by push_cast; rarith)

theorem small : High 0 (pitch t) := h.price_pitch.high (by rarith [h.pos])

theorem square_yaw : yaw t ^ 2 = 1 - pitch t ^ 2 := by
  have hh := h.small.abs_lt ExactPrice.one.low
  rw [abs_one] at hh
  apply K.sq_sqrt
  have hs := sq_lt_sq.mpr (show |pitch t| < |1| by rwa [abs_one])
  linarith

theorem yaw_sub : Price (4*d/5) (yaw t - 1) := by
  have h0 : 0 ≤ yaw t := K.sqrt_nonneg _
  have he : Low 0 (yaw t + 1) :=
    ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact le_trans (by linarith) (le_abs_self _))
  rw [show yaw t - 1 = -(pitch t ^ 2) / (yaw t + 1) by
    rw [eq_div_iff he.ne_zero]
    linear_combination h.square_yaw]
  exact ((h.price_pitch.pow 2).neg.div he).mono (by push_cast; rarith)

theorem exact_yaw : ExactPrice 0 (yaw t) :=
  exact_of_small (by
    have hh := (h.yaw_sub.high (by rarith [h.pos])).abs_lt exact_two.inv.low
    rw [one_div, ← abs_of_pos (show 0 < (2 : K)⁻¹ by positivity)]
    exact hh.le)

theorem price_ray : Price 0 (ray t) :=
  price_four .one h.small.price.neg .zero h.exact_yaw.price

theorem price_screen : Price 0 (screen t) :=
  price_four h.small.price.neg .one .zero .zero

end Speed

structure Salon.Ride (s : Salon) (t : K) (d : ℝ) : Prop
    extends s.OK, Speed s.w t d

theorem price_pair {g : Mat} {x y : V} {p q r : ℝ}
    (hg : Price p g) (hx : Price q x) (hy : Price r y) :
    Price (q + (p+r)) (pair g x y) :=
  hx.dotZ (hg.mulVec hy)

theorem η_inv : η⁻¹ = η := Matrix.inv_eq_right_inv keta_square

namespace Salon.Ride

variable [ArcTheory] {s : Salon} {t : K} {d : ℝ} (h : s.Ride t d)
include h

private theorem price_dg {x : V} {p : ℝ} (hx : Price p x) :
    Price (p - 5*s.w) (difZ s.g 0 x) :=
  (h.hol_g.price_difZ_disc h.price_g mem_disc_self hx).mono (by rarith)

theorem price_acc : Price (-5*s.w) (s.acc t) := by
  have hl := (h.price_dg h.price_ray).mulVec h.price_ray
  have hr : Price (0 - 5*s.w + 0)
      (fun i => pair (difZ s.g 0 (e i)) (ray t) (ray t) / 2) :=
    price_pi_iff.mpr fun i => ((price_pair (h.price_dg (price_e i))
      h.price_ray h.price_ray).div exact_two.low).mono (by rarith)
  have hg : (s.g 0)⁻¹ = η :=
    (congrArg Inv.inv h.fair.ortho).trans η_inv
  unfold acc connection
  rw [hg]
  exact (exact_two.inv.price.neg.smul (price_keta.mulVec (hl.sub hr))).mono (by rarith)

theorem price_cross : Price (-5*s.w) (s.cross t) :=
  ((price_pair (h.price_dg (price_e 2)) h.price_ray h.price_ray).div exact_two.low).mono (by rarith)

theorem price_cube : Price (-10*s.w) (s.cube t) := by
  have v := h.price_ray
  have a := h.price_acc
  have g₁ := h.price_dg v
  have g₂ : Price (-10*s.w) (difZ s.g 0 (s.acc t) + half s.g (ray t)) := by
    refine Price.add ((h.price_dg a).mono (by rarith)) ?_
    have h₂ := (h.hol_g.hol_difZ_const (WideZ.disc _ _) (ray t)).price_difZ_disc
      (fun _ hx => h.hol_g.price_difZ_disc h.price_g hx v) mem_disc_self v
    exact (exact_two.inv.price.smul h₂).mono (by rarith)
  have m : Price (-10*s.w)
      (pair (difZ s.g 0 (ray t)) (ray t) (s.acc t) + pair (difZ s.g 0 (ray t)) (s.acc t) (ray t)) :=
    .add ((price_pair g₁ v a).mono (by rarith)) ((price_pair g₁ a v).mono (by rarith))
  have six : Low 0 (6 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  refine (Price.div (p := -10*s.w) (.add (.add ?_ ?_) ?_) six).mono (by rarith)
  · exact (price_pair g₂ v v).mono (by rarith)
  · exact (exact_two.price.mul m).mono (by rarith)
  · exact ((Price.ofNat 4).mul (price_pair price_keta a a)).mono (by rarith)

variable {q : V}

theorem price_W₂ {p : ℝ} (hp : p ≤ 0) (hx : Price p (q 2)) (hy : Price p (q 3)) :
    Price (2*p - 5*s.w) (s.W₂ t q) :=
  .add (((hy.pow 2).smul h.price_acc).mono (by push_cast; rarith))
    ((hx.smul (price_e _)).mono (by rarith [hp, h.w0]))

theorem price_W₃ {p : ℝ} (hp : p ≤ 0) (hx : Price p (q 2)) (hy : Price p (q 3)) :
    Price (3*p - 10*s.w) (s.W₃ t q) := by
  refine ((Price.add (p := 3*p - 10*s.w) ?_ ?_).smul (price_e _)).mono (by rarith)
  · exact ((hy.mul hx).mul h.price_cross).mono (by rarith [hp, h.w0])
  · exact ((hy.pow 3).mul h.price_cube).mono (by push_cast; rarith)

private theorem priceTail {p r : ℝ} (hp : p ≤ 0) (hr : 5*s.w ≤ r+p)
    (hx : Price p (q 2)) (hy : Price p (q 3)) {ρ : K} (hρ : Price r ρ) :
    Price p (q 3 • ray t + ρ • (s.W₂ t q + ρ • s.W₃ t q)) :=
  have h₂ := (h.price_W₂ hp hx hy).add
    ((hρ.smul (h.price_W₃ hp hx hy)).mono (by rarith [hr]))
  .add ((hy.smul h.price_ray).mono (by rarith)) ((hρ.smul h₂).mono (by rarith [hr]))

theorem price_W {p : ℝ} (hp : p ≤ 0) (hr : 5*s.w ≤ d+p)
    (hx : Price p (q 2)) (hy : Price p (q 3)) :
    Price (d+p) (s.W t q (D₅ t)) :=
  h.exact_D.price.smul (h.priceTail hp hr hx hy h.exact_D.price)

/-! ## Three-term expansion data on a disc -/

theorem W_into (hq : q ∈ patch) : Set.MapsTo (s.W t q) (disc (20*s.w) 0) s.floor := by
  intro ρ hρ
  rw [mem_disc, sub_zero] at hρ
  rw [floor, mem_disc, sub_zero]
  have ht := h.priceTail le_rfl (by rarith [h.w0]) hq.1 hq.2 hρ.price
  exact (hρ.smul_price ht).mono (by rarith [h.w0])

omit [ArcTheory] in
theorem width20 : 0 ≤ 20*s.w := by rarith [h.w0]

omit [ArcTheory] in
theorem bound20 : 20*s.w < d := by rarith [h.w0, h.fast]

omit [ArcTheory] in
theorem mem20 : D₅ t ∈ disc (20*s.w) 0 := by
  rw [mem_disc, sub_zero]
  exact h.exact_D.price.high h.bound20

theorem W_trey (hq : q ∈ patch) :
    Trey (20*s.w) (s.W t q) 0 (q 3 • ray t) (s.W₂ t q) := by
  have a := Trey.cubic h.width20 (a := 0) Price.zero
    ((hq.2.smul h.price_ray).mono (by rarith [h.w0]))
    ((h.price_W₂ le_rfl hq.1 hq.2).mono (by rarith [h.w0]))
    ((h.price_W₃ le_rfl hq.1 hq.2).mono (by rarith [h.w0]))
  simp only [zero_add] at a
  exact a

theorem g_trey (hq : q ∈ patch) :
    Trey (20*s.w) (fun ρ => s.g (s.W t q ρ)) η
      (difZ s.g 0 (q 3 • ray t))
      (difZ s.g 0 (s.W₂ t q) + half s.g (q 3 • ray t)) := by
  rw [show η = s.g 0 from h.fair.ortho.symm]
  exact (h.W_trey hq).follow h.at_g (h.hol_g.comp (h.W_trey hq).hol (h.W_into hq))
    (fun _ hx => h.price_g _ (h.W_into hq hx))

theorem P_trey (hq : q ∈ patch) :
    Trey (20*s.w) (fun ρ => s.P (s.W t q ρ)) s.o
      (difZ s.P 0 (q 3 • ray t))
      (difZ s.P 0 (s.W₂ t q) + half s.P (q 3 • ray t)) := by
  rw [← h.fair.origin]
  exact (h.W_trey hq).follow (h.hol_P.at_disc mem_disc_self)
    (h.hol_P.comp (h.W_trey hq).hol (h.W_into hq))
    (fun _ hx => h.fair.size _ (h.sub (h.W_into hq hx)))

theorem Y₀ (q : V) : Trey (20*s.w) (fun ρ => s.Y t q ρ 0) (e 0) 0 0 :=
  Trey.const h.width20 (price_e _)

theorem Y₁ (q : V) : Trey (20*s.w) (fun ρ => s.Y t q ρ 1) (screen t) 0 0 :=
  Trey.const h.width20 h.price_screen

theorem Y₂ (hq : q ∈ patch) :
    Trey (20*s.w) (fun ρ => s.Y t q ρ 2) (e 2) (s.lateral t q) 0 :=
  Trey.affine h.width20 (price_e _)
    (((hq.2.mul h.price_cross).smul (price_e 0)).mono (by rarith [h.w0]))

theorem Y₃ (hq : q ∈ patch) :
    Trey (20*s.w) (fun ρ => s.Y t q ρ 3) (ray t) (s.head t q) (s.tip t q) := by
  refine Trey.quadratic h.width20 h.price_ray
    (((exact_two.price.mul hq.2).smul h.price_acc).mono (by rarith [h.w0])) ?_
  refine ((Price.add (p := -10*s.w) ?_ ?_).smul (price_e _)).mono (by rarith [h.w0])
  · exact (hq.1.mul h.price_cross).mono (by rarith [h.w0])
  · exact (((Price.ofNat 3).mul (hq.2.pow 2)).mul h.price_cube).mono (by rarith)

end Salon.Ride

end

/-!
# Metric approximation in Penrose coordinates

Three terms in the small parameter ρ suffice; we finally set ρ=D.
The cross terms with an s index require one cancellation; the ss
term requires the second cancellation, which uses both cubic
corrections in the pen.
-/

section

/-! ## Pairing helpers -/

section

variable (g : Mat) (c : K) (v w : V)

theorem pair_scale : pair (c • g) v w = c * pair g v w := Jacobian.pair_scale ..

theorem pair_left : pair g (c • v) w = c * pair g v w := smul_dotProduct ..

theorem pair_right : pair g v (c • w) = c * pair g v w := by
  unfold T.Glide.pair
  rw [Matrix.mulVec_smul, dotProduct_smul]; rfl

theorem pair_sum (f : Mat) : pair (g+f) v w = pair g v w + pair f v w :=
  Jacobian.pair_add ..

theorem pair_nil : pair g 0 w = 0 := zero_dotProduct _

theorem pair_zero : pair 0 v w = 0 := by
  unfold T.Glide.pair
  rw [Matrix.zero_mulVec, dotProduct_zero]

theorem pair_sym : pair η v w = pair η w v :=
  Jacobian.pair_swap (Matrix.isSymm_diagonal _) _ _

theorem pair_std : pair η v w =
    -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  simp [T.Glide.pair, η, keta, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]

end

theorem pair_e0 (v : V) : pair η (e 0) v = -v 0 := by
  simp [pair_std, e]

theorem pair_e2 (v : V) : pair η (e 2) v = v 2 := by
  simp [pair_std, e]

theorem pair_time (t : K) : pair η (e 0) (ray t) = -1 := pair_e0 _

theorem pair_depth (t : K) : pair η (e 2) (ray t) = 0 := pair_e2 _

theorem pair_screen (t : K) : pair η (screen t) (ray t) = 0 := by
  simp [pair_std, ray, screen, fiber]

theorem pair_axial (t : K) : pair η (screen t) (screen t) = 1 - pitch t ^ 2 := by
  simp [pair_std, screen, fiber]; ring

theorem η_det : η.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse keta_square

variable [ArcTheory]

theorem half_scale {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {g : V → A} (hg : HolAt g 0) (c : K) (v : V) :
    half g (c • v) = c^2 • half g v := by
  unfold half
  have eq := hg.eventually.mono (fun _ h => h.difZ_dir_smul c v)
  have h₁ := hg.holAt_difZ_const v
  rw [difZ_congr eq, h₁.difZ_const_smul, h₁.difZ_dir_smul, smul_smul c, ← pow_two, smul_comm]

namespace Salon

omit [ArcTheory] in
theorem OK.std {s : Salon} (h : s.OK) : s.g 0 = η := h.fair.ortho

/-! ## Cancellations -/

namespace Ride
variable {s : Salon} {t : K} {d : ℝ} (h : s.Ride t d) {q : V}
include h

private theorem acceleration (w : V) :
    pair (difZ s.g 0 (ray t)) w (ray t) + 2 * pair η w (s.acc t)
      = pair (difZ s.g 0 w) (ray t) (ray t) / 2 := by
  rw [acc, pair_right, ← h.std]
  rw [pair_connection h.at_g (by rw [h.std]; exact η_det)]
  ring

private theorem mixed (q w : V) :
    pair (difZ s.g 0 (q 3 • ray t)) w (ray t) + pair η w (s.head t q)
      = q 3 * (pair (difZ s.g 0 w) (ray t) (ray t) / 2) := by
  rw [head, pair_right, h.at_g.difZ_dir_smul, pair_scale, ← h.acceleration]
  ring

private theorem ray_first (q : V) :
    pair η (s.head t q) (ray t) + (pair (difZ s.g 0 (q 3 • ray t)) (ray t) (ray t)
      + pair η (ray t) (s.head t q)) = 0 := by
  rw [pair_sym, h.at_g.difZ_dir_smul, pair_scale, head, pair_right]
  linear_combination (2 * q 3) * (h.acceleration (ray t))

omit h in
omit [ArcTheory] in
private theorem alter {r : ℝ} {f : K → K} {a b c d : K}
    (h : Trey r f a b c) (e : c = d) : Trey r f a b d := e ▸ h

omit [ArcTheory] in
theorem null : pair η (ray t) (ray t) = 0 := by
  rw [pair_std]
  change -(1 * 1) + -pitch t * -pitch t + 0 * 0 + yaw t * yaw t = 0
  linear_combination h.square_yaw

theorem ray_trey (hq : q ∈ patch) :
    Trey (20*s.w) (s.gram t q 3 3) 0 0 0 := by
  have e := (h.g_trey hq).gram (h.Y₃ hq) (h.Y₃ hq)
  rw [h.null, h.ray_first] at e
  apply alter e
  -- ray second
  rw [W₂, h.at_g.difZ_dir_add, half_scale h.at_g, pair_sym (ray t) (s.tip t q)]
  simp only [h.at_g.difZ_dir_smul, tip, head, cross, cube, pair_sum, pair_scale, pair_left,
    pair_right, pair_time]
  ring

/-! ## Metric approximation -/

theorem symmetric (hq : q ∈ patch) (i j) : s.paper t q i j = s.paper t q j i := by
  unfold paper
  rw [Matrix.of_apply, Matrix.of_apply, mul_comm (factor _ i)]
  have hs := h.symm_g (h.W_into hq h.mem20)
  unfold gram
  rw [Jacobian.pair_swap hs]

theorem ss (hq : q ∈ patch) : Price (99*d/100) (s.paper t q 3 3) := by
  have e := (h.ray_trey hq).err3 h.bound20 h.exact_D.price
  rw [smul_zero, smul_zero, add_zero, add_zero, sub_zero] at e
  have p := h.exact_D.inv.price
  exact ((p.mul p).mul e).mono (by rarith [h.w0, h.fast])

theorem time (hq : q ∈ patch) : Price (99*d/100) (s.paper t q 0 3 - (-1)) := by
  have e := (h.g_trey hq).gram (h.Y₀ q) (h.Y₃ hq)
  have k := e.err1 h.bound20 h.exact_D.price
  rw [pair_time] at k
  change Price _ (D₅ t * (D₅ t)⁻¹ * _ - _)
  rw [mul_inv_cancel₀ h.exact_D.ne_zero, one_mul]
  exact k.mono (by rarith [h.w0, h.fast])

theorem depth_row (hq : q ∈ patch) : Price (99*d/100) (s.paper t q 2 3) := by
  have k := ((h.g_trey hq).gram (h.Y₂ hq) (h.Y₃ hq)).err2 h.bound20 h.exact_D.price
  rw [pair_depth, h.mixed, lateral, pair_left, pair_time, mul_neg_one, cross,
    neg_add_cancel, smul_zero, add_zero, sub_zero] at k
  exact ((Price.one.mul h.exact_D.inv.price).mul k).mono (by rarith [h.w0, h.fast])

theorem screen_row [PocketTheory] (hq : q ∈ patch) :
    Price (99*d/100) (s.paper t q 1 3) := by
  have k := ((h.g_trey hq).gram (h.Y₁ q) (h.Y₃ hq)).err2 h.bound20 h.exact_D.price
  rw [pair_screen, h.mixed, pair_nil, screen, h.stationary, pair_zero, zero_div, mul_zero,
    add_zero, smul_zero, add_zero, sub_zero] at k
  exact ((Price.one.mul h.exact_D.inv.price).mul k).mono (by rarith [h.w0, h.fast])

theorem Y_trey (hq : q ∈ patch) (i : I) :
    ∃ b c, Trey (20*s.w) (fun ρ => s.Y t q ρ i) (![e 0, screen t, e 2, ray t] i) b c := by
  fin_cases i
  · exact ⟨_, _, h.Y₀ q⟩
  · exact ⟨_, _, h.Y₁ q⟩
  · exact ⟨_, _, h.Y₂ hq⟩
  · exact ⟨_, _, h.Y₃ hq⟩

theorem first_row (hq : q ∈ patch) {i : I} (hi : i ≠ 3) : Price d (s.paper t q 0 i) := by
  obtain ⟨b,c,hy⟩ := h.Y_trey hq i
  have e := ((h.g_trey hq).gram (h.Y₀ q) hy).price _ h.mem20
  have p : Price 0 (factor (D₅ t) i) := by
    fin_cases i
    · exact h.exact_D.price.mono h.pos.le
    · exact Price.one
    · exact Price.one
    · exact (hi rfl).elim
  exact ((h.exact_D.price.mul p).mul e).mono (by rarith)

private theorem screen_self (hq : q ∈ patch) :
    Price (4*d/5) (s.paper t q 1 1 - 1) := by
  have k := ((h.g_trey hq).gram (h.Y₁ q) (h.Y₁ q)).err1 h.bound20 h.exact_D.price
  rw [pair_axial] at k
  change Price _ ((1 : K) * 1 * _ - 1)
  rw [one_mul, one_mul, ← sub_sub_sub_cancel_right _ 1 (1 - pitch t ^ 2), sub_sub_cancel]
  exact (k.mono (by rarith [h.w0, h.fast])).sub
    ((h.price_pitch.pow 2).mono (by push_cast; rarith))

private theorem mixed_self (hq : q ∈ patch) :
    Price (4*d/5) (s.paper t q 2 1) := by
  have k := ((h.g_trey hq).gram (h.Y₂ hq) (h.Y₁ q)).err1 h.bound20 h.exact_D.price
  rw [pair_e2, show screen t 2 = 0 from rfl, sub_zero] at k
  change Price _ ((1 : K) * 1 * _)
  rw [one_mul, one_mul]
  exact k.mono (by rarith [h.w0, h.fast])

private theorem depth_self (hq : q ∈ patch) :
    Price (4*d/5) (s.paper t q 2 2 - 1) := by
  have k := ((h.g_trey hq).gram (h.Y₂ hq) (h.Y₂ hq)).err1 h.bound20 h.exact_D.price
  rw [pair_e2] at k
  change Price _ ((1 : K) * 1 * _ - 1)
  rw [one_mul, one_mul]
  exact k.mono (by rarith [h.w0, h.fast])

theorem flat [PocketTheory] (hq : q ∈ patch) : Price (4*d/5) (s.paper t q - plane) := by
  have lift : ∀ {a : K}, Price (4*d/5) a → Price (4*d/5) (a-0) := fun ha => ha.sub .zero
  have le : 4*d/5 ≤ 99*d/100 := by rarith [h.pos]
  have time := (h.time hq).mono le
  have first : ∀ i, i ≠ 3 → Price (4*d/5) (s.paper t q 0 i - 0) :=
    fun _ hi => lift ((h.first_row hq hi).mono (by rarith [h.pos]))
  have cross := lift (h.mixed_self hq)
  have screen := lift ((h.screen_row hq).mono le)
  have depth := lift ((h.depth_row hq).mono le)
  apply price_matrix_iff.mpr
  intro i j
  rw [Matrix.sub_apply]
  fin_cases i <;> fin_cases j
  · exact first 0 (by decide)
  · exact first 1 (by decide)
  · exact first 2 (by decide)
  · exact time
  · rw [h.symmetric hq]; exact first 1 (by decide)
  · exact h.screen_self hq
  · rw [h.symmetric hq]; exact cross
  · exact screen
  · rw [h.symmetric hq]; exact first 2 (by decide)
  · exact cross
  · exact h.depth_self hq
  · exact depth
  · rw [h.symmetric hq]; exact time
  · rw [h.symmetric hq]; exact screen
  · rw [h.symmetric hq]; exact depth
  · exact lift ((h.ss hq).mono le)

end Ride
end Salon

end

/-!
# Penrose map to pocket coordinates

The TC chart is only guaranteed locally; we include the fiber translations
at the end, using the TC Jacobian on the fiber plane.
-/

section

namespace Salon

variable (s : Salon) (t : K)

abbrev path (q : V) := s.W t q (D₅ t)

def jog (u z : K) :=
  (D₅ t ^ 3 * u) • (s.base *ᵥ e 0) + (D₅ t ^ 2 * z) • (s.base *ᵥ screen t)

def port (q : V) := s.P (s.path t q) + s.jog t (q 0) (q 1)

def metric (q : V) :=
  ((s.u * D₅ t ^ 2)^2)⁻¹ • T.Glide.pull s.b.gPocket (s.port t) q

abbrev jacP (q : V) := T.Glide.jac (s.port t) q

theorem hol_path {U : Set V} : Hol (s.path t) U := by
  have x := (Hol.id (U := U)).apply 2
  have y := (Hol.id (U := U)).apply 3
  have m : Hol (s.W₂ t) U :=
    .add ((y.pow 2).smul (.const _)) (x.smul (.const _))
  have n : Hol (s.W₃ t) U :=
    .smul (((y.mul x).mul (.const _)).add ((y.pow 3).mul (.const _))) (.const _)
  exact .smul (.const _) (.add (y.smul (.const _)) (.smul (.const _) (m.add (.smul (.const _) n))))

theorem has_path (q v : V) :
    HasDifZ (s.path t) q v
      ((D₅ t ^ 2 * v 2) • s.Y t q (D₅ t) 2 + (D₅ t * v 3) • s.Y t q (D₅ t) 3) := by
  have x := (HasDifZ.id (x := q) (v := v)).apply 2
  have y := (HasDifZ.id (x := q) (v := v)).apply 3
  have m := ((y.pow 2).smul (.const (s.acc t))).add (x.smul (.const (e 2)))
  have n := (((y.mul x).mul (.const (s.cross t))).add
    ((y.pow 3).mul (.const (s.cube t)))).smul (.const (e 0))
  refine (((y.smul (.const (ray t))).add
    ((m.add (n.const_smul (D₅ t))).const_smul (D₅ t))).const_smul (D₅ t)).congr_value ?_
  simp [Y, lateral, head, tip]
  module

theorem hol_jog {U : Set V} : Hol (fun q => s.jog t (q 0) (q 1)) U :=
  .add (.smul (.mul (.const _) (.apply .id 0)) (.const _))
    (.smul (.mul (.const _) (.apply .id 1)) (.const _))

theorem has_jog (q v : V) :
    HasDifZ (fun x => s.jog t (x 0) (x 1)) q v (s.jog t (v 0) (v 1)) := by
  have hv := HasDifZ.id (x := q) (v := v)
  unfold jog
  simpa only [smul_zero, add_zero, smul_eq_mul] using
    (((hv.apply 0).const_smul (D₅ t ^ 3)).smul (.const (s.base *ᵥ e 0))).add
      (((hv.apply 1).const_smul (D₅ t ^ 2)).smul (.const (s.base *ᵥ screen t)))

theorem path_slide (q : V) (u z) : s.path t (slide u z q) = s.path t q := by
  simp [path, W, W₂, W₃, slide]

theorem port_slide (q : V) (u z) :
    s.port t (slide u z q) = s.port t q + s.jog t u z := by
  rw [port, port, path_slide]
  change _ + s.jog t (q 0 + u) (q 1 + z) = _
  simp only [jog, mul_add, add_smul]
  abel

theorem paper_slide (q : V) (u z) : s.paper t (slide u z q) = s.paper t q := by
  have ey : ∀ ρ, s.Y t (slide u z q) ρ = s.Y t q ρ := by
    simp [Y, lateral, head, tip, slide]
  have ep := s.path_slide t q u z
  unfold path at ep
  unfold paper gram
  rw [ey, ep]

theorem path_zero : s.path t 0 = 0 := by simp [path, W, W₂, W₃]

variable {s}

theorem OK.origin (h : s.OK) : s.port t 0 = s.o := by
  rw [port, path_zero, show s.P 0 = _ from h.fair.origin]
  simp [jog]

private theorem e_fiber : e 0 = fiber 1 0 := by ext i; fin_cases i <;> rfl

variable [ArcTheory]

theorem OK.jog_eq (h : s.OK) (u z) :
    s.jog t u z = fiber
      (s.base 0 0 * (t^15 * u - t^12 * z))
      (s.base 1 0 * (t^15 * u - t^12 * z) + s.base 1 1 * t^10 * z) := by
  unfold jog screen
  have hf : ∀ a b, s.base *ᵥ fiber a b = _ := h.axial mem_disc_self
  rw [e_fiber, hf, hf, smul_fiber, smul_fiber]
  ext i
  fin_cases i <;> simp [fiber, D₅, pitch] <;> ring

omit [ArcTheory] in
theorem OK.hol_port (h : s.OK) {U : Set V} (hu : Set.MapsTo (s.path t) U s.floor) :
    Hol (s.port t) U :=
  (h.hol_P.comp (s.hol_path t) hu).add (s.hol_jog t)

namespace Ride

variable {t} {d : ℝ} (h : s.Ride t d) {q : V}
include h

theorem path_in : Set.MapsTo (s.path t) patch s.floor :=
  fun _ hq => h.W_into hq h.mem20

theorem hol : Hol (s.port t) patch := h.hol_port t h.path_in

private theorem column_aux (hq : q ∈ patch) (i : I) :
    (s.jacP t q).col i =
      (s.J (s.path t q)) *ᵥ
        ((D₅ t ^ 2 * (e i) 2) • s.Y t q (D₅ t) 2 + (D₅ t * (e i) 3) • s.Y t q (D₅ t) 3) +
      s.jog t ((e i) 0) ((e i) 1) := by
  have hp := h.hol_P.at_disc (h.path_in hq)
  rw [J, jac_mulVec hp]
  have hv := ((s.has_path t q (e i)).comp hp).add (s.has_jog t q (e i))
  exact funext fun k => (hv.apply k).difZ

theorem column₀ (hq : q ∈ patch) :
    (s.jacP t q).col 0 = D₅ t ^ 3 • (s.base *ᵥ e 0) := by
  rw [h.column_aux hq]
  simp [e, jog]

theorem column₁ (hq : q ∈ patch) :
    (s.jacP t q).col 1 = D₅ t ^ 2 • (s.base *ᵥ screen t) := by
  rw [h.column_aux hq]
  simp [e, jog]

theorem column (hq : q ∈ patch) (i : I) :
    (s.jacP t q).col i =
      (D₅ t ^ 2 * factor (D₅ t) i) • (s.J (s.path t q) *ᵥ s.Y t q (D₅ t) i) := by
  fin_cases i
  · refine (h.column₀ hq).trans ?_
    change _ = (_ * D₅ t) • (_ *ᵥ e 0)
    rw [e_fiber, h.fiber_J (h.path_in hq), pow_succ _ 2]
  · refine (h.column₁ hq).trans ?_
    change _ = (_ * 1) • (_ *ᵥ screen t)
    rw [screen, h.fiber_J (h.path_in hq), mul_one]
  · rw [h.column_aux hq]
    simp [e, jog, factor, Matrix.mulVec_smul]
  · have hd : D₅ t ^ 2 * (D₅ t)⁻¹ = D₅ t := by
      rw [pow_two, mul_assoc, mul_inv_cancel₀ h.exact_D.ne_zero, mul_one]
    rw [h.column_aux hq]
    simp [e, jog, factor, Matrix.mulVec_smul, hd]

variable [PocketTheory]

theorem gp (hq : q ∈ patch) :
    s.b.gPocket (s.port t q) = s.b.gPocket (s.P (s.path t q)) := by
  rw [port, h.jog_eq]
  exact h.reg.pocket_slide (h.into_band (h.path_in hq)) _ _

omit h [ArcTheory] [PocketTheory] in
private theorem pair_entry (g : Mat) (i j : I) : g i j = pair g (e i) (e j) := by
  rw [pair, e, e, single_dotProduct, Matrix.mulVec_single_one, one_mul]; rfl

theorem metric_eq (hq : q ∈ patch) :
    s.metric t q = s.paper t q := by
  have hu := h.exact_u.ne_zero
  have hd := h.exact_D.ne_zero
  have col (i) : T.Glide.jac (s.port t) q *ᵥ e i = _ :=
    (Matrix.mulVec_single_one _ i).trans (h.column hq i)
  ext i j
  rw [pair_entry (s.metric t q), metric, T.Glide.pull, pair_scale, Jacobian.pair_conj, h.gp hq, col, col,
    pair_left, pair_right, paper, Matrix.of_apply]
  let a := s.Y t q (D₅ t)
  have b : s.gram t q i j (D₅ t) = (s.u ^ 2)⁻¹ * pair (s.b.gPocket (s.P (s.path t q)))
      (s.J (s.path t q) *ᵥ a i) (s.J (s.path t q) *ᵥ a j) := by
    unfold gram Salon.g Touch.Chart.metric T.Glide.pull
    rw [pair_scale, Jacobian.pair_conj]
  rw [b]
  dsimp only [a]
  field_simp

omit h [ArcTheory] [PocketTheory] in
theorem wide : WideZ patch := by
  refine ⟨0, ?_⟩
  intro q hq z hz
  have hp := (mem_disc.mp hz).price
  exact ⟨sub_add_cancel (z 2) (q 2) ▸ (hp.apply 2).add hq.1,
    sub_add_cancel (z 3) (q 3) ▸ (hp.apply 3).add hq.2⟩

theorem hol_metric : Hol (s.metric t) patch := by
  have hj : Hol (s.jacP t) patch :=
    hol_matrix_iffZ.mpr fun i j => (h.hol.apply i).hol_difZ_const wide (e j)
  have gp' : Hol (fun q => s.b.gPocket (s.port t q)) patch :=
    ((h.reg.pocket_reg.hol _ h.band_o).comp
      (h.hol_P.comp (s.hol_path t) h.path_in)
      (fun _ hq => disc_anti (by linarith only [h.w0]) (h.into (h.path_in hq)))).congr
      (fun _ hq => (h.gp hq).symm)
  exact .smul (.const _) ((hj.transposeZ.matMulZ gp').matMulZ hj)

end Ride
end Salon

end

/-!
# Arc of the pen

The second-order acceleration in pocket coordinates is given by
the pocket Christoffel term. At zero pitch this measures the
pocket convexity (after normalization to unit angular speed).
By a very small perturbation we obtain the curvature bound.
We also record position estimates and a wide extension.
-/

section

omit [Zoom] in
theorem add_back {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {r : ℝ} {x y : A} (h : Price r (x-y)) (k : Price r y) : Price r x :=
  sub_add_cancel x y ▸ h.add k

namespace Salon

variable (s : Salon)

def α : K := s.base 2 2
def β (t : K) := s.base 3 3 * yaw t
def bend (t : K) := difZ s.P 0 (s.acc t) + half s.P (ray t)
def κ (t : K) := -s.bend t 2

/-- Pocket-coordinate velocity with zero pitch and unit angular speed. -/
def root := (s.base 3 3)⁻¹ • (s.base *ᵥ ![1,0,0,1])

namespace OK

variable {s} (h : s.OK)
include h

theorem exact_α : ExactPrice 0 s.α := h.exact_diag 2

theorem gram :
    s.baseᵀ * (s.b.gPocket s.o) * s.base = s.u^2 • η := by
  rw [← h.std, g, Touch.Chart.metric, T.Glide.pull, h.fair.origin]
  exact (smul_inv_smul₀ (pow_ne_zero 2 h.exact_u.ne_zero) _).symm

theorem pull_det : (T.Glide.pull s.b.gPocket s.P 0).det ≠ 0 := by
  rw [T.Glide.pull, P, h.fair.origin]
  change (s.baseᵀ * _ * s.base).det ≠ 0
  rw [h.gram, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h.exact_u.ne_zero)) η_det

theorem at_P : HolAt s.P 0 := h.hol_P.at_disc mem_disc_self

variable [ArcTheory]

theorem dif (v : V) : difZ s.P 0 v = s.base *ᵥ v := (jac_mulVec h.at_P v).symm

theorem row_depth (v : V) : (s.base *ᵥ v) 2 = s.α * v 2 := by
  have a : s.base 2 0 = 0 := congrFun h.col₀ 2
  have b : s.base 2 1 = 0 := congrFun h.col₁ 2
  have c : s.base 2 3 = 0 := h.fair.tangent
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, a, b, c, α]

theorem row_angle (v : V) (hv : v 2 = 0) : (s.base *ᵥ v) 3 = s.base 3 3 * v 3 := by
  have a : s.base 3 0 = 0 := congrFun h.col₀ 3
  have b : s.base 3 1 = 0 := congrFun h.col₁ 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, a, b, hv]

theorem convex : |connection s.b.gPocket s.o s.root 2 - 1| ≤ 1/10000 := by
  apply h.reg.convex (near h.reg (strip_center s.y)) h.eye.1
  · rw [root, pair_left, pair_right, ← Jacobian.pair_conj, h.gram, pair_scale, pair_std]
    simp
  · have p : pair (s.b.gPocket s.o) (s.base *ᵥ e 1) s.root = 0 := by
      rw [root, pair_right, ← Jacobian.pair_conj, h.gram, pair_scale, pair_std]
      simp [e]
    rw [e, Matrix.mulVec_single_one, h.col₁, pair, dotProduct, Fin.sum_univ_four] at p
    simpa [fiber, (h.exact_diag 1).ne_zero] using p
  · rw [root, Pi.smul_apply, h.row_depth]
    simp
  · rw [root, Pi.smul_apply, h.row_angle _ rfl]
    simp [(h.exact_diag 3).ne_zero]

omit [ArcTheory] in
theorem at_pocket : HolAt s.b.gPocket s.o :=
  (h.reg.pocket_reg.hol _ h.band_o).at_disc mem_disc_self

theorem connection_smul (a : K) (v : V) :
    connection s.b.gPocket s.o (a • v) = a^2 • connection s.b.gPocket s.o v := by
  rw [connection, connection, h.at_pocket.difZ_dir_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul, ← Matrix.mulVec_smul (s.b.gPocket s.o)⁻¹, smul_smul, ← pow_two, smul_sub]
  congr 2
  ext i
  rw [pair_left, pair_right, Pi.smul_apply, smul_eq_mul]
  ring

theorem convex_scaled :
    |connection s.b.gPocket s.o (s.base *ᵥ ![1,0,0,1]) 2 - 1| ≤ 0.03 := by
  rw [← smul_inv_smul₀ (h.exact_diag 3).ne_zero (s.base *ᵥ _), ← root,
    h.connection_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨c,C⟩ := abs_le.mp h.convex
  obtain ⟨b,B⟩ := abs_le.mp (h.E_diag 3)
  have lo := pow_le_pow_left₀ (by norm_num) (show 0.99 ≤ s.base 3 3 by linarith) 2
  have hi := pow_le_pow_left₀ (by linarith) (show s.base 3 3 ≤ 1.01 by linarith) 2
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left c (sq_nonneg (s.base 3 3))]
  · -- split off the 1
    linarith [mul_le_mul_of_nonneg_left C (sq_nonneg (s.base 3 3))]

theorem curvature (t) : s.κ t = connection s.b.gPocket s.o (s.base *ᵥ ray t) 2 / 2 := by
  have hd := h.pull_det
  rw [T.Glide.pull, Matrix.det_mul, Matrix.det_mul] at hd
  obtain ⟨hd,hj⟩ := mul_ne_zero_iff.mp hd
  have hdet := (mul_ne_zero_iff.mp hd).2
  have e : s.P 0 = s.o := h.fair.origin
  have hp : HolAt s.b.gPocket (s.P 0) := e.symm ▸ h.at_pocket
  have hs : (s.b.gPocket (s.P 0)).IsSymm := e.symm ▸ h.reg.pocket_symm h.band_o
  have ec : connection s.g 0 (ray t) = connection (T.Glide.pull s.b.gPocket s.P) 0 (ray t) :=
    connection_scale (pull_holAt hp h.at_P) h.pull_det
      (inv_ne_zero (pow_ne_zero _ h.exact_u.ne_zero)) _
  rw [κ, bend, half, acc, h.at_P.difZ_dir_smul, ec, connection_pull hp h.at_P hs hdet hj,
    e, h.dif]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hol_connection {U : Set V} : Hol (connection s.b.gPocket s.o) U := by
  refine .mulVecZ (.const _) (.sub (.mulVecZ (Hol.id.linear h.at_pocket.difZLinear) .id) ?_)
  refine hol_pi_iff.mpr fun i => ?_
  simp only [div_eq_mul_inv]
  exact (Hol.id.dotZ (.mulVecZ (.const _) .id)).mul (.const _)

theorem price_connection {v : V} (hv : Price 0 v) :
    Price (-3*s.w) (connection s.b.gPocket s.o v) := by
  have hp := h.reg.pocket_reg
  have dg : ∀ v, Price 0 v → Price (-2*s.w) (difZ s.b.gPocket s.o v) := fun _ hv =>
    ((hp.hol _ h.band_o).price_difZ_disc (hp.val _ h.band_o) mem_disc_self hv).mono (by rarith)
  have hi := h.reg.pocket_inv_reg.val _ h.band_o _ mem_disc_self
  refine (hi.mulVec (((dg _ hv).mulVec hv).sub ?_)).mono (by rarith)
  exact price_pi_iff.mpr fun i =>
    ((price_pair (dg _ (price_e i)) hv hv).div exact_two.low).mono (by rarith)

end OK
end Salon

theorem tiny {a : K} (ha : High 0 a) : |a| ≤ 0.01 := by
  have m : ExactPrice 0 (100 : K) :=
    ⟨.ofNat _, ExactPrice.one.low.of_abs_le (by norm_num)⟩
  have h := ha.abs_lt (m.inv.low.mono (by rarith))
  norm_num at h
  linarith

namespace Salon.Ride

variable {s : Salon} {t : K} {d : ℝ} (h : s.Ride t d)
include h

theorem β_bound : |s.β t - 1| ≤ 0.02 := by
  have e : |s.β t - s.base 3 3| ≤ 0.01 := by
    rw [β, ← mul_sub_one]
    exact tiny (((h.exact_diag 3).price.mul h.yaw_sub).high (by rarith [h.pos]))
  exact (abs_sub_le _ (s.base 3 3) _).trans ((add_le_add e (h.E_diag 3)).trans (by norm_num))

theorem exact_β : ExactPrice 0 (s.β t) :=
  exact_of_small (h.β_bound.trans (by norm_num))

variable [ArcTheory]

theorem κ_bound : |s.κ t - 1/2| ≤ 0.04 := by
  rw [h.curvature]
  let x := s.base *ᵥ ray t
  let y := s.base *ᵥ ![1,0,0,1]
  have hx : Price 0 x := (h.price_E.mulVec h.price_ray).mono (by rarith)
  have e : Price (2*d/5) (x-y) := by
    unfold x y
    rw [← Matrix.mulVec_sub]
    refine (h.price_E.mulVec (q := 2*d/5) (price_pi_iff.mpr ?_)).mono (by rarith)
    intro i
    fin_cases i
    · change Price _ ((1 : K)-1); rw [sub_self]; exact .zero
    · change Price _ (-pitch t - 0)
      rw [sub_zero]
      exact h.price_pitch.neg
    · change Price _ ((0 : K)-0); rw [sub_self]; exact .zero
    · exact h.yaw_sub.mono (by rarith [h.pos])
  have hy : y ∈ disc 0 x := by
    rw [mem_disc, ← neg_sub x y]
    exact e.neg.high (by rarith [h.pos])
  have a := h.hol_connection.price_sub_disc
    (fun z hz => h.price_connection (sub_add_cancel z x ▸ (mem_disc.mp hz).price.add hx))
    mem_disc_self hy e
  have b := tiny ((a.apply 2).high (by rarith [h.fast, h.w0]))
  unfold x y at b
  rw [Pi.sub_apply] at b
  obtain ⟨b,B⟩ := abs_le.mp b
  obtain ⟨c,C⟩ := abs_le.mp h.convex_scaled
  apply abs_le.mpr
  constructor <;> linarith only [b,B,c,C]

theorem price_κ : Price 0 (s.κ t) :=
  Price.one.of_abs_le (by
    obtain ⟨a,b⟩ := abs_le.mp h.κ_bound
    rw [abs_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩)

/-! ## Image estimates -/

variable {q : V}

theorem expansion (hq : q ∈ patch) :
    Trey (20*s.w) (fun ρ => s.P (s.W t q ρ)) s.o
      (q 3 • (s.base *ᵥ ray t))
      (q 2 • s.base.col 2 + q 3 ^ 2 • s.bend t) := by
  have a := h.P_trey hq
  rw [h.at_P.difZ_dir_smul, half_scale h.at_P, h.dif, W₂,
    h.at_P.difZ_dir_add, h.at_P.difZ_dir_smul, h.at_P.difZ_dir_smul,
    h.dif (e 2), e, Matrix.mulVec_single_one] at a
  rw [bend, smul_add, ← add_assoc, add_comm (q 2 • _)]
  exact a

theorem depth (hq : q ∈ patch) :
    Price (9*d/10) (s.port t q 2 / D₅ t ^ 2 - (s.α * q 2 - s.κ t * q 3 ^ 2)) := by
  have a := ((h.expansion hq).err3 h.bound20 h.exact_D.price).apply 2
  have e : s.port t q 2 = s.P (s.W t q (D₅ t)) 2 := by
    rw [port, h.jog_eq, Pi.add_apply]; exact add_zero _
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.row_depth,
    show ray t 2 = 0 from rfl, show s.o 2 = 0 from rfl, show s.base.col 2 2 = s.α from rfl,
    ← e, mul_zero, zero_add] at a
  rw [div_sub' (by exact pow_ne_zero _ h.exact_D.ne_zero)]
  rw [κ, mul_comm s.α, neg_mul, sub_neg_eq_add, mul_comm (s.bend t 2)]
  exact (a.div (h.exact_D.pow 2).low).mono (by push_cast; rarith [h.fast, h.w0])

theorem angle (hq : q ∈ patch) :
    Price (9*d/10) ((s.port t q 3 - s.y)/D₅ t - s.β t * q 3) := by
  have a := ((h.expansion hq).err2 h.bound20 h.exact_D.price).apply 3
  have e : s.port t q 3 = s.P (s.W t q (D₅ t)) 3 := by
    rw [port, h.jog_eq, Pi.add_apply]; exact add_zero _
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    h.row_angle (ray t) rfl, ← e] at a
  rw [div_sub' h.exact_D.ne_zero, sub_sub, mul_comm (s.β t)]
  exact (a.div h.exact_D.low).mono (by rarith [h.fast, h.w0])

theorem into_window : Set.MapsTo (s.port t) patch (window d s.y) := by
  intro q hq
  constructor
  · have px : Price 0 (s.port t q 2 / D₅ t ^ 2) :=
      let a := (h.exact_α.price.mul hq.1).mono (show 0 ≤ _ by rarith)
      let b := (h.price_κ.mul (hq.2.pow 2)).mono (show 0 ≤ _ by rarith)
      add_back ((h.depth hq).mono (by rarith [h.pos])) (a.sub b)
    exact div_mul_cancel₀ (s.port t q 2) (pow_ne_zero 2 h.exact_D.ne_zero) ▸
      (px.mul (h.exact_D.pow 2).price).mono (by push_cast; rarith)
  · have ps : Price 0 ((s.port t q 3 - s.y) / D₅ t) :=
      add_back ((h.angle hq).mono (by rarith [h.pos]))
        ((h.exact_β.price.mul hq.2).mono (by rarith))
    exact div_mul_cancel₀ (s.port t q 3 - s.y) h.exact_D.ne_zero ▸ (ps.mul h.exact_D.price).mono (by rarith)

omit [ArcTheory] in
theorem window_strip : window d s.y ⊆ strip s.w :=
  fun _ hp => hp.1.high (by rarith [h.fast, h.w0])

omit [ArcTheory] in
theorem window_band : window d s.y ⊆ s.b.pocketBand :=
  h.window_strip.trans (band h.reg)

variable {p : ℝ}

theorem spot (hp : p ≤ 0) (hl : 5*s.w < d+p) (hq : Price p q) :
    s.path t q ∈ s.floor := by
  rw [floor, mem_disc, sub_zero]
  exact (h.price_W hp hl.le (hq.apply 2) (hq.apply 3)).high hl

theorem drift (hp : p ≤ 0) (hl : 5*s.w < d+p) (hq : Price p q) :
    Price (d+p-s.w) (s.port t q - s.o) := by
  have a := h.price_W hp hl.le (hq.apply 2) (hq.apply 3)
  rw [port, ← h.fair.origin, add_sub_right_comm (s.P _)]
  apply Price.add
  · exact (h.fair.hol.price_sub_disc h.fair.size (h.sub (h.spot hp hl hq)) mem_disc_self
      (by rw [sub_zero]; exact a)).mono (by rarith)
  · apply Price.add
    · exact (((h.exact_D.price.pow 3).mul (hq.apply 0)).smul (h.price_E.mulVec (price_e 0))).mono
        (by push_cast; rarith [h.pos, h.w0])
    · exact (((h.exact_D.price.pow 2).mul (hq.apply 1)).smul (h.price_E.mulVec h.price_screen)).mono
        (by push_cast; rarith [h.pos, h.w0])

theorem broad (hp : p ≤ 0) (hl : 5*s.w < d+p) : Hol (s.port t) (disc p 0) :=
  h.hol_port t fun _ hq => h.spot hp hl (by rw [mem_disc, sub_zero] at hq; exact hq.price)

end Salon.Ride

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame
