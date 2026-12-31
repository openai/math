module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Billing.Skiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro.Metro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrandMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.UnaryWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.CapsuleOK
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Prepayment, single-wave curvature

The single-wave force respects the sewn widths: mixed second curvature
cancels the phases. We use this *before* integration over the palette.

See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Billing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix KArith
open ZoomCalc Wave Wave.Pr Screen Filter
open scoped FastInstances Matrix
sb_fix_matrix

open Cal WAction Unary
open Catalyst (Boll Recipe)

-- Uniform context; the intended interface is through Slices.Theory alone.

set_option linter.unusedSectionVars false

section

section
/-! ## Rephasing -/
variable [Zoom]
abbrev M := Sq 4 K
abbrev N := Sq 4 KC

def quad (z : X → K) (g : X → M) (f : X → N) (x : X) : M :=
  d2B z g (Tint.re f) (Tint.re f) x + d2B z g (Tint.im f) (Tint.im f) x

variable [ArcTheory] [Cal.ZoomTheory]
variable {x : X} {f : X → N}

lemma nice_re (h : HolAt f x) : niceM (Tint.re f) x :=
  niceM_zoom.mpr (h.linear (Tint.axes K N).toLinearMap).fst

lemma nice_im (h : HolAt f x) : niceM (Tint.im f) x :=
  niceM_zoom.mpr (h.linear (Tint.axes K N).toLinearMap).snd

lemma slot_scale {A : Type} [AddCommGroup A] [Module K A]
    {p : (X → M) → A} (hp : Slot x p) (h : HolAt f x) (t : KC) :
    p (Tint.re (t • f)) = t.re • p (Tint.re f) - t.im • p (Tint.im f) ∧
    p (Tint.im (t • f)) = t.re • p (Tint.im f) + t.im • p (Tint.re f) := by
  have r := nice_re h
  have i := nice_im h
  have R (c : K) : niceM (c • Tint.re f) x := r.smul (nice_const c)
  have I (c : K) : niceM (c • Tint.im f) x := i.smul (nice_const c)
  rw [Tint.re_cmul, Tint.im_cmul, hp.sub (R _) (I _), hp.add (I _) (R _)]
  simp only [hp.smul _ r, hp.smul _ i, and_self]

private lemma rotate {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A → A → B) (hl : ∀ y, IsLinearMap K (fun x => f x y))
    (hr : ∀ x, IsLinearMap K (f x)) (a b : K) (x y : A) :
    let r := a • x - b • y; let i := a • y + b • x
    f r r + f i i = (a^2+b^2) • (f x x + f y y) := by
  dsimp only
  rw [(hl _).map_sub,(hl _).map_add]
  rw [(hl _).map_smul,(hl _).map_smul,(hl _).map_smul,(hl _).map_smul]
  simp only [(hr _).map_sub, (hr _).map_add, (hr _).map_smul,
    smul_add, add_smul, smul_sub, smul_smul, pow_two, mul_comm b a]
  abel

lemma quad_scale (z : X → K) (g : X → M) (h : HolAt f x) (t : KC) :
    quad z g (t • f) x = t.normSq • quad z g f x := by
  unfold quad d2B d2T
  have e := slot_scale (wjet_slot z x) h t
  rw [e.1,e.2, KC.normSq_apply]
  exact rotate _ (Raw.d2T_linear1 .ein _) (Raw.d2T_linear2 .ein _) _ _ _ _
end

/-! ## Jets of waves in a garden -/
namespace Germ
variable [Zoom] [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

open WAction.Raw (stackM stackState stackJet)

structure Lamp (Z : Type) where
  g : Garden Z
  c : ℝ
  nneg : 0 ≤ c
  rate : g.rate ≤ c / 2

variable {Z : Type} (L : Lamp Z)
namespace Lamp

def rel : EE.Rel (Z × X → K) (Z × X → K) where
  r i f _ := L.g.Crop (-i * L.c) (Function.curry f)
  mono h le := h.mono (by gcongr; exact L.nneg)
  add h k := h.add k
  neg h := h.neg
  mul h k := by
    rw [Nat.cast_add, neg_add, add_mul]
    exact h.mul k
  zero := .zero
  one := .const (by simp only [Nat.cast_zero, neg_zero, zero_mul]; exact Price.one)
  half := .const (by simp only [Nat.cast_zero, neg_zero, zero_mul]; exact Metro.price_half)

/-- Crop after multiplication by an opposite-phase wave. -/
structure Charged (φ : Plant Z K) (p : ℝ) (f : Plant Z KC) : Prop where
  φcrop : L.g.Crop (-(L.c/2)) φ
  crop : L.g.Crop p (fun z x => KC.wave (φ z x) * f z x)

variable {L} {φ : Plant Z K} {p : ℝ} {f : Plant Z KC} {z : Z} {x : X}

lemma Charged.hol (h : L.Charged φ p f) (hx : L.g.patch z x) :
    HolAt (f z) x :=
  ((HolAt.comp ⟨_,hol_wave _⟩ (h.φcrop.holAt hx).neg).mul (h.crop.holAt hx)).congr
    (.of_forall fun _ => by dsimp only; rw [← mul_assoc, ← KC.wave_add]; simp)

lemma Charged.der (h : L.Charged φ p f) (j : Fin 4) :
    L.Charged φ (p-L.c) (fun z x => D j (f z) x) := by
  have h0 := L.nneg
  have hr := L.rate
  have u : L.g.Crop 0 (fun _ _ => KC.I * (2 * (K.pi : KC))) := .const (by zprice [])
  refine ⟨h.φcrop, ?_⟩
  refine (((h.crop.der j).mono (by linarith)).sub
    (((u.mul (h.φcrop.der j).ofK).mul h.crop).mono (by linarith))).congr ?_
  intro z x hx
  have e := (((h.φcrop.holAt hx).hasDifZ (Pi.single j 1)).wave.mul
    ((h.hol hx).hasDifZ _)).difZ
  rw [e]
  change _ = _ * difZ (f z) x _
  rw [mul_assoc (KC.wave _),mul_assoc (KC.wave _),mul_assoc (KC.wave _),
    mul_left_comm _ (KC.wave _), add_sub_cancel_left]

lemma Charged.chain (h : L.Charged φ p f) (hx : L.g.patch z x) (j : Fin 4)
    (R : KC →ₗ[K] K) (w : KC) :
    D j (fun y => R (w * f z y)) x = R (w * D j (f z) x) :=
  (((h.hol hx).hasDifZ _).linear (R.comp (LinearMap.mulLeft K w))).difZ

variable (L)

/-- The extra argument is a frozen point. -/
structure Two (p : ℝ) (f : Plant Z (X → K)) : Prop where
  val : L.g.Crop p (fun z x => f z x x)
  d (i) : L.g.Crop (p-L.c) (fun z x => D i (f z x) x)
  dd (i j) : L.g.Crop (p-L.c-L.c) (fun z x => D i (D j (f z x)) x)

variable {L}

lemma two {u : Plant Z K} (h : L.g.Crop p u) : L.Two p (fun z _ => u z) := by
  have h0 := L.nneg
  have hr := L.rate
  exact ⟨h, fun i => (h.der i).mono (by linarith),
    fun i j => ((h.der j).der i).mono (by linarith)⟩

lemma Charged.two (h : L.Charged φ p f) (R : KC →ₗ[K] K)
    (r : ∀ p v, Price p v → Price p (R v)) :
    L.Two p (fun z x y => R (KC.wave (φ z x) * f z y)) where
  val := h.crop.linear R (r _)
  d j := ((h.der j).crop.linear R (r _)).congr fun hx => (h.chain hx j R _).symm
  dd i j := (((h.der j).der i).crop.linear R (r _)).congr fun hx => by
    rw [← (h.der j).chain hx i R]
    exact difZ_congr ((Garden.patch_near hx).mono fun _ hy => (h.chain hy j R _).symm) _

abbrev field (L : Lamp Z) (n : ℕ) (f : Plant Z (X → M)) :=
  ∀ i j, L.Two (-n*L.c) (fun z x y => f z x y i j)

lemma field_of_crop {n : ℕ} {f : Plant Z M} (h : L.g.Crop (-n*L.c) f) :
    L.field n (fun z _ => f z) := fun i j => two (h.at₂ i j)

abbrev jets (L : Lamp Z) (n : ℕ) (v : Z × X → Raw.MJ (Fin 4) K) :=
  L.rel.jet 1 n (stackJet v) (stackJet v)

lemma jets_jet {n} {u} (hu : L.field n u) :
    L.jets n (fun a => WAction.jet (u a.1 a.2) a.2) :=
  ⟨fun i j => (hu i j).val, fun a i j => ((hu i j).d a).mono (by push_cast; linarith),
    fun a b i j => ((hu i j).dd a b).mono (by push_cast; linarith)⟩

variable {w : Plant Z K}

lemma jets_wjet (hw : L.g.Crop 0 w) {n} {u} (hu : L.field n u) :
    L.jets n (fun a => wjet (w a.1) (u a.1 a.2) a.2) := by
  unfold jets wjet
  rw [Raw.stack_weight]
  refine L.rel.weight (q := 0) ?_ (fun i => ?_) (fun i j => ?_) (jets_jet hu)
  · exact hw.mono (by simp)
  · exact ((two hw).d i).mono (by push_cast; linarith)
  · exact ((two hw).dd i j).mono (by push_cast; linarith)

variable {g : Plant Z M}

structure Stone (L : Lamp Z) (w : Plant Z K) (g : Plant Z M) : Prop where
  scale : L.g.Crop 0 w
  gval : L.g.Crop 0 g
  inv : L.g.Crop 0 (fun z x => (g z x)⁻¹)

lemma Stone.data (s : L.Stone w g) :
    let v := stackState (fun a : Z × X => WAction.data (w a.1) 0 (g a.1) a.2)
    L.rel.state 1 0 v v :=
  ⟨jets_wjet s.scale (field_of_crop (s.gval.mono (by simp))),
    fun i j => (s.inv.at₂ i j).mono (by simp), Garden.Crop.zero⟩

lemma cropM {n : ℕ} {v : Z × X → M}
    (h : L.rel.mat n (stackM v) (stackM v)) :
    L.g.Crop (-n*L.c) (Function.curry v) :=
  .matrix h

lemma Stone.dB (s : L.Stone w g) {u : Plant Z M} (h : L.g.Crop (-L.c) u) :
    L.g.Crop (-4*L.c) (fun z => WAction.dB (w z) (g z) (u z)) := by
  have e := L.rel.dT .ein s.data (jets_wjet s.scale
    (field_of_crop (n := 1) (h.mono (by simp))))
  rw [← Raw.stack_dT] at e
  exact (cropM e).mono (by push_cast; linarith [L.nneg])

lemma Stone.d2B (s : L.Stone w g) {u} (h : L.field 1 u) :
    L.g.Crop (-4*L.c) (fun z x => WAction.d2B (w z) (g z) (u z x) (u z x) x) := by
  have e := L.rel.d2T .ein s.data (jets_wjet s.scale h) (jets_wjet s.scale h)
  rw [← Raw.stack_d2T] at e
  exact (cropM e).mono (by norm_num)

lemma Stone.quadratic (s : L.Stone w g) {a : Plant Z N}
    (hφ : L.g.Crop (-(L.c/2)) φ) (ha : L.g.Crop (-L.c) a) :
    L.g.Crop (-4*L.c) (fun z =>
      quad (w z) (g z) (fun x => KC.wave (φ z x) • a z x)) := by
  let f z x := KC.wave (φ z x) • a z x
  let turn z x := KC.wave (-φ z x) • f z
  have ch (i j) : L.Charged (-φ) (-((1:ℕ):ℝ)*L.c) (fun z x => f z x i j) := by
    refine ⟨hφ.neg, ((ha.at₂ i j).mono (by simp)).congr ?_⟩
    intro z x _
    change _ = KC.wave (-φ z x) * (KC.wave (φ z x) * _)
    rw [← mul_assoc, ← KC.wave_add]; simp
  have r : L.field 1 (fun z x => Tint.re (turn z x)) :=
    fun i j => (ch i j).two ⟨⟨_,KC.add_re⟩,fun a x => KC.smul_re x a⟩ (fun _ _ => Price.re)
  have i : L.field 1 (fun z x => Tint.im (turn z x)) :=
    fun i j => (ch i j).two ⟨⟨_,KC.add_im⟩,fun a x => KC.smul_im x a⟩ (fun _ _ => Price.im)
  refine ((s.d2B r).add (s.d2B i)).congr fun {z x} hx => ?_
  have hf : HolAt (f z) x := niceM_zoom.mp fun i j => (ch i j).hol hx
  change quad _ _ (turn z x) x = quad _ _ (f z) x
  unfold turn
  rw [quad_scale _ _ hf, KC.normSq_wave, one_smul]

end Lamp
end Germ

/-! ## Clipping the phase -/

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]
variable [DressBasic] [Spoke] [StrandTheory]

variable [Capsule] [StrandMore] [KmanTheory] [Pulse.GlyphTheory]
variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [WAction.Theory]
variable [Capsule.Pin] [Channel.Theory]

def clip (x : K) : K :=
  K.smoothTransition (3-x) * K.smoothTransition (3+x)

lemma clip_price (x : K) : Price 0 (clip x) := by
  exact ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by simp)

lemma clip_one {x : K} (h : |x| ≤ 2) : clip x = 1 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  rw [clip, K.smoothTransition.one_of_one_le (by karith [b]),
    K.smoothTransition.one_of_one_le (by karith [a]), mul_one]

lemma clip_zero {x : K} (h : 10 < |x|) : clip x = 0 := by
  rcases lt_abs.mp h with h|h
  · rw [clip, K.smoothTransition.zero_of_nonpos (by karith [h]), zero_mul]
  · rw [clip, mul_comm, K.smoothTransition.zero_of_nonpos (by karith [h]), zero_mul]

lemma glyph_ok {p ξ} (hξ : Vol ξ) (hp : DialTier p ξ) :
    Pulse.GlyphOK (Shade.plan p) Lens.tri Beacon.pilot.width :=
  let ⟨_,g⟩ := (Spoke.tablet hξ).payload hp
  g.ready.good

lemma clip_crop (σ) :
    (row σ true).Crop 0 (fun z x => clip (off σ true z.dial z.angle x)) := by
  apply from_cell _ (fun _ _ _ _ _ => clip_price _)
  refine Strung.simple (fun q _ _ => clip q) ?_ ?_
  · intro z hz p hp
    refine Pulse.Glyph.of_q (glyph_ok hz hp)
      (((LiftsOn.const 3).sub .id).smoothTransition.mul
       ((LiftsOn.const 3).add .id).smoothTransition) ?_ ⟨0,fun q _ => clip_price q⟩
    intro q _
    refine ((hol_smoothTransition (3-q)).comp ((Hol.const 3).sub .id) ?_).mul
      ((hol_smoothTransition (3+q)).comp ((Hol.const 3).add .id) ?_)
    · intro v hv
      change High 0 (3-v-(3-q)); rw [sub_sub_sub_cancel_left]
      exact High.sub_symm hv
    · intro v hv
      change High 0 (3+v-(3+q)); rwa [add_sub_add_left_eq_sub]
  · intro z hz q _ _ _ hx _
    exact congrArg clip (StrandTheory.off_pack _ _ _ _ _ _ _ hx)

structure Thread {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (σ : Bool) (p : ℝ) (f : Band A) : Prop extends Stitch σ true p f where
  trim {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) : Trim σ ξ (f ξ R)

/-- A single-wave family at a large index. -/
structure Desk where
  C : ℝ
  J : ℝ
  hC : 0 < C
  hJ : s 840 < J
  w : Ribbon
  good : ∃ label, w.Good J C label

namespace Desk
variable (d : Desk)

lemma Jpos : 0 < d.J := lt_trans (by price []) d.hJ

def rate : ℝ := (d.C + 3)*d.J
def fee : ℝ := -4*d.rate

lemma rate_eq : d.rate = d.C * d.J + 3*d.J := add_mul ..

def ph (σ : Bool) : Band K :=
  fun ξ R θ x => clip (off σ true ξ θ x) * d.w.phase σ ξ R θ x

abbrev geom := d.w.geom

def hem (σ : Bool) : Band M :=
  bif σ then d.w.lift else 0

abbrev flicker (σ : Bool) : Band N :=
  fun ξ R => d.w.dg ξ R σ

def heat (σ : Bool) : Band M :=
  fun ξ R θ x =>
    dB kZ (stone ξ θ) (d.hem σ ξ R θ) x +
    quad kZ (stone ξ θ) (d.flicker σ ξ R θ) x

lemma ph_thread (σ) : Thread σ (-1.02*d.J) (d.ph σ) := by
  refine ⟨stitch (((clip_crop σ).mul
    (d.good.choose_spec.phase σ).wind).mono (by simp)), fun hξ _ _ θ x hx k => ?_⟩
  rw [ph,clip_zero k,zero_mul]

lemma geom_thread (σ) : Thread σ (-d.C*d.J) (d.geom σ) :=
  ⟨d.good.choose_spec.geom σ, fun hξ _ hR _ _ hx k =>
    (d.good.choose_spec.flight hξ hR hx).off (by karith [k])⟩

lemma hem_thread (σ) : Thread σ (-d.C*d.J) (d.hem σ) := by
  cases σ
  · exact ⟨stitch .zero, fun _ _ _ _ _ _ _ => rfl⟩
  · exact ⟨d.good.choose_spec.lift, fun hξ _ hR _ _ hx k =>
      by_contradiction fun h => by karith [((d.good.choose_spec.hem hξ hR hx).support h).1,k]⟩

lemma heat_stitch (σ) : Stitch σ true d.fee (d.heat σ) := by
  have h := mul_pos d.hC d.Jpos
  let L : Germ.Lamp Bobbin :=
    ⟨row σ true, d.rate, by rw [rate_eq]; linarith [d.Jpos], by
      change (s 840 : ℝ) ≤ d.rate/2; rw [rate_eq]; linarith [d.Jpos,d.hJ]⟩
  have e : -L.c ≤ -d.C*d.J := by
    change -d.rate ≤ _
    rw [rate_eq]; linarith [d.Jpos]
  have k : -(L.c/2) ≤ -1.02*d.J := by
    change -(d.rate/2) ≤ _
    rw [rate_eq]; linarith [d.Jpos]
  have b : L.Stone (fun _ => kZ) (fun z => stone z.dial z.angle) :=
    ⟨from_cell .z_field (fun _ _ _ _ _ => price_kZ _),
     from_cell .stamp (fun _ hξ _ _ hx => (Spoke.tablet hξ).price _ (apr_moat hx.1)),
     from_cell .stamp_inv (fun _ hξ _ _ hx => (Spoke.tablet hξ).inverse _ (apr_moat hx.1))⟩
  exact stitch ((b.dB ((d.hem_thread σ).wind.mono e)).add
    (b.quadratic ((d.good.choose_spec.phase σ).wind.mono k) ((d.geom_thread σ).wind.mono e)))

end Desk

/-! ## Local legs -/

def mult : KC →ₗ[K] N →ₗ[K] N :=
  LinearMap.mk₂ _ (· • ·) add_smul smul_assoc smul_add (fun _ _ _ => smul_comm ..)

structure Leg (w : X → K) (g u : X → M) (f : X → N) (x : X) (a : M) : Prop where
  hem : SymAt u x
  hol : HolAt f x
  symm : ∀ᶠ y in nhdsZ x, (f y).IsSymm
  waveR : dB w g (Tint.re f) x = 0
  waveI : dB w g (Tint.im f) x = 0
  eqn : dB w g u x + quad w g f x = a

namespace Leg

variable {w : X → K} {g u : X → M} {f : X → N} {x : X} {a : M}

lemma re (h : Leg w g u f x a) : SymAt (Tint.re f) x :=
  ⟨nice_re h.hol, h.symm.mono fun _ k =>
    Matrix.IsSymm.ext fun i j => congrArg KC.re (k.apply i j)⟩

lemma im (h : Leg w g u f x a) : SymAt (Tint.im f) x :=
  ⟨nice_im h.hol, h.symm.mono fun _ k =>
    Matrix.IsSymm.ext fun i j => congrArg KC.im (k.apply i j)⟩

lemma wave (h : Leg w g u f x a) :
    tint (fun v => dB w g v x) f = 0 :=
  Tint.ext (by rw [tint,Tint.re_pack,Tint.re_zero]; exact h.waveR)
    (by rw [tint,Tint.im_pack,Tint.im_zero]; exact h.waveI)

lemma scale (h : Leg w g u f x a) (t : KC) :
    Leg w g (t.normSq • u) (t • f) x (t.normSq • a) := by
  have k := slot_scale (dB_slot w g x) h.hol t
  refine ⟨h.hem.smul (nice_const _), h.hol.linear (mult t),
    h.symm.mono (fun _ v => v.smul t), ?_, ?_, ?_⟩
  · rw [k.1,h.waveR,h.waveI]; simp
  · rw [k.2,h.waveR,h.waveI]; simp
  · rw [quad_scale _ _ h.hol,(dB_slot ..).smul _ h.hem.nice, ← smul_add,h.eqn]

lemma zero : Leg w g 0 0 x 0 := by
  refine ⟨⟨.const 0,.of_forall (fun _ => rfl)⟩,.const 0,.of_forall (fun _ => rfl),?_,?_,?_⟩
  · rw [Tint.re_zero,(dB_slot ..).zero]
  · rw [Tint.im_zero,(dB_slot ..).zero]
  · rw [quad,Tint.re_zero,Tint.im_zero,(dB_slot ..).zero,(d2B_slot1 ..).zero]
    simp

lemma congr (h : Leg w g u f x a) {g' u' f'} (hg : niceM g x)
    (eg : g =ᶠ[nhdsZ x] g') (eu : u =ᶠ[nhdsZ x] u') (ef : f =ᶠ[nhdsZ x] f') :
    Leg w g' u' f' x a := by
  have er : Tint.re f =ᶠ[nhdsZ x] Tint.re f' := ef.mono fun _ e => congrArg Tint.re e
  have ei : Tint.im f =ᶠ[nhdsZ x] Tint.im f' := ef.mono fun _ e => congrArg Tint.im e
  refine ⟨h.hem.congr eu,h.hol.congr ef,?_,?_,?_,?_⟩
  · exact (h.symm.and ef).mono fun _ k => k.2 ▸ k.1
  · rw [← Metro.dB_congr hg h.re.nice eg er,h.waveR]
  · rw [← Metro.dB_congr hg h.im.nice eg ei,h.waveI]
  · rw [← Metro.dB_congr hg h.hem.nice eg eu,quad,
      ← Metro.d2B_congr hg h.re.nice h.re.nice eg er er,
      ← Metro.d2B_congr hg h.im.nice h.im.nice eg ei ei]
    exact h.eqn

lemma of_parts (hu : SymAt u x) (hr : SymAt (Tint.re f) x) (hi : SymAt (Tint.im f) x)
    (er : dB w g (Tint.re f) x = 0) (ei : dB w g (Tint.im f) x = 0)
    (e : dB w g u x + quad w g f x = a) :
    Leg w g u f x a := by
  refine ⟨hu,?_,(hr.symm.and hi.symm).mono (fun y k => Matrix.IsSymm.ext
    (fun i j => KC.ext (k.1.apply i j) (k.2.apply i j))),er,ei,e⟩
  refine (((niceM_zoom.mp hr.nice).pair (niceM_zoom.mp hi.nice)).linear
    (Tint.axes K N).symm.toLinearMap).congr (.of_forall fun y => Tint.pack_both (f y))

/-- We need only pulls without extra conformal factor. -/
lemma transport {π : X → X} {w' g' u' f'}
    (t : Metro.Tram π 1 w w' x) (hg : EE.Spot.IsMetricAt g (π x))
    (h : Leg w g u f (π x) a)
    (eg : WAction.pull π 1 g =ᶠ[nhdsZ x] g') (eu : WAction.pull π 1 u =ᶠ[nhdsZ x] u')
    (er : WAction.pull π 1 (Tint.re f) =ᶠ[nhdsZ x] Tint.re f')
    (ei : WAction.pull π 1 (Tint.im f) =ᶠ[nhdsZ x] Tint.im f') :
    Leg w' g' u' f' x ((Jac π x)ᵀ * a * Jac π x) := by
  have k := t.pull_nice hg.nice
  have l := h.hem.pull t.niceF t.niceρ
  have r := h.re.pull t.niceF t.niceρ
  have i := h.im.pull t.niceF t.niceρ

  refine of_parts (l.congr eu) (r.congr er) (i.congr ei) ?_ ?_ ?_
  · rw [← Metro.dB_congr k r.nice eg er,t.dB_pull hg h.re,Metro.pull_eq,h.waveR]
    simp
  · rw [← Metro.dB_congr k i.nice eg ei,t.dB_pull hg h.im,Metro.pull_eq,h.waveI]
    simp
  · rw [← Metro.dB_congr k l.nice eg eu,quad,
      ← Metro.d2B_congr k r.nice r.nice eg er er,
      ← Metro.d2B_congr k i.nice i.nice eg ei ei,
      t.dB_pull hg h.hem,t.d2B_pull hg h.re h.re,t.d2B_pull hg h.im h.im, ← h.eqn]
    simp only [Metro.pull_eq, Pi.one_apply, one_pow, one_smul, quad, add_mul, mul_add]

end Leg

abbrev Joint := Phase × X
abbrev RingSet : Set Joint := Set.univ ×ˢ apron

def skew (ν : Phase) (a : Joint) : Joint := (a.1 + a.2 0 • ν,a.2)

lemma skew_hol (ν) (S) : Hol (skew ν) S :=
  fun _ h _ => (phase_add h.fst (phase_smul (h.snd.apply 0) (.const ν))).pair h.snd

lemma skew_lift (ν) : Lifts (skew ν) :=
  (LiftsOn.id.fst.add ((LiftsOn.id.snd.apply 0).smul (.const ν))).pair LiftsOn.id.snd

lemma skew_map {ν} (h : Price 0 ν) (p : ℝ) (a) :
    Set.MapsTo (skew ν) (disc p a) (disc p (skew ν a)) := by
  intro b k
  obtain ⟨l,r⟩ := high_prod_iff.mp k
  refine high_prod_iff.mpr ⟨?_,r⟩
  change High p (_ + _ • ν - (_ + _ • ν))
  rw [add_sub_add_comm, ← sub_smul]
  refine l.add ?_
  have e := ((high_pi_iff.mp r) 0).smul_price h
  rwa [add_zero] at e

lemma speed_price : Price 0 Dress.speed.ν :=
  (Speed.price_iff.mp Spoke.speed).2.2.mono (by price [])

variable {σ : Bool} {ξ : Dial} {R : Recipe} {θ : Phase} {x : X}

lemma stone_hol (hξ : Vol ξ) (hx : x ∈ apron) (θ) :
    Hol (Function.uncurry (stone ξ)) (raft θ x) :=
  ((Spoke.tablet hξ).regular.hol (skew Dress.speed.ν (θ,x))
    ⟨trivial,apr_moat hx⟩).comp (f := skew Dress.speed.ν) (skew_hol _ _) (skew_map speed_price _ _)

lemma stone_lift (hξ : Vol ξ) :
    LiftsOn (Function.uncurry (stone ξ)) RingSet :=
  (Spoke.tablet hξ).regular.lifts.comp
    ((skew_lift Dress.speed.ν).mono (Set.subset_univ _))
    (fun _ h => subset_kThick ⟨trivial,apr_moat h.2⟩)

lemma hol_curry {A : Type} [Arcs A] {p : ℝ} {f : Lab.TField A}
    (h : Hol (Function.uncurry f) (disc p (θ,x))) :
    Hol (f θ) (disc p x) :=
  h.comp ((Hol.const θ).pair .id)
    (fun _ k => high_prod_iff.mpr ⟨mem_disc_self,k⟩)

lemma apron_near (hx : x ∈ apron) : ∀ᶠ y in nhdsZ x, y ∈ apron :=
  (eventually_high_nhdsZ _).mono fun _ k => apron_wide hx k

lemma stone_metric (hξ : Vol ξ) (hx : x ∈ apron) (θ) :
    EE.Spot.IsMetricAt (stone ξ θ) x :=
  ⟨niceM_zoom.mpr ⟨_,hol_curry (stone_hol hξ hx θ)⟩,
    (apron_near hx).mono (fun _ k => (Spoke.tablet hξ).symm θ (apr_moat k)),
    ((Spoke.tablet hξ).det θ (apr_moat hx)).ne⟩

lemma rect_near (hξ : Vol ξ) (hx : (θ,x) ∈ rect σ true ξ) :
    ∀ᶠ y in nhdsZ x, (θ,y) ∈ rect σ true ξ :=
  (eventually_high_nhdsZ _).mono fun _ k => Sew.enlarge hξ hx k

namespace Desk
variable (d : Desk) (hξ : Vol ξ) (hR : R ∈ Boll) (hx : (θ,x) ∈ rect σ true ξ)
include hξ hR hx

lemma hem_symm : (d.hem σ ξ R θ x).IsSymm := by
  cases σ
  · rfl
  · exact (d.good.choose_spec.hem hξ hR hx).symmetric

lemma hem_support (h : d.hem σ ξ R θ x ≠ 0) :
    |off σ true ξ θ x| ≤ 0.45 ∧ High (c 176) (kZ x) := by
  cases σ
  · exact (h rfl).elim
  · exact (d.good.choose_spec.hem hξ hR hx).support h

lemma geom_symm : (d.geom σ ξ R θ x).IsSymm :=
  (d.good.choose_spec.flight hξ hR hx).symmetric

lemma geom_off (h : 0.45 < |off σ true ξ θ x|) :
    d.geom σ ξ R θ x = 0 :=
  (d.good.choose_spec.flight hξ hR hx).off h

lemma flicker_eq :
    KC.wave (d.ph σ ξ R θ x) • d.geom σ ξ R θ x = d.flicker σ ξ R θ x := by
  unfold ph flicker Ribbon.dg
  change _ = _ • d.geom σ ξ R θ x
  by_cases h : |off σ true ξ θ x| ≤ 2
  · rw [clip_one h, one_mul]
  rw [d.geom_off hξ hR hx (by karith [h]), smul_zero,smul_zero]

lemma leg :
    Leg kZ (stone ξ θ) (d.hem σ ξ R θ) (d.flicker σ ξ R θ) x
      (d.heat σ ξ R θ x) := by
  have n := rect_near hξ hx
  have e := (d.good.choose_spec.flight hξ hR hx).ein
  refine ⟨⟨niceM_zoom.mpr ⟨_,(d.hem_thread σ).hol_space hξ hR hx⟩,
    n.mono (fun _ k => d.hem_symm hξ hR k)⟩,?_,
    n.mono (fun _ k => (d.geom_symm hξ hR k).smul (KC.wave _)),?_,?_,rfl⟩
  · exact (HolAt.comp ⟨_,hol_wave _⟩
      ⟨_,(d.good.choose_spec.phase σ).hol_space hξ hR hx⟩).bilinear
      ⟨_,(d.geom_thread σ).hol_space hξ hR hx⟩ mult
  · simpa only [tint, Tint.re_pack,Tint.re_zero] using congrArg Tint.re e
  · simpa only [tint, Tint.im_pack,Tint.im_zero] using congrArg Tint.im e

lemma heat_off (h : 1 < |off σ true ξ θ x|) :
    d.heat σ ξ R θ x = 0 := by
  have v : HolAt (off σ true ξ θ) x :=
    ⟨_, hol_curry (Strung.off_field.hol hξ hx)⟩
  have n : ∀ᶠ y in nhdsZ x, 0.45 < |off σ true ξ θ y| := by
    filter_upwards [v.contAtZ.tendsto.eventually (eventually_high_nhdsZ 0)] with y hy
    have r := hy.abs_lt (show Low 0 (0.5:K) by zprice [])
    rw [abs_of_pos (by karith : (0:K) < 0.5),abs_lt] at r
    rw [lt_abs]
    rcases lt_abs.mp h with h|h
    · left; karith [r.1,h]
    · right; karith [r.2,h]
  have l : Leg kZ (stone ξ θ) (d.hem σ ξ R θ) (d.flicker σ ξ R θ) x 0 := by
    refine Leg.zero.congr (stone_metric hξ hx.1 θ).nice .rfl ?_ ?_
    · filter_upwards [rect_near hξ hx,n] with y k t
      exact (by_contradiction fun g => not_le.mpr t (d.hem_support hξ hR k g).1).symm
    · filter_upwards [rect_near hξ hx,n] with y k t
      rw [← d.flicker_eq hξ hR k,d.geom_off hξ hR k t, smul_zero]
      rfl
  exact l.eqn

omit hξ hR hx in
lemma heat_thread (σ) : Thread σ d.fee (d.heat σ) :=
  ⟨d.heat_stitch σ, fun v _ r _ _ h k => d.heat_off v r h (by karith [k])⟩

end Desk

/-! ## Replay bundles -/

abbrev lab {A : Type} := Lab.unstamp (A := A) Dress.speed.ν

/-- Periodic in lab coordinates. -/
def Revolves {A : Type} (f : Lab.TField A) : Prop :=
  Lab.PerT (lab f) Set.univ ∧ Lab.DeckT (lab f) Set.univ

namespace Revolves
variable {A B C : Type} {f : Lab.TField A} {g : Lab.TField B}
lemma map (h : Revolves f) (m : A → B) :
    Revolves (fun θ x => m (f θ x)) :=
  ⟨⟨fun _ hx θ k v => congrArg m (h.1.phase _ hx θ k v),
    fun θ t y v j k => congrArg m (h.1.time θ t y v j k)⟩,
    fun θ t y v => congrArg m (h.2 θ t y v)⟩

lemma pair (h : Revolves f) (i : Revolves g) :
    Revolves (fun θ x => (f θ x,g θ x)) :=
  ⟨⟨fun _ v θ j k => Prod.ext (h.1.phase _ v θ j k) (i.1.phase _ v θ j k),
    fun θ t y v j k => Prod.ext (h.1.time θ t y v j k) (i.1.time θ t y v j k)⟩,
    fun θ t y v => Prod.ext (h.2 θ t y v) (i.2 θ t y v)⟩
end Revolves

variable {ι : Bool} {cut : Option K} {m : K}

/-- Replayed cell field with mirror law. -/
structure Skein (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (σ : Bool) (p : ℝ) where
  g : Band A
  thread : Thread σ p g
  twist : Bool → A →ₗ[K] A
  price : ∀ i y, Price p y → Price p (twist i y)

namespace Skein

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {p : ℝ} (v : Skein A σ p)

/-- Replayed with optional spatial inversion `ι`. In stamped coordinates. -/
def ride (ι : Bool) (cut : Option K) (ξ : Dial) (R : Recipe) : Lab.TField A :=
  fun θ x => v.twist ι (play σ ι cut ξ (v.g ξ R) θ x)

lemma hit (hξ : Vol ξ) (h : Mark σ ι cut ξ θ x m) (R) :
    v.ride ι cut ξ R θ x = v.twist ι (v.g ξ R (θ + tab m) (rewind ι m x)) :=
  congrArg _ (h.play hξ _)

lemma miss (h : Blank σ ι cut ξ θ x) (R) :
    v.ride ι cut ξ R θ x = 0 := by rw [ride,h.play,map_zero]

lemma twist_dial (hR : R ∈ Boll) {ξ' φ} (hξ : Vol ξ) (hξ' : Vol ξ')
    (ht : Twist φ ξ ξ') (ι cut θ x) :
    v.ride ι cut ξ' R θ x = v.ride ι cut ξ R (θ+φ) x :=
  congrArg _ (play_twist (v.thread.strung hR) hξ hξ' ht _ _ _ _)

lemma line (hR : R ∈ Boll) {z} (hz : FullLine z) (ι cut θ x) :
    Arc (fun t => v.ride ι cut (z t) R θ x) :=
  (play_arc (v.thread.strung hR) hz _ _ _ _).linear _

section
variable (hξ : Vol ξ) (hR : R ∈ Boll)
include hξ hR

lemma cost (ι cut θ x) : Price p (v.ride ι cut ξ R θ x) := by
  by_cases h : ∃ m, Mark σ ι cut ξ θ x m
  · obtain ⟨m,h⟩ := h
    rw [v.hit hξ h]
    exact v.price _ _ (v.thread.cost _ hξ _ hR _ _ h.foot)
  · rw [v.miss h]; exact .zero

lemma hol (ι cut θ x) :
    Hol (Function.uncurry (v.ride ι cut ξ R)) (raft θ x) :=
  (play_hol (v.thread.strung hR) hξ ι cut θ x).linear _

lemma tune (ι cut θ x) :
    Hol (fun S => v.ride ι cut ξ S θ x) (disc 0 R) := by
  by_cases h : ∃ m, Mark σ ι cut ξ θ x m
  · obtain ⟨m,h⟩ := h
    simp only [v.hit hξ h]
    exact (v.thread.hol hξ hR h.foot).linear _
  · simp only [v.miss h]
    exact .const _

lemma long (ι cut θ) :
    RepeatsOn (v.ride ι cut ξ R θ) apron :=
  fun t y h j k => congrArg (v.twist ι) (play_long (v.thread.strung hR) hξ ι cut θ t y h j k)

lemma compact (ι cut θ) : CompactHol (v.ride ι cut ξ R θ) :=
  fun x hx => (play_compact (v.thread.strung hR) hξ ι cut θ x hx).linear _

lemma quiet (hx : Quiet x) (ι cut θ φ) :
    v.ride ι cut ξ R θ x = v.ride ι cut ξ R φ x :=
  congrArg _ (play_quiet (v.thread.strung hR) hξ hx _ _ _ _)

lemma revolves (ι) : Revolves (v.ride ι none ξ R) :=
  Revolves.map (play_lab (v.thread.strung hR) hξ ι _) _
end

variable {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]

lemma lifts (hξ : Vol ξ) (ι) {E T : Type} [Reps E T] {U : Set E}
    {bar : E → Option K} {r : E → Recipe} {θ : E → Phase} {x : E → X}
    (hc : Clips bar U) (hr : LiftsOn r U) (hR : Set.MapsTo r U Boll)
    (hz : LiftsOn θ U) (hx : LiftsOn x U) (ha : Set.MapsTo x U apron) :
    LiftsOn (fun a => v.ride ι (bar a) ξ (r a) (θ a) (x a)) U := by
  refine (lift_play hξ ι (F := fun a => v.g ξ (r a)) ?_
    (fun _ h => v.thread.trim hξ (hR h)) hc hz hx ha).linear _
  exact (LiftsOn.coord_iff.mpr (v.thread.lifts hξ)).comp
    ((hr.comp LiftsOn.id.fst (fun _ h => h.1)).pair LiftsOn.id.snd)
    (fun _ h => ⟨hR h.1,h.2⟩)

lemma joint (hξ : Vol ξ) (ι) :
    Lab.JointT (v.ride ι none ξ) Boll apron :=
  v.lifts hξ ι (.inl fun _ _ => rfl) LiftsOn.id.fst (fun _ h => h.1)
    LiftsOn.id.snd.fst LiftsOn.id.snd.snd (fun _ h => h.2.2)

lemma lift (hξ : Vol ξ) (hR : R ∈ Boll) (ι) :
    LiftsOn (Function.uncurry (v.ride ι none ξ R)) RingSet :=
  v.lifts hξ ι (.inl fun _ _ => rfl) (.const R) (fun _ _ => hR)
    LiftsOn.id.fst LiftsOn.id.snd (fun _ h => h.2)

end Skein

lemma flip_price {p} (ι) (y) (h : Price p y) : Price p (flip ι y) := by
  have a := price_mir ι
  exact ((a.mul h).mul a).mono (by simp)

lemma flip_symm {y} (ι) (h : y.IsSymm) : (flip ι y).IsSymm := by
  change (mir ι * y * mir ι)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul,tr_mir,h, ← mul_assoc]
  rfl

def reflC (ι : Bool) : N →ₗ[K] N :=
  (Tint.axes K N).symm.toLinearMap.comp
    (((flip ι).prodMap (flip ι)).comp (Tint.axes K N).toLinearMap)

lemma reflC_re (ι y) : Tint.re (reflC ι y) = flip ι (Tint.re y) := Tint.re_pack ..
lemma reflC_im (ι y) : Tint.im (reflC ι y) = flip ι (Tint.im y) := Tint.im_pack ..

lemma reflC_smul (ι) (z : KC) (y) : reflC ι (z • y) = z • reflC ι y := by
  apply Tint.ext
  · rw [reflC_re,Tint.re_cmul,Tint.re_cmul,reflC_re,reflC_im,map_sub,map_smul,map_smul]
  · rw [reflC_im,Tint.im_cmul,Tint.im_cmul,reflC_im,reflC_re,map_add,map_smul,map_smul]

lemma reflC_price {p} (ι) (y) (h : Price p y) : Price p (reflC ι y) := by
  rw [Tint.price_iff (A := M)] at h
  rw [Tint.price_iff (A := M),reflC_re,reflC_im]
  exact ⟨flip_price _ _ h.1,flip_price _ _ h.2⟩

lemma reflC_symm {y : N} (ι) (h : y.IsSymm) : (reflC ι y).IsSymm := by
  have r : (Tint.re (reflC ι y)).IsSymm := by
    rw [reflC_re]
    exact flip_symm _ (.ext fun i j => congrArg KC.re (h.apply i j))
  have i : (Tint.im (reflC ι y)).IsSymm := by
    rw [reflC_im]
    exact flip_symm _ (.ext fun i j => congrArg KC.im (h.apply i j))
  exact .ext fun a b => KC.ext (r.apply a b) (i.apply a b)

lemma kZ_hol (x : X) : HolAt kZ x := by
  unfold kZ KSph.factor
  simp only [div_eq_mul_inv]
  refine ((HolAt.const _).mul (((HolAt.const 1).add (.sum (fun i _ =>
    (HolAt.id.apply i.succ).mul (.apply .id i.succ)))).inv ?_)).sub (.const _)
  change 1 + ksp x ⬝ᵥ ksp x ≠ 0
  rw [← krad_sq]; karith [sq_nonneg (krad (ksp x))]

lemma kZ_freq (x : X) : ∃ᶠ y in nhdsZ x, kZ y ≠ 0 := by
  rintro h
  have e : krad (ksp x) = 1 := kZ_zero.mp (not_not.mp (of_eventually_nhdsZ (x := x) h))
  have l := (show HolAt (fun u : K => u • x) 1 from .smul .id (.const _)).contAtZ.tendsto
  rw [one_smul] at l
  obtain ⟨p,r⟩ := l.eventually h
  have m := mon_pos (p+1)
  have g := kZ_zero.mp (not_not.mp (r (show 1 + mon (p+1) ∈ disc p (1 : K) by
    rw [mem_disc,add_sub_cancel_left]; exact (Price.mon _).high (by linarith))))
  change krad (ksp ((1 + mon (p+1)) • x)) = 1 at g
  rw [ksp_smul, krad_smul,e,mul_one,abs_of_pos (by karith [m])] at g
  karith [m,g]

lemma Jac_rewind (ι m x) : Jac (rewind ι m) x = mir ι := by
  rw [show rewind ι m = _ from funext (rewind_aff ι m)]
  ext i j
  have h := (((HasDifZ.id (x := x) (v := Pi.single j 1)).sub
    (.const (ktx (m*K.pi) 0))).linear (mir ι).mulVecLin).apply i
  rw [sub_zero] at h
  exact h.difZ.trans (by simp)

lemma rewind_tram (ι m x) : Metro.Tram (rewind ι m) 1 kZ kZ x where
  niceF := niceV_zoom.mpr ⟨0,hol_rewind ..⟩
  jac := by
    rw [Jac_rewind]
    exact left_ne_zero_of_mul (by rw [← Matrix.det_mul, mir_mul, Matrix.det_one]
                                  exact one_ne_zero)
  niceρ := nice_const _
  ne := one_ne_zero
  niceZ := kZ_hol _
  scale := .of_forall fun _ => by rw [kZ_rewind, Pi.one_apply, one_mul]
  punct := kZ_freq _

lemma pull_rewind (ι m) (f : X → M) (x) :
    WAction.pull (rewind ι m) 1 f x = flip ι (f (rewind ι m x)) := by
  rw [Metro.pull_eq,Pi.one_apply,one_pow,one_smul,Jac_rewind,tr_mir]; rfl

namespace Desk

variable (d : Desk)

def dial (σ) : Skein K σ (-1.02*d.J) :=
  ⟨_, d.ph_thread σ, fun _ => LinearMap.id, fun _ _ h => h⟩

def amp (σ) : Skein N σ (-d.C*d.J) :=
  ⟨_, d.geom_thread σ, reflC, reflC_price⟩

def pad (σ) : Skein M σ (-d.C*d.J) :=
  ⟨_, d.hem_thread σ, flip, flip_price⟩

def feeLeg (σ) : Skein M σ d.fee :=
  ⟨_, d.heat_thread σ, flip, flip_price⟩

def tone (σ ι : Bool) (cut : Option K) (ξ : Dial) (R : Recipe) : Lab.TField N :=
  fun θ x => KC.wave ((d.dial σ).ride ι cut ξ R θ x) •
    (d.amp σ).ride ι cut ξ R θ x

lemma tone_miss (h : Blank σ ι cut ξ θ x) (R) : d.tone σ ι cut ξ R θ x = 0 := by
  rw [tone,(d.amp σ).miss h,smul_zero]

lemma pad_false (hξ : Vol ξ) (ι cut R θ) : (d.pad false).ride ι cut ξ R θ = 0 := by
  funext x
  by_cases h : ∃ m, Mark false ι cut ξ θ x m
  · obtain ⟨_,h⟩ := h; rw [Skein.hit _ hξ h]; exact map_zero _
  exact Skein.miss _ h R

lemma raft_near (θ x) : ∀ᶠ y in nhdsZ x, (θ,y) ∈ raft θ x :=
  (eventually_high_nhdsZ _).mono fun _ k => high_prod_iff.mpr ⟨mem_disc_self,k⟩

variable (hξ : Vol ξ) (hR : R ∈ Boll)
include hξ hR

lemma tone_hit (h : Mark σ ι cut ξ θ x m) :
    d.tone σ ι cut ξ R θ x =
      reflC ι (d.flicker σ ξ R (θ + tab m) (rewind ι m x)) := by
  rw [tone,Skein.hit _ hξ h,Skein.hit _ hξ h, ← d.flicker_eq hξ hR h.foot,reflC_smul]
  rfl

lemma pad_support (h : (d.pad σ).ride ι cut ξ R θ x ≠ 0) :
    High (c 176) (kZ x) := by
  by_cases k : ∃ m, Mark σ ι cut ξ θ x m
  · obtain ⟨_,k⟩ := k; rw [Skein.hit _ hξ k] at h
    have l := d.hem_support hξ hR k.foot (fun e => h ((congrArg ((d.pad σ).twist ι) e).trans (map_zero _)))
    rw [kZ_rewind] at l; exact l.2
  exact (h (Skein.miss _ k R)).elim

lemma ride_leg (hx : x ∈ apron) (σ ι cut θ) :
    Leg kZ (stone ξ θ) ((d.pad σ).ride ι cut ξ R θ) (d.tone σ ι cut ξ R θ) x
      ((d.feeLeg σ).ride ι cut ξ R θ x) := by
  have n := raft_near θ x
  by_cases h : ∃ m, Mark σ ι cut ξ θ x m
  swap
  · rw [Skein.miss _ h]
    exact Leg.zero.congr (stone_metric hξ hx θ).nice .rfl
      (n.mono fun _ v => (Skein.miss _ (Blank.wide h hξ v) R).symm)
      (n.mono fun _ v => (d.tone_miss (Blank.wide h hξ v) R).symm)
  obtain ⟨m,h⟩ := h
  rw [Skein.hit _ hξ h]
  suffices g : Leg _ (stone ξ θ) _ _ x ((Jac (rewind ι m) x)ᵀ *
      d.heat σ ξ R (θ+tab m) (rewind ι m x) * Jac (rewind ι m) x) by
    rwa [Jac_rewind,tr_mir] at g
  refine Leg.transport (rewind_tram ι m x) (stone_metric hξ h.foot.1 _)
    (d.leg hξ hR h.foot) ?_ ?_ ?_ ?_ <;> filter_upwards [apron_near hx,n] with y hy v <;>
    rw [pull_rewind]
  · exact stone_rewind hξ h.int hy ι θ
  · exact ((d.pad σ).hit hξ (h.wide hξ v) R).symm
  · exact ((congrArg Tint.re (d.tone_hit hξ hR (h.wide hξ v))).trans (reflC_re ..)).symm
  · exact ((congrArg Tint.im (d.tone_hit hξ hR (h.wide hξ v))).trans (reflC_im ..)).symm

lemma tone_quiet (hx : Quiet x) (σ ι cut θ φ) :
    d.tone σ ι cut ξ R θ x = d.tone σ ι cut ξ R φ x := by
  unfold tone
  rw [Skein.quiet _ hξ hR hx _ _ _ φ,Skein.quiet (d.amp σ) hξ hR hx _ _ _ φ]

lemma tone_lift (σ ι) :
    LiftsOn (Function.uncurry (d.tone σ ι none ξ R)) RingSet :=
  ((d.dial σ).lift hξ hR ι).wave.smul ((d.amp σ).lift hξ hR ι)

lemma tone_revolves (σ ι) : Revolves (d.tone σ ι none ξ R) :=
  (((d.dial σ).revolves hξ hR ι).pair ((d.amp σ).revolves hξ hR ι)).map
    (fun y => KC.wave y.1 • y.2)

end Desk

lemma high_joint {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {p r q : ℝ} (l : r ≤ q) {f : Joint → A} {x y : Joint} (h : Hol f (disc r x))
    (k : ∀ z ∈ disc r x, Price p (f z)) (hy : y ∈ disc q x) :
    High (p+q-r) (f y - f x) := by
  obtain ⟨s,u,v⟩ := hy
  let g (a : K) := x + a • (y-x)
  have m : Set.MapsTo g (disc (r-s) 0) (disc r x) := by
    intro a ha
    rw [mem_disc,sub_zero] at ha
    unfold g; rw [mem_disc,add_sub_cancel_left]
    exact (ha.smul_price v).mono (by linarith)
  have w : Hol g (disc (r-s) 0) := fun _ a _ =>
    (phase_add (.const _) (phase_smul a (.const _))).pair
      ((Arc.const _).add (a.smul (.const _)))
  have e := ((h.comp w m).price_sub_disc (fun _ a => k _ (m a))
    (show (1 : K) ∈ _ from by rw [mem_disc,sub_zero]; exact Price.one.high (by linarith))
    mem_disc_self (by rw [sub_zero]; exact Price.one)).high
    (show p+q-r < _ from by linarith)
  simpa [g] using e

lemma Desk.tone_hol (d : Desk) (hξ : Vol ξ) (hR : R ∈ Boll) (σ ι cut θ x) :
    Hol (Function.uncurry (d.tone σ ι cut ξ R))
      (disc (s 840 + 1.02*d.J) (θ,x)) := by
  have l : (s 840 : ℝ) ≤ s 840 + 1.02*d.J := by linarith [d.Jpos]
  have h := (d.dial σ).hol hξ hR ι cut θ x
  exact ((hol_wave _).comp (h.mono (disc_anti l)) (fun _ a =>
    (high_joint l h (fun _ _ => (d.dial σ).cost hξ hR ι cut _ _) a).mono (by linarith))).bilinear
    (((d.amp σ).hol hξ hR ι cut θ x).mono (disc_anti l)) mult

end

/-!
# Prepayment, the wall seam

Though the heats of individual legs need not vanish even at order zero,
their sum vanishes through order five. This lets the stroke supply
a through companion density force.
-/

section
/-! ## Local divisibility -/
variable [Zoom] [ArcTheory] [Cal.ZoomTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def Depth (w : X → K) (x : X) (n : ℕ) (f : X → A) : Prop :=
  ∃ g : X → A, HolAt g x ∧ f =ᶠ[nhdsZ x] fun y => (w y)^n • g y

namespace Depth
variable {w : X → K} {x : X} {n : ℕ} {f f' : X → A}

lemma zero : Depth w x n (fun _ => (0 : A)) :=
  ⟨_,.const 0,.of_forall fun _ => (smul_zero _).symm⟩

lemma congr (h : Depth w x n f) (e : f =ᶠ[nhdsZ x] f') : Depth w x n f' :=
  let ⟨_,a,b⟩ := h; ⟨_,a,e.symm.trans b⟩

lemma add (h : Depth w x n f) (k : Depth w x n f') : Depth w x n (fun y => f y + f' y) := by
  obtain ⟨g,a,b⟩ := h; obtain ⟨g',a',b'⟩ := k
  exact ⟨_,a.add a', (b.and b').mono fun y z => by dsimp only; rw [z.1,z.2,smul_add]⟩

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma pair (h : Depth w x n f) {j : X → B} (k : Depth w x n j) :
    Depth w x n (fun y => (f y,j y)) :=
  let ⟨_,a,b⟩ := h; let ⟨_,a',b'⟩ := k
  ⟨_,a.pair a', (b.and b').mono fun _ h => Prod.ext h.1 h.2⟩

lemma linear (h : Depth w x n f) (L : A →ₗ[K] B) : Depth w x n (fun y => L (f y)) :=
  let ⟨_,a,b⟩ := h; ⟨_,a.linear L,b.mono fun _ e => (congrArg L e).trans (map_smul ..)⟩

lemma pi {I : Type} [Finite I] {u : X → I → A} (h : ∀ i, Depth w x n (fun y => u y i)) :
    Depth w x n u := by
  choose g hg eg using h
  exact ⟨fun y i => g i y, holAt_pi_iff.mpr hg,
    (eventually_all.mpr eg).mono fun _ e => funext e⟩

lemma matrix {u : X → M} (h : ∀ i j, Depth w x n (fun y => u y i j)) :
    Depth w x n u := pi fun i => pi (h i)

lemma entry {u : X → M} (h : Depth w x n u) (i j) :
    Depth w x n (fun y => u y i j) :=
  let ⟨_,a,b⟩ := h
  ⟨_,(a.apply i).apply j,b.mono fun _ e => congrArg (fun m => m i j) e⟩

lemma sub (h : Depth w x n f) (k : Depth w x n f') : Depth w x n (fun y => f y - f' y) :=
  (h.pair k).linear (LinearMap.fst .. - LinearMap.snd ..)

lemma smul (h : Depth w x n f) {u : X → K} (hu : HolAt u x) :
    Depth w x n (fun y => u y • f y) :=
  let ⟨_,a,b⟩ := h
  ⟨_,hu.smul a,b.mono fun _ e => (congrArg (_ • ·) e).trans (smul_comm ..)⟩

lemma up (h : Depth w x n f) : Depth w x (n+1) (fun y => w y • f y) :=
  let ⟨_,a,b⟩ := h
  ⟨_,a,b.mono fun _ e => by dsimp only; rw [e, smul_smul,pow_succ']⟩

lemma down (h : Depth w x (n+1) f) (hw : HolAt w x) : Depth w x n f :=
  let ⟨_,a,b⟩ := h
  ⟨_,hw.smul a,b.mono fun _ e => by dsimp only; rw [e, smul_smul,← pow_succ]⟩

lemma der {u : X → K} (h : Depth w x (n+1) u) (hw : nice w x) (i) :
    Depth w x n (D i u) := by
  obtain ⟨v,hv,e⟩ := h
  change nice v x at hv
  refine ⟨fun y => ((n+1 : ℕ) : K) * D i w y * v y + w y * D i v y,
    (((nice_const _).mul (hw.diff i)).mul hv).add (hw.mul (hv.diff i)), ?_⟩
  filter_upwards [hw.eventually,hv.eventually, eventually_eventually_nhdsZ e] with y a b g
  have r : D i u y = D i (fun z => (w z)^(n+1) * v z) y := difZ_congr g _
  rw [r, D_mul (a.pow _) b, D_pow a, smul_eq_mul, pow_succ, Nat.add_sub_cancel]
  ring

open EE.Spot
variable {u : X → M}

lemma jets (h : Depth w x (n+2) u) (hw : nice w x) :
    Depth w x (n+2) (wjet w u) := by
  have d (i) : Depth w x (n+1) (fun y => dm u y i) :=
    matrix fun _ _ => (h.entry ..).der hw _
  have dd (i j) : Depth w x n (fun y => ddm u y i j) :=
    matrix fun _ _ => ((d _).entry ..).der hw _
  have a (i) : HolAt (fun y => dz K w y i) x := hw.diff i
  have b (i j) : HolAt (fun y => ddz K w y i j) x := (hw.diff j).diff i
  refine h.pair ((pi fun i => (d i).up.sub (h.smul ((HolAt.const 2).mul (a i)))).pair
    (pi fun i => pi fun j => ?_))
  refine Depth.add (Depth.sub ?_ ?_)
    (h.smul (((HolAt.const 6).mul (a i)).mul (a j)))
  · exact (dd i j).up.up.congr (.of_forall fun _ => (smul_smul ..).trans
      (congrArg (· • _) (pow_two _).symm))
  · exact (((((h.down hw).smul (b i j)).add ((d i).smul (a j))).add
      ((d j).smul (a i))).up.smul (HolAt.const 2)).congr
        (.of_forall fun _ => smul_smul ..)

lemma linearize (h : Depth w x (n+2) u) (hw : HolAt w x)
    {g : X → M} (hg : IsMetricAt g x) :
    Depth w x (n+2) (dB w g u) := by
  obtain ⟨j,hj,e⟩ := h.jets hw
  have a := niceM_zoom.mp hg.nice
  obtain ⟨r,k⟩ := ((hw.pair a).pair (a.matrix_invZ hg.det_ne)).pair hj
  refine ⟨_, ⟨_,Metro.RawHol.first .ein
    (Metro.hol_data (.disc ..) k.fst.fst.fst k.fst.fst.snd k.fst.snd) k.snd⟩,
    e.mono fun y v => ?_⟩
  unfold dB dT; exact (congrArg _ v).trans ((Raw.dT_linear ..).map_smul ..)

lemma compose (h : Depth w x n f) {p : X → X} {v} {y}
    (hp : HolAt p y) (px : p y = x) (e : ∀ᶠ z in nhdsZ y, w (p z) = v z) :
    Depth v y n (fun z => f (p z)) := by
  subst x
  obtain ⟨g,hg,k⟩ := h
  refine ⟨_,hg.comp hp,?_⟩
  filter_upwards [hp.contAtZ.tendsto.eventually k,e] with z l r
  rw [l,r]

lemma frame (h : Depth w x n u) {J : X → M} (a : HolAt J x) :
    Depth w x n (fun y => (J y)ᵀ * u y * J y) := by
  obtain ⟨_,h,k⟩ := h
  have t : HolAt (fun y => (J y)ᵀ) x :=
    a.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  exact ⟨_,(t.mul h).mul a, k.mono fun _ e => by
    dsimp only at e ⊢; rw [e,mul_smul_comm,smul_mul_assoc]⟩

lemma hol (h : Depth w x n f) (hw : HolAt w x) : HolAt f x :=
  let ⟨_,a,b⟩ := h
  ((hw.pow n).smul a).congr b.symm

lemma wall (h : Depth w x (n+1) f) (e : w x = 0) : f x = 0 := by
  obtain ⟨_,-,b⟩ := h
  rw [eq_of_eventuallyEq_nhdsZ b]; simp [e]

end Depth
end

/-! ## The heat through the seam -/

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]
variable [DressBasic] [Spoke] [StrandTheory]

variable [Capsule] [StrandMore] [KmanTheory] [Pulse.GlyphTheory]
variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [WAction.Theory]
variable [Capsule.Pin] [Channel.Theory]
variable [Capsule.Theory] [Capsule.OK]
variable {σ : Bool} {ξ : Dial} {R : Recipe} {θ : Phase} {x : X}
variable {ι : Bool} {cut : Option K} {m : K}

open Capsule
open Capsule.Theory (badge_yard)

lemma badge_near (hx : x ∈ badge) : ∀ᶠ y in nhdsZ x, y ∈ badge :=
  (eventually_high_nhdsZ _).mono fun _ v => Capsule.Theory.badge_wide hx v

lemma disk_match (hx : x ∈ badge) (σ) : Match σ x :=
  Capsule.Theory.disk σ (badge_yard hx)

lemma disk_hol (hx : x ∈ badge) (σ) : HolAt (disk σ) x :=
  ⟨s 860, ((Capsule.Theory.disk_satin σ).hol DressBasic.vol (.top _) (badge_yard hx)).mono
    (fun _ h => ⟨badge_yard (Capsule.Theory.badge_wide hx h),disc_anti (by price []) h⟩)⟩

lemma disk_hits (hξ : Vol ξ) (hx : x ∈ badge) (σ θ) :
    (θ,disk σ x) ∈ rect σ true ξ :=
  (Capsule.Theory.hits hξ σ θ hx).1

lemma z_hol (hx : x ∈ badge) : HolAt z x := by
  have h : HolAt chi (disk true x) :=
    ⟨_,hol_curry (Strung.angle.hol DressBasic.vol (disk_hits DressBasic.vol hx true 0))⟩
  exact (HolAt.const _).sub ((h.comp (disk_hol hx true)).congr
    ((badge_near hx).mono fun _ v => (disk_match v true).chi))

lemma omega_hol (hx : x ∈ badge) : HolAt omega x :=
  ((kZ_hol _).comp (disk_hol hx true)).congr
    ((badge_near hx).mono fun _ v => (disk_match v true).scale)

lemma patio_near (hx : x ∈ patio σ) : ∀ᶠ y in nhdsZ x, y ∈ patio σ :=
  (eventually_high_nhdsZ _).mono fun _ v => Capsule.Theory.patio_wide hx v

lemma enter_hol (hx : x ∈ patio σ) : HolAt (enter σ) x :=
  ⟨_,(Capsule.Theory.enter_regular σ).hol _ hx⟩

lemma enter_scale (hx : x ∈ patio σ) : omega (enter σ x) = kZ x := by
  have h := Capsule.Theory.enter hx
  rw [← (Capsule.Theory.disk σ h.1).scale,h.2]

lemma omega_freq (hx : x ∈ badge) : ∃ᶠ y in nhdsZ x, omega y ≠ 0 := by
  have p := (disk_match hx true).patio
  have t := (enter_hol p).contAtZ.tendsto
  rw [(disk_match hx true).back] at t
  apply t.frequently
  exact ((kZ_freq _).and_eventually (patio_near p)).mono fun _ g =>
    (enter_scale g.2).symm ▸ g.1

lemma jac_hol {f : X → X} (h : HolAt f x) : HolAt (Jac f) x :=
  niceM_zoom.mp (fun i j => ((niceV_zoom.mpr h) i).diff j)

lemma disk_tram (hx : x ∈ badge) (σ) : Metro.Tram (disk σ) 1 kZ omega x where
  niceF := niceV_zoom.mpr (disk_hol hx σ)
  jac := right_ne_zero_of_mul (by
    rw [← Matrix.det_mul,(disk_match hx σ).jac,Matrix.det_one]; exact one_ne_zero)
  niceρ := nice_const _
  ne := one_ne_zero
  niceZ := kZ_hol _
  scale := (badge_near hx).mono fun _ h => by rw [(disk_match h σ).scale,Pi.one_apply,one_mul]
  punct := omega_freq hx

/-- Convert badge depth to depth in the actual conformal factor. -/
lemma depth_z {n} {f : X → M} (hx : x ∈ badge) (e : z x = 0)
    (h : Depth z x n f) : Depth omega x n f := by
  let r y := slopeZ K.sin 0 1 (z y)
  have sh : HolAt K.sin 0 := ⟨_,hol_sin _⟩
  have sl := sh.holAt_slopeZ 1
  rw [show (0,1,0) = ((0 : K),(1 : K),z x) by rw [e]] at sl
  have hr : HolAt r x := HolAt.comp (f := fun y => ((0 : K),(1 : K),z y)) sl
    ((HolAt.const 0).pair ((HolAt.const 1).pair (z_hol hx)))
  have en (y) : omega y = z y * r y := by
    unfold r
    rw [← smul_eq_mul, smul_slopeZ, smul_eq_mul,mul_one,zero_add,K.sin_zero,sub_zero,z,
      K.sin_pi_div_two_sub]
    rfl
  have ne : r x ≠ 0 := by
    unfold r; rw [e,slopeZ_zero,(hasDifZ_sin 0 1).difZ,K.cos_zero,mul_one]; exact one_ne_zero

  obtain ⟨_,a,b⟩ := h
  refine ⟨_,((hr.inv ne).pow n).smul a,?_⟩
  have v : nice r x := hr
  filter_upwards [b,v.eventually_ne ne] with y b d
  rw [b,en,mul_pow,smul_smul,mul_assoc, ← mul_pow,mul_inv_cancel₀ d,one_pow,mul_one]

abbrev plate (ξ : Dial) := drum.fabric (conn ξ)

lemma wrap_eq (σ g) : WAction.pull (disk σ) 1 g = wrap σ g := by
  funext y
  rw [Metro.pull_eq,Pi.one_apply,one_pow, one_smul]; rfl

lemma wrap_stone (hξ : Vol ξ) (hx : x ∈ badge) (σ) :
    WAction.pull (disk σ) 1 (stone ξ 0) =ᶠ[nhdsZ x] plate ξ := by
  rw [wrap_eq]
  exact (badge_near hx).mono fun _ v => ((OK.calm hξ).fabric σ 0 (badge_yard v)).symm

lemma plate_metric (hξ : Vol ξ) (hx : x ∈ badge) :
    EE.Spot.IsMetricAt (plate ξ) x :=
  ((disk_tram hx true).metric (stone_metric hξ (disk_hits hξ hx true 0).1 0)).congr
    (wrap_stone hξ hx true)

namespace Desk
variable (d : Desk)

def warm (ξ : Dial) (R : Recipe) (σ : Bool) :=
  wrap σ (d.heat σ ξ R 0)

variable (hξ : Vol ξ) (hR : R ∈ Boll) (hx : x ∈ badge)
include hξ hR hx

lemma warm_leg (σ) :
    Leg omega (plate ξ) (wrap σ (d.hem σ ξ R 0)) (d.w.dgCapsule ξ R σ) x
      (d.warm ξ R σ x) := by
  have k := disk_hits hξ hx σ 0
  refine Leg.transport (disk_tram hx σ) (stone_metric hξ k.1 0) (d.leg hξ hR k)
    (wrap_stone hξ hx σ) ?_ ?_ ?_ <;> rw [wrap_eq]
  · rw [Ribbon.dgCapsule,tint,Tint.re_pack]
  · rw [Ribbon.dgCapsule,tint,Tint.im_pack]

lemma warm_depth (e : z x = 0) :
    Depth omega x 6 (fun y => d.warm ξ R true y + d.warm ξ R false y) := by
  let u σ := wrap σ (d.hem σ ξ R 0)
  let p := d.w.patch ξ R
  have hu : wrap false (d.hem false ξ R 0) = 0 := by
    funext y; change _ * 0 * _ = 0; rw [mul_zero,zero_mul]
  have h : Depth omega x 6 (u true - p) := depth_z hx e
    (d.good.choose_spec.kiss hξ hR hx e).lift
  refine (h.linearize (omega_hol hx) (plate_metric hξ hx)).congr ?_
  filter_upwards [badge_near hx, (h.hol (omega_hol hx)).eventually] with y hy g
  have nice := (d.warm_leg hξ hR hy true).hem.nice
  have np : niceM p y := by
    rw [← sub_sub_cancel (u true) p]
    exact nice.sub (niceM_zoom.mpr g)
  have e' : dB omega (plate ξ) p y +
      ∑ σ, quad omega (plate ξ) (d.w.dgCapsule ξ R σ) y = 0 :=
    (d.good.choose_spec.show_badge hξ hR hy).einPatch
  rw [Fintype.sum_bool, ← eq_neg_iff_add_eq_zero] at e'
  rw [(dB_slot ..).sub nice np, e', sub_neg_eq_add,
    ← (d.warm_leg hξ hR hy true).eqn, ← (d.warm_leg hξ hR hy false).eqn,
    hu, (dB_slot ..).zero, zero_add, add_assoc]

end Desk

lemma disk_branch (x σ) : disk σ x = disk true x + ktx (-delay σ*K.pi) 0 := by
  refine ktx_ext ?_ ?_
  · cases σ <;> simp [disk,delay,branch,sub_eq_add_neg]
  · rw [ksp_add,ksp_ktx,add_zero]; simp [disk]

lemma disk_jac (hx : x ∈ badge) (σ) : Jac (disk σ) x = Jac (disk true) x := by
  rw [funext (fun y => disk_branch y σ)]
  have h := niceV_zoom.mpr (disk_hol hx true)
  ext i j
  change D j (fun y => disk true y i + _) x = _
  rw [D_add (h i) (nice_const _),D_const,add_zero]; rfl

lemma unwrap (hx : x ∈ badge) (f : X → M) (σ) :
    ((Jac (disk true) x)⁻¹)ᵀ * wrap σ f x * (Jac (disk true) x)⁻¹ =
      f (disk σ x) := by
  have h := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (disk_tram hx true).jac)
  rw [wrap,disk_jac hx σ,mul_assoc, mul_assoc _ (Jac _ _) _,h,mul_one,
    ← mul_assoc, ← Matrix.transpose_mul,h,Matrix.transpose_one,one_mul]

namespace Desk

variable (d : Desk)

/-- The single stroke, both legs. -/
def pot (ι : Bool) (ξ : Dial) (R : Recipe) : Lab.TField M :=
  fun θ x => (d.feeLeg true).ride ι none ξ R θ x + (d.feeLeg false).ride ι none ξ R θ x

variable (hξ : Vol ξ) (hR : R ∈ Boll)
include hξ hR

lemma raw_depth (hx : x ∈ badge) (e : z x = 0) :
    Depth omega x 6 (fun y =>
      d.heat true ξ R 0 (disk true y) + d.heat false ξ R 0 (disk false y)) := by
  refine ((d.warm_depth hξ hR hx e).frame ((jac_hol (disk_hol hx true)).matrix_invZ
    (disk_tram hx true).jac)).congr ?_
  filter_upwards [badge_near hx] with y hy
  rw [mul_add,add_mul,warm,warm,unwrap hy,unwrap hy]

lemma ride_badge {y : X} (hy : y ∈ badge) (hm : IntK m) (k : disk σ y = rewind ι m x)
    (θ) (s) :
    (d.feeLeg s).ride ι none ξ R θ x = flip ι (d.heat s ξ R 0 (disk s y)) := by
  have v : disk s y = rewind ι (m-delay σ+delay s) x := by
    rw [rewind_eq] at k ⊢
    refine ktx_ext ?_ ?_
    · have b (i) : disk i y 0 = t y - delay i * K.pi := by
        cases i <;> simp [disk,branch,delay]
      have t' := congrArg (fun a => a 0) k
      rw [b,ktx_zero] at t' ⊢
      karith [t']
    · rw [ksp_ktx]
      have e := congrArg ksp k
      simpa only [disk,ksp_ktx] using e
  have h : Mark s ι none ξ θ x (m-delay σ+delay s) :=
    ⟨(hm.sub (delay_int _)).add (delay_int _),accept_none _ _,
      v ▸ disk_hits hξ hy s _⟩
  rw [Skein.hit _ hξ h, ← v]
  exact congrArg (flip ι) (Pin.neutral ((d.heat_thread s).strung hR)
    hξ (disk_hits hξ hy s 0) (disk_match hy s).patio.2 _).2

lemma pot_depth (e : kZ x = 0) (ι θ) :
    Depth kZ x 6 (d.pot ι ξ R θ) := by
  by_cases u : ∃ σ m, Mark σ ι none ξ θ x m
  swap
  · refine Depth.zero.congr ?_
    filter_upwards [raft_near θ x] with y hy
    have l (σ) : Blank σ ι none ξ θ y :=
      Blank.wide (fun h => u ⟨σ,h⟩) hξ hy
    rw [pot, Skein.miss _ (l true), Skein.miss _ (l false),add_zero]
  obtain ⟨σ,m,h⟩ := u
  have eq : chi (rewind ι m x) = K.pi/2 := (chi_rewind ..).trans (wall_chi e)
  have hx := Capsule.Theory.on_rim hξ h.foot (by rw [eq,sub_self]; exact .zero)
  let f y := enter σ (rewind ι m y)
  have hy : f x ∈ badge :=
    Capsule.Theory.on_badge hξ h.foot (by rw [eq,sub_self]; exact .zero)
  have ez : z (f x) = 0 := by
    rw [z, ← (disk_match hy σ).chi, show disk σ _ = _ from (Capsule.Theory.enter hx).2,
      eq, sub_self]
  have w : HolAt (rewind ι m) x := ⟨0,hol_rewind ..⟩
  have a : HolAt f x := (enter_hol hx).comp w
  have n := w.contAtZ.tendsto.eventually (patio_near hx)
  have t := (d.raw_depth hξ hR hy ez).compose a rfl
    (n.mono fun _ k => (enter_scale k).trans (kZ_rewind ..))
  refine (t.linear (flip ι)).congr ?_
  filter_upwards [n,a.contAtZ.tendsto.eventually (badge_near hy)] with y k g
  have eq := d.ride_badge hξ hR g h.int (Capsule.Theory.enter k).2 θ
  rw [pot, eq true,eq false,map_add]

end Desk

/-! ## Smooth stroke density -/

abbrev hold : Set X := kThick (s 840) shell5

lemma hold_sub : shell5 ⊆ hold := subset_kThick

lemma hold_apron : hold ⊆ apron := by
  rintro _ ⟨_,h,k⟩
  exact apron_wide (shell_apron h) k

lemma hold_wide (h : x ∈ hold) : disc (s 840) x ⊆ hold := by
  obtain ⟨_,h,k⟩ := h
  exact fun _ r => ⟨_,h,kBall_trans r k⟩

lemma hold_near (h : x ∈ hold) : ∀ᶠ y in nhdsZ x, y ∈ hold :=
  (eventually_high_nhdsZ _).mono fun _ a => hold_wide h a

lemma shell_tube : shell5 ⊆ kTube := by
  intro x h
  change space x ⬝ᵥ space x ≤ 1
  rw [← krad_sq]
  exact (pow_le_pow_left₀ (krad_nonneg _) h.2 2).trans (by simp)

/-- Regular family on the thick shell, still in stamped coordinates. -/
structure Carried {A B : Type} [Arcs A] [Reps A B] (f : Recipe → Lab.TField A) : Prop where
  joint : Lab.JointT f Boll hold
  hol {R : Recipe} (hR : R ∈ Boll) (θ : Phase) {x : X} (hx : x ∈ hold) :
    Hol (Function.uncurry (f R)) (raft θ x)

namespace Carried

variable {f : Recipe → Lab.TField M}

lemma nice (h : Carried f) (hR : R ∈ Boll) (hx : x ∈ hold) (θ) :
    niceM (f R θ) x :=
  niceM_zoom.mpr ⟨_, hol_curry (h.hol hR θ hx)⟩

lemma congr (h : Carried f) {g : Recipe → Lab.TField M}
    (e : ∀ R ∈ Boll, ∀ θ, hold.EqOn (f R θ) (g R θ)) :
    Carried g :=
  ⟨h.joint.congr (fun _ a => e _ a.1 _ a.2.2),
    fun hR θ _ hx => (h.hol hR θ hx).congr
      (fun _ k => e _ hR _ (hold_wide hx (high_prod_iff.mp k).2))⟩

attribute [local irreducible] kPeel
lemma peel (h : Carried f) (w : ∀ R ∈ Boll, ∀ θ x, kZ x = 0 → f R θ x = 0) :
    Carried (fun R θ => kPeel (f R θ)) := by
  let ss : Set ((Recipe × Phase) × X) := (Boll ×ˢ Set.univ) ×ˢ hold
  have j := liftsOn_kPeel (f := fun a : Recipe × Phase => f a.1 a.2)
    (r := s 840) (s := ss) (by price [])
    (fun _ _ a _ k => ⟨a.1,hold_wide a.2 k⟩)
    (fun _ _ a => hol_curry (h.hol a.1.1 _ a.2))
    (h.joint.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      (fun _ a => ⟨a.1.1,trivial,a.2⟩))
    (fun _ _ a => w _ a.1.1 _ _)

  refine ⟨j.comp ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
    (fun _ a => ⟨⟨a.1,trivial⟩,a.2.2⟩), ?_⟩
  rintro R hR θ x ⟨y,hy,hx⟩
  have v := h.hol hR θ (hold_sub hy)
  rw [raft,disc_prod] at v ⊢
  rw [disc_eq (show x ∈ disc (s 840) y from hx)]
  exact hol_kPeel_param (by price []) (shell_tube hy) v (fun _ _ _ _ => w _ hR _ _)

end Carried

attribute [local irreducible] kPeel

lemma Depth.peel {f : X → M} {n} (h : Depth kZ x (n+1) f) (e : kZ x = 0) :
    Depth kZ x n (kPeel f) := by
  have t : x ∈ kTube := by
    change space x ⬝ᵥ space x ≤ 1
    rw [← krad_sq, kZ_zero.mp e]; simp
  obtain ⟨g,hg,p,hp⟩ := h
  obtain ⟨q,hq⟩ := ((kZ_hol x).pow n).smul hg
  refine ⟨g,hg, max 0 (max p q), ?_⟩
  refine kPeel_unique (le_max_left ..) t
    (hq.mono (disc_anti ((le_max_right ..).trans (le_max_right ..)))) (fun y hy => ?_)
  exact (smul_smul ..).trans ((congrArg (· • _) (pow_succ' _ _).symm).trans
    (hp (disc_anti ((le_max_left ..).trans (le_max_right ..)) hy)).symm)

lemma Carried.divide (n : ℕ) {f : Recipe → Lab.TField M} (h : Carried f)
    (d : ∀ R ∈ Boll, ∀ θ x, kZ x = 0 → Depth kZ x (n+1) (f R θ)) :
    Carried (fun R θ x => ((kZ x)^n)⁻¹ • f R θ x) := by
  induction n generalizing f with
  | zero => exact h.congr (fun _ _ _ _ _ => by simp)
  | succ n ih =>
    have w := fun R a θ x e => (d R a θ x e).wall e
    refine (ih (h.peel w) (fun R a θ x e => (d R a θ x e).peel e)).congr ?_
    intro R a θ x _
    dsimp only
    by_cases e : kZ x = 0
    · rw [w R a θ x e, ((d R a θ x e).peel e).wall e, smul_zero,smul_zero]
    · rw [kPeel, ite_eq_right e, smul_smul, pow_succ, mul_inv]

/-- Raise a source to a density. -/
def raised (g : M) : M →ₗ[K] M where
  toFun h := (2 * rt g.det) • EE.raise g⁻¹ h
  map_add' _ _ := by rw [EE.raise,mul_add,add_mul,smul_add]; rfl
  map_smul' c h := by
    change (2 * rt g.det) • (g⁻¹ * (c • h) * g⁻¹) = c • _
    rw [mul_smul_comm, smul_mul_assoc, smul_comm]; rfl

def residual (g : M) (x : X) : M →ₗ[K] M :=
  ((kZ x)^4)⁻¹ • raised g

lemma stone_det (hξ : Vol ξ) (hx : x ∈ apron) (θ) :
    ExactPrice 0 (stone ξ θ x).det := by
  have k := Spoke.tablet hξ
  have m := apr_moat hx
  refine ⟨by simpa using (k.price θ m).detZ,?_⟩
  have g := (k.inverse θ m).detZ
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,mul_zero] at g
  zprice [g,(k.det θ m).ne]

lemma lift_raised {E T : Type} [Reps E T] {U : Set E} {f g : E → M}
    (hg : LiftsOn g U) (hf : LiftsOn f U) (he : ∀ y ∈ U, (g y).det ≠ 0) :
    LiftsOn (fun y => raised (g y) (f y)) U := by
  have d : LiftsOn (fun y => (g y).det) U :=
    ⟨fun x => (hg.model x).det,fun _ a _ b => (hg.models a b).det⟩
  have i : LiftsOn (fun y => (g y)⁻¹) U :=
    ⟨fun x => (hg.model x)⁻¹,fun _ a _ b => (hg.models a b).inv_mat (he _ a)⟩
  exact ((LiftsOn.const 2).mul d.abs.sqrt).smul ((i.mul hf).mul i)

lemma hol_raised {E : Type} [Arcs E] {U : Set E} {f g : E → M}
    (hg : Hol g U) (hf : Hol f U) (he : ∀ y ∈ U, ExactPrice 0 (g y).det)
    (hs : ∀ y ∈ U, (g y).det < 0) :
    Hol (fun y => raised (g y) (f y)) U := by
  have v : Hol (fun y => rt (g y).det) U := by
    intro c a b
    have p t (h : t ∈ delta) := (he _ (b h)).neg
    refine ((hg.detZ a b).neg.sqrt (p _ zero_mem_delta).2
      (fun _ h => (p _ h).1.sub (p _ zero_mem_delta).1)).congr (fun t h => ?_)
    change _ = K.sqrt |(g (c t)).det|
    rw [abs_of_neg (hs _ (b h))]
  have i := hg.matrix_invZ he
  exact ((Hol.const 2).mul v).smul ((i.mul hf).mul i)

namespace Desk
variable (d : Desk)

def due (ι ξ R θ x) := residual (stone ξ θ x) x (d.pot ι ξ R θ x)

lemma pot_carried (hξ : Vol ξ) (ι) : Carried (d.pot ι ξ) where
  joint := (LiftsOn.add ((d.feeLeg true).joint hξ ι) ((d.feeLeg false).joint hξ ι)).mono
    (fun _ h => ⟨h.1,trivial,hold_apron h.2.2⟩)
  hol hR θ _ _ := ((d.feeLeg true).hol hξ hR ι none θ _).add
    ((d.feeLeg false).hol hξ hR ι none θ _)

lemma due_carried (hξ : Vol ξ) (ι) : Carried (d.due ι ξ) := by
  have h := (d.pot_carried hξ ι).divide 4
    (fun _ hR θ _ e => (d.pot_depth hξ hR e ι θ).down (kZ_hol _))
  unfold due residual
  simp only [LinearMap.smul_apply, ← map_smul]
  refine ⟨lift_raised ((stone_lift hξ).comp LiftsOn.id.snd
    (fun _ h => ⟨trivial, hold_apron h.2.2⟩)) h.joint
    (fun _ h => (stone_det hξ (hold_apron h.2.2) _).2.ne_zero),?_⟩
  intro R hR θ x hx
  have k := hold_apron hx
  exact hol_raised (stone_hol hξ k θ) (h.hol hR θ hx)
    (fun _ a => stone_det hξ (apron_wide k (high_prod_iff.mp a).2) _)
    (fun _ a => (Spoke.tablet hξ).det _ (apr_moat (apron_wide k (high_prod_iff.mp a).2)))

end Desk

/-! ## Density divergence of a stroke -/

open EE.Spot

private lemma dim : Fintype.card (Fin 4) = 4 := Fintype.card_fin _

section
variable {g h u : X → M}

lemma convert_low (hg : EE.IsMetric (g x)) (hh : (h x).IsSymm)
    (e : B kZ g x = 0) (v : dB kZ g h x = 0) :
    WAction.N kZ g x = 0 ∧ dN kZ g h x = 0 ∧
    WAction.S kZ (vol g) g x = 0 ∧ dS kZ (vol g) g h x = 0 := by
  have l := (sound_data kZ (μ := 0) hg).injective_convertOut dim
    (o := .ein) (by simp)
  unfold B dB at *
  rw [convert_T _ _ _ dim hg] at e
  have hn := l (e.trans (Raw.convertOut_zero ..).symm)
  rw [convert_dT _ _ _ dim hg hh hn] at v
  have hv := l (v.trans (Raw.convertOut_zero ..).symm)
  refine ⟨hn,hv,?_,?_⟩
  · rw [WAction.S, convert_T _ _ _ dim hg,hn,Raw.convertOut_zero]
  · rw [dS,convert_dT _ _ _ dim hg hh hn,hv,Raw.convertOut_zero]

lemma convert_high (hg : EE.IsMetric (g x)) (hh : (h x).IsSymm) (hu : (u x).IsSymm)
    (e : B kZ g x = 0) (v : dB kZ g h x = 0) :
    raised (g x) (d2B kZ g h h x + dB kZ g u x) =
      p2S kZ (vol g) g h h u x := by
  have r := convert_low hg hh e v
  change raised (g x) (p2B kZ g h h u x) = _
  rw [p2S,p2B,convert_p2T .ein _ _ dim hg hh hh hu r.1 r.2.1 r.2.1,
    convert_p2T .den _ _ dim hg hh hh hu r.1 r.2.1 r.2.1]
  rfl

lemma convert_quad (hg : EE.IsMetric (g x)) (hh : (h x).IsSymm)
    (e : B kZ g x = 0) (v : dB kZ g h x = 0) :
    raised (g x) (d2B kZ g h h x) =
      d2S kZ (vol g) g h h x := by
  have t := convert_high hg hh (u := 0) rfl e v
  change _ = d2S _ _ _ _ _ _ + dS _ _ _ _ _ at t
  rwa [(dS_slot ..).zero,(dB_slot ..).zero,add_zero,add_zero] at t

def divergence (g : X → M) (x : X) :
    (M × (Fin 4 → M)) →ₗ[K] X where
  toFun a := kZ x • EE.divDen (christ g x) a.1 a.2 +
    EE.pair (g x) a.1 • ((g x)⁻¹ *ᵥ dz K kZ x)
  map_add' a b := by
    funext i
    simp only [EE.divDen, EE.pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, add_mul]
    abel
  map_smul' c a := by
    funext i
    simp only [EE.divDen, EE.pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, mul_left_comm _ c,
      ← Finset.mul_sum, ← mul_add]

    rw [mul_assoc c (∑ _, _), ← mul_add]; rfl

structure Dry (g : X → M) (x : X) (h : X → M) : Prop where
  niceH : niceM h x
  bal : BalanceB kZ g x h

lemma div_as (g h : X → M) (x) :
    divB kZ g h x = divergence g x (h x,dm h x) := rfl

lemma Dry.add (a : Dry g x h) (b : Dry g x u) :
    Dry g x (fun y => h y + u y) := by
  refine ⟨a.niceH.add b.niceH,?_⟩
  unfold BalanceB
  rw [div_as, dm_add a.niceH b.niceH, ← Prod.mk_add_mk, map_add, ← div_as,
    ← div_as,a.bal,b.bal,Matrix.add_mulVec,smul_add]

lemma Dry.congr (a : Dry g x h) (e : h =ᶠ[nhdsZ x] u) : Dry g x u := by
  refine ⟨a.niceH.congr e,?_⟩
  unfold BalanceB
  rw [← divB_congr a.niceH e,← eq_of_eventuallyEq_nhdsZ e]
  exact a.bal

lemma dry_pair (hg : IsMetricAt g x) (hh : SymAt h x) (hu : SymAt u x)
    (e : B kZ g =ᶠ[nhdsZ x] 0) (v : dB kZ g h =ᶠ[nhdsZ x] 0) (nz : kZ x ≠ 0) :
    Dry g x (fun y => raised (g y) (d2B kZ g h h y + dB kZ g u y)) := by
  have l := (hg.eventually.and (hh.symm.and (e.and v))).mono fun _ a =>
    convert_low a.1.isMetric a.2.1 a.2.2.1 a.2.2.2
  have t := (WAction.Theory.interior dim (kZ_hol _) hg nz).bianchiS hg.isVolumeAt
  have r : Dry g x (p2S kZ (vol g) g h h u) :=
    ⟨(nice_d2T .den (kZ_hol _) hg.nice_vol hg.nice hg.det_ne hh.nice hh.nice).add
      (nice_dT .den (kZ_hol _) hg.nice_vol hg.nice hg.det_ne hu.nice),
      t.second hh hh hu (l.mono fun _ a => a.2.2.1)
        (l.mono fun _ a => a.2.2.2) (l.mono fun _ a => a.2.2.2)⟩
  refine r.congr ?_
  filter_upwards [hg.eventually,hh.symm,hu.symm,e,v] with y g h u e v
  exact (convert_high g.isMetric h u e v).symm

lemma Leg.dry {f : X → N} {a : X → M} (hg : IsMetricAt g x)
    (h : ∀ᶠ y in nhdsZ x, Leg kZ g u f y (a y))
    (e : B kZ g =ᶠ[nhdsZ x] 0) (nz : kZ x ≠ 0) :
    Dry g x (fun y => raised (g y) (a y)) := by
  have l := of_eventually_nhdsZ h
  have p := dry_pair hg l.re l.hem e (h.mono fun _ k => k.waveR) nz
  have z : SymAt (0 : X → M) x := ⟨.const 0,.of_forall fun _ => rfl⟩
  have q := dry_pair hg l.im z e (h.mono fun _ k => k.waveI) nz
  refine (p.add q).congr (h.mono fun y k => ?_)
  dsimp only; rw [← map_add,(dB_slot ..).zero,add_zero,← k.eqn,quad,add_assoc,add_left_comm]

lemma Leg.sym_heat {f : X → N} {a} (l : Leg kZ g u f x a) (hg : IsMetricAt g x) :
    a.IsSymm := by
  have r := WAction.Theory.regular dim (kZ_hol _) hg
  rw [← l.eqn]
  exact (r.symm_dT .ein 0 l.hem).add ((r.symm_d2T .ein 0 l.re l.re).add
    (r.symm_d2T .ein 0 l.im l.im))

end

namespace Desk
variable (d : Desk) (hξ : Vol ξ) (hR : R ∈ Boll)
include hξ hR

lemma pot_symm (hx : x ∈ apron) (ι θ) : (d.pot ι ξ R θ x).IsSymm :=
  ((d.ride_leg hξ hR hx true ι none θ).sym_heat (stone_metric hξ hx θ)).add
    ((d.ride_leg hξ hR hx false ι none θ).sym_heat (stone_metric hξ hx θ))

lemma pot_dry (hx : x ∈ apron) (nz : kZ x ≠ 0) (ι θ) :
    Dry (stone ξ θ) x (fun y => raised (stone ξ θ y) (d.pot ι ξ R θ y)) := by
  have h (s) := Leg.dry (stone_metric hξ hx θ)
    ((apron_near hx).mono fun _ k => d.ride_leg hξ hR k s ι none θ)
    ((apron_near hx).mono fun _ k => (Spoke.tablet hξ).ein _ (apr_moat k)) nz
  simp only [pot,map_add]
  exact (h true).add (h false)

lemma due_symm (hx : x ∈ apron) (ι θ) : (d.due ι ξ R θ x).IsSymm := by
  have h := ((Spoke.tablet hξ).symm θ (apr_moat hx)).inv
  rw [due,residual,LinearMap.smul_apply]
  apply Matrix.IsSymm.smul
  change ((2 * rt (stone ξ θ x).det) • EE.raise _ _).IsSymm
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm,EE.raise,Matrix.transpose_mul,Matrix.transpose_mul,
    h,d.pot_symm hξ hR hx,mul_assoc]

lemma due_div (hx : x ∈ hold) (ι θ) :
    divB kZ (stone ξ θ) (d.due ι ξ R θ) x = 0 := by
  by_cases e : kZ x = 0
  · have v : d.due ι ξ R θ x = 0 := by
      rw [due,(d.pot_depth hξ hR e _ _).wall e,map_zero]
    simp [divB,e,v,EE.pair]
  have l := hold_apron hx
  have k : SymAt (d.due ι ξ R θ) x :=
    ⟨(d.due_carried hξ ι).nice hR hx θ,
      (apron_near l).mono fun _ a => d.due_symm hξ hR a ι θ⟩
  have hz : nice kZ x := kZ_hol _
  refine (balanceB_iff dim hz (stone_metric hξ l θ) e k ?_).mp (d.pot_dry hξ hR l e ι θ).bal
  filter_upwards [hz.eventually_ne e] with y hy
  rw [due,residual,LinearMap.smul_apply,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hy),one_smul]

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Billing
