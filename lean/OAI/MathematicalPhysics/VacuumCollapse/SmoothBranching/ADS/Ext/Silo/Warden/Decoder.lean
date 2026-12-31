module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit.Dot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mounted
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Payload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patchwork.Ramp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Secular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Stencil

/-!
# Decoder and tests for the metric wages

At a checkpoint we'll use cap-and-filter procedures to pass from arbitrary
raw fields to controlled K metrics, with patches to enforce **exact**
constraints in K. To show that we can produce such checkpoints in the
iteration we'll need round-trip identities: given particular K metrics,
encode so that decoding sees those very fields. Here we give basic tools
for these two directions, and check transfer of the real tests
(`Stencil`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
## Metric checkpoint codec: preprocessing

A continuousizing step accepts arbitrary raw input. In rough mode we
cap entries, so recovery admits a width and price budget even without
a priori control by a K-symbol. The preprocessing also enforces exact
periods and symmetries.

-/

section
open ZoomCalc

open Ultra Orbit

open scoped Matrix Matrix.Norms.Elementwise
local notation "Raw" => V 4 → Mat 4 4
local notation "Symb" => KV 4 → KMat 4 4

/-- Settings for metric storage. -/
structure Loom (R : Type) where
  X : R
  f : R
  m : R

namespace Loom

structure Link [Zoom] (l : Loom K) (L : Hy (Loom ℝ)) (x : ℝ) : Prop where
  scale : Reads l.X L.X
  freq : Reads l.f L.f
  order : Reads l.m L.m
  Xpos : 0 < l.X
  fpos : 0 < l.f
  mpos : 0 < l.m
  xpos : 0 < x
  price : ExactPrice (-x) l.X
  natural : Ev (∃ n : ℕ, (L.m : ℝ) = n)

/-- Rough-mode cap and transpose mirroring. -/
def iron (X : ℝ) (rough : Bool) (g : Raw) : Raw :=
  fun x => Matrix.of fun i j =>
    let v := g x (min i j) (max i j)
    if rough then max (-X) (min v X) else v

/-- Continuous symmetrization. -/
def prep (L : Loom ℝ) (rough : Bool) (g : Raw) : Raw :=
  average L.m (wrap L.f (iron L.X rough
    (continuousizeRaw (RawRender.tiny L.X⁻¹) g)))

lemma iron_symm (X) (b) (g : Raw) (x) : (iron X b g x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, iron, Matrix.of_apply, min_comm j i, max_comm j i]

lemma iron_continuous (X) (b) {g : Raw} (h : Continuous g) : Continuous (iron X b g) := by
  apply continuous_matrix
  intro i j
  simp only [iron, Matrix.of_apply]
  split
  · exact continuous_const.max ((h.matrix_elem _ _).min continuous_const)
  · exact h.matrix_elem _ _

lemma iron_bound {X : ℝ} (h : 0 < X) (g : Raw) (x) : ‖iron X true g x‖ ≤ X := by
  rw [Matrix.norm_le_iff h.le]
  intro i j
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left .., max_le (by linarith) (min_le_right ..)⟩

variable [Zoom] {x : ℝ} {l : Loom K} {L : Hy (Loom ℝ)} {b : Bool}
  {g : Symb} {G : Hy (V 4 → Mat 4 4)}

theorem Link.clip (h : l.Link L x) {a : K} (p : Price 0 a) : |a| < l.X :=
  ((p.high (neg_lt_zero.mpr h.xpos)).abs_lt h.price.low).trans_eq (abs_of_pos h.Xpos)

namespace Link

variable (h : l.Link L x)

include h

lemma iron_models (modl : Models g G) (sym : ∀ z, (g z).IsSymm)
    (p : b = true → ∀ z, Price 0 (g z)) : Models g (iron L.X b G) := by
  intro z hz y hy i j
  simp only [iron, Matrix.of_apply]
  have e : g z i j = g z (min i j) (max i j) := by
    cases le_total i j with
    | inl le => rw [min_eq_left le, max_eq_right le]
    | inr le =>
      rw [min_eq_right le, max_eq_left le]
      exact (sym z).apply j i
  rw [e]
  cases b
  · exact (modl hz hy).entry _ _
  · let a := g z (min i j) (max i j)
    have ha : |a| ≤ l.X := (h.clip ((p rfl z).entry _ _)).le
    have k := h.scale.neg.max (((modl hz hy).entry (min i j) (max i j)).min h.scale)
    rw [min_eq_left (abs_le.mp ha).2, max_eq_right (abs_le.mp ha).1] at k
    exact k

lemma Xgood : Ev (0 < L.X) := h.scale.ev_pos h.Xpos

lemma rate (n : ℕ) : L.X⁻¹ ^ n ≐[thin] stepR (x * n) := by
  apply ((h.scale.inv h.Xpos.ne').pow n).exactPrice_iff.mp
  convert h.price.inv.pow n using 1
  ring

lemma prep_cost (G : Hy (V 4 → Mat 4 4)) :
    Ev (∀ z, ‖L.prep true G z‖ ≤ 16 * L.X) :=
  (((h.order.ev_pos h.mpos).and h.natural).and h.Xgood).mono fun k z =>
    bound_average _ k.1.1 k.1.2 (bound_wrap _ _ (iron_bound k.2 _)) z

variable [FilterTheory]

lemma tiny : Ev (0 < RawRender.tiny L.X⁻¹) ∧ Flat (RawRender.tiny L.X⁻¹) :=
  RawRender.tiny_spec h.xpos (h.Xgood.mono fun k => inv_pos.mpr k) (by simpa using h.rate 1)

lemma prep_models [AxK.Theory] (modl : Models g G) (sym : ∀ z, (g z).IsSymm)
    (t : RepeatsK l.f g) (a : AxesK l.m g)
    (p : b = true → ∀ z, Price 0 (g z)) : Models g (L.prep b G) :=
  models_average h.mpos h.order h.natural (models_wrap h.fpos h.freq
    (h.iron_models (modl.continuousized h.tiny.1 h.tiny.2) sym p) t) a

lemma prep_properties (b : Bool) (G : Hy (V 4 → Mat 4 4)) :
    Ev (Continuous (L.prep b G) ∧ Repeats L.f (L.prep b G) ∧ Axes L.m (L.prep b G) ∧
      ∀ z, (L.prep b G z).IsSymm) :=
  ((h.tiny.1.and (h.order.ev_pos h.mpos)).and h.natural).mono fun k =>
    ⟨continuous_average _ _ (continuous_wrap _ _
      (iron_continuous _ _ (continuousizeRaw_spec k.1.1 G).1)),
      repeats_average _ _ _ (repeats_wrap _ _), axes_average _ k.1.2 k.2,
      symm_average _ _ (symm_wrap _ _ (iron_symm _ _ _))⟩

end Link

end Loom

end

/-!
## Width control of the metric codec

-/

section
namespace Loom
open ZoomCalc

open Ultra Orbit

open scoped Matrix Matrix.Norms.Elementwise
local notation "Raw" => V 4 → Mat 4 4
local notation "Symb" => KV 4 → KMat 4 4

def bands (L : Loom ℝ) (n : ℕ) : V 4 := fun _ => L.X⁻¹ ^ n

/-- Metric codec parameters: base, symmetry settings (in `L`);
filter cost proportionality `n`; rough or rendering mode (`b`). -/
def weave (L : Loom ℝ) (n : ℕ) (b : Bool) (g : Raw) : Raw :=
  filterRaw L.X (L.bands n) (L.prep b g)

structure Thread [Zoom] (l : Loom K) (w : ℝ) (g : Symb) : Prop where
  width : UniformZ w g
  symm : ∀ z, (g z).IsSymm
  time : RepeatsK l.f g
  axial : AxesK l.m g

namespace Link

variable [Zoom] [FilterTheory] {w x : ℝ} {l : Loom K} {L : Hy (Loom ℝ)}
  {g : Symb} {G : Hy (V 4 → Mat 4 4)} {b : Bool} {n : ℕ}

variable (h : l.Link L x)

include h

omit [FilterTheory] in
lemma bands_pos (n) : Ev (∀ i, 0 < L.bands n i) :=
  h.Xgood.mono fun k _ => pow_pos (inv_pos.mpr k) n

theorem weave_consistent [AxK.Theory] (wn : w < x * n)
    (t : Thread l w g) (modl : Models g G) (p : b = true → ∀ z, Price 0 (g z)) :
    Models g (L.weave n b G) ∧ TameZ (L.weave n b G) (Set.univ : Set (KV 4)) := by
  have C := (h.prep_properties b G).left
  have inf (c : ℝ) : Ev (c < L.X) :=
    (Reads.real c).ev_lt h.scale ((le_abs_self _).trans_lt (h.clip (Price.real c)))
  have s (i) : L.bands n i ≺[thin] stepR w :=
    fun e => stepR_thin_strict_iff.mpr wn (e.trans (h.rate n).1)
  have f (i) : ¬Flat (L.bands n i) :=
    mt ((h.scale.inv h.Xpos.ne').pow n).flat_iff.mp (pow_ne_zero _ (inv_ne_zero h.Xpos.ne'))
  have M (z) : ModelsOn g (L.prep b G) (box (fun _ => w) z) :=
    (h.prep_models modl t.symm t.time t.axial p).mono (Set.subset_univ _)
  refine ⟨fun z _ => (M z).filtered ?_ C inf s mem_box_self, fun z _ =>
    (M z).tame_filtered C h.scale.moderate s (h.bands_pos n) f mem_box_self⟩
  rw [box_const]
  exact t.width.hol z

theorem weave_rate [TransferTheory] (n) (G : Hy (V 4 → Mat 4 4)) :
    RateZ (L.weave n true G) (Set.univ : Set (KV 4)) (-x) (x * n) := by
  apply boxRateZ_const_iff.mp
  refine filterRaw_boxRate h.scale.moderate (h.bands_pos n) (h.prep_properties true G).left
    (fun _ => (h.rate n).2) ?_
  intro _ _ _ _ _ _
  have e : 16 * L.X ≲[thin] stepR (-x) := ((Reads.ofNat 16).mul h.scale).price_iff.mp
    (((Price.ofNat 16).mul h.price.price).mono (by simp))
  exact Budget.Bound.trans (thin.of_bound (.of_le (.of_forall (norm_nonneg _))
    ((h.prep_cost G).mono fun k => k _))) e

end Link

end Loom
end

/-!
## Metric recovery and rendering

-/

section
namespace Loom
open ZoomCalc

open Ultra Orbit

open scoped Matrix Matrix.Norms.Elementwise
local notation "Raw" => V 4 → Mat 4 4
local notation "Symb" => KV 4 → KMat 4 4

open scoped ContDiff

section

namespace Link

variable [Zoom] [FilterTheory] {w x : ℝ} {l : Loom K} {L : Hy (Loom ℝ)}
  {g : Symb} {G : Hy (V 4 → Mat 4 4)} {b : Bool} {n : ℕ}

variable (h : l.Link L x)

include h

lemma weave_ok (n) (b) (G : Hy (V 4 → Mat 4 4)) :
    Ev (let d := L.weave n b G
      ContDiff ℝ ∞ d ∧ Repeats L.f d ∧ Axes L.m d ∧ ∀ z, (d z).IsSymm) := by
  refine ((h.prep_properties b G).and (h.bands_pos n)).mono ?_
  rintro _ ⟨⟨c, t, a, sym⟩, p⟩
  exact ⟨filterRaw_contDiff _ p c, fun z hz => Ax.filterRaw_shiftT _ _ _ c (t z hz),
    fun z hz => Ax.filterRaw_rot _ _ rfl _ c (a z hz), Ax.filterRaw_symm _ _ c sym⟩

theorem mount [AxK.Theory] (wn : w < x * n)
    (t : Thread l w g) (modl : Models g G) : Mounted g (L.weave n false G) L.f := by
  obtain ⟨m, T⟩ := h.weave_consistent (b := false) wn t modl (by simp)
  have e := h.weave_ok n false G
  refine ⟨m, T, e.left, e.right.right.right, ?_⟩
  refine (e.and (h.freq.ev_pos h.fpos)).mono ?_
  rintro _ ⟨ok, pos⟩
  exact ok.2.1 _ ⟨1, by rw [Int.cast_one]; field_simp⟩

theorem recover [AxK.Theory] [TransferTheory] (n : ℕ) (G : Hy (V 4 → Mat 4 4)) :
    ∃ g : Symb, Thread l (x * n) g ∧ Models g (L.weave n true G) ∧ ∀ z, Price (-x) (g z) := by
  let g : Symb := shadowZ _ _ (L.weave n true G)
  have r := h.weave_rate n G
  have m : Models g _ := r.tame.models_shadowZ
  have e := (h.weave_ok n true G).right
  refine ⟨g, ?_, m, fun z => r.price_shadowZ (Set.mem_univ z)⟩
  exact
    { width := ⟨⟨_, m⟩, fun z => (r.mono (Set.subset_univ _)).hol_shadowZ⟩
      symm := by
        intro z
        have hz := m (Set.mem_univ _) (Reads.rep z)
        ext i j
        exact ((hz j i).eq (hz i j) (e.mono fun k => (k.2.2 _).apply i j))
      time := repeatsK_of_raw h.fpos.ne' h.freq m e.left
      axial := axesK_of_raw h.mpos.ne' h.order m e.right.left }

end Link

end

/-- Raw scalar mask codec. Used on the main lane. -/
def veil (L : Loom ℝ) (n : ℕ) (f : V 4 → ℝ) (z : V 4) : ℝ :=
  L.weave n true (fun t => dot (f t)) z 0 0

variable [Zoom]

structure Mask (f : K) (w : ℝ) (g : KV 4 → K) : Prop where
  width : UniformZ w g
  time {t} (ht : IntK (f * t / (2 * K.pi))) (z) : g (AxK.shiftT t z) = g z

variable [AxK.Theory]

lemma rot_trivial {m : K} (h : m = 1) {z} (hz : IntK (m * z / (2 * K.pi))) : AxK.rotM z = 1 := by
  have e := hz.wave_eq_one
  rw [h, one_mul, KC.wave, mul_div_cancel₀ _ twoPi_ne] at e
  have c : z.cos = 1 := by simpa using congrArg KC.re e
  have s : z.sin = 0 := by simpa using congrArg KC.im e
  apply Eq.trans _ AxK.rotM_zero
  simp [AxK.rotM, c, s]

lemma axesK_trivial {m : K} (h : m = 1) (g : Symb) : AxesK m g := by
  intro z hz x
  rw [← AxK.rotM_mulVec, rot_trivial h hz, Matrix.one_mulVec, one_mul, Matrix.transpose_one, mul_one]

variable [FilterTheory] {w x : ℝ} {l : Loom K} {L : Hy (Loom ℝ)}

theorem Link.recover_veil [TransferTheory] (h : l.Link L x) (n : ℕ) (f : Hy (V 4 → ℝ)) :
    ∃ g : KV 4 → K, Mask l.f (x * n) g ∧ Models g (L.veil n f) ∧ ∀ z, Price (-x) (g z) := by
  obtain ⟨g, t, m, p⟩ := h.recover n (fun z => dot (f z))
  exact ⟨fun z => g z 0 0,
    ⟨t.width.entry _ _, fun ht z => congrArg (fun v : KMat 4 4 => v 0 0) (t.time _ ht z)⟩,
    fun _ hz _ hy => (m hz hy).entry _ _, fun z => (p z).entry _ _⟩

theorem Link.veil_models (h : l.Link L x) (a : l.m = 1) {n : ℕ} (wn : w < x * n)
    {g : KV 4 → K} (t : Mask l.f w g) {f : Hy (V 4 → ℝ)} (m : Models g f)
    (p : ∀ z, Price 0 (g z)) : Models g (L.veil n f) := by
  have ht : Thread l w (fun z => dot (g z)) :=
    ⟨t.width.ksmul (.const _), fun _ => Matrix.isSymm_one.smul _,
     fun _ e z => congrArg dot (t.time e z), axesK_trivial a _⟩
  have e := h.weave_consistent (b := true) (G := fun z => dot (f z)) wn ht
    (fun _ hz _ hy => dot_reads (m hz hy))
    (fun _ z => ((p z).smul (Price.one (A := KMat 4 4))).mono (by simp))
  intro z hz y hy
  rw [← dot_zero_zero (g z)]
  exact (e.1 hz hy).entry _ _

end Loom
end

/-!
## Quiet and mask patching

Pointwise recipes, common to raw and zoomed fields. The argument
`τ` is always smooth transition (on the respective field).

-/

section
open ZoomCalc

namespace Stitch

section
variable {R : Type} [Field R]
local notation "Signal" => (Fin 4 → R) → R

/-- Replace `f` by `g` in proportion `a`. -/
def inset (a : Signal) (f g : Cloth R) : Cloth R :=
  fun x => f x + a x • (g x - f x)

variable (τ : R → R)

/-- Ramp in the level `ℓ`. -/
def ramp (ℓ : Signal) (b d : R) : Signal :=
  fun x => τ ((ℓ x - b) / d)

/-- Weight computed from a mask. -/
def shade (u : Signal) : Signal :=
  fun x => τ (2 * u x - 2⁻¹)

/-- Quiet weight: one through the inner threshold, including
the whole negative-level side. -/
def quiet (ℓ : Signal) (X : R) : Signal :=
  ramp τ ℓ (20000 * (X ^ 10)⁻¹) (- (10000 * (X ^ 10)⁻¹))

/-- Use the upper patch preferentially. Only on the main lane. -/
def panel (lane : Stage.Lane) (f light dark : Cloth R) (u l : Signal) : Cloth R :=
  if lane = .main then
    inset (shade τ u) (inset (shade τ l) f dark) light
  else f

def nominate (lane : Stage.Lane) (ℓ : Signal) (X : R) (quietMetric f light dark : Cloth R)
    (u l : Signal) : Cloth R :=
  inset (quiet τ ℓ X) (panel τ lane f light dark u l) quietMetric

def rim (radius : Signal) (X : R) : Signal :=
  fun x => τ (2 + X * (radius x - 5))

variable [Request] [Design]

/-- Weight for stitching in a sleeve at small positive depth. -/
def hem (ℓ : Signal) (X : R) : Signal :=
  let a := 5e-8 * Hall.collar X
  let b := (X ^ 10)⁻¹
  fun x => ramp τ ℓ a a x * ramp τ ℓ (600 * b) (- (100 * b)) x

end

open scoped Matrix

variable [Zoom]
local notation "τ" => K.smoothTransition
local notation "Sig" => K4 → K

variable {a : Sig} {f g : Cloth K} {x : K4}

theorem inset_zero (h : a x = 0) : inset a f g x = f x := by simp [inset, h]

theorem inset_one (h : a x = 1) : inset a f g x = g x := by simp [inset, h]

theorem inset_eq (h : f x = g x) : inset a f g x = f x := by simp [inset, h]

theorem inset_price {p : ℝ} {B : KMat 4 4} (c : Price 0 (a x))
    (l : Price p (f x - B)) (r : a x ≠0 → Price p (g x - B)) :
    Price p (inset a f g x - B) := by
  by_cases h : a x = 0
  · rwa [inset_zero h]
  have e := (r h).sub l
  rw [sub_sub_sub_cancel_right] at e
  rw [inset, add_sub_right_comm]
  exact l.add ((c.smul e).mono (by simp))

end Stitch

open Stitch

open scoped Matrix

variable [Zoom]
local notation "τ" => K.smoothTransition
local notation "Sig" => K4 → K

/-- Gross without an exterior condition. -/
structure Layers (w : ℝ) (h : Hall K) (b : Spacing K) (g : K → Cloth K) : Prop where
  width : UniformZ w (Function.uncurry g)
  symm (v x) : (g v x).IsSymm
  time {s t} (hs : Round b.inherited b.slow s t) (v x) : g (v + s) (AxK.shiftT t x) = g v x
  axial {z : K} (hz : IntK (h.mz * z / (2 * K.pi))) (v x) :
    g v (AxK.rot z x) = AxK.rotM z * g v x * (AxK.rotM z)ᵀ

/-- Weight regularity and symmetries. -/
structure Weight (w : ℝ) (h : Hall K) (b : Spacing K) (a : Sig) : Prop where
  width : UniformZ w a
  time {t} (ht : IntK (b.inherited * t / (2 * K.pi))) (x) : a (AxK.shiftT t x) = a x
  axial {z} (hz : IntK (h.mz * z / (2 * K.pi))) (x) : a (AxK.rot z x) = a x

variable {w w' : ℝ} {h : Hall K} {b : Spacing K} {r r' : K}
  {f g : K → Cloth K} {V : Cloth K}

theorem Gross.layers (hf : Gross w h b V r f) : Layers w h b f :=
  ⟨hf.width, hf.symm, hf.time, hf.axial⟩

theorem Layers.gross (hf : Layers w h b f)
    (hr : ∀ v x, r ≤ Hall.radius x → f v x = V x) : Gross w h b V r f :=
  ⟨hf.width, hf.symm, hr, hf.time, hf.axial⟩

theorem Layers.weaken (hf : Layers w h b f) (l : w ≤ w') : Layers w' h b f :=
  { hf with width := hf.width.mono' l }

theorem Gross.weaken (hf : Gross w h b V r f) (l : w ≤ w') (q : r ≤ r') :
    Gross w' h b V r' f :=
  (hf.layers.weaken l).gross fun v x a => hf.fake v x (q.trans a)

variable {a c : Sig}

theorem Weight.weaken (ha : Weight w h b a) (l : w ≤ w') : Weight w' h b a :=
  { ha with width := ha.width.mono' l }

theorem Weight.mul (ha : Weight w h b a) (hc : Weight w h b c) :
    Weight w h b (fun x => a x * c x) :=
  ⟨ha.width.ksmul hc.width, fun e x => congrArg₂ _ (ha.time e x) (hc.time e x),
   fun e x => congrArg₂ _ (ha.axial e x) (hc.axial e x)⟩

theorem Layers.insert (hf : Layers w h b f) (ha : Weight w h b a) (hg : Layers w h b g) :
    Layers w h b (fun v => inset a (f v) (g v)) where
  width := hf.width.add' (ha.width.pre_snd.ksmul (hg.width.sub' hf.width))
  symm v x := (hf.symm v x).add (((hg.symm v x).sub (hf.symm v x)).smul _)
  time e v x := by simp only [inset, ha.time e.fast, hf.time e, hg.time e]
  axial e v x := by
    simp only [inset, ha.axial e, hf.axial e, hg.axial e, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]

theorem Gross.insert (hf : Gross w h b V r f) (ha : Weight w h b a) (hg : Gross w h b V r g) :
    Gross w h b V r (fun v => inset a (f v) (g v)) :=
  (hf.layers.insert ha hg.layers).gross fun v x k => by
    simp [inset, hf.fake v x k, hg.fake v x k]

end

/-!
## Quiet guard

The annual eye for blending. Here without the smaller collar for
inserting the sleeve.

-/

section
open ZoomCalc

open Stitch

open scoped Matrix

variable [Zoom]
local notation "τ" => K.smoothTransition
local notation "Sig" => K4 → K

structure Eye (h : Hall K) (w d : ℝ) (X : K) : Prop where
  regular : h.ann.Regular w
  large : 10 ≤ X
  nonneg : 0 ≤ d
  cost : Price (-d) X
  gap : 1e6 * (X ^ 10)⁻¹ ≤ h.ann.a * h.ann.quiet / 3

namespace Eye
variable {h : Hall K} {w d : ℝ} {X : K} {x : K4} (e : Eye h w d X)

include e

lemma pos : 0 < X := by linarith [e.large]

lemma ap : 0 < (X ^ 10)⁻¹ := inv_pos.mpr (pow_pos e.pos _)

theorem broad : 1e6 * (X ^ 10)⁻¹ ≤ h.ann.a * h.ann.wide / 2 := by
  refine e.gap.trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ e.regular.a.pos.le
  linarith [e.regular.near_small, e.regular.quiet_small, e.regular.quiet.pos]

theorem ramp [RepairTheory] (b) {u v : K} {r : ℝ}
    (hu : |u| ≤ 1e6 * (X ^ 10)⁻¹) (hv : |u + v| ≤ 1e6 * (X ^ 10)⁻¹)
    (hr : 0 ≤ r) (p : Price (-r) v⁻¹) :
    Weight (2 * w + r) h b (Stitch.ramp τ h.level u v) where
  width := RepairTheory.ramp e.regular (hu.trans e.broad) (hv.trans e.broad) hr p
  time _ x := by
    simp only [Stitch.ramp, Hall.level, T.Glide.Ann.level, T.Glide.Ann.x, e.regular.pitch_time]
  axial _ x := by
    simp only [Stitch.ramp, Hall.level, T.Glide.Ann.level, T.Glide.Ann.x, e.regular.pitch_rot]

lemma count {k : K} {n : ℕ} (p : Price 0 k⁻¹) :
    Price (-(d * n)) ((k * (X ^ n)⁻¹)⁻¹) := by
  rw [mul_inv, inv_inv]
  exact (p.mul (e.cost.pow n)).mono (by rw [zero_add, mul_neg, mul_comm])

theorem quiet_weight [RepairTheory] (b) : Weight (2 * w + d * 10) h b (quiet τ h.level X) := by
  have := e.ap
  refine e.ramp b (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) (by linarith [e.nonneg]) ?_
  rw [inv_neg]
  simpa using (e.count (n := 10) (k := 10000) (by
    apply Price.one.of_abs_le
    norm_num)).neg

theorem quiet_on (l : h.level x ≤ 10000 * (X ^ 10)⁻¹) : quiet τ h.level X x = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [le_div_iff_of_neg (by linarith [e.ap])]
  linarith

theorem quiet_off (l : 20000 * (X ^ 10)⁻¹ ≤ h.level x) : quiet τ h.level X x = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  rw [div_le_iff_of_neg (by linarith [e.ap])]
  linarith

theorem near [RepairTheory] (V) : Near h X (fun _ => repairK h.ann V) :=
  fun _ x hx => RepairTheory.central e.regular V x
    (hx.trans ((show 10000 * (X ^ 10)⁻¹ ≤ 1e6 * (X ^ 10)⁻¹ by linarith [e.ap]).trans e.gap))

end Eye

end

/-!
## Outer rim guard
-/

section
open ZoomCalc

open scoped Matrix

variable [Zoom]
local notation "τ" => K.smoothTransition
local notation "Sig" => K4 → K

open Stitch Patchwork

lemma radius (x : K4) : Hall.radius x = AxK.srad x := by
  simp only [Hall.radius, Hall.length, dotProduct, Fin.sum_univ_three,
    Hall.spatialPart, AxK.srad]
  rfl

namespace Eye
variable {h : Hall K} {w d : ℝ} {X : K} {x : K4} (e : Eye h w d X)

include e

theorem rim_on (r : 5 - X⁻¹ ≤ AxK.srad x) : rim τ AxK.srad X x = 1 := by
  apply K.smoothTransition.one_of_one_le
  have p := mul_le_mul_of_nonneg_left r e.pos.le
  rw [mul_sub, mul_inv_cancel₀ e.pos.ne'] at p
  linarith

theorem rim_off (r : AxK.srad x ≤ 5 - 2 * X⁻¹) : rim τ AxK.srad X x = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  have p := mul_le_mul_of_nonneg_left r e.pos.le
  rw [mul_sub, mul_left_comm X, mul_inv_cancel₀ e.pos.ne'] at p
  linarith

lemma burden : 4 ≤ 5 - X⁻¹ := by
  have l : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [e.large])
  linarith

variable [AxK.Theory] [ElemTheory]

theorem rim_weight (b) : Weight d h b (rim τ AxK.srad X) where
  time _ x := by rw [rim, rim, AxK.srad_shiftT]
  axial _ x := by rw [rim, rim, AxK.srad_rot]
  width := by
    let f := fun z => 2 + X * (AxK.srad z - 5)
    have s : Lifts AxK.srad := ⟨_, AxK.model_srad⟩
    constructor
    · exact ((LiftsOn.const _).add ((LiftsOn.const _).mul
        (s.sub (.const _)))).smoothTransition
    intro x
    have dlt {y} (hy : y ∈ disc d x) : High 0 (f y - f x) := by
      obtain ⟨q, l, p⟩ := hy
      unfold f
      rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right]
      exact (e.cost.mul (AxK.price_srad_sub p)).high (by linarith)
    by_cases a : 1 ≤ AxK.srad x
    · have bnd : Low 0 (AxK.srad x) := ExactPrice.one.low.of_abs_le
        (by rw [abs_one]; exact a.trans (le_abs_self _))
      refine (hol_smoothTransition (f x)).comp (f := f) ?_ (fun _ hy => dlt hy)
      exact (Hol.const _).add ((Hol.const _).mul
        ((AxK.hol_srad (bnd.mono e.nonneg)).sub (.const _)))
    have z : f x ≤ 0 := by
      have s : AxK.srad x - 5 ≤ -4 := by push Not at a; linarith
      unfold f
      linarith [mul_le_mul_of_nonneg_left s e.pos.le, e.large]
    exact (Hol.const 0).congr fun _ hy => (mask_zero z (dlt hy)).symm

/-- Put a fixed exterior on any layered field. -/
theorem restore {W : ℝ} {b} {f : K → Cloth K} {V : Cloth K}
    (l : d ≤ W) (hf : Layers W h b f) (hv : Layers W h b (fun _ => V)) :
    Gross W h b V (5 - X⁻¹) (fun v => inset (rim τ AxK.srad X) (f v) V) :=
  (hf.insert ((e.rim_weight b).weaken l) hv).gross fun _ x r =>
    inset_one (e.rim_on (by rwa [← radius]))

end Eye

end

/-!
## Sleeve blending
-/

section
namespace Eye
open ZoomCalc

open scoped Matrix

variable [Zoom]
local notation "τ" => K.smoothTransition
local notation "Sig" => K4 → K

open Stitch Patchwork

variable [Request] [Design] {h : Hall K} {w d : ℝ} {X : K} {x : K4}
   (e : Eye h w d X)

local notation "wt" => hem τ h.level X
local notation "lo" => 5e-8 * Hall.collar X
local notation "hi" => 600 * (X ^ 10)⁻¹
local notation "c2" => (c 63 * 2 : ℕ)

lemma coll_def : Hall.collar X = (X ^ (c2))⁻¹ := by
  rw [Hall.collar, pow_mul, inv_pow]

include e

lemma coll_pos : 0 < Hall.collar X := by
  rw [coll_def]
  exact inv_pos.mpr (pow_pos e.pos _)

theorem hem_on (l : 1e-7 * Hall.collar X ≤ h.level x) (r : h.level x ≤ 500 * (X ^ 10)⁻¹) :
    wt x = 1 := by
  unfold hem Stitch.ramp
  apply Eq.trans _ (mul_one 1)
  exact congrArg₂ (· * ·)
    (K.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith [e.coll_pos])]; linarith))
    (K.smoothTransition.one_of_one_le (by rw [le_div_iff_of_neg (by linarith [e.ap])]; linarith))

theorem hem_band (m : wt x ≠ 0) : lo ≤ h.level x ∧ h.level x ≤ hi := by
  unfold hem Stitch.ramp at m
  obtain ⟨L, R⟩ := mul_ne_zero_iff.mp m
  constructor
  · by_contra! l
    exact L (K.smoothTransition.zero_of_nonpos
      (by rw [div_le_iff₀ (by linarith [e.coll_pos])]; linarith))
  · by_contra! r
    exact R (K.smoothTransition.zero_of_nonpos
      (by rw [div_le_iff_of_neg (by linarith [e.ap])]; linarith))

theorem hem_far (r : 4 ≤ Hall.radius x) : wt x = 0 := by
  by_contra m
  obtain ⟨l, u⟩ := e.hem_band m
  have g : |h.level x| ≤ h.ann.a * (h.ann.quiet / 3) := by
    rw [abs_of_pos (by linarith [e.coll_pos]), ← mul_div_assoc]
    exact u.trans ((show hi ≤ 1e6 * (X ^ 10)⁻¹ by linarith [e.ap]).trans e.gap)
  apply outside e.regular.toRegular r
  exact (pitch_gap e.regular g).trans_lt (by linarith [e.regular.quiet.pos])

theorem hem_weight [RepairTheory] (b) (n : 10 ≤ (c2)) :
    Weight (2 * w + d * (c2)) h b (wt) := by
  have cp := e.coll_pos
  have cle : Hall.collar X ≤ (X ^ 10)⁻¹ := by
    rw [coll_def, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos e.pos _) (pow_le_pow_right₀ (by linarith [e.large]) n)
  have ap := e.ap
  have pos : 0 ≤ d * (c2) := mul_nonneg e.nonneg (by positivity)
  refine (e.ramp b (u := lo) (v := lo) (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) pos ?_).mul
    (e.ramp b (u := hi) (v := -(100 * (X ^ 10)⁻¹))
    (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) pos ?_)
  · rw [coll_def]
    apply e.count
    rw [show (5e-8 : K)⁻¹ = 20000000 by norm_num]
    exact Price.ofNat _
  · rw [inv_neg]
    refine (e.count (k := 100) (n := 10) (Price.one.of_abs_le (by norm_num))).neg.mono ?_
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast n) e.nonneg)

theorem hem_gross [RepairTheory] {W : ℝ} {b} {f g : K → Cloth K} {V : Cloth K} {r : K}
    (n : 10 ≤ (c2)) (cheap : 2 * w + d * (c2) ≤ W) (hr : 4 ≤ r)
    (hf : Gross W h b V r f) (hg : Layers W h b g) :
    Gross W h b V r (fun v => inset (wt) (f v) (g v)) :=
  (hf.layers.insert ((e.hem_weight b n).weaken cheap) hg).gross fun v x k =>
    (inset_zero (e.hem_far (hr.trans k))).trans (hf.fake v x k)

end Eye
end

/-!
## Nomination by patching
-/

section
open ZoomCalc

open scoped Matrix

variable [Zoom]
local notation "τ" => K.smoothTransition
local notation "Sig" => K4 → K

namespace Stitch
variable {u l : Sig} {x : K4}

theorem shade_on (h : 0.8 ≤ u x) : shade τ u x = 1 :=
  K.smoothTransition.one_of_one_le (by linarith)

theorem shade_off (h : u x ≤ 0.2) : shade τ u x = 0 :=
  K.smoothTransition.zero_of_nonpos (by linarith)

theorem shade_price : Price 0 (shade τ u x) := Price.smoothTransition _

end Stitch

open Stitch

theorem Weight.shaded [ArcTheory] [ElemTheory] {w d : ℝ} (hd : 0 ≤ d) {u : Sig} {h : Hall K} {b}
    (hu : Weight w h b u) (p : ∀ x, Price (-d) (u x)) :
    Weight (w + d) h b (shade τ u) where
  time e x := by simp only [shade, hu.time e]
  axial e x := by simp only [shade, hu.axial e]
  width := by
    have hf := hu.width
    constructor
    · exact (((LiftsOn.const _).mul hf.lifts).sub (.const _)).smoothTransition
    intro x a ha m
    have le : w ≤ w + d := by linarith
    have D := disc_anti (x := x) le
    refine (((Arc.const _).mul ((hf.hol x) ha (fun _ ht => D (m ht)))).sub (.const _)).smoothTransition ?_
    intro t ht
    have q : Price (w + d) (a t - a 0) := by
      have H := m ht
      rw [← disc_eq (m zero_mem_delta)] at H
      exact High.price H
    rw [sub_sub_sub_cancel_right, ← mul_sub]
    exact ((Price.ofNat 2).mul ((hf.hol x).price_sub_disc (fun _ _ => p _) (D (m ht))
      (D (m zero_mem_delta)) q)).mono (by linarith)

/-- K nomination with a quiet width set by `X` (previous slot's X
if nominating on ingress). -/
def nominateK (h : Hall K) (X : K) (V : Cloth K) :=
  nominate τ h.lane h.level X (repairK h.ann V)

namespace Eye

variable {h : Hall K} {w d : ℝ} {X : K} (e : Eye h w d X) {u l : Sig} {V : Cloth K}

include e

theorem nominate_gross [RepairTheory] {W : ℝ} {b} {r}
    {F S D : K → Cloth K}
    (cheap : 2 * w + d * 10 ≤ W)
    (Q : Gross W h b V r (fun _ => repairK h.ann V))
    (f : Gross W h b V r F)
    (main : h.lane = .main →
      Gross W h b V r S ∧ Gross W h b V r D ∧
      Weight W h b (shade τ u) ∧ Weight W h b (shade τ l)) :
    Gross W h b V r (fun v => nominateK h X V (F v) (S v) (D v) u l) := by
  exact Gross.insert (f := fun v => panel τ h.lane (F v) (S v) (D v) u l) (by
    by_cases t : h.lane = .main
    · simp only [panel, ite_eq_left t]
      obtain ⟨s, d, U, L⟩ := main t
      exact (f.insert L d).insert U s
    · simpa only [panel, ite_eq_right t]) ((e.quiet_weight b).weaken cheap) Q

variable {f s m : Cloth K} {x : K4}

theorem nominate_near [RepairTheory] (hx : |h.level x| ≤ 10000 * (X ^ 10)⁻¹) :
    nominateK h X V f s m u l x = h.ann.gCart x :=
  (inset_one (e.quiet_on ((le_abs_self _).trans hx))).trans (e.near V 0 x hx)

theorem upper (t : h.lane = .main) (hx : 20000 * (X ^ 10)⁻¹ ≤ h.level x)
    (a : 0.8 ≤ u x) : nominateK h X V f s m u l x = s x := by
  rw [nominateK, nominate, inset_zero (e.quiet_off hx), panel, ite_eq_left t, inset_one (shade_on a)]

theorem lower (t : h.lane = .main) (hx : 20000 * (X ^ 10)⁻¹ ≤ h.level x)
    (a : u x ≤ 0.2) (b : 0.8 ≤ l x) : nominateK h X V f s m u l x = m x := by
  rw [nominateK, nominate, inset_zero (e.quiet_off hx), panel, ite_eq_left t,
    inset_zero (shade_off a), inset_one (shade_on b)]

theorem nominate_price {p : ℝ}
    (Q : h.level x ≤ 20000 * (X ^ 10)⁻¹ → Price p (repairK h.ann V x - f x))
    (S : h.lane = .main → 0.2 < u x → Price p (s x - f x))
    (M : h.lane = .main → 0.2 < l x → Price p (m x - f x)) :
    Price p (nominateK h X V f s m u l x - f x) := by
  unfold nominateK nominate
  apply inset_price (Price.smoothTransition _)
  · have p0 : Price p (f x - f x) := by rw [sub_self]; exact Price.zero
    unfold panel
    split
    · rename_i t
      refine inset_price shade_price (inset_price shade_price p0 ?_) ?_
      · exact fun n => M t (lt_of_not_ge fun h => n (shade_off h))
      · exact fun n => S t (lt_of_not_ge fun h => n (shade_off h))
    · exact p0
  · exact fun n => Q (lt_of_not_ge fun h => n (e.quiet_off h)).le

end Eye

end

/-!
## Stitching representatives
-/

section
namespace Stitch
open ZoomCalc

open Ultra

open scoped Matrix

variable [Zoom]
local notation "τ" => K.smoothTransition
local notation "Sig" => K4 → K

local notation "T" => Real.smoothTransition
local notation "RawSig" => (V 4 → ℝ)
variable {u l a : Sig} {U L A : Hy RawSig} {f g s m : Cloth K}
  {F G S M : Hy (Cloth ℝ)} {X : K} {R : Hy ℝ}

theorem inset_models (h : Models a A) (hf : Models f F) (hg : Models g G) :
    Models (inset a f g) (inset A F G) :=
  fun _ hx _ hy => (hf hx hy).add ((h hx hy).smul ((hg hx hy).sub (hf hx hy)))

theorem shade_models (h : Models u U) : Models (shade τ u) (shade T U) :=
  fun _ hx _ hy => (((Reads.ofNat 2).mul (h hx hy)).sub
    ((Reads.ofNat 2).inv (by norm_num))).smoothTransition

theorem rim_models [AxK.Theory] (r : Reads X R) :
    Models (rim τ AxK.srad X) (rim T Ax.srad R) :=
  fun _ hx _ hy => ((Reads.ofNat 2).add (r.mul
    ((AxK.model_srad hx hy).sub (Reads.ofNat 5)))).smoothTransition

theorem ramp_models (h : Models a A) {b d : K} {B D : Hy ℝ}
    (rb : Reads b B) (rd : Reads d D) (hd : d ≠ 0) :
    Models (ramp τ a b d) (ramp T A B D) :=
  fun _ hx _ hy => (((h hx hy).sub rb).div rd hd).smoothTransition

theorem quiet_models (h : Models a A) (r : Reads X R) (p : 0 < X) :
    Models (quiet τ a X) (quiet T A R) :=
  have d := (r.pow 10).inv (pow_ne_zero _ p.ne')
  ramp_models h ((Reads.ofNat _).mul d) (((Reads.ofNat _).mul d).neg)
    (neg_ne_zero.mpr (by positivity))

theorem nominate_models {i : Stage.Lane} {j : Hy Stage.Lane}
    (h : Models a A) (r : Reads X R) (p : 0 < X) (e : Ev (j = i))
    (hg : Models g G) (hf : Models f F)
    (d : i = .main → Models s S ∧ Models m M ∧ Models u U ∧ Models l L) :
    Models (nominate τ i a X g f s m u l) (nominate T j A R G F S M U L) := by
  have nom : Models (nominate τ i a X g f s m u l) (nominate T i A R G F S M U L) := by
    refine inset_models (quiet_models h r p) ?_ hg
    by_cases t : i = .main
    · simp only [panel, ite_eq_left t]
      obtain ⟨hs, hm, hu, hl⟩ := d t
      exact inset_models (shade_models hu) (inset_models (shade_models hl) hf hm) hs
    · simpa only [panel, ite_eq_right t]
  intro x hx y hy
  exact (nom hx hy).congr (e.mono fun t => by rw [← t])

theorem hem_models [Request] [Design] (h : Models a A) (r : Reads X R) (p : 0 < X) :
    Models (hem τ a X) (hem T A R) := by
  have s : Reads (5e-8 : K) (fun [_] => 5e-8) := by
    convert Reads.real 5e-8 using 1
    rw [show (5e-8 : ℝ) = 1 / 20000000 by norm_num, map_div₀, map_one, map_ofNat]
    norm_num
  have b : Reads (5e-8 * Hall.collar X) (5e-8 * Hall.collar R) :=
    s.mul (((r.pow _).inv (pow_ne_zero _ p.ne')).pow 2)
  have d := (r.pow 10).inv (pow_ne_zero _ p.ne')
  intro x hx y hy
  exact (ramp_models h b b (by unfold Hall.collar; positivity) hx hy).mul
    (ramp_models h ((Reads.ofNat 600).mul d) (((Reads.ofNat 100).mul d).neg)
      (neg_ne_zero.mpr (by positivity)) hx hy)

end Stitch
end

/-!
## The decoder

Both archives use a rough read (cap mode), then a final uncapped
render. A bed can be recovered from arbitrary checkpoint data by
stitching a sleeve into a field decoded in rough mode, before the
final render. Similarly a nomination can be recovered with exact
mask patches.

-/

section
open ZoomCalc

open Ultra Stitch Loom
open scoped Matrix
local notation "τ" => K.smoothTransition
local notation "T" => Real.smoothTransition

variable [Request] [Design] [Forecast]

def loom {R : Type} (y : Almanac R) (h : Hall R) : Loom R :=
  ⟨y.X, y.time.inherited, h.mz⟩

structure Decoder where
  year : Almanac ℝ
  hall : Hall ℝ
  venue : Cloth ℝ

namespace Decoder
variable (d : Decoder)

def handle := loom d.year d.hall

def rough (f : Cloth ℝ) : Cloth ℝ :=
  inset (rim T Ax.srad d.year.X)
    (d.handle.weave (c 80) true f) d.venue

def mask := d.handle.veil (c 80)

def render := d.handle.weave (c 99) false

def restore (q : Mail) (sun base : Cloth ℝ) : Cloth ℝ :=
  d.render (nominate T d.hall.lane d.hall.level d.year.oldX
    (repair d.hall.ann d.venue) (d.rough q.base)
    sun base (d.mask q.upper) (d.mask q.lower))

def unfoldCot (q : Mail) (sleeve : Cloth ℝ) : Cloth ℝ :=
  d.render (inset (hem T d.hall.level d.year.X) (d.rough q.cot) sleeve)

variable [Zoom]

/-- Decoder parameters for codec passage. -/
structure Link (y : Slip) (h : Hall K) (V : Cloth K) (D : Hy Decoder) : Prop where
  inner : (loom y.toAlmanac h).Link D.handle y.x
  old : Reads y.oldX D.year.oldX
  old_pos : 0 < y.oldX
  slow : y.time.slow = 0
  main : h.lane = .main → h.mz = 1
  lane : Ev (D.hall.lane = h.lane)
  level : Models h.level D.hall.level
  venue : Models V D.venue
  quiet : Models (repairK h.ann V) (repair D.hall.ann D.venue)

end Decoder

variable [Zoom]

variable {w : ℝ} {y : Slip} {h : Hall K} {V : Cloth K} {D : Hy Decoder}

theorem layers_thread (s : y.time.slow = 0) {g : K → Cloth K}
    (t : Layers w h y.time g) (v) : Thread (loom y.toAlmanac h) w (g v) where
  width := t.width.fix_fst v
  symm := t.symm v
  axial _ e := t.axial e v
  time _ e x := by
    simpa only [add_zero] using t.time (s := 0) ⟨e, by simp [s]⟩ v x

theorem thread_layers {g : Cloth K}
    (t : Thread (loom y.toAlmanac h) w g) : Layers w h y.time (fun _ => g) where
  width := t.width.pre_snd
  symm _ := t.symm
  axial e _ := t.axial _ e
  time e _ := t.time _ e.fast

variable [AxK.Theory]

omit [Request] [Design] [Forecast] in
theorem mask_weight {b : Spacing K} {u} (m : Mask b.inherited w u) (s : h.mz = 1) :
    Weight w h b u where
  width := m.width
  time := m.time
  axial hz x := by rw [← AxK.rotM_mulVec, rot_trivial s hz, Matrix.one_mulVec]

namespace Decoder.Link
variable [FilterTheory]
variable (k : Link y h V D) {q : Hy Mail}

include k

theorem restore_mount (l : w < y.x * c 99)
    {f s m g : Cloth K} {u d} {S M : Hy (Cloth ℝ)}
    (base : Models f (D.rough q.base))
    (main : h.lane = .main → Models s S ∧ Models m M ∧
      Models u (D.mask q.upper) ∧ Models d (D.mask q.lower))
    (eqn : g = nominateK h y.oldX V f s m u d)
    (t : Layers w h y.time (fun _ => g)) :
    Mounted g (D.restore q S M) D.year.time.inherited := by
  apply k.inner.mount l (layers_thread k.slow t 0)
  exact eqn.symm ▸ nominate_models k.level k.old k.old_pos k.lane k.quiet base main

theorem cot_mount (l : w < y.x * c 99)
    {f g a : Cloth K} {A : Hy (Cloth ℝ)}
    (base : Models f (D.rough q.cot)) (sleeve : Models a A)
    (eqn : g = inset (hem τ h.level y.X) f a)
    (t : Layers w h y.time (fun _ => g)) :
    Mounted g (D.unfoldCot q A) D.year.time.inherited := by
  apply k.inner.mount l (layers_thread k.slow t 0)
  exact eqn.symm ▸ inset_models (hem_models k.level k.inner.scale k.inner.Xpos) base sleeve

theorem rough_models {b : ℝ} (e : Eye h b y.x y.X)
    (l : w < y.x * c 80)
    {g : Cloth K} {G : Hy (Cloth ℝ)} (m : Models g G)
    (p : ∀ x, Price 0 (g x))
    (t : Gross w h y.time V (5 - 2 * y.X⁻¹) (fun _ => g)) : Models g (D.rough G) := by
  have G' := (k.inner.weave_consistent (b := true) l
    (layers_thread k.slow t.layers 0) m (fun _ => p)).1
  apply (inset_models (rim_models k.inner.scale) G' k.venue).congr
  intro x _
  show inset (rim τ AxK.srad y.X) g V x = g x
  rcases le_total (AxK.srad x) (5 - 2 * y.X⁻¹) with le|ge
  · exact inset_zero (e.rim_off le)
  · exact inset_eq (t.fake 0 x (by rwa [radius]))

theorem recover_rough [TransferTheory] [ElemTheory] {b} (e : Eye h b y.x y.X)
    (l : y.x * c 80 ≤ w) (l' : y.x ≤ w)
    (t : Layers w h y.time (fun _ => V))
    (G : Hy (Cloth ℝ)) :
    ∃ g : Cloth K, Gross w h y.time V (5 - y.X⁻¹) (fun _ => g) ∧ Models g (D.rough G) := by
  obtain ⟨f, a, m, _⟩ := k.inner.recover (c 80) G
  exact ⟨_, e.restore l' ((thread_layers (y := y) (h := h) a).weaken l) t,
    inset_models (rim_models k.inner.scale) m k.venue⟩

end Decoder.Link

end

/-!
## Transfer of drift tests

The raw window forces point and vector entries to be readable at
a year. Conversely, for testing the zoomed fields, one time
translation gets us strictly inside the window, unless out beyond
the region needing tests (exterior). Test vectors need not be
strictly interior, since we have complete freedom to choose their
representatives.

-/

section
open ZoomCalc

open Ultra Orbit
open scoped Matrix.Norms.Elementwise

variable [Zoom]

private lemma read_abs {b : K} {z x : Hy ℝ} (r : Reads b z) (h : Ev (|x| ≤ z)) :
    ∃ a : K, Reads a x ∧ |a| ≤ b := by
  obtain ⟨a, p⟩ := read_between r.neg r (h.mono fun k => (abs_le.mp k).1)
    (h.mono fun k => (abs_le.mp k).2)
  exact ⟨a, p, p.abs.le r h⟩

private lemma read_vec {n : ℕ} {h : Hy (Fin n → V 4)} (p : Ev (∀ j i, |h j i| ≤ 1)) :
    ∃ z : Fin n → K4, Reads z h ∧ ∀ j i, |z j i| ≤ 1 := by
  choose z e l using fun (j : Fin n) (i : Fin 4) => read_abs Reads.one ((p.all j).all i)
  exact ⟨z, e, l⟩

private lemma find_vec {n : ℕ} {z : Fin n → K4} (l : ∀ j i, |z j i| ≤ 1) :
    ∃ h : Hy (Fin n → V 4), Reads z h ∧ Ev (∀ j i, |h j i| ≤ 1) := by
  refine ⟨fun j i => max (-1) (min (rep (z j i)) 1), ?_,
    .of_forall (fun j i => abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩)⟩
  intro j i
  have e := Reads.one.neg.max ((Reads.rep (z j i)).min Reads.one)
  obtain ⟨a, b⟩ := abs_le.mp (l j i)
  rwa [min_eq_left b, max_eq_right a] at e

variable [Request] [Design] [Forecast]

structure Pane (f : K) (Y : Hy (Almanac ℝ)) : Prop where
  pos : 0 < f
  freq : Reads f Y.time.inherited

namespace Pane
variable {f : K} {Y : Hy (Almanac ℝ)} (k : Pane f Y)

include k

lemma cap : Reads (10 + 2 * K.pi / f) (10 + 2 * Real.pi / Y.time.inherited) :=
  (Reads.ofNat _).add (readsT.div k.freq k.pos.ne')

lemma read {x : Hy (V 4)} (w : Ev (window Y x)) : ∃ z : K4, Reads z x := by
  choose z e _ using fun (i : Fin 4) => read_abs k.cap (w.all i)
  exact ⟨z, e⟩

lemma shift [AxK.Theory] {z : K4} (r : Hall.radius z ≤ 7) :
    ∃ t, IntK (f * t / (2 * K.pi)) ∧ Ev (window Y (rep (AxK.shiftT t z))) := by
  let p := 2 * K.pi / f
  have hp : 0 < p := div_pos (mul_pos (by norm_num) K.pi_pos) k.pos
  obtain ⟨n, e, l, g⟩ := IntK.exists_floor (z 0 / p)
  let t := -(n * p)
  have it : IntK (f * t / (2 * K.pi)) := by
    rw [show f * t / (2 * K.pi) = -n by unfold t p; field_simp [k.pos.ne', K.pi_ne_zero]]
    exact e.neg
  refine ⟨t, it, Filter.eventually_all.mpr fun i => ?_⟩
  have b : |AxK.shiftT t z i| < 10 + p := by
    cases i using Fin.cases with
    | zero =>
      change |z 0 + -(n * p)| < _
      rw [le_div_iff₀ hp] at l
      rw [div_lt_iff₀ hp] at g
      rw [abs_lt]; constructor <;> linarith
    | succ i =>
      rw [radius] at r
      suffices |z i.succ| ≤ AxK.srad z by
        fin_cases i <;> exact this.trans_lt (by linarith)
      apply le_of_sq_le_sq _ (AxK.srad_nonneg z)
      rw [sq_abs, AxK.srad_sq]
      fin_cases i
      · change z 1 ^2 ≤ _
        nlinarith
      · change z 2 ^2 ≤ _
        nlinarith
      · change z 3 ^2 ≤ _
        nlinarith
  exact ((((Reads.rep _).apply i).abs.ev_lt k.cap b).mono fun h => h.le)

open Filter

variable [TransferTheory]
  {v g : Cloth K} {V G : Hy (Cloth ℝ)}
  (mv : Models v V) (tv : TameZ V (Set.univ : Set K4)) (mg : Mounted g G Y.time.inherited)
  {ε : K} {a : Hy ℝ} (e : Reads ε a)

include mv tv mg

omit k in
private lemma jet {n : ℕ} {x : K4} {y : Hy ((Fin 4 → ℝ))} (r : Reads x y)
    {h : Fin n → K4} {d : Hy (Fin n → (Fin 4 → ℝ))} (s : Reads h d) :
    Reads (iterZ n (fun z => g z - v z) x h)
      (iteratedFDeriv ℝ n (fun z => G z - V z) y d) :=
  ModelsOn.reads_iterZ (fun _ hz _ ht => (mg.models hz ht).sub (mv hz ht))
    (mg.tame.sub tv) NearZ.univ r s

include e

/-- Egress: raw test from zoomed drift with margin. -/
theorem tinyDrift {δ : K} (l : δ < ε) (hd : Leaf v g δ) : Ev (TinyDrift Y V G a) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun w => eventually_all.mpr fun n =>
    ev_forall.mpr fun hs => ev_imp.mpr fun p =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨x, r⟩ := k.read w
  obtain ⟨z, s, b⟩ := read_vec p
  exact ((((jet mv tv mg r s).entry i j).abs.ev_lt e
    ((hd _ (by omega) x z b i j).trans_lt l)).mono fun t => t.le)

/-- Ingress: drift from raw test. -/
theorem drift [AxK.Theory] (hd : Ev (TinyDrift Y V G a)) (p : 0 ≤ ε)
    (r : RepeatsK f g) (rv : RepeatsK f v)
    (ext : ∀ x, 6 ≤ Hall.radius x → g x = v x) : Drift v (fun _ => g) ε := by
  apply Leaf.drift
  intro n hn x h l i j
  by_cases b : Hall.radius x ≤ 7
  · obtain ⟨t, ht, w⟩ := k.shift b
    have eq := iterZ_change (P := AxK.shiftT t) (v := h) (w := h)
      (by intros; rw [AxK.shiftT_eq_add_smul, AxK.shiftT_eq_add_smul, add_right_comm])
      (fun z => g z - v z) x
    simp only [r t ht, rv t ht] at eq
    rw [eq]
    obtain ⟨d, s, g⟩ := find_vec l
    apply (((jet mv tv mg (Reads.rep _) s).entry i j).abs.le e)
    exact ((hd.and w).and g).mono fun a =>
      a.1.1 _ a.1.2 ⟨n, by omega⟩ d a.2 i j
  · have eq : (fun z => g z - v z) =ᶠ[nhdsZ x] (fun _ => 0) := by
      refine eventually_nhdsZ_iff.mpr ⟨1, fun z hz => sub_eq_zero.mpr (ext z ?_)⟩
      have l := ((AxK.price_srad_sub hz).high zero_lt_one).abs_lt ExactPrice.one.low
      rw [abs_one, abs_lt] at l
      rw [radius] at b ⊢
      linarith
    simpa only [iterZ_congr eq, iterZ_const_zero, Matrix.zero_apply, abs_zero] using p

end Pane

end

/-!
## Checkpoint test for field comparisons
-/

open ZoomCalc

open Ultra Orbit

variable [Zoom] [Request] [Design] [Forecast]

structure Trial (y : Slip) (Y : Hy (Almanac ℝ)) : Prop extends Pane y.time.inherited Y where
  scale : Reads y.X Y.X
  page : Ev (Y.page = y.page)
  Xpos : 0 < y.X
  price : ExactPrice (-y.x) y.X

namespace Trial
variable {y : Slip} {Y : Hy (Almanac ℝ)} (t : Trial y Y)

include t

lemma read_pow (n : Menu → ℕ) :
    Reads (y.X ^ (n y.page))⁻¹ (Y.X ^ (n Y.page))⁻¹ :=
  ((t.scale.pow _).inv (pow_ne_zero _ t.Xpos.ne')).congr
    (t.page.mono fun h => by rw [← h])

lemma price_pow (n : ℕ) : ExactPrice (y.x * n) (y.X ^ n)⁻¹ := by
  convert (t.price.pow n).inv using 1
  ring

lemma mark : Reads (200000 * (y.X ^ 10)⁻¹) (200000 * (Y.X ^ 10)⁻¹) :=
  (Reads.ofNat _).mul (t.read_pow (fun _ => 10))

variable {g f : Cloth K} {G F : Hy (Cloth ℝ)} {l : K4 → K} {L : Hy ((Fin 4 → ℝ) → ℝ)}
  (mg : Models g G) (mf : Models f F) (ml : Models l L) {n : Menu → ℕ}

include mg mf ml

theorem testGap {p : ℝ} (hp : y.x * n y.page < p)
    (h : ∀ x, l x ≤ 200000 * (y.X ^ 10)⁻¹ → Price p (g x - f x)) :
    Ev (TestGap Y n L G F) := by
  refine ev_forall.mpr fun a => ev_imp.mpr fun w => ev_imp.mpr fun z =>
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  obtain ⟨x, r⟩ := t.read w
  have u := Set.mem_univ x
  have e := (h x ((ml u r).le t.mark z)).high hp
  have d := (e.entry i j).abs_lt (t.price_pow (n y.page)).low
  rw [abs_of_pos (inv_pos.mpr (pow_pos t.Xpos _))] at d
  exact ((((mg u r).sub (mf u r)).entry i j).abs.ev_lt (t.read_pow n) d).mono fun k => k.le

theorem compare [AxK.Theory] (rg : RepeatsK y.time.inherited g)
    (rf : RepeatsK y.time.inherited f) (invariant : ∀ s x, l (AxK.shiftT s x) = l x)
    (ext : ∀ x, 6 ≤ Hall.radius x → g x = f x)
    (test : Ev (TestGap Y n L G F))
    (x) (hx : l x < 200000 * (y.X ^ 10)⁻¹) :
    Price (y.x * n y.page) (g x - f x) := by
  by_cases b : 6 ≤ Hall.radius x
  · rw [ext x b, sub_self]
    exact Price.zero
  obtain ⟨s, is, w⟩ := t.shift (z := x) (by push Not at b; linarith)
  rw [← rg s is, ← rf s is]
  have u := Set.mem_univ (AxK.shiftT s x)
  have r := Reads.rep (AxK.shiftT s x)
  have h := (ml u r).ev_lt t.mark (by rwa [invariant])
  intro i j
  exact (t.price_pow _).price.of_abs_le
    (((((mg u r).sub (mf u r)).entry i j).abs.le (t.read_pow n)
      (((test.and w).and h).mono fun k => k.1.1 _ k.1.2 k.2.le i j)).trans (le_abs_self _))

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
