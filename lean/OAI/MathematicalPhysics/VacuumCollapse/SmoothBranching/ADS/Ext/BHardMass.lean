module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardVista

/-!
# Moment and boost rates

Hard & mask parameters in posing charts. Payments perturb the
moments at a detuning rate. Conserved virtuals have a good divisor
by the rank-one test.

We construct the gallery on all allowed aims, with full transverse
reach, and calculate frequencies using transverse estimates for
`w` and its prescribed derivative along the ruling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove

section
namespace Pen

open Armor ZoomCalc DSL
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key}

namespace Armor

/-! ## Boosts -/

theorem exact_two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (show (2 : ℝ) ≠ 0 from two_ne_zero)

theorem exact_turn : ExactPrice 0 (2 * K.pi) := by
  simpa using exact_two.mul ExactPrice.pi_const

theorem exact_phaseFactor : ExactPrice 0 (2 * KC.I) := by
  simpa using exact_two.ofK.mul ExactPrice.I

theorem Alive.one : Alive k 1 :=
  ⟨one_ne_zero, .one, Price.one.mono (by penfee [])⟩

theorem low_int {j : K} (hz : j ≠ 0) (hj : IntK j) : Low 0 j := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  rcases hz.lt_or_gt with h | h
  · rw [abs_of_neg h]
    simpa using IntK.zero.add_one_le hj.neg (neg_pos.mpr h)
  · rw [abs_of_pos h]
    simpa using IntK.zero.add_one_le hj h

theorem Alive.low {j : K} (h : Alive k j) : Low 0 j := low_int h.1 h.2.1

variable {m : Mill s K}

/-- Exact price of boost. -/
def Flavor.height (k : Key) : Flavor s → ℝ
  | .hard .. => k.w 400000
  | .mask _ => (-k.w 200000 - (k.w 120000 - 2 * k.w 400000)) / 2

variable (H : m.Fine k)
include H

theorem exact_ratio : ExactPrice (k.w 120000 - 2 * k.w 400000) m.ratio := by
  simpa only [Nat.cast_ofNat] using! H.dials.hc.div (H.dials.α.pow 2)

theorem pos_ratio : 0 < m.ratio := div_pos H.dials.hc.pos (pow_pos H.dials.α.pos _)

theorem Flavor.mass (f : Flavor s) : ExactPrice (f.height k) (f.β m) := by
  cases f
  · exact H.dials.α.toExactPrice
  · exact (H.dials.n.div (exact_ratio H)).sqrt (div_pos H.dials.n.pos (pos_ratio H)).le

theorem Flavor.β_mask (j : K) :
    ((mask j).β m) ^ 2 = m.n / m.ratio :=
  K.sq_sqrt (div_pos H.dials.n.pos (pos_ratio H)).le

omit H

theorem Flavor.deep (f : Flavor s) : k.w 390000 ≤ f.height k := by
  cases f <;> simp only [height] <;> penfee []

theorem Flavor.high (f : Flavor s) : f.height k ≤ k.w 400000 := by
  cases f <;> simp only [height] <;> penfee []

structure Fast (k : Key) (ν : K) : Prop where
  low : Low (-k.w 200000) ν
  price : Price (-k.w 101000 - k.w 200000) ν

include H in
theorem Flavor.fast {f : Flavor s} (h : f.allowed k) : Fast k (f.ν m) := by
  cases f with
  | hard => exact ⟨H.dials.n.low, H.dials.n.price.mono (by penfee [])⟩
  | mask j =>
    change Alive k j at h
    refine ⟨?_, ?_⟩
    · exact ((exact_turn.low.mul h.low).mul H.dials.n.low).mono (by penfee [])
    · exact ((exact_turn.price.mul h.2.2).mul H.dials.n.price).mono (by penfee [])

theorem Aim.speed {p : Snap s K} {a : Aim s} (h : p.mill.Fine k) (ha : a.f.allowed k) :
    ExactPrice (-(a.window k p).speed) (a.f.ν p.mill) ∧
    (a.window k p).speed ∈ Set.Icc (k.w 200000) (k.w 200000 + k.w 101000) := by
  have hf := Flavor.fast h ha
  obtain ⟨r, hr⟩ := exists_exact hf.low.ne_zero
  have he : ExactPrice (-(a.window k p).speed) (a.f.ν p.mill) :=
    Classical.epsilon_spec (p := fun t => ExactPrice (-t) _) ⟨-r, by simpa⟩
  exact ⟨he, neg_le_neg_iff.mp (he.low_iff.mp hf.low), by penfee [he.price_iff.mp hf.price]⟩

/-! ## Moment estimates -/

namespace Moment

/-- At least price r in each component. -/
structure Cost (r : ℝ) (m : Moment) : Prop where
  a : Price r m.a
  T : Price r m.T
  L : Price r m.L

variable {r : ℝ} {u : Moment} {t : Velocity K} {w w' : Weights K}

theorem Cheap.cost (h : u.Cheap) : u.Cost 0 := ⟨h.a, h.T, h.L⟩

theorem Cost.cheap (h : u.Cost 0) : u.Cheap := ⟨h.a, h.T, h.L⟩

theorem Cost.zero : Cost r 0 := ⟨Price.zero, Price.zero, Price.zero⟩

theorem Cost.bundle (ht : Price 0 t) (hw : Price r w) : (bundle t w).Cost r where
  a := by
    change Price _ (momentA _)
    unfold momentA
    exact Price.sum fun i _ => hw.apply i
  T := price_pi_iff.mpr fun j => by
    change Price _ (momentT _ _ _)
    unfold momentT
    exact Price.sum fun i _ =>
      ((hw.apply i).mul ((ht.apply i).apply j)).mono (by simp)
  L := price_matrix_iff.mpr fun j l => by
    change Price _ (momentL _ _ _ _)
    rw [momentL, Matrix.of_apply]
    exact Price.sum fun i _ =>
      ((hw.apply i).mul (((ht.apply i).apply j).mul ((ht.apply i).apply l))).mono (by simp)

theorem Cost.count (ht : Price 0 t) (hw : Price r w) (v : Voice) : (count t w v).Cost r :=
  Cost.bundle ht (price_pi_iff.mpr fun i => ((Price.intCast _).mul (hw.apply i)).mono (by simp))

theorem cost_delta (ht : Price 0 t) (hw : Price r (w - w')) (v : Voice) :
    Cost r (count t w v - count t w' v) := by
  have hh : count t w v - count t w' v = count t (w - w') v := by
    rw [sub_eq_iff_eq_add]
    change bundle _ _ = bundle _ _ + bundle _ _
    rw [← bundle_add]
    congr 1
    funext i
    simp [counts, mul_sub]
  rw [hh]
  exact Cost.count ht hw _

end Moment

open Classical in
/-- Flavor's fixed longitudinal price. -/
def Flavor.depth (k : Key) (m : Mill s K) (f : Flavor s) : ℝ :=
  if f.shadow m then k.w 160000 else 0

theorem Flavor.depth_mem (f : Flavor s) (m : Mill s K) :
    f.depth k m ∈ Set.Icc 0 (k.w 160000) := by
  rw [depth]
  split <;> constructor <;> penfee []

theorem Flavor.must_trade {i : s.Lane} {h}
    (ha : (hard i h).allowed k) (hv : ¬h.Vertex) : s.solo i = false := by
  rw [Bool.eq_false_iff]
  intro he
  obtain ⟨z, rfl⟩ := ha.2 he
  apply hv
  refine ⟨0, z, ?_, rfl⟩
  rintro rfl
  exact ha.1 (Label.single_zero _)

include H

theorem Flavor.vel_price (f : Flavor s) : Price 0 (f.vel m) := by
  cases f
  · exact (H.paint _).t.apply _
  · exact Price.zero

theorem Flavor.conserved_cheap (f : Flavor s) : (f.conserved m).Cheap := by
  cases f with
  | hard i h => exact (Moment.Cost.count (H.paint i).t (H.paint i).wt h.canon).cheap
  | mask => exact ⟨Price.one, Price.zero, Price.zero⟩

theorem Flavor.long {f : Flavor s} (ha : f.allowed k) :
    ExactPrice (f.depth k m) (f.conserved m).a := by
  cases f with
  | mask =>
    rw [depth, ite_eq_right (by exact id)]
    exact ExactPrice.one
  | hard i h =>
    by_cases hv : h.Vertex
    · rw [depth, ite_eq_right (secular_not_shadow (show (hard i h).secular from hv))]
      exact (H.paint i).vertex hv
    have ht := (H.paint i).txn (must_trade ha hv)
    change ExactPrice _ (momentA (counts _ h.canon))
    rw [depth]
    split
    · rename_i hs; exact ht.short (by rw [Label.label_canon]; exact hs.2) hs.1
    · rename_i hs
      apply ht.long
      · rw [Label.label_canon]
        exact ha.1
      · rw [Label.label_canon]
        exact fun h1 h2 => hs ⟨h1, h2⟩

/-- Lamp payment: β² times the hard Planck length, also dividing by
the conserved longitudinal component. -/
theorem Flavor.lamp_mass {f : Flavor s} (ha : f.allowed k) {v : ℝ}
    (hv : ExactPrice (-v) (f.ν m)) :
    ExactPrice (2 * f.height k + v - f.depth k m) (lamp m f) := by
  have h := ((Flavor.mass H f).pow 2).ofK.div
    ((exact_phaseFactor.mul hv.ofK).mul (Flavor.long H ha).ofK)
  rw [Nat.cast_ofNat, zero_add, ← sub_sub, sub_neg_eq_add] at h
  exact h

end Armor

/-! ## Detuning -/

namespace Armor

structure Funded (k : Key) (p : Snap s K) (e : Bool) (q : Spot) : Prop where
  fine : p.mill.Fine k
  price (i) : Price 0 (p.weights e i q)
  detune (i) : Price (k.w 200000 - k.w 1900) (p.weights e i q - (p.mill.paint i).wt)

end Armor

variable {p : Snap s K} {e : Bool} {q : Spot}

theorem Snap.Built.funded [SpotTheory] {r} (h : p.Built k r) (hq : p.face e q) :
    Funded k p e q := by
  have pay := h.spotAPI.payment (h.spotAPI.face hq).lit
  refine ⟨h.fine, fun i => (pay i).weights, fun i => price_pi_iff.mpr fun j => ?_⟩
  change Price _ (_ + (repair _ _ _ : K) / _ - _)
  rw [add_sub_cancel_left]
  exact ((price_contract ((h.fine.paint i).solve.apply j) (pay i).mix).div h.fine.dials.n.low).mono
    (by penfee [])

namespace Armor.Funded

variable (H : Funded k p e q)
include H

theorem weights (i j) : ExactPrice 0 (p.weights e i q j) := by
  have hd : High 0 (p.weights e i q j - (p.mill.paint i).wt j) :=
    ((H.detune i).apply j).high (by penfee [])
  simpa only [add_sub_cancel] using ((H.fine.paint i).wt_exact j).add hd

theorem counted (i v) : (p.counted e i q v).Cheap :=
  (Moment.Cost.count (H.fine.paint i).t (H.price i) v).cheap

theorem adjusted (f : Flavor s) : (f.adjusted p e q).Cheap := by
  cases f
  · exact H.counted _ _
  · exact ⟨Price.one, Price.zero, Price.zero⟩

theorem cheap (f : Flavor s) : (f.model p e q).Cheap := by
  rw [Flavor.model]
  split
  · exact H.adjusted f
  · exact Flavor.conserved_cheap H.fine f

theorem drift (f : Flavor s) :
    Moment.Cost (k.w 200000 - k.w 1900) (f.adjusted p e q - f.conserved p.mill) := by
  cases f with
  | hard i h => exact Moment.cost_delta (H.fine.paint i).t (H.detune i) _
  | mask => rw [Flavor.adjusted, Flavor.conserved, sub_self]; exact .zero

theorem conserve (f : Flavor s) :
    Moment.Cost (k.w 200000 - k.w 1900) (f.model p e q - f.conserved p.mill) := by
  rw [Flavor.model]
  split
  · exact H.drift f
  · rw [sub_self]; exact .zero

theorem offset (f : Flavor s) :
    Moment.Cost (k.w 200000 - k.w 1900) (f.adjusted p e q - f.model p e q) := by
  rw [Flavor.model]
  split
  · rw [sub_self]; exact .zero
  · exact H.drift f

theorem long {f : Flavor s} (ha : f.allowed k) :
    ExactPrice (f.depth k p.mill) (f.model p e q).a := by
  have hh := (Flavor.long H.fine ha).add ((H.conserve f).a.high
    ((Flavor.depth_mem f p.mill).2.trans_lt (by penfee [])))
  rwa [Moment.sub_a, add_sub_cancel] at hh

end Armor.Funded

namespace Armor

open SW.Rosen

/-! ## Discriminant tensor -/

namespace Moment

variable (m : Moment)

def Q : Mat K :=
  m.a • m.L - Matrix.vecMulVec m.T m.T

theorem Q_single (a : K) (v : Vec2 K) : (single a v).Q = 0 := by
  simp only [Q, single, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, sub_self]

def sq (G : Mat K) : K :=
  SW.sq (metric G) (m.press G)

theorem sq_eq (G : Mat K) : m.sq G = -contract G m.Q :=
  R.press_sq ..

theorem iq_eq (G : Mat K) : m.iq G = (m.sq G)⁻¹ := rfl

theorem pair_gauge (G : Mat K) (sh : Prop)
    (hv : sh → m.sq G ≠ 0) (ha : m.a ≠ 0) :
    m.press G ⬝ᵥ m.gauge G sh = 1 := by
  rw [gauge]
  split
  · rename_i h
    rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hv h)
  · rw [press, R.press, R.gauge_dot, mul_inv_cancel₀ ha]

end Moment

variable {f : Flavor s}

theorem Flavor.single (hf : f.secular) :
    f.model p e q = Moment.single (f.model p e q).a (f.vel p.mill) := by
  cases f with
  | hard i h =>
    obtain ⟨j, z, hz, rfl⟩ := hf
    rw [model_vertex _ _ _ _ _ hz, vel_vertex _ _ _ hz]
    rfl
  | mask =>
    rw [model_mask, vel]
    simp [Moment.single]

theorem Flavor.null (hf : f.secular) (G : Mat K) :
    (f.model p e q).sq G = 0 := by
  rw [Moment.sq_eq, single hf, Moment.Q_single]
  simp [contract]

theorem Flavor.line {m : Mill s K} (H : m.Fine k)
    (ha : f.allowed k) (hv : ¬f.secular) :
    ∃ d y, LineLike k (f.conserved m).Q d y := by
  cases f with
  | mask => exact (hv trivial).elim
  | hard i h =>
    have ht := (H.paint i).txn (must_trade ha hv)
    have hn : h.canon.label ≠ 0 := by rw [Label.label_canon]; exact ha.1
    exact ht.nonvertex hn (by rw [Label.label_canon]; exact hv)

/-! ## Costs on screens -/

/-- A single cross-section meeting the pose estimates. -/
structure Screen (k : Key) (Γ : Mat K) : Prop where
  symm : Γ.IsSymm
  det : Γ.det ≠ 0
  price : Price (-k.w 5) Γ
  inv : Price (-k.w 5) Γ⁻¹
  quad (v : Vec2 K) : v 0 = 1 → Low (k.w 5) (dotProduct v (Γ⁻¹ *ᵥ v))

theorem Screen.of_posed {r : Stave.Gear} {g} {f : Wing K} {z a} (hp : f.Posed r g z a)
    (he : r.η ≤ k.w 5) : Screen k (f.screen g 0 z a) where
  symm := hp.screen_symm
  det := hp.det_screen_low.ne_zero
  price := hp.screen.mono (neg_le_neg he)
  inv := hp.screen_inv.mono (neg_le_neg he)
  quad v hv := (hp.quad_low 0 (show Low 0 (v 0) by rw [hv]; exact ExactPrice.one.low)).mono
    (by simpa using he)

theorem Screen.cast {g u : SW.Mat K} {x v : K4} (h : SW.Setup g u x v) :
    SW.Setup (KC.cmat g) (KC.cmat u) (KC.cvec x) (KC.cvec v) where
  g_symm := by rw [Matrix.IsSymm, ← KC.cmat_transpose, h.g_symm]
  inv := by rw [← KC.cmat_mul, h.inv, KC.cmat_one]
  gauge := by rw [← KC.c_dotProduct, h.gauge]; simp

namespace Funded

variable (H : Funded k p e q) (ha : f.allowed k) {Γ : Mat K} (S : Screen k Γ)
include H ha S

local notation "m" => f.model p e q

theorem virtual (hv : ¬f.secular) : Low (k.w 5) ((m).sq Γ⁻¹) := by
  obtain ⟨_, _, hl⟩ := Flavor.line H.fine ha hv
  rw [Moment.sq_eq, Flavor.model, ite_eq_right hv]
  exact (hl.test S.inv (S.quad _ hl.first)).1.neg

theorem setup :
    SW.Setup (metric Γ) (metric Γ⁻¹) ((m).press Γ⁻¹) ((m).gauge Γ⁻¹ (f.shadow p.mill)) where
  g_symm := R.metric_symm S.symm
  inv := R.metric_inv (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr S.det))
  gauge := Moment.pair_gauge _ _ _ (fun hs =>
    (H.virtual ha S (fun hv => Flavor.secular_not_shadow hv hs)).ne_zero) (H.long ha).ne_zero

theorem price_iq : Price (-k.w 5) ((m).iq Γ⁻¹) := by
  rw [Moment.iq_eq]
  by_cases hv : f.secular
  · rw [Flavor.null hv, inv_zero]; exact Price.zero
  · exact (H.virtual ha S hv).inv

omit S in
theorem price_il (hs : ¬ f.shadow p.mill) : Price 0 (m).a⁻¹ := by
  have he := (H.long ha).low.inv
  rwa [Flavor.depth, ite_eq_right hs, neg_zero] at he

end Funded

/-! ## Price of a press -/

namespace Moment

theorem half_price : Price 0 (EE.half : K) := by
  unfold EE.half
  simpa using exact_two.low.inv

variable {G : Mat K} {m : Moment}

theorem Cost.press {r t : ℝ} (h : m.Cost r) (ht : t ≤ 0) (hg : Price t G) :
    Price (t + r) (m.press G) := by
  have hle := add_le_of_nonpos_left (a := r) ht
  exact price_vec (h.a.mono hle) (h.T.mono hle)
    ((half_price.mul (price_contract hg h.L)).mono (by simp))

theorem Cheap.press {t : ℝ} (h : m.Cheap) (ht : t ≤ 0) (hg : Price t G) :
    Price t (m.press G) := by
  simpa only [add_zero] using h.cost.press ht hg

theorem Cheap.Q (h : m.Cheap) : Price 0 m.Q :=
  ((h.a.smul h.L).sub (price_vecMulVec h.T h.T)).mono (by simp)

theorem Cheap.sq_delta {t : ℝ} (h : m.Cheap) {G' : Mat K} (hg : Price t (G - G')) :
    Price t (m.sq G - m.sq G') := by
  have he : m.sq G - m.sq G' = -contract (G - G') m.Q := by
    rw [sq_eq, sq_eq]
    simp only [contract, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    abel
  rw [he]
  exact (price_contract hg h.Q).neg.mono (by simp)

end Moment

theorem Funded.price_v (H : Funded k p e q) (ha : f.allowed k) {Γ}
    (S : Screen k Γ) :
    Price (-k.w 6) ((f.model p e q).gauge Γ⁻¹ (f.shadow p.mill)) := by
  rw [Moment.gauge]
  split
  · have ht := neg_nonpos.mpr (k.pos 5).le
    exact ((H.price_iq ha S).smul ((price_metric ht S.inv).mulVec
      ((H.cheap f).press ht S.inv))).mono (by penfee [])
  · rename_i hs
    exact (price_gauge (H.price_il ha hs)).mono (by penfee [])

/-! ## Moving the calculator -/

namespace Millimetre

open scoped Armor.Coin

section

variable {G L : K → Mat K} {a : K → K} {v : K → Vec2 K}
variable {g : K → SW.Mat K} {x : K → K4}

@[scoped zmove]
theorem arc_contract (hG : Arc G) (hL : Arc L) :
    Arc (fun t => contract (G t) (L t)) := by
  unfold contract
  zmove [hG, hL]

@[scoped zmove]
theorem arc_press (hG : Arc G) (ha : Arc a) (hv : Arc v) (hL : Arc L) :
    Arc (fun t => R.press (G t) (a t) (v t) (L t)) := by
  unfold R.press EE.pair
  zmove [hG, ha, hv, hL]

@[scoped zmove]
theorem arc_sq (hg : Arc g) (hx : Arc x) :
    Arc (fun t => SW.sq (g t) (x t)) := by
  unfold SW.sq
  zmove [hg, hx]

end

section

variable {X Y : Type} [Reps X Y] {D : Set X}
variable {G L : X → Mat K} {a : X → K} {v : X → Vec2 K}
variable {g : X → SW.Mat K} {x : X → K4}
variable {w : X → Weights K} {vel : X → Velocity K}

@[scoped zmove]
theorem lifts_contract (hG : LiftsOn G D) (hL : LiftsOn L D) :
    LiftsOn (fun t => contract (G t) (L t)) D := by
  unfold contract
  zmove [hG, hL]

@[scoped zmove]
theorem lifts_press (hG : LiftsOn G D) (ha : LiftsOn a D) (hv : LiftsOn v D) (hL : LiftsOn L D) :
    LiftsOn (fun t => R.press (G t) (a t) (v t) (L t)) D := by
  unfold R.press EE.pair
  zmove [hG, ha, hv, hL]

@[scoped zmove]
theorem lifts_sq (hg : LiftsOn g D) (hx : LiftsOn x D) :
    LiftsOn (fun t => SW.sq (g t) (x t)) D := by
  unfold SW.sq
  zmove [hg, hx]

structure Scale (M : X → Moment) (D : Set X) : Prop where
  a : LiftsOn (fun x => (M x).a) D
  T : LiftsOn (fun x => (M x).T) D
  L : LiftsOn (fun x => (M x).L) D

theorem Scale.bundle (hv : LiftsOn vel D) (hw : LiftsOn w D) :
    Scale (fun x => Moment.bundle (vel x) (w x)) D := by
  constructor
  · unfold Moment.bundle momentA; dsimp only; zmove [hw]
  · unfold Moment.bundle momentT; dsimp only; zmove [hv, hw]
  · unfold Moment.bundle momentL; dsimp only; zmove [hv, hw]

theorem Scale.count (hv : LiftsOn vel D) (hw : LiftsOn w D) (v : Voice) :
    Scale (fun x => Moment.count (vel x) (w x) v) D := by
  apply Scale.bundle hv
  unfold counts
  zmove [hw]

theorem Scale.const (m : Moment) : Scale (fun _ => m) D where
  a := LiftsOn.const _
  T := LiftsOn.const _
  L := LiftsOn.const _

end

end Millimetre

end Armor

end Pen
end

open scoped ZoomCalc.ZMove.Side

open ZoomCalc DSL Pen Pen.Armor
open scoped Matrix

variable [Zoom]

open scoped Pen.Armor.Coin Pen.Coin Pen.Armor.Millimetre

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}

/-! ## Clear-gauge helpers -/

namespace PoseChart

variable {c : PoseChart}

theorem Clear.ofK {f : K4 → K} (h : c.Clear k f) :
    c.Clear k (fun y => KC.ofK (f y)) where
  lifts := by zmove [h.lifts]
  hol ht := by zmove [h.hol ht]; zside
  price hy := (h.price hy).ofK

theorem Clear.cvec {m : Type} {f : K4 → m → K} (h : c.Clear k f) :
    c.Clear k (fun y => KC.cvec (f y)) where
  lifts := by zmove [h.lifts]
  hol ht := by zmove [h.hol ht]; zside
  price hy := (h.price hy).cvec

theorem Lacquer.cmat {m n : Type} {f : K4 → Matrix m n K} (h : c.Lacquer k f) :
    c.Lacquer k (fun y => KC.cmat (f y)) where
  lifts := by zmove [h.lifts]
  hol ht := by zmove [h.hol ht]; zside

theorem Clear.cmat {m n : Type} {f : K4 → Matrix m n K} (h : c.Clear k f) :
    c.Clear k (fun y => KC.cmat (f y)) where
  toLacquer := h.toLacquer.cmat
  price hy := (h.price hy).cmat

variable {e : Bool} {h : ℝ}

theorem Porch.screen (H : c.Porch k r p e h) {y} (hy : y ∈ c.yard k) :
    Screen k (c.screen p.nom y) :=
  Screen.of_posed (H.posed hy)
    (H.built.valid.η_le.trans (H.built.aligned.entry.trans (k.mono (by decide))))

end PoseChart

namespace Pen.Armor.Aim

open PoseChart SW.Rosen

variable {a : Aim s}

local notation "C" => a.chart p
local notation "W" => a.window k p
local notation "Γ" => PoseChart.screen C p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "M" => a.f.model p a.e a.q

/-- The starting point for estimates on an aimed window, without
yet requiring live hard slots. -/
structure Room (k : Key) (r : Stave.Gear) (p : Snap s K) (a : Aim s) : Prop where
  porch : (a.chart p).Porch k r p a.e (a.f.height k)
  allowed : a.f.allowed k
  face : p.face a.e a.q
  funded : Funded k p a.e a.q

theorem room [SpotTheory] [PoseChart.Theory] [TransferTheory] [FilterTheory] [ArcTheory]
    (hp : p.Built k r) (hq : p.face a.e a.q) (ha : a.f.allowed k) :
    a.Room k r p where
  porch := build_porch hp rfl ⟨a.q.r, hq⟩ (Flavor.mass hp.fine _) (Flavor.deep _)
  allowed := ha
  face := hq
  funded := hp.funded hq

namespace Room

variable (H : a.Room k r p)
include H

theorem lacquer_G : (C).Clear k G :=
  H.porch.clear H.porch.valid.screen_inv

theorem press : (C).Clear k (fun y => (M).press (G y)) where
  lifts := by unfold Moment.press; zmove [H.lacquer_G.lifts]
  hol ht := by unfold Moment.press; zmove [H.lacquer_G.hol ht]; zside
  price hy := (H.funded.cheap a.f).press (neg_nonpos.mpr (k.pos _).le)
    (H.lacquer_G.price hy)

theorem sq : (C).Lacquer k (fun y => (M).sq (G y)) where
  lifts := by unfold Moment.sq; zmove [H.lacquer_G.lifts, H.press.lifts]
  hol ht := by unfold Moment.sq; zmove [H.lacquer_G.hol ht, H.press.hol ht]; zside

variable [ArcTheory]

theorem iq : (C).Clear k (fun y => (M).iq (G y)) where
  price hy := (H.funded.price_iq H.allowed (H.porch.screen hy)).mono (by penfee [])
  lifts := by
    simp only [Moment.iq_eq]
    by_cases hv : a.f.secular
    · simp only [Flavor.null hv]
      exact LiftsOn.const _
    · exact H.sq.lifts.inv fun _ hy =>
        (H.funded.virtual H.allowed (H.porch.screen hy) hv).ne_zero
  hol {t} ht := by
    simp only [Moment.iq_eq]
    by_cases hv : a.f.secular
    · simp only [Flavor.null hv]
      exact Hol.const _
    have low := H.funded.virtual H.allowed (H.porch.screen (y := axis t) ⟨?_, ht⟩) hv
    · obtain ⟨u, hu⟩ := exists_exact low.ne_zero
      refine (H.sq.hol ht).inv (p := u) (fun y hy => ?_)
      have hd := H.porch.light_bay H.porch.valid.screen_inv ht hy
      have he := hu.add (((H.funded.cheap a.f).sq_delta hd).high
        ((hu.low_iff.mp low).trans_lt (by penfee [])))
      rwa [add_sub_cancel] at he
    · rw [trans_axis]
      exact High.zero

theorem gauge : (C).Clear k (fun y => (M).gauge (G y) (a.f.shadow p.mill)) where
  price hy := (H.funded.price_v H.allowed (H.porch.screen hy)).mono (by penfee [])
  lifts := by
    unfold Moment.gauge
    zmove [H.iq.lifts, H.lacquer_G.lifts, H.press.lifts]
  hol ht := by
    unfold Moment.gauge
    zmove [H.iq.hol ht, H.lacquer_G.hol ht, H.press.hol ht]
    zside

omit H [ArcTheory] in
theorem q_eq (y) : (W).q y = KC.ofK ((M).sq (G y)) := by
  rw [Axis.Window.q, Aim.window_u, Aim.window_p, Moment.sq, c_sq]

theorem gallery : a.Gallery k p where
  setup hy := by
    rw [window_m, window_u, window_p, window_v]
    exact Screen.cast (H.funded.setup H.allowed (H.porch.screen hy))
  virtual hv y hy := by
    rw [q_eq]
    simpa using (H.funded.virtual H.allowed (H.porch.screen hy) hv).ne_zero
  null hv y _ := by rw [q_eq, Flavor.null hv]; simp
  wave_p := by rw [funext (window_p a k p)]; exact H.press.cvec
  gauge := by rw [funext (window_v a k p)]; exact H.gauge.cvec
  iq := by simp only [window_iq]; exact H.iq.ofK
  jac_exact {y} hy := by
    ext i j : 1
    change KC.ofK (difZ (fun z => (C).hit z i) y (Pi.single j 1)) = _
    rw [((H.porch.lacquer H.porch.valid.hit).holAt hy).difZ_apply,
      H.porch.valid.dif_hit (H.porch.yard_sub hy), Matrix.mulVec_single_one]
    rfl

end Room
end Pen.Armor.Aim

/-! ## Frequency -/

namespace Pen.Armor.Moment

open PoseChart SW.Rosen

variable {c : PoseChart}

theorem vec_dot (m : Moment) (y : K4) :
    vec m.a m.T 0 ⬝ᵥ y =
      m.a * y 0 + dotProduct m.T (fun i => trans y i.succ) := by
  have he : vec (y 0) (fun i => trans y i.succ) (y 3) = y := by
    funext i; fin_cases i <;> rfl
  simpa only [he, zero_mul, add_zero] using R.vec_dot m.a 0 (y 0) (y 3) m.T
    (fun i => trans y i.succ)

theorem fx_dot (m : Moment) (y : K4) :
    m.fx c y = vec m.a m.T 0 ⬝ᵥ y + contract (c.w y) m.L := by rw [vec_dot, fx]

theorem contract_smul (t : K) (G M : Mat K) :
    contract (t • G) M = t * contract G M := by
  simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

def contractLeft (M : Mat K) : Mat K →ₗ[K] K where
  toFun G := contract G M
  map_add' x y := by simp only [contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a b := contract_smul ..

theorem dif_fx [ArcTheory] {y} (hw : HolAt c.w y) (m : Moment) (i) :
    difZ (m.fx c) y (Pi.single i 1) = m.kx c y i := by
  rw [funext (fx_dot (c := c) m), kx, Pi.add_apply,
    ← dotProduct_single_one (vec m.a m.T 0)]
  let d : K4 →ₗ[K] K := {
    toFun y := vec m.a m.T 0 ⬝ᵥ y
    map_add' _ _ := dotProduct_add ..
    map_smul' _ _ := dotProduct_smul ..
  }
  exact ((HasDifZ.id.linear d).add
    ((hw.hasDifZ _).linear (contractLeft m.L))).difZ

/-! ### Regularity with spectators -/

variable {X R : Type} [Reps X R] {D : Set X}
variable {M : X → Moment} {Y : X → K4}

theorem lifts_fx (hm : Millimetre.Scale M D)
    (hy : LiftsOn Y D) (hw : LiftsOn (fun x => c.w (Y x)) D) :
    LiftsOn (fun x => (M x).fx c (Y x)) D := by
  simp only [fx_dot]
  zmove [hw, hm.a, hm.T, hm.L, hy]

theorem lifts_kx (hm : Millimetre.Scale M D)
    (hw : ∀ v, LiftsOn (fun x => difZ c.w (Y x) v) D) :
    LiftsOn (fun x => (M x).kx c (Y x)) D := by
  unfold kx
  zmove [hw, hm.a, hm.T, hm.L]

theorem last {g : K4 → Wing.M4} {y} (hy : c.Vista g y) (m : Moment) :
    m.kx c y 3 = m.press ((c.screen g y)⁻¹) 3 := by
  have ha : Pi.single 3 1 = axis 1 := by funext i; fin_cases i <;> rfl
  rw [kx, Pi.add_apply, ha, hy.dif_w, contract_smul]
  change 0 + _ = EE.half * _
  rw [zero_add, EE.half, one_div, map_inv₀, map_ofNat]
  rfl

theorem front {i : Fin 4} (hi : i ≠ 3) (y : K4) (m : Moment) (G : Mat K) :
    m.kx c y i - m.press G i = contract (difZ c.w y (Pi.single i 1)) m.L := by
  rw [kx, Pi.add_apply, show m.press G i = vec m.a m.T 0 i by
    fin_cases i <;> first | rfl | exact (hi rfl).elim, add_sub_cancel_left]

end Pen.Armor.Moment

namespace PoseChart.Porch

variable {c : PoseChart} {e : Bool} {h : ℝ} (H : c.Porch k r p e h)
include H

theorem c_w : c.Clear k c.w :=
  H.clear H.valid.w

theorem lacquer_fx (m : Armor.Moment) : c.Lacquer k (m.fx c) where
  lifts := Moment.lifts_fx (.const _) LiftsOn.id H.c_w.lifts
  hol ht := by
    rw [funext (Moment.fx_dot (c := c) m)]
    zmove [H.c_w.hol ht]
    zside

variable [ArcTheory]
variable {m : Armor.Moment}

theorem kx_near (hm : m.Cheap) {y} (hy : y ∈ c.yard k) :
    Price (k.w 325000) (m.kx c y - m.press ((c.screen p.nom y)⁻¹)) := by
  refine price_pi_iff.mpr fun i => ?_
  rw [Pi.sub_apply]
  by_cases hi : i = 3
  · rw [hi, Moment.last (H.vista hy), sub_self]
    exact Price.zero
  · rw [Moment.front hi]
    exact (price_contract (H.clear_trans H.c_w hy hi) hm.L).mono (by penfee [])

variable [TransferTheory] [FilterTheory]

theorem lacquer_dw (v : K4) : c.Lacquer k (fun y => difZ c.w y v) :=
  H.lacquer_dir H.c_w.toLacquer _

theorem clear_kx (hm : m.Cheap) : c.Clear k (m.kx c) where
  lifts := Moment.lifts_kx (.const _) (fun v => (H.lacquer_dw v).lifts)
  hol ht := by
    unfold Armor.Moment.kx
    zmove [fun v => (H.lacquer_dw v).hol ht]
    zside
  price {y} hy := by
    have hp := hm.press (by penfee []) (H.screen hy).inv
    rw [← sub_add_cancel (m.kx c y) (m.press ((c.screen p.nom y)⁻¹))]
    exact ((H.kx_near hm hy).mono (by penfee [])).add (hp.mono (by penfee []))

theorem frequency (hm : m.Cheap) : Frequency k c p.nom m where
  fx := H.lacquer_fx m
  dif hy := Moment.dif_fx (H.c_w.holAt hy) m
  kx := H.clear_kx hm
  exact_s hy := Moment.last (H.vista hy) m
  near hy := H.kx_near hm hy

end PoseChart.Porch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
