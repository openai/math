module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Match
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Weighted
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.FlatRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Mask
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Sharp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.CV
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- end internal

/-!
# Tile localization of torus pseudo-differential operators

Two assertions:

* leakage estimates: masking to tiles that miss symbol support yields
  negligible operator norm (to all orders);
* freezing: for symbols varying little on tiles, the frame transform
  intertwines with symbol sampling, with quantitative errors on level zero.

Together these allow localizing the freezing error itself against local
tile energy. See `Leak.pair`: contribution of the operator is bounded by
its norm times two *localized* norms, up to negligible. Apply in particular
to the intertwining error on the coefficient space: `sandwich` minus
`freezeM` composed with `project`.

Used in very-high-frequency propagation (`Sixth.Tiles.Broadcast`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid

noncomputable section
open scoped Dominance
set_option autoImplicit false

-- begin internal

/-! ## PDO blocks

A block indexed by a pair of cells (and of field components) is itself
a scalar PDO on the torus. Keep track of its principal symbol and microsupport
using exact symbol calculus (`Rep`, `Live`). This controls both leakage and the
size of a block (of the operator, or of the freezing error).
Assemble via a Schur test across spatial cells (`LocalOp`, `Parts`).
-/

section
namespace Block

open Torus PDO
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {K : Scale} {g : ℋ (Grid d)} {P : Plan d}
  {m n p b b' s t τ : ℝ}

local notation "T" => tor d
local notation "R" => torR d P.R
local notation "κ" => K.val
local notation "H" => X d × X d

section Scalar
variable {a a' : ℋ (Symb d)}

/-! ### Offset Sobolev weights -/

lemma to_plain {f : ℋ (D d → D d)} {q : ℋ ℝ}
    (hf : K.g.Op R s R t f q) :
    K.g.Op T s T t f (P.R ^ max (-t) 0 * q * P.R ^ max s 0) := by
  have l : K.g.Op R t T t id (P.R ^ max (-t) 0) := by
    refine ⟨_, Gauge.Dom.refl .., ?_⟩
    evt [P.one_le_R] with hr
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hx =>
      by simpa only [max_eq_right hr] using! bd_of_torR hx⟩
  have r : K.g.Op T s R s id (P.R ^ max s 0) := by
    refine ⟨_, Gauge.Dom.refl .., ?_⟩
    evt [P.one_le_R] with hr
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hx =>
      by simpa only [max_eq_right hr] using! bd_to_torR hx P.R⟩
  exact (l.comp hf).comp r

lemma negl_plain (h : Matches K g P) {f : ℋ (D d → D d)}
    (hf : ∀ b : ℝ, K.g.Op R s R t f (P.R ^ b)) :
    K.NeglOp T s T t f := by
  intro p
  obtain ⟨r, hr, hR⟩ := h.growth
  apply (to_plain (hf (p / r - max (-t) 0 - max s 0))).mono
  dominance only [hR, hr, P.one_le_R]

lemma op_ev (h : Matches K g P) (ha : P.S m (κ ^ b) a) (τ s : ℝ) :
    Ev (∃ C, (T).Op s T (s - m) (op τ a) C) := by
  have h' : K.g.Op R s R (s - m) (op τ a) (κ ^ b) := by
    rw [← h.gauge]
    exact ha.op_bound τ s
  obtain ⟨C, -, hf⟩ := to_plain h'
  exact hf.mono (fun e => ⟨_, e⟩)

lemma floor_le (P : Plan d) (ξ : ℋ (X d)) : Ev (P.R ≤ P.L ξ) :=
  Ev.all (P.R_le_L ξ)

lemma high_s (h : Matches K g P) (ha : P.S m (κ ^ b) a) :
    ∃ n, P.S n 1 a := by
  obtain ⟨r, hr, hR⟩ := h.growth
  refine ⟨m + max (b / r) 0, ha.mono_size (fun ξ => ?_)⟩
  rw [h.gauge]
  dominance only [hR, hr, P.one_le_R, floor_le P ξ]

lemma drop {r : ℝ} (hr : 1 ≤ r) (hs : s ≤ 0) {u : D d} (hu : (torR d r).Has 0 u) :
    (torR d r).norm s u ≤ r ^ s * (torR d r).norm 0 u := by
  have hr' := zero_lt_one.trans_le hr
  apply HScale.Bd.norm_le
  rw [bd_torR_iff]
  refine (bd_torR_iff.mp hu.bd).dom_weight (one_le_wtR r) (by positivity) fun i => ?_
  rw [Real.rpow_zero, one_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hr' (le_wtR ..) hs) (norm_nonneg _)

lemma sharp (h : Matches K g P) (ha : P.S 0 (κ ^ b) a)
    (gain : K.Bd p (κ ^ b * P.R ^ (-P.gain / 2)))
    (val : ∀ z : ℋ H, K.g.Dom (a z) (κ ^ p)) (τ : ℝ) :
    K.g.Op T 0 T 0 (op τ a) (κ ^ p) := by
  suffices K.g.Op R 0 R 0 (op τ a) (κ ^ p) by
    simpa using to_plain this
  obtain ⟨_, _, hf⟩ := ha.op_bound τ 0
  rw [sub_zero] at hf
  refine Gauge.Op.of_control
    (hf.mono fun hf _ _ => hf.add)
    (hf.mono fun hf z _ => hf.smul z) ?_
  intro u hu
  refine ⟨(hf.and hu).mono (fun h => h.1.has h.2), ?_⟩
  obtain ⟨c, hc, hc'⟩ := Gauge.Dom.uniform (x := a) (a := fun _ => κ ^ p)
    (p := fun _ => True) (fun z _ => val z)
  obtain ⟨C, hC, hC'⟩ := ha.sharp τ 0 (c * |κ ^ p|) (by
    evt [hc'] with hb; simpa using hb.2)
  rw [sub_zero, zero_sub, ← neg_div] at hC'
  rw [h.gauge] at hC
  have v := (hC'.and hu).mono (fun h => h.1.2 u h.2)
  have w := (P.one_le_R.and hu).mono (fun h =>
    drop h.1 (s := -P.gain / 2) (by linarith only [P.gain_pos]) h.2)
  dominance! only [v, w, hc, hC, gain, P.one_le_R,
    show Ev (0 ≤ (R).norm (-P.gain / 2) u) from Ev.all (HScale.norm_nonneg ..)]

/-! ### Computing exact symbols and microsupport -/

variable {live live' : (ℋ (X d × X d)) → Prop} {f f' : ℋ (D d → D d)}

/-- PDO with principal symbol and microsupport constraint.
`f`: actual operator (on Sobolev inputs), `a`: principal symbol (meaning
up to remainder better by `P.gain`), `live`: predicate on phase space necessary
for non-flatness of the *actual symbol*, so we can infer microsupport preservation
under e.g. compositions (`chain`). -/
def Rep (K : Scale) (P : Plan d) (τ m b : ℝ) (f : ℋ (D d → D d))
    (a : ℋ (Symb d)) (live : (ℋ H) → Prop) : Prop :=
  ∃ q : ℋ (Symb d), P.S m (K.val ^ b) q ∧ P.S (m - P.gain) (K.val ^ b) (q - a) ∧
  (∀ z, ¬ live z → P.Flat q z) ∧
  (∀ {s : ℝ} {u : ℋ (D d)}, Ev ((torR d P.R).Has s u) → Ev (op τ q u = f u))

lemma Rep.weaken (h : Rep K P τ m b f a live') (w : ∀ z, live' z → live z) :
    Rep K P τ m b f a live := by
  obtain ⟨q, s, e, r, f⟩ := h
  exact ⟨q, s, e, fun z hz => r z (mt (w z) hz), f⟩

lemma Rep.of (ha : P.S m (κ ^ b) a) (hf : Ev (op τ a = f))
    (h : ∀ z, ¬ live z → P.Flat a z) :
    Rep K P τ m b f a live := by
  refine ⟨a, ha, ?_, h, fun _ => hf.mono fun h => congrFun h _⟩
  simp only [sub_self]
  exact .zero

lemma Rep.chain (h : Matches K g P) (ha : Rep K P τ m b f a live)
    (ha' : Rep K P τ n b' f' a' live') :
    Rep K P τ (m + n) (b + b') (f ∘ f') (a * a') (fun z => live z ∧ live' z) := by
  have hm : P.g.Dom (κ ^ b * κ ^ b') (κ ^ (b + b')) := by rw [h.gauge]; dominance only
  obtain ⟨q, s, e, r, o⟩ := ha
  obtain ⟨q', s', e', r', o'⟩ := ha'
  refine ⟨_, (s.comp s' τ).amp hm, ?_, ?_, ?_⟩
  · apply Plan.S.amp _ hm
    have x : P.S (m + n - P.gain) (κ ^ b * κ ^ b') (comp τ q q' - q * q') := by
      simpa [compRem, compTerm] using! s.compRem s' τ 1
    have y : P.S m (κ ^ b) a := by
      simpa using s.sub (e.order (by linarith only [P.gain_pos]))
    have v := (e.mul s').order (n := m + n - P.gain) (by linarith only)
    have w := (y.mul e').order (n := m + n - P.gain) (by linarith only)
    apply ((x.add v).add w).congr
    exact Ev.all (by intro; ring)
  · obtain ⟨_, v⟩ := high_s h s
    obtain ⟨_, w⟩ := high_s h s'
    intro z hz
    rcases not_and_or.mp hz with h|h
    · exact v.comp_flat_left w τ (r z h)
    · exact v.comp_flat_right w τ (r' z h)
  · intro k u hu
    evt [s.op_comp s' τ hu, o' hu, o (s'.op_has τ hu)] with h₁ h₂ h₃
    rw [h₁, h₃, h₂]
    rfl

lemma Rep.sub (ha : Rep K P τ m b f a live) (ha' : Rep K P τ m b f' a' live) :
    Rep K P τ m b (f - f') (a - a') live := by
  obtain ⟨q, s, e, r, o⟩ := ha
  obtain ⟨q', s', e', r', o'⟩ := ha'
  refine ⟨_, s.sub s', (e.sub e').congr (Ev.all (by intro; ring)),
    fun z h => (r z h).sub (r' z h), ?_⟩
  intro k u hu
  evt [s.op_sub_left s' τ hu, o hu, o' hu] with h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

lemma Rep.sharp_bound (h : Matches K g P) (ha : Rep K P τ 0 b f a live)
    (gain : K.Bd p (κ ^ b * P.R ^ (-P.gain / 2)))
    (val : ∀ z : ℋ H, K.g.Dom (a z) (κ ^ p)) :
    K.g.Op T 0 T 0 f (κ ^ p) := by
  obtain ⟨q, s, e, -, o⟩ := ha
  refine (sharp h s gain (fun z => ?_) τ).congr ?_
  · have w := e.val z
    simp only [h.gauge, Pi.sub_apply] at w
    dominance only [w, val z, gain, P.gain_pos, P.one_le_R, floor_le P z.2]
  · rw [Ev.forall_iff]
    intro u
    rw [Ev.imp_iff]
    intro hu
    apply o (s := 0)
    simpa only [torR_has]

lemma Rep.mask (h : Matches K g P) (ha : Rep K P τ m b f a live)
    {A : ℋ (Set (Z d))}
    (hw : ∀ k : ℋ (Z d), Ev (k ∈ A) → ∀ x : ℋ (X d), ¬ live (x, lat k))
    (s t : ℝ) :
    K.NeglOp T s T t (A.indicator ∘ f) ∧
    K.NeglOp T s T t (f ∘ A.indicator) := by
  obtain ⟨q, sym, -, w, o⟩ := ha
  obtain ⟨_, hq⟩ := high_s h sym
  have fl := fun k hk x => w _ (hw k hk x)
  constructor <;> apply negl_plain h <;> intro p <;> rw [← h.gauge]
  · have j : P.g.Op R s R t (A.indicator ∘ op τ q) (P.R ^ p) :=
      hq.indicator_op fl τ s t p
    apply j.congr
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro x hx
    exact (o hx).mono fun e => congrArg _ e
  · have j : P.g.Op R s R t (op τ q ∘ A.indicator) (P.R ^ p) :=
      hq.op_indicator fl τ s t p
    apply j.congr
    simp only [Ev.forall_iff, Ev.imp_iff, Function.comp_apply]
    intro x hx
    apply o (s := s)
    evt [hx] with hx
    exact (bd_torR_iff.mpr ((bd_torR_iff.mp hx.bd).dom (one_le_wtR _)
      (fun i => by by_cases h : i ∈ A <;> simp [h]))).has

lemma Rep.null (h : Matches K g P) (ha : Rep K P τ m b f a live)
    (ho : ∀ z, ¬ live z) (s t : ℝ) :
    K.NeglOp T s T t f := by
  simpa [Function.comp_def] using (ha.mask h (A := Set.univ) (fun _ _ _ => ho _) s t).1

/-! ### Spatial windows -/

def W (g : Grid d) (c : g.Cell) : Symb d := fun z => g.win c z.1

def windowOp (g : Grid d) (c : g.Cell) := mulD (g.window c)

lemma W_s (h : Matches K g P) (c : ℋ g.Cell) : P.S 0 (κ ^ (0 : ℝ)) (W g c) := by
  unfold W
  apply Plan.S.ofReal
  refine ⟨Ev.all (fun _ => g.win_per c), fun z => ?_⟩
  have v : P.g.Sym ⊤ (g.win c) z.1 g.res 1 := by
    refine ⟨.of_ev (.all (g.win_smooth _).contDiffAt), fun w _ _ => ?_⟩
    obtain ⟨C, hC, h⟩ := win_pds_le w
    apply Gauge.Dom.of_const (C := C)
    evt []
    rw [one_mul]
    exact (h ..).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)
  simpa only [Real.rpow_zero, mul_one] using
    ((v.liftLeft (y := z.2) (d := P.cap z.2 ∘ Sum.inr)).mask (m' := ⊤) (fun _ _ => trivial)).cost
      (c' := P.cap z.2) (by
        rintro (i|i)
        · rw [h.gauge]
          change K.g.Dom (g.res i) (P.L z.2 ^ P.δ i)
          dominance only [h.fine i, floor_le P z.2, P.one_le_R, P.delta_nn i]
        · exact .refl ..)

def Hits (g : ℋ (Grid d)) (c : ℋ g.Cell) (z : ℋ H) :=
  Ev (z.1 ∈ orbit (g.box (g.center c) 1))

lemma W_zero {c : ℋ g.Cell} {z : ℋ H} (h : ¬ Hits g c z) :
    Ev (W g c =ᶠ[nhds z] 0) := by
  evt [Ev.not_iff.mpr h] with hz
  have e := notMem_tsupport_iff_eventuallyEq.mp
    (show z.1 ∉ tsupport _ from fun h => hz (g.win_tsupp c h))
  exact (e.comp_tendsto continuous_fst.continuousAt).mono fun _ e => by
    simpa [W] using e

lemma W_rep (h : Matches K g P) (c : ℋ g.Cell) :
    Rep K P τ 0 0 (windowOp g c) (W g c) (Hits g c) :=
  .of (W_s h c)
    (Ev.all (funext (op_space τ (fun x => g.win c x))))
    (fun _ hz => .of_zero (W_zero hz))

/-! ### Freezing a symbol at a spatial center -/

def frozen (g : Grid d) (a : Symb d) (c : g.Cell) : Symb d :=
  fun z => a (g.center c, z.2)

def frozenOp (g : Grid d) (a : Symb d) (c : g.Cell) (u : D d) : D d :=
  fun k => a (g.center c, lat k) * u k

lemma op_frozen (τ : ℝ) (g : Grid d) (a : Symb d) (c : g.Cell) :
    op τ (frozen g a c) = frozenOp g a c :=
  funext (op_freq τ (fun ξ => a (g.center c, ξ)))

variable {c e : ℋ g.Cell}

lemma frozen_sym {z : ℋ H} {r : ℋ ℝ}
    (h : P.g.Sym ⊤ a (g.center c, z.2) (P.cap z.2) r) :
    P.g.Sym ⊤ (frozen g a c) z (P.cap z.2) r := by
  have split : (P.cap z.2 : ℋ (Letter d → ℝ)) =
      (fun [Cur] => Sum.elim (P.cap z.2 ∘ Sum.inl) (P.cap z.2 ∘ Sum.inr)) := by
    funext _ i; cases i <;> rfl
  rw [split] at h ⊢
  exact ((h.curryRight (n := ⊤) (fun _ _ => trivial)).liftRight (x := z.1)).mask
    (fun _ _ => trivial)

lemma frozen_s (ha : P.S m (κ ^ b) a) (c : ℋ g.Cell) :
    P.S m (κ ^ b) (frozen g a c) :=
  ⟨Ev.all (fun _ _ _ => rfl), fun _ => frozen_sym (ha.jet _)⟩

lemma frozen_rep (ha : P.S m (κ ^ b) a) (c : ℋ g.Cell) :
    Rep K P τ m b (frozenOp g a c) (frozen g a c) (fun z => ¬ P.Flat a (g.center c, z.2)) :=
  .of (frozen_s ha c) (Ev.all (op_frozen ..)) (fun _ h r => frozen_sym (not_not.mp h r))

lemma W_bound (K : Scale) (c : ℋ g.Cell) (z : ℋ H) :
    K.g.Dom (W g c z) 1 := by
  dominance only [show Ev (‖W g c z‖ ≤ 1) from Ev.all (by
    intro; simpa [W, abs_of_nonneg (g.win_nonneg c z.1)] using g.win_le_one c z.1)]

lemma W_variation (ha : P.S m (κ ^ b) a) (hs : Still K g a p) (c : ℋ g.Cell) (z : ℋ H) :
    K.g.Dom (W g c z * (a z - frozen g a c z)) (κ ^ p) := by
  by_cases h : Hits g c z
  · obtain ⟨k, hk⟩ := Ev.exists_iff.mp h
    have v := hs c (z.1 + step k) z.2 hk
    have w : Ev (a (z.1 + step k, z.2) = a z) := ha.per.mono fun h => h z.2 z.1 k
    have v' : K.g.Dom (a z - frozen g a c z) (κ ^ p) :=
      v.dom.congr (w.mono fun e => congrArg (· - _) e)
    dominance only [v', W_bound K c z]
  · have u : Ev (W g c z = 0) := (W_zero h).mono fun e => e.eq_of_nhds
    dominance only [u]

/-! ### Microsupport of the two blocks -/

/-- Microsupport constraint shared by both blocks and symmetric in row/column.
Necessary for non-flatness:
overlap of the two window boxes (allowing translates by periods), and non-flatness of the underlying
symbol somewhere among the test location and the cell centers. -/
def Live (g : ℋ (Grid d)) (P : Plan d) (c e : ℋ g.Cell) (a : ℋ (Symb d)) (z : ℋ H) :=
  Hits g c z ∧ Hits g e z ∧
    ¬ (P.Flat a z ∧ P.Flat a (g.center c, z.2) ∧ P.Flat a (g.center e, z.2))

def Near (g : Grid d) (c e : g.Cell) :=
  ∃ x, x ∈ orbit (g.box (g.center c) 1) ∧ x ∈ orbit (g.box (g.center e) 1)

lemma near_comm (g : Grid d) (c e : g.Cell) : Near g c e ↔ Near g e c :=
  exists_congr fun _ => and_comm

lemma near_box {g : Grid d} {c e : g.Cell} (h : Near g c e) :
    g.center e ∈ orbit (g.box (g.center c) 2) := by
  obtain ⟨x, ⟨k, hk⟩, ⟨l, hl⟩⟩ := h
  refine ⟨k - l, ?_⟩
  rw [step_sub, show (2 : ℝ) = 1 + 1 by norm_num]
  apply g.box_trans hk
  intro i
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [show g.center e i + (step k i - step l i) - (x i + step k i) =
    g.center e i - (x i + step l i) by ring]
  exact g.box_symm hl i

lemma dead_far (h : ¬ Ev (Near g c e)) (z : ℋ H) :
    ¬ Live g P c e a z :=
  fun v => h ((Ev.and v.1 v.2.1).mono fun p => ⟨_, p⟩)

variable {A : ℋ (Set g.Idx)}

lemma quiet_orbit (ha : P.S m (κ ^ b) a) (hq : Quiet g P a A)
    {k : ℋ (Z d)} (hk : Ev ((c, k) ∈ A)) (x : ℋ (X d))
    (hx : Ev (x ∈ orbit (g.box (g.center c) 2))) :
    P.Flat a (x, lat k) := by
  obtain ⟨i, hi⟩ := Ev.exists_iff.mp hx
  intro n
  have v := hq (c, k) hk (x + step i) hi n
  have v' : P.g.Sym ⊤ a ((x, lat k) + (step i, 0))
      (P.cap (lat k)) (P.L (lat k) ^ n) := by
    simpa only [Prod.mk_add_mk, add_zero] using v
  apply v'.translate.congr
  evt [ha.per] with h
  exact Filter.Eventually.of_forall (by
    rintro ⟨y, ξ⟩; simp only [Prod.mk_add_mk, add_zero]
    exact (h ξ y i).symm)

lemma dead_quiet (ha : P.S m (κ ^ b) a) (hq : Quiet g P a A)
    (k : ℋ (Z d)) (hk : Ev ((c, k) ∈ A)) (x : ℋ (X d)) :
    ¬ Live g P c e a (x, lat k) := by
  rintro ⟨hc, he, h⟩
  apply h
  refine ⟨quiet_orbit ha hq hk x ?_, hq (c, k) hk _ (Ev.all (g.box_self _ (by norm_num))),
    quiet_orbit ha hq hk _ ?_⟩
  · evt [show Ev _ from hc] with hc
    exact orbit_mono (g.box_mono _ (by norm_num : (1 : ℝ) ≤ 2)) hc
  · exact (Ev.and hc he).mono fun h => near_box ⟨_, h⟩

lemma Live.swap {z : ℋ H} (h : Live g P c e a z) : Live g P e c a z := by
  obtain ⟨hc, he, h⟩ := h
  exact ⟨he, hc, fun v => h ⟨v.1, v.2.2, v.2.1⟩⟩

/-! ### The two blocks -/

def sandwichBlock (g : Grid d) (τ : ℝ) (a : Symb d) (c e : g.Cell) :=
  windowOp g c ∘ op τ a ∘ windowOp g e

lemma sandwich_rep (h : Matches K g P) (ha : P.S m (κ ^ b) a)
    (τ : ℝ) (c e : ℋ g.Cell) :
    Rep K P τ m b (sandwichBlock g τ a c e) (W g c * (a * W g e)) (Live g P c e a) := by
  have r : Rep K P τ m b (op τ a) a (fun z => ¬ P.Flat a z) :=
    .of ha (Ev.all rfl) (fun _ => not_not.mp)
  have r := (W_rep h c).chain h (r.chain h (W_rep h e))
  rw [add_zero, add_zero, zero_add, zero_add] at r
  exact r.weaken fun _ ⟨hc, ha, he⟩ => ⟨hc, he, fun v => ha v.1⟩

def freezeBlock (g : Grid d) (a : Symb d) (c e : g.Cell) :=
  frozenOp g a c ∘ windowOp g c ∘ windowOp g e

lemma freeze_rep (h : Matches K g P) (ha : P.S m (κ ^ b) a)
    (τ : ℝ) (c e : ℋ g.Cell) :
    Rep K P τ m b (freezeBlock g a c e) (frozen g a c * (W g c * W g e))
      (Live g P c e a) := by
  have r := (frozen_rep (τ := τ) ha c).chain h ((W_rep h c).chain h (W_rep h e))
  simp only [add_zero] at r
  exact r.weaken fun _ ⟨ha, hc, he⟩ => ⟨hc, he, fun v => ha v.2.1⟩

/-- Uniform bound, negligible away from the near diagonal. -/
structure LocalOp (K : Scale) (g : ℋ (Grid d)) (s t : ℝ)
    (c e : ℋ g.Cell) (f : ℋ (D d → D d)) (p : ℝ) : Prop where
  bound : K.g.Op T s T t f (K.val ^ p)
  far : ¬ Ev (Near g c e) → K.NeglOp T s T t f

lemma LocalOp.of (h : K.NeglOp T s T t f) : LocalOp K g s t c e f p :=
  ⟨h p, fun _ => h⟩

/-- Block of the freezing error: small (since principal symbol small) and near-diagonal. -/
lemma error_bound (h : Matches K g P) (ha : P.S 0 (κ ^ b) a)
    (gain : K.Bd p (κ ^ b * P.R ^ (-P.gain / 2)))
    (hs : Still K g a p) (τ : ℝ) (c e : ℋ g.Cell) :
    LocalOp K g 0 0 c e (sandwichBlock g τ a c e - freezeBlock g a c e) p := by
  have r := (sandwich_rep h ha τ c e).sub (freeze_rep h ha τ c e)
  refine ⟨r.sharp_bound h gain ?_, fun far => r.null h (dead_far far) 0 0⟩
  intro z
  simp only [Pi.sub_apply, Pi.mul_apply]
  have v : K.g.Dom (W g e z * (W g c z * (a z - frozen g a c z))) (κ ^ p) := by
    dominance only [W_bound K e z, W_variation ha hs c z]
  exact v.congr (Ev.all (by intro; ring))

end Scalar

/-! ### Schur across cells -/

lemma res_dom (h : Matches K g P) (i : Fin d) : K.g.Dom (g.res i) P.R := by
  dominance only [h.fine i, P.delta_lt i, P.one_le_R]

set_option backward.isDefEq.respectTransparency.types false in
lemma card_modt (h : Matches K g P) : K.Modt (fun [Cur] => (Fintype.card g.Cell : ℝ)) := by
  obtain ⟨_, -, hr⟩ := h.growth
  have v : K.g.Dom (Fintype.card g.Cell : ℋ ℝ) (P.R ^ d) := by
    simpa [card_cell, res, Finset.prod_map_toList] using
      Gauge.Dom.list_prod Finset.univ.toList (fun i _ => res_dom h i)
  dominance only [v, hr]

/-- Schur test across spatial cells: no loss summing near-diagonal operators,
as each cell has only O(1) neighbors. -/
lemma cell_op (h : Matches K g P) {f : ℋ (g.Cell → g.Cell → D d → D d)}
    (hf : ∀ c e : ℋ g.Cell, LocalOp K g s t c e (f c e) p) :
    K.g.Op ((T).pi g.Cell) s ((T).pi g.Cell) t
      (fun u c => ∑ e, f c e (u e)) (κ ^ p) := by
  classical
  obtain ⟨b, hb⟩ := card_modt h
  let w : ℋ (g.Cell → g.Cell → ℝ) := fun c e =>
    |κ ^ (p - b)| + if Near g c e then |κ ^ p| else 0
  have row (c : ℋ g.Cell) : K.g.Dom (∑ e, |w c e|) (κ ^ p) := by
    have hs : Ev ((∑ e, |w c e|) ≤
        Fintype.card g.Cell * |κ ^ (p - b)| + (1 + 2 * 2) ^ d * |κ ^ p|) := by
      evt []
      have hw (e) : 0 ≤ w c e := by dsimp [w]; split <;> positivity
      simp only [abs_of_nonneg (hw _)]
      simp only [w, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      gcongr
      exact g.card_center_box _ (by norm_num) _ (fun _ he => near_box (Finset.mem_filter.mp he).2)
    dominance only [hs, hb,
      show Ev (0 ≤ ∑ e, |w c e|) from Ev.all (by intro; positivity)]
  refine Gauge.Op.schur ?_ row ?_
  · intro c e
    by_cases hn : Ev (Near g c e)
    · apply (hf c e).bound.mono
      have : Ev (w c e = |κ ^ (p - b)| + |κ ^ p|) :=
        hn.mono fun h => by simp [w, h]
      dominance only [this]
    · apply ((hf c e).far hn (p - b)).mono
      have : Ev (w c e = |κ ^ (p - b)|) :=
        (Ev.not_iff.mpr hn).mono fun h => by simp [w, h]
      dominance only [this]
  · intro e
    apply (row e).congr
    evt []
    exact Finset.sum_congr rfl (fun c _ => by dsimp [w]; rw [near_comm])

variable {I J : Type} [Fintype I] [Fintype J]

lemma ev_all {q : ℋ (I → Prop)} : Ev (∀ i, q i) ↔ ∀ i, Ev (q i) :=
  Filter.eventually_all

def row {g : Grid d} (u : g.Coeff) (c : g.Cell) : D d := fun k => u (c, k)

section
variable {g : Grid d} {u : g.Coeff}

lemma row_bd {r : ℝ} :
    g.scale.Bd s u r ↔ ((T).pi g.Cell).Bd s (row u) r :=
  ⟨fun h => ⟨h.toSq, fun _ => trivial⟩, fun h => ⟨h.toSq, trivial⟩⟩

lemma row_has (h : g.scale.Has s u) : ((T).pi g.Cell).Has s (row u) :=
  (row_bd.mp h.bd).has

lemma reshape {f : (g.Cell → D d) → g.Cell → D d} {C : ℝ}
    (hf : ((T).pi g.Cell).Op s ((T).pi g.Cell) t f C) :
    g.scale.Op s g.scale t (fun u z => f (row u) z.1 z.2) C := by
  let join (v : g.Cell → D d) (z : g.Idx) := v z.1 z.2
  exact ⟨fun hx hy => congrArg join (hf.add (row_has hx) (row_has hy)),
    fun z _ hx => congrArg join (hf.smul z (row_has hx)),
    fun hx => row_bd.mpr (hf.bd (row_bd.mp hx))⟩

end

abbrev Family (g : Grid d) (I J : Type) := I → J → g.Cell → g.Cell → D d → D d
abbrev MapV (g : Grid d) (I J : Type) := (J → g.Coeff) → I → g.Coeff

variable {F F' : ℋ (MapV g I J)} {f f' : ℋ (Family g I J)}

/-- Operator is assembled from these blocks (on Sobolev inputs). -/
def Parts (g : ℋ (Grid d)) (F : ℋ (MapV g I J)) (f : ℋ (Family g I J)) :=
  ∀ s, Ev (∀ u, (g.scale.pi J).Has s u → ∀ i c,
    row (F u i) c = ∑ j, ∑ e, f i j c e (row (u j) e))

/-- Assemble an operator bound from block bounds with off-diagonal negligibility. -/
lemma Parts.bound (h : Matches K g P) (parts : Parts g F f)
    (hf : ∀ i j, ∀ c e : ℋ g.Cell, LocalOp K g s t c e (f i j c e) p) :
    K.g.Op (g.scale.pi J) s (g.scale.pi I) t F (κ ^ p) := by
  have block (i : I) (j : J) : K.g.Op g.scale s g.scale t
      (fun u z => (∑ e, f i j z.1 e (row u e)) z.2) (κ ^ p) := by
    obtain ⟨C, hC, op⟩ := cell_op h (hf i j)
    exact ⟨C, hC, op.mono fun h => reshape h⟩
  apply (PDO.Impl.fixed_op block).congr
  evt [parts s] with eq
  intro u hu
  funext i z
  rw [Finset.sum_apply]
  exact (by simpa only [Finset.sum_apply] using! congrFun (eq u hu i z.1).symm z.2)

section
omit [Fintype I]

lemma Parts.sub (h : Parts g F f) (h' : Parts g F' f') : Parts g (F - F') (f - f') := by
  intro s
  evt [h s, h' s] with e e'
  intro u hu i c
  change row (F u i) c - row (F' u i) c = _
  simp only [e u hu, e' u hu, Pi.sub_apply, Finset.sum_sub_distrib]

def fiberSet {g : Grid d} (A : Set g.Idx) (c : g.Cell) := {k | (c, k) ∈ A}

lemma row_mask {g : Grid d} (A : Set g.Idx) (u : I → g.Coeff) (i : I) (c : g.Cell) :
    row (g.maskV A u i) c = (fiberSet A c).indicator (row (u i) c) := by
  funext k
  by_cases h : (c, k) ∈ A <;> simp [row, maskV, mask, fiberSet, h]

lemma Parts.mask_left (h : Parts g F f) (A : ℋ (Set g.Idx)) :
    Parts g (g.maskV A ∘ F) (fun i j c e => (fiberSet A c).indicator ∘ f i j c e) := by
  intro s
  evt [h s] with he
  intro u hu i c
  rw [Function.comp_apply, row_mask, he u hu]
  funext k
  by_cases hk : k ∈ fiberSet A c <;> simp [hk]

lemma Parts.mask_right (h : Parts g F f) (A : ℋ (Set g.Idx)) :
    Parts g (F ∘ g.maskV A) (fun i j c e => f i j c e ∘ (fiberSet A e).indicator) := by
  intro s
  evt [h s] with he
  intro u hu i c
  rw [Function.comp_apply, he _ ((g.maskV_op ..).has hu)]
  simp only [row_mask, Function.comp_apply]

end

variable {a : ℋ (Symb d (Matrix I J ℂ))} {A : ℋ (Set g.Idx)}

/-- On quiet tiles, block microsupport at tile frequency is entirely excluded
(`dead_quiet`), whether applied to a row or a column.
Thus masking to such tiles kills the operator in either slot (`Rep.mask` per block). -/
lemma Parts.leak (h : Matches K g P) (parts : Parts g F f)
    (ha : P.S m (κ ^ b) a) (hq : Quiet g P a A) (τ : ℝ)
    (r : ∀ i j, ∀ c e : ℋ g.Cell, ∃ principal, Rep K P τ m b (f i j c e)
      principal (Live g P c e (entry a i j))) :
    Leak K g A F := by
  have q (i : I) (j : J) : Quiet g P (entry a i j) A :=
    fun t ht x hx => (hq t ht x hx).entry i j
  constructor
  · intro s t p
    apply (parts.mask_left A).bound h
    intro i j c e
    obtain ⟨_, r⟩ := r i j c e
    exact .of (r.mask h (A := fiberSet A c)
      (dead_quiet (ha.entry i j) (q i j)) s t).1
  · intro s t p
    apply (parts.mask_right A).bound h
    intro i j c e
    obtain ⟨_, r⟩ := r i j c e
    exact .of (r.mask h (A := fiberSet A e)
      (fun k hk x hz => dead_quiet (ha.entry i j) (q i j) k hk x hz.swap) s t).2

/-! ### Identifying the blocks -/

def Acts (τ : ℝ) (a : Symb d (Matrix I J ℂ)) (s t : ℝ) : Prop :=
  ∀ i j, ∃ C, (T).Op s T t (op τ (entry a i j)) C

lemma acts (h : Matches K g P) (ha : P.S m (κ ^ b) a) (τ s : ℝ) :
    Ev (Acts τ a s (s - m)) :=
  ev_all.mpr fun i => ev_all.mpr fun j => op_ev h (ha.entry i j) τ s

section
variable {g : Grid d} {a : Symb d (Matrix I J ℂ)}
variable {u : J → g.Coeff}

lemma window_has {v : D d} (c : g.Cell) (hv : (T).Has s v) :
    (T).Has s (windowOp g c v) :=
  (row_has (g.pack_has hv)).eval c

lemma window_sum {B : Type} [Fintype B] {v : B → D d} {c : g.Cell}
    (hv : ∀ j, (T).Has s (v j)) :
    windowOp g c (∑ j, v j) = ∑ j, windowOp g c (v j) := by
  obtain ⟨_, h⟩ := g.pack_op s
  have e := h.sum (p := Finset.univ) (fun j _ => hv j)
  funext k
  simpa only [Finset.sum_apply] using! congrFun e (c, k)

lemma unpack_eq (v : g.Coeff) :
    g.unpack v = ∑ c, windowOp g c (row v c) := rfl

omit [Fintype I] in
lemma freeze_eq (i : I) (c : g.Cell) :
    row (g.freezeM a u i) c = ∑ j, frozenOp g (entry a i j) c (row (u j) c) := by
  funext k; rw [Finset.sum_apply]; rfl

lemma Acts.op_has (h : Acts τ a s t) (hu : (g.scale.pi J).Has s u) :
    ((T).pi I).Has t (opM τ a (g.unpackV u)) := by
  rw [HScale.pi_has_finite]
  intro i
  exact HScale.has_sum fun j _ => (h i j).choose_spec.has (g.unpack_has (hu.eval j))

lemma project_eq (hu : (g.scale.pi J).Has s u) (j : J) (c : g.Cell) :
    row (g.project u j) c = ∑ e, windowOp g c (windowOp g e (row (u j) e)) :=
  window_sum fun e => window_has e ((row_has (hu.eval j)).eval e)

omit [Fintype I] in
lemma sandwich_expand (h : Acts τ a s t) (hu : (g.scale.pi J).Has s u)
    (i : I) (c : g.Cell) :
    row (g.sandwich τ a u i) c =
      ∑ j, ∑ e, sandwichBlock g τ (entry a i j) c e (row (u j) e) := by
  refine (window_sum (c := c)
    (fun j => (h i j).choose_spec.has (g.unpack_has (hu.eval j)))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨_, ho⟩ := h i j
  have w (e : g.Cell) := window_has e ((row_has (hu.eval j)).eval e)
  rw [unpack_eq, ho.sum (fun e _ => w e)]
  exact window_sum fun e => ho.has (w e)

end

lemma sandwich_parts (h : Matches K g P) (ha : P.S m (κ ^ b) a) (τ : ℝ) :
    Parts g (g.sandwich τ a) (fun i j => sandwichBlock g τ (entry a i j)) :=
  fun s => (acts h ha τ s).mono fun w _ hu => sandwich_expand w hu

omit [Fintype I] in
lemma freeze_parts :
    Parts g (g.freezeM a ∘ g.project) (fun i j => freezeBlock g (entry a i j)) := by
  intro s
  evt []
  intro u hu i c
  rw [Function.comp_apply, freeze_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [project_eq hu]
  funext k
  rw [frozenOp, Finset.sum_apply, Finset.mul_sum, Finset.sum_apply]
  rfl

/-! ### For return to the original scale -/

lemma pack_poly (h : Matches K g P) (s : ℝ) (ι : Type) [Fintype ι] :
    ∃ b : ℝ, K.g.Op ((T).pi ι) s (g.scale.pi ι) s g.packV (κ ^ b) ∧
      K.g.Op (g.scale.pi ι) s ((T).pi ι) s g.unpackV (κ ^ b) := by
  obtain ⟨r, -, hr⟩ := h.growth
  have w : K.g.Dom (P.R ^ |s|) (κ ^ (r * |s|)) := by dominance only [hr, P.one_le_R]
  exact ⟨_, (packV_op_poly g P.one_le_R (res_dom h) s).mono w,
    (unpackV_op_poly g P.one_le_R (res_dom h) s).mono w⟩

lemma pack_zero :
    K.g.Op ((T).pi I) 0 (g.scale.pi I) 0 g.packV 1 :=
  ⟨_, .refl .., Ev.all g.packV_op_zero⟩

lemma pack_modt {u : ℋ (I → D d)} (hu : K.ModtH ((T).pi I) 0 u)
    (g : ℋ (Grid d)) :
    K.ModtH (g.scale.pi I) 0 (g.packV u) := by
  obtain ⟨b, hb⟩ := hu
  refine ⟨b, ?_⟩
  simpa [Scale.BdH] using (pack_zero (g := g)).control hb.control

/-! ### Packaging leakage and a bound -/

local notation "U" => g.scale.pi J
local notation "V" => g.scale.pi I

omit [Fintype I] in
lemma mask_plus (g : Grid d) (A : Set g.Idx) (v : I → g.Coeff) :
    g.maskV A v + g.maskV Aᶜ v = v := by
  funext i z
  by_cases h : z ∈ A <;> simp [maskV, mask, h]

lemma pair_dom (hf : K.g.Op U 0 V 0 F (κ ^ p))
    {u : ℋ (J → g.Coeff)} {v : ℋ (I → g.Coeff)}
    (hu : Ev ((U).Has 0 u)) (hv : Ev ((V).Has 0 v)) :
    K.g.Dom ((V).pair v (F u)) (κ ^ p * ((U).norm 0 u * (V).norm 0 v)) := by
  have hv' := (hv.and (hf.has hu)).mono fun h =>
    h.1.pair_norm_le (by simpa using h.2 : (V).Has (-0) (F u))
  simp only [neg_zero] at hv'
  dominance! only [hv', hf.norm hu]

lemma mask_bd {w : ℋ (I → g.Coeff)} (hw : K.BdH V 0 b w)
    (A : ℋ (Set g.Idx)) : K.BdH V 0 b (g.maskV A w) := by
  have h : K.g.Op V 0 V 0 (g.maskV A) 1 := ⟨_, .refl .., Ev.all (g.maskV_op ..)⟩
  simpa [Scale.BdH] using h.control hw.control

end Block
end

-- end internal

/-! ## Main theorems -/

public section

open MeasureTheory
open scoped ContDiff

open Block -- internal

open Torus PDO
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {K : Scale} {g : ℋ (Grid d)} {P : Plan d}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "T" => HScale.pi (tor d)
local notation "H" => g.scale.pi

/-! ### Leakage -/

namespace Matches

variable {a : ℋ (Symb d (Matrix ι κ ℂ))} {m b : ℝ} {A : ℋ (Set g.Idx)}

/-- Packed operator has negligible leakage from and to quiet tiles. -/
theorem leak_sandwich (h : Matches K g P) (ha : P.S m (K.val ^ b) a)
    (hq : Quiet g P a A) (τ : ℝ) :
    Leak K g A (g.sandwich τ a) := /-impl-/
  (sandwich_parts h ha τ).leak h ha hq τ (fun i j c e =>
    ⟨_, sandwich_rep h (ha.entry i j) τ c e⟩)

/-- Likewise for symbol sampling after frame projection. -/
theorem leak_freeze_project (h : Matches K g P) (ha : P.S m (K.val ^ b) a)
    (hq : Quiet g P a A) :
    Leak K g A (g.freezeM a ∘ g.project) := /-impl-/
  freeze_parts.leak h ha hq 0 (fun i j c e =>
    ⟨_, freeze_rep h (ha.entry i j) 0 c e⟩)

/-- Observation on quiet tiles after operator is negligible. -/
theorem quiet_pack (h : Matches K g P) (ha : P.S m (K.val ^ b) a)
    (hq : Quiet g P a A) (τ s t : ℝ) :
    K.NeglOp (T κ) s (H ι) t (g.maskV A ∘ g.packV ∘ opM τ a) := /-impl-/ by
  obtain ⟨_, hp, _⟩ := pack_poly h s κ
  intro p
  apply (((h.leak_sandwich ha hq τ).left s t).comp hp p).congr
  evt []
  intro u hu
  simp only [Function.comp_apply, sandwich, g.unpackV_packV hu.reg]

/-- Applying operator to quiet tiles is negligible. -/
theorem quiet_unpack (h : Matches K g P) (ha : P.S m (K.val ^ b) a)
    (hq : Quiet g P a A) (τ s t : ℝ) :
    K.NeglOp (H κ) s (T ι) t (opM τ a ∘ g.unpackV ∘ g.maskV A) := /-impl-/ by
  obtain ⟨_, _, hp⟩ := pack_poly h t ι
  intro p
  apply (((h.leak_sandwich ha hq τ).right s t).postcomp hp p).congr
  evt [acts h ha τ s] with w
  intro u hu
  exact g.unpackV_packV (w.op_has ((g.maskV_op ..).has hu)).reg

/-! ### Freezing -/

variable {p : ℝ}

/-- Intertwining, pack side, on tile arrays. -/
theorem freeze_left (h : Matches K g P) (ha : P.S 0 (K.val ^ b) a)
    (hg : K.Bd p (K.val ^ b * P.R ^ (-P.gain / 2))) (hs : Still K g a p) (τ : ℝ) :
    K.g.Op (H κ) 0 (H ι) 0 (g.sandwich τ a - g.freezeM a ∘ g.project) (K.val ^ p) := /-impl-/ by
  apply ((sandwich_parts h ha τ).sub freeze_parts).bound h
  intro i j c e
  refine error_bound h (ha.entry i j) hg ?_ τ c e
  intro c x ξ hx
  have w : Ev (‖entry a i j (x, ξ) - entry a i j (g.center c, ξ)‖ ≤
      ‖a (x, ξ) - a (g.center c, ξ)‖) :=
    Ev.all (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j)
      (a (x, ξ) - a (g.center c, ξ)))
  dominance only [w, hs c x ξ hx]

/-- Frame-transform intertwining estimate. Small spatial variation makes the
packed action close to symbol sampling; `hg` also required for the PDO error. -/
theorem freeze_pack (h : Matches K g P) (ha : P.S 0 (K.val ^ b) a)
    (hg : K.Bd p (K.val ^ b * P.R ^ (-P.gain / 2))) (hs : Still K g a p) (τ : ℝ) :
    K.g.Op (T κ) 0 (H ι) 0 (g.packV ∘ opM τ a - g.freezeM a ∘ g.packV) (K.val ^ p) := /-impl-/ by
  have w := (h.freeze_left ha hg hs τ).comp pack_zero
  simp only [mul_one] at w
  apply w.congr
  evt []
  intro u hu
  simp only [Function.comp_apply, Pi.sub_apply, sandwich, project,
    g.unpackV_packV hu.reg]

end Matches

/-! ### Combining -/

variable {A : ℋ (Set g.Idx)} {f f' : ℋ ((κ → g.Coeff) → ι → g.Coeff)}

theorem Leak.sub (hf : Leak K g A f) (hf' : Leak K g A f') : Leak K g A (f - f') := /-impl-/ by
  constructor
  · intro s t b
    apply (((hf.left s t).sub (hf'.left s t)) b).congr
    evt []
    intro u _
    funext i z
    by_cases h : z ∈ A <;> simp [maskV, mask, h]
  · exact fun s t => (hf.right s t).sub (hf'.right s t)

/-- For an operator with negligible leakage, localize pairing against local norms. -/
theorem Leak.pair (hf : Leak K g A f) {p : ℝ} (hb : K.g.Op (H κ) 0 (H ι) 0 f (K.val ^ p))
    {u : ℋ (κ → g.Coeff)} {v : ℋ (ι → g.Coeff)}
    (hu : K.ModtH (H κ) 0 u) (hv : K.ModtH (H ι) 0 v) (b : ℝ) :
    K.g.Dom ((H ι).pair v (f u)) (K.val ^ p *
      ((H κ).norm 0 (g.maskV Aᶜ u) * (H ι).norm 0 (g.maskV Aᶜ v)) + K.val ^ b) := /-impl-/ by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  have hx' := mask_bd hx Aᶜ
  have hy' := mask_bd hy Aᶜ
  have e : Ev ((H ι).pair v (f u) =
      (H ι).pair v (f (g.maskV A u)) +
      ((H ι).pair v (g.maskV A (f (g.maskV Aᶜ u))) +
        (H ι).pair (g.maskV Aᶜ v) (f (g.maskV Aᶜ u)))) := by
    obtain ⟨_, _, op⟩ := hb
    evt [op, (mask_bd hx A).has, (mask_bd hy A).has, hx'.has, hy'.has, hy.has] with
      op hu hv hu' hv' hv₀
    have v₁ := op.has hu
    have v₂ := op.has hu'
    rw [← g.pair_maskV,
        ← hv.pair_add_left hv' (by simpa using v₂), mask_plus,
        ← hv₀.pair_add_right (by simpa using v₁) (by simpa using v₂),
        ← op.add hu hu', mask_plus]
  have r := pair_dom (hf.right 0 0 (b - x - y)) hx.has hy.has
  have l := pair_dom (hf.left 0 0 (b - x - y)) hx'.has hy.has
  have z := pair_dom hb hx'.has hy'.has
  simp only [Function.comp_apply] at r l
  dominance! only [r, l, z, e, hx.norm, hy.norm, hx'.norm,
    show Ev (0 ≤ (H κ).norm 0 (g.maskV Aᶜ u)) from Ev.all (HScale.norm_nonneg ..),
    show Ev (0 ≤ (H ι).norm 0 (g.maskV Aᶜ v)) from Ev.all (HScale.norm_nonneg ..)]

/-! ### Pairings after analysis -/

namespace Matches
variable {a : ℋ (Symb d (Matrix ι κ ℂ))} {p b : ℝ}

/-- Localized frame-transform intertwining estimate, testing against
an arbitrary tile array. If both inputs have moderate L², pairing is bounded by
freezing price `K^p` times both non-quiet norms, plus `K^c` (`c` arbitrary), in `Dom`. -/
theorem freeze_pack_pair (h : Matches K g P) (ha : P.S 0 (K.val ^ b) a)
    (hg : K.Bd p (K.val ^ b * P.R ^ (-P.gain / 2))) (hs : Still K g a p)
    (hq : Quiet g P a A)
    {u : ℋ (κ → D d)} {v : ℋ (ι → g.Coeff)}
    (hu : K.ModtH (T κ) 0 u) (hv : K.ModtH (H ι) 0 v) (τ c : ℝ) :
    K.g.Dom ((H ι).pair v (g.packV (opM τ a u) - g.freezeM a (g.packV u)))
      (K.val ^ p * ((H κ).norm 0 (g.maskV Aᶜ (g.packV u)) *
        (H ι).norm 0 (g.maskV Aᶜ v)) + K.val ^ c) := /-impl-/ by
  apply (((h.leak_sandwich ha hq τ).sub (h.leak_freeze_project ha hq)).pair
    (h.freeze_left ha hg hs τ) (pack_modt hu g) hv c).congr
  obtain ⟨_, hu⟩ := hu
  evt [hu.has] with hu
  simp only [Pi.sub_apply, Function.comp_apply, sandwich, project,
    g.unpackV_packV hu.reg]

end Matches

/-- The spatial variation hypothesis follows from derivative bounds. -/
theorem still_of_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℋ (Symb d E)} {p : ℝ} (ha : Ev (Differentiable ℝ a))
    (h : ∀ z : ℋ (X d × X d), ∀ i : Fin d,
      K.g.Dom (pd (.inl i) a z) (K.val ^ p * g.res i)) : Still K g a p := /-impl-/ by
  intro c x ξ hx
  apply Scale.Bd.of_dom
  apply Gauge.dom_segment_coord
  intro z _
  refine ⟨ha.mono (fun d => d z), ?_⟩
  rintro (i|i)
  · change K.g.Dom ((x i - g.center c i) • pd (.inl i) a z) _
    have v : Ev (g.res i * |x i - g.center c i| ≤ 2 * Real.pi * 1) :=
      hx.mono fun h => h i
    dominance only [v, h z i, show Ev (0 ≤ g.res i) from Ev.all (Nat.cast_nonneg _)]
  · simp only [Axes.coord_inr, Prod.snd_sub, sub_self, map_zero, zero_smul]
    dominance only

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid
