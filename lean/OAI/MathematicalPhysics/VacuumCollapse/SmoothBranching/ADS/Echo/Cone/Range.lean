module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone.Wigner
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The light-cone relation at echo resolution

In the echo cone lemma (ADS) we find input/output pairs
of packet frequencies in the light-cone relation. Thus if the input
obeys the echo rule so does the output.

Cases:
* We can copy the certificate up to box error.
* Totally core, where we just need low time frequency if the input
  has low time frequency.
* We track an exact normal to the cone, up to box errors.

We also define the frequency link coming from the kernel, with its
light-cone anchor. Passing from link to relation is the job of the
geometric estimates. Here we prove this passage in core cases
and reduce it in the remaining case to a geometric normal form
(`Prism`), using wavefront calculus and the Wigner argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc Box Wave Rays

set_option genSizeOf false
set_option genInjectivity false

section Geometry
open scoped KArith.Vector

variable [Zoom]

/-- Polynomial defining function of cone (in embedding variables). -/
def cone (x y : KESU) : K := K.cos (x.1 - y.1) - x.2.1 ⬝ᵥ y.2.1

theorem cone_symm (x y : KESU) : cone x y = cone y x := by
  unfold cone
  rw [← neg_sub y.1, K.cos_neg, dotProduct_comm]

abbrev Duo := Patch × Patch

structure Cell where
  L : K → K
  p : ℝ
  x : KESU
  y : KESU
  width : Width L
  pos : 0 < p

namespace Cell

variable (c : Cell)

/-- Large disc of pair coordinates. -/
def range : Set Duo := disc (-c.p) 0

def X (w : Duo) : KESU := chart c.L c.p c.x w.1
def Y (w : Duo) : KESU := chart c.L c.p c.y w.2
def τ (w : Duo) : K := (c.X w).1 - (c.Y w).1
def F (w : Duo) : K := cone (c.X w) (c.Y w)

/-- Cone relation at box resolution, output on left. -/
inductive Route (ξ η : Patch) : Prop where
  | copy : c.x = c.y → Price 0 (ξ - η) → Route ξ η
  | core : Core c.L c.x → Core c.L c.y →
      (Price 0 η.1 → Price 0 ξ.1) → Route ξ η
  | normal {w : Duo} {a : K} : Price 0 w → c.F w = 0 →
      (∀ v ∈ tile Duo, Price 0 (pairZ (ξ, -η) v - a * difZ c.F w v)) → Route ξ η

/-- Geometric conditions in any link. The anchor fixes
a branch, and if boxes coincide we use the same chart. -/
structure Anchor (w : Duo) : Prop where
  tile : Price 0 w
  cone : c.F w = 0
  side : c.τ w ≠ 0
  short : |c.τ w| ≤ 2
  agree : Adj c.L c.p c.x c.y → c.x = c.y

def OneSide : Prop :=
  ∀ w ∈ tile Duo, c.F w = 0 →
    ∀ w' ∈ tile Duo, c.F w' = 0 → 0 ≤ c.τ w * c.τ w'

/-- Kernel frequency link. `H` can separate time branches; we require
it trivial if this isn't necessary on our patch pair. -/
def Link (ξ η : Patch) : Prop :=
  (∃ w, c.Anchor w) ∧
  ∃ (ψ H : K → KC) (a : K), Profile ψ ∧ Lifts H ∧
    (c.OneSide → ∀ t, H t = 1) ∧
    WF (fun w => H (c.τ w) * ψ (a * c.F w)) (ξ, -η)

end Cell

/-- Frequency cost, forgetting rim normal, or spatial in core. -/
structure Cost (L : K → K) (p : ℝ) (x : KESU) (q : ℝ) (ξ : Patch) : Prop where
  core : Core L x → Price q ξ.1
  polar : ¬ Core L x → Price q (mute L p x ξ)

omit [Zoom] in
theorem absorb {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] [PriceFinite A]
    {x : A} {p q : ℝ} (hp : 0 < p)
    (h : ∀ r, Price r x → Price (min q (r+p)) x) : Price q x := by
  by_cases hz : x = 0
  · rw [hz]; exact .zero
  obtain ⟨_, hr⟩ := exists_exact hz
  exact hr.price_iff.mpr ((min_le_iff.mp ((h _ hr.price).le hr.low)).resolve_right
    (not_le.mpr (lt_add_of_pos_right _ hp)))

section Cost

variable {L : K → K} {p q r : ℝ} {x y : KESU} {ξ η : Patch}

theorem Cost.mono (h : Cost L p x q ξ) (hl : r ≤ q) : Cost L p x r ξ :=
  ⟨fun g => (h.core g).mono hl, fun g => (h.polar g).mono hl⟩

theorem Cost.also (h : Cost L p x q ξ) (d : Price q (η - ξ)) :
    Cost L p x q η := by
  refine ⟨fun g => (h.core g).also d.1, fun g => (h.polar g).also ?_⟩
  unfold mute
  split
  · exact ⟨Price.zero.sub .zero, d.2⟩
  · exact d

theorem cost_core (hx : Core L x) : Cost L p x q ξ ↔ Price q ξ.1 :=
  ⟨(·.core hx), fun h => ⟨fun _ => h, fun g => (g hx).elim⟩⟩

theorem cost_polar (hx : ¬ Core L x) : Cost L p x q ξ ↔ Price q (mute L p x ξ) :=
  ⟨(·.polar hx), fun h => ⟨fun g => (hx g).elim, fun _ => h⟩⟩

variable (hL : Width L) (hp : 0 < p)
include hL hp

theorem unmute (hx : Core L x) (ξ : Patch) : mute L p x ξ = ξ :=
  ite_eq_right (fun g => g.not_core hL hp hx)

theorem Cost.slide (h : Cost L p x q ξ) (a : Adj L p x y)
    (d : Price q (mute L p y η - mute L p x ξ)) :
    Cost L p y q η := by
  by_cases hx : Core L x
  · have hy := a.core_right hL hp hx
    rw [unmute hL hp hx, unmute hL hp hy] at d
    exact (cost_core hy).mpr ((h.core hx).also d.1)
  · exact (cost_polar (a.polar_right hL hp hx)).mpr ((h.polar hx).also d)

variable [ChartTheory] {b : Cov}

theorem price_mute_pull (hb : Tan x b) :
    Price q (mute L p x (pull L p x b)) ↔ Price (q-p) (view L p x b) := by
  rw [← dual_pull hL hp hb, price_dual_iff hL hp, sub_add_cancel]

theorem cost_pull (hb : Null x b) :
    Cost L p x q (pull L p x b) ↔ Price (q-p) (view L p x b) := by
  by_cases hx : Core L x
  · rw [cost_core hx, ← unmute hL hp hx (pull L p x b), mute_pull hL hp,
      hb.price_view_core_iff hx, readout, view_core hx, ite_eq_left hx]
    change Price q (mon p * -(L x.1 * b.1)) ↔ _
    constructor <;> intro h <;> zprice [h]
  · rw [cost_polar hx, price_mute_pull hL hp hb.tan]

variable {u : Patch}
local notation "X" => chart L p x

theorem muted_error (hu : Price 0 u) (hb : Tan (X u) b)
    (h : Price q (view L p (X u) b)) :
    Price (q+p+p) (mute L p x (freqAt X u b) -
      mute L p (X u) (pull L p (X u) b)) := by
  have h' := (price_mute_pull (q := q+p) hL hp hb).mpr (by rwa [add_sub_cancel_right])
  have e := adj_muted hL hp (adj_chart hL hp hu) hb h'
  rwa [(chart_lens hL hp x).left_tile hu] at e

theorem cost_freqAt (hu : Price 0 u) (hb : Null (X u) b) :
    Cost L p x q (freqAt X u b) ↔ Price (q-p) (view L p (X u) b) := by
  have a : Adj L p x (X u) := adj_chart hL hp hu
  constructor
  · intro h
    refine absorb hp ?_
    intro r hr
    let s := min (q-p) (r+p) + p
    have hlo : s ≤ q := le_sub_iff_add_le.mp (min_le_left ..)
    have e := muted_error hL hp hu hb.tan hr
    have hh := (h.mono hlo).slide hL hp a (e.sub_symm.mono
      (add_le_add_left (min_le_right ..) _))
    simpa only [s, add_sub_cancel_right] using (cost_pull hL hp hb).mp hh
  · intro h
    have e := muted_error hL hp hu hb.tan h
    rw [sub_add_cancel] at e
    exact ((cost_pull hL hp hb).mpr h).slide hL hp (a.symm hL hp)
      (e.mono (le_add_of_nonneg_right hp.le))

end Cost

/-! ### Regularity toolkit on discs -/

section

variable {A B C R S T : Type} [Arcs A] [Arcs B] [Arcs C] [Reps A R] [Reps B S] [Reps C T]
variable {U : Set A} {f g : A → B}

/-- Arc preserving, with lift. -/
structure Tame (U : Set A) (f : A → B) : Prop where
  lifts : LiftsOn f U
  hol : Hol f U

namespace Tame

theorem const (b : B) : Tame U (fun _ => b) := ⟨.const b, .const b⟩

theorem id : Tame U (fun x => x) := ⟨.id, .id⟩

theorem mono {V : Set A} (hf : Tame U f) (s : V ⊆ U) : Tame V f :=
  ⟨hf.lifts.mono s, hf.hol.mono s⟩

theorem congr (hf : Tame U f) (e : Set.EqOn f g U) : Tame U g :=
  ⟨hf.lifts.congr e, hf.hol.congr e⟩

theorem comp {g : B → C} {V : Set B} (hg : Tame V g) (hf : Tame U f)
    (m : Set.MapsTo f U V) : Tame U (fun x => g (f x)) :=
  ⟨hg.lifts.comp hf.lifts m, hg.hol.comp hf.hol m⟩

theorem fst {f : A → B × C} (hf : Tame U f) : Tame U (fun x => (f x).1) :=
  ⟨hf.lifts.fst, hf.hol.fst⟩

theorem snd {f : A → B × C} (hf : Tame U f) : Tame U (fun x => (f x).2) :=
  ⟨hf.lifts.snd, hf.hol.snd⟩

theorem pair {g : A → C} (hf : Tame U f) (hg : Tame U g) :
    Tame U (fun x => (f x, g x)) :=
  ⟨hf.lifts.pair hg.lifts, hf.hol.pair hg.hol⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem add (hf : Tame U f) (hg : Tame U g) : Tame U (fun x => f x + g x) :=
  ⟨hf.lifts.add hg.lifts, hf.hol.add hg.hol⟩

theorem sub (hf : Tame U f) (hg : Tame U g) : Tame U (fun x => f x - g x) :=
  ⟨hf.lifts.sub hg.lifts, hf.hol.sub hg.hol⟩

theorem smul {f : A → K} (hf : Tame U f) (hg : Tame U g) :
    Tame U (fun x => f x • g x) :=
  ⟨hf.lifts.smul hg.lifts, hf.hol.smul hg.hol⟩

theorem linear [AddCommGroup C] [Module K C] [Prices C] [Cart C]
    [AddCommGroup T] [Module ℝ T] [RepsCart C T]
    (hf : Tame U f) (L : B →ₗ[K] C) : Tame U (fun x => L (f x)) :=
  ⟨hf.lifts.linear L, hf.hol.linear L⟩

theorem dot {ι : Type} [Fintype ι] {f g : A → ι → K} (hf : Tame U f) (hg : Tame U g) :
    Tame U (fun x => f x ⬝ᵥ g x) :=
  ⟨LiftsOn.sum fun i _ => (hf.lifts.apply i).mul (hg.lifts.apply i),
    hf.hol.bilinear hg.hol (dotProductBilin K K)⟩

variable {a b : A → K} {p : ℝ}

theorem mul (ha : Tame U a) (hb : Tame U b) : Tame U (fun x => a x * b x) :=
  ha.smul hb

theorem div_const (ha : Tame U a) (c : K) : Tame U (fun x => a x / c) := by
  simp only [div_eq_mul_inv]
  exact ha.mul (.const _)

theorem inv [ArcTheory] (ha : Tame U a) (e : ∀ x ∈ U, ExactPrice p (a x)) :
    Tame U (fun x => (a x)⁻¹) :=
  ⟨ha.lifts.inv fun x hx => (e x hx).ne_zero, ha.hol.inv e⟩

variable [ElemTheory]

theorem sqrt (ha : Tame U a) (e : ∀ x ∈ U, ExactPrice p (a x)) :
    Tame U (fun x => K.sqrt (a x)) := by
  refine ⟨ha.lifts.sqrt, fun _ hg m => (ha.hol hg m).sqrt (e _ (m zero_mem_delta)).low ?_⟩
  exact fun _ ht => (e _ (m ht)).price.sub (e _ (m zero_mem_delta)).price

theorem sin (ha : Tame U a) (e : ∀ x ∈ U, Price 0 (a x)) :
    Tame U (fun x => K.sin (a x)) :=
  ⟨ha.lifts.sin, fun _ hg m => (ha.hol hg m).sin
    (fun _ ht => (e _ (m ht)).sub (e _ (m zero_mem_delta)))⟩

theorem cos (ha : Tame U a) {c : K} (e : ∀ x ∈ U, Price 0 (a x - c)) :
    Tame U (fun x => K.cos (a x)) :=
  ⟨ha.lifts.cos, fun _ hg m => (ha.hol hg m).cos
    (fun _ ht => (e _ (m ht)).sub_trans (e _ (m zero_mem_delta)).sub_symm)⟩

omit [ElemTheory] in
theorem val {n : ℕ} {f : A → KSph n} (h : Tame U f) :
    Tame U (fun x => (f x).1) :=
  have v : Lifts (fun x : KSph n => x.1) :=
    ⟨fun x => x.1, fun _ _ _ hx => hx.ksph_val⟩
  ⟨h.lifts.post v, fun _ hg m => h.hol hg m⟩

end Tame

end

namespace Cell

variable (c : Cell)

theorem wide : WideZ c.range := WideZ.disc _ _

theorem large : tile Duo ⊆ c.range := tile_large c.pos

theorem sub_range {w : Duo} (h : w ∈ c.range) :
    w.1 ∈ disc (-c.p) 0 ∧ w.2 ∈ disc (-c.p) 0 :=
  by rw [range, disc_prod] at h; exact h

section Maps

variable [ChartTheory]

theorem lens_x : Lens c.L c.p c.x (chart c.L c.p c.x) (inChart c.L c.p c.x) :=
  chart_lens c.width c.pos _

theorem lens_y : Lens c.L c.p c.y (chart c.L c.p c.y) (inChart c.L c.p c.y) :=
  chart_lens c.width c.pos _

theorem tameX : Tame c.range c.X :=
  Tame.comp (f := Prod.fst) (g := chart c.L c.p c.x)
    ⟨c.lens_x.lifts, c.lens_x.hol⟩ Tame.id.fst fun _ h => (c.sub_range h).1

theorem tameY : Tame c.range c.Y :=
  Tame.comp (f := Prod.snd) (g := chart c.L c.p c.y)
    ⟨c.lens_y.lifts, c.lens_y.hol⟩ Tame.id.snd fun _ h => (c.sub_range h).2

theorem tameτ : Tame c.range c.τ := c.tameX.fst.sub c.tameY.fst

variable {w w' : Duo}

theorem adjX (hw : Price 0 w) : Adj c.L c.p c.x (c.X w) := c.lens_x.maps_tile hw.1
theorem adjY (hw : Price 0 w) : Adj c.L c.p c.y (c.Y w) := c.lens_y.maps_tile hw.2

theorem adjXX (hw : Price 0 w) (hw' : Price 0 w') : Adj c.L c.p (c.X w) (c.X w') :=
  ((c.adjX hw).symm c.width c.pos).trans c.width c.pos (c.adjX hw')

theorem adjYY (hw : Price 0 w) (hw' : Price 0 w') : Adj c.L c.p (c.Y w) (c.Y w') :=
  ((c.adjY hw).symm c.width c.pos).trans c.width c.pos (c.adjY hw')

theorem nearX (hw : w ∈ c.range) : c.X w ∈ near c.L c.x :=
  c.lens_x.maps (c.sub_range hw).1

theorem nearY (hw : w ∈ c.range) : c.Y w ∈ near c.L c.y :=
  c.lens_y.maps (c.sub_range hw).2

theorem nearby (hw : w ∈ c.range) (hw' : w' ∈ c.range) :
    ∃ q, 0 < q ∧ Adj c.L q (c.X w) (c.X w') ∧ Adj c.L q (c.Y w) (c.Y w') :=
  let ⟨_, hp, a⟩ := near_trans c.width (near_symm c.width (c.nearX hw)) (c.nearX hw')
  let ⟨_, hq, b⟩ := near_trans c.width (near_symm c.width (c.nearY hw)) (c.nearY hw')
  ⟨_, lt_min hp hq, adj_mono a (min_le_left ..), adj_mono b (min_le_right ..)⟩

theorem highτ (hw : w ∈ c.range) (hw' : w' ∈ c.range) :
    High 0 (c.τ w' - c.τ w) := by
  obtain ⟨_, hp, a, b⟩ := c.nearby hw hw'
  rw [τ, τ, sub_sub_sub_comm]
  exact ⟨_, hp, (a.price_time_base c.width).sub (b.price_time_base c.width)⟩

theorem tameF [ElemTheory] : Tame c.range c.F :=
  (c.tameτ.cos fun _ hw => (c.highτ (c.large (mem_tile.mpr .zero)) hw).price).sub
    (c.tameX.snd.val.dot c.tameY.snd.val)

end Maps

end Cell

/-! ### Cone normals -/

private def cx (x y : KESU) : Cov :=
  (K.sin (x.1 - y.1), K.cos (x.1 - y.1) • x.2.1 - y.2.1)

private def cy (x y : KESU) : Cov :=
  (K.sin (x.1 - y.1), x.2.1 - K.cos (x.1 - y.1) • y.2.1)

private theorem travel_cone {x y} (h : cone x y = 0) : Travel x (cx x y) y (cy x y) := by
  have hxy := (sub_eq_zero.mp h).symm
  have e := K.sin_sq_add_cos_sq (x.1 - y.1)
  refine (Travel.mk_of ⟨?_, ?_⟩ rfl ?_ ?_ : Travel y (cy x y) x (cx x y)).symm
  · dsimp only [Tan, cy]
    rw [dotProduct_sub, dotProduct_smul, y.2.2, dotProduct_comm, hxy]
    simp
  · dsimp only [cy]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_comm y.2.1 x.2.1, x.2.2, y.2.2, hxy, smul_eq_mul]
    karith [e]
  · dsimp only [cy]
    kmodule K
  · dsimp only [cx, cy]
    rw [← sq, show K.sin (x.1 - y.1) ^ 2 = 1 - K.cos (x.1 - y.1) ^ 2 by karith [e]]
    kmodule K

private theorem cx_cy {x y : KESU} {u v : Cov} (hu : Tan x u) (hv : Tan y v) (a : K) :
    a * (-K.sin (x.1-y.1) * (u.1-v.1) - (u.2 ⬝ᵥ y.2.1 + x.2.1 ⬝ᵥ v.2)) =
    covEval (a • cx x y) u - covEval (a • cy x y) v := by
  simp only [covEval, cx, cy, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, dotProduct_comm u.2 y.2.1]
  rw [hu, hv]
  karith

private theorem hol_chart {L : K → K} {p x F B} (h : Lens L p x F B)
    {u} (hu : u ∈ disc (-p) 0) : HolAt (amb ∘ F) u :=
  have t : Tame _ _ := ⟨h.lifts, h.hol⟩
  (t.fst.pair t.snd.val).hol.atZ ((WideZ.disc ..).near hu)

namespace Cell

variable [ChartTheory] [ArcTheory] [ElemTheory]
variable (c : Cell) {w : Duo}

private theorem normal_eq (hw : Price 0 w) (a : K) (v : Duo) :
    a * difZ c.F w v =
      pairZ (freqAt (chart c.L c.p c.x) w.1 (a • cx (c.X w) (c.Y w))) v.1 -
      pairZ (freqAt (chart c.L c.p c.y) w.2 (a • cy (c.X w) (c.Y w))) v.2 := by
  obtain ⟨hu, ht⟩ := c.sub_range (c.large hw)
  rw [c.lens_x.pair_freqAt hu, c.lens_y.pair_freqAt ht]
  have i : HasDifZ (fun z => z) w v v := .id
  have h := i.fst.comp (hol_chart c.lens_x hu)
  have g := i.snd.comp (hol_chart c.lens_y ht)
  have d := ((h.fst.sub g.fst).cos.sub (h.snd.bilinear g.snd (dotProductBilin K K))).difZ
  exact (congrArg (a * ·) d).trans (cx_cy (c.lens_x.tan_dif hu _)
    (c.lens_y.tan_dif ht _) a)

theorem normal_pair {ξ η : Patch} {q : ℝ} {a : K} (hw : Price 0 w) (hf : c.F w = 0)
    (h : ∀ v ∈ tile Duo, Price q (pairZ (ξ, -η) v - a * difZ c.F w v)) :
    ∃ b d, Travel (c.X w) b (c.Y w) d ∧ b.1 = a * K.sin (c.τ w) ∧
      Price q (ξ - freqAt (chart c.L c.p c.x) w.1 b) ∧
      Price q (η - freqAt (chart c.L c.p c.y) w.2 d) := by
  simp only [c.normal_eq hw, pairZ_prod (ξ, -η), pairZ_neg_left] at h
  refine ⟨_, _, (travel_cone hf).smul a, rfl, Wigner.price_dual ?_, Wigner.price_dual ?_⟩
  · intro u hu
    simpa only [pairZ_zero_right, neg_zero, add_zero, sub_zero, pairZ_sub_left]
      using h (u, 0) ⟨hu, .zero⟩
  · intro u hu
    simpa only [pairZ_zero_right, zero_add, zero_sub, neg_sub_neg, pairZ_sub_left]
      using (h (0, u) ⟨.zero, hu⟩).sub_symm

end Cell
end Geometry

/-! ### Certificates travel along the relation -/

section
variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {ν : Phase} {k : ℝ} {x y : KESU} {ξ η : Patch}

local notation "L" => P.s.L
local notation "p" => P.p

/-- Echo certificate for a *full* patch WF frequency (thus with no
slicing conventions). -/
structure Cert (P : Plan) (ν : Phase) (x : KESU) (ξ : Patch) : Prop where
  core : Core P.s.L x → ν = 0 ∧ Price 0 ξ.1
  polar : ¬ Core P.s.L x → Allow P x ν (dual P.s.L P.p x ξ)

theorem cert_core (hx : Core L x) :
    Cert P ν x ξ ↔ ν = 0 ∧ Price 0 ξ.1 :=
  ⟨(·.core hx), fun h => ⟨fun _ => h, fun g => (g hx).elim⟩⟩

theorem cert_polar (hx : ¬ Core L x) :
    Cert P ν x ξ ↔ Allow P x ν (dual L p x ξ) :=
  ⟨(·.polar hx), fun h => ⟨fun g => (hx g).elim, fun _ => h⟩⟩

variable (hP : P.Valid k)
include hP

variable [ChartTheory] [Rays.Theory]

theorem Cert.cost (h : Cert P ν x ξ) : Cost L p x (-p) ξ := by
  constructor
  · exact fun hx => (h.core hx).2.mono (neg_nonpos.mpr hP.pos.le)
  · intro hx
    have g := (price_dual_iff hP.width hP.pos).mp ((h.polar hx).rate hP)
    rwa [show -2 * p + p = -p by ring] at g

theorem Cert.slide (h : Cert P ν x ξ) (a : Adj L p x y)
    (d : Price 0 (mute L p y η - mute L p x ξ)) : Cert P ν y η := by
  by_cases hx : Core L x
  · have hy := a.core_right hP.width hP.pos hx
    rw [unmute hP.width hP.pos hx, unmute hP.width hP.pos hy] at d
    exact (cert_core hy).mpr ⟨(h.core hx).1, (h.core hx).2.also d.1⟩
  apply (cert_polar (a.polar_right hP.width hP.pos hx)).mpr
  apply ((h.polar hx).adj hP a).offset
  have g := price_dual hP.width hP.pos y d
  rw [zero_sub, dual_sub] at g
  have e := g.sub_trans (adj_dual hP.width hP.pos a ((h.cost hP).polar hx))
  simpa only [dual_mute hP.width hP.pos] using e

theorem Cert.offset (h : Cert P ν x ξ) (d : Price 0 (η - ξ)) : Cert P ν x η := by
  apply h.slide hP (.refl x)
  unfold mute
  split
  · exact ⟨Price.zero.sub .zero, d.2⟩
  · exact d

theorem cert_pull {b} (hb : Null x b) :
    Cert P ν x (pull L p x b) ↔ Allow P x ν (view L p x b) := by
  by_cases hx : Core L x
  · rw [cert_core hx, Allow.iff_core hP hx, ← cost_core («p» := p) hx,
      cost_pull hP.width hP.pos hb, zero_sub]
  · rw [cert_polar hx, dual_pull hP.width hP.pos hb.tan]

theorem cert_freqAt {u b} (hu : Price 0 u) (hb : Null (chart L p x u) b) :
    Cert P ν x (freqAt (chart L p x) u b) ↔
      Allow P (chart L p x u) ν (view L p (chart L p x u) b) := by
  rw [← cert_pull hP hb]
  have a : Adj L p x (chart L p x u) := adj_chart hP.width hP.pos hu
  have e := muted_error (q := -p-p) hP.width hP.pos hu hb.tan
  rw [sub_add_cancel, neg_add_cancel] at e
  constructor
  · intro h
    exact h.slide hP a (e ((cost_freqAt hP.width hP.pos hu hb).mp (h.cost hP))).sub_symm
  · intro h
    exact h.slide hP (a.symm hP.width hP.pos)
      (e ((cost_pull hP.width hP.pos hb).mp (h.cost hP)))

variable [ArcTheory] [ElemTheory]

omit [ChartTheory] [Rays.Theory] [ArcTheory] [ElemTheory] in
def cell (hP : P.Valid k) (x y : KESU) : Cell := ⟨L, p, x, y, hP.width, hP.pos⟩

theorem Cert.forward (h : Cert P ν y η) (r : (cell hP x y).Route ξ η) : Cert P ν x ξ := by
  cases r with
  | copy e d =>
    have : x = y := e
    rw [this]
    exact h.offset hP d
  | core hx hy e =>
    have hy' := h.core hy
    exact (cert_core hx).mpr ⟨hy'.1, e hy'.2⟩
  | normal hw hf e =>
    obtain ⟨_, _, t, _, d, d'⟩ := (cell hP x y).normal_pair hw hf e

    have hi := (cert_freqAt hP (x := y) hw.2 t.right).mp (h.offset hP d'.sub_symm)
    exact ((cert_freqAt hP hw.1 t.left).mpr (hi.travel hP t.symm)).offset hP d

end

/-! ### Polar identity -/

variable [Zoom]

local notation "s" => Rays.s

theorem cone_polar (x y : KESU) :
    cone x y = K.cos (x.1-y.1) - s x * s y * (n x ⬝ᵥ n y) -
      K.cos (χ x) * K.cos (χ y) := by
  rw [cone, kdot_Q, ← KS3.xyz, ← KS3.xyz, ← s_smul_n, ← s_smul_n, cos_χ, cos_χ,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_assoc, sub_sub]
  rfl

theorem cos_difference (a b : K) :
    K.cos a - K.cos b = -2 * K.sin ((a-b)/2) * K.sin ((a+b)/2) := by
  let u := (a+b)/2
  let v := (a-b)/2
  calc
    _ = K.cos (u+v) - K.cos (u-v) := by
      rw [show u+v = a by unfold u v; karith, show u-v = b by unfold u v; karith]
    _ = -2 * K.sin v * K.sin u := by rw [K.cos_add, K.cos_sub]; karith

theorem same_sign {a b : K} {p : ℝ} (h : Low p a) (g : High p (b-a)) :
    a < 0 ∧ b < 0 ∨ 0 < a ∧ 0 < b := by
  have ⟨l, r⟩ := abs_lt.mp (g.abs_lt h)
  rcases h.ne_zero.lt_or_gt with ha | ha
  · rw [abs_of_neg ha] at r; exact .inl ⟨ha, by karith [r]⟩
  · rw [abs_of_pos ha] at l; exact .inr ⟨ha, by karith [l]⟩

theorem same_nonneg {a b c : K} {p : ℝ} (h : Low p a)
    (g : High p (b-a)) (f : High p (c-a)) : 0 ≤ b*c :=
  match same_sign h g, same_sign h f with
  | .inl l, .inl r => mul_nonneg_of_nonpos_of_nonpos l.2.le r.2.le
  | .inr l, .inr r => mul_nonneg l.2.le r.2.le
  | .inl l, .inr r => False.elim (l.1.not_gt r.1)
  | .inr l, .inl r => False.elim (l.1.not_gt r.1)

/-! ### Core cone geometry

If `x` is core, `s x` is smaller than core width. At a cone anchor,
one pair of opposite-end co-coordinates must therefore align to
better than the core width (modulo 2π), matching their L-widths.
The sine product identity then gives tight control across the
nearby region.
-/

section

variable {L : K → K} {p q r : ℝ} {x y : KESU} {σ : Dir}

private def halfGap (x y : KESU) (σ : Dir) : K :=
  (co x σ - co y σ) / 2

private theorem gap_formula (x y : KESU) (σ : Dir) :
    cone x y = -2 * K.sin (halfGap x y σ) * K.sin (halfGap x y (-σ)) +
      s x * s y * (1 - n x ⬝ᵥ n y) := by
  have h := cos_difference (x.1-y.1) (σ.val * (χ x - χ y))
  rw [Dir.cos_val_mul, K.cos_sub (x := χ x),
      show (x.1-y.1 - σ.val * (χ x - χ y))/2 = halfGap x y σ by
        unfold halfGap co; karith,
      show (x.1-y.1 + σ.val * (χ x - χ y))/2 = halfGap x y (-σ) by
        unfold halfGap co; rw [Dir.val_neg]; karith] at h
  rw [cone_polar, ← h, Rays.s, Rays.s]
  karith

private theorem cost_angle (x y : KESU) : Price 0 (1 - n x ⬝ᵥ n y) :=
  Price.one.sub (((price_n x).kdot (price_n y)).mono (zero_add _).ge)

private theorem slide_sin {a b : K} (h : Price p (K.sin (a - b))) :
    Price p (K.sin a) ↔ Price p (K.sin b) := by
  constructor
  · intro g; simpa only [sub_add_cancel] using h.sin_symm.sin_add g
  · intro g; simpa only [sub_add_cancel] using h.sin_add g

private theorem gap_alt (hx : Price p (s x)) (hg : Price p (K.sin (halfGap x y σ))) :
    Price p (K.sin (halfGap x y (-σ))) ↔ Price p (s y) := by
  have ht : Price p (K.sin (σ.val * χ x)) := by
    rw [Dir.sin_val_mul]
    exact (σ.price_val.mul hx).mono (zero_add _).ge
  have e : halfGap x y (-σ) - (-σ.val * χ y) = halfGap x y σ + σ.val * χ x := by
    unfold halfGap co
    rw [Dir.val_neg]
    karith
  rw [slide_sin (e.symm ▸ hg.sin_add ht : Price p (K.sin (halfGap x y (-σ) -
    -σ.val * χ y)))]
  cases σ <;> simp [Rays.s]

private theorem gap_time (hx : Price p (s x)) (hg : Price p (K.sin (halfGap x y σ))) :
    Price p (K.sin (x.1-y.1)) ↔ Price p (s y) := by
  rw [← gap_alt hx hg]
  apply slide_sin
  rwa [show x.1-y.1-halfGap x y (-σ) = halfGap x y σ by
    unfold halfGap co; rw [Dir.val_neg]; karith]

private theorem gap_forced (hx : High p (s x)) (h : cone x y = 0) :
    ∃ σ, High p (K.sin (halfGap x y σ)) := by
  by_contra! hn
  let f σ := K.sin (halfGap x y σ)
  have ha : Low p (f .plus) := hn .plus
  have hb : Low p (f .minus) := hn .minus
  obtain ⟨u, hu⟩ := exists_exact ha.ne_zero
  obtain ⟨v, hv⟩ := exists_exact hb.ne_zero
  have hle : min u v ≤ p := (min_le_left ..).trans (hu.price.le ha)
  have hy : Price (min u v) (s y) :=
    (gap_alt (σ := .plus) (hx.price.mono hle) (hu.price.mono (min_le_left ..))).mp
      (hv.price.mono (min_le_right ..))
  rw [gap_formula _ _ .plus] at h
  have e := eq_neg_of_add_eq_zero_left h
  change -2 * f .plus * f .minus = _ at e
  have hlo : Low (u + v) (-2 * f .plus * f .minus) := by zprice [hu, hv]
  rw [e] at hlo
  apply hlo
  zprice [hx, hy, cost_angle x y, hu.price.le ha, hv.price.le hb]

variable (hL : Width L)
include hL

private theorem core_match (hx : Core L x) (ht : ExactPrice q (L x.1))
    (hf : cone x y = 0) :
    ∃ σ, ExactPrice q (L (co y σ)) ∧ High q (K.sin (halfGap x y σ)) := by
  obtain ⟨σ, r, hr, h⟩ := gap_forced (hx.high_s ht) hf
  have hs := h.sin_add h
  rw [halfGap, add_halves] at hs
  exact ⟨_, (hx.exact_co hL ht σ).also ((hL.price_sub_sin hs.sin_symm).high hr), _, hr, h⟩

/-- Both core: matching time width. -/
private theorem core_width (hx : Core L x) (hy : Core L y)
    (ht : ExactPrice q (L x.1)) (hf : cone x y = 0) :
    ExactPrice q (L y.1) := by
  obtain ⟨σ, h, -⟩ := core_match hL hx ht hf
  obtain ⟨_, h'⟩ := hL.exactAt y.1
  rwa [h.uniq (hy.exact_co hL h' σ)]

private theorem mixed_high {x' y' : KESU} (hp : 0 < p)
    (hx : Core L x) (hy : ¬ Core L y)
    (ht : ExactPrice q (L x.1)) (hs : ExactPrice r (s y))
    (hf : cone x y = 0)
    (a : Adj L p x x') (b : Adj L p y y') :
    ExactPrice r (K.sin (x.1-y.1)) ∧ High r ((x'.1-y'.1) - (x.1-y.1)) ∧
      High (q+r) (cone x' y') := by
  obtain ⟨σ, hw, hg⟩ := core_match hL hx ht hf
  have e := hx.exact_co hL ht
  have f := polar_co hy hL hs
  have l : r ≤ q := (f σ).le hw.low
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, lu, hu⟩ := (hx.high_s ht).mono l
    obtain ⟨v, lv, hv⟩ := hg.mono l
    refine ⟨(gap_time (hu.mono lu.le) (hv.mono lv.le)).mpr hs.price, ?_⟩
    rintro ⟨w, lw, hf⟩
    refine hs.low ⟨_, lt_min (lt_min lu lv) lw,
      (gap_time (σ := σ) (hu.mono ?_) (hv.mono ?_)).mp (hf.mono (min_le_right ..))⟩
    · exact (min_le_left ..).trans (min_le_left ..)
    · exact (min_le_left ..).trans (min_le_right ..)
  · rw [sub_sub_sub_comm]
    exact ⟨_, lt_add_of_pos_left r hp, (a.price_time hL fun i => (e i).price.mono l).sub
      (b.price_time hL f)⟩
  · have d : Price (p+q) (halfGap x' y' σ - halfGap x y σ) := by
      rw [halfGap, halfGap, ← sub_div, sub_sub_sub_comm]
      zprice [(a.price_co hL (e σ).price).sub (b.price_co hL hw.price)]
    have hg' : High q (K.sin (halfGap x' y' σ)) :=
      hg.also ⟨p+q, lt_add_of_pos_left q hp,
        d.of_abs_le (K.abs_sin_sub_sin_le ..)⟩
    have hx' := (a.core_right hL hp hx).high_s (a.exact_core hL hp hx ht)
    have hs' := (b.exact_s hL hp hy hs).price
    have g := (gap_alt (hx'.price.mono l) (hg'.price.mono l)).mpr hs'
    rw [gap_formula _ _ σ]
    zprice [hg', g, hx', hs', cost_angle x' y']

end

namespace Cell

variable [ChartTheory] {c : Cell} {w : Duo} {ξ η : Patch}

private def AtCore (L : K → K) (q : ℝ) (x : KESU) :=
  Core L x ∧ ExactPrice q (L x.1)

private theorem mixed (h : c.Anchor w) (ho : Core c.L c.x ↔ ¬ Core c.L c.y) :
    ∃ q r, (AtCore c.L q (c.X w) ∨ AtCore c.L q (c.Y w)) ∧
      ∀ u ∈ c.range,
        ExactPrice r (K.sin (c.τ w)) ∧ High r (c.τ u - c.τ w) ∧ High (q+r) (c.F u) := by
  have he := ((c.adjX h.tile).core_iff c.width c.pos).symm.trans
    (ho.trans (not_congr ((c.adjY h.tile).core_iff c.width c.pos)))
  by_cases hx : Core c.L (c.X w)
  · have hy := he.mp hx
    obtain ⟨_, ht⟩ := c.width.exactAt (c.X w).1
    obtain ⟨_, hs⟩ := exists_exact (s_ne hy)
    exact ⟨_, _, .inl ⟨hx, ht⟩, fun _ hu =>
      let ⟨_, hp, a, b⟩ := c.nearby (c.large h.tile) hu
      mixed_high c.width hp hx hy ht hs h.cone a b⟩
  · have hy := not_not.mp ((not_congr he).mp hx)
    obtain ⟨_, ht⟩ := c.width.exactAt (c.Y w).1
    obtain ⟨r, hs⟩ := exists_exact (s_ne hx)
    refine ⟨_, r, .inr ⟨hy, ht⟩, ?_⟩
    intro u hu
    obtain ⟨_, hp, a, b⟩ := c.nearby (c.large h.tile) hu
    obtain ⟨hs', hd, hf⟩ := mixed_high c.width hp hy hx ht hs
      ((cone_symm ..).trans h.cone) b a
    have e (v : Duo) : c.τ v = -((c.Y v).1 - (c.X v).1) := (neg_sub ..).symm
    rw [e u, e w, K.sin_neg, neg_sub_neg, F, cone_symm]
    exact ⟨hs'.neg, hd.sub_symm, hf⟩

variable [ElemTheory] [ArcTheory]

private theorem cost_normal {q r t : ℝ} {m k : K}
    (h : c.Anchor w) (hc : AtCore c.L q (c.X w) ∨ AtCore c.L q (c.Y w))
    (hg : ExactPrice r (K.sin (c.τ w))) (hm : ExactPrice (-(q+r+c.p)) m)
    (hη : Cost c.L c.p c.y t η)
    (e : ∀ v ∈ tile Duo, Price t (pairZ (ξ, -η) v - (k*m) * difZ c.F w v)) :
    Price t k := by
  obtain ⟨_, _, T, he, -, d⟩ := c.normal_pair h.tile h.cone e
  have hv := (cost_freqAt c.width c.pos h.tile.2 T.right).mp (hη.also d.sub_symm)
  rcases hc with hx | hy
  · have a := (T.left.price_view_core_iff hx.1).mp (T.symm.price_view c.width c.pos hv)
    rw [he] at a
    zprice [a, hm, hg, hx.2]
  · have a := (T.right.price_view_core_iff hy.1).mp hv
    rw [T.energy, he] at a
    zprice [a, hm, hg, hy.2]

variable [LocalTheory]

/-- One core. After scaling by core width times opposite sine times
`mon c.p`, the cone function is a room map to a unit tile. Its
pullback on WF matches the normal up to controlled error. In core
time component the normal is at full strength. View cost comparison
and the cost on input side then allow us to absorb any error. -/
theorem Link.core_mixed (h : c.Link ξ η) (hη : Cost c.L c.p c.y (-c.p) η)
    (ho : Core c.L c.x ↔ ¬ Core c.L c.y) : c.Route ξ η := by
  obtain ⟨⟨w, hw⟩, ψ, H, a, hψ, -, hH, hh⟩ := h
  obtain ⟨q, r, hc, e⟩ := mixed hw ho
  have hwr := c.large hw.tile
  have hg := (e w hwr).1
  have os : c.OneSide := fun _ hu _ _ hv _ =>
    same_nonneg (hg.low.of_abs_le (K.abs_sin_le_abs _))
      (e _ (c.large hu)).2.1 (e _ (c.large hv)).2.1
  let m := mon (-(q+r+c.p))
  have hm : ExactPrice (-(q+r+c.p)) m := .mon _
  let G u := m * c.F u
  have t : Tame c.range G := (Tame.const m).mul c.tameF
  have room : Room c.p G := by
    refine ⟨c.pos, ?_, t.lifts, t.hol⟩
    intro u hu
    change High (-c.p) (m * c.F u - 0)
    rw [sub_zero]
    zprice [(e u hu).2.2, hm]
  have h0 : Price 0 (G 0) := by
    have p := room.lip (c.large (mem_tile.mpr .zero)) hwr (Price.zero.sub hw.tile)
    have gw : G w = 0 := by simp only [G, hw.cone, mul_zero]
    rwa [gw, sub_zero] at p
  let f (z : K) := ψ (a * (m⁻¹ * z))
  have hf : LiftsOn f (tile K) :=
    ((LiftsOn.const a).mul ((LiftsOn.const m⁻¹).mul .id)).post hψ.band.lifts
  have hfg : WF (fun v => f (G v)) (ξ, -η) :=
    hh.congr fun _ _ => by simp only [hH os, one_mul, f, G, inv_mul_cancel_left₀ hm.ne_zero]
  obtain ⟨k, -, hk⟩ := hfg.of_room hf room h0
  have price (s' : ℝ) (hs : Price s' k) (v) (hv : v ∈ tile Duo) :
      Price (min 0 (s'+c.p)) (pairZ (ξ, -η) v - k*m * difZ c.F w v) := by
    have d := hk _ hs w hw.tile v hv
    have de : difZ G w v = m * difZ c.F w v :=
      (c.tameF.hol.atZ (c.wide.near hwr)).difZ_const_smul m v
    rwa [pairZ_k, de, ← mul_assoc, add_comm] at d
  have hpk : Price (-c.p) k :=
    absorb c.pos fun _ hs => cost_normal hw hc hg hm
      (hη.mono (min_le_left ..)) fun v hv =>
      (price _ hs v hv).mono (min_le_min (neg_nonpos.mpr c.pos.le) le_rfl)
  refine .normal (a := k*m) hw.tile hw.cone ?_
  simpa only [neg_add_cancel, min_self] using price _ hpk

omit [ArcTheory] in
/-- Both core: use simultaneous time translation. -/
theorem Link.core (h : c.Link ξ η)
    (hx : Core c.L c.x) (hy : Core c.L c.y) : c.Route ξ η := by
  refine .core hx hy ?_
  intro hη
  obtain ⟨⟨w, hw⟩, ψ, H, a, hψ, hH, -, hh⟩ := h
  let f u := H (c.τ u) * ψ (a * c.F u)
  have hf : LiftsOn f (tile Duo) :=
    ((c.tameτ.lifts.post hH).mul
      (((LiftsOn.const a).mul c.tameF.lifts).post hψ.band.lifts)).mono c.large
  let b := c.L c.x.1 / c.L c.y.1
  have eb : c.L c.x.1 = b * c.L c.y.1 := (div_mul_cancel₀ _ (c.width.ne _)).symm
  have hb : Price 0 b := by
    obtain ⟨_, ht⟩ := c.width.exactAt c.x.1
    have i := c.adjX hw.tile
    have j := c.adjY hw.tile
    have hy' := j.core_right c.width c.pos hy
    have hyw := core_width c.width (i.core_right c.width c.pos hx) hy'
      (i.exact_core c.width c.pos hx ht) hw.cone
    have g := (j.symm c.width c.pos).exact_core c.width c.pos hy' hyw
    exact g.div_price_zero_iff.mpr ht.price
  let v : Duo := ((1, 0), (b, 0))
  have hv : Price 0 v := ⟨⟨.one, .zero⟩, hb, .zero⟩
  have d (u : Duo) (t : K) : f u = f (u + t • v) := by
    have eτ : c.τ (u + t • v) = c.τ u := by
      simp only [τ, X, Y, chart_core hx, chart_core hy, cartMap, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, v, spanAt]
      rw [eb]
      karith
    have eF : c.F (u + t • v) = c.F u := by
      change K.cos (c.τ _) - _ = K.cos (c.τ _) - _
      simp only [eτ, X, Y, chart_core hx, chart_core hy, cartMap, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, v, smul_zero, add_zero]
    simp only [f, eF, eτ]
  have g := (arc_iff_wf hf hv).mp
    (fun u _ => (Arc.const (f u)).congr fun t _ => d u t) _ hh
  simp only [v, pairZ_prod, pairZ_neg_left, pairZ_k, mul_one, pairZ_zero_right, add_zero]
    at g
  rw [← sub_eq_add_neg] at g
  exact ((hη.mul hb).mono (zero_add _).ge).also g

end Cell

namespace Cell

/-! ### Reduction to a quadric

Both points outside core. We will put the phase into quadric form
(`Prism`). In normalized separation variables (`T`), we have the two
longitudinal coordinates and two transverse ones. After removing a
smooth dependence on the unit factor, we can apply wavefront calculus
to this pullback. The tight error control needs the longitudinal
coordinates to be affine, and an absorption test using the freedom
to vary transversely from just the input. This handles the troublesome
case of uncontrolled normal frequency at the rim.
-/

/-- A quadric normal form when anchored at `w`. -/
structure Prism (c : Cell) (w : Duo) where
  /-- The quadric coefficient. -/
  a : K
  T : Duo → Axial
  /-- The unit factor. -/
  B : Duo → K
  /-- Overall phase scale. -/
  k : K
  nonzero : k ≠ 0
  tameT : Tame c.range T
  tameB : Tame c.range B
  unit {u} : u ∈ c.range → ExactPrice 0 (B u)
  diameter {u} : u ∈ c.range → High (-c.p) (T u - T 0)
  affine {u v} {t : K} : Price 0 u → Price 0 v → Price 0 t →
    (T (u + t • v)).1 = (T u).1 + t • (T v - T 0).1
  clock : ∃ f : Axial → K, Lifts f ∧ ∀ u, Price 0 u → c.τ u = f (T u)
  factor {u} : u ∈ c.range → c.F u = B u * k * quad a (T u)
  onto {z} : Price 0 z → ∃ u, Price 0 u ∧ T u - T 0 = z
  transverse {z} : Price 0 z → ∃ v : Patch, Price 0 v ∧ (Rim c.L c.p c.y → v.1 = 0) ∧
    T (0,v) - T 0 = (0,z)
  diagonal : c.x = c.y → ∀ u, Price 0 u → T (u,u) = T 0
  branch : c.x ≠ c.y → c.OneSide ∧ ¬ Price 0 (T w).1

namespace Prism

variable {c : Cell} {w : Duo} (g : c.Prism w)

def offset (u : Duo) : Axial := g.T u - g.T 0

private theorem offset_zero : g.offset 0 = 0 := sub_self _

private theorem room : Room c.p g.offset :=
  let t := g.tameT.sub (Tame.const (g.T 0))
  ⟨c.pos, fun _ hu => by
    change High _ (_ - 0)
    rw [sub_zero]
    exact g.diameter hu, t.lifts, t.hol⟩

variable {ψ : K → KC}

/-- Regular dependence on the unit factor. -/
private theorem turn (hψ : Profile ψ)
    {b : K} (hb : ExactPrice 0 b) {p : ℝ} (hp : 0 < p) (y : K) :
    Hol (fun z => ψ ((b + mon p * z) * y)) (tile K) := by
  by_cases hy : Price 0 y
  · refine (hψ.band.hol (b*y)).comp
      (((Hol.const b).add ((Hol.const (mon p)).mul .id)).mul (.const y)) ?_
    intro z hz
    change High 0 ((b + mon p * z) * y - b*y)
    rw [add_mul, add_sub_cancel_left]
    zprice [mem_tile.mp hz, hy, hp]
  · refine (Hol.const 0).congr ?_
    intro z hz
    refine (hψ.band.eq_zero ?_).symm
    have e : ExactPrice 0 (b + mon p * z) := hb.add (by zprice [mem_tile.mp hz, hp])
    zprice [e, hy]

private theorem tame_quad (a : K) : Tame Set.univ (quad a) :=
  (Tame.id.fst.fst.mul Tame.id.fst.snd).sub
    ((Tame.const a).mul (Tame.id.snd.dot Tame.id.snd))

variable [LocalTheory] [ArcTheory]

/-- Freeze the unit factor and deal with the pullback. -/
private theorem to_phase {ξ η} (h : c.Link ξ η) :
    ∃ β, WF (fun u => KC.phase (pairZ β (g.offset u))) (ξ, -η) ∧
      (c.OneSide → ∃ (ψ : K → KC) (r : K), Profile ψ ∧
        WF (fun z => ψ (r * quad g.a (g.T 0 + z))) β) := by
  obtain ⟨-, ψ, H, a, hψ, hH, i, hh⟩ := h
  obtain ⟨f, lf, ef⟩ := g.clock
  let S z := g.T 0 + z
  let E z := H (f (S z))
  let P z := a * g.k * quad g.a (S z)
  let b v := g.B 0 + mon c.p * v
  let d u := (mon c.p)⁻¹ * (g.B u - g.B 0)
  let F (p : Axial × K) := E p.1 * ψ (b p.2 * P p.1)
  have lS : LiftsOn S Set.univ := (LiftsOn.const _).add .id
  have lE : LiftsOn E Set.univ := (lS.post lf).post hH
  have lP : LiftsOn P Set.univ :=
    (LiftsOn.const _).mul (lS.post (tame_quad g.a).lifts)
  have lF : Lifts F :=
    (LiftsOn.id.fst.post lE).mul
      ((((LiftsOn.const _).add ((LiftsOn.const _).mul LiftsOn.id.snd)).mul
        (LiftsOn.id.fst.post lP)).post hψ.band.lifts)
  let G (p : Duo × K) := F (g.offset p.1, p.2)
  have wf : WF (fun u => G (u, d u)) (ξ, -η) := by
    refine hh.congr ?_
    intro u hu
    have eo : S (g.offset u) = g.T u := add_sub_cancel ..
    have ed : b (d u) = g.B u := by
      unfold b d
      rw [mul_inv_cancel_left₀ (mon_pos c.p).ne', add_sub_cancel]
    dsimp only [G, F, E, P]
    rw [g.factor (c.large hu), ef u hu, eo, ed, ← mul_assoc (g.B u) (a*g.k),
      ← mul_assoc a, mul_left_comm a]
  have qd : Quiet d :=
    let t := ((Tame.const (mon c.p)⁻¹).mul
      (g.tameB.sub (.const (g.B 0)))).mono c.large
    ⟨t.lifts, t.hol⟩
  have h0 := c.large (mem_tile.mpr .zero)
  have md : Set.MapsTo d (tile Duo) (tile K) := by
    intro u hu
    have e := g.tameB.hol.price_sub_disc (fun _ h => (g.unit h).price)
      (c.large hu) h0 ((mem_tile.mp hu).sub .zero)
    change Price 0 ((mon c.p)⁻¹ * _)
    zprice [e]
  have lG : LiftsOn G (tile (Duo × K)) :=
    ((g.room.quiet.lifts.comp LiftsOn.id.fst (fun _ h => h.1)).pair
      LiftsOn.id.snd).post lF
  obtain ⟨v, -, hv⟩ := wf.of_eval lG
    (fun u _ => (Hol.const (E (g.offset u))).mul
      (turn hψ (g.unit h0) c.pos (P (g.offset u)))) qd md
  have lf' : LiftsOn (fun z => F (z,v)) (tile Axial) :=
    (LiftsOn.id.pair (.const v)).post lF
  obtain ⟨β, hβ, hw⟩ := WF.of_comp (g := g.offset) hv lf' g.room.quiet.lifts
    (g.room.maps_tile (by rw [g.offset_zero]; exact mem_tile.mpr .zero))
  exact ⟨_, hw, fun os => ⟨ψ, b v * (a*g.k), hψ,
    hβ.congr (by intro z _; simp only [F, E, S, i os, one_mul, P,
      ← mul_assoc])⟩⟩

variable {u v : Duo}

omit [LocalTheory] [ArcTheory] in
private theorem holAt (hu : Price 0 u) : HolAt g.offset u :=
  g.room.hol.atZ (c.wide.near (c.large hu))

omit [LocalTheory] in
private theorem axial (hu : Price 0 u) (hv : Price 0 v) :
    (difZ g.offset u v).1 = (g.offset v).1 := by
  have d : HasDifZ (fun t : K => (g.offset u).1 + t • (g.offset v).1)
      0 1 (g.offset v).1 := by
    have i : HasDifZ (fun t : K => t) 0 1 1 := .id
    simpa only [one_smul, zero_smul, add_zero, zero_add] using
      (HasDifZ.const (g.offset u).1).add (i.smul (.const (g.offset v).1))
  rw [← (g.holAt hu).difZ_fst v]
  apply HasDifZ.difZ
  apply hasDifZ_line_iff.mp
  refine d.congr ?_
  refine (NearZ.disc 0 (0 : K)).mono ?_
  intro t ht
  rw [mem_disc, sub_zero] at ht
  change (g.offset u).1 + t • _ = _
  simp only [offset, Prod.fst_sub, g.affine hu hv ht.price]
  rw [sub_add_eq_add_sub]

private theorem error_vec (hu : Price 0 u) (hv : Price 0 v) :
    Price c.p (g.offset v - difZ g.offset u v) := by
  have hu' := c.large hu
  have h := (g.room.remainder hu' (c.large hv) (hv.sub hu)).sub
    (g.room.remainder hu' (c.large (mem_tile.mpr .zero)) (Price.zero.sub hu))
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_right, g.offset_zero, sub_zero,
    ← (g.holAt hu).difZ_dir_sub, sub_sub_sub_cancel_right, sub_zero,
    mul_zero, add_zero] at h
  exact h

variable {q : ℝ} {β : Axial}

private theorem error_pair (hβ : Price q β.2) (hu : Price 0 u) (hv : Price 0 v) :
    Price (q+c.p) (pairZ β (g.offset v) - pairZ β (difZ g.offset u v)) := by
  rw [← pairZ_sub_right, pairZ_prod, Prod.fst_sub, g.axial hu hv, sub_self,
    pairZ_zero_right, zero_add]
  exact hβ.pairZ (g.error_vec hu hv).2

variable {ξ η : Patch}
variable (hw : WF (fun u => KC.phase (pairZ β (g.offset u))) (ξ, -η))
include hw

private theorem linearized (hβ : Price q β.2) (hu : Price 0 u) (hv : Price 0 v) :
    Price (min 0 (q+c.p)) (pairZ (ξ, -η) v - pairZ β (difZ g.offset u v)) := by
  let l := pairZLinear β
  have quiet : Quiet (fun u => pairZ β (g.offset u)) :=
    ⟨g.room.quiet.lifts.linear l, g.room.quiet.hol.linear l⟩
  refine hw.of_phase (p := q+c.p) (l.comp (g.holAt hu).difZLinear) quiet ?_ v hv
  intro t ht
  rw [g.offset_zero, pairZ_zero_right, sub_zero]
  exact g.error_pair hβ hu ht

private theorem compared (hβ : Price q β.2) (hv : Price 0 v) :
    Price (min 0 (q+c.p)) (pairZ (ξ, -η) v - pairZ β (g.offset v)) :=
  (g.linearized hw hβ .zero hv).sub_trans
    ((g.error_pair hβ .zero hv).sub_symm.mono (min_le_right ..))

/-- Bound the transverse component of the target frequency, by
absorption using pure transverse motions on input. -/
private theorem price_transverse (hy : Price (-c.p) (mute c.L c.p c.y η)) :
    Price (-c.p) β.2 := by
  refine absorb c.pos fun q hβ => Wigner.price_dual ?_
  intro z hz
  obtain ⟨u, hu, hr, eu⟩ := g.transverse hz
  have e := g.compared hw hβ (v := (0,u)) ⟨.zero, hu⟩
  rw [offset, eu] at e
  have he : pairZ η u = pairZ (mute c.L c.p c.y η) u := by
    unfold mute
    split
    · rename_i h
      simp only [pairZ_prod, hr h, pairZ_zero_right]
    · rfl
  rw [pairZ_prod, pairZ_prod β] at e
  dsimp only at e
  rw [pairZ_zero_right, zero_add, pairZ_neg_left, he, pairZ_zero_right, zero_add] at e
  have f : Price (-c.p) (-pairZ (mute c.L c.p c.y η) u) :=
    (hy.pairZ hu).neg.mono (add_zero _).ge
  exact (f.mono (min_le_left ..)).also
    (e.sub_symm.mono (min_le_min (neg_nonpos.mpr c.pos.le) le_rfl))

omit hw

omit [LocalTheory] [ArcTheory] in
private theorem dif_quad {D : Duo → Axial} {δ}
    (h : HasDifZ D u v δ) (a : K) :
    HasDifZ (fun z => quad a (D z)) u v (pairZ (qgrad a (D u)) δ) := by
  have d : HasDifZ (fun z => (D z).2 ⬝ᵥ (D z).2) u v
      (δ.2 ⬝ᵥ (D u).2 + (D u).2 ⬝ᵥ δ.2) :=
    h.snd.bilinear h.snd (dotProductBilin K K)
  have e := (h.fst.fst.mul h.fst.snd).sub ((HasDifZ.const a).mul d)
  simp only [zero_mul, zero_add, dotProduct_comm δ.2] at e
  simp only [qgrad, pairZ_prod, pairZ_k, pairZ_smul_left, Wigner.pairZ_transverse]
  convert e using 1 <;> first | rfl | karith

omit [LocalTheory] in
private theorem chain (hu : Price 0 u) (hz : quad g.a (g.T u) = 0) (v : Duo) :
    difZ c.F u v =
      g.B u * g.k * pairZ (qgrad g.a (g.T u)) (difZ g.offset u v) := by
  have s' := c.wide.near (c.large hu)
  have d : HasDifZ g.T u v (difZ g.offset u v) := by
    have d := ((g.holAt hu).hasDifZ v).add (.const (g.T 0))
    simpa only [offset, sub_add_cancel, add_zero] using d
  have e := (((g.tameB.hol.atZ s').hasDifZ v).mul (.const g.k)).mul
    (dif_quad d g.a)
  rw [hz, mul_zero, zero_add] at e
  exact (e.congr (s'.mono fun _ ht => (g.factor ht).symm)).difZ

omit [LocalTheory] [ArcTheory] in
private theorem quad_zero_iff (hu : Price 0 u) :
    quad g.a (g.T u) = 0 ↔ c.F u = 0 := by
  have h := c.large hu
  rw [g.factor h, mul_eq_zero, or_iff_right
    (mul_ne_zero (g.unit h).ne_zero g.nonzero)]

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

include g in
theorem route (hc : c.Anchor w) (h : c.Link ξ η)
    (hy : Price (-c.p) (mute c.L c.p c.y η)) :
    c.Route ξ η := by
  obtain ⟨β, hw, e⟩ := g.to_phase h
  have hβ := g.price_transverse hw hy
  by_cases heq : c.x = c.y
  · refine .copy heq (Wigner.price_dual ?_)
    intro t ht
    have p := g.compared hw hβ (v := (t,t)) ⟨ht, ht⟩
    rw [offset, g.diagonal heq t ht, sub_self, pairZ_zero_right, sub_zero,
      neg_add_cancel, min_self, pairZ_prod] at p
    rw [pairZ_sub_left]
    simpa only [sub_eq_add_neg, pairZ_neg_left] using p
  obtain ⟨os, hlarge⟩ := g.branch heq
  obtain ⟨_, _, hψ, hf⟩ := e os
  have hwt : Price 0 (g.T w - g.T 0) :=
    g.room.maps_tile (by rw [g.offset_zero]; exact mem_tile.mpr .zero) hc.tile
  obtain ⟨y, hy', hz, t, ht⟩ := hψ.normal hwt
    ((g.quad_zero_iff hc.tile).mpr hc.cone) hlarge hf
  obtain ⟨u, hu, e⟩ := g.onto hy'
  have eu : g.T u = y := sub_left_inj.mp e
  rw [← eu] at hz ht
  refine .normal (a := t / (g.B u * g.k)) hu ((g.quad_zero_iff hu).mp hz) ?_
  intro v hv
  rw [g.chain hu hz, ← mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (g.unit (c.large hu)).ne_zero g.nonzero)]
  have p := g.linearized hw hβ hu hv
  rw [neg_add_cancel, min_self] at p
  have d := ht.pairZ (g.room.price_dif (c.large hu) (mem_tile.mp hv))
  rw [pairZ_sub_left, pairZ_smul_left, zero_add] at d
  exact p.sub_trans d

end Prism
end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone
