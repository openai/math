module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian.Reckon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Linearizing the finite rates along longitude modulation

Reflecting proof, ADS hcell (horizontal and bridge). We will need
finite-jet estimates for the Taylor remainders, e.g., for
differentiating a stress expansion on its natural scales and for
propagating longitude BV.

Here is a convenient two-variable technique. The first parameter
records the overall amplitude, the second interpolates between the
fixed uniform reference data and the actual data (including the shape
of the modulation after dividing out its amplitude).
Both vary on a small patch of inverse-root-log size.
Coordinate differentiation loses one order of jet bounds. Thus
linearization with an extra jet to estimate the remainder costs
two orders in total.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open ZoomCalc Ultra Hart Reel Pack Finset Hessian
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]
  {m n : ℕ} {a b : K → K}

/-! ## The two-variable argument -/

def patch : Set K := {x | x ≲ₖ[haze] nu}

theorem nu_pos : 0 < nu := inv_pos.mpr (K.sqrt_pos.mpr K.logSize_pos)

theorem tiny : nu ≺ₖ[haze] 1 := by unfold nu; kgrow [K.logSize_pos, haze_logSize]

theorem nu_same : nu ≐ₖ[thin] 1 := by unfold nu; kgrow [K.logSize_pos]

theorem patch_delta {x} (h : x ∈ delta) : x ∈ patch := by
  show x ≲ₖ[haze] nu
  kgrow [mem_delta.mp h, nu_same]

theorem patch_plus {x y} (h : x ∈ patch) (g : y ∈ patch) : x+y ∈ patch := KBound.add h g

private theorem unit {x : K} (h : x ∈ Set.Icc 0 1) : x ≲ₖ[haze] 1 := .of_le h.1 h.2

structure Step (m : ℕ) (a : K → K) : Prop where
  map : Set.MapsTo a delta patch
  fog : Fog haze m 1 a

section

variable [GenericTheory] [ArcTheory]

omit [ArcTheory] in
theorem step (h : Fog haze m nu a) : Step m a := ⟨fun _ ht => h.val ht, h.mono tiny.bound⟩

theorem Step.add (h : Step m a) (g : Step m b) : Step m (fun t => a t+b t) :=
  ⟨fun _ ht => patch_plus (h.map ht) (g.map ht), h.fog.add g.fog⟩

omit [GenericTheory] [ArcTheory] in
theorem Step.pulse (h : Pulse a) : Step m a := ⟨fun _ ht => patch_delta (h.map ht), h.fog⟩

omit [ArcTheory] in
theorem Step.const {x} (h : x ∈ patch) : Step m (fun _ => x) := step (.constK h)

theorem Step.comp (h : Step m a) (g : Pulse b) : Step m (fun t => a (b t)) :=
  ⟨h.map.comp g.map, h.fog.comp g.fog g.map⟩

theorem pulse_comp (h : Pulse a) (g : Pulse b) : Pulse (fun t => a (b t)) :=
  ⟨h.map.comp g.map, h.fog.comp g.fog g.map⟩

structure Surface (m n : ℕ) (F : K → K → K → K) : Prop where
  lifts {t} : t ∈ delta → LiftsOn (Function.uncurry (F t)) (patch ×ˢ patch)
  fog {w a b} : Pulse w → Step m a → Step m b →
    Fog haze n 1 (fun t => F (w t) (a t) (b t))

def first (F : K → K → K → K) (t x y) :=
  difZ (fun u => F t (x+u) y) 0 1

namespace Surface
variable {F : K → K → K → K}

omit [GenericTheory] [ArcTheory] in
theorem flip (h : Surface m n F) : Surface m n (fun t x y => F t y x) :=
  ⟨fun c => (h.lifts c).comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
    (fun _ d => ⟨d.2, d.1⟩), fun w a' b' => h.fog w b' a'⟩

theorem arc (h : Surface m n F) {t x y} (c : t ∈ delta) (d : x ∈ patch) (e : y ∈ patch) :
    Arc (fun u => F t (x+u) y) :=
  (h.fog (.const c) ((Step.const d).add (.pulse .id)) (.const e)).arc

theorem line (h : Surface m n F) {t x y r} (c : t ∈ delta)
    (d : x*r ∈ patch) (e : y ∈ patch) :
    HasDifZ (fun u => F t (x*u) y) r 1 (x * first F t (x*r) y) :=
  (((h.arc c d e).hasDifZ zero_mem_delta 1).dir_smul x).congr_line
    (Filter.Eventually.of_forall fun _ => by dsimp; congr 2; karith)

variable [TransferTheory] [FilterTheory]

theorem deriv (h : Surface m (n+1) F) : Surface m n (first F) where
  lifts c := lift_der
    ((h.lifts c).comp ((LiftsOn.id.fst.fst.add LiftsOn.id.snd).pair LiftsOn.id.fst.snd)
      (fun _ e => ⟨patch_plus e.1.1 (patch_delta e.2), e.1.2⟩))
    (fun _ d => h.arc c d.1 d.2)
  fog w A B := docile (fun p q =>
    h.fog (pulse_comp w p) ((A.comp p).add (.pulse q)) (B.comp p))

variable [IntegrationTheory]

omit [TransferTheory] [FilterTheory] in
theorem mv {f g : K → K → K} {M}
    (l : ∀ t ∈ delta, LiftsOn (f t) (Set.Icc 0 1))
    (d : ∀ t ∈ delta, ∀ x ∈ Set.Icc 0 1, HasDifZ (f t) x 1 (g t x))
    (v : ∀ x ∈ Set.Icc 0 1, Fog haze n M (fun t => g t x)) :
    Fog haze n M (fun t => f t 1 - f t 0) := by
  refine fog_of_linear (fun x : Set.Icc (0:K) 1 => v x x.prop) (fun _ _ s w c h => ?_)
  obtain ⟨x, hx, e⟩ := mean_valueZ (f' := fun x => ∑ t ∈ s, w t • g t x) zero_lt_one
    (LiftsOn.sum fun t i => (LiftsOn.const (w t)).smul (l t (c t i)))
    (fun x j => HasDifZ.sum fun t i => (d t (c t i) x (Set.Ioo_subset_Icc_self j)).const_smul _)
  simp only [smul_sub, sum_sub_distrib, e, sub_zero, mul_one]
  exact h ⟨x, Set.Ioo_subset_Icc_self hx⟩

omit [TransferTheory] [FilterTheory] in
theorem compare (h : Surface m n F) (A : Step m a) (B : Step m b)
    (C D : K → K) {k M}
    (v : ∀ x ∈ Set.Icc 0 1, Fog haze k M
      (fun t => C t * (a t * first F t (a t*x) (b t)) - D t)) :
    Fog haze k M (fun t => C t * (F t (a t) (b t)-F t 0 (b t)) - D t) := by
  have p {t} (c : t ∈ delta) {x} (d : x ∈ Set.Icc (0:K) 1) : a t * x ∈ patch :=
    KBound.mul_right (A.map c) (unit d)
  refine (mv (f := fun t x => C t * F t (a t*x) (b t)- D t*x) ?_ ?_ v).congr
    (fun t _ => by dsimp; rw [mul_one, mul_zero]; karith)
  · intro t c
    exact ((LiftsOn.const _).mul ((h.lifts c).comp
      (((LiftsOn.const _).mul .id).pair (.const _)) (fun _ d => ⟨p c d, B.map c⟩))).sub
        ((LiftsOn.const _).mul .id)
  · intro t c x d
    apply HasDifZ.sub ((h.line c (p c d) (B.map c)).const_smul _)
    simpa using (HasDifZ.id (x := x) (v := 1)).const_smul (D t)

theorem step0 (h : Surface m (n+1) F) (le : n ≤ m)
    (A : Fog haze m nu a) (B : Fog haze m nu b) :
    Fog haze n nu (fun t => F t (a t) (b t)-F t 0 (b t)) := by
  simpa using h.compare (step A) (step B) (fun _ => 1) (fun _ => 0) (k := n) (M := nu)
    (fun _ d => by
      simpa using (A.down le).mul_right
        (h.deriv.fog .id (step (A.mul_right (.constK (unit d)))) (step B)))

theorem near (h : Surface m (n+1) F) (le : n ≤ m)
    (A : Fog haze m nu a) (B : Fog haze m nu b) :
    Fog haze n nu (fun t => F t (a t) (b t)-F t 0 0) :=
  ((h.step0 le A B).add (h.flip.step0 le B .zero)).congr (fun _ _ => by dsimp; karith)

/-- Linearize in the first coordinate, at the reference point. -/
theorem secant (h : Surface m (n+2) F) (le : n ≤ m)
    (A : Fog haze m nu a) (B : Fog haze m nu b)
    (i : ∀ t ∈ delta, a t ≠ 0) :
    Fog haze n nu (fun t => (a t)⁻¹ * (F t (a t) (b t)-F t 0 (b t)) - first F t 0 0) :=
  h.compare (step A) (step B) _ _ (fun _ d =>
    (h.deriv.near le (A.mul_right (.constK (unit d))) B).congr
      (fun t c => by dsimp; rw [inv_mul_cancel_left₀ (i _ c)]))

end Surface

end

/-! ## Applying the argument -/

theorem slow_sub {f g} (h : Slow f) (k : Slow g) : Slow (f-g) := by
  refine ⟨h.lifts.sub k.lifts, h.periodic.sub k.periodic,
    fun x => by simp only [Pi.sub_apply, h.half, k.half], ?_⟩
  obtain ⟨L, e⟩ := h.lip
  obtain ⟨M, d⟩ := k.lip
  refine ⟨L+M, fun x y => ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, add_mul]
  exact (abs_sub ..).trans (add_le_add (e x y) (d x y))

theorem meters_sub {x y} (h : Meters x) (k : Meters y) : Meters (x-y) := by
  refine ⟨fun i => slow_sub (h.mass i) (k.mass i), fun i => slow_sub (h.freq i) (k.freq i), ?_⟩
  intro i
  change integralZ circleZ (fun φ => x i φ-y i φ) = 0
  rw [integralZ_sub, h.mean, k.mean, sub_self]

theorem meters {x} (h : Modulation.Valid x) : Meters x := ⟨h.mass, h.freq, h.mean⟩

theorem meters_lifts {x} (h : Meters x) (i) : Lifts (x i) :=
  (h.mass i).lifts.pair (h.freq i).lifts

private theorem joint_arg {F : K → K → K → K}
    (l : LiftsOn (fun a : (K × K) × K => F a.1.1 a.1.2 a.2) ((patch ×ˢ patch) ×ˢ Set.univ)) (φ) :
    LiftsOn (Function.uncurry (fun x y => F x y φ)) (patch ×ˢ patch) :=
  l.comp (LiftsOn.id.pair (.const φ)) (fun _ d => ⟨d, trivial⟩)

section

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem fog_avg {M} {T : K → Wire} (l : ∀ t ∈ delta, Lifts (T t))
    (f : ∀ φ, Fog haze n M (fun t => T t φ)) :
    Fog haze n M (fun t => avg (T t)) := by
  simpa only [circleZ_mass, one_mul, avg] using fog_integralZ (μ := circleZ) (fun x _ => f x)
    (fun t c => (l t c).restrict _)

theorem stream_avg {T} (v : Streamer n T) : Fog haze n 1 (fun t => avg (T t)) :=
  fog_avg (fun _ c => (v.atD c).ribbon.lifts) v.fog

theorem stream_nc {T} (v : Streamer n T) (φ) :
    Fog haze n 1 (fun t => nc (T t) φ) := (v.fog φ).sub (stream_avg v)

omit [GenericTheory] in
theorem cv_slow [RibbonTheory] {V} (v : CV V) : Slow V := by
  refine ⟨v.ribbon.lifts, v.ribbon.periodic, v.half, ?_⟩
  obtain ⟨r, h⟩ := (rslope v.ribbon).exists_price
  refine ⟨mon (r-1), fun x y => ?_⟩
  obtain ⟨t, _, e⟩ := chordZ v.ribbon.lifts (rhas v.ribbon) y x
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right (by kgrow [h.apply t, mon_pos (r-1)]) (abs_nonneg _)

theorem cv_pitch [RibbonTheory] {V} (v : CV V) : Pitch (nc V) :=
  ⟨slow_sub (cv_slow v) (.const _), nc_avg V,
    fun φ => (stream_nc (n := 0) (.const v) φ).zero_val⟩

end

variable [Selection] [Limit] [Hart.Theory]

/-- Sweep plus control of displacement in tuning and the canvas argument. -/
structure StageSet (n : ℕ) (p : K → Reel) (V : K → Wire) : Prop where
  sweep : Sweep n p
  ζ : Fog haze n 1 (fun t => (p t).ζ)
  stream : Streamer n V

def anchor (p : Reel) := rootBare p.ell p.ts 1

def ratioJ (p : Reel) := (cost p)⁻¹ * p.j

def play (p : Reel) (y : K) :=
  bare p.ell p.ts 1 (y*ratioJ p) ((anchor p).z + y*p.ζ)

def bendX (p : Reel) (V : Wire) : Modulation :=
  (cost p)⁻¹ • (notes (nc V) - (p.k/2) • p.roll V)

def playX (p : Reel) (V : Wire) (x y : K) : Modulation :=
  x • (notes (nc V) - y • bendX p V)

theorem play_zero (p : Reel) : play p 0 = anchor p := by
  simp [play, anchor, rootBare, bare]

theorem play_start (p V x) : playX p V x 0 = tune (nc V) x := by
  simp [playX, tune]

theorem play_rest (p V y) : playX p V 0 y = 0 := by simp [playX]

theorem play_end {p} (h : Good p) : (play p (cost p)).j = p.j ∧ (play p (cost p)).z = p.z := by
  have e : p.ζ = (cost p)⁻¹ * (p.z-(anchor p).z) := by rw [cost, inv_inv]; rfl
  simp [play, bare, ratioJ, e, h.cost_pos.ne']

theorem ends {p} (h : Good p) :
    (play p (cost p)).finite = p.finite ∧ (play p (cost p)).d = p.d := by
  have t : (play p (cost p)).ts = p.ts := rfl
  obtain ⟨j, z⟩ := play_end h
  unfold finite Reel.d core strip piece part
  rw [U_eq t z, pair_eq t z, j, z]
  exact ⟨rfl, rfl⟩

def time (p : Reel) := 2*p.k⁻¹

theorem play_stop {p} (h : Good p) (V) :
    playX p V (time p) (cost p) = p.roll V := by
  rw [playX, bendX, smul_inv_smul₀ h.cost_pos.ne', sub_sub_cancel, smul_smul,
    show time p * (p.k/2) = 1 by unfold time; karith [inv_mul_cancel₀ h.k_ne], one_smul]

omit [Limit] [Hart.Theory] in
theorem time_ne {p} (h : Good p) : time p ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero h.k_ne)

variable {p : K → Reel} {V : K → Wire}

namespace StageSet
variable (h : StageSet n p V)
include h

theorem good {t} (c : t ∈ delta) : Stock (p t) := h.sweep.reach t c
theorem base : Stock (p 0) := h.good zero_mem_delta

theorem canvas {t} (c : t ∈ delta) : CV (V t) := h.stream.atD c

theorem anchor_eq {t} (c : t ∈ delta) : anchor (p t) = anchor (p 0) := by
  simp only [anchor, h.sweep.ell _ c, h.sweep.ts _ c]

theorem cost_eq {t} (c : t ∈ delta) : cost (p t) = cost (p 0) := by
  simp only [cost, Λ, h.sweep.ell _ c]

theorem j : Fog haze n nu (fun t => (p t).j) := h.sweep.j.mono h.base.cost_nu.1

theorem kinv : (p 0).k⁻¹ ≲ₖ[haze] nu := h.base.inv_cost.trans h.base.cost_nu.1

section

variable [GenericTheory] [ArcTheory]

omit [ArcTheory] in
theorem cost_fog : Fog haze n nu (fun t => cost (p t)) :=
  (Fog.constK h.base.cost_nu.1).congr (fun _ c => (h.cost_eq c).symm)

theorem cost_inv : Fog haze n nu⁻¹ (fun t => (cost (p t))⁻¹) :=
  h.cost_fog.inv h.base.cost_nu.2

theorem j_ratio : Fog haze n 1 (fun t => ratioJ (p t)) :=
  (h.cost_inv.mul h.j).mono (by kgrow [])

theorem z_gap : Fog haze n nu (fun t => (p t).z - (anchor (p t)).z) :=
  (h.cost_fog.mul_right h.ζ).congr (fun t c => by
    have g : 0 < K.sqrt (p t).Λ := K.sqrt_pos.mpr (h.good c).Λ_pos
    dsimp only [cost, Reel.ζ]
    rw [inv_mul_cancel_left₀ g.ne']; rfl)

end

section

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem notes_fog (i φ) : Fog haze n 1 (fun t => notes (nc (V t)) i φ) := by
  have l := (Fog.constK (show i.σ ≲ₖ[haze] 1 by kgrow [sign_abs i])).mul_left
    (stream_nc h.stream φ)
  refine fog_prod_iff.mpr ⟨l, ?_⟩
  simp only [notes, A, div_eq_mul_inv]
  exact l.mul_right (.constK (by kgrow []))

end

variable [Loom] [Stages]

theorem k : Fog haze n (p 0).k (fun t => (p t).k) := Stages.sweep_k h.sweep

theorem roll : RollFog n p V :=
  Stages.roll_fog h.sweep (fun _ => h.canvas) h.stream.fog

theorem ref {t} (c : t ∈ delta) : Stock (anchor (p t)) :=
  (h.good c).road ⟨by norm_num, by norm_num⟩

theorem ok {t} (c : t ∈ delta) : RollOK (p t) (V t) :=
  Stages.roll (h.good c) (h.canvas c)

variable [GenericTheory] [ArcTheory]

theorem time_fog : Fog haze n nu (fun t => time (p t)) :=
  (Fog.constK (by kgrow [])).mul_left ((h.k.inv .rfl).mono h.kinv)

omit [ArcTheory] in
theorem z_ref : Fog haze n 1 (fun t => (anchor (p t)).z) :=
  (Fog.constK (by kgrow [(h.ref zero_mem_delta).z_small])).congr
    (fun _ c => congrArg Reel.z (h.anchor_eq c).symm)

theorem play_good {t} (c : t ∈ delta) {y} (g : y ∈ patch) : Stock (play (p t) y) := by
  change y ≲ₖ[haze] nu at g
  refine (h.good c).bare_good ⟨by norm_num, by norm_num⟩
    (by kgrow [g, (h.good c).cost_nu, h.j_ratio.val c]) ?_
  apply (abs_add_le ..).trans
  have i : |(anchor (p t)).z| ≤ Selection.margin/4 := (h.good c).root_size
  have j : |y*(p t).ζ| < slip/4 := by kgrow [g, tiny, h.ζ.val c, slip_pos, haze_slip_inv]
  karith [i, j, Selection.room, slip_pos]

theorem bend_fog (i φ) : Fog haze n 1 (fun t => bendX (p t) (V t) i φ) := by
  have l := (h.roll.sub i φ).mono h.kinv
  have r := (h.cost_inv.smul l).const_smul (-(1/2))
  refine (r.mono (by kgrow [])).congr (fun t _ => ?_)
  ext <;> simp only [bendX, Pi.smul_apply, Pi.sub_apply, notes, A, nc, avg, screen,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> karith

variable [IntegrationTheory] [RibbonTheory]

omit [Loom] [Stages] in
theorem notes_meters {t} (c : t ∈ delta) : Meters (notes (nc (V t))) :=
  (cv_pitch (h.canvas c)).meter

theorem bend_meters {t} (c : t ∈ delta) : Meters (bendX (p t) (V t)) :=
  (meters_sub (h.notes_meters c) ((meters (h.ok c).valid).smul _)).smul _

theorem play_valid {t} (c : t ∈ delta) {x y}
    (f : x ∈ patch) (g : y ∈ patch) :
    (playX (p t) (V t) x y).Valid := by
  refine ((meters_sub (h.notes_meters c) ((h.bend_meters c).smul y)).smul x).valid
    (fun i φ => ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, Cart.size_smul]
  change y ≲ₖ[haze] nu at g
  change x ≲ₖ[haze] nu at f
  have a := Fog.ksub ((h.notes_fog i φ).bound c)
    (show Cart.size (y • bendX (p t) (V t) i φ) ≲ₖ[haze] 1 by
      rw [Cart.size_smul]
      kgrow [g, tiny, (h.bend_fog i φ).bound c])
  unfold nu at f
  kgrow [f, a, tol_pow]

theorem play_joint {t} (c : t ∈ delta) :
    RatesJoint (fun a => play (p t) a.2) (Function.uncurry (playX (p t) (V t))) (patch ×ˢ patch) := by
  refine Stages.rates_joint ?_ ?_ (fun _ u => h.play_good c u.2)
    (fun _ u => h.play_valid c u.1 u.2)
  · rw [Reel.lifts_iff]
    refine LiftsOn.pair (.pair (.const _) (.pair (.const _)
      (.pair (LiftsOn.id.snd.mul (.const _)) (.const _)))) ?_
    exact .pair (.const _) (.pair (.const _) (.pair (.const _)
      ((LiftsOn.const _).add (LiftsOn.id.snd.mul (.const _)))))
  · exact fun i => LiftsOn.id.fst.fst.smul
      ((LiftsOn.id.snd.post (meters_lifts (h.notes_meters c) i)).sub
        (LiftsOn.id.fst.snd.smul (LiftsOn.id.snd.post (meters_lifts (h.bend_meters c) i))))

theorem play_fog {w} (P : Pulse w) (A : Step n a) (B : Step n b) :
    RatesFog n (fun t => play (p (w t)) (b t))
      (fun t => playX (p (w t)) (V (w t)) (a t) (b t)) := by
  refine Stages.rates_fog (fun _ c => h.play_good (P.map c) (B.map c))
    (fun _ c => h.play_valid (P.map c) (A.map c) (B.map c))
    (fun _ c => (h.sweep.ts _ (P.map c)).trans (h.sweep.ts _ (P.map zero_mem_delta)).symm)
    (B.fog.mul_left (h.j_ratio.comp P.fog P.map))
    ((h.z_ref.comp P.fog P.map).add (B.fog.mul_left (h.ζ.comp P.fog P.map))) ?_
  intro i φ
  have e := B.fog.smul ((h.bend_fog i φ).comp P.fog P.map)
  rw [mul_one] at e
  exact (A.fog.smul (((h.notes_fog i φ).comp P.fog P.map).sub e)).mono (by kgrow [])

theorem surface_finite (i φ) : Surface n n (fun t x y =>
    (play (p t) y).finite (playX (p t) (V t) x y) i φ) :=
  ⟨fun {t} c => joint_arg (F := fun x y =>
    (play (p t) y).finite (playX (p t) (V t) x y) i) ((h.play_joint c).finite i) φ,
    fun P A B => (h.play_fog P A B).finite i φ⟩

theorem surface_d (i φ) : Surface n n (fun t x y =>
    (play (p t) y).d (playX (p t) (V t) x y) i φ) :=
  ⟨fun {t} c => joint_arg (F := fun x y =>
    (play (p t) y).d (playX (p t) (V t) x y) i) ((h.play_joint c).d i) φ,
    fun P A B => (h.play_fog P A B).d i φ⟩

end StageSet

/-- Conclusion for a rate. `r` is the rolled rate, `q` the
unmodulated one, `f` the linearization and `l` the unmodulated
reference. -/
structure Taylor (n : ℕ) (p : K → Reel) (r q f l : K → K) : Prop where
  start : Fog haze n 1 l
  slope : Fog haze n 1 f
  drift : Fog haze n nu (fun t => q t-l t)
  error : Fog haze n nu (fun t => (p t).k * (r t-q t) - 2*f t)

namespace StageSet

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

variable [Loom] [Stages] [TransferTheory] [FilterTheory]
variable (h : StageSet (n+2) p V)
include h

private theorem taylor {r q f l} {F : K → K → K → K} (s : Surface (n+2) (n+2) F)
    (e : ∀ t ∈ delta,
      F t (time (p t)) (cost (p t)) = r t ∧ F t 0 (cost (p t)) = q t ∧
      F t 0 0 = l t ∧ first F t 0 0 = f t) :
    Taylor n p r q f l := by
  have z : Step (n+2) (fun _ => 0) := step .zero
  refine ⟨((s.fog .id z z).down (by omega)).congr (fun _ c => (e _ c).2.2.1),
    ((s.deriv.fog .id z z).down (by omega)).congr (fun _ c => (e _ c).2.2.2),
    ((s.near (by omega) .zero h.cost_fog).down (by omega)).congr
      (fun _ c => congrArg₂ _ (e _ c).2.1 (e _ c).2.2.1), ?_⟩
  refine (((s.secant (by omega) h.time_fog h.cost_fog
    (fun _ c => time_ne (h.good c))).const_smul 2).mono (by kgrow [])).congr ?_
  intro t c
  dsimp
  obtain ⟨u, v, _, w⟩ := e t c
  rw [u, v, w, time, mul_inv, inv_inv]
  karith

variable [RibbonTheory]

theorem low (i φ) :
    Taylor n p (fun t => (p t).finite ((p t).roll (V t)) i φ) (fun t => (p t).finite 0 i φ)
      (fun t => finiteV (anchor (p t)) (nc (V t)) i φ)
      (fun t => (anchor (p t)).finite 0 i φ) :=
  h.taylor (h.surface_finite i φ) (fun t c => by
    simp only [first, play_stop (h.good c), play_rest, (ends (h.good c)).1,
      play_zero, zero_add, play_start, tune0, true_and]; rfl)

theorem high (i φ) :
    Taylor n p (fun t => (p t).d ((p t).roll (V t)) i φ) (fun t => (p t).d 0 i φ)
      (fun t => widthV (anchor (p t)) (nc (V t)) i φ)
      (fun t => (anchor (p t)).d 0 i φ) :=
  h.taylor (h.surface_d i φ) (fun t c => by
    simp only [first, play_stop (h.good c), play_rest, (ends (h.good c)).2,
      play_zero, zero_add, play_start, tune0, true_and]; rfl)

end StageSet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal
