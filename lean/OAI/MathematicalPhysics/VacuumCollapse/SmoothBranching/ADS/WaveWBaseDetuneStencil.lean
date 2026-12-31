module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PatchZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusKModel

/-!
# Patch regularity in the lab frame

Rules for `zpatch`, supplementing `Detune.Ink`:

* collar geometry and FG operators;
* properties of phase and speed;
* local operators in the lab equations.

For local operators the rule requires joint regularity of field inputs
on the graph of the evaluation. For operators involving values and no
derivatives, we can require just regularity of the evaluation itself.

We don't treat division through the wall (`res`, `linRes`) here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

open scoped ZPatch

open ZoomCalc Wave
open scoped Matrix ZFast

section
variable [Zoom] {X R : Type} [Arcs X] [Reps X R] [KClose X] {s : Set X}

namespace PatchZ.Geo

@[zpatch] theorem tx {t : X → K} {n : ℕ} {v : X → KV n}
    (ht : PatchZ t s) (hv : PatchZ v s) :
    PatchZ (fun x => ktx (t x) (v x)) s :=
  ht.cons hv

@[zpatch] theorem put {A T : Type} [Arcs A] [Reps A T] {a : X → A} {b : X → Fin 3 → A}
    (ha : PatchZ a s) (hb : PatchZ b s) :
    PatchZ (fun x => Collar.put (a x) (b x)) s :=
  ha.cons hb

variable {t y : X → K} {v w : X → KV 3} {D : X → KMat 3 3} {q : X → KV 4}
variable (ht : PatchZ t s) (hy : PatchZ y s)
variable (hv : PatchZ v s) (hw : PatchZ w s) (hD : PatchZ D s) (hq : PatchZ q s)

include ht hv hw hD in
@[zpatch] theorem block :
    PatchZ (fun x => Collar.block (t x) (v x) (w x) (D x)) s := by
  zpatch [ht, hv, hw, hD] unfolding [Collar.block]

include hD in
@[zpatch] theorem border :
    PatchZ (fun x => Collar.border (D x)) s := by
  zpatch [hD] unfolding [Collar.border]

include hq in
@[zpatch] theorem tail :
    PatchZ (fun x => Collar.tail (q x)) s := by
  zpatch [hq] unfolding [Collar.tail]

include hv in
@[zpatch] theorem nn :
    PatchZ (fun x => Collar.nn (v x)) s := by
  zpatch [hv] unfolding [Collar.nn]

include hv in
@[zpatch] theorem proj :
    PatchZ (fun x => Collar.proj (v x)) s := by
  zpatch [hv] unfolding [Collar.proj]

include hv hw in
@[zpatch] theorem spin :
    PatchZ (fun x => Collar.spin (v x) (w x)) s := by
  zpatch [hv, hw] unfolding [Collar.spin]

include ht hv hw in
@[zpatch] theorem tilt :
    PatchZ (fun x => Collar.tilt (t x) (v x) (w x)) s := by
  zpatch [ht, hv, hw] unfolding [Collar.tilt]

include ht hv hw in
@[zpatch] theorem wtilt :
    PatchZ (fun x => Collar.wtilt (t x) (v x) (w x)) s := by
  zpatch [ht, hv, hw] unfolding [Collar.wtilt]

variable [GenericTheory] [KModel X] [ArcTheory]

include hy in
@[zpatch] theorem co :
    PatchZ (fun x => Collar.co (y x)) s := by
  zpatch [hy] unfolding [Collar.co]
  exact fun _ _ => by norm_num

include hy hv in
@[zpatch] theorem tang :
    PatchZ (fun x => Collar.tang (y x) (v x)) s := by
  zpatch [hy, hv] unfolding [Collar.tang]
  exact fun _ _ => by norm_num

include hv in
@[zpatch] theorem factor :
    PatchZ (fun x => Collar.factor (v x)) s := by
  zpatch [hv] unfolding [Collar.factor]
  exact fun _ _ => (add_pos_of_pos_of_nonneg one_pos (by rw [← krad_sq]; exact sq_nonneg _)).ne'

include hq in
@[zpatch] theorem z :
    PatchZ (fun x => Collar.z (q x)) s := by
  zpatch [hq] unfolding [Collar.z]

include hq in
@[zpatch] theorem g :
    PatchZ (fun x => Collar.g (q x)) s := by
  zpatch [hq] unfolding [Collar.g]

include ht hv hq in
@[zpatch] theorem shift :
    PatchZ (fun x => Collar.shift (t x) (v x) (q x)) s := by
  zpatch [ht, hv, hq] unfolding [Collar.shift]

variable (byY : ∀ x ∈ s, |y x| < 2) (byV : ∀ x ∈ s, v x ≠ 0)

omit [GenericTheory] [KModel X] [ArcTheory] in
private theorem pole {a : K} (h : |a| < 2) : 2 + a ≠ 0 :=
  (neg_lt_iff_pos_add'.mp (abs_lt.mp h).1).ne'

include hy byY in
@[zpatch] theorem rad :
    PatchZ (fun x => Collar.rad (y x)) s := by
  zpatch [hy] unfolding [Collar.rad]
  exact fun _ hx => pole (byY _ hx)

include hy byY in
@[zpatch] theorem slope :
    PatchZ (fun x => Collar.slope (y x)) s := by
  zpatch [hy] unfolding [Collar.slope]
  exact fun _ hx => pow_ne_zero _ (pole (byY _ hx))

include hy ht hv byY in
@[zpatch] theorem pt :
    PatchZ (fun x => Collar.pt (y x) (t x) (v x)) s := by
  zpatch [hy, ht, hv] unfolding [Collar.pt]
  exact byY

include hy hv byY in
@[zpatch] theorem frame :
    PatchZ (fun x => Collar.frame (y x) (v x)) s := by
  zpatch [hy, hv] unfolding [Collar.frame]
  exact byY

include hy hv byY in
@[zpatch] theorem invFrame :
    PatchZ (fun x => Collar.invFrame (y x) (v x)) s := by
  zpatch [hy, hv] unfolding [Collar.invFrame]
  · exact byY
  · exact fun x hx => div_ne_zero (by norm_num) (pow_ne_zero _ (pole (byY x hx)))
  · exact fun x hx => div_ne_zero (sub_ne_zero.mpr (abs_lt.mp (byY x hx)).2.ne') (pole (byY x hx))

variable (byT : ∀ x ∈ s, 0 ≤ t x)

include ht byT in
@[zpatch] theorem invRad :
    PatchZ (fun x => Collar.invRad (t x)) s := by
  zpatch [ht] unfolding [Collar.invRad]
  exact fun _ hx => (add_pos_of_pos_of_nonneg one_pos (byT _ hx)).ne'

variable [ElemTheory]

include hv byV in
omit [ArcTheory] in
@[zpatch] theorem radius :
    PatchZ (fun x => Collar.radius (v x)) s := by
  zpatch [hv] unfolding [Collar.radius]
  exact fun _ hx => by rw [← krad_sq]; exact pow_ne_zero _ (KSph.krad_ne (byV _ hx))

variable [Cal.ZoomTheory] [Collar.Theory]

include hv byV in
@[zpatch] theorem unit :
    PatchZ (fun x => Collar.unit (v x)) s := by
  zpatch [hv] unfolding [Collar.unit]
  · exact byV
  · exact fun _ hx => (Collar.radius_pos (byV _ hx)).ne'

include hv byV in
@[zpatch] theorem yOf :
    PatchZ (fun x => Collar.yOf (v x)) s := by
  zpatch [hv] unfolding [Collar.yOf]
  · exact byV
  · exact fun _ _ => Collar.radius_nonneg _

include ht hv byV in
@[zpatch] theorem slide :
    PatchZ (fun x => Collar.slide (t x) (v x)) s := by
  zpatch [ht, hv] unfolding [Collar.slide]
  exact byV

include hv byV in
@[zpatch] theorem turn :
    PatchZ (fun x => Collar.turn (v x)) s := by
  zpatch [hv] unfolding [Collar.turn]
  · exact byV
  · exact fun _ hx => (Collar.radius_pos (byV _ hx)).ne'

include hv byV in
@[zpatch] theorem invTurn :
    PatchZ (fun x => Collar.invTurn (v x)) s := by
  zpatch [hv] unfolding [Collar.invTurn]
  exact byV

variable (byTail : ∀ x ∈ s, Collar.tail (q x) ≠ 0) (byHead : ∀ x ∈ s, |q x 0| < 2)

include ht hq byTail byHead in
@[zpatch] theorem col :
    PatchZ (fun x => Collar.col (t x) (q x)) s := by
  zpatch [ht, hq] unfolding [Collar.col]
  all_goals assumption

include ht hq byTail in
@[zpatch] theorem invCol :
    PatchZ (fun x => Collar.invCol (t x) (q x)) s := by
  zpatch [ht, hq] unfolding [Collar.invCol]
  exact byTail

include hq byTail byHead in
@[zpatch] theorem jacCol :
    PatchZ (fun x => Collar.jacCol (q x)) s := by
  zpatch [hq] unfolding [Collar.jacCol]
  all_goals assumption

end PatchZ.Geo

/-! ## FG -/

namespace PatchZ.Reader

@[local zpatch high] private theorem map_id {ι κ : Type} {A : X → Matrix ι κ K}
    (hA : PatchZ A s) : PatchZ (fun x => (A x).map (algebraMap K K)) s :=
  hA

variable [GenericTheory] [KModel X] [ArcTheory]
variable {y t : X → K} {v : X → KV 3} {p : X → KV 4}
variable (hy : PatchZ y s) (ht : PatchZ t s) (hv : PatchZ v s) (hp : PatchZ p s)
variable (small : ∀ x ∈ s, |y x| < 2)
variable {g : X → FG.Disk K K}

include hp in
@[zpatch] theorem base : PatchZ (fun x => FG.base K (p x)) s := by
  zpatch [hp] unfolding [FG.base]

section
variable (hg : PatchZ (fun x => g x (Collar.pt (y x) (t x) (v x))) s)
include hy hv small hg

@[zpatch] theorem pack : PatchZ (fun x => FG.pack (g x) (y x) (t x) (v x)) s := by
  zpatch [hy, hv, hg] unfolding [FG.pack]
  exact small

@[zpatch] theorem gamma : PatchZ (fun x => FG.gamma (g x) (y x) (t x) (v x)) s := by
  zpatch [hy, hv, hg] unfolding [FG.gamma]
  exact small

end

include hv in
@[zpatch] theorem wall (hg : PatchZ (fun x => g x (Collar.pt 0 (t x) (v x))) s) :
    PatchZ (fun x => FG.wall (g x) (t x) (v x)) s :=
  gamma (.const 0) hv (fun _ _ => by norm_num) hg

section
variable [KCartDiff] (n : ℕ)
variable (hg : PatchZ (Function.uncurry g) (over s (fun x => Collar.pt 0 (t x) (v x))))
include ht hv

include hg in
@[zpatch] theorem packCoef :
    PatchZ (fun x => FG.packCoef n (g x) (t x) (v x)) s := by
  zpatch [hg, ht, hv] unfolding [FG.packCoef]
  · exact fun _ hx => hx
  · exact fun _ _ => by norm_num
  · exact fun _ hx => ⟨_, hx, rfl⟩

include hg in
@[zpatch] theorem coef :
    PatchZ (fun x => FG.coef n (g x) (t x) (v x)) s := by
  zpatch [hg, ht, hv] unfolding [FG.coef]
  · exact fun _ hx => hx
  · exact fun _ _ => by norm_num
  · exact fun _ hx => ⟨_, hx, rfl⟩

@[zpatch] theorem rayCoef {f : X → KV 4 → K}
    (hf : PatchZ (Function.uncurry f) (over s (fun x => Collar.pt 0 (t x) (v x)))) :
    PatchZ (fun x => FG.rayCoef n (f x) (t x) (v x)) s := by
  zpatch [hf, ht, hv] unfolding [FG.rayCoef]
  · exact fun _ hx => hx
  · exact fun _ _ => by norm_num
  · exact fun _ hx => ⟨_, hx, rfl⟩

variable {ι κ : Type} [Finite ι] [Finite κ]

@[zpatch] theorem rayCoefV {f : X → KV 4 → ι → K}
    (hf : PatchZ (Function.uncurry f) (over s (fun x => Collar.pt 0 (t x) (v x)))) (k : ℕ) :
    PatchZ (fun x => FG.rayCoefV k (f x) (t x) (v x)) s := by
  zpatch [hf, ht, hv] unfolding [FG.rayCoefV]

@[zpatch] theorem rayCoefM {f : X → KV 4 → Matrix ι κ K}
    (hf : PatchZ (Function.uncurry f) (over s (fun x => Collar.pt 0 (t x) (v x)))) (k : ℕ) :
    PatchZ (fun x => FG.rayCoefM k (f x) (t x) (v x)) s := by
  zpatch [hf, ht, hv] unfolding [FG.rayCoefM]

end

variable [Cal.ZoomTheory] [Collar.Theory]

include hy hv small in
@[zpatch] theorem unpack {A : X → KMat 4 4} (hA : PatchZ A s) :
    PatchZ (fun x => FG.unpack (y x) (v x) (A x)) s := by
  zpatch [hy, hv, hA] unfolding [FG.unpack]
  · exact fun _ _ => pow_ne_zero _ (Collar.co_pos _).ne'
  · exact small

include hy hv small in
@[zpatch] theorem lay {A : X → KMat 3 3} (hA : PatchZ A s) :
    PatchZ (fun x => FG.lay (y x) (v x) (A x)) s := by
  zpatch [hy, hv, hA] unfolding [FG.lay]
  exact small

variable [ElemTheory]

include hp in
@[zpatch] theorem collar (hg : PatchZ (fun x => g x (Collar.col (t x) (p x))) s)
    (head : ∀ x ∈ s, |p x 0| < 2) (tail : ∀ x ∈ s, Collar.tail (p x) ≠ 0) :
    PatchZ (fun x => FG.collar (g x) (t x) (p x)) s := by
  zpatch [hp, hg] unfolding [FG.collar]
  all_goals assumption

open Collar (radius unit)

include hv in
@[zpatch] theorem patch {b : X → FG.Wall K K}
    (hb : PatchZ (fun x => b x (t x + radius (v x) - 1) (unit (v x))) s)
    (hv' : ∀ x ∈ s, v x ≠ 0) :
    PatchZ (fun x => FG.patch (b x) (t x) (v x)) s := by
  zpatch [hv, hb] unfolding [FG.patch]
  exact hv'

variable [KCartDiff]
include hv

section
omit [Cal.ZoomTheory] [Collar.Theory] [ElemTheory]
variable {b c : X → KV 3 → KMat 3 3}
variable (hb : PatchZ (Function.uncurry b) (over s v))
variable (hc : PatchZ (Function.uncurry c) (over s v))
variable (detB : ∀ x ∈ s, (b x (v x)).det ≠ 0)
include hb detB

@[zpatch] theorem negSch :
    PatchZ (fun x => FG.negSch (b x) (v x)) s := by
  zpatch [hv, hb] unfolding [FG.negSch]
  · exact detB
  · exact fun _ _ => by norm_num
  · exact fun _ hx => ⟨_, hx, rfl⟩

include hc in
@[zpatch] theorem dNegSch :
    PatchZ (fun x => FG.dNegSch (b x) (c x) (v x)) s := by
  zpatch [hv, hb, hc] unfolding [FG.dNegSch]
  · exact detB
  · exact fun _ _ => by norm_num
  · exact fun _ hx => ⟨_, hx, rfl⟩

end

-- For target, restrict to unit evaluation points.

variable {b c : X → FG.Wall K K}
variable (hb : PatchZ (fun p => b p.1 p.2.1 p.2.2) (over s (fun x => (t x, v x))))
variable (hc : PatchZ (fun p => c p.1 p.2.1 p.2.2) (over s (fun x => (t x, v x))))
variable (circle : ∀ x ∈ s, v x ⬝ᵥ v x = 1)
variable (detB : ∀ x ∈ s, (b x (t x) (v x)).det ≠ 0)
include circle

omit hv [Arcs X] [KClose X] [GenericTheory] [KModel X] [ArcTheory] [ElemTheory] [KCartDiff] in
include detB in
private theorem det_patch :
    ∀ x ∈ s, (FG.patch (b x) (t x) (v x)).det ≠ 0 := by
  intro x hx
  have w := circle x hx
  simpa [FG.patch, Collar.radius_unit w, Collar.unit_eq w, Collar.turn_unit w] using detB x hx

include ht hb

omit hv [KCartDiff] in
private theorem chart :
    PatchZ (fun p => FG.patch (b p.1) (t p.1) p.2) (over s v) := by
  zpatch [hb, ht]
  · exact fun _ hx => hx
  · exact fun x hx => KSph.val_ne_zero (⟨v x, circle x hx⟩ : KS2)
  · intro x hx
    rw [Collar.radius_unit (circle x hx), Collar.unit_eq (circle x hx), add_sub_cancel_right]
    exact ⟨x, hx, rfl⟩

include detB

@[zpatch] theorem target : PatchZ (fun x => FG.target (b x) (t x) (v x)) s :=
  negSch hv (chart ht hb circle) (det_patch circle detB)

include hc in
@[zpatch] theorem dTarget : PatchZ (fun x => FG.dTarget (b x) (c x) (t x) (v x)) s :=
  dNegSch hv (chart ht hb circle) (chart ht hc circle) (det_patch circle detB)

end PatchZ.Reader

namespace PatchZ.Stencil

variable {γ B a b : X → KMat 3 3} {v : X → KV 3}

@[zpatch] theorem skewAxle (hv : PatchZ v s) :
    PatchZ (fun x => Lab.skewAxle (v x)) s := by
  zpatch [hv] unfolding [Lab.skewAxle]

variable [GenericTheory] [KModel X] [ArcTheory]

@[zpatch] theorem angular (hv : PatchZ v s) (ha : PatchZ a s) :
    PatchZ (fun x => atf (v x) (a x)) s := by
  unfold atf
  simp only [show ⇑(algebraMap K K) = _root_.id from rfl, Function.id_comp]
  zpatch [hv, ha] unfolding [ATF.tang]
  exact fun _ _ => two_ne_zero

@[zpatch] theorem conormal [KGeom] {p : X → KV 4} (hp : PatchZ p s)
    (h : ∀ x ∈ s, ADS.space (p x) ≠ 0) :
    PatchZ (fun x => Lab.conormal (p x)) s := by
  zpatch [hp] unfolding [Lab.conormal]
  · exact h
  · exact fun _ hx => KSph.krad_ne (h _ hx)

private theorem normal [KGeom] {p : X → KV 4}
    (h : ∀ x ∈ s, ADS.space (p x) ≠ 0) :
    PatchZ (Function.uncurry (fun _ => Lab.conormal)) (over s p) := by
  zpatch
  exact h

variable [ElemTheory]
variable (hg : PatchZ γ s) (hB : PatchZ B s) (d : ∀ x ∈ s, (γ x).det ≠ 0)
include hg hB d

@[zpatch] theorem wallDensity :
    PatchZ (fun x => Lab.wallDensity (γ x) (B x)) s := by
  zpatch [hg, hB] unfolding [Lab.wallDensity]
  exact d

@[zpatch] theorem dWallDensity (ha : PatchZ a s) (hb : PatchZ b s) :
    PatchZ (fun x => Lab.dWallDensity (γ x) (B x) (a x) (b x)) s := by
  zpatch [hg, hB, ha, hb] unfolding [Lab.dWallDensity]
  exact d

end PatchZ.Stencil

end

/-! ## Two scaling identities -/

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Arcs X] [Reps X R] [KClose X] {s : Set X}

namespace Wave.Lab

open Ext WAction

theorem det_phys_ne {g : LabTen} {θ : Phase} {p : KV 4} (d : (g θ p).det ≠ 0) (hz : kZ p ≠ 0) :
    (Lab.phys g θ p).det ≠ 0 := by
  rw [Lab.phys, WAction.phys, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hz))) d

theorem lsq_phys (g : LabTen) (θ : Phase) (ξ : KV 4 → KV 4) {p : KV 4} (hz : kZ p ≠ 0)
    (d : (g θ p).det ≠ 0) :
    Skin.lsq (Lab.phys g θ) ξ p = kZ p ^ 2 * Skin.lsq (g θ) ξ p := by
  let := invertibleOfNonzero (inv_ne_zero (pow_ne_zero 2 hz))
  unfold Skin.lsq Skin.w
  rw [Lab.phys, WAction.phys, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr d), invOf_eq_inv,
    inv_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

end Wave.Lab

/-! ## Phase and speed -/

namespace PatchZ.Phases

variable {θ ν : X → Phase} {σ τ : X → Speed} {c : X → K}

@[zpatch] theorem eval (h : PatchZ θ s) (i : Site) :
    PatchZ (fun x => θ x i) s :=
  h.post ⟨fun p => p (rep i), fun _ _ _ hx => hx (.rep i)⟩
    (fun _ hf _ => hf i)

@[zpatch low] theorem plus (h : PatchZ θ s) (k : PatchZ ν s) :
    PatchZ (fun x => θ x + ν x) s :=
  (h.pair k).post ⟨fun p => p.1 + p.2, fun _ _ _ hx => hx.fst.add hx.snd⟩
    (fun _ hf _ i => (hf.fst i).add (hf.snd i))

@[zpatch low] theorem negative (h : PatchZ θ s) :
    PatchZ (fun x => -θ x) s :=
  h.post ⟨fun p => -p, fun _ _ _ hx => hx.neg⟩ (fun _ hf _ i => (hf i).neg)

@[zpatch low] theorem minus (h : PatchZ θ s) (k : PatchZ ν s) :
    PatchZ (fun x => θ x - ν x) s := by
  simpa only [sub_eq_add_neg] using plus h (negative k)

@[zpatch low] theorem scale (hc : PatchZ c s) (h : PatchZ θ s) :
    PatchZ (fun x => c x • θ x) s :=
  (hc.pair h).post ⟨fun p => p.1 • p.2, fun _ _ _ hx => hx.fst.smul hx.snd⟩
    (fun _ hf _ i => hf.fst.smul (hf.snd i))

@[zpatch] theorem triple (h : PatchZ σ s) :
    PatchZ (fun x => (σ x).triple) s :=
  h.post ⟨(fun t => t), fun _ _ _ ht => ht⟩ (fun _ hf _ => hf)

@[zpatch] theorem d0 (h : PatchZ σ s) : PatchZ (fun x => (σ x).d0) s :=
  (triple h).fst

@[zpatch] theorem spin (h : PatchZ σ s) : PatchZ (fun x => (σ x).Ω) s :=
  (triple h).snd.fst

@[zpatch] theorem drift (h : PatchZ σ s) : PatchZ (fun x => (σ x).ν) s :=
  (triple h).snd.snd

@[zpatch] theorem speed {ω : X → KV 3}
    (hc : PatchZ c s) (hω : PatchZ ω s) (hν : PatchZ ν s) :
    PatchZ (fun x => Speed.mk (c x) (ω x) (ν x)) s :=
  (hc.pair (hω.pair hν)).post (g := fun p : K × KV 3 × Phase => Speed.mk p.1 p.2.1 p.2.2)
    ⟨(fun t => t), fun _ _ _ ht => ht⟩ (fun _ hf _ => hf)

@[zpatch low] theorem speed_add (h : PatchZ σ s) (k : PatchZ τ s) :
    PatchZ (fun x => σ x + τ x) s :=
  speed ((d0 h).add (d0 k)) ((spin h).add (spin k)) (plus (drift h) (drift k))

@[zpatch low] theorem speed_neg (h : PatchZ σ s) :
    PatchZ (fun x => -σ x) s :=
  speed (d0 h).neg (spin h).neg (negative (drift h))

@[zpatch low] theorem speed_sub (h : PatchZ σ s) (k : PatchZ τ s) :
    PatchZ (fun x => σ x - τ x) s :=
  speed ((d0 h).sub (d0 k)) ((spin h).sub (spin k)) (minus (drift h) (drift k))

@[zpatch low] theorem speed_smul (hc : PatchZ c s) (h : PatchZ σ s) :
    PatchZ (fun x => c x • σ x) s :=
  speed (hc.smul (d0 h)) (hc.smul (spin h)) (scale hc (drift h))

end PatchZ.Phases

/-! ## Fields -/

namespace PatchZ.Stencil

variable {θ ν : X → Phase} {σ : X → Speed}
variable {p : X → KV 4} {q : X → KCyl}
variable (hθ : PatchZ θ s) (hν : PatchZ ν s) (hσ : PatchZ σ s)
variable (hp : PatchZ p s) (hq : PatchZ q s)
variable {A T : Type} [Arcs A] [Reps A T]

@[zpatch] theorem stamp {f : X → Lab.TField A}
    (hf : PatchZ (fun x => f x (θ x + p x 0 • ν x) (p x)) s) :
    PatchZ (fun x => Lab.stamp (ν x) (f x) (θ x) (p x)) s := hf

@[zpatch] theorem unstamp {f : X → Lab.TField A}
    (hf : PatchZ (fun x => f x (θ x - p x 0 • ν x) (p x)) s) :
    PatchZ (fun x => Lab.unstamp (ν x) (f x) (θ x) (p x)) s := hf

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup T] [Module ℝ T] [RepsCart A T]

@[zpatch] theorem oddW {f : X → Lab.WField A}
    (h : PatchZ (fun x => f x (θ x) (q x)) s)
    (k : PatchZ (fun x => f x (θ x) ((q x).1 + K.pi, (q x).2)) s) :
    PatchZ (fun x => Lab.oddW (f x) (θ x) (q x)) s :=
  (const _).smul (h.sub k)

include hp hσ in
@[zpatch] theorem co :
    PatchZ (fun x => Lab.co (σ x) (p x)) s := by
  zpatch [hp, hσ] unfolding [Lab.co]

include hp hσ in
@[zpatch] theorem pullT {g : X → Lab.LabTen}
    (hg : PatchZ (fun x => g x (θ x) (p x)) s) :
    PatchZ (fun x => Lab.pullT (σ x) (g x) (θ x) (p x)) s := by
  zpatch [hσ, hp, hg] unfolding [Lab.pullT]

variable [GenericTheory] [KModel X]

section
variable [KCartDiff]

include hθ hν in
@[zpatch] theorem dPhase [TorusTheory] {Y : Type} {f : X → Phase → Y → A} {y : X → Y}
    (hf : PatchZ (fun p => f p.1 p.2 (y p.1)) (over s θ)) :
    PatchZ (fun x => Lab.dPhase (ν x) (f x) (θ x) (y x)) s := by
  apply difZ_of_line
  zpatch [hf, hθ, hν]
  · exact fun _ hx => hx
  · intro x hx
    rw [zero_smul, add_zero]
    exact ⟨_, hx, rfl⟩

include hq in
@[zpatch] theorem wTime {f : X → Lab.WField A}
    (hf : PatchZ (fun p => f p.1 (θ p.1) p.2) (over s q)) :
    PatchZ (fun x => Lab.wTime (f x) (θ x) (q x)) s := by
  zpatch [hq, hf] unfolding [Lab.wTime]
  · exact fun _ hx => hx
  · exact fun _ hx => ⟨_, hx, rfl⟩

end

include hσ in
omit [GenericTheory] [KModel X] in
@[zpatch] theorem wCo {v : X → KS2} (hv : PatchZ v s) :
    PatchZ (fun x => Lab.wCo (σ x) (v x)) s := by
  zpatch [hσ, hv] unfolding [Lab.wCo]

variable [ArcTheory]

include hσ hp in
@[zpatch] theorem bgT :
    PatchZ (fun x => Lab.bgT (σ x) (θ x) (p x)) s := by
  zpatch [hσ, hp] unfolding [Lab.bgT]

include hq in
omit [ArcTheory] in
@[zpatch] theorem wAxle [KGeom] [KCartDiff] {f : X → Lab.WallTen} {b : X → KV 3}
    (hf : PatchZ (fun p => f p.1 (θ p.1) p.2) (over s q))
    (hb : PatchZ b s) :
    PatchZ (fun x => Lab.wAxle (b x) (f x) (θ x) (q x)) s := by
  zpatch [hb, hq, hf] unfolding [Lab.wAxle]
  · exact fun _ hx => hx
  · exact fun _ _ => KSph.val_ne_zero _
  · intro x hx
    rw [KSph.toSph_val_self]
    exact ⟨_, hx, rfl⟩
  · exact fun _ hx => ⟨_, hx, rfl⟩

variable {g h : X → Lab.LabTen}

section
include hq
variable (hg : PatchZ (fun p => g p.1 (θ p.1) p.2) (over s (fun x => ktx (q x).1 (q x).2.1)))

include hg in
@[zpatch] theorem coef [KCartDiff] (n : ℕ) :
    PatchZ (fun x => Lab.coef n (g x) (θ x) (q x)) s := by
  zpatch [hq, hg] unfolding [Lab.coef]
  intro x hx
  rw [Collar.pt, show Collar.rad (0 : K) = 1 by norm_num [Collar.rad], one_smul]
  exact ⟨_, hx, rfl⟩

variable [Cal.ZoomTheory] [Collar.Theory]
variable (pos : ∀ x ∈ s, 0 < 1 + (σ x).d0)
include pos hσ

@[zpatch] theorem inert {f : X → Lab.WallTen}
    (hf : PatchZ (fun x => f x (θ x) (q x)) s) :
    PatchZ (fun x => Lab.inert (σ x) (f x) (θ x) (q x)) s := by
  zpatch [hσ, hq, hf] unfolding [Lab.inert]
  intro x hx
  rw [Lab.wCo, Collar.det_wtilt _ _ (q x).2.2]
  exact (pos x hx).ne'

variable [KCartDiff]
include hg

@[zpatch] theorem dDrive :
    PatchZ (fun x => Lab.dDrive (σ x) (g x) (θ x) (q x)) s := by
  zpatch [hσ, hq, hg] unfolding [Lab.dDrive]
  exact pos

@[zpatch] theorem drive :
    PatchZ (fun x => Lab.drive (σ x) (g x) (θ x) (q x)) s := by
  zpatch [hσ, hq, hg] unfolding [Lab.drive]
  exact pos

variable [ElemTheory]
variable (hh : PatchZ (fun p => h p.1 (θ p.1) p.2) (over s (fun x => ktx (q x).1 (q x).2.1)))
variable (d : ∀ x ∈ s, (Lab.dDrive (σ x) (g x) (θ x) (q x)).det ≠ 0)
include d

private theorem momentum :
    PatchZ (fun x => atf (q x).2.1 (Lab.wallDensity
      (Lab.dDrive (σ x) (g x) (θ x) (q x))
      (Lab.inert (σ x) (Lab.coef 3 (g x)) (θ x) (q x)))) s := by
  zpatch [hσ, hq, hg]
  · exact pos
  · exact d

include hh in
private theorem dMomentum :
    PatchZ (fun x => atf (q x).2.1 (Lab.dWallDensity
      (Lab.dDrive (σ x) (g x) (θ x) (q x))
      (Lab.inert (σ x) (Lab.coef 3 (g x)) (θ x) (q x))
      (Lab.dDrive (σ x) (h x) (θ x) (q x))
      (Lab.inert (σ x) (Lab.coef 3 (h x)) (θ x) (q x)))) s := by
  zpatch [hσ, hq, hg, hh]
  · exact pos
  · exact d

variable (hg' : PatchZ (fun p => g p.1 (θ p.1) p.2)
  (over s (fun x => ktx ((q x).1 + K.pi) (q x).2.1)))
variable (hh' : PatchZ (fun p => h p.1 (θ p.1) p.2)
  (over s (fun x => ktx ((q x).1 + K.pi) (q x).2.1)))
variable (d' : ∀ x ∈ s, (Lab.dDrive (σ x) (g x) (θ x) ((q x).1 + K.pi, (q x).2)).det ≠ 0)
include hg' d'

@[zpatch] theorem mom :
    PatchZ (fun x => Lab.mom (σ x) (g x) (θ x) (q x)) s := by
  apply oddW
  · exact momentum hσ hq hg pos d
  · exact momentum hσ ((hq.fst.add (.const _)).pair hq.snd) hg' pos d'

include hh hh' in
@[zpatch] theorem dmom :
    PatchZ (fun x => Lab.dmom (σ x) (g x) (h x) (θ x) (q x)) s := by
  apply oddW
  · exact dMomentum hσ hq hg pos hh d
  · exact dMomentum hσ ((hq.fst.add (.const _)).pair hq.snd) hg' pos hh' d'

end

/-! ## Stamped local operators -/

include hp

variable (inside : ∀ x ∈ s, ADS.kZ (p x) ≠ 0)

include inside in
@[zpatch] theorem physical (hg : PatchZ (fun x => g x (θ x) (p x)) s) :
    PatchZ (fun x => Lab.phys (g x) (θ x) (p x)) s :=
  ((hp.kZ.pow 2).inv (fun _ hx => pow_ne_zero _ (inside _ hx))).smul hg

open Ext

omit hp [Loom] [ArcTheory] in
private theorem volume [ElemTheory] {G : X → FG.Disk K K}
    (reg : PatchZ (Function.uncurry G) (over s p)) (d : ∀ x ∈ s, (G x (p x)).det ≠ 0) :
    PatchZ (Function.uncurry (fun x => EE.Spot.vol (G x))) (over s p) := by
  change PatchZ (fun q : X × KV 4 => Cal.rt (G q.1 q.2).det) _
  zpatch [reg]
  exact d

private noncomputable def run {E : Type} (θ ν : X → Phase) (p : X → KV 4)
    (f : X → Lab.TField E) (x : X) :=
  Lab.stamp (ν x) (f x) (θ x - p x 0 • ν x)

omit [Arcs X] [Reps X R] [KClose X] [GenericTheory] [KModel X] [ArcTheory] hp in
private theorem run_center {E : Type} (f : X → Lab.TField E) (x : X) :
    run θ ν p f x (p x) = f x (θ x) (p x) := by
  rw [run, Lab.stamp_apply, sub_add_cancel]

omit hp [Loom] in
private theorem zfield :
    PatchZ (Function.uncurry (fun _ => ADS.kZ)) (over s p) := by
  zpatch

variable [TorusTheory]
include hθ hν

local macro "chart " f:ident " on " s:term:arg " via " θ:term:arg "," p:term:arg : term =>
  `(PatchZ (fun q => $f q.1 q.2.1 q.2.2) (over $s (fun x => ($θ x, $p x))))

omit [ArcTheory] in
private theorem running {E S : Type} [Arcs E] [Reps E S] {f : X → Lab.TField E}
    (hf : chart f on s via θ,p) :
    PatchZ (Function.uncurry (run θ ν p f)) (over s p) := by
  zpatch [hp, hθ, hν, hf] unfolding [run]
  · exact fun _ hx => hx
  · intro x hx
    rw [sub_add_cancel]
    exact ⟨_, hx, rfl⟩

variable (hg : chart g on s via θ,p)
variable (hh : chart h on s via θ,p)

include hg inside in
private theorem running_phys :
    PatchZ (Function.uncurry (run θ ν p (fun x => Lab.phys (g x)))) (over s p) := by
  zpatch [hp, hθ, hν, hg] unfolding [run]
  · exact fun _ hx => inside _ hx
  · exact fun _ hx => hx
  · intro x hx
    rw [sub_add_cancel]
    exact ⟨_, hx, rfl⟩

variable [KCartDiff]

omit [ArcTheory] in
@[zpatch] theorem D {f : X → Lab.TField A} (hf : chart f on s via θ,p) (i : Fin 4) :
    PatchZ (fun x => Lab.D (ν x) i (f x) (θ x) (p x)) s :=
  (running hθ hν hp hf).difZ hp (const _)

include hg

include inside in
@[zpatch] theorem shift {Y : X → Lab.TField (KV 4)} (hY : chart Y on s via θ,p) :
    PatchZ (fun x => Lab.shift (ν x) (g x) (Y x) (θ x) (p x)) s :=
  (hp.kZ.pow 2).smul
    (Spacetime.lieCov hp (running hθ hν hp hY) (running_phys hθ hν hp inside hg))

variable (d : ∀ x ∈ s, (g x (θ x) (p x)).det ≠ 0)
include d

omit hg hθ hν hp [Arcs X] [KClose X] [Reps X R] [GenericTheory] [KModel X]
  [ArcTheory] [KCartDiff] [TorusTheory] in
private theorem run_det : ∀ x ∈ s, (run θ ν p g x (p x)).det ≠ 0 := by
  simpa only [run_center]

@[zpatch] theorem N :
    PatchZ (fun x => Lab.N (ν x) (g x) (θ x) (p x)) s :=
  Action.N hp zfield (running hθ hν hp hg) (run_det d)

include hh in
@[zpatch] theorem dN :
    PatchZ (fun x => Lab.dN (ν x) (g x) (h x) (θ x) (p x)) s :=
  Action.dN hp zfield (running hθ hν hp hg) (running hθ hν hp hh) (run_det d)

@[zpatch] theorem B :
    PatchZ (fun x => Lab.B (ν x) (g x) (θ x) (p x)) s :=
  Action.B hp zfield (running hθ hν hp hg) (run_det d)

include hh in
@[zpatch] theorem dB :
    PatchZ (fun x => Lab.dB (ν x) (g x) (h x) (θ x) (p x)) s :=
  Action.dB hp zfield (running hθ hν hp hg) (running hθ hν hp hh) (run_det d)

include hh in
@[zpatch] theorem divB :
    PatchZ (fun x => Lab.divB (ν x) (g x) (h x) (θ x) (p x)) s :=
  Action.divB hp zfield (running hθ hν hp hg) (running hθ hν hp hh) (run_det d)

include hh in
@[zpatch] theorem divC :
    PatchZ (fun x => Lab.divC (ν x) (g x) (h x) (θ x) (p x)) s :=
  Action.divC hp zfield (running hθ hν hp hg) (running hθ hν hp hh) (run_det d)

@[zpatch] theorem S [ElemTheory] :
    PatchZ (fun x => Lab.S (ν x) (g x) (θ x) (p x)) s :=
  let r := running hθ hν hp hg
  Action.S hp zfield (volume r (run_det d)) r (run_det d)

include hh in
@[zpatch] theorem dS [ElemTheory] :
    PatchZ (fun x => Lab.dS (ν x) (g x) (h x) (θ x) (p x)) s :=
  let r := running hθ hν hp hg
  Action.dS hp zfield (volume r (run_det d)) r (running hθ hν hp hh) (run_det d)

variable (annulus : ∀ x ∈ s, ADS.space (p x) ≠ 0)
variable (time : ∀ x ∈ s, WAction.Skin.lsq (g x (θ x)) Lab.conormal (p x) ≠ 0)
include inside annulus time

section
omit hg hθ hν hp [Arcs X] [KClose X] [Reps X R] [GenericTheory] [KModel X]
  [ArcTheory] [KCartDiff] [TorusTheory] annulus

omit time in
private theorem run_det_phys :
    ∀ x ∈ s, (run θ ν p (fun x => Lab.phys (g x)) x (p x)).det ≠ 0 :=
  run_det fun _ hx => Lab.det_phys_ne (d _ hx) (inside _ hx)

private theorem run_time :
    ∀ x ∈ s,
      WAction.Skin.lsq (run θ ν p (fun x => Lab.phys (g x)) x) Lab.conormal (p x) ≠ 0 := by
  intro x hx
  unfold WAction.Skin.lsq WAction.Skin.w
  rw [run_center]
  change WAction.Skin.lsq (Lab.phys (g x) (θ x)) Lab.conormal (p x) ≠ 0
  rw [Lab.lsq_phys _ _ _ (inside x hx) (d x hx)]
  exact mul_ne_zero (pow_ne_zero _ (inside x hx)) (time x hx)

end

variable [ElemTheory] [KGeom]

@[zpatch] theorem momIn :
    PatchZ (fun x => Lab.momIn (ν x) (g x) (θ x) (p x)) s :=
  let r := running_phys hθ hν hp inside hg
  let dr := run_det_phys (ν := ν) inside d
  Surface.mom hp (volume r dr) (normal annulus) r dr (run_time inside d time)

include hh in
@[zpatch] theorem linMomIn :
    PatchZ (fun x => Lab.linMomIn (ν x) (g x) (h x) (θ x) (p x)) s :=
  let r := running_phys hθ hν hp inside hg
  let dr := run_det_phys (ν := ν) inside d
  Surface.dMom hp (volume r dr) (normal annulus) r (running_phys hθ hν hp inside hh)
    dr (run_time inside d time)

end PatchZ.Stencil

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
