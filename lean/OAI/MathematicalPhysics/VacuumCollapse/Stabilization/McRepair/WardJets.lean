module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trial.MixedShot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair.SmoothOps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Constraint propagation in mixed jets

The trial hypotheses are all-level, i.e. available at any standard
finite regularity (the stability hypothesis from some baseline up).
Thus we can induct in slots, paying regularity at each step. We invoke
the deterministic auxiliary estimate at higher regularity than the desired
bound, after freezing the operator to that of the background.

In this module we assume two inputs:

* small mixed residual of the reduced equation (after the spatial cutoff);
* small mixed boundary data, agreeing with the cutoff gauge defect outside
  the working chamber.

A separate argument verifies both using the incident packets.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom Stabilization.Trial SmoothBranching.Gauge SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Freezing coefficients in the mixed error calculus

For a smoothly varying homogeneous operator L(g;v), consider two families
L(g;v(a)) and L(g;w(a)), with v, w zero at center and inputs of polynomial
growth throughout. Assume v-w small in proper sub-slots of S. Then small
S-slot of the difference of outputs implies small L(g(0); S-slot of v-w).
This lets us invoke a stability estimate at the background, inducting in
slots. "Small" here is the mixed error allowance.
-/

section

variable {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

variable {G : Type} [AddCommGroup G] [Module ℝ G]

variable [Zoom] [Early] {p : Hy (Gauge E)} {q : Hy (Gauge F)} {r : Hy (Gauge G)}
  {Φ : Hy (E → F → G)} {v : Fin 4 → A} {s : Finset (Fin 4)}
  {f : Hy (A → E)} {g w : Hy (A → F)}

/-- Freezing for a varying homogeneous operator. -/
public lemma freeze
    (hf : Grows v p f) (hg : Grows v q g) (hw : Grows v q w)
    (eg : Ev (g 0 = 0)) (ew : Ev (w 0 = 0))
    (hr : Ev r.Strong) (sr : Std 2 r) (sΦ : Std 2 Φ)
    (h : Ev ((p.prod q).SmoothNear r 5 (fun z => Φ z.1 z.2) (f 0, 0)))
    (hom : Ev (∀ u (c : ℝ) y, Φ u (c • y) = c • Φ u y))
    (top : Error r s (r.mixG v (fun t => Φ (f t) (g t)) 0 s -
                      r.mixG v (fun t => Φ (f t) (w t)) 0 s))
    (low : ∀ s', s' ⊂ s → Error q s' (q.mixG v (fun t => g t - w t) 0 s')) :
    Error r s (Φ (f 0) (q.mixG v (fun t => g t - w t) 0 s)) := by
  let Ψ : Hy (E × F → G) := fun z => Φ z.1 z.2
  have sΨ : Std 2 Ψ := sΦ.map (fun f (z : E × F) => f z.1 z.2)
  have eq : Ev (∀ S, (p.prod q).mixG v (fun t => (f t, g t)) 0 S -
      (p.prod q).mixG v (fun t => (f t, w t)) 0 S =
        (0, q.mixG v (fun t => g t - w t) 0 S)) := by
    filter_upwards [hf.cd, hg.cd, hw.cd] with i a b c S
    rw [a.mixG_prodMk b (card_le_four _), a.mixG_prodMk c (card_le_four _),
      b.mixG_sub c (card_le_four _)]
    exact Prod.ext (sub_self _) rfl
  refine (((hf.prodMk hg).step hr sr sΨ (filter_all _i => (¡eg).symm ▸ ¡h)
    (hf.prodMk hw) (filter_all _i => Prod.ext rfl ((¡eg).trans (¡ew).symm)) s
    fun S hS => ((Error.zero hf.valid).prodMk hf.valid hg.valid (low S hS)).congr
      (eq.mono fun h => (h S).symm)).mp top).congr ?_
  filter_upwards [eq, eg, h, hom, (hf.prodMk hg).strong, hr] with i eq e h hom hp hr
  rw [e]
  refine h.coefG_sub hp hr (by decide) hp.mixG_mem hp.mixG_mem fun t => ?_
  rw [eq]
  simpa using hom _ t _

end

/-! ## Constraint propagation in mixed jets -/

@[expose] public section

local notation "U" => Ground (Ten ℝ)
local notation "Z" => Ground (Vec ℝ)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

section Scale
variable [Zoom] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polynomial-cost mixed jet on the cyclic scale. -/
def Runs (v : Fin 4 → A) (P : Hy ℝ) (f : Hy (A → Ground E)) : Prop :=
  ∀ k : ℕ, Grows v (Cyclic P k) f

/-- Allowed mixed error on the cyclic scale. -/
def Small (v : Fin 4 → A) (P : Hy ℝ) (f : Hy (A → Ground E)) : Prop :=
  ∀ k : ℕ, Errs v (Cyclic P k) f

variable {v : Fin 4 → A} {P : Hy ℝ} {f : Hy (A → Ground E)}

theorem Runs.mask [Early] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hf : Runs v P f) (hφ : Mask φ) (hp : Ev (0 < P)) :
    Runs v P (fun a => cut φ (f a)) :=
  fun k => (hf k).through (hf k).strong (hf k).space (.const (cut φ))
    (filter_all _i => hφ.smooth ¡hp (¡(hf k).cd).mem)

theorem Small.mask [Early] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hf : Small v P f) (hφ : Mask φ) (hp : Ev (0 < P)) :
    Small v P (fun a => cut φ (f a)) :=
  fun k => (hf k).through (hf k).strong (hf k).space (.const (cut φ))
    (hp.mono fun hp => hφ.smooth hp cyclic_valid.zero_mem)
    (.of_forall cut_zero)

theorem Runs.slot_mem (hf : Runs v P f) (k : ℕ) (S) :
    Ev ((Cyclic P k).mem (mixMap₂ v f 0 S)) :=
  (hf k).cd.mono fun h => (h.cyclic_mixG (card_le_four S)) ▸ h.strong.mixG_mem

theorem Runs.small (hf : Runs v P f) (e : Ev (f 0 = 0))
    (h : ∀ S, S.Nonempty → ∀ k : ℕ, Error (Cyclic P k) S (mixMap₂ v f 0 S)) :
    Small v P f := by
  refine fun k => ⟨(hf k).cd, (hf k).space, e, fun S => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl|hs
  · exact (Error.zero (hf k).valid).congr
      (filter_all _i => ((¡(hf k).cd).mixG_empty.trans ¡e).symm)
  · exact (h S hs k).congr ((hf k).cd.mono fun g => (g.cyclic_mixG (card_le_four _)).symm)

end Scale

/-- Coercive bound for supported variations. -/
def Estimate (k : ℕ) (P : ℝ) (s : Setup) (u : U) (C : ℝ) : Prop :=
  ∀ {z : Z}, (Cyclic P (k+101)).mem z → (∀ t, East.shop.Safe t (z t)) →
    ∀ {r}, Cyclic P (k+101) (prop s u z) r → Cyclic P k z (C*r)

structure Protected (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U) : Prop
    extends Room γ P k s u where
  estimate : ∃ C, Estimate k P s u C

variable [Zoom]

/-- The chamber field as a path in a fixed (pre-zoom) setup. -/
structure March (γ : Hy ℕ) (P : Hy ℝ) (s : Hy Setup) (v : Fin 4 → A) (G : Hy (A → U)) :
    Prop where
  stdP : Std 2 P
  stdS : Std 2 s
  protected_base (k : ℕ) : Ev (Protected γ P k s (G 0))
  gauge : Ev ((scene s).C (G 0) = 0)
  runs : Runs v P G

variable {γ : Hy ℕ} {P : Hy ℝ} {s : Hy Setup} {v : Fin 4 → A} {G : Hy (A → U)}

namespace March

variable (h : March γ P s v G)
include h

theorem room (k : ℕ) : Ev (Room γ P k s (G 0)) := by
  exact (h.protected_base k).mono fun h => h.toRoom

theorem pos : Ev (0 < P) := (h.room 0).mono fun h => h.pos

theorem near [ClipAPI] (k : ℕ) : Ev (∀ᶠ a in 𝓝 0, Room γ P k s (G a)) :=
  filter_all _i => (¡(h.runs (k+4)).cd).tendsto.around.eventually (¡(h.room k)).around

theorem joint_zero : Ev (joint s (G 0) = 0) :=
  h.gauge.mono fun h => (congrArg (cut χ) h).trans cut_zero

private theorem carry [Early]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Hy (A → Ground E)} {Φ : Hy (U → Ground E → Ground F)}
    (hg : Small v P g) (sΦ : Std 2 Φ)
    (hz : Ev (∀ u, Φ u 0 = 0))
    (hΦ : ∀ k : ℕ, Ev (((Cyclic P (k+4)).prod (Cyclic P (k+4))).SmoothNear
      (Cyclic P k) 5 (fun z => Φ z.1 z.2) (G 0, 0))) :
    Small v P (fun a => Φ (G a) (g a)) :=
  fun k => (h.runs (k+4)).errs_through_zero (hg (k+4)) (.of_forall cyclic_strong)
    (h.stdP.map (fun p => Cyclic p k)) (sΦ.map (fun f z => f z.1 z.2)) (hΦ k) (hz.mono fun hz => .of_forall hz)

section
variable [Early] [ClipAPI] [Taylor.API]

theorem runs_F : Runs v P (fun a => (scene s).F (G a)) :=
  fun k => (h.runs (k+4)).through (.of_forall cyclic_strong) (h.stdP.map (fun p => Cyclic p k))
    (h.stdS.map fun s => (scene s).F) ((h.room k).mono fun h => h.smooth_F)

theorem runs_C : Runs v P (fun a => (scene s).C (G a)) :=
  fun k => (h.runs (k+4)).through (.of_forall cyclic_strong) (h.stdP.map (fun p => Cyclic p k))
    (h.stdS.map fun s => (scene s).C) ((h.room k).mono fun h => h.smooth_C)

theorem runs_joint : Runs v P (fun a => joint s (G a)) :=
  h.runs_C.mask χ_mask h.pos

theorem small_stress (hr : Small v P (fun a => resid s (G a)))
    (hj : Small v P (fun a => joint s (G a))) :
    Small v P (fun a => stress s (G a)) :=
  let e := h.carry hr (.const NE) (.of_forall NE_zero)
    (fun k => (h.room k).mono fun h => h.smooth_normE)
  let b := h.carry hj (h.stdS.map fun s => (scene s).B)
    (.of_forall (Scene.B_zero _))
    (fun k => (h.room k).mono fun h => h.smooth_B)
  fun k => (e k).sub (b k)

private theorem small_prop {g : Hy (A → Z)} (hg : Small v P g) :
    Small v P (fun a => prop s (G a) (g a)) :=
  h.carry hg (h.stdS.map prop) (.of_forall (prop_zero s))
    (fun k => (h.room k).mono fun h => h.smooth_prop)

private theorem small_drive {g : Hy (A → U)} (hg : Small v P g) :
    Small v P (fun a => drive s (G a) (g a)) :=
  h.carry hg (h.stdS.map drive) (.of_forall (drive_zero s))
    (fun k => (h.room k).mono fun h => h.smooth_drive)

end

variable [Early]

private theorem recover (k : ℕ) {S : Finset (Fin 4)} {z : Hy Z}
    (hm : Ev ((Cyclic P (k+101)).mem z)) (hs : Ev (∀ t, East.shop.Safe t (z t)))
    (he : Error (Cyclic P (k+101)) S (prop s (G 0) z)) :
    Error (Cyclic P k) S z := by
  obtain ⟨C, hc, e⟩ := ((h.stdP.map₂ h.stdS (Estimate k)).app (h.runs 0).center).ev_exists.mp
    ((h.protected_base k).mono fun h => h.estimate)
  have c := hc.level_bound.mono mac_subp
  refine ⟨fun hlo => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := he.proper hlo
    refine ⟨C*r, filter_all _i => (¡e) ¡hm ¡hs ¡hr, GRel.pre ?_ g⟩
    simpa only [one_mul] using (c.mono subp_poly).mul (.refl r)
  · obtain ⟨r, hr, g⟩ := he.bound
    refine ⟨C*r, filter_all _i => (¡e) ¡hm ¡hs ¡hr, ?_⟩
    simpa only [one_mul] using c.mul g

end March

/-- The required inputs to cutoff constraint propagation. -/
structure Trace (γ : Hy ℕ) (P : Hy ℝ) (s : Hy Setup) (v : Fin 4 → A) (G : Hy (A → U))
    (Q : Hy (A → Z)) : Prop extends March γ P s v G where
  source : Small v P (fun a => resid s (G a))
  boundary : Small v P Q
  agree : Ev (∀ᶠ a in 𝓝 0, ∀ y, depth y < 0.130 →
    (joint s (G a)).uncurry y = (Q a).uncurry y)

namespace Trace

variable {Q : Hy (A → Z)} (h : Trace γ P s v G Q)
include h

local notation "J" => fun a => joint s (G a)
local notation "Y" => fun a => joint s (G a) - Q a

private theorem supported (S) : Ev (∀ t, East.shop.Safe t (mixMap₂ v Y 0 S t)) := by
  filter_upwards [h.agree] with _ e t x hx
  have d : depth (tx t x) < 0.130 := by rwa [depth_tx]
  have e0 : (fun a => joint s (G a) t x - Q a t x) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [e] with a ea
    have := ea _ d
    rw [uncurry_tx, uncurry_tx] at this
    exact sub_eq_zero.mpr this
  refine (mixD_congr (v := v) (s := S) e0).trans ?_
  rcases S.eq_empty_or_nonempty with rfl|hS
  · exact mixD_empty
  · exact mixD_const_of_nonempty hS _

variable [Early] [ClipAPI] [Taylor.API]

private theorem runs_diff : Runs v P Y :=
  fun k => (h.runs_joint k).sub (h.boundary k).grows

variable [WardAPI]

private theorem propagated : Small v P (fun a => prop s (G a) (joint s (G a))) := by
  have lhs := (h.small_drive h.source).mask η_mask h.pos
  have rhs := (h.small_prop h.boundary).mask η_mask.compl h.pos
  refine fun k => ((lhs k).add (rhs k)).congr ?_
  filter_upwards [h.agree, h.near 3] with i e hr
  filter_upwards [e, hr] with a ea r
  exact (prop_joint r.right r.no_alloc r.desk
    (cyclic_class r.smooth_C.apply_mem (by decide)) ea).symm

/-- At a new slot, apply freezing and the stability estimate. -/
private theorem diff_slot (S) :
    ∀ k : ℕ, Error (Cyclic P k) S (mixMap₂ v Y 0 S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro k
    apply h.recover k (h.runs_diff.slot_mem _ _) (h.supported S)
    let n := k + 101
    have low (T) (ht : T ⊂ S) :
        Error (Cyclic P (n+4)) T ((Cyclic P (n+4)).mixG v Y 0 T) :=
      (ih T ht (n+4)).congr ((h.runs_diff (n+4)).cd.mono fun h =>
        (h.cyclic_mixG (card_le_four _)).symm)
    have pass := h.propagated n
    have fr := freeze (h.runs (n+4)) (h.runs_joint (n+4)) (h.boundary (n+4)).grows
      h.joint_zero (h.boundary 0).zero pass.strong pass.space (h.stdS.map prop)
      ((h.room n).mono fun h => h.smooth_prop) (.of_forall (prop_smul s))
      ((pass.slot S).sub pass.valid ((h.small_prop h.boundary n).slot S)) low
    exact fr.congr ((h.runs_diff (n+4)).cd.mono fun h =>
      congrArg _ (h.cyclic_mixG (card_le_four _)))

/-- Cutoff constraint inherits the mixed error. -/
theorem small_joint : Small v P J := by
  have d := h.runs_diff.small
    (filter_all _i => sub_eq_zero.mpr ((¡h.joint_zero).trans (¡(h.boundary 0).zero).symm))
    (fun S _ => h.diff_slot S)
  exact fun k => ((d k).add (h.boundary k)).congr
    (.of_forall (.of_forall fun _ => sub_add_cancel _ _))

end Trace

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair
