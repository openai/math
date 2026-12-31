module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportAverage

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Shadow norms on the belt

Helpers for the compact response and its consumers.

- `KY`, `KY1`, `KX`: linear combinations and widths
- Pricing readings of real Schauder bounds
- The zero problem and closeness of the solution to Kerr

See ADS `rell`. The second part lifts through real weighted Hölder norms,
and proves `BoxTheory`. For further algebra see `Boiler.Algebra`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith
section

open Ultra ZoomCalc

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open Cal

variable [Zoom]

theorem kBelt_wide [AxK.Theory] : WideZ kBelt := ⟨0, fun _ => kBelt_disc⟩

variable {p q w : ℝ} {h a Λ : K}

section

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {f g : KV 4 → E}

/-- Regularity used for operations on shadow norms involving derivatives. -/
abbrev FineOnBelt (f : KV 4 → E) : Prop :=
  ∀ x ∈ kBelt, HolAt f x

end

section

variable {E : Type} [Prices E] {f g : KV 4 → E}

lemma KY.mono (b : KY h p f) (l : q ≤ p) : KY h q f :=
  fun x m r e => (b x m r e).mono (by karith [l])

lemma KY.congr (b : KY h p f) (eq : Set.EqOn f g kBelt) : KY h p g :=
  fun x m => eq m ▸ b x m

lemma KY.close (b : ∀ q < p, KY h q f) : KY h p f :=
  fun x m r e => Price.close fun q l =>
    (b (q+r/2) (by karith [l]) x m r e).mono (by karith)

variable [AddCommGroup E] [Module K E] [Arcs E] [Cart E]

lemma KY.zero : KY h p (0 : KV 4 → E) := fun _ _ _ _ => Price.zero

lemma KY.add (b : KY h p f) (c : KY h p g) : KY h p (f + g) :=
  fun x m r e => (b x m r e).add (c x m r e)

lemma KY.neg (b : KY h p f) : KY h p (-f) :=
  fun x m r e => (b x m r e).neg

lemma KY.sub (b : KY h p f) (c : KY h p g) : KY h p (f - g) :=
  fun x m r e => (b x m r e).sub (c x m r e)

lemma KY.smul (b : KY h p f) {c : K} (hc : Price q c) : KY h (q+p) (c • f) :=
  fun x m r e => (hc.smul (b x m r e)).mono (by karith)

private lemma D_zero (i : Fin 4) : D i (0 : KV 4 → E) = 0 :=
  funext fun _ => difZ_const _ _ _

private lemma D_belt [AxK.Theory] (eq : Set.EqOn f g kBelt) {x} (m : x ∈ kBelt)
    {i} : D i f x = D i g x :=
  difZ_congr ((mem_nhdsZ.mpr (kBelt_wide.near m)).mono fun _ m => eq m) _

lemma KY1.zero : KY1 h p (0 : KV 4 → E) :=
  ⟨fun _ _ => Price.zero, fun i => by rw [D_zero]; exact .zero⟩

omit [Cart E] in
lemma KY1.mono (b : KY1 h p f) (l : q ≤ p) : KY1 h q f :=
  ⟨fun x m => (b.bound x m).mono l, fun i => (b.der i).mono l⟩

omit [Cart E] in
lemma KY1.close (b : ∀ q < p, KY1 h q f) : KY1 h p f :=
  ⟨fun x m => Price.close fun q l => (b q l).bound x m,
   fun i => .close fun q l => (b q l).der i⟩

lemma KY1.congr [AxK.Theory] (b : KY1 h p f) (eq : Set.EqOn f g kBelt) : KY1 h p g :=
  ⟨fun x m => eq m ▸ b.bound x m,
   fun i => (b.der i).congr fun _ m => D_belt eq m⟩

lemma KX.zero : KX h p (0 : KV 4 → E) :=
  ⟨fun _ _ => Price.zero, fun i => by rw [D_zero]; exact .zero⟩

omit [Cart E] in
lemma KX.mono (b : KX h p f) (l : q ≤ p) : KX h q f :=
  ⟨fun x m => (b.bound x m).mono l, fun i => (b.der i).mono l⟩

omit [Cart E] in
lemma KX.close (b : ∀ q < p, KX h q f) : KX h p f :=
  ⟨fun x m => Price.close fun q l => (b q l).bound x m,
   fun i => .close fun q l => (b q l).der i⟩

lemma KX.congr [AxK.Theory] (b : KX h p f) (eq : Set.EqOn f g kBelt) : KX h p g :=
  ⟨fun x m => eq m ▸ b.bound x m,
   fun i => (b.der i).congr fun _ m => D_belt eq m⟩

variable [ArcTheory]

lemma FineOnBelt.der (hf : FineOnBelt f) (i) : FineOnBelt (D i f) :=
  fun x m => (hf x m).holAt_difZ_const _

lemma KY1.add (b : KY1 h p f) (c : KY1 h p g)
    (hf : FineOnBelt f) (hg : FineOnBelt g) : KY1 h p (f + g) :=
  ⟨fun x m => (b.bound x m).add (c.bound x m),
    fun i => ((b.der i).add (c.der i)).congr fun x m =>
      ((hf x m).difZ_add (hg x m) _).symm⟩

lemma KY1.sub (b : KY1 h p f) (c : KY1 h p g)
    (hf : FineOnBelt f) (hg : FineOnBelt g) : KY1 h p (f - g) :=
  ⟨fun x m => (b.bound x m).sub (c.bound x m),
    fun i => ((b.der i).sub (c.der i)).congr fun x m =>
      ((hf x m).difZ_sub (hg x m) _).symm⟩

lemma KY1.neg (b : KY1 h p f) (hf : FineOnBelt f) : KY1 h p (-f) :=
  ⟨fun x m => (b.bound x m).neg,
    fun i => (b.der i).neg.congr fun x m => ((hf x m).difZ_neg _).symm⟩

lemma KY1.smul (b : KY1 h p f) {c : K} (hc : Price q c)
    (hf : FineOnBelt f) : KY1 h (q+p) (c • f) :=
  ⟨fun x m => hc.smul (b.bound x m),
    fun i => ((b.der i).smul hc).congr fun x m =>
      ((hf x m).difZ_const_smul c _).symm⟩

variable [AxK.Theory]

lemma KX.add (b : KX h p f) (c : KX h p g)
    (hf : FineOnBelt f) (hg : FineOnBelt g) : KX h p (f + g) :=
  ⟨fun x m => (b.bound x m).add (c.bound x m),
    fun i => ((b.der i).add (c.der i) (hf.der i) (hg.der i)).congr fun x m =>
      ((hf x m).difZ_add (hg x m) _).symm⟩

lemma KX.sub (b : KX h p f) (c : KX h p g)
    (hf : FineOnBelt f) (hg : FineOnBelt g) : KX h p (f - g) :=
  ⟨fun x m => (b.bound x m).sub (c.bound x m),
    fun i => ((b.der i).sub (c.der i) (hf.der i) (hg.der i)).congr fun x m =>
      ((hf x m).difZ_sub (hg x m) _).symm⟩

lemma KX.neg (b : KX h p f) (hf : FineOnBelt f) : KX h p (-f) :=
  ⟨fun x m => (b.bound x m).neg,
    fun i => ((b.der i).neg (hf.der i)).congr fun x m => ((hf x m).difZ_neg _).symm⟩

lemma KX.smul (b : KX h p f) {c : K} (hc : Price q c)
    (hf : FineOnBelt f) : KX h (q+p) (c • f) :=
  ⟨fun x m => hc.smul (b.bound x m),
    fun i => ((b.der i).smul hc (hf.der i)).congr fun x m =>
      ((hf x m).difZ_const_smul c _).symm⟩

end

/-! ## Width estimates -/

structure BeltSize (h : K) (w : ℝ) : Prop where
  pos : 0 < h
  le_one : h ≤ 1
  low : Low w h

lemma BeltSize.price (b : BeltSize h w) : Price 0 h := by
  zprice +sign [b.pos, b.le_one]

lemma BeltSize.nonneg (b : BeltSize h w) : 0 ≤ w := by
  zprice [b.low, b.price]

lemma BeltSize.geo [AxK.Theory] (b : BeltSize h w) {x : KV 4} (hx : x ∈ kBelt) :
    ∃ r, 0 ≤ r ∧ r ≤ 0.9*w ∧
      ∀ y ∈ disc w x, y ∈ kBelt ∧ ExactPrice (10*r) (radius10 h y) := by
  obtain ⟨q, e⟩ := Radius.total b.pos x
  have u := e.le_of_low b.pos.le b.low
  refine ⟨q, e.nonneg b.pos.le hx b.price, u, fun y hy => ?_⟩
  change High w _ at hy
  exact ⟨kBelt_disc hx (hy.mono b.nonneg), e.disc b.pos.le (hy.mono (by karith [u, b.nonneg]))⟩

section

variable [AxK.Theory] {E : Type} [Prices E] {f : KV 4 → E}

lemma KY.price (hf : KY h p f) (b : BeltSize h w) (x) (hx : x ∈ kBelt) :
    Price (p - 0.45*w) (f x) := by
  obtain ⟨r, _, hr, e⟩ := b.geo hx
  exact (hf x hx r (e x mem_disc_self).2).mono (by karith [hr])

lemma KY.of_price (pos : 0 < h) (price : Price 0 h)
    (hf : ∀ x ∈ kBelt, Price p (f x)) : KY h p f := by
  intro x hx r e
  exact (hf x hx).mono (by karith [Radius.nonneg e pos.le hx price])

variable [AddCommGroup E] [Module K E] [Arcs E]

lemma KY1.toKY (hf : KY1 h p f) (pos : 0 < h) (price : Price 0 h) :
    KY h p f :=
  .of_price pos price hf.bound

lemma KX.toKY1 (hf : KX h p f) (pos : 0 < h) (price : Price 0 h) :
    KY1 h p f :=
  ⟨hf.bound, fun i => (hf.der i).toKY pos price⟩

variable [Cart E] [ArcTheory]

lemma KY.toKY1 (hf : KY h p f) (b : BeltSize h w)
    (hol : ∀ x ∈ kBelt, Hol f (disc w x)) :
    KY1 h (p-w) f where
  bound x hx := (hf.price b x hx).mono (by karith [b.nonneg])
  der i x hx r er := by
    obtain ⟨r', _, _, e⟩ := b.geo hx
    have : r = r' := by zprice [er, (e x mem_disc_self).2]
    subst r'
    have v : Price 0 (Pi.single i 1 : KV 4) := by
      intro j; rw [Pi.single_apply]; split <;> zprice []
    exact ((hol x hx).price_difZ_disc
      (fun y hy => hf y (e y hy).1 r (e y hy).2)
      mem_disc_self v).mono (by karith)

lemma KY1.toKX (hf : KY1 h p f) (b : BeltSize h w)
    (hol : ∀ x ∈ kBelt, Hol f (disc w x)) :
    KX h (p-w) f where
  bound x hx := (hf.bound x hx).mono (by karith [b.nonneg])
  der i := (hf.der i).toKY1 b fun x m => (hol x m).hol_difZ_const (.disc _ _) _

end

lemma LightCore.size (b : LightCore w h a) : BeltSize h w :=
  ⟨b.pos, by zprice +sign [b.high], b.width⟩

variable {S : KFieldM} {H : KFieldV}

lemma Light.size (b : Light w h a Λ S H) : BeltSize h w := b.toLightCore.size

lemma LightCore.zero (b : LightCore w h a) : Light w h a 0 0 0 :=
  ⟨b, .zero, .zero, High.zero, ⟨1, zero_lt_one, KY.zero⟩, 1, zero_lt_one, KY1.zero⟩

lemma Light.small [KRespond] [LightTheory] [AxK.Theory]
    (b : Light w h a Λ S H) :
    ∃ p > 0, KX h p (kcr h a Λ S H - KerrK.bl a) := by
  obtain ⟨s, ps, bs⟩ := b.highS
  obtain ⟨t, pt, bt⟩ := b.highH
  obtain ⟨u, pu, bu⟩ := b.cosmo
  refine ⟨min u (min s t), lt_min pu (lt_min ps pt), ?_⟩
  apply (LightTheory.lip b b.toLightCore.zero
    (by rw [sub_zero]; exact bu.mono (min_le_left ..))
    (by rw [sub_zero]; exact bs.mono ((min_le_right ..).trans (min_le_left ..)))
    (by rw [sub_zero]; exact bt.mono ((min_le_right ..).trans (min_le_right ..)))).congr
  exact fun _ hx => congrArg (_ - ·) (LightTheory.zero b.toLightCore hx)

/-! ## Reading raw estimates -/

private lemma sqrt_rate [AxK.Theory] {hr : Hy ℝ} {x : KV 4} {xr : Hy (V 4)}
    (pos : 0 < h) (rh : Reads h hr) (rx : Reads x xr)
    (e : ExactPrice (10*q) (radius10 h x)) :
    Real.sqrt (radius hr xr) ≐[thin] stepR (q/2) := by
  have nz := (rh.ev_pos pos).mono fun h => h.le
  obtain ⟨b, rb, eb⟩ := Radius.reads e rh rx nz
  exact rb.sqrt.exactPrice_iff.mp (eb.sqrt (rb.nonneg (nz.mono fun h => by
    unfold radius; positivity)))

section

variable {A E : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Reps A E] [RepsCart A E]
  {f : KV 4 → A} {fr : Hy (V 4 → E)}

def Sell (f : KV 4 → A) (fr : Hy (V 4 → E)) : Prop :=
  ∀ x ∈ kBelt, DrawsAt f fr x

lemma Sell.der [TransferTheory] (s : Sell f fr) (i) :
    Sell (D i f) (D i fr) := fun x m =>
  (s x m).difZ (by
    intro j
    by_cases h : j = i
    · simp [h]; exact Reads.one
    · simp [h]; exact Reads.zero)

variable [AxK.Theory] {hr C : Hy ℝ} {α : ℝ}

lemma Sell.bound (s : Sell f fr) (c : C ≲[thin] stepR p)
    (b : Ev (∀ x ∈ belt, ‖fr x‖ ≤ C)) (x) (m : x ∈ kBelt) : Price p (f x) := by
  obtain ⟨xr, rx⟩ := exists_reads x
  apply ((s x m).reads rx).price_norm_iff.mpr
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    ((b.and (kBelt_belt rx m)).mono fun i => i.1 _ i.2)).trans c

lemma Sell.y (s : Sell f fr) (pos : 0 < h) (rh : Reads h hr) (c : C ≲[thin] stepR p)
    (b : Ev (Y α hr C fr)) : KY h p f := by
  intro x m r e
  obtain ⟨xr, rx⟩ := exists_reads x
  apply ((s x m).reads rx).price_norm_iff.mpr
  have d := sqrt_rate pos rh rx e
  have v := (b.and (kBelt_belt rx m)).mono fun i => i.1.bound _ i.2
  simp only [sub_eq_add_neg, stepR_add, stepR_neg]
  price [v, d, c, Ev.of_forall (Real.sqrt_nonneg (radius hr xr)),
    Ev.of_forall (norm_nonneg (fr xr)), Ev.of_forall (stepR_pos (r/2))]

variable [TransferTheory]

lemma Sell.y1 (s : Sell f fr) (pos : 0 < h) (rh : Reads h hr) (c : C ≲[thin] stepR p)
    (b : Ev (Y1 α hr C fr)) : KY1 h p f :=
  ⟨s.bound c (b.mono fun i => i.bound),
   fun i => (s.der i).y pos rh c (b.mono fun j => j.der i)⟩

lemma Sell.x (s : Sell f fr) (pos : 0 < h) (rh : Reads h hr) (c : C ≲[thin] stepR p)
    (b : Ev (X α hr C fr)) : KX h p f :=
  ⟨s.bound c (b.mono fun i => i.bound),
   fun i => (s.der i).y1 pos rh c (b.mono fun j => j.der i)⟩

end

variable {Sr : Hy FieldM} {Hr : Hy FieldV}

lemma MatchesM.draws (m : MatchesM S Sr) (x) : DrawsAt S Sr x :=
  m.models.drawsAt m.tame ⟨0, Set.subset_univ _⟩

lemma MatchesV.draws (m : MatchesV H Hr) (x) : DrawsAt H Hr x :=
  m.models.drawsAt m.tame ⟨0, Set.subset_univ _⟩

lemma MatchesM.sell (m : MatchesM S Sr) : Sell S Sr := fun x _ => m.draws x

lemma MatchesV.sell (m : MatchesV H Hr) : Sell H Hr := fun x _ => m.draws x

end

/-!
# Buying raw Hölder norms

ADS `rell`, compact response. We relate real weighted Hölder estimates to
shadow estimates, using stationary compact support, tame lifts and zoom
analyticity. In pricing a lift with a derivative bound we also need a
Hölder bound on that derivative; real differences may be on flat
scales. We get it using a Hölder interpolation with one *further*
derivative, whose bound comes from a zoom Cauchy estimate, so we can
make the width-loss factor arbitrarily small on the price scale.
-/

section

open Ultra ZoomCalc

open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

namespace Boiler

open Ax

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Real Hölder interpolation -/

section

open scoped Real

variable {h α F s : ℝ}

lemma r_bound (hp : 0 < h) (hb : h ≤ 2) {x : V 4} (hx : x ∈ belt) :
    radius h x ≤ 20 := by
  have a : |x 3| ≤ srad x := (norm_le_pi_norm (sp x) 2).trans (norm_le_rad _)
  have b : h ^ (0.9:ℝ) ≤ 2 :=
    (Real.rpow_le_rpow hp.le hb (by norm_num)).trans (by
      nth_rw 2 [← Real.rpow_one 2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  unfold radius
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le']
  rw [abs_le]
  constructor <;> karith [a,b,hx.1,hx.2]

def factorY (α F s : ℝ) := 40*F / s^α

lemma le_factorY (hp : 0 ≤ α) (ps : 0 < s) (bs : s ≤ 1) (pF : 0 ≤ F) :
    F ≤ factorY α F s :=
  (le_div_iff₀ (by positivity)).mpr (by
    karith [pF, pF * Real.rpow_le_one ps.le bs hp])

lemma weighted_interp {f : V 4 → E} (hf : Differentiable ℝ f)
    (hp : 0 < h) (hb : h ≤ 2) (ap : 0 < α) (ab : α ≤ 1)
    (ps : 0 < s) (bs : s ≤ 1) (pF : 0 ≤ F)
    (b : ∀ x, √(radius h x) * ‖f x‖ ≤ F)
    (d : ∀ z v, ‖v‖ = 1 → √(radius h z) * s * ‖fderiv ℝ f z v‖ ≤ F) :
    Y α h (factorY α F s) f := by
  refine ⟨fun x _ => (b x).trans (le_factorY ap.le ps bs pF), ?_⟩
  intro x hx y hy
  set m := min (radius h x) (radius h y)
  have rp (z) : 0 < radius h z := by unfold radius; positivity
  have pm : 0 < m := lt_min (rp x) (rp y)
  have lx : m ≤ radius h x := min_le_left ..
  have lm := lx.trans (r_bound hp hb hx)
  have p20 : (20:ℝ)^α ≤ 20 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ab).trans_eq (Real.rpow_one _)
  rw [Real.rpow_add pm, mul_right_comm, show m ^ (0.5:ℝ) = √m by norm_num [Real.sqrt_eq_rpow]]
  unfold factorY
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.div_rpow dist_nonneg ps.le]
  set t := dist x y / s
  have pt : 0 ≤ t := by unfold t; positivity
  rcases le_or_gt m (20 * t) with far | near
  · have bf (z) (l : m ≤ radius h z) : √m * ‖f z‖ ≤ F :=
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt l) (norm_nonneg _)).trans (b z)
    have a : √m * ‖f x - f y‖ ≤ F + F := by
      apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.sqrt_nonneg _)).trans
      rw [mul_add]
      exact add_le_add (bf x lx) (bf y (min_le_right ..))
    have c : m^α ≤ 20 * t^α := by
      apply (Real.rpow_le_rpow pm.le far ap.le).trans
      rw [Real.mul_rpow (by norm_num) pt]
      exact mul_le_mul_of_nonneg_right p20 (by positivity)
    exact (mul_le_mul a c (by positivity) (by positivity)).trans_eq (by ring)
  have bt : t ≤ 1 := by karith [near,lm]
  have dt : dist x y ≤ t :=
    (le_div_iff₀ ps).mpr (mul_le_of_le_one_right dist_nonneg bs)
  have grad (z) (hz : z ∈ Metric.closedBall x (dist x y)) :
      ‖fderiv ℝ f z‖ ≤ (2 * F) / (√m * s) := by
    have hz : dist x z ≤ dist x y := Metric.mem_closedBall'.mp hz
    have close : √m ≤ 2 * √(radius h z) := by
      rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (rp z).le]
      exact ⟨by positivity, by karith [lx,hz,dt,near,pm, (abs_le.mp (radius_lip h x z)).2]⟩
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    apply (le_div_iff₀' (by positivity)).mpr
    karith [d z v hv, close * ps * norm_nonneg (fderiv ℝ f z v)]
  have lip := (convex_closedBall x (dist x y)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) grad (Metric.mem_closedBall'.mpr le_rfl)
      (Metric.mem_closedBall_self dist_nonneg)
  have small : √m * ‖f x - f y‖ ≤ 2 * F * t := by
    rw [← dist_eq_norm x y] at lip
    apply (mul_le_mul_of_nonneg_left lip (Real.sqrt_nonneg _)).trans_eq
    dsimp only [t]
    field_simp
  have ts : t ≤ t^α := by
    rcases pt.eq_or_lt with r | r
    · rw [← r]; positivity
    · exact (Real.rpow_one t).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge r bt ab)
  exact (mul_le_mul (small.trans (mul_le_mul_of_nonneg_left ts (by positivity)))
      ((Real.rpow_le_rpow pm.le lm ap.le).trans p20)
      (by positivity) (by positivity)).trans_eq (by ring)

end

/-! ## Stationary sources -/

open Topology

structure Spool (f : V 4 → E) : Prop where
  cd : ContDiff ℝ ∞ f
  time : ∀ x, StationaryAt f x
  support : Function.support f ⊆ sourceAnn

lemma Spool.fderiv {f : V 4 → E} (hf : Spool f) (v : V 4) :
    Spool (fun x => (fderiv ℝ f x) v) where
  cd := (hf.cd.fderiv_right (by simp)).clm_apply contDiff_const
  time x t := by
    have eq : (fun y => f (y + t • dt)) = f := funext fun y => by
      rw [← shiftT_eq_add_smul, hf.time y t]
    dsimp only
    rw [shiftT_eq_add_smul, ← fderiv_comp_add_right, eq]
  support := by
    have c : IsClosed sourceAnn := isClosed_Icc.preimage continuous_srad
    intro x hx
    by_contra m
    have ev : f =ᶠ[𝓝 x] 0 := (c.isOpen_compl.eventually_mem m).mono fun y hy =>
      Function.notMem_support.mp (fun h => hy (hf.support h))
    apply hx
    simp [ev.fderiv_eq]

/-- A pointwise estimate, e.g. with weight determined by the radius. -/
lemma Spool.test {f : V 4 → E} (hf : Spool f)
    (h : ℝ) (P : ℝ → E → Prop) (z : ∀ r, P r 0)
    (test : ∀ x ∈ sourceAnn, ‖x‖ ≤ 5 → P (radius h x) (f x))
    (x : V 4) : P (radius h x) (f x) := by
  let y := shiftT (-x 0) x
  have r : radius h y = radius h x := by
    unfold y radius
    rw [srad_shiftT]
    rfl
  rw [← hf.time x (-x 0), ← r]
  by_cases zy : f y = 0
  · rw [zy]
    exact z _
  have m := hf.support zy
  apply test y m
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  refine Fin.cases (by simp [y, shiftT]) ?_
  exact fun i => (norm_le_pi_norm (sp y) i).trans ((norm_le_rad _).trans
    (m.2.trans (by norm_num)))

variable [Zoom]

lemma test {fr : Hy (V 4 → E)} (spool : Ev (Spool fr))
    (hr : Hy ℝ) (P : Hy (ℝ → E → Prop)) (z : Ev (∀ r, P r 0))
    (point : ∀ {x : KV 4} {xr : Hy (V 4)}, Reads x xr → Ev (xr ∈ sourceAnn) →
      Ev (P (radius hr xr) (fr xr))) :
    Ev (∀ xr, P (radius hr xr) (fr xr)) := by
  have et : Ev (∀ xr ∈ sourceAnn, ‖xr‖ ≤ 5 → P (radius hr xr) (fr xr)) := by
    refine ev_forall.mpr fun xr => ev_imp.mpr fun m => ev_imp.mpr fun b => ?_
    obtain ⟨x, rx⟩ : ∃ x : KV 4, Reads x xr :=
      exists_reading_iff.mpr (by unfold Moderate; price [b, Ev.of_forall (norm_nonneg xr)])
    exact point rx m
  exact (spool.and (z.and et)).mono fun i => i.1.test _ _ i.2.1 i.2.2

structure Reel {A : Type} [Reps A E] [Arcs A] (w : ℝ)
    (f : KV 4 → A) (fr : Hy (V 4 → E)) : Prop where
  draws : ∀ x, DrawsAt f fr x
  spool : Ev (Spool fr)
  hol : ∀ x, Hol f (disc w x)

/-! ## Buy estimates -/

variable {w p α t : ℝ} {h : K} {hr : Hy ℝ}

/-- Geometry and parameters needed, in particular radius behavior
centered at a potential nonzero point. -/
structure Loom (α w : ℝ) (h : K) (hr : Hy ℝ) : Prop where
  h_bounds : Ev (0 < hr ∧ hr ≤ 2)
  pos : 0 < α
  one : α ≤ 1
  width : 0 ≤ w
  belt {x : KV 4} {xr : Hy (V 4)} :
    Reads x xr → Ev (xr ∈ sourceAnn) → x ∈ kBelt
  geo {x : KV 4} {xr : Hy (V 4)} :
    Reads x xr → Ev (xr ∈ sourceAnn) →
    ∃ (q : ℝ) (σ : K), Reads σ (Real.sqrt (radius hr xr)) ∧ Price (q/2) σ ∧
      ∀ y ∈ disc w x, y ∈ kBelt ∧ ExactPrice (10*q) (radius10 h y)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A E] [RepsCart A E] {f : KV 4 → A} {fr : Hy (V 4 → E)}

lemma Reel.der [TransferTheory] [ArcTheory] (hf : Reel w f fr) (i : Fin 4) :
    Reel w (Cal.D i f) (Cal.D i fr) where
  draws x := (hf.draws x).difZ (by
    intro j
    by_cases h : j = i
    · simp [h]; exact Reads.one
    · simp [h]; exact Reads.zero)
  spool := hf.spool.mono fun s => s.fderiv _
  hol x := (hf.hol x).hol_difZ_const (.disc _ _) _

lemma Loom.weighted (r : Loom α w h hr) (ht : t < p)
    (sp : Ev (Spool fr)) (md : ModelsOn f fr Set.univ)
    (s : ℝ)
    (b : ∀ x q, (∀ y ∈ disc w x, y ∈ kBelt ∧ ExactPrice (10*q) (radius10 h y)) →
      Price (p-q/2-s) (f x)) :
    Ev (∀ xr, Real.sqrt (radius hr xr) * stepR s * ‖fr xr‖ ≤ stepR t) := by
  apply test sp hr (fun r z => Real.sqrt r * stepR s * ‖z‖ ≤ stepR t)
  · exact Ev.of_forall fun _ => by simpa using (stepR_pos t).le
  intro x xr rx a
  obtain ⟨q, σ, rs, ps, geo⟩ := r.geo rx a
  have reads := (rs.mul (.mon s)).smul (md (Set.mem_univ _) rx)
  have hp : High t ((σ * mon s) • f x) :=
    ((ps.mul (.mon s)).smul (b x q geo)).high (by karith [ht])
  exact (reads.norm_lt_stepR hp).mono fun i => by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (stepR_pos s).le)] at i
    exact i.le

lemma Loom.scale (r : Loom α w h hr) : Ev (stepR w ≤ 1) := by
  rcases r.width.eq_or_lt with e | e
  · rw [← e]
    exact .of_forall stepR_zero.le
  · exact (stepR_lt e).mono fun i => i.le.trans_eq stepR_zero

variable [TransferTheory] [ArcTheory]

lemma Reel.y (hf : Reel w f fr) (r : Loom α w h hr) (ht : t < p)
    (b : KY h p f) :
    Ev (Y α hr (factorY α (stepR t) (stepR w)) fr) := by
  have md : ModelsOn f fr Set.univ := fun x _ _ => (hf.draws x).reads
  have val := r.weighted ht hf.spool md 0 fun x q geo => by
    rw [sub_zero]
    exact b x (geo x mem_disc_self).1 q (geo x mem_disc_self).2
  simp only [stepR_zero, mul_one] at val
  have der : Ev (∀ v, ‖v‖ = 1 → ∀ xr,
      Real.sqrt (radius hr xr) * stepR w * ‖fderiv ℝ fr xr v‖ ≤ stepR t) := by
    refine ev_forall.mpr fun vr => ev_imp.mpr fun normv => ?_
    have hvr : ‖vr‖ ≲[thin] stepR 0 := by
      simp only [stepR_zero]
      price [normv]
    obtain ⟨v, rv⟩ : ∃ v : KV 4, Reads v vr :=
      exists_reading_iff.mpr (.of_thin hvr)
    have mod : ModelsOn (fun x => difZ f x v) (fun xr => fderiv ℝ fr xr vr) Set.univ :=
      fun x _ _ => ((hf.draws x).difZ rv).reads
    apply r.weighted ht (hf.spool.mono fun i => i.fderiv _) mod w
    intro x q geo
    rw [← add_zero (p-q/2)]
    exact (hf.hol x).price_difZ_disc (fun y hy => b y (geo y hy).1 q (geo y hy).2)
      mem_disc_self (rv.price_norm_iff.mpr hvr)
  filter_upwards [hf.spool, r.h_bounds, r.scale, val, der] with i spool hx s v d
  exact weighted_interp (spool.cd.differentiable (by simp)) hx.1 hx.2 r.pos r.one
    (stepR_pos w) s (stepR_pos t).le v (fun x a e => d a e x)

omit [TransferTheory] [ArcTheory] in
lemma Reel.bound (hf : Reel w f fr) (r : Loom α w h hr) (ht : t < p)
    (b : ∀ x ∈ kBelt, Price p (f x)) :
    Ev (∀ xr, ‖fr xr‖ ≤ factorY α (stepR t) (stepR w)) := by
  have val : Ev (∀ xr, ‖fr xr‖ ≤ stepR t) := by
    apply test hf.spool hr (fun _ z => ‖z‖ ≤ stepR t)
    · exact Ev.of_forall fun _ => by simpa using (stepR_pos t).le
    intro x _ rx m
    exact (((hf.draws x).reads rx).norm_lt_stepR
      ((b x (r.belt rx m)).high ht)).mono fun i => i.le
  filter_upwards [val, r.scale] with i v s
  exact fun x => (v x).trans (le_factorY r.pos.le (stepR_pos w) s (stepR_pos t).le)

lemma Reel.y1 (hf : Reel w f fr) (r : Loom α w h hr) (ht : t < p)
    (b : KY1 h p f) :
    Ev (Y1 α hr (factorY α (stepR t) (stepR w)) fr) := by
  have d : Ev (∀ i, Y α hr (factorY α (stepR t) (stepR w)) (Cal.D i fr)) :=
    Filter.eventually_all.mpr fun i => (hf.der i).y r ht (b.der i)
  filter_upwards [hf.bound r ht b.bound, d] with _ v g using ⟨fun x _ => v x, g⟩

lemma Reel.x (hf : Reel w f fr) (r : Loom α w h hr) (ht : t < p)
    (b : KX h p f) :
    Ev (X α hr (factorY α (stepR t) (stepR w)) fr) := by
  have d : Ev (∀ i, Y1 α hr (factorY α (stepR t) (stepR w)) (Cal.D i fr)) :=
    Filter.eventually_all.mpr fun i => (hf.der i).y1 r ht (b.der i)
  filter_upwards [hf.bound r ht b.bound, d] with _ v g using ⟨fun x _ => v x, g⟩

omit [Zoom] [TransferTheory] [ArcTheory] in
private lemma nearMin {P : ℝ → Prop} {c ε : ℝ} (hc : P c) (he : 0 < ε) :
    ∃ x, P x ∧ ∀ y, P y → |x| ≤ |y| + ε := by
  let S := (abs '' {x | P x})
  have b : BddBelow S := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg x⟩
  have n : S.Nonempty := ⟨_, c, hc, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt n (lt_add_of_pos_right _ he)
  exact ⟨x, hx, fun y hy => h.le.trans (by gcongr; exact csInf_le b ⟨y, hy, rfl⟩)⟩

omit [TransferTheory] [ArcTheory] in
private lemma close_buy {P : Hy (ℝ → Prop)}
    (ok : ∀ t < p, Ev (P (factorY α (stepR t) (stepR w)))) :
    ∃ c : Hy ℝ, c ≲[thin] stepR (p-α*w) ∧ Ev (P c) := by
  have e (q : ℝ) (l : q < p - α*w) : Ev (P (40 * stepR q)) := by
    have i := ok (q+α*w) (by karith [l])
    filter_upwards [i] with u i
    have z : stepR w ^ α = stepR (α*w) := by
      unfold stepR
      rw [← Real.rpow_mul Zoom.big_pos.le, neg_mul, mul_comm w]
    unfold factorY at i
    rw [stepR_add, z, ← mul_assoc, mul_div_cancel_right₀ _ (stepR_pos _).ne'] at i
    exact i
  obtain ⟨c, hc⟩ := ev_exists.mp ((e _ (sub_one_lt _)).mono fun i =>
    nearMin i (stepR_pos (p-α*w)))
  refine ⟨c, thin_close fun q l => ?_, hc.mono And.left⟩
  have b := (hc.and (e q l)).mono fun i => i.1.2 _ i.2
  price [b, stepR_thin_iff.mpr l.le]

lemma Reel.buy (hf : Reel w f fr) (r : Loom α w h hr) : BuyY α w h hr f fr where
  y b := close_buy (P := fun c => Y α hr c fr) fun _ ht => hf.y r ht b
  y1 b := close_buy (P := fun c => Y1 α hr c fr) fun _ ht => hf.y1 r ht b
  x b := close_buy (P := fun c => X α hr c fr) fun _ ht => hf.x r ht b

end Boiler
end

/-!
# Painting exact raw sources

ADS stationary restoration (`rell`): lifting sources to real smooth
data with exact support. A margin (`Clear`) in zoom gives us a raw mask
we may apply to *arbitrary* lifts (even before obtaining smoothness);
any realization narrower than the masking margin thus retains exact
support and exact zoom readings. This yields a reusable renderer: it
doesn't need a chosen representative, so it works for any number of
auxiliary parameters in a single lift.
-/

open Ultra ZoomCalc

open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

namespace Boiler

open Ax

variable {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
def mask (W : Set (V 4)) (s : ℝ) (f : V 4 → E) (x : V 4) : E :=
  if Metric.closedBall x s ⊆ W then f x else 0

def stencil (W : Set (V 4)) (s : ℝ) (f : V 4 → E) : V 4 → E :=
  realizeRaw s (mask W s f)

lemma stencil_support [FilterTheory] (W : Set (V 4)) (s : ℝ) (f : V 4 → E) :
    Function.support (stencil W s f) ⊆ W := by
  intro x hx
  contrapose! hx
  have h : Set.EqOn (mask W s f) 0 (Metric.closedBall x s) :=
    fun y hy => ite_eq_right fun m => hx (m (Metric.mem_closedBall'.mpr hy))
  have b := realizeRaw_local h
  rw [realizeRaw_zero] at b
  exact Function.notMem_support.mpr b

section
variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Cart A] [Reps A E] [RepsCart A E]
  {f : KV 4 → A} {fr : Hy (V 4 → E)} {W : Hy (Set (V 4))} {p w t : ℝ}

def Roomy (f : KV 4 → A) (W : Hy (Set (V 4))) (p : ℝ) : Prop :=
  ∀ x ∈ hull (fun [UIdx] => Wᶜ), Disjoint (disc p x) (Function.support f)

omit [FiniteDimensional ℝ E] in
lemma mask_models (hc : Roomy f W p) (ht : p < t) (hm : ModelsOn f fr Set.univ) :
    ModelsOn f (mask W (stepR t) fr) Set.univ := by
  intro x m xr rx
  by_cases h : Ev (Metric.closedBall xr (stepR t) ⊆ W)
  · exact (hm m rx).congr (h.mono fun i => (ite_eq_left i).symm)
  have h := ev_not.mpr h
  obtain ⟨yr, hyr⟩ := ev_exists.mp (h.mono Set.not_subset.mp)
  have b : ‖xr - yr‖ ≲[thin] stepR t :=
    .of_le (Ev.of_forall (norm_nonneg _)) (hyr.mono fun i => by
      rw [← dist_eq_norm, dist_comm]
      exact i.1)
  obtain ⟨d, rd⟩ : ∃ d : KV 4, Reads d (xr - yr) :=
    exists_reading_iff.mpr (.of_thin b)
  have y : x - d ∈ hull (fun [UIdx] => Wᶜ) :=
    ⟨yr, (rx.sub rd).congr (Ev.of_forall (sub_sub_cancel _ _)), hyr.mono And.right⟩
  have hx : x ∈ disc p (x - d) := by
    change High p _
    rw [sub_sub_cancel]
    exact (rd.price_norm_iff.mpr b).high ht
  have z : f x = 0 := Function.notMem_support.mp (Set.disjoint_left.mp (hc _ y) hx)
  rw [z]
  exact Reads.zero.congr (h.mono fun i => (ite_eq_right i).symm)

omit [FiniteDimensional ℝ E] in
lemma stencil_ok [FilterTheory] (hc : Roomy f W p) (ht : max (max w 0) p < t)
    (hm : ModelsOn f fr Set.univ) (hol : ∀ x, Hol f (disc w x)) :
    ModelsOn f (stencil W (stepR t) fr) Set.univ ∧
    TameZ (stencil W (stepR t) fr) (Set.univ : Set (KV 4)) := by
  obtain ⟨hw, hp⟩ := max_lt_iff.mp ht
  exact (mask_models hc hp hm).realizedOn
    (fun x _ => ⟨Set.subset_univ _, hol x⟩) hw (Ev.of_forall (stepR_pos t)) (by price [])

end

lemma roomy_ann [Zoom] [AxK.Theory] {A : Type} [AddCommGroup A] {f : KV 4 → A}
    (h : Function.support f ⊆ kSourceAnn) :
    Roomy f (fun [UIdx] => sourceAnn) 0 := by
  rintro x ⟨xr, rx, bad⟩
  apply Set.disjoint_left.mpr
  rintro y ⟨q, hq, d⟩ hy
  obtain ⟨lo, hi⟩ := h hy
  have close : |AxK.srad y - AxK.srad x| < 0.1 := by
    zprice +sign [hq, AxK.price_srad_sub d]
  have r := AxK.model_srad (Set.mem_univ _) rx
  obtain ⟨l, u⟩ := abs_lt.mp close
  have a := (reads_decimal _ _ _).ev_lt r (show 2.5 < _ by karith [lo,u])
  have b := r.ev_lt (reads_decimal _ _ _) (show _ < 4.1 by karith [hi,l])
  exact (ev_not.mp bad) ((a.and b).mono fun i => ⟨i.1.le, i.2.le⟩)

/-! ### Stationarize, symmetrize and average the stencil -/

open scoped Matrix

structure Frame (W : Set (V 4)) : Prop where
  sub : W ⊆ sourceAnn
  time : ∀ t, Set.MapsTo (shiftT t) W W
  axial : ∀ z, Set.MapsTo (rot z) W W
  rev : Set.MapsTo Ax.rev W W

lemma Frame.ann : Frame sourceAnn where
  sub := subset_rfl
  time t x m := by simpa [sourceAnn, srad_shiftT] using m
  axial z x m := by simpa [sourceAnn] using m
  rev x m := by simpa [sourceAnn] using m

lemma Frame.region {W} (h : Region W) : Frame W :=
  ⟨fun x m => ⟨(le_trans (by norm_num) (h.radial x m).1),
    (h.radial x m).2.trans (by norm_num)⟩, h.time, h.axial, h.rev⟩

structure Prepared (W : Set (V 4)) (f : V 4 → E) : Prop where
  cd : ContDiff ℝ ∞ f
  time : ∀ x, StationaryAt f x
  support : Function.support f ⊆ W

def pad (W : Set (V 4)) (s : ℝ) (f : V 4 → E) (x : V 4) :=
  stencil W s f (shiftT (-x 0) x)

lemma prepared_pad [FilterTheory] {W} (h : Frame W) (s : ℝ) (f : V 4 → E) :
    Prepared W (pad W s f) where
  cd := by
    have g : ContDiff ℝ ∞ (stencil W s f) := (realizeRaw_spec _ _).1
    unfold pad
    simp only [shiftT_eq_add_smul]
    exact g.comp (contDiff_id.add ((contDiff_apply ℝ ℝ (0 : Fin 4)).neg.smul contDiff_const))
  time x t := by simp [pad, shiftT]
  support := by
    intro x hx
    have m : shiftT (-x 0) x ∈ W := stencil_support W s f hx
    simpa [← shiftT_add, shiftT_zero] using h.time (x 0) m

def twin (g : FieldM) : FieldM :=
  fun x => (0.5 : ℝ) • (g x + (g x)ᵀ)

lemma twin_sym (g : FieldM) (x) : (twin g x).IsSymm := by
  simp [twin, Matrix.IsSymm, add_comm]

lemma Prepared.twin {W} {g : FieldM} (h : Prepared W g) :
    Prepared W (twin g) where
  cd := (h.cd.add (AxMean.tr.contDiff.comp h.cd)).const_smul _
  time x t := by simp [Boiler.twin, h.time x t]
  support := fun x hx => h.support fun z => hx (by simp [Boiler.twin, z])

def paintV (W : Set (V 4)) (s : ℝ) (f : FieldV) : FieldV :=
  avgV (pad W s f)

def paintM (W : Set (V 4)) (s : ℝ) (f : FieldM) : FieldM :=
  avgM (twin (pad W s f))

variable [Zoom] {w p t : ℝ} {W : Hy (Set (V 4))} {H : KFieldV} {S : KFieldM}

lemma twin_draws {g : Hy FieldM} (k : KSymM S) {x} (d : DrawsAt S g x) :
    DrawsAt S (twin g) x := by
  have h : DrawsAt (fun _ => (0.5 : K)) (fun _ => (0.5 : ℝ)) x := .const (reads_decimal _ _ _)
  refine (h.smul (d.add d.transpose)).congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp
  rw [(k.symm y).eq, ← two_smul K, ← mul_smul, show (0.5 : K) * 2 = 1 by norm_num, one_smul]

variable [FilterTheory]

omit [FiniteDimensional ℝ E] in
lemma pad_draws
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Reps A E] [RepsCart A E]
    {f : KV 4 → A} {fr : Hy (V 4 → E)}
    (stat : ∀ x, AxK.StationaryAt f x) (hol : ∀ x, Hol f (disc w x))
    (hc : Roomy f W p) (ht : max (max w 0) p < t) (hm : ModelsOn f fr Set.univ)
    (x : KV 4) :
    DrawsAt f (pad W (stepR t) fr) x := by
  have k : DrawsAt (fun x => AxK.shiftT (-x 0) x) (fun x => shiftT (-x 0) x) x := by
    apply DrawsAt.pi
    intro i
    have a := DrawsAt.id (a := x)
    fin_cases i
    · exact (a.apply 0).add (a.apply 0).neg
    · exact a.apply 1
    · exact a.apply 2
    · exact a.apply 3
  obtain ⟨m, r⟩ := stencil_ok hc ht hm hol
  exact ((m.drawsAt r ⟨0, Set.subset_univ _⟩).comp k).congr
    (Filter.Eventually.of_forall fun y => (stat y _).symm)

variable [AverageTheory]

lemma paintV_ok (hw : Ev (Frame W)) (h : KSourceV w H) (hc : Roomy H W p)
    (ht : max (max w 0) p < t) {fr : Hy FieldV} (hm : ModelsOn H fr Set.univ) :
    MatchesV H (paintV W (stepR t) fr) ∧
      Ev (Function.support (paintV W (stepR t) fr) ⊆ W) := by
  have e := hw.mono fun i => prepared_pad i (stepR t) fr
  have d := pad_draws h.time h.hol hc ht hm
  have cd := e.mono fun i => i.cd
  refine ⟨⟨?_, avgV_model cd h.toKSymV (modelsOn_of_drawsAt fun x _ => d x),
    avgV_tame cd (tameZ_of_drawsAt fun x _ => d x)⟩, ?_⟩
  · exact (e.and hw).mono fun ⟨g, f⟩ =>
      avgV_source g.cd g.time (g.support.trans f.sub)
  · exact (e.and hw).mono fun ⟨g, f⟩ => avgV_support f.axial f.rev g.support

lemma paintM_ok (hw : Ev (Frame W)) (h : KSourceM w S) (hc : Roomy S W p)
    (ht : max (max w 0) p < t) {fr : Hy FieldM} (hm : ModelsOn S fr Set.univ) :
    MatchesM S (paintM W (stepR t) fr) ∧
      Ev (Function.support (paintM W (stepR t) fr) ⊆ W) := by
  have e := hw.mono fun i => (prepared_pad i (stepR t) fr).twin
  have d x := twin_draws h.toKSymM (pad_draws (fun y => (h.toric y).time) h.hol hc ht hm x)
  have cd := e.mono fun i => i.cd
  refine ⟨⟨?_, avgM_model cd h.toKSymM (modelsOn_of_drawsAt fun x _ => d x),
    avgM_tame cd (tameZ_of_drawsAt fun x _ => d x)⟩, ?_⟩
  · exact (e.and hw).mono fun ⟨g, f⟩ =>
      avgM_source g.cd g.time (twin_sym _) (g.support.trans f.sub)
  · exact (e.and hw).mono fun ⟨g, f⟩ => avgM_support f.axial f.rev g.support

lemma clearM (h : KSourceM w S) (hw : Ev (Region W)) (hc : Clear (Function.support S) W) :
    ∃ Sr : Hy FieldM, MatchesM S Sr ∧ Ev (Function.support Sr ⊆ W) := by
  obtain ⟨p, hc⟩ := hc
  obtain ⟨fr, m⟩ := h.lifts
  exact ⟨_, paintM_ok (hw.mono Frame.region) h hc (lt_add_one _) m⟩

lemma clearV (h : KSourceV w H) (hw : Ev (Region W)) (hc : Clear (Function.support H) W) :
    ∃ Hr : Hy FieldV, MatchesV H Hr ∧ Ev (Function.support Hr ⊆ W) := by
  obtain ⟨p, hc⟩ := hc
  obtain ⟨fr, m⟩ := h.lifts
  exact ⟨_, paintV_ok (hw.mono Frame.region) h hc (lt_add_one _) m⟩

variable [AxK.Theory]

lemma matchM (h : KSourceM w S) (ht : max (max w 0) 0 < t)
    {fr : Hy FieldM} (m : ModelsOn S fr Set.univ) :
    MatchesM S (paintM sourceAnn (stepR t) fr) :=
  (paintM_ok (.of_forall Frame.ann) h (roomy_ann h.support) ht m).1

lemma matchV (h : KSourceV w H) (ht : max (max w 0) 0 < t)
    {fr : Hy FieldV} (m : ModelsOn H fr Set.univ) :
    MatchesV H (paintV sourceAnn (stepR t) fr) :=
  (paintV_ok (.of_forall Frame.ann) h (roomy_ann h.support) ht m).1

end Boiler

/-! ## Box -/

open Boiler

variable [FilterTheory] [ArcTheory] [TransferTheory] [AverageTheory] [AxK.Theory]

theorem box_ok : BoxTheory where
  buy m tame cd hol _ _ _ rh pos hb low ap ab := by
    refine Reel.buy ⟨fun _ => m.drawsAt tame ⟨0, Set.subset_univ _⟩,
      cd.mono fun h => ⟨h.1, h.2.1, h.2.2⟩, hol⟩ ?_
    have b : BeltSize _ _ := ⟨pos, hb, low⟩
    refine ⟨?_, ap, ab, b.nonneg, kBelt_sourceAnn, ?_⟩
    · exact (rh.ev_pos pos).and ((rh.ev_lt (.ofNat 2) (lt_of_le_of_lt hb one_lt_two)).mono fun h => h.le)
    · intro x xr rx m
      obtain ⟨r, -, -, geo⟩ := b.geo (kBelt_sourceAnn rx m)
      have t := sqrt_rate pos rh rx (geo x mem_disc_self).2
      obtain ⟨σ, rs⟩ := (Moderate.of_thin t.1).exists_value
      exact ⟨r, σ, rs, rs.price_iff.mpr t.1, geo⟩
  makeM h := by
    obtain ⟨_, m⟩ := h.lifts
    exact ⟨_, matchM h (lt_add_one _) m⟩
  makeV h := by
    obtain ⟨_, m⟩ := h.lifts
    exact ⟨_, matchV h (lt_add_one _) m⟩
  makeM_clear := clearM
  makeV_clear := clearV

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.box_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
