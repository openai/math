module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Ripple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Stick error calculus

Soft functions (controlled coefficients) and their ideal of good errors.
In all definitions we work with a *fixed* ride (stick) and quadrature.
Thus we can localize both definitions and proofs; we'll get the all-sticks
and pointwise statements later in RigAPI.

Operations include:
* addition, products (via evaluation of linear maps), subpower sums;
* smooth composition; preservation of Good differences, via a divided
  difference that is itself Soft (also needed for controlling products
  when one factor is rough, see `Key.bulk` in Tiller);
* evaluating the differentiated error on a variation along the stick.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

variable [Run] [Ride] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
open Ride

/-- Differentiability on the stick (ordinary full fderiv in W). -/
def Reg (f : ℋ (W → E)) :=
  ∀ t : ℋ I, Ev (DifferentiableAt ℝ f (z t))

/-- Flat with bounded derivatives. -/
structure Soft (f : ℋ (W → E)) : Prop where
  reg : Reg f
  val : Flat (fun t => f (z t))
  der (i : Stem) : Mild (fun t => pd i f (z t))

/-- A good error: tiny, differentiated in spacetime an oscillation,
and differentiated in momentum still tiny. -/
structure Good [GaugeLine] (f : ℋ (W → E)) : Prop where
  reg : Reg f
  val : Fine (fun t => f (z t))
  dx (i : Fin 4) : Osc (fun t => pd (.inl i) f (z t))
  dp (i : Fin 3) : Fine (fun t => pd (.inr i) f (z t))

variable {f g : ℋ (W → E)}

/-- Same germ at all points on the stick. -/
def Coincide (f g : ℋ (W → E)) :=
  ∀ t : ℋ I, Ev (f =ᶠ[nhds (z t)] g)

theorem Good.congr_germ [GaugeLine] (h : Good f) (e : Coincide f g) : Good g where
  reg t := by
    evt [h.reg t, e t] with ht eq
    exact ht.congr_of_eventuallyEq eq.symm
  val := h.val.congr fun t => (e t).mono fun eq => eq.eq_of_nhds
  dx i := (h.dx i).congr fun t => (e t).mono fun eq => pd_congr _ eq
  dp i := (h.dp i).congr fun t => (e t).mono fun eq => pd_congr _ eq

theorem Good.congr [GaugeLine] (h : Good f)
    (e : ∀ x : ℋ W, Beach x → Ev (f x = g x)) : Good g :=
  h.congr_germ fun t => (beach t).nhds e

theorem Good.soft [GaugeLine] (h : Good f) : Soft f where
  reg := h.reg
  val := h.val.flat
  der
    | .inl i => (h.dx i).mild
    | .inr i => (h.dp i).mild

/-! ## Algebra -/

private theorem Reg.add (h : Reg f) (k : Reg g) : Reg (fun x => f x + g x) := by
  intro t
  evt [h t, k t] with ht kt
  exact ht.add kt

private theorem Reg.pd_plus (h : Reg f) (k : Reg g) (i : Stem) (t : ℋ I) :
    Ev (pd i f (z t) + pd i g (z t) = pd i (fun x => f x + g x) (z t)) := by
  evt [h t, k t] with ht kt
  exact (pd_add _ ht kt).symm

theorem Soft.add (h : Soft f) (k : Soft g) : Soft (fun x => f x + g x) :=
  ⟨h.reg.add k.reg, h.val.add k.val,
    fun i => ((h.der i).add (k.der i)).congr (h.reg.pd_plus k.reg _)⟩

theorem Good.add [GaugeLine] (h : Good f) (k : Good g) : Good (fun x => f x + g x) :=
  ⟨h.reg.add k.reg, h.val.add k.val,
    fun i => ((h.dx i).add (k.dx i)).congr (h.reg.pd_plus k.reg _),
    fun i => ((h.dp i).add (k.dp i)).congr (h.reg.pd_plus k.reg _)⟩

theorem Good.restore [GaugeLine] (h : Good (fun x => g x - f x)) (hf : Soft f) :
    Soft g := by
  simpa only [sub_add_cancel] using h.soft.add hf

theorem soft_const {a : ℋ E} (h : Bound a) : Soft (fun _ => a) := by
  refine ⟨fun _ => Ev.all (by intro; exact differentiableAt_const _), flat_const h, ?_⟩
  intro i
  simp only [pd_const]
  exact fine_zero.mild

theorem good_zero [GaugeLine] : Good (fun _ => (0 : E)) := by
  refine ⟨(soft_const (bounded (0 : E))).reg, fine_zero, fun _ => ?_, fun _ => ?_⟩
  · simpa only [pd_const] using (osc_zero (E := E))
  · simpa only [pd_const] using (fine_zero (E := E))

section
variable {k : ℋ (W → F)} {p : ℋ (W → F →L[ℝ] E)}

private theorem Reg.eval (hp : Reg p) (hk : Reg k) :
    Reg (fun x => p x (k x)) := by
  intro t
  evt [hp t, hk t] with h1 h2
  exact h1.clm_apply h2

private theorem Reg.pd_product (hp : Reg p) (hk : Reg k) (i : Stem) (t : ℋ I) :
    Ev (pd i p (z t) (k (z t)) + p (z t) (pd i k (z t)) =
        pd i (fun x => p x (k x)) (z t)) := by
  evt [hp t, hk t] with h1 h2
  exact (pd_eval _ h1 h2).symm

theorem Soft.eval (hp : Soft p) (hk : Soft k) : Soft (fun x => p x (k x)) :=
  ⟨hp.reg.eval hk.reg, hp.val.eval hk.val,
    fun i =>
      (((hp.der i).eval hk.val.mild).add (hp.val.mild.eval (hk.der i))).congr
        (hp.reg.pd_product hk.reg _)⟩

/-- Leibniz gives the ideal property: when differentiating horizontally,
the first term is tiny and the second still cancels against flat factors. -/
theorem Soft.eval_good [GaugeLine] (hp : Soft p) (hk : Good k) :
    Good (fun x => p x (k x)) :=
  ⟨hp.reg.eval hk.reg, hp.val.mild.eval_fine hk.val,
    fun i =>
      (((hp.der _).eval_fine hk.val).osc.add (hp.val.eval_osc (hk.dx i))).congr
        (hp.reg.pd_product hk.reg _),
    fun i =>
      (((hp.der _).eval_fine hk.val).add (hp.val.mild.eval_fine (hk.dp i))).congr
        (hp.reg.pd_product hk.reg _)⟩

theorem Soft.map (h : Soft f) (T : E →L[ℝ] F) : Soft (fun x => T (f x)) :=
  (soft_const (bounded T)).eval h

theorem Good.map [GaugeLine] (h : Good f) (T : E →L[ℝ] F) : Good (fun x => T (f x)) :=
  (soft_const (bounded T)).eval_good h

theorem Good.neg [GaugeLine] (h : Good f) : Good (fun x => -f x) :=
  h.map (-ContinuousLinearMap.id ℝ E)

theorem Good.sub [GaugeLine] (h : Good f) (j : Good g) : Good (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add j.neg

theorem Good.eval [GaugeLine] (hp : Good p) (hk : Soft k) : Good (fun x => p x (k x)) :=
  (hk.map (.apply ℝ E)).eval_good hp

end

open ContinuousLinearMap

section
variable {u v : ℋ (W → ℝ)}

theorem Soft.mul (h : Soft u) (j : Soft v) : Soft (fun x => u x * v x) :=
  (h.map (.mul ℝ ℝ)).eval j

theorem Soft.mul_good [GaugeLine] (h : Soft u) (j : Good v) :
    Good (fun x => u x * v x) :=
  (h.map (.mul ℝ ℝ)).eval_good j

theorem Good.mul [GaugeLine] (h : Good u) (j : Soft v) : Good (fun x => u x * v x) :=
  (h.map (.mul ℝ ℝ)).eval j

end

section
variable {α : Type} {s : ℋ (Finset α)} {a : ℋ (α → W → E)}

/-- The ideal is closed even under sums of a subpower number of terms. -/
theorem good_sum [GaugeLine] (hs : Bound (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ α, Ev (i ∈ s) → Good (a i)) :
    Good (fun x => ∑ i ∈ s, a i x) := by
  have d (t : ℋ I) : Ev (∀ i ∈ s, DifferentiableAt ℝ (a i) (z t)) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun i hi => (h i hi).reg t
  let b (j : Stem) : ℋ (α → I → E) := fun i t => pd j (a i) (z t)
  have e (j : Stem) (t : ℋ I) :
      Ev ((∑ i ∈ s, b j i t) = pd j (fun x => ∑ i ∈ s, a i x) (z t)) :=
    (d t).mono fun dt => (pd_sum _ dt).symm
  refine ⟨fun t => (d t).mono fun dt => DifferentiableAt.fun_sum dt,
    fine_sum hs fun i hi => (h i hi).val, fun j => ?_, fun j => ?_⟩
  · exact (osc_sum hs (a := b (.inl j)) fun i hi => (h i hi).dx j).congr (e _)
  · exact (fine_sum hs (a := b (.inr j)) fun i hi => (h i hi).dp j).congr (e _)

theorem Good.sum [GaugeLine] (s : Finset α) (h : ∀ i ∈ s, Good (a i)) :
    Good (fun x => ∑ i ∈ s, a i x) :=
  fixed_sum s Good good_zero Good.add h

theorem Soft.sum (s : Finset α) (h : ∀ i ∈ s, Soft (a i)) :
    Soft (fun x => ∑ i ∈ s, a i x) :=
  fixed_sum s Soft (soft_const (bounded _)) Soft.add h

end

theorem Soft.pair {g : ℋ (W → F)} (h : Soft f) (k : Soft g) :
    Soft (fun x => (f x, g x)) := by
  simpa only [inl_apply, inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
    (h.map (inl ℝ E F)).add (k.map (inr ℝ E F))

theorem Good.pair [GaugeLine] {g : ℋ (W → F)} (h : Good f) (k : Good g) :
    Good (fun x => (f x, g x)) := by
  simpa only [inl_apply, inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
    (h.map (inl ℝ E F)).add (k.map (inr ℝ E F))

section
variable {ι : Type} [Fintype ι] {u : ℋ (W → ι → E)}

theorem Soft.apply (h : Soft u) (i : ι) : Soft (fun y => u y i) := h.map (proj i)

theorem Soft.pi (h : ∀ i, Soft (fun y => u y i)) : Soft u := by
  classical
  simpa only [single_apply, Finset.univ_sum_single] using
    Soft.sum Finset.univ fun i _ => (h i).map (single ℝ (fun _ => E) i)

theorem Good.pi [GaugeLine] (h : ∀ i, Good (fun y => u y i)) : Good u := by
  classical
  simpa only [single_apply, Finset.univ_sum_single] using
    Good.sum Finset.univ fun i _ => (h i).map (single ℝ (fun _ => E) i)

omit [Ride] in
theorem Osc.pi [GaugeLine] {u : ℋ (I → ι → E)} (h : ∀ i, Osc (fun y => u y i)) : Osc u := by
  classical
  simpa only [single_apply, Finset.univ_sum_single] using
    Osc.sum Finset.univ fun i _ => (h i).map (single ℝ (fun _ => E) i)

end

/-- For proving good after changing amplitude. -/
theorem good_multiplied [GaugeLine] {g : ℋ (W → ℝ)} {s : ℋ ℝ} (d : Reg g)
    (a : Fine (fun t => s * g (z t)))
    (l : ∀ i, Osc (fun t => s * pd (.inl i) g (z t)))
    (r : ∀ i, Fine (fun t => s * pd (.inr i) g (z t))) :
    Good (fun x => s * g x) where
  reg t := (d t).mono fun h => (differentiableAt_const _).mul h
  val := a
  dx i := by simpa only [pd_scale] using l i
  dp i := by simpa only [pd_scale] using r i

/-! ## Variation -/

-- Explicit domain on Axes.coord avoids costly defeqs here.

theorem Soft.der_bound (h : Soft f) {w : ℋ W} (hw : Bound w) :
    Mild (fun t => fderiv ℝ f (z t) w) := by
  simp only [fderiv_eq_sum]
  exact Mild.sum _ fun i _ => ((flat_const hw).mild.map (Axes.coord (E := W) i)).smul (h.der i)

/-- Nearly vertical vector: full gain. -/
theorem Good.der_fine [GaugeLine] (h : Good f) {w : ℋ W} (hw : Bound w)
    (hx : Tiny w.1) : Fine (fun t => fderiv ℝ f (z t) w) := by
  simp only [fderiv_eq_sum]
  refine Fine.sum _ ?_
  rintro (i | i) _
  · have x : Fine (fun _ => w.1) := fun _ => hx
    exact (x.map (Axes.coord (E := X 4) i)).smul (h.dx i).mild
  · exact ((flat_const hw).mild.map (Axes.coord (E := W) (.inr i))).smul_fine (h.dp i)

/-- On the varying vector we still get cancellation, via flatness of
its horizontal component. -/
theorem Good.variation [GaugeLine] (h : Good f) :
    Osc (fun t => fderiv ℝ f (z t) (v t)) := by
  simp only [fderiv_eq_sum]
  refine Osc.sum _ ?_
  rintro (i | i) _
  · exact (vf.map (Axes.coord (E := X 4) i)).smul_osc (h.dx i)
  · exact ((vm.map (Axes.coord (E := W) (.inr i))).smul_fine (h.dp i)).osc

/-! ## Smooth compositions -/

theorem Soft.smooth {u : E → F} {S : Set E} [LocallyCompactSpace E] (h : Soft f)
    (d : COn 1 u S) (s : ∀ t : ℋ I, Safe S (f (z t))) :
    Soft (fun x => u (f x)) := by
  refine ⟨fun t => ?_, h.val.smooth d s, ?_⟩
  · evt [h.reg t, (s t).mem] with hd hs
    exact (d _ hs).diff1.comp _ hd
  have m : Mild (fun t => fderiv ℝ u (f (z t))) :=
    fun t => Scale.Bd.zero_iff.mpr ((s t).dom_of_continuousOn fun x hx =>
      ((d x hx).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine fun i => (m.eval (h.der i)).congr fun t => ?_
  evt [h.reg t, (s t).mem] with hd hs
  exact (pd_chain _ (d _ hs).diff1 hd).symm

open Set Filter Topology

-- The open set where slopeMap has the needed regularity and
-- implements divided differences (locally).

private def slopes (u : E → F) : Set (E × E) :=
  smoothSet 1 (slopeMap u) ∩
    interior {w | slopeMap u w w.2 = u (w.1 + w.2) - u w.1}

variable [CompleteSpace F]

omit [Run] [Ride] in
private theorem mem_slopes {u : E → F} {x : E} (d : CAt 2 u x) : (x, 0) ∈ slopes u := by
  refine ⟨?_, mem_interior_iff_mem_nhds.mpr ?_⟩
  · exact contDiffAt_slopeMap fun t _ => by rw [smul_zero, add_zero]; exact d
  obtain ⟨r, hr, hub⟩ := Metric.mem_nhds_iff.mp
    ((smoothSet_open 1 u).mem_nhds (show x ∈ smoothSet 1 u from d.lower (by decide)))
  have hx := Metric.ball_mem_nhds x hr
  have cn : ContinuousAt (fun w : E × E => w.1 + w.2) (x, 0) :=
    continuousAt_fst.add continuousAt_snd
  have h₂ : Metric.ball x r ∈ 𝓝 (x+0) := by simpa only [add_zero] using hx
  filter_upwards [continuousAt_fst (p := (x, (0 : E))) hx, cn h₂] with w h1 h2
  apply slopeMap_apply
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact hub (by simpa using (convex_ball x r).add_smul_sub_mem h1 h2 ht)

variable [LocallyCompactSpace E]

omit [Ride] in
private theorem safe_slopes {x y : ℋ E} {S : Set E} {u : E → F}
    (s : Safe S x) (d : COn 2 u S) (h : Tiny y) :
    Safe (slopes u) (x, y) := by
  have hx : Safe (slopes u) (x, 0) :=
    s.map (continuousOn_id.prodMk continuousOn_const) fun x hx => mem_slopes (d _ hx)
  refine safe_near hx ((smoothSet_open 1 _).inter isOpen_interior) ?_
  simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  exact h.image (L := inr ℝ E E) (bounded _)

variable [GaugeLine] {S : Set E} {u : E → F}

/-- A soft divided difference. -/
theorem Good.slope (k : Good (fun x => g x - f x))
    (h : Soft f) (d : COn 2 u S) (s : ∀ t : ℋ I, Safe S (f (z t))) :
    ∃ p : ℋ (W → E →L[ℝ] F), Soft p ∧
      Coincide (fun x => p x (g x - f x)) (fun x => u (g x) - u (f x)) := by
  have hsafe := fun t => safe_slopes (s t) d (k.val t)
  have a := h.pair k.soft
  refine ⟨fun x => slopeMap u (f x, g x - f x), a.smooth (fun _ hx => hx.1) hsafe, fun t => ?_⟩
  evt [(hsafe t).mem, a.reg t] with hm ht
  filter_upwards [ht.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hm.2)] with x hx
  simpa only [add_sub_cancel] using hx

theorem Good.smooth_pair (k : Good (fun x => g x - f x))
    (h : Soft f) (d : COn 2 u S) (s : ∀ t : ℋ I, Safe S (f (z t))) :
    Good (fun x => u (g x) - u (f x)) := by
  obtain ⟨_, hp, e⟩ := k.slope h d s
  exact (hp.eval_good k).congr_germ e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
