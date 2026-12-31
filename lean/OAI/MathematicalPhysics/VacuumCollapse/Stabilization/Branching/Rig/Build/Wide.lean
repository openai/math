module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePrep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesMetric
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build

/-!
# Basic estimates for the through-cap construction

Helpers organized around:

* `Cost` — control in a series of gauges through every standard order;
  `Wide` — all-order ordinary cylinder regularity, with cost bound.
* `Drift` — nil variation, tilted, regular at zero nil through all orders.
  Bounds for such variations use the `Joint` calculus of `Dome`.
* `Tune` — family continuity (through all standard orders), including echo.
* `Pass` — multiplication by a linear-map field with wide bounds. Used
  for seam and beam estimates.

This file handles only Wide estimates; in particular `Cost.wide_seam`.
Also set the cap-band masks at macro scales here.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render SmoothBranching.Cyl Solve SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Filter Dome
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
  SmoothBranching.FastInstances.Normed ContDiff Topology Solve.Quick

sb_fix_matrix

/-! ## Optional instance shortcuts

Use with the same caveats as for `FastInstances`.
-/

namespace Shortcut

variable (E : Type) [NormedAddCommGroup E]
@[reducible] scoped instance (priority := 1001) : AddCommGroup (V 4 → E) := by infer_instance
variable [NormedSpace ℝ E]
@[reducible] scoped instance (priority := 1001) : Module ℝ (V 4 → E) := by infer_instance
@[reducible] scoped instance (priority := 1001) : Dilate (V 4 → E) := by infer_instance
@[reducible] scoped instance (priority := 1001) : CdScale (V 4 → E) := by infer_instance

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (ι κ : Type) [Fintype ι] [Fintype κ]

scoped instance (priority := 1001) : FiniteDimensional ℝ ℝ := by infer_instance

scoped instance (priority := 1001) : FiniteDimensional ℝ (E × F) := by infer_instance

scoped instance (priority := 1001) : FiniteDimensional ℝ (ι → E) := by infer_instance

scoped instance (priority := 1001) : FiniteDimensional ℝ (Matrix ι κ E) := by infer_instance

scoped instance (priority := 1001) : FiniteDimensional ℝ (E →L[ℝ] F) := by infer_instance

end Shortcut
open scoped Shortcut

/-! ## Costs -/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Which gauges to use through successive orders. -/
structure Test (E : Type) [AddCommGroup E] [Module ℝ E] where
  g : ℕ → Hy (Gauge E)
  ok (n : ℕ) : EvValid (g n)

def Test.prod (v : Test E) (w : Test F) : Test (E × F) where
  g n := (v.g n).prod (w.g n)
  ok n := prod_ok (v.ok n) (w.ok n)

variable [CdScale E] [CdScale F]

def Test.broad : Test E where
  g n := cd n
  ok _ := cd_ok

/-- Regularity and cost, through all standard orders. -/
structure Cost (β : Budget) (v : Test E) (f : Hy E) (A : Hy ℝ) : Prop where
  slick : Slick f
  bound (n : ℕ) : f ≲g[β, v.g n] A

abbrev Wide (β : Budget) (f : Hy E) (A : Hy ℝ) :=
  Cost β Test.broad f A

namespace Cost

variable {β γ : Budget} {v : Test E} {w : Test F} {f g : Hy E} {A B : Hy ℝ}

lemma wide (h : ∀ n : ℕ, f ≲g[β, cd n] A) : Wide β f A :=
  ⟨fun n => (h n).mem, h⟩

lemma bounds (hf : Wide β f A) (n : ℕ) : f ≲g[β, cd n] A := hf.bound n

lemma trans (hf : Cost β v f A) (h : A ≲[β] B) : Cost β v f B :=
  ⟨hf.slick, fun n => (hf.bound n).trans h⟩

lemma mono (hf : Cost β v f A) (h : β ≤ γ) : Cost γ v f A :=
  ⟨hf.slick, fun n => (hf.bound n).mono h⟩

lemma congr (hf : Cost β v f A) (h : Ev (f = g)) : Cost β v g A :=
  ⟨hf.slick.congr h, fun n => (hf.bound n).congr h⟩

/-- Change rate, budget or both. E.g. passing from far to poly, spending
a fraction of a power of r. -/
lemma trade (hf : Cost β v f A) (h : ∀ s, s ≲[β] A → s ≲[γ] B) : Cost γ v f B :=
  ⟨hf.slick, fun n =>
    let ⟨_, g, hs⟩ := hf.bound n
    ⟨_, g, h _ hs⟩⟩

protected lemma zero : Cost β v 0 A :=
  ⟨.zero, fun n => (v.ok n).zero⟩

lemma add (hf : Cost β v f A) (hg : Cost β v g A) : Cost β v (f + g) A :=
  ⟨hf.slick.add hg.slick, fun n => (v.ok n).add (hf.bound n) (hg.bound n)⟩

lemma neg (hf : Cost β v f A) : Cost β v (-f) A :=
  ⟨hf.slick.neg, fun n => (v.ok n).neg (hf.bound n)⟩

lemma sub (hf : Cost β v f A) (hg : Cost β v g A) : Cost β v (f - g) A :=
  ⟨hf.slick.sub hg.slick, fun n => (v.ok n).sub (hf.bound n) (hg.bound n)⟩

lemma scale (hf : Cost β v f A) (c : Hy ℝ) : Cost β v (c • f) (c*A) :=
  ⟨hf.slick.smul _, fun n => (v.ok n).smul (.refl _) (hf.bound n)⟩

lemma prod {u : Hy F} (hf : Cost β v f A) (hu : Cost β w u A) :
    Cost β (v.prod w) (f, u) A :=
  ⟨hf.slick.prod hu.slick, fun n =>
    ((v.ok n).prod_iff (w.ok n)).mpr ⟨hf.bound n, hu.bound n⟩⟩

variable {u : Hy (E × F)}

lemma fst (hu : Cost β (v.prod w) u A) : Cost β v u.1 A :=
  ⟨hu.slick.fst, fun n => (((v.ok n).prod_iff (w.ok n)).mp (hu.bound n)).1⟩

lemma snd (hu : Cost β (v.prod w) u A) : Cost β w u.2 A :=
  ⟨hu.slick.snd, fun n => (((v.ok n).prod_iff (w.ok n)).mp (hu.bound n)).2⟩

lemma first (hu : Wide β u A) : Wide β u.1 A := hu.fst (w := Test.broad)

lemma second (hu : Wide β u A) : Wide β u.2 A := hu.snd (v := Test.broad)

lemma product {z : Hy F} (hf : Wide β f A) (hz : Wide β z A) : Wide β (f, z) A :=
  hf.prod hz

lemma sheet {u : Hy (Fin 2 → E)} (hu : Wide β u A) (i : Fin 2) : Wide β (u i) A :=
  wide fun n => cd_two_iff.mp (hu.bounds n) i

lemma sum {ι : Type} {s : Finset ι} {f : Hy (ι → E)}
    (h : ∀ i ∈ s, Cost β v (f i) A) : Cost β v (∑ i ∈ s, f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Cost
end

/-! ## Wide fields -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {β : Budget} {A C : Hy ℝ} {x : Hy (V 4)}

lemma rad_ne (hx : Ev (x ≠ 0)) : Ev (rad x ≠ 0) := hx.mono rad_eq_zero.not.mpr

namespace Cost

variable {u : Hy (V 4 → E)} {v : Hy (V 4 → F)}

lemma at_zero {w} (hu : Cost β w u A) : Ev (u 0 = 0) := hu.slick.at_zero

lemma jets (hu : Wide β u A) (hx : Ev (x ≠ 0)) : Optic.RawJet β A 1 u x :=
  (Optic.cd_iff_raw.mp hu.bounds).2 _ hx

lemma solo (hu : Wide β u A) (hx : Ev (x ≠ 0)) : Solo β A (rad x) u x := by
  have h := hu.jets hx
  unfold Optic.RawJet Optic.Raw at h
  simpa only [one_mul] using h

lemma val (hu : Wide β u A) (hx : Ev (x ≠ 0)) : ‖u x‖ ≲[β] A :=
  (hu.solo hx).val

lemma joint (hu : Wide β u A) (hx : Ev (x ≠ 0)) : Joint β A (rad x) (fun _ => u) x :=
  (hu.solo hx).joint

lemma of_solo (hz : Ev (u 0 = 0))
    (h : ∀ {x : Hy (V 4)}, Ev (x ≠ 0) → Solo β A (rad x) u x) : Wide β u A := by
  refine wide (Optic.cd_iff_raw.mpr ⟨hz, fun _ hx => ?_⟩)
  unfold Optic.RawJet Optic.Raw
  simpa only [one_mul] using h hx

lemma pair (hu : Wide β u A) (hv : Wide β v A) :
    Wide β (fun x => (u x, v x)) A :=
  of_solo (filter_all _ => Prod.ext ¡(hu.at_zero) ¡(hv.at_zero))
    fun hx => ((hu.joint hx).prodMk (hv.joint hx)).solo

lemma map (hu : Wide β u A) (L : E →L[ℝ] F) :
    Wide β (fun x => L (u x)) A :=
  of_solo (hu.at_zero.mono fun h => by rw [h, map_zero]) fun hx => ((hu.joint hx).map L).solo

lemma bilinear (hu : Wide β u A) (hv : Wide β v C) (L : E →L[ℝ] F →L[ℝ] G) :
    Wide β (fun x => L (u x) (v x)) (A*C) :=
  of_solo (hv.at_zero.mono fun h => by rw [h, map_zero]) fun hx =>
    ((hu.joint hx).bilinear L (hv.joint hx)).solo

lemma mask {χ : Hy Scalar} (hu : Wide β u A) (hc : Wide β χ 1) : Wide β (χ • u) A :=
  (hc.bilinear hu (ContinuousLinearMap.lsmul ..)).trans (by simpa only [one_mul] using
    (Budget.Bound.refl A))

end Cost

lemma joint_rpd {u : Hy (Nil E)} (hx : Ev (x ≠ 0))
    (hu : Joint β A (rad x) u x) (i : Fin 4) :
    Joint β A (rad x) (fun t => rpd i (u t)) x :=
  (hu.rpd (rad_ne hx) hx (.refl _) i).mono (by ugrow [])

lemma Cost.deriv {u : Hy (V 4 → E)} (hu : Wide β u A) (i : Fin 4) :
    Wide β (rpd i u) A :=
  of_solo (.of_forall (rpd_at_zero ..)) fun hx => (joint_rpd hx (hu.joint hx) i).solo

/-! ## Families -/

section

variable {Y Z : Type} [AddCommGroup Y] [Module ℝ Y] [CdScale Y] [Dilate Y]
  [AddCommGroup Z] [Module ℝ Z] [CdScale Z] [Dilate Z]

variable [Bench] {K : Hy (Set Param)}

/-- Family regularity and echo. -/
structure Tune (K : Hy (Set Param)) (f : Hy (Param → Y)) : Prop where
  cont : SlickOn K f
  loops : Ev (∀ t ∈ K, Loops period (f t))

namespace Tune

variable {f g : Hy (Param → Y)}

lemma slick (hf : Tune K f) {t : Hy Param} (ht : Ev (t ∈ K)) :
    Slick (f t) := hf.cont.slick ht

lemma loop (hf : Tune K f) {t : Hy Param} (ht : Ev (t ∈ K)) :
    Ev (Loops period (f t)) :=
  filter_all _ => (¡(hf.loops)) _ ¡ht

lemma congr (hf : Tune K f) (e : Ev (Set.EqOn f g K)) : Tune K g := by
  refine ⟨hf.cont.congr e, ?_⟩
  filter_upwards [hf.loops, e] with _ h e _ ht
  exact e ht ▸ h _ ht

lemma const {u : Hy Y} (hu : Slick u) (he : Ev (Loops period u)) : Tune K (fun _ => u) :=
  ⟨.const hu, he.mono fun h _ _ => h⟩

protected lemma zero : Tune (Y := Y) K 0 := const .zero (.of_forall .zero)

lemma add (hf : Tune K f) (hg : Tune K g) : Tune K (fun t => f t + g t) :=
  ⟨hf.cont.add hg.cont,
    filter_all _ => fun t h => ((¡(hf.loops)) t h).add ((¡(hg.loops)) t h)⟩

lemma sub (hf : Tune K f) (hg : Tune K g) : Tune K (fun t => f t - g t) :=
  ⟨hf.cont.sub hg.cont,
    filter_all _ => fun t h => ((¡(hf.loops)) t h).sub ((¡(hg.loops)) t h)⟩

lemma neg (hf : Tune K f) : Tune K (fun t => -f t) :=
  ⟨hf.cont.neg, filter_all _ => fun t h => ((¡(hf.loops)) t h).neg⟩

lemma smul (hf : Tune K f) {c : Hy (Param → ℝ)} (hc : Ev (ContinuousOn c K)) :
    Tune K (fun t => c t • f t) :=
  ⟨hf.cont.smul hc, filter_all _ => fun t h => ((¡(hf.loops)) t h).smul _⟩

lemma prod {u : Hy (Param → Z)} (hf : Tune K f) (hu : Tune K u) :
    Tune K (fun t => (f t, u t)) :=
  ⟨hf.cont.prod hu.cont,
    filter_all _ => fun t h => ((¡(hf.loops)) t h).prod ((¡(hu.loops)) t h)⟩

lemma fst {w : Hy (Param → Y × Z)} (hw : Tune K w) : Tune K (fun t => (w t).1) :=
  ⟨hw.cont.fst, filter_all _ => fun t h => ((¡(hw.loops)) t h).fst⟩

lemma snd {w : Hy (Param → Y × Z)} (hw : Tune K w) : Tune K (fun t => (w t).2) :=
  ⟨hw.cont.snd, filter_all _ => fun t h => ((¡(hw.loops)) t h).snd⟩

section

variable {u : Hy (Param → V 4 → E)} {v : Hy (Param → V 4 → F)}

lemma tracks (hu : Tune K u) (n : ℕ) : Ev (Tracks n K u) := hu.cont.tracks n

lemma echoes (hu : Tune K u) : Ev (∀ t ∈ K, Echo period (u t)) :=
  filter_all _ => fun t h => ((¡(hu.loops)) t h).echo

lemma echo (hu : Tune K u) {t : Hy Param} (ht : Ev (t ∈ K)) : Ev (Echo period (u t)) :=
  filter_all _ => (¡(hu.echoes)) _ ¡ht

lemma of_echoes (hu : SlickOn K u) (he : Ev (∀ t ∈ K, Echo period (u t))) : Tune K u :=
  ⟨hu, he.mono fun h t ht => (loops_field _).mpr (h t ht)⟩

lemma of_tracks [Brief] (hu : ∀ n : ℕ, Ev (Tracks n K u))
    (he : Ev (∀ t ∈ K, Echo period (u t))) (hz : Ev (∀ t ∈ K, u t 0 = 0)) : Tune K u :=
  of_echoes (slickOn_of_tracks hu period_pos he hz) he

lemma pair (hu : Tune K u) (hv : Tune K v) :
    Tune K (fun t x => (u t x, v t x)) :=
  of_echoes (hu.cont.pair hv.cont) (filter_all _ => fun t h x =>
    Prod.ext ((¡(hu.echoes)) t h x) ((¡(hv.echoes)) t h x))

lemma map [FiniteDimensional ℝ E] (hu : Tune K u) {φ : E → F}
    (hp : ContDiff ℝ ∞ φ) (hz : φ 0 = 0) : Tune K (fun t x => φ (u t x)) :=
  of_echoes (hu.cont.mapSmooth φ
    (fun _ => .of_forall (hp.of_le (WithTop.coe_le_coe.mpr le_top))) (.of_forall hz))
    (filter_all _ => fun t h x => congrArg φ ((¡(hu.echoes)) t h x))

lemma mask [FiniteDimensional ℝ E] (hu : Tune K u)
    {χ : Hy (Param → Scalar)} (hc : Tune K χ) :
    Tune K (fun t => χ t • u t) :=
  (hc.pair hu).map (φ := fun p => p.1 • p.2)
    (contDiff_fst.smul contDiff_snd) (smul_zero _)

end

variable {s q : Hy (Param → Tensor)} {B : Hy (Param → BlockField)}

protected lemma gaugeC (hb : Tune K B) (hs : Tune K s) :
    Tune K (fun t => gaugeC (B t) (s t)) :=
  ⟨hb.cont.gaugeC hs.cont, filter_all _ => fun t h =>
    gaugeC_loops ((¡(hb.loops)) t h) ((¡(hs.loops)) t h)⟩

protected lemma gaugeZ (hb : Tune K B) {z : Hy (Param → VField)} (hz : Tune K z) :
    Tune K (fun t => gaugeZ (B t) (z t)) :=
  ⟨hb.cont.gaugeZ hz.cont, filter_all _ => fun t h =>
    gaugeZ_loops ((¡(hb.loops)) t h) ((¡(hz.loops)) t h)⟩

end Tune

/-- Metric validity at each parameter. -/
def Sound (K : Hy (Set Param)) (g : Hy (Param → Tensor)) : Prop :=
  ∀ {t : Hy Param}, Ev (t ∈ K) → Ev (Good (g t))

namespace Tune

variable [Brief] {g h : Hy (Param → Tensor)} {B : Hy (Param → BlockField)}

lemma stable (hg : Tune K g) (hd : Sound K g) : Ev (∀ t ∈ K, Stable (g t)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ht => filter_all _ =>
    stable_loops ¡(period_pos) ¡(hg.echo ht) ¡((hg.slick ht).isCd 0) ¡(hd ht)

protected lemma grav (hg : Tune K g) (hd : Sound K g) :
    Tune K (fun t => grav (g t)) :=
  ⟨hg.cont.grav (hg.stable hd), filter_all _ => fun t ht => grav_loops ((¡(hg.loops)) t ht)⟩

protected lemma whole (hb : Tune K B) (hg : Tune K g) (hd : Sound K g) :
    Tune K (fun t => whole (B t) (g t)) :=
  hg.prod ((hg.grav hd).prod (hb.gaugeC hg))

protected lemma gravLin (hg : Tune K g) (hd : Sound K g) (hh : Tune K h) :
    Tune K (fun t => gravLin (g t) (h t)) :=
  ⟨hg.cont.gravLin hh.cont (hg.stable hd), filter_all _ => fun t ht =>
    gravLin_loops ((¡(hg.loops)) t ht) ((¡(hh.loops)) t ht)⟩

protected lemma divert (hg : Tune K g) (hd : Sound K g) (hh : Tune K h) :
    Tune K (fun t => divert (g t) (h t)) :=
  ⟨hg.cont.divert hh.cont (hg.stable hd), filter_all _ => fun t ht =>
    divert_loops ((¡(hg.loops)) t ht) ((¡(hh.loops)) t ht)⟩

protected lemma beamPack {χ : Hy Scalar}
    (hb : Tune K B) (hg : Tune K g) (hd : Sound K g)
    (hc : Tune K (fun _ => χ)) (hh : Tune K h) :
    Tune K (fun t => beamPack (B t) χ (g t) (h t)) :=
  (hh.mask hc).prod (((hg.gravLin hd (hh.mask hc)).sub ((hg.gravLin hd hh).mask hc)).prod
    (hb.gaugeC (hh.mask hc)))

protected lemma terminate {χ : Hy Scalar} {m : Hy (Param → Pack)}
    (hb : Tune K B) (hm : Tune K m) (hc : Tune K (fun _ => χ)) (hh : Tune K h)
    (hd : Sound K (fun t => (m t).1)) (he : Sound K (fun t => (m t).1 + h t)) :
    Tune K (fun t => terminate (B t) χ (m t) (h t)) :=
  hm.add (hh.prod
    (((((hm.fst.add hh).grav he).sub (hm.fst.grav hd)).mask hc).prod ((hb.gaugeC hh).mask hc)))

protected lemma seam {χ : Hy Scalar} {z : Hy (Param → VField)}
    (hb : Tune K B) (hg : Tune K g) (hd : Sound K g)
    (hc : Tune K (fun _ => χ)) (hh : Tune K h) (hz : Tune K z) :
    Tune K (fun t => seam (B t) χ (h t) (z t)) := by
  have j := hb.gaugeZ hz
  have k := hh.sub j
  refine ((hh.sub (hh.mask hc)).sub ?_).prod ?_
  · refine ((hb.gaugeZ (hz.mask hc)).sub (j.mask hc)).congr ?_
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [(hc.slick ht).isCd 1, (hz.slick ht).isCd 1] with _ c zc
    rw [gaugeZ_mask _ c zc, add_sub_cancel_left]
  · refine ((hg.divert hd (k.mask hc)).sub ((hg.divert hd k).mask hc)).congr ?_
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [(hc.slick ht).isCd 1, (k.slick ht).isCd 1] with _ c kc
    rw [divert_mask _ c kc, add_sub_cancel_left]

end Tune
end

/-! ## Nil paths -/

section

variable [Bench]

/-- The qualitative properties required of the path. -/
structure Drift (z : Hy Circle) (u : Hy (Nil E)) : Prop where
  inc : Ev (Inclined period z u)
  cd (n : ℕ) : Ev (NilCd n u)

omit [Bench] in
lemma NilCd.vari_cd {u : Nil E} {n : ℕ} (hu : NilCd (n+1) u)
    (i : Fin 2) : IsCd n (vari i u) where
  at_zero := by simp only [vari, hu.at_zero, pd_const]
  contDiffAt {x} hx := by
    have h : ContDiffAt ℝ (n+1) (Function.uncurry (fun y t => u t y)) (x, 0) := by
      have h := hu.cd hx
      rw [Nat.cast_add, Nat.cast_one] at h
      exact h.comp (x, (0 : V 2)) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)
    exact (h.fderiv (g := fun _ => 0) contDiffAt_const le_rfl).clm_apply contDiffAt_const

namespace Drift

variable {z : Hy Circle} {u v : Hy (Nil E)}

lemma tilt (hu : Drift z u) : Ev (Tilt period z u) :=
  hu.inc.mono Inclined.tilt

lemma echo (hu : Drift z u) : Ev (Echo period (u 0)) :=
  hu.tilt.mono Tilt.echo

lemma twists (hu : Drift z u) : Ev (Twists period z (fun i => vari i u)) :=
  filter_all _ => (¡(hu.tilt)).twists (¡(hu.cd 1)).diff

lemma twist (hu : Drift z u) : Ev (LoopTwist period z (fun i => vari i u)) :=
  filter_all _ => (loopTwist_field ..).mpr ¡(hu.twists)

section

variable [Brief]

lemma near (hu : Drift z u) (n : ℕ) :
    Ev (∀ᶠ t in 𝓝 0, IsCd n (u t)) :=
  filter_all _ => (¡(hu.cd n)).upgrade_cd ¡(hu.tilt) ¡(period_pos)

lemma near_good {g : Hy (Nil (V 10))} (hg : Drift z g) (hd : Ev (Good (g 0))) :
    Ev (∀ᶠ t in 𝓝 0, Good (g t)) :=
  filter_all _ => (¡(hg.cd 0)).upgrade_good ¡(hg.tilt) ¡(period_pos) ¡hd

lemma fixed (hu : Drift z u) : Slick (u 0) :=
  slick_echo period_pos hu.echo fun n => filter_all _ => (¡(hu.near n)).self_of_nhds

lemma slick (hu : Drift z u) (σ : Pin) : Slick (pin σ u) := by
  cases σ with
  | none => exact hu.fixed
  | some i => exact (slick_twists period_pos hu.twists
      (fun n => filter_all _ => (¡(hu.cd (n+1))).vari_cd)).sheet i

end

lemma add (hu : Drift z u) (hv : Drift z v) : Drift z (fun t => u t + v t) :=
  ⟨filter_all _ => (¡(hu.inc)).add ¡(hv.inc),
    fun n => filter_all _ => (¡(hu.cd n)).add ¡(hv.cd n)⟩

lemma const {f : Hy (V 4 → E)} (hf : Slick f) (he : Ev (Echo period f)) :
    Drift z (fun _ => f) :=
  ⟨filter_all _ => Inclined.const ¡he ¡(hf.at_zero), fun n => (hf.isCd n).mono NilCd.const⟩

lemma pin_add (hu : Drift z u) (hv : Drift z v) (σ : Pin) :
    Ev (pin σ (fun t => u t + v t) = pin σ u + pin σ v) :=
  filter_all _ => Build.pin_add σ ¡(hu.cd 1) ¡(hv.cd 1)

lemma of_joint (hu : Ev (Inclined period z u))
    (h : ∀ {x : Hy (V 4)}, Ev (x ≠ 0) →
      ∃ (b : Budget) (a s : Hy ℝ), Ev (s ≠ 0) ∧ Joint b a s u x) :
    Drift z u := by
  refine ⟨hu, fun n => ?_⟩
  have hcd : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ n (Function.uncurry u) (0,x)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      let ⟨_, _, _, hs, h⟩ := h hx
      h.cd hs n
  exact filter_all _ => ⟨(¡hu).at_zero, (¡hcd) _⟩

end Drift

omit [Bench] in
lemma solo_pin {s : Hy ℝ} {u : Hy (Nil E)} (σ : Pin) (hu : Joint β A s u x) :
    Solo β A s (pin σ u) x := by
  cases σ
  · exact hu.solo
  · exact hu.vari _

/-- A wide bound on a tilted path: variation parameters at
unit scale, spacetime at scale radius. -/
structure Span (β : Budget) (z : Hy Circle) (u : Hy (Nil E)) (A : Hy ℝ) : Prop where
  inc : Ev (Inclined period z u)
  joint {x : Hy (V 4)} : Ev (x ≠ 0) → Joint β A (rad x) u x

namespace Span

variable {z : Hy Circle} {u v : Hy (Nil E)}

lemma drift (hu : Span β z u A) : Drift z u :=
  .of_joint hu.inc fun hx => ⟨_, _, _, rad_ne hx, hu.joint hx⟩

lemma wide [Brief] (hu : Span β z u A) (σ : Pin) : Wide β (pin σ u) A :=
  Cost.of_solo (hu.drift.slick σ).at_zero fun hx => solo_pin _ (hu.joint hx)

lemma fixed [Brief] (hu : Span β z u A) : Wide β (u 0) A :=
  hu.wide none

lemma trans (hu : Span β z u A) (h : A ≲[β] C) : Span β z u C :=
  ⟨hu.inc, fun hx => (hu.joint hx).mono h⟩

lemma mono {γ : Budget} (hu : Span β z u A) (h : β ≤ γ) : Span γ z u A :=
  ⟨hu.inc, fun hx => (hu.joint hx).mono_budget h⟩

lemma const {f : Hy (V 4 → E)} (hf : Wide β f A) (he : Ev (Echo period f)) :
    Span β z (fun _ => f) A :=
  ⟨(Drift.const hf.slick he).inc, fun hx => hf.joint hx⟩

lemma add (hu : Span β z u A) (hv : Span β z v A) :
    Span β z (fun t => u t + v t) A :=
  ⟨(hu.drift.add hv.drift).inc, fun hx => (hu.joint hx).add (hv.joint hx)⟩

lemma scale (hu : Span β z u A) (c : Hy ℝ) :
    Span β z (fun t => c • u t) (c*A) :=
  ⟨hu.inc.mono fun h => h.const_smul _, fun hx => (hu.joint hx).const_smul (.refl _)⟩

end Span
end

/-! ## Cap band -/

lemma wide_std {f : Hy (V 4 → E)} (hf : Std 2 f) (hs : Slick f) : Wide mac f 1 :=
  Cost.wide fun n =>
    ⟨_, (hs n).mono (fun h => cd_valid.self h), (hf.map (cd n).norm).level_bound⟩

lemma wide_css {f : Hy (V 4 → E)} (hf : Std 2 f)
    (he : Ev (IsCSS f)) (hs : Ev (IsCd ∞ f)) : Wide mac f 1 :=
  wide_std hf fun _ => filter_all _ =>
    ((¡he).loops 1).echo.cd_mem Nat.one_pos ((¡hs).of_le (WithTop.coe_le_coe.mpr le_top))

lemma Cost.to_subp [Zoom] [Early] {Y : Type} [AddCommGroup Y] [Module ℝ Y] [CdScale Y]
    {f : Hy Y} {v : Test Y} (h : Cost mac v f A) : Cost subp v f A :=
  h.mono mac_subp

lemma Cost.to_poly [Zoom] {Y : Type} [AddCommGroup Y] [Module ℝ Y] [CdScale Y]
    {f : Hy Y} {v : Test Y} (h : Cost subp v f A) : Cost poly v f A :=
  h.mono subp_poly

section

variable [Bench]

/-- Non-varying macro coefficients. -/
structure Standing (f : Hy (V 4 → E)) : Prop where
  wide : Wide mac f 1
  echo : Ev (Echo period f)

lemma Standing.tune {f : Hy (V 4 → E)} (h : Standing f) {K : Hy (Set Param)} :
    Tune K (fun _ => f) :=
  .const h.wide.slick (h.echo.mono fun h => (loops_field _).mpr h)

lemma Standing.inc {f : Hy (V 4 → E)} (h : Standing f) {z : Hy Circle} :
    Ev (Inclined period z (fun _ => f)) :=
  filter_all _ => Inclined.const ¡(h.echo) ¡(h.wide.at_zero)

def upper : Hy ℝ := cap + (cap0-cap)/8

def lower : Hy ℝ := cap - budget⁻¹

def Curtain.pick (a b c : ℝ) : Curtain :=
  if h : a < b ∧ c < a then (Curtain.exists_banded h.1 h.2).choose else ⟨0,0,0,0⟩

/-- Choice of masks used throughout. -/
def veil : Hy Curtain := Curtain.pick cap upper lower

variable [Brief]

lemma band_order : Ev (lower < cap ∧ cap < upper ∧ upper < protect ∧ protect < cap0) := by
  filter_upwards [caps, budget_one] with _ h k
  have : 0 < budget⁻¹ := inv_pos.mpr (one_pos.trans_le k)
  unfold lower upper protect
  refine ⟨sub_lt_self _ this, ?_, ?_, ?_⟩ <;> linarith only [h.2.1]

lemma banded : Ev (veil.Banded cap upper lower) := by
  filter_upwards [band_order] with _ h
  unfold veil Curtain.pick
  rw [dite_eq_left (And.intro h.2.1 h.1)]
  exact (Curtain.exists_banded h.2.1 h.1).choose_spec

lemma veil_std : Std 2 veil := by
  unfold veil lower upper
  ustd [cap_std, cap0_std, budget_std]

private lemma latch (f : Curtain → Scalar)
    (hs : Ev (Curtain.Smooth (f veil))) : Standing (f veil) :=
  ⟨wide_css (veil_std.map f) (hs.mono fun h => h.css) (hs.mono fun h => h.cd),
    hs.mono fun h => (h.css.loops _).echo⟩

lemma cmd_ok : Standing veil.cmd := latch Curtain.cmd (banded.mono fun h => h.cmd)
lemma low_ok : Standing veil.low := latch Curtain.low (banded.mono fun h => h.low)
lemma lip_ok : Standing veil.lip := latch Curtain.lip (banded.mono fun h => h.lip)
lemma tail_ok : Standing veil.tail := latch Curtain.tail (banded.mono fun h => h.tail)

lemma Tune.forcing {K : Hy (Set Param)} {B : Hy (Param → BlockField)}
    {g f : Hy (Param → Tensor)} {z : Hy (Param → VField)}
    (hb : Tune K B) (hg : Tune K g) (hd : Sound K g) (hf : Tune K f) (hz : Tune K z) :
    Tune K (fun t => forcing (B t) veil (f t) (z t)) :=
  hb.seam hg hd cmd_ok.tune (hf.mask low_ok.tune) (hz.mask lip_ok.tune)

end

/-! ## Compactly inside a smooth domain -/

open Set

section

variable {U : Set E} {w : Hy E}

/-- Inside some macro-standard compact subset. -/
def Inside (U : Set E) (w : Hy E) : Prop :=
  ∃ K : Hy (Set E), Std 2 K ∧ Ev (IsCompact K ∧ K ⊆ U ∧ w ∈ K)

namespace Inside

lemma unit [FiniteDimensional ℝ E] (h : ‖w‖ ≲[mac] 1) : Inside univ w :=
  let ⟨_, hs, h⟩ := mac.bound_one.mp h
  ⟨_, hs.map (Metric.closedBall 0), h.mono fun h =>
    ⟨isCompact_closedBall .., subset_univ _, mem_closedBall_zero_iff.mpr ((le_abs_self _).trans h)⟩⟩

omit [NormedSpace ℝ E] in
lemma mem (h : Inside U w) : Ev (w ∈ U) :=
  let ⟨_, _, h⟩ := h
  h.mono fun h => h.2.1 h.2.2

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma pair {V : Set F} {z : Hy F} (h : Inside U w) (g : Inside V z) :
    Inside (U ×ˢ V) (w,z) :=
  let ⟨_, hs, h⟩ := h
  let ⟨_, gs, g⟩ := g
  ⟨_, hs.map₂ gs Set.prod, filter_all _ =>
    ⟨(¡h).1.prod (¡g).1, prod_mono (¡h).2.1 (¡g).2.1, (¡h).2.2, (¡g).2.2⟩⟩

lemma all {φ : E → F} (h : Inside U w) (hp : ∀ y ∈ U, ContDiffAt ℝ ∞ φ y) :
    AllJetAt mac 1 φ w :=
  let ⟨_, hs, h⟩ := h
  Spaces.jet_on_compact le_rfl hs h.left (.const _)
    (h.mono fun h y hy => hp y (h.2.1 hy)) h.right.right

variable [FiniteDimensional ℝ E]

lemma enlarge (ho : IsOpen U) {K : Hy (Set E)} (hs : Std 2 K)
    (h : Ev (IsCompact K ∧ K ⊆ U)) :
    ∃ L : Hy (Set E), Std 2 L ∧ Ev (IsCompact L ∧ L ⊆ U) ∧
      ∀ {y z : Hy E}, Ev (y ∈ K) → ‖z - y‖ ≺[mac] 1 → Ev (z ∈ L) := by
  obtain ⟨δ, hd, hl⟩ := (hs.map (fun S δ => 0 < δ ∧ Metric.cthickening δ S ⊆ U)).ev_exists.mp
    (h.mono fun h => h.1.exists_cthickening_subset_open ho h.2)
  refine ⟨_, hd.map₂ hs Metric.cthickening,
    filter_all _ => ⟨(¡h).1.cthickening, (¡hl).2⟩, ?_⟩
  intro y z hy hz
  filter_upwards [Budget.strict_level_iff.mp hz δ hd hl.left, hy] with _ hz hy
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ hy (by
    simpa [dist_eq_norm] using hz.le)

lemma near (h : Inside U w) (ho : IsOpen U) {z : Hy E}
    (hz : ‖z - w‖ ≺[mac] 1) : Inside U z :=
  let ⟨_, hs, h⟩ := h
  let ⟨_, ht, h', g⟩ := enlarge ho hs (h.left.and h.right.left)
  ⟨_, ht, h'.left.and (h'.right.and (g h.right.right hz))⟩

end Inside

lemma joint_puncture {s : Hy ℝ} {u : Hy (Nil E)} (hx : Ev (x ≠ 0))
    (hu : Joint β A s u x) : Joint β A s (fun t => puncture (u t)) x :=
  hu.congr (hx.mono fun hx =>
    (continuous_snd.continuousAt.eventually (eventually_ne_nhds hx)).mono fun _ => puncture_eq _)

lemma Cost.smooth {φ : E → F} {u : Hy (V 4 → E)} (hu : Wide mac u 1)
    (hi : ∀ {x : Hy (V 4)}, Ev (x ≠ 0) → Inside U (u x))
    (hp : ∀ y ∈ U, ContDiffAt ℝ ∞ φ y) :
    Wide mac (puncture (φ ∘ u)) 1 :=
  of_solo (.of_forall (puncture_at_zero _)) fun hx =>
    (joint_puncture hx ((hu.joint hx).then_left ((hi hx).all hp))).solo

lemma Cost.smooth_all [FiniteDimensional ℝ E] {φ : E → F} {u : Hy (V 4 → E)}
    (hu : Wide mac u 1) (hp : ∀ y, ContDiffAt ℝ ∞ φ y) :
    Wide mac (puncture (φ ∘ u)) 1 :=
  hu.smooth (fun hx => .unit (hu.val hx)) fun y _ => hp y

end

/-! ## Macro metric control -/

open SmoothBranching.EAlg

def cone : Set (V 10) := {y | Sliced (mat y)}

lemma cone_open : IsOpen cone := open_good

/-- A wide metric with a compact range inside the sliced cone (at
macro scales). -/
structure Firm (g : Hy Tensor) : Prop where
  wide : Wide mac g 1
  range : ∃ K : Hy (Set (V 10)), Std 2 K ∧ Ev (IsCompact K ∧ K ⊆ cone ∧ ∀ x, x ≠ 0 → g x ∈ K)

namespace Firm

variable {g : Hy Tensor}

lemma of_fair (h : Fair g) (hw : Wide mac g 1) : Firm g := by
  obtain ⟨_, hs, h⟩ := h.range
  refine ⟨hw, _, hs.map (ten '' ·), ?_⟩
  filter_upwards [h] with _ h
  refine ⟨h.1.image ten.continuous, ?_, fun _ hx => ⟨_, h.2.2 _ hx, ten_mat _⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  have h := h.2.1 y hy
  show Sliced (mat (ten y))
  rw [mat_ten_of_isSymm h.1.1]
  exact h

lemma inside (h : Firm g) (hx : Ev (x ≠ 0)) : Inside cone (g x) :=
  let ⟨_, hs, h⟩ := h.range
  ⟨_, hs, filter_all _ => ⟨(¡h).1, (¡h).2.1, (¡h).2.2 _ ¡hx⟩⟩

lemma good (h : Firm g) : Ev (Good g) :=
  let ⟨_, _, h⟩ := h.range
  h.mono fun h x hx => h.2.1 (h.2.2 x hx)

lemma fair (h : Firm g) : Fair g := by
  obtain ⟨_, hs, h'⟩ := h.range
  refine ⟨(h.wide.map mat).bounds, _, hs.map (mat '' ·), ?_⟩
  filter_upwards [h'] with _ h
  refine ⟨h.1.image mat.continuous, ?_, fun x hx => ⟨_, h.2.2 _ hx, rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact h.2.1 hy

lemma metric [Zoom] [Early] (h : Firm g) : Spaces.GoodMetric (met g) :=
  ⟨fun n => (h.fair.norm n).mono mac_subp, h.fair.range⟩

lemma plus_poly [Zoom] [Depth] [Early] [Slow] [Deep] {v : Hy Tensor}
    (h : Firm g) (hv : Wide poly v r) : Firm (g + v) := by
  obtain ⟨_, hs, hk⟩ := h.range
  obtain ⟨_, ht, hl, hn⟩ := Inside.enlarge cone_open hs (hk.left.and hk.right.left)
  refine ⟨h.wide.add (hv.trade (fun s hs => by tempo [hs])), _, ht,
    hl.left.and (hl.right.and ?_)⟩
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    hn (filter_all _ => (¡hk).2.2 x ¡hx) ?_
  simp only [Pi.add_apply, add_sub_cancel_left]
  tempo [hv.val hx]

end Firm

/-! ## From the sweep -/

section

variable [Zoom] [Depth] [Bench] {d : Hy Kit}

lemma firm (h : Post d) : Firm d.g :=
  .of_fair h.fair (Cost.wide h.g_bound)

lemma g_ok (h : Post d) : Standing d.g :=
  ⟨(firm h).wide, h.echo⟩

lemma panel_ok (h : Post d) : Standing (panelField d) :=
  ⟨Cost.wide h.panel_bound, h.block_good.left⟩

variable {a : Hy Lot} (h : Sweep a)

include h

lemma sound_base : Sound a.K (fun t => (a.d t).g) :=
  fun ht => (h.spot ht).good

variable [Brief]

omit h [Zoom] [Depth] in
private lemma tune {u : Hy (Param → V 4 → E)}
    (hu : ∀ n, Ev (Tracks n a.K u))
    (hs : ∀ {t : Hy Param}, Ev (t ∈ a.K) → Standing (u t)) :
    Tune a.K u :=
  .of_tracks hu
    (ev_forall.mpr fun _ => ev_imp.mpr fun ht => (hs ht).echo)
    (ev_forall.mpr fun _ => ev_imp.mpr fun ht => (hs ht).wide.at_zero)

lemma tune_base : Tune a.K (fun t => (a.d t).g) :=
  tune (fun n => (h.steady n).mono fun h => h.g) (fun ht => g_ok (h.spot ht).toPost)

lemma tune_panel : Tune a.K (fun t => panelField (a.d t)) :=
  tune h.blocks (fun ht => panel_ok (h.spot ht).toPost)

end

/-! ## Jets -/

open SmoothBranching.Render.Gravity SmoothBranching.WJ

section

variable {u : Hy (Nil E)}

lemma joint_rj1 (hx : Ev (x ≠ 0)) (hu : Joint β A (rad x) u x) :
    Joint β A (rad x) (fun t => rj1 (u t)) x := by
  change Joint _ _ _ (fun t y => (u t y, fun i => rpd i (u t) y)) _
  exact hu.prodMk (Joint.pi (joint_rpd hx hu))

lemma joint_rj2 (hx : Ev (x ≠ 0)) (hu : Joint β A (rad x) u x) :
    Joint β A (rad x) (fun t => rj2 (u t)) x := by
  change Joint _ _ _ (fun t y =>
    (rj1 (u t) y, fun i j => rad y ^ 2 • pd i (pd j (u t)) y)) _
  refine (joint_rj1 hx hu).prodMk (Joint.pi fun i => Joint.pi fun j => ?_)
  simp only [pow_two, mul_smul]
  have hz := rad_ne hx
  exact ((joint_rad hx (.refl _)).smul (joint_rpd hx (hu.pd hz j) i)).mono (by ugrow [])

end

namespace Cost

variable {u : Hy (V 4 → E)}

lemma jet1 (hu : Wide β u A) : Wide β (rj1 u) A :=
  of_solo (filter_all _ => (rj1_isCd (¡(hu.slick.isCd 1)) (l := 0) (by decide)).at_zero)
    fun hx => (joint_rj1 hx (hu.joint hx)).solo

lemma jet2 (hu : Wide β u A) : Wide β (rj2 u) A :=
  of_solo (filter_all _ => (rj2_isCd (¡(hu.slick.isCd 2)) (l := 0) (by decide)).at_zero)
    fun hx => (joint_rj2 hx (hu.joint hx)).solo

lemma snd_map {u : Hy (V 4 → E × F)} (hu : Wide β u A) : Wide β (fun x => (u x).2) A :=
  hu.map (.snd ..)

end Cost

def cone1 : Set (Jet1 (V 10)) := cone ×ˢ univ

def cone2 : Set (Jet2 (V 10)) := cone1 ×ˢ univ

lemma open1 : IsOpen cone1 := cone_open.prod isOpen_univ

lemma open2 : IsOpen cone2 := open1.prod isOpen_univ

namespace Firm

variable {g : Hy Tensor}

lemma inside1 (h : Firm g) (hx : Ev (x ≠ 0)) : Inside cone1 (rj1 g x) :=
  (h.inside hx).pair (.unit (h.wide.jet1.snd_map.val hx))

lemma inside2 (h : Firm g) (hx : Ev (x ≠ 0)) : Inside cone2 (rj2 g x) :=
  (h.inside1 hx).pair (.unit (h.wide.jet2.snd_map.val hx))

end Firm

lemma ein_smooth : ∀ y ∈ cone2, ContDiffAt ℝ ∞ (ein 0) y :=
  fun _ h => ein_cd contDiffAt_const contDiffAt_id h.1.1.1.det_ne

lemma chr_smooth : ∀ y ∈ cone1, ContDiffAt ℝ ∞ chr y :=
  fun _ h => chr_cd contDiffAt_id h.1.1.det_ne

protected lemma Firm.grav {g : Hy Tensor} (h : Firm g) : Wide mac (grav g) 1 := by
  unfold grav
  exact h.wide.jet2.smooth (fun hx => h.inside2 hx) ein_smooth

protected lemma Firm.connection {g : Hy Tensor} (h : Firm g) : Wide mac (connection g) 1 :=
  h.wide.jet1.smooth (fun hx => h.inside1 hx) chr_smooth

lemma dir_wide : Wide mac (dir (n := 4)) 1 :=
  wide_css (.const _)
    (.of_forall fun _ ha => funext (dir_smul ha))
    (.of_forall ⟨dir_zero, fun hx => contDiffAt_dir hx⟩)

/-! ## Macro multipliers

`Pass u v` means `v` can be obtained from `u` by pointwise multiplication
by a linear-map-valued field with all-order macro bounds. This works
well both for Wide and for many Spaces costs. Typical input `u` is
a radius jet; coefficients at this stage will depend only on the
macro background and band cutoffs.
-/

def Pass (u : Hy (V 4 → E)) (v : Hy (V 4 → F)) : Prop :=
  ∃ L : Hy (V 4 → E →L[ℝ] F), Wide mac L 1 ∧ Ev ((fun x => L x (u x)) = v)

section

variable {u : Hy (V 4 → E)} {v : Hy (V 4 → F)}

lemma Pass.congr (h : Pass u v) {w : Hy (V 4 → F)} (e : Ev (v = w)) : Pass u w :=
  let ⟨_, p, q⟩ := h
  ⟨_, p, filter_all _ => (¡q).trans ¡e⟩

lemma Pass.smooth [FiniteDimensional ℝ E] {w : Hy (V 4 → G)} (hw : Wide mac w 1)
    {U : Set G} (hi : ∀ {x : Hy (V 4)}, Ev (x ≠ 0) → Inside U (w x))
    (φ : G → E → F) (hl : ∀ y, IsLinearMap ℝ (φ y))
    (hs : ∀ y ∈ U, ContDiffAt ℝ ∞ (Function.uncurry φ) (y, 0)) :
    Pass u (puncture (fun x => φ (w x) (u x))) := by
  let L y := (hl y).mk' _ |>.toContinuousLinearMap
  have el : L = fun y => fderiv ℝ (φ y) 0 :=
    funext fun y => (L y).hasFDerivAt.fderiv.symm

  have hc : ∀ y ∈ U, ContDiffAt ℝ ∞ L y := by
    rw [el]
    exact fun y hy => (hs y hy).fderiv (g := fun _ => 0) contDiffAt_const (by simp)
  refine ⟨_, hw.smooth hi hc, .of_forall ?_⟩
  intro
  funext x
  dsimp only
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero, puncture_at_zero]; rfl
  rw [puncture_eq _ hx, puncture_eq _ hx]
  rfl

lemma Pass.total [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {w : Hy (V 4 → G)} (hw : Wide mac w 1)
    (φ : G → E → F) (hl : ∀ y, IsLinearMap ℝ (φ y))
    (hs : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry φ) (y, 0)) :
    Pass u (puncture (fun x => φ (w x) (u x))) :=
  .smooth hw (fun hx => .unit (hw.val hx)) φ hl fun y _ => hs y

lemma Cost.pass (hu : Wide β u A) (hb : mac ≤ β) (h : Pass u v) : Wide β v A := by
  obtain ⟨_, hw, he⟩ := h
  refine Cost.congr ?_ he
  exact ((hw.mono hb).bilinear hu (.id ..)).trans (by simp only [one_mul]; exact .refl _)

end

section

variable {B : Hy BlockField} {g h : Hy Tensor} {z : Hy VField}

lemma passZ (hb : Wide mac B 1) : Pass (rj1 z) (gaugeZ B z) := by
  unfold gaugeZ
  exact .total (dir_wide.pair hb) (fun p => zJet p.1 p.2) (fun _ => zJet_linear ..)
    (fun _ => zJet_cd contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd)

lemma passC (hb : Wide mac B 1) : Pass (rj1 h) (gaugeC B h) := by
  unfold gaugeC
  exact .total hb.jet1 cJet cJet_linear
    (fun _ => cJet_cd contDiffAt_fst contDiffAt_snd)

lemma passD (hg : Firm g) : Pass (rj1 h) (divert g h) := by
  unfold divert
  exact .smooth (dir_wide.pair hg.wide.jet1)
    (fun hx => (Inside.unit (dir_wide.val hx)).pair (hg.inside1 hx))
    (fun p => dJet p.1 p.2) (fun _ => dJet_linear ..)
    (fun _ h => dJet_cd contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd h.2.1.1.det_ne)

end

section

variable {B : Hy BlockField} {χ : Hy Scalar}

/-- Pointwise bilinear multiplication by any wide-unit coefficient. -/
lemma Pass.bilinear {w : Hy (V 4 → G)} (hw : Wide mac w 1) {u : Hy (V 4 → E)}
    (L : G →L[ℝ] E →L[ℝ] F) : Pass u (fun x => L (w x) (u x)) :=
  ⟨_, hw.map L, .of_forall rfl⟩

lemma Pass.mask (hc : Wide mac χ 1) {u : Hy (V 4 → E)} : Pass u (χ • u) :=
  .bilinear hc (.lsmul ..)

lemma Pass.act {m n : ℕ} {w : Hy (V 4 → Mat m n)} (hw : Wide mac w 1)
    {u : Hy (V 4 → V n)} : Pass u (action w u) :=
  .bilinear hw mulVecB

lemma dWide (hc : Wide mac χ 1) : Wide mac (dCoef χ) 1 :=
  have h : Wide mac (∑ i, fun x => rpd i χ x • q i) 1 :=
    .sum fun i _ => (hc.deriv i).map (.toSpanSingleton ℝ _)
  h.congr (.of_forall (funext fun _ => Finset.sum_apply ..))

lemma zWide (hb : Wide mac B 1) (hc : Wide mac χ 1) : Wide mac (zCoef B χ) 1 :=
  (((hb.snd_map.map (.fst ..)).map symmMat).bilinear
    ((dWide hc).map transposeL) matrixMulB).neg.trans (by ugrow [])

end

/-! ## Passing to the commutator -/

def asBilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {φ : E → F → G}
    (h : IsBilinearMap ℝ φ) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp h.toLinearMap).toContinuousLinearMap

lemma Pass.bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {φ : E → F → G}
    (h : IsBilinearMap ℝ φ) {u : Hy (V 4 → E)} (hu : Wide mac u 1) {v : Hy (V 4 → F)} :
    Pass v (fun x => φ (u x) (v x)) :=
  Pass.bilinear (u := v) hu (asBilinear h)

lemma Pass.cross {χ : Hy Scalar} (hc : Wide mac χ 1) [FiniteDimensional ℝ E]
    {u : Hy (V 4 → Jet1 E)} :
    Pass u (fun x => cross (rj2 χ x) (u x)) :=
  .bilin cross_bilinear hc.jet2

lemma Pass.einDer {g : Hy Tensor} (hg : Firm g) {u : Hy (V 4 → Jet2 (V 10))} :
    Pass u (puncture (fun x => fderiv ℝ (ein 0) (rj2 g x) (u x))) := by
  refine .smooth hg.wide.jet2 (fun hx => hg.inside2 hx)
    (fun w v => fderiv ℝ (ein 0) w v) (fun w => (fderiv ℝ (ein 0) w).isLinear) ?_
  intro y hy
  have hf := (ein_smooth y hy).fderiv_right (m := ∞) (by simp)
  exact (hf.comp (y, 0) contDiffAt_fst).clm_apply contDiffAt_snd

/-! ## The wide seam -/

section

variable {B : Hy BlockField} {χ : Hy Scalar} {h : Hy Tensor} {z : Hy VField}

lemma Cost.wide_seam (hh : Wide β h A) (hz : Wide β z A) (he : mac ≤ β)
    (hb : Wide mac B 1) (hc : Wide mac χ 1) :
    Wide β (seam B χ h z) A :=
  ((hh.sub (hh.mask (hc.mono he))).sub (hz.pass he (.act (zWide hb hc)))).product
    ((hh.sub (hz.jet1.pass he (passZ hb))).pass he (.act (dWide hc)))

lemma Firm.whole_wide (hg : Firm h) (hb : Wide mac B 1) : Wide mac (whole B h) 1 :=
  hg.wide.product (hg.grav.product (hg.wide.jet1.pass le_rfl (passC hb)))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build
