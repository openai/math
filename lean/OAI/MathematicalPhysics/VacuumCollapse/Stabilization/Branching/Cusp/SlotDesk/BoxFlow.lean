module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.GaugeRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.BoxFlow

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Mixed differences and ordinary differential equations

Proves the cusp engine `FieldBoxAPI` and `SolveBoxAPI` for Hc4 and V.F3.
Including mixed slot/time estimates (time on a closed slab). Uses
moving-site bounds (`GaugeRead`) and smooth composition in dimension
up to the *sum* of cube and time dimensions. Correction:
* `Awning` packages ODE hypotheses providing a *second* order
  error estimate on correcting an approximate trajectory vertexwise.
  Produced via `shelter` (uniform local ODE constants read off
  a compact of good lenses) and `moored` (uniform radius).
* For the cube estimates we use ordinary Gronwall plus a fill
  construction for parameter faces (`along`, then `linear` for linear
  motion, `rescue` for correction). Higher timing regularity by `boost`.
* For casting, no filling needed: smooth window operator on paths.
  Nearness and stability need just a locally Lipschitz bound. Then
  parameter cube bounds on the paths give the mixed differences
  at each time (`waveBox`).
-/

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Ultra.Extensions Stabilization
open SmoothBranching SmoothBranching.Cusp

open Stabilization.Branching.Frame SmoothBranching.Frame Set Filter SmoothBranching.Weyl Stabilization.Branching.WJ SmoothBranching.WJ Stabilization.Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

section
open SmoothBranching.Extensions

open Stabilization.Branching.Ultra SmoothBranching.Ultra SmoothBranching.Gauge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Scan (k : ℕ) (T : Set ℝ) : Gauge (ℝ → E) := ofNorm.cube k T

variable {k : ℕ} {T : Set ℝ}

/-- Time-cube bootstrap (closed endpoints OK). -/
theorem up (hT : Span T) {x y : ℝ → E}
    (hx : ∀ t ∈ T, HasDerivWithinAt x (y t) T t)
    {r} (h : Scan 0 T x r) (h' : Scan k T y r) :
    Scan (k+1) T x r := by
  refine ⟨h.1, fun b d z ha hz => ?_⟩
  rcases b.axes.eq_empty_or_nonempty with e|⟨i, hi⟩
  · exact h.2 b (by simp [Box.dim, e]) z ha hz
  have dim : (b.erase i).dim ≤ k := by
    change (b.axes.erase i).card ≤ k
    rw [Finset.card_erase_of_mem hi]
    change b.axes.card ≤ k+1 at d; omega
  refine (ha.cdif_le_via_deriv hz hT.convex
    (fun t ht => (hx t ht).differentiableWithinAt)
    (M := r*(b.erase i).step (b.erase i).axes) hi ?_).trans_eq (by rw [Box.step_erase_axes hi]; ring)
  intro w hw hw'
  let L := ContinuousLinearMap.smulRightL ℝ ℝ E (.id ℝ ℝ)
  have eq : cdif (b.erase i).axes (fderivWithin ℝ x T w) =
      L (cdif (b.erase i).axes (y w)) := by
    rw [map_cdif]
    apply cdif_congr
    intro _ j
    exact ((hx w (hw' j)).hasFDerivWithinAt.fderivWithin (hT.uniqueDiffOn w (hw' j)))
  rw [eq, show L _ = ContinuousLinearMap.toSpanSingleton ℝ _ from rfl,
    ContinuousLinearMap.norm_toSpanSingleton]
  exact h'.2 _ dim w hw hw'

theorem dh {B : Box} {f : Face} (hf : f.In B.axes)
    {x y : Cu (ℝ → E)} (h : B.At (∀ t ∈ T, HasDerivWithinAt x (y t) T t))
    (t) (ht : t ∈ T) :
    HasDerivWithinAt (cdif f.axes (f.pull x)) (cdif f.axes (f.pull y) t) T t := by
  rw [show cdif f.axes (f.pull x) = fun t => _ from funext (cdif_apply _ _), cdif_apply]
  apply hasDerivWithinAt_cdif
  intro _ _
  exact hf.pull h t ht

variable {b : Budget} {B : Hy Box} {c : Hy ℝ}

abbrev Plain (b : Budget) (k : ℕ) (T : Set ℝ) (x : Hy (ℝ → E)) (c : Hy ℝ) :=
  x ≲g[b, Scan k T] c

abbrev Clock (b : Budget) (B : Hy Box) (k : ℕ) (T : Set ℝ) (x : HC (ℝ → E)) (c : Hy ℝ) :=
  x ≲g[b, (Scan k T).box B] c

theorem sv : EvValid (Scan (E := E) k T) := .of_forall (ofNorm_valid.cube ..)

theorem rise (hT : Span T) {x y : Hy (ℝ → E)}
    (h : Ev (∀ t ∈ T, HasDerivWithinAt x (y t) T t))
    (hx : Plain b 0 T x c) (hy : Plain b k T y c) :
    Plain b (k+1) T x c := by
  have u := (sv.prod_iff sv (z := (x, y))).mpr ⟨hx, hy⟩
  exact u.map (h.mono fun h _ g => up hT h g.1 g.2)

theorem tick (hT : Span T) {x y : HC (ℝ → E)}
    (h : Ev (B.At (∀ t ∈ T, HasDerivWithinAt x (y t) T t)))
    (hx : Clock b B 0 T x c) (hy : Clock b B k T y c) :
    Clock b B (k+1) T x c := by
  apply sv.box_cdif_iff.mpr
  intro f hf
  exact rise hT ((hf.and h).mono fun p => dh p.1 p.2)
    (hx.face_cdif sv hf) (hy.face_cdif sv hf)

abbrev chip (T : Set ℝ) (L : ℝ) := (1+L⁻¹)*Real.exp (L*Metric.diam T)

theorem stabilityHere (ht : IsCompact T) {s t} (hs : s ∈ T) (hm : t ∈ T)
    {L : ℝ} (hL : 0 < L) {x v : ℝ → E} {r}
    (hx : ∀ u ∈ uIcc s t, HasDerivWithinAt x (v u) (uIcc s t) u)
    (hv : ∀ u ∈ uIcc s t, ‖v u‖ ≤ L * ‖x u‖ + r)
    (h : ‖x s‖ ≤ r) :
    ‖x t‖ ≤ chip T L * r := by
  have hr := (norm_nonneg _).trans h
  refine (norm_le_gronwall hx h hv).trans ?_
  unfold chip
  rw [gronwallBound, ite_eq_right hL.ne', div_eq_mul_inv, ← Real.dist_eq]
  calc
    _ ≤ r * Real.exp (L*dist t s) + r * L⁻¹ * Real.exp (L*dist t s) := by
      gcongr; linarith
    _ = (1+L⁻¹)*Real.exp (L*dist t s)*r := by ring
    _ ≤ _ := by
      gcongr
      exact Metric.dist_le_diam_of_mem ht.isBounded hm hs

/-- Ordinary continuous dependence estimate. -/
theorem stability (hT : Span T) (ht : IsCompact T)
    {s} (hs : s ∈ T) {L : ℝ} (hL : 0 < L) {x v err : ℝ → E}
    (hx : ∀ t ∈ T, HasDerivWithinAt x (v t) T t)
    (hv : ∀ t ∈ T, ‖v t‖ ≤ L * ‖x t‖ + ‖err t‖)
    {r} (h : ‖x s‖ ≤ r) (he : Scan 0 T err r) :
    Scan 0 T x ((1+L⁻¹)*Real.exp (L*Metric.diam T)*r) := by
  have hr := he.1
  refine cube_zero_iff.mpr ⟨by positivity, fun t hm => ?_⟩
  have sub : uIcc s t ⊆ T := hT.convex.ordConnected.uIcc_subset hs hm
  exact stabilityHere ht hs hm hL (fun u hu => (hx u (sub hu)).mono sub)
    (fun u hu => (hv u (sub hu)).trans (by gcongr; exact cube_apply he (sub hu))) h

theorem nv : EvValid (E := E) ofNorm := .of_forall ofNorm_valid

theorem baseLocal : Local 0 b.ok :=
  local_zero_iff.mpr fun _ _ h => b.down (h.mono fun e => by rw [e])

theorem stable (hT : Span T) (ht : IsCompact T)
    {s : Hy ℝ} (hs : Ev (s ∈ T)) {L : ℝ} (hL : 0 < L)
    {x v err : Hy (ℝ → E)}
    (hx : Ev (∀ t ∈ T, HasDerivWithinAt x (v t) T t))
    (hv : Ev (∀ t ∈ T, ‖v t‖ ≤ L * ‖x t‖ + ‖err t‖))
    (h : x s ≲g[b, ofNorm] c) (he : Plain b 0 T err c) :
    Plain b 0 T x c := by
  obtain ⟨r, hr, bd⟩ := (nv.prod_iff sv (z := (x s, err))).mpr ⟨h, he⟩
  let C := (1+L⁻¹)*Real.exp (L*Metric.diam T)
  refine ⟨C*r, ?_, ?_⟩
  · filter_upwards [hs, hx, hv, hr] with _ hs hx hv hr using stability hT ht hs hL hx hv hr.1 hr.2
  · simpa only [one_mul] using (b.bound_one.mpr (b.const C)).mul bd

def All (B : Hy Box) (D : Hy E → Prop) (x : HC E) :=
  ∀ w : Hy (Finset ℕ), Ev (w ⊆ B.axes) → D (vertex w x)

/-- Box estimate for IVP. `field` can act on paths; we require a
pointwise Lipschitz estimate around the solution at each vertex,
and box estimates on any face evaluated on a controlled box of paths.
An auxiliary additive disk of paths can localize these hypotheses.

Proof: the last mixed difference solves the differential inequality
because the last vertex can be compared with the filled one.
This includes zero-dimensional faces (filled vertex is zero).
-/
theorem along (hT : Span T) (ht : IsCompact T) (hd : Std 0 B.dim)
    {D : Hy (ℝ → E) → Prop} (hD : AddDisk 0 D)
    {x : HC (ℝ → E)} (hx : All B D x)
    {s : Hy ℝ} (hs : Ev (s ∈ T))
    (init : x s ≲g[b, ofNorm.box B] c)
    {field : HC ((ℝ → E) → ℝ → E)}
    (law : Ev (B.At (∀ t ∈ T, HasDerivWithinAt x (field x t) T t)))
    (lip : ∀ w : Hy (Finset ℕ), Ev (w ⊆ B.axes) →
      ∀ y : Hy (ℝ → E), D y → ∃ L : ℝ, 0 < L ∧ Ev (∀ t ∈ T,
        ‖vertex w (field x) t - vertex w field y t‖ ≤ L * ‖vertex w x t - y t‖))
    (test : ∀ f : Hy Face, Ev (f.In B.axes) →
      ∀ y : HC (ℝ → E), All (f.box B) D y →
        Clock b (f.box B) 0 T y c →
        Clock b (f.box B) 0 T (f.pull field y) c) :
    Clock b B 0 T x c := by
  have h := (sv (E:=E) (T:=T) (k:=0)).boxFaceLevels (R := b.Bound) baseLocal B c
  refine sv.box_faces_iff.mpr (Faces.induct h.loc hd ?_)
  intro f hf ih
  have ds := hd.subset_card hf.axes
  have hin := (ih.restrict (h.trunc _) hf).fills (h.subset hf.axes) ds
  let y : HC (ℝ → E) := cfill f.axes (f.pull x)
  have hd' : All (f.box B) D y :=
    hin.addDisk ds hD (fun w _ => hx (f.map w) (hf.mono fun p => p.map _))
  obtain ⟨L, hL, hl⟩ := lip (f.map f.axes) (hf.mono fun p => p.map _)
    (vertex f.axes y) (hd' f.axes .subset_fin_rfl)
  have he := (test f hf y hd' (sv.box_faces_iff.mpr hin.faces)).cdif sv .subset_fin_rfl
  refine stable hT ht hs hL ((hf.and law).mono fun p => dh p.1 p.2) ?_ ?_ he
  · filter_upwards [hl, hin.cdif, hin.agree] with _ hl e a
    intro t ht
    have p : ExceptTop f.axes (f.pull (field x) = f.pull field y) :=
      fun _ j => congrArg (f.pull field) (a j)
    have u := congrFun p.cdif_sub t
    simp only [Pi.sub_apply] at u
    rw [e]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (u ▸ hl _ ht) _)
  · exact (init.face_cdif nv hf).congr (.of_forall (cdif_apply f.axes (f.pull x) s).symm)

/-! ### Correction on a slab -/

structure Awning (v : ℝ × E → E) (q : ℝ → E) (T : Set ℝ) (L R : ℝ) where
  acc : ℝ × E → E
  pos : 0 < L
  rad : 0 < R
  smooth (t) (ht : t ∈ T) (z) (hz : ‖z - q t‖ ≤ R) :
    ContDiffAt ℝ 1 v (t, z)
  lip (t) (ht : t ∈ T) (z w) (hz : ‖z - q t‖ ≤ R) (hw : ‖w - q t‖ ≤ R) :
    ‖v (t, z) - v (t, w)‖ ≤ L * ‖z-w‖ ∧ ‖acc (t, z) - acc (t, w)‖ ≤ L * ‖z-w‖
  along (t) (ht : t ∈ T) (x : ℝ → E) (e) (hz : ‖x t - q t‖ ≤ R)
      (d : HasDerivAt x (v (t, x t) + e) t) :
    ∃ a, HasDerivAt (fun r => v (r, x r)) a t ∧ ‖a - acc (t, x t)‖ ≤ L * ‖e‖

def mend (s : ℝ) (v : ℝ × E → E) (q : ℝ → E) := (odeC v).flow s (q s)

namespace Awning

variable [FiniteDimensional ℝ E]
    {v : ℝ × E → E} {q err : ℝ → E} {L R s r : ℝ} (a : Awning v q T L R)
    (hT : Span T) (ht : IsCompact T) (hs : s ∈ T)
    (hq : ∀ t ∈ T, HasDerivAt q (v (t, q t) + err t) t)
    (he : Scan 1 T err r) (hr : chip T L * r < R)

local notation "x" => mend s v q

include a hT ht hs hq he hr

theorem life : ∀ t ∈ T, t ∈ (odeC v).life s (q s) ∧
    ‖x t - q t‖ ≤ chip T L * r := by
  let I := T ∩ (odeC v).life s (q s)
  have g := odeC_good v
  have hd t (hi : t ∈ I) := (g.hasDerivAt hi.2).sub (hq t hi.1)
  have here : (s, q s) ∈ (odeC v).domain := a.smooth s hs _ (by simpa using a.rad.le)
  have si : s ∈ I := ⟨hs, g.lives_refl here⟩
  have co : IsPreconnected I :=
    (hT.convex.inter (g.isPreconnected_life _ _).convex).isPreconnected
  let p t := ‖x t - q t‖ ≤ R
  have step t (hi : t ∈ I) (h : ∀ u ∈ uIcc s t, p u) :
      ‖x t - q t‖ ≤ chip T L * r := by
    have sub := co.ordConnected.uIcc_subset si hi
    refine stabilityHere ht hs hi.1 a.pos
      (fun u hu => (hd _ (sub hu)).hasDerivWithinAt) ?_ (by simpa [Evolution.flow_self] using he.1)
    intro u hu
    rw [sub_add_eq_sub_sub]
    exact (norm_sub_le ..).trans (add_le_add
      (a.lip _ (sub hu).1 _ _ (h _ hu) (by simpa using a.rad.le)).1
      (cube_apply he (sub hu).1))
  have pr : ∀ t ∈ I, p t := by
    apply Evolution.bootstrap co si p (by simpa [p, mend, Evolution.flow_self] using a.rad.le)
    · intro t hi h
      exact (hd _ hi).continuousAt.norm.continuousWithinAt.eventually
        (ge_mem_nhds ((step _ hi h).trans_lt hr))
    · intro t hi h
      exact le_of_tendsto_of_frequently ((hd _ hi).continuousAt.norm.continuousWithinAt)
        (h.mono fun _ h => h _ right_mem_uIcc)
  have hk : IsCompact ((fun z : ℝ × E => (z.1, q z.1 + z.2)) '' (T ×ˢ Metric.closedBall 0 R)) :=
    (ht.prod (isCompact_closedBall ..)).image_of_continuousOn
      (fun _ hz => (continuousAt_fst.prodMk (((hq _ hz.1).continuousAt.comp
        continuousAt_fst).add continuousAt_snd)).continuousWithinAt)
  have big : T ⊆ I := by
    refine subset_inter subset_rfl
      (g.subset_life_of_isCompact_graph hT.convex.isPreconnected hs here hk ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact a.smooth _ hz.1 _ (by simpa using hz.2)
    · intro t ht' hi
      exact ⟨(t, x t - q t), ⟨ht', by simpa [p] using pr _ ⟨ht', hi⟩⟩, by simp [mend]⟩
  exact fun _ h => ⟨(big h).2, step _ (big h)
    (fun _ u => pr _ (co.ordConnected.uIcc_subset si (big h) u))⟩

def price (T : Set ℝ) (L : ℝ) := chip T L + (L*chip T L + L) + 1

theorem gap : Scan 2 T (x - q) (price T L * r) := by
  have h := a.life hT ht hs hq he hr
  have dx t m := (odeC_good v).hasDerivAt (h t m).1
  have rh t m := (h t m).2.trans hr.le
  have ru t : ‖q t - q t‖ ≤ R := by simpa using a.rad.le
  have L0 := a.pos
  have r0 := he.1
  have C0 : 0 < chip T L := by unfold chip; positivity
  let w t := v (t, x t) - v (t, q t)
  let r' := L*(chip T L*r) + L*r
  have hd t (m : t ∈ T) : HasDerivAt w (deriv w t) t ∧ ‖deriv w t‖ ≤ r' := by
    obtain ⟨_, dy, hy⟩ := a.along _ m _ _ (ru _) (hq t m)
    obtain ⟨_, dz, hz⟩ := a.along _ m _ 0 (rh t m) (by rw [add_zero]; exact dx t m)
    simp only [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hz
    rw [hz] at dz
    have u := dz.sub dy
    change HasDerivAt w _ t at u
    rw [u.deriv]
    exact ⟨dz.sub dy, (norm_sub_le_norm_sub_add_norm_sub _ (a.acc (t, q t)) _).trans
      (add_le_add ((a.lip _ m _ _ (rh t m) (ru _)).2.trans
        (mul_le_mul_of_nonneg_left (h _ m).2 L0.le))
        (by rw [norm_sub_rev]; exact hy.trans (mul_le_mul_of_nonneg_left (cube_apply he m) L0.le)))⟩
  have rr : 0 ≤ r' := by unfold r'; positivity
  have hw : Scan 1 T w r' :=
    up hT (fun t m => (hd t m).1.hasDerivWithinAt)
      (cube_zero_iff.mpr ⟨rr, fun t m => (a.lip _ m _ _ (rh t m) (ru _)).1.trans
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h t m).2 L0.le) (by positivity))⟩)
      (cube_zero_iff.mpr ⟨rr, fun t m => (hd t m).2⟩)
  rw [show price T L * r = chip T L * r + (r' + r) by unfold r' price; ring]
  refine up hT (y := w - err) (fun t m => ?_)
    (cube_zero_iff.mpr ⟨by positivity, fun t m =>
      (h t m).2.trans (le_add_of_nonneg_right (by positivity))⟩)
    ((ofNorm_valid.cube ..).mono ((ofNorm_valid.cube ..).sub hw he)
      (le_add_of_nonneg_left (by positivity)))
  have u := (dx t m).sub (hq t m)
  rw [sub_add_eq_sub_sub] at u
  exact u.hasDerivWithinAt

end Awning

/-! ### Box linear flow -/

variable {θ : Turf} {f : Hy Face} {i : HC (Input θ)}

theorem df (hf : Ev (f.In B.axes)) {n : ℕ} (hd : Ev (B.dim ≤ n)) :
    Ev ((f.box B).dim ≤ n) :=
  (hf.and hd).mono fun h => (Finset.card_le_card h.1.axes).trans h.2

theorem lp (hf : Ev (f.In B.axes)) (h : Load b B T k i c) :
    Load b (f.box B) T k (f.pull i) c :=
  ⟨h.r.box_restrict nv hf,
    h.s.box_restrict (.of_forall Ground.Iso_valid) hf,
    h.u.box_restrict (.of_forall Ground.Iso_valid) hf⟩

theorem fp (hf : Ev (f.In B.axes)) (h : Focused B T i) :
    Focused (f.box B) T (f.pull i) := by
  obtain ⟨K, hk, ha, h⟩ := h
  exact ⟨K, hk, ha, (hf.and h).mono fun x _ _ => x.1.pull x.2⟩

theorem set (h : Load b B T k i c) {n : ℕ} {q : HC (ℝ → Slots θ)}
    (hq : Clock b B n T q c) :
    Sized b B T k n (i.setQ q) c := ⟨⟨h.r, h.s, h.u⟩, hq⟩

/-- A time-cube estimate bootstrapped from the differential equation. -/
theorem boost (hT : Span T)
    {x y : HC (ℝ → E)}
    (h : Ev (B.At (∀ t ∈ T, HasDerivWithinAt x (y t) T t)))
    (hx : Clock b B 0 T x c)
    (step : ∀ n ≤ k, Clock b B n T x c → Clock b B n T y c) :
    Clock b B (k+1) T x c := by
  suffices ∀ n ≤ k+1, Clock b B n T x c from this _ le_rfl
  intro n hn
  induction n with
  | zero => exact hx
  | succ n ih => exact tick hT h hx (step _ (by omega) (ih (by omega)))

theorem slack (hθ : θ.Valid) : depth θ + 2 ≤ focus θ := by
  have h := Pencil.room6 hθ
  unfold depth buffer at h
  unfold focus depth
  omega

section
variable [Engine]

theorem propel [FieldBoxAPI] (hθ : θ.Valid) (hd : Ev (B.dim ≤ θ.B)) (hT : Span T)
    (hf : Focused B T i)
    (hi : Ev (B.At (i.Class (buffer θ) T)))
    (hb : Sized b B T (k + buffer θ) 0 i 1)
    (hl : Ev (B.At (i.Law T))) :
    Clock b B (k+1) T i.q 1 :=
  boost (y := i.field) hT (hl.mono fun h _ v t ht => (h v t ht).hasDerivWithinAt) hb.q
    (fun n hn h => FieldBoxAPI.field hθ hd hT hf hi ⟨hb.toLoad.of_le (by omega), h⟩)

theorem linear [LocatorAPI] [FieldBoxAPI] (hθ : θ.Valid)
    (hd : Ev (B.dim ≤ θ.B)) (hT : Span T) (ht : IsCompact T)
    {v : HC (Input θ)} (hf : Focused B T i)
    (hi : Ev (B.At (i.Class (buffer θ) T)))
    (hb : Sized b B T (k + buffer θ) k i 1)
    (hv : Ev (B.At (v.Class (buffer θ) T)))
    (hc : Load b B T (k + buffer θ) v c)
    (hl : Ev (B.At (i.DLaw v T)))
    {s : Hy ℝ} (hs : Ev (s ∈ T))
    (hw : v.q s ≲g[b, ofNorm.box B] c) :
    Clock b B (k + 1) T v.q c := by
  refine boost (y := i.dfield v) hT (hl.mono fun h _ w t ht => (h w t ht).hasDerivWithinAt) ?_
    (fun n hn h => FieldBoxAPI.dfield hθ hd hT hf hi
      (hb.of_le (by omega) hn) hv ⟨hc.of_le (by omega), h⟩)
  refine along hT ht ((Std.const _).of_le hd)
    (D := fun _ => True) ⟨local_zero_iff.mpr (by intros; trivial), trivial, by intros; trivial⟩
    (fun _ _ => trivial) hs hw (field := fun y => i.dfield (v.setQ y))
    (hl.mono fun h _ w t ht => (h w t ht).hasDerivWithinAt) ?_ ?_
  · intro w hw y _
    obtain ⟨K, hk, ha, h⟩ := hf
    have le : depth θ + 1 ≤ focus θ := by have h := slack hθ; omega
    obtain ⟨L, hbd⟩ := hk.exists_bound_of_continuousOn (f := fun a => deck (a.low le))
      (fun _ ha' => ((cd_deck hθ (fine_low (ha _ ha') le)).slotComp
        (cd_low le) rfl).continuousAt.continuousWithinAt)
    refine ⟨max L 1, by positivity, ?_⟩
    filter_upwards [h, hw] with _ h hw
    intro t ht
    change ‖(vertex w i).dfield ((vertex w v).setQ _) t - (vertex w i).dfield ((vertex w v).setQ y) t‖ ≤ _
    rw [dfield_setQ, dfield_setQ, add_sub_add_right_eq_sub, ← map_sub]
    exact ContinuousLinearMap.le_of_opNorm_le _ ((hbd _ (h.vertex hw _ ht)).trans (le_max_left ..)) _
  · intro f hf' y _ hy
    have h := hb.of_le (show 0 + buffer θ ≤ _ by omega) (Nat.zero_le _)
    exact FieldBoxAPI.dfield hθ (df hf' hd) hT (fp hf' hf)
      ((hf'.and hi).mono fun x _ _ => x.1.pull x.2)
      ⟨lp hf' h.toLoad, h.q.box_restrict sv hf'⟩
      ((hf'.and hv).mono fun x _ _ => setQ_class (x.1.pull x.2) _)
      (set ((lp hf' hc).of_le (by omega)) hy)

end

/-! ### Producing the local uniform hypotheses -/

variable {n : ℕ} {j : Input θ}
local notation "P" => ℝ × Slots θ

def glance (j : Input θ) (n : ℕ) (x : P) :=
  (j.setQ (fun _ => x.2)).lens n x.1

def stride (a : Lens θ (n+1)) : (P) →L[ℝ] Lens θ n :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk'
    (fun v => (0, v.2, a.g.step (v.2.frame.pt v.1))) (by
      change IsLinearMap ℝ (fun v : P => ((0 : Rates), v.2, a.g.step (tx v.1 ((Slot.lin_X 0).mk' _ v.2.1))))
      constructor
      · intro v w
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        rw [tx_add]
        simp [Jar.step, add_smul, Finset.sum_add_distrib]
      · intro c v
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
        rw [smul_eq_mul, tx_smul]
        simp [Jar.step, mul_smul, Finset.smul_sum]))

theorem cd_stride {a : Lens θ (n+1)} : ContDiffAt ℝ ∞ stride a := by
  apply cd_of_apply
  exact contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk
    (Jar.cd_step contDiffAt_fst.snd.snd (Slot.cd_pt contDiffAt_snd.snd.fst contDiffAt_snd.fst)))

theorem cd_glance (hj : j.Class (1+n) T) {x : P} (h : x.1 ∈ T) :
    ContDiffAt ℝ 1 (glance j n) x := by
  have d := Jar.cd ((setQ_class hj (fun _ => x.2)).tip h)
  have g : ContDiffAt ℝ (1:ℕ) (fun x : P => x.2.frame.pt x.1) x :=
    Slot.cd_pt contDiffAt_snd.fst contDiffAt_fst
  exact contDiffAt_const.prodMk (contDiffAt_snd.prodMk (d.slotComp g rfl))

theorem hd_glance (hj : j.Class (1+n) T) {x : P} (h : x.1 ∈ T) :
    HasFDerivAt (glance j n) (stride (glance j (n+1) x)) x := by
  have d := ((cd_glance hj h).differentiableAt one_ne_zero).hasFDerivAt
  suffices stride (glance j (n+1) x) = fderiv ℝ (glance j n) x by rw [this]; exact d
  apply ContinuousLinearMap.ext
  intro v
  let f (t : ℝ) := x + t • v
  have e : f 0 = x := by simp [f]
  have u : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  refine HasDerivAt.unique ?_ ((show HasFDerivAt (glance j n) _ (f 0) by rwa [e]).comp_hasDerivAt _ u)
  have p := u.slotFst.tx (lin_hasDerivAt (Slot.lin_X 0) u.slotSnd.slotFst)
  have q := Jar.hdr ((setQ_class (hj.of_le (show n+1 ≤ _ by omega)) (fun _ => x.2)).tip h) p (by rw [e]; rfl)
  exact (hasDerivAt_const _ j.r).prodMk (u.slotSnd.prodMk q)

def push (g : Lens θ n → E) (a : Lens θ (n+1)) :=
  (fderiv ℝ g (a.low (Nat.le_succ _))).comp (stride a)

def Supple (g : Lens θ n → E) :=
  ∀ ⦃a : Lens θ n⦄, a.Fine → ContDiffAt ℝ ∞ g a

theorem Supple.psh {g : Lens θ n → E} (h : Supple g) : Supple (push g) := by
  intro a ha
  have hg := (h (fine_low ha (Nat.le_succ _))).fderiv_right (m := ∞) (by simp)
  exact (hg.slotComp (cd_low (Nat.le_succ _)) rfl).clm_comp cd_stride

/-- A fixed (C^1) bound whenever the scanned lens is in a fixed compact. -/
theorem Supple.capped (hn : n+1 ≤ focus θ)
    {K : Set (Lens θ (focus θ))} (hk : IsCompact K) (ha : ∀ a ∈ K, a.Fine)
    {g : Lens θ n → E} (hg : Supple g) :
    ∃ L : ℝ, ∀ j : Input θ, j.Class (buffer θ) T → ∀ x : P, x.1 ∈ T →
      glance j (focus θ) x ∈ K →
      ContDiffAt ℝ 1 (g ∘ glance j n) x ∧
      fderiv ℝ (g ∘ glance j n) x = push g (glance j (n+1) x) ∧
      ‖fderiv ℝ (g ∘ glance j n) x‖ ≤ L := by
  obtain ⟨L, hL⟩ := hk.exists_bound_of_continuousOn (f := fun a => push g (a.low hn))
    (fun _ hm => ((hg.psh (fine_low (ha _ hm) hn)).slotComp
      (cd_low hn) rfl).continuousAt.continuousWithinAt)
  refine ⟨L, fun j hj x ht hx => ?_⟩
  have hy : (glance j n x).Fine := fine_low (ha _ hx) ((Nat.le_succ _).trans hn)
  have hm := hj.of_le (show 1+n ≤ buffer θ by unfold buffer; unfold focus at hn; omega)
  have d := ((hg hy).differentiableAt (by simp)).hasFDerivAt.comp x (hd_glance (x:=x) hm ht)
  have e : fderiv ℝ (g ∘ glance j n) x = push g (glance j (n+1) x) := d.fderiv
  rw [e]
  have u := hL _ hx
  change ‖push g ((glance j (focus θ) x).low hn)‖ ≤ L at u
  rw [show (glance j (focus θ) x).low hn = glance j (n+1) x from rfl] at u
  exact ⟨((hg hy).of_le (by simp)).comp x (cd_glance (x:=x) hm ht), rfl, u⟩

theorem ball_lip {v : ℝ × E → F} {t : ℝ} {C R : ℝ} {x y z : E}
    (h : ∀ w, ‖w - z‖ ≤ R → DifferentiableAt ℝ v (t, w) ∧ ‖fderiv ℝ v (t, w)‖ ≤ C)
    (hx : ‖x-z‖ ≤ R) (hy : ‖y-z‖ ≤ R) :
    ‖v (t, x) - v (t, y)‖ ≤ C * ‖x-y‖ := by
  let S := {t} ×ˢ Metric.closedBall z R
  have j : ∀ w ∈ S, DifferentiableAt ℝ v w ∧ ‖fderiv ℝ v w‖ ≤ C := by
    rintro ⟨_, _⟩ ⟨rfl, hz⟩
    exact h _ (by simpa [dist_eq_norm] using hz)
  have i : Convex ℝ S := (convex_singleton _).prod (convex_closedBall ..)
  simpa [Prod.norm_def] using i.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (j w hw).1) (fun w hw => (j w hw).2)
    (show (t, y) ∈ S by simp [S, dist_eq_norm, hy])
    (show (t, x) ∈ S by simp [S, dist_eq_norm, hx])

def Harbor (T : Set ℝ) (j : Input θ) (K : Set (Lens θ (focus θ))) (R : ℝ) :=
  ∀ t ∈ T, ∀ z, ‖z - j.q t‖ ≤ R → glance j (focus θ) (t, z) ∈ K

section
variable [Engine]

def rhs (j : Input θ) := cook ∘ glance j (depth θ)
def accel (a : Lens θ (depth θ + 1)) :=
  push cook a (1, cook (a.low (Nat.le_succ _)))

variable [LocatorAPI]

theorem field (j : Input θ) (f : ℝ → Slots θ) (t : ℝ) :
    (j.setQ f).field t = rhs j (t, f t) := by
  rw [LocatorAPI.field]
  rfl

theorem shelter (hθ : θ.Valid)
    {K : Set (Lens θ (focus θ))} (hk : IsCompact K) (ha : ∀ a ∈ K, a.Fine) :
    ∃ L : ℝ, 0 < L ∧ ∀ j : Input θ, j.Class (buffer θ) T →
      ∀ R : ℝ, 0 < R → Harbor T j K R →
      Nonempty (Awning (rhs j) j.q T L R) := by
  have c : Supple (cook (θ := θ)) := fun _ => LocatorAPI.smooth hθ
  have p : Supple (accel (θ := θ)) :=
    fun _ h => (c.psh h).clm_apply (contDiffAt_const.prodMk
      ((c (fine_low h (Nat.le_succ _))).slotComp (cd_low (Nat.le_succ _)) rfl))
  obtain ⟨B, hB⟩ := c.capped (T := T) ((Nat.le_succ _).trans (slack hθ)) hk ha
  obtain ⟨C, hC⟩ := p.capped (T := T) (slack hθ) hk ha
  let L := max B (max C 1)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, hL, fun j hj R hR hd => ?_⟩
  have a t (h : t ∈ T) z k := hB j hj (t, z) h (hd t h z k)
  have b t (h : t ∈ T) z k := hC j hj (t, z) h (hd t h z k)
  have bl : B ≤ L := le_max_left ..
  have cl : C ≤ L := le_max_of_le_right (le_max_left ..)
  refine ⟨⟨accel ∘ glance j _, hL, hR, fun t h z k => (a t h z k).1, ?_, ?_⟩⟩
  · intro t h x y hx hy
    exact ⟨ball_lip (fun z k => ⟨(a t h z k).1.differentiableAt one_ne_zero,
      (a t h z k).2.2.trans bl⟩) hx hy, ball_lip (fun z k =>
      ⟨(b t h z k).1.differentiableAt one_ne_zero, (b t h z k).2.2.trans cl⟩) hx hy⟩
  · intro t h x e k d
    obtain ⟨cd, jac, bd⟩ := a t h _ k
    have u := (cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk d)
    refine ⟨_, u, ?_⟩
    let y := rhs j (t, x t)
    change ‖_ - push cook _ (1, y)‖ ≤ _
    rw [← jac, ← map_sub, show ((1:ℝ), y+e)-(1, y) = (0, e) by apply Prod.ext <;> simp]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (bd.trans bl) _).trans_eq (by simp [Prod.norm_def])

variable {K : Set (Lens θ (focus θ))} {s L R : ℝ}

def editQ (s : ℝ) (j : Input θ) := mend s (rhs j) j.q

theorem repair (hT : Span T) (ht : IsCompact T) (hs : s ∈ T)
    (ha : ∀ a ∈ K, a.Fine)
    (hj : Raw T j) (hd : Harbor T j K R)
    (a : Awning (rhs j) j.q T L R)
    {r} (he : Scan 1 T j.err r) (hr : chip T L * r < R) :
    Corrects T s j (editQ s j) ∧ Scan 2 T (editQ s j - j.q) (Awning.price T L * r) := by
  have dq t (m : t ∈ T) : HasDerivAt j.q (rhs j (t, j.q t) + j.err t) t := by
    rw [Input.err, ← field]
    change HasDerivAt _ (j.field t + _) t
    rw [add_sub_cancel]
    exact ((hj.qclass _ m).differentiableAt (by simp)).hasDerivAt
  have g := odeC_good (rhs j)
  have h := a.life hT ht hs dq he hr
  let i := j.setQ (editQ s j)
  have hf t (m : t ∈ T) : (i.view t).Fine := by
    rw [← Input.view_lens (n := focus θ)]
    exact ha _ (hd t m _ ((h t m).2.trans hr.le))
  have u : i.Fine T := ⟨(hf s hs).bright, fun t m => (hf t m).ok, fun t m => (hf t m).good⟩
  refine ⟨⟨⟨⟨u, setQ_class hj.reg _⟩, fun t m => ?_, fun t m => ?_⟩, Evolution.flow_self ..⟩,
    a.gap hT ht hs dq he hr⟩
  · rw [field]
    exact g.hasDerivAt (h t m).1
  · refine boot (k := 1) (g := fun t => rhs j (t, i.q t)) (g.isOpen_life _ _)
      (fun _ h => g.hasDerivAt h) ?_ t (h t m).1
    intro n hn hi t ht
    have cv : ContDiffAt ℝ 1 (rhs j) (t, i.q t) := g.maps (g.sol_flow _ _) ht
    exact (cv.of_le (by exact_mod_cast hn)).slotComp (contDiffAt_id.prodMk (hi _ ht)) rfl

end

/-! ### Correcting a cube -/

abbrev Faint (T : Set ℝ) (x : Hy (ℝ → E)) := x ≺₀g[Scan 0 T] 1

theorem tiny {x : Hy ℝ} (h : x ≺₀ 1) {R : ℝ} (hr : 0 < R) : Ev (x < R) :=
  (h (half_pos hr)).mono fun h => (le_abs_self _).trans_lt
    (h.trans_lt (by simpa using half_lt_self hr))

theorem faint_disk : AddDisk 0 (Faint (E := E) T) := sv.addDisk baseLocal 1

omit [NormedSpace ℝ E] in
theorem faint_of {x : Hy (ℝ → E)} (h : Plain Budget.base k T x c) (hc : c ≺₀ 1) :
    Faint T x := by
  obtain ⟨r, hr, bd⟩ := h
  exact ⟨r, hr.mono fun h => cube_of_le h (Nat.zero_le k),
    Budget.little_base.mpr ((Budget.bound_base.mp bd).trans_little hc)⟩

omit [NormedSpace ℝ E] in
theorem faint {x : Hy (ℝ → E)} (h : Faint T x) {R : ℝ} (hr : 0 < R) :
    Ev (∀ t ∈ T, ‖x t‖ ≤ R) := by
  obtain ⟨r, hm, bd⟩ := h
  exact (hm.and (tiny (Budget.little_base.mp bd) hr)).mono fun p t ht =>
    le_trans (cube_apply p.1 ht) p.2.le

theorem fixed (ht : IsCompact T) {x : ℝ → E} (h : ContinuousOn x T) :
    Clock b B 0 T x 1 := by
  obtain ⟨C, hC⟩ := ht.exists_bound_of_continuousOn h
  apply GBound.const_box _ sv
  exact ⟨max C 1, .of_forall (cube_zero_iff.mpr ⟨by positivity,
    fun t m => (hC t m).trans (le_max_left ..)⟩), b.bound_one.mpr (b.const _)⟩

theorem evAt {p : HC Prop}
    (h : ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) → Ev (vertex v p)) :
    Ev (B.At p) := by
  simp only [Box.At, onCube_iff]
  exact ev_forall.mpr fun v => ev_imp.mpr (h v)

variable {K : Set (Lens θ (focus θ))}

structure Snug (T : Set ℝ) (K : Set (Lens θ (focus θ))) (j : Input θ) (x : Hy (Input θ)) : Prop where
  tiny : Faint T (x.q - j.q)
  port : ∃ R : ℝ, 0 < R ∧ Ev (Harbor T x K R)

theorem focusOf (hk : IsCompact K) (ha : ∀ a ∈ K, a.Fine)
    (h : All B (Snug T K j) i)
    {y : HC (ℝ → Slots θ)} (hy : All B (Faint T) y) :
    Focused B T (i.setQ (y+j.q)) := by
  refine ⟨K, hk, ha, evAt ?_⟩
  intro w hw
  obtain ⟨u, R, hR, hr⟩ := h w hw
  filter_upwards [hr, faint (sv.sub (hy w hw) u) hR] with _ hr hs
  intro t ht
  refine hr t ht ((vertex w y + j.q) t) ?_
  rw [Pi.add_apply, ← sub_sub_eq_add_sub]
  exact hs t ht

section
variable [Engine] [LocatorAPI]

theorem portSafe (hθ : θ.Valid)
    (hk : IsCompact K) (ha : ∀ a ∈ K, a.Fine)
    {x : Hy (Input θ)} (hx : Ev (Raw T x)) (hu : Snug T K j x) :
    ∃ L R : ℝ, 0 < L ∧ 0 < R ∧ Ev (Harbor T x K R ∧ Nonempty (Awning (rhs x) x.q T L R)) := by
  obtain ⟨R, hR, hr⟩ := hu.port
  obtain ⟨L, hL, h⟩ := shelter (T := T) hθ hk ha
  exact ⟨L, R, hL, hR, (hx.and hr).mono fun p => ⟨p.2, h _ p.1.reg R hR p.2⟩⟩

theorem safeVertex (hθ : θ.Valid) (hT : Span T) (ht : IsCompact T)
    (hk : IsCompact K) (ha : ∀ a ∈ K, a.Fine)
    {x : Hy (Input θ)} (hx : Ev (Raw T x)) (hu : Snug T K j x)
    {s : ℝ} (hs : s ∈ T) (hc : c ≺₀ 1) (he : Plain Budget.base 1 T x.err c) :
    Ev (Corrects T s x (editQ s x)) ∧ Plain Budget.base 2 T (editQ s x - x.q) c := by
  obtain ⟨L, R, hL, hR, h⟩ := portSafe hθ hk ha hx hu
  obtain ⟨r, hr, hd⟩ := he
  have b := Budget.bound_base.mp hd
  have both : Ev (Corrects T s x (editQ s x) ∧
      Scan 2 T (editQ s x - x.q) (Awning.price T L * r)) := by
    filter_upwards [hx, h, hr, tiny ((b.const_mul (chip T L)).trans_little hc) hR] with _ hx h hr hm
    exact repair hT ht hs ha hx h.1 h.2.some hr hm
  exact ⟨both.mono And.left, _, both.mono And.right, Budget.bound_base.mpr (b.const_mul _)⟩

def normal (j i : Input θ) (y : ℝ → Slots θ) :=
  (i.setQ (y+j.q)).field - j.field

theorem corner (hθ : θ.Valid)
    (hk : IsCompact K) (ha : ∀ a ∈ K, a.Fine)
    {x : Hy (Input θ)} (hx : Ev (Raw T x)) (hu : Snug T K j x)
    {y z : Hy (ℝ → Slots θ)} (hy : Faint T y) (hz : Faint T z) :
    ∃ L : ℝ, 0 < L ∧ Ev (∀ t ∈ T,
      ‖normal j x y t - normal j x z t‖ ≤ L * ‖y t - z t‖) := by
  obtain ⟨L, R, hL, hR, h⟩ := portSafe hθ hk ha hx hu
  refine ⟨L, hL, ?_⟩
  filter_upwards [h, faint (sv.sub hy hu.tiny) hR, faint (sv.sub hz hu.tiny) hR] with _ h u v
  intro t ht
  simp only [normal, Pi.sub_apply, sub_sub_sub_cancel_right, field, Pi.add_apply]
  simpa only [add_sub_add_right_eq_sub] using (h.2.some.lip _ ht (y t + j.q t) (z t + j.q t)
    (by rw [← sub_sub_eq_add_sub]; exact u _ ht)
    (by rw [← sub_sub_eq_add_sub]; exact v _ ht)).1

variable [FieldBoxAPI]

theorem rescue (hθ : θ.Valid) (hd : Ev (B.dim ≤ θ.B)) (hT : Span T) (ht : IsCompact T)
    (hk : IsCompact K) (ha : ∀ a ∈ K, a.Fine)
    (hj : j.Motion T)
    (hi : Ev (B.At (Raw T i))) (hu : All B (Snug T K j) i)
    {s : ℝ} (hs : s ∈ T)
    (hb : Load Budget.base B T (k + buffer θ) i 1)
    (hw : i.q s ≲g[ofNorm.box B] 1)
    (hc : c ≺₀ 1)
    (he : ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) →
      Plain Budget.base 1 T (vertex v i).err c) :
    ∃ q : HC (ℝ → Slots θ), Ev (B.At (Corrects T s i q)) ∧
      Clock Budget.base B (k+1) T q 1 ∧
      ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) →
        Plain Budget.base 2 T (vertex v q - (vertex v i).q) c := by
  have vr (w : Hy (Finset ℕ)) (m : Ev (w ⊆ B.axes)) : Ev (Raw T (vertex w i)) :=
    (hi.and m).mono fun h => h.1.vertex h.2
  have vp (w : Hy (Finset ℕ)) m := safeVertex (x := vertex w i) hθ hT ht hk ha (vr w m) (hu w m) hs hc (he w m)
  let p : HC (ℝ → Slots θ) := editQ s i
  let x : HC (ℝ → Slots θ) := p - j.q
  have hx : All B (Faint T) x := by
    intro w m
    exact (sv.add (faint_of (vp w m).2 hc) (hu w m).tiny).congr (.of_forall (sub_add_sub_cancel ..))
  have co : Ev (B.At (Corrects T s i (x+j.q))) := by
    simp only [x, sub_add_cancel]
    exact evAt fun w m => (vp w m).1
  have ct : ContinuousOn j.q T :=
    fun _ m => (hj.law _ m).continuousAt.continuousWithinAt
  have cf : ContinuousOn j.field T := fun _ m =>
    (Input.cd_field hθ hj.toFine (hj.reg.of_le (by have := Pencil.room6 hθ; omega))
      hj.qclass m).continuousAt.continuousWithinAt
  refine ⟨x+j.q, co, ?_, ?_⟩
  · refine propel (i := i.setQ (x+j.q)) hθ hd hT (focusOf hk ha hu hx)
      (hi.mono fun h _ w => setQ_class (h w).reg _)
      (set hb ((sv.box _).add ?_ (fixed ht ct)))
      (co.mono fun h _ w => (h w).motion.law)
    refine along hT ht ((Std.const _).of_le hd) faint_disk hx (.of_forall hs)
      ?_ (field := normal j i) ?_ ?_ ?_
    · have e : (x+j.q) s ≲g[ofNorm.box B] 1 :=
        hw.box_congr (co.mono fun h _ w => (h w).init.symm)
      have d : j.q s ≲g[ofNorm] 1 :=
        ⟨_, .of_forall le_rfl, Budget.base.bound_one.mpr (Budget.base.const _)⟩
      exact ((nv.box _).sub e (d.const_box nv _)).box_congr
        (.of_forall (fun _ => add_sub_cancel_right ..))
    · filter_upwards [co] with _ h
      intro _ w t m
      have g := ((h w).motion.law _ m).sub (hj.law _ m)
      change HasDerivAt ((x + j.q)-j.q) _ t at g
      rw [add_sub_cancel_right] at g
      exact g.hasDerivWithinAt
    · exact fun w m _ => corner (x := vertex w i) hθ hk ha (vr w m) (hu w m) (hx w m)
    · intro f hf y hy byy
      have u : All (f.box B) (Snug T K j) (f.pull i) :=
        fun w _ => hu (f.map w) (hf.mono fun x => x.map _)
      have size := set ((lp hf hb).of_le (show 0 + buffer θ ≤ _ by omega))
        ((sv.box _).add byy (fixed ht ct))
      have cl : Ev ((f.box B).At (((f.pull i).setQ (y+j.q)).Class (buffer θ) T)) :=
        (hf.and hi).mono fun x _ _ => setQ_class (x.1.pull x.2).reg _
      exact (sv.box _).sub
        (FieldBoxAPI.field hθ (df hf hd) hT (focusOf hk ha u hy) cl size)
        (fixed ht cf)
  · simp only [x, sub_add_cancel]
    exact fun w m => (vp w m).2

end

/-! ### Nearness and stability of casting -/

open scoped unitInterval
open Casting

omit [NormedSpace ℝ E] in
theorem pathNorm {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {x : Hy C(I, E)}
    (h : ∀ u : Hy I, R ‖x u‖ c) : R ‖x‖ c := by
  obtain ⟨u, hu⟩ : ∃ u : Hy I, Ev (‖x‖ ≤ ‖x u‖) := by
    suffices Ev (∃ u, ‖x‖ ≤ ‖x u‖) from ev_exists.mp this
    apply Ev.of_forall
    intro _
    obtain ⟨u, _, m⟩ := isCompact_univ.exists_isMaxOn univ_nonempty x.continuous.norm.continuousOn
    exact ⟨u, (x.norm_le (norm_nonneg _)).mpr (fun v => m trivial)⟩
  exact GRel.pre (.of_le (.of_forall (norm_nonneg _)) hu) (h u)

omit [NormedSpace ℝ E] in
theorem beside {x₀ : E} {x y : Hy E} (hy : Near (𝓝 x₀) y) (h : ‖x-y‖ ≺₀ 1) :
    Near (𝓝 x₀) x := by
  apply hy.trans_dist
  intro U hU
  obtain ⟨r, hr, m⟩ := Metric.mem_nhds_iff.mp hU
  exact (tiny h hr).mono fun e => m (by simpa [dist_comm y, dist_eq_norm, norm_sub_rev x] using e)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem carry {x : Hy E} {y : Hy F} (h : ‖x‖ ≺₀[b] 1) {L : ℝ}
    (m : Ev (‖y‖ ≤ L * ‖x‖)) : ‖y‖ ≺₀[b] 1 :=
  GRel.pre ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) m).trans
    (b.of_bound (Bound.const_mul _ Bound.rfl))) h

variable {p : ℝ} {u v : Hy (Input θ)}

def clearLens (j : Input θ) := (j.setWave 0).lens (focus θ)

theorem p_clear (h : j.Prepared p) : Function.Periodic (clearLens j) p := by
  intro t
  have hp := h.periodic.lens (focus θ) t
  exact congrArg wipe hp

def Close (b : Budget) (p : ℝ) (u v : Hy (Input θ)) :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc 0 p) → ‖clearLens u t - clearLens v t‖ ≺₀[b] 1

theorem clear_gap (hu : Ev (u.Prepared p)) (hv : Ev (v.Prepared p))
    (h : Close b p u v) (t : Hy ℝ) : ‖clearLens u t - clearLens v t‖ ≺₀[b] 1 := by
  have e : Ev (∃ s ∈ Icc 0 p, clearLens u t - clearLens v t = clearLens u s - clearLens v s) := by
    filter_upwards [hu, hv] with _ hu hv
    obtain ⟨s, hs, hs'⟩ := ((p_clear hu).sub (p_clear hv)).exists_mem_Ico hu.pos t 0
    rw [zero_add] at hs
    exact ⟨s, Ico_subset_Icc_self hs, hs'⟩
  obtain ⟨s, hs⟩ := ev_exists.mp e
  exact GRel.pre (.of_le (.of_forall (norm_nonneg _))
    (hs.mono fun p => (congrArg (‖·‖) p.2).le)) (h s (hs.mono And.left))

theorem track_gap (hθ : θ.Valid)
    (hu : Ev (u.Prepared p)) (hv : Ev (v.Prepared p))
    (h : Close b p u v) (t : Hy ℝ) :
    ‖track p u t - track p v t‖ ≺₀[b] 1 := by
  refine pathNorm fun s => GRel.pre
    (.of_le (.of_forall (norm_nonneg _)) ?_) (clear_gap hu hv h (t + (s:ℝ)*p))
  filter_upwards [hu, hv] with _ hu hv
  rw [ContinuousMap.sub_apply, track, track,
    Band.scan_eq (cont_bg hθ hu), Band.scan_eq (cont_bg hθ hv)]
  have d := norm_low depth_le (clearLens u (t + (s:ℝ)*p) - clearLens v (t + (s:ℝ)*p))
  rw [map_sub] at d
  exact d

theorem close_of_like (h : LikeFrame (Icc 0 p) u v) : Close Budget.base p u v :=
  fun t ht => Budget.little_base.mpr (h t ht)

theorem near_track (hθ : θ.Valid)
    (hj : j.Prepared p) (hu : Ev (u.Prepared p))
    (h : LikeFrame (Icc 0 p) u j)
    {t : Hy ℝ} {z : Casting.Path θ} (ht : Near (𝓝 z) (track p j t)) :
    Near (𝓝 z) (track p u t) :=
  beside ht (Budget.little_base.mp
    (track_gap hθ hu (.of_forall hj) (close_of_like h) t))

variable [Engine] [LocatorAPI] [Lattice]

theorem cast_tiny (hθ : θ.Valid) (hj : j.Prepared p)
    (hu : Ev (u.Prepared p)) (hv : Ev (v.Prepared p))
    (cu : LikeFrame (Icc 0 p) u j) (cv : LikeFrame (Icc 0 p) v j)
    (h : Close b p u v) (t : Hy ℝ) :
    ‖(u.cast p).lens (focus θ) t - (v.cast p).lens (focus θ) t‖ ≺₀[b] 1 := by
  obtain ⟨_, ⟨s, rfl⟩, hn⟩ := (compact_track hθ hj).exists_near
    (x := track p j t) (.of_forall (mem_range_self _))
  obtain ⟨L, T, hT, lip⟩ := ((cd_read hθ (ready_track hθ hj s)).of_le
    (by simp)).exists_lipschitzOnWith
  have g : ‖u.castWave p t - v.castWave p t‖ ≺₀[b] 1 := by
    refine carry (track_gap hθ hu hv h t) (L := L) ?_
    filter_upwards [hu, hv, near_track hθ hj hu cu hn hT, near_track hθ hj hv cv hn hT]
      with _ hu hv h1 h2
    rw [read_castWave hθ hu, read_castWave hθ hv, ← dist_eq_norm, ← dist_eq_norm]
    exact lip.dist_le_mul _ h1 _ h2
  have d : ‖(clearLens u t - clearLens v t, u.castWave p t - v.castWave p t)‖ ≺₀[b] 1 :=
    GRel.pre (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))))
      (GRel.add (clear_gap hu hv h t) g)
  exact carry d (.of_forall
    (writeL.le_opNorm (clearLens u t - clearLens v t, u.castWave p t - v.castWave p t)))

theorem cast_like (hθ : θ.Valid) (hj : j.Prepared p) (hl : j.Law univ)
    (hu : Ev (u.Prepared p)) (h : LikeFrame (Icc 0 p) u j) :
    Like univ (u.cast p) j := by
  have eq : j.cast p = j := by
    have g : j.castWave p = j.wave := funext fun t =>
      (read_castWave hθ hj t).trans (read_wave hθ hj hl t).symm
    rw [Input.cast, g]
    rfl
  intro t _
  have r : LikeFrame (Icc 0 p) j j := by
    intro s _
    simp only [sub_self, norm_zero]
    exact .zero
  have d := cast_tiny hθ hj hu (.of_forall hj) h r (close_of_like h) t
  rw [eq] at d
  exact Budget.little_base.mp d

end

/-! ### Field estimates -/

open Stabilization.Branching.Ultra SmoothBranching.Ultra SmoothBranching.Gauge GaugeRead

variable {θ : Turf} {T : Set ℝ} {k d : ℕ} {B : Hy Box} {b : Budget} {c : Hy ℝ}
  {i v : HC (Input θ)}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- No derivative loss here; merging the box and time axes. -/
theorem transform (hd : Ev (B.dim ≤ d)) {K : Set E} (hk : IsCompact K)
    {f : E → F} (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z)
    {x : HC (ℝ → E)} (hm : Ev (B.At (∀ t ∈ T, x t ∈ K)))
    (hx : Clock b B k T x 1) :
    Clock b B k T (f ∘ x) 1 := by
  refine TimeTest.bound fun C t a => gbound_box_of_N ?_
  apply cube_of_contDiffAt (x := B.crop x (C.crop t)) hk
    (fun z h => (hf z h).of_le nat_infty) (a.merged hd) _
    ((a.test hx).swing ((Budget.PowClosed.const _).of_le (a.merged hd)))
  exact ((crop_at (C := B.merge C) hm).and a.mem).mono fun p _ w => p.1 w _ (p.2 w)

theorem clm (L : E →L[ℝ] F) {x : HC (ℝ → E)} (hx : Clock b B k T x c) :
    Clock b B k T (L ∘ x) c :=
  TimeTest.bound fun _ _ a => (a.test hx).clm L

theorem eval (hd : Ev (B.dim ≤ d)) {L : HC (ℝ → E →L[ℝ] F)}
    {x : HC (ℝ → E)} (hL : Clock b B k T L 1) (hx : Clock b B k T x c) :
    Clock b B k T (fun t => L t (x t)) c :=
  TimeTest.bound fun _ _ a =>
    (a.test hL).clm_apply (a.test hx) ((Budget.PowClosed.const _).of_le (a.merged hd))

theorem reset {x y : HC (ℝ → E)} (hx : Clock b B k T x c)
    (he : Ev (B.At (∀ t ∈ T, x t = y t))) :
    Clock b B k T y c :=
  TimeTest.bound fun C _ a => (a.test hx).box_congr
    (((crop_at (C := B.merge C) he).and a.mem).mono fun p _ w => p.1 w _ (p.2 w))

theorem reduce {n} (hn : n ≤ k) {x : HC (ℝ → E)} (hx : Clock b B k T x c) :
    Clock b B n T x c :=
  hx.map (.of_forall (fun _ h f m => cube_of_le (h f m) hn))

variable [Engine] [LocatorAPI]
  (hθ : θ.Valid) (hd : Ev (B.dim ≤ θ.B)) (hT : Span T)
  (hf : Focused B T i)
  (hi : Ev (B.At (i.Class (buffer θ) T)))
  (hb : Sized b B T (k + buffer θ) k i 1)

include hθ hd hT hf hi hb in
theorem fire : Clock b B k T i.field 1 := by
  obtain ⟨K, hk, ha, hm⟩ := hf
  have smooth := fun z hz =>
    (LocatorAPI.smooth hθ (fine_low (ha z hz) depth_le)).slotComp (cd_low depth_le) rfl
  exact reset (transform hd hk smooth hm (lens_focus hθ hd hT hi hb))
    (.of_forall (fun _ _ _ => (LocatorAPI.field ..).symm))

include hθ hd hT hf hi hb in
theorem dfire (hv : Ev (B.At (v.Class (buffer θ) T)))
    (hc : Sized b B T (k + buffer θ) k v c) :
    Clock b B k T (i.dfield v) c := by
  obtain ⟨K, hk, ha, hm⟩ := hf
  have smooth := fun z hz =>
    (cd_dcook hθ (fine_low (ha z hz) depth_le)).slotComp (cd_low depth_le) rfl
  have dc := transform hd hk smooth hm (lens_focus hθ hd hT hi hb)
  have dl := clm (Lens.lowL depth_le) (dlens_focus hθ hd hT hi hb hv hc)
  refine reset (eval hd dc dl) ?_
  filter_upwards [hv] with _ hv
  intro _ w t ht
  rw [LocatorAPI.dfield, ← low_dlens depth_le]
  · rfl
  · have m := (hv w).of_le (show depth θ ≤ _ by have := Pencil.room6 hθ; omega)
    exact (m.s.at ht).prodMk (m.u.at ht)

theorem fields : FieldBoxAPI where
  lens h _ _ d _ m _ _ a b := lens_focus h d m a b
  field h _ _ d _ m _ _ f a b := fire h d m f a b
  boot valid _ _ dim _ span _ i h u a hd err := by
    refine boost (y := i.field + i.err) span ?_ a.q (fun n hn q => (sv.box _).add
      (fire valid dim span h u ⟨a.toLoad.of_le (by omega), q⟩) (reduce hn err))
    filter_upwards [hd] with _ hd
    intro _ w t m
    rw [Pi.add_apply, Input.err, add_sub_cancel]
    exact (hd w t m).hasDerivAt.hasDerivWithinAt
  dlens h _ _ d _ m _ _ _ a b v _ c := dlens_focus h d m a b v c
  dfield h _ _ d _ m _ _ _ f a b v _ c := dfire h d m f a b v c
  dboot valid _ _ dim _ span _ i w h u b v _ a hd err := by
    refine boost (y := i.dfield w + i.derr w) span ?_ a.q (fun n hn q => (sv.box _).add
      (dfire valid dim span h u (b.of_le (by omega) hn) v
        ⟨a.toLoad.of_le (by omega), q⟩) (reduce hn err))
    filter_upwards [hd] with _ hd
    intro _ w t m
    rw [Pi.add_apply, Input.derr, add_sub_cancel]
    exact (hd w t m).hasDerivAt.hasDerivWithinAt

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.BoxFlow.fields

/- A compact of good lenses allowing small displacements. -/

variable {j : Input θ}

def Cushion (T : Set ℝ) (j : Input θ) (K : Set (Lens θ (focus θ))) :=
  ∀ {t : Hy ℝ}, Ev (t ∈ T) → ∀ {a : Hy (Lens θ (focus θ))},
    ‖a - j.lens (focus θ) t‖ ≺₀ 1 → Ev (a ∈ K)

omit [Engine] [LocatorAPI] in
theorem cushion {S} (hc : IsCompact S) (hf : ∀ z ∈ S, Lens.Fine z)
    (h : ∀ t ∈ T, j.lens (focus θ) t ∈ S) :
    ∃ K, IsCompact K ∧ (∀ z ∈ K, z.Fine) ∧ Cushion T j K := by
  have ho : IsOpen {a : Lens θ (focus θ) | a.Fine} :=
    isOpen_iff_mem_nhds.mpr fun _ hx =>
      Lens.viewL.continuous.continuousAt (View.Fine.eventually hx)
  obtain ⟨r, hr, m⟩ := hc.exists_cthickening_subset_open ho (fun _ hx => hf _ hx)
  refine ⟨_, hc.cthickening, fun _ hx => m hx, fun {t} ht {a} ha => ?_⟩
  exact (ht.and (tiny ha hr)).mono fun p =>
    Metric.mem_cthickening_of_dist_le _ _ _ _ (h _ p.1) (by rw [dist_eq_norm]; exact p.2.le)

omit [Engine] [LocatorAPI] in
theorem moored {K} (hT : Span T) (ht : IsCompact T)
    (hj : Raw T j) (hk : Cushion T j K)
    {u : Hy (Input θ)} (hu : Ev (Raw T u)) (h : Hush T (u-j)) :
    Snug T K j u := by
  let p : Hy (Slots θ → Prop) :=
    fun y => ∀ t ∈ T, glance u (focus θ) (t, u.q t + y) ∈ K
  have ok (y : Hy (Slots θ)) (hy : Near (𝓝 0) y) : Ev (p y) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun m => hk m
      (like_point (j := u.setQ (fun _ => u.q t + y)) hT hj
        (hu.mono fun h => setQ_class h.reg _) h.r h.s h.u m (ht.exists_near m) ?_)
    change ‖u.q t + y - j.q t‖ ≺₀ 1
    have a := (GaugeRead.validN.add (h.q.cube_apply m)
      (gbound_ofNorm_iff.mpr (Budget.little_base.mpr
        (show ‖y‖ ≺₀ 1 by simpa using GaugeRead.near_iff.mp hy))))
    simp only [add_sub_right_comm]
    exact GaugeRead.tiny a
  obtain ⟨S, hs, hm⟩ := exists_set_of_near p ok
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨h.q.map (.of_forall (fun _ hx => cube_of_le hx (by decide))), r, hr, ?_⟩
  filter_upwards [hm] with _ m
  intro t h z hz
  simpa using m (z - u.q t) (sub (by simpa)) t h

open scoped unitInterval

omit [Engine] [LocatorAPI] in
theorem timeZero {x : HC (ℝ → E)} :
    Clock b B 0 univ x 1 ↔ ∀ t : Hy ℝ, Sq b B (x t) 1 := by
  unfold Clock Scan
  rw [gbound_box_cube_flip]
  refine ⟨fun h t => h.cube_apply (.of_forall trivial), fun h => ?_⟩
  obtain ⟨r, bd, hm, he⟩ := (nv.box B).uniform_const (fun _ => True) (fun t => x t) 1
    (fun t _ => h t)
  exact ⟨r, (hm.and he).mono fun p => cube_zero_iff.mpr ⟨p.1, p.2⟩, bd⟩

omit [Engine] [LocatorAPI] in
theorem path {x : HC C(I, E)} (h : ∀ s : Hy I, Sq b B (x s) 1) : Sq b B x 1 := by
  refine nv.box_cdif_iff.mpr fun f hf => gbound_ofNorm_iff.mpr (pathNorm fun s =>
    gbound_ofNorm_iff.mp (((h s).face_cdif nv hf).congr (.of_forall ?_)))
  intro _
  symm
  exact map_cdif (ContinuousMap.evalCLM ℝ s) _ _

open Casting

variable [Lattice] {p : ℝ}

include hθ hd in
theorem waveBox (hj : j.Prepared p)
    (hu : Ev (B.At (i.Prepared p)))
    (hl : ∀ w : Hy (Finset ℕ), Ev (w ⊆ B.axes) → LikeFrame (Icc 0 p) (vertex w i) j)
    (h : ∀ t : Hy ℝ, Sq b B (background i t) 1)
    (t : Hy ℝ) :
    Sq b B (i.castWave p t) 1 := by
  have tr : Sq b B (track p i t) 1 :=
    path (fun s => (h (t + (s:ℝ)*p)).box_congr (hu.mono fun m _ w =>
      (Band.scan_eq (cont_bg hθ (m w)) ..).symm))
  obtain ⟨_, ⟨s, rfl⟩, hn⟩ := (compact_track hθ hj).exists_near
    (x := track p j t) (.of_forall (mem_range_self _))
  suffices Sq b B (Casting.read p (track p i t)) 1 from
    this.box_congr (hu.mono fun m _ w => (read_castWave hθ (m w) _).symm)
  refine gbound_box_of_N (cube_of_jet_near (x := track p i t) ?_
    (.const _) hd (tr.swing ((Budget.PowClosed.const _).of_le hd)))
  intro w hw z hz
  have u : Ev ((vertex w i).Prepared p) :=
    (hu.and hw).mono fun m => m.1.vertex m.2
  exact JetAt.of_near ((cd_read hθ (ready_track hθ hj s)).of_le nat_infty)
    (beside (near_track hθ hj u (hl w hw) hn)
      (little_one_iff.mpr (fun a => hz (b.of_bound a))))

variable [FieldBoxAPI] [CastAPI]

include hθ hd in
theorem castBox (hj : j.Prepared p) (hl : j.Law univ)
    (hu : Ev (B.At (i.Prepared p)))
    (hm : ∀ w : Hy (Finset ℕ), Ev (w ⊆ B.axes) → LikeFrame (Icc 0 p) (vertex w i) j)
    (h : Load b B univ (k + buffer θ) i 1)
    (front : Clock b B 0 univ i.frame 1) :
    Clock b B (k+1) univ (i.cast p).q 1 := by
  have ca : IsCompact (range (j.lens (focus θ))) := by
    rw [← (hj.periodic.lens _).image_Icc hj.pos 0]
    refine isCompact_Icc.image (continuousOn_univ.mp (hj.toBase.continuous_lens ?_))
    intro t _
    rw [Nat.cast_zero]
    exact (contDiff_zero.mpr (cont_q hl)).contDiffAt
  obtain ⟨K, hk, ha, pad⟩ := cushion ca (by
    rintro _ ⟨t, rfl⟩; exact hj.toFine.lens trivial)
    (j := j) (T := univ) (fun _ _ => mem_range_self _)
  have focused : Focused B univ (i.cast p) := by
    refine ⟨K, hk, ha, evAt (fun w hw => ev_forall.mpr fun t => ev_imp.mpr fun h =>
      pad h (cast_like hθ hj hl ?_ (hm w hw) _ h))⟩
    exact (hu.and hw).mono fun m => m.1.vertex m.2
  have cl (f : HC (ℝ → WaveSlots θ)) :
      Ev (B.At ((i.setWave f).Class (buffer θ) univ)) :=
    hu.mono fun m _ w => ⟨(m w).reg.s, (m w).reg.u⟩
  have z : Sized b B univ (k + buffer θ) 0 (i.setWave 0) 1 :=
    ⟨⟨h.r, h.s, h.u⟩, timeZero.mpr fun t => Sq.prod (timeZero.mp front t) Sq.zero⟩
  have lens := lens_focus hθ hd Span.univ (cl 0)
    (k := 0) (z.of_le (by omega) le_rfl)
  have wave := waveBox hθ hd hj hu hm
    (fun t => (timeZero.mp lens t).clm (Lens.lowL depth_le))
  exact propel (i := i.cast p) hθ hd Span.univ focused (cl (i.castWave p))
    ⟨⟨h.r, h.s, h.u⟩, timeZero.mpr fun t => Sq.prod (timeZero.mp front t) (wave t)⟩
    (hu.mono fun m _ w => ((m w).casts hθ).2)

theorem solveBox : SolveBoxAPI where
  linear h _ _ d _ t c _ _ _ f i b _ v _ w l _ s z :=
    linear h d t c f i b v w l s z
  cast_like h _ _ i l _ j m := cast_like h i l j m
  cast_tiny h _ _ i _ _ _ j j' m m' _ t := cast_tiny h i j j' m m' t
  cast h _ _ d _ _ i l _ _ j m b f := castBox h d i l j m b f
  correct h B d T t c i hi _ j hj hm _ hs hb hw _ hc he := by
    have ct := hi.toBase.continuous_lens (hi.qclass.of_le (by decide))
    obtain ⟨K, hk, ha, pad⟩ := cushion (c.image_of_continuousOn ct)
      (by rintro _ ⟨r, u, rfl⟩; exact hi.toFine.lens u)
      (j := i) (T := T) (fun r u => ⟨r, u, rfl⟩)
    have raw : Ev (B.At (Raw T j)) := hj.mono fun m _ w => ⟨(m w).1, (m w).2⟩
    exact rescue h d t c hk ha hi raw (fun v m => moored t c ⟨hi.reg, hi.qclass⟩ pad
      ((raw.and m).mono fun p => p.1.vertex p.2) (hm v m)) hs hb hw hc he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.BoxFlow.solveBox

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.BoxFlow
