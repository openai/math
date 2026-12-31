module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session.SessionTour
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Common scalar bias on tours

We track each edge trip with its nominal kick lift; subtract the scalar
discrepancy at a seed point (any point in the edge domain). By integrating
on the convex edge domain and using the reduced-map estimate, the remaining
scalar discrepancy has a much better bound: depth accuracy times level
action scale.

On a fixed finite itinerary, the sum of the seed terms works just as well,
even though the actual trip and nominal kick can now see slightly different
inputs. We prove this by a coupled-trajectory estimate, for going either
forward or backward.

Thus the bias depends only on the edge multiplicities, not the order.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

namespace Bias

open Renewal Set Filter Session AAll
open scoped Topology ContDiff FastNormed FastBox FastBoxCLM

set_option maxSynthPendingDepth 3

/-! ## Coupling estimates -/

section

variable {E F G H : Type} [FastBox E] [FastBox F] [FastBox G] [FastBox H]

/-- Both maps are bounded with discrepancy of order `w`, in the uniform
analytic norm at fixed scale. -/
structure Coupled (w : ℕ → ℝ) (s : Set E) (f g : ℕ → E → F) : Prop where
  left : AAll s f 1
  right : AAll s g 1
  diff : AAll s (fun i x => f i x - g i x) w

variable {w : ℕ → ℝ} {s : Set E} {f g : ℕ → E → F}

theorem Coupled.refl (hf : AAll s f 1) : Coupled w s f f :=
  ⟨hf, hf, null.via fun _ _ => sub_self _⟩

theorem Coupled.via {f' g' : ℕ → E → F} (h : Coupled w s f g)
    (hf : ∀ i x, f' i x = f i x) (hg : ∀ i x, g' i x = g i x) :
    Coupled w s f' g' := by
  rw [show f' = f by ext; apply hf, show g' = g by ext; apply hg]
  exact h

theorem Coupled.trans {r} (h : Coupled w s f g) (h' : Coupled w s g r) :
    Coupled w s f r :=
  ⟨h.left, h'.right, (h.diff.plus h'.diff).via fun _ _ => (sub_add_sub_cancel ..).symm⟩

theorem Coupled.pre {t : Set G} {r : ℕ → G → E} (h : Coupled w s f g)
    (hr : AAll t r 1) (ht : ∀ i, MapsTo (r i) t s) :
    Coupled w t (fun i x => f i (r i x)) (fun i x => g i (r i x)) :=
  ⟨h.left.pre hr ht, h.right.pre hr ht, h.diff.pre hr ht⟩

theorem Coupled.follow {r : F → G} (h : Coupled w s f g) (hr : ContDiff ℝ ω r) :
    Coupled w s (fun i x => r (f i x)) (fun i x => r (g i x)) :=
  ⟨h.left.follow hr, h.right.follow hr, h.left.follow_sub h.right h.diff hr⟩

theorem Coupled.pair {f' g' : ℕ → E → G} (h : Coupled w s f g) (h' : Coupled w s f' g') :
    Coupled w s (fun i x => (f i x, f' i x)) (fun i x => (g i x, g' i x)) :=
  ⟨h.left.pair h'.left, h.right.pair h'.right, h.diff.pair h'.diff⟩

theorem Coupled.secondD {s : Set (E × F)} {f g : ℕ → E × F → G} (h : Coupled w s f g) :
    Coupled w s (fun i => d₂ (f i)) (fun i => d₂ (g i)) := by
  refine ⟨h.left.secondD, h.right.secondD, h.diff.secondD.via_germ
    (h.left.secondD.minus h.right.secondD) fun i x hx => ?_⟩
  filter_upwards [(h.left.analytic_on i _ hx).eventually_analyticAt,
    (h.right.analytic_on i _ hx).eventually_analyticAt] with y hy hy'
  rw [d₂, d₂, d₂, fderiv_fun_sub hy.differentiableAt hy'.differentiableAt]
  rfl

theorem Coupled.pull {s : Set (E × F)} {f g : ℕ → E × F → G}
    (B : G →L[ℝ] G →L[ℝ] H) (h : Coupled w s f g) :
    Coupled w s (fun i x => (B (f i x)).comp (d₂ (f i) x))
      (fun i x => (B (g i x)).comp (d₂ (g i) x)) :=
  (h.pair h.secondD).follow
    (show ContDiff ℝ ω (fun x : G × (F →L[ℝ] G) => (B x.1).comp x.2) from
      (B.contDiff.comp contDiff_fst).clm_comp contDiff_snd)

end

/-! ## Rates -/

variable {d : ℕ} {m : Machine d} (D : Session m)

def rate (i) := D.τ i ^ D.N
def action (i) := D.τ i ^ 2
def fine (i) := D.τ i ^ (D.N+2)
def rough (i) := (D.τ i ^ 2)⁻¹

theorem gain : action D * rate D = fine D := by
  funext i
  exact (mul_comm ..).trans (pow_add ..).symm

theorem action_le_rough (i) : |action D i| ≤ rough D i := by
  have h := pow_pos (D.τ_pos i) 2
  have h' := pow_le_one₀ (D.τ_pos i).le (D.τ_le_one i) (n := 2)
  exact (abs_of_pos h).trans_le (h'.trans ((one_le_inv₀ h).mpr h'))

abbrev pool (D : Session m) (s : Set (PC d)) := D.patch ×ˢ s

/-! ## Edge estimates -/

variable {D}

section

variable (h : D.Valid) (hp : D.Predictive) (e : m.Edge)

include h in
theorem compact : IsCompact (pool D e.K) :=
  h.root.compact.prod (h.toStable.regular.edge e).compact

include h in
theorem table (b : Bool) :
    Coupled (rate D) (pool D e.K)
      (fun i x => orient b (D.table i x.1 e) x.2) (fun _ x => x.2) := by
  have ht := h.table e b
  refine ⟨ht.bound, (ident (compact h e)).twoProj, ?_⟩
  cases b <;> exact ht.rate

include h in
theorem coupling :
    Coupled (rate D) (pool D e.K)
      (fun i => (D.trip i e).go.f) (fun _ x => e.word.act x.2) := by
  refine ((table h e false).follow e.word.contDiff_act).via (fun i x => ?_) (fun _ _ => rfl)
  rw [Arr.f, h.trip_red]
  rfl

include hp in
theorem reg (i) {x} (hx : x ∈ pool D e.K) :
    (D.trip i e).go.Reg (.level (D.S i)) (.level (D.S i)) x :=
  let hh := Trip.Slim.hit (hp.trip e)
  let hx' := eventually_top.mp (eventually_wide.mp hh) i x hx
  hx'.reg_map

def defect (D : Session m) (e : m.Edge) (i : ℕ) (x : Loc d) :=
  (D.trip i e).go.K x - D.S i x.1 * e.word.K x.2

include h in
theorem scale {s} (hs : IsCompact (pool D s)) :
    AAll (pool D s) (fun i x => D.S i x.1) (action D) :=
  h.S.pre (ident hs).oneProj (fun _ _ hx => hx.1)

include h hp in
theorem coarse :
    AAll (pool D e.K) (defect D e) (rough D) := by
  have hraw : AAll (pool D e.K) (fun i => (D.trip i e).go.K) (rough D) :=
    Trip.Slim.map_K (hp.trip e)
  have hc := compact h e
  exact hraw.minus ((((scale h hc).times
    ((ident hc).twoProj.follow e.word.contDiff_K)).switch (mul_one _)).relax (action_le_rough D))

/-- Differential of the scalar discrepancy in space. -/
theorem formula {s : Param → ℝ} {A : Arr d} {x}
    (hr : A.Reg (.level s) (.level s) x) (w : Word d) :
    d₂ (fun x => A.K x - s x.1 * w.K x.2) x =
      s x.1 •
      ((kickPrimitive d (A.f x)).comp (d₂ A.f x) -
       (kickPrimitive d (w.act x.2)).comp (d₂ (fun x => w.act x.2) x)) := by
  have ds : DifferentiableAt ℝ s x.1 := hr.source.2.differentiableAt
  have dk := w.contDiff_K.differentiable (by decide) x.2
  have da := w.contDiff_act.differentiable (by decide) x.2
  have dnom := (ds.hasFDerivAt.comp x hasFDerivAt_fst).mul
    (dk.hasFDerivAt.comp x hasFDerivAt_snd)
  have dd := hr.analytic_K.differentiableAt.hasFDerivAt.sub dnom
  have eq (x : Loc d) (v : PC d) :
      (Prim.level s).beta x v = s x.1 * kickPrimitive d x.2 v := by
    simp [Prim.beta, Prim.level, Prim.bil_apply, kickPrimitive_apply, dotProduct]
  refine ContinuousLinearMap.ext fun v => ?_
  have dlhs := DFunLike.congr_fun dd.fderiv (0, v)
  refine dlhs.trans ?_
  have dact : d₂ (fun y : Loc d => w.act y.2) x v = fderiv ℝ w.act x.2 v :=
    DFunLike.congr_fun (da.hasFDerivAt.comp x hasFDerivAt_snd).fderiv (0, v)
  simp only [smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, add_apply,
    Function.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    map_zero, w.fderiv_K, hr.exact v, dact, eq, Arr.fst_eval, Arr.snd_eval]
  rw [show (d₂ A.f x) v = fderiv ℝ A.f x (0, v) from rfl]
  simp only [smul_eq_mul]
  ring

include h hp

/-- Use that the spatial derivative of the defect is the level-action
scale times a difference of pullbacks from two coupled maps. Thus this
derivative admits the fine estimate. (To use the derivative identity
only as a germ, we also use that the analytic radii are uniformly good
already, by `coarse`.) Now integrate on the edge domain. -/
theorem sharpen {z} (hz : z ∈ e.K) :
    AAll (pool D e.K)
      (fun i x => defect D e i x - defect D e i (x.1, z)) (fine D) := by
  have hc := compact h e
  have hpull := (coupling h e).pull (kickPrimitive d)
  have hk := coarse h hp e
  apply hk.radial hc (h.toStable.regular.edge e).convex hz
  refine (((scale h hc).scale hpull.diff).switch (gain D)).via_germ hk.secondD
    fun i x hx => (reg hp e i hx).eventually.mono fun y hy => formula hy _

/-- Edge bias works between a pair of coupled inputs. -/
theorem scalar {z} (hz : z ∈ e.K) {s} (hs : IsCompact (pool D s))
    {u v} (hu : Coupled (rate D) (pool D s) u v)
    (hx : ∀ i, MapsTo (u i) (pool D s) e.K) :
    AAll (pool D s) (fun i x =>
      (D.trip i e).go.K (x.1, u i x) - D.S i x.1 * e.word.K (v i x) -
      defect D e i (x.1, z)) (fine D) := by
  have h₁ := (sharpen h hp e hz).pre ((ident hs).oneProj.pair hu.left)
    (fun i _ hh => ⟨hh.1, hx i hh⟩)
  have h₂ := ((scale h hs).times (hu.follow e.word.contDiff_K).diff).switch (gain D)
  refine (h₁.plus h₂).via fun i x => ?_
  unfold defect; dsimp only
  vector

end

/-! ## Tours -/

open Sync

abbrev SeqPt (d : ℕ) := ℕ → Loc d → PC d

section

variable (D)

abbrev Matched (s : Set (PC d)) (u v : SeqPt d) :=
  Coupled (rate D) (pool D s) u v

def Fits (s : Set (PC d)) (e : m.Edge) (u : SeqPt d) :=
  ∀ i, ∀ x ∈ pool D s, u i x ∈ e.K ∧ D.table i x.1 e (u i x) ∈ e.K

def after (l : List m.Edge) (u : SeqPt d) : SeqPt d :=
  fun i x => run (D.table i x.1).act l (u i x)

def ideal (l : List m.Edge) (u : SeqPt d) : SeqPt d :=
  fun i x => run nom l (u i x)

def FitTour (s : Set (PC d)) (l : List m.Edge) (u : SeqPt d) :=
  ∀ k e, k ++ [e] <+: l → Fits D s e (after D k u)

variable {D} (h : D.Valid) (hp : D.Predictive)
  {seed : m.Edge → PC d} (hz : ∀ e : m.Edge, seed e ∈ e.K)
  {s : Set (PC d)} (hs : IsCompact (pool D s)) {u v : SeqPt d}

include h hs in
/-- Propagate a coupling between actual and ideal runs, across one edge.
The actual transition is a table error followed by the ideal kick map.
`Fits` lets us use the estimate on the table error in either direction. -/
theorem step {e : m.Edge} (hf : Fits D s e u) :
    Matched D s u v ↔ Matched D s (after D [e] u) (ideal [e] v) := by
  have hi := (ident hs).oneProj
  let y : SeqPt d := fun i x => D.table i x.1 e (u i x)
  constructor
  · intro a
    have hy := (table h e false).pre (hi.pair a.left)
      fun i x hx => ⟨hx.1, (hf i x hx).1⟩
    exact ((hy.trans a).follow e.word.contDiff_act :)
  · intro a
    have hy : Matched D s y v :=
      (a.follow e.word.rev.contDiff_act).via
        (fun i x => (e.G.symm_apply_apply (y i x)).symm)
        (fun i x => (e.G.symm_apply_apply (v i x)).symm)
    have hy' := (table h e true).pre (hi.pair hy.left)
      fun i x hx => ⟨hx.1, (hf i x hx).2⟩
    exact (hy'.trans hy).via
      (fun i x => ((D.table i x.1 e).symm_apply_apply (u i x)).symm) (fun _ _ => rfl)

variable {a b : m.Phase} {l : List m.Edge}

theorem bias_cons (e : m.Edge) (i) (p : Param) :
    D.bias seed (e :: l) i p =
    defect D e i (p, seed e) + D.bias seed l i p := by
  rw [bias, List.map_cons, List.sum_cons]
  rfl

include h hp hz hs in
/-- Coupling at *either* end implies coupling at both, with bias formula. -/
theorem tour (hl : m.Trail a l b) (hf : FitTour D s l u)
    (hc : Matched D s u v ∨ Matched D s (after D l u) (ideal l v)) :
    Matched D s u v ∧ Matched D s (after D l u) (ideal l v) ∧
      AAll (pool D s) (fun i x =>
        (D.tour i a l b).go.K (x.1, u i x) - D.S i x.1 * (script l).K (v i x) -
        D.bias seed l i x.1) (fine D) := by
  induction l generalizing u v a with
  | nil =>
    rw [Machine.Trail] at hl
    have hh : Matched D s u v := hc.elim id id
    refine ⟨hh, hh, null.via fun i x => ?_⟩
    rw [hl, tour_nil, Trip.nil_go, Arr.K_one,
      show script (m := m) [] = [] from rfl, Word.K_nil, mul_zero, sub_zero]
    simp [bias]
  | cons e l ih =>
    rw [Machine.Trail] at hl
    have he : Fits D s e u := hf [] e ⟨l, rfl⟩
    have hf' : FitTour D s l (after D [e] u) := by
      rintro k f ⟨r, rfl⟩
      exact hf (e :: k) f ⟨r, rfl⟩
    have hstep := step h hs (v := v) he
    obtain ⟨hstart, hend, htail⟩ := ih hl.2 hf' (hc.imp_left hstep.mp :)
    -- Thus the inputs are coupled also, and we can just add the scalar
    -- defect for the edge trip to that for the tail.
    have hfirst := hstep.mpr hstart
    have hedge := scalar h hp e (hz e) hs hfirst (fun i x hx => (he i x hx).1)
    refine ⟨hfirst, hend, (hedge.plus htail).via fun i x => ?_⟩
    have hy : (D.trip i e).go.eval (x.1, u i x) = (x.1, after D [e] u i x) := by
      rw [Arr.eval, Arr.f, h.trip_red]
      rfl
    rw [hl.1, go_tour_cons, Arr.K_mul, hy, bias_cons,
      show script (e :: l) = e.word ++ script l from rfl, Word.K_append,
      show e.word.act (v i x) = ideal [e] v i x from rfl]
    vector

include h hp hz in
theorem bias_bound (l : List m.Edge) :
    AAll D.patch (D.bias seed l) (rough D) := by
  induction l with
  | nil => exact null.via fun i p => by simp [bias]
  | cons e l ih =>
    have head := (coarse h hp e).pre ((ident h.root.compact).pair (.constant (seed e)))
      (fun _ _ hx => ⟨hx, hz e⟩)
    exact (head.plus ih).via (bias_cons e)

end

/-! ## Putting together with reduced reading estimates -/

theorem spec (estimate : Sync.Estimate) : BiasSpec := by
  intro d m hm a b l s w hr hs ε hε
  obtain ⟨η, hη, C, hC, hread⟩ := estimate hm hs hr 1
  filter_upwards [Ioc_mem_nhdsGT hη, Ioc_mem_nhdsGT (div_pos hε hC)]
    with δ hδ hδε D h hsmall hp seed hz
  have τpos i := pow_pos (D.τ_pos i) D.N
  have close (i) (q) (hq : q ∈ D.patch) :
      (D.table i q).Close nominal 2 (δ * D.τ i ^ D.N) :=
    (hsmall i q hq).table
  have root (i) (q) (hq : q ∈ D.patch) : Root (D.table i q) 2 η := by
    have hr1 := pow_le_one₀ (n := D.N) (D.τ_pos i).le (D.τ_le_one i)
    exact ⟨(h.safe i _ hq).regular, (close i q hq).mono le_rfl
      ((mul_le_of_le_one_right hδ.1.le hr1).trans hδ.2)⟩
  have fit (b : Bool) (i) (x) (hx : x ∈ pool D (src s w b)) (k e) (hk : k ++ [e] <+: l) :=
    let ha := hread.strict (root i _ hx.1) b x.2 (Metric.self_subset_cthickening _ hx.2) k e hk
    And.intro (interior_subset ha.1) (interior_subset ha.2)
  have tight b : D.Tight l b (src s w b) :=
    fun i x hx k e hk => (fit b i x hx k e hk).1
  have compare b i q (hq : q ∈ D.patch) z (hz : z ∈ src s w b) u (hu : u <+: l) :
      CBound 1 (⇑(probe l b u (D.table i q)) - ⇑(probe l b u nominal))
        z (ε * D.τ i ^ D.N) := by
    have hh := hread.compare (root i q hq) (root_nominal hη.le) (mul_pos hδ.1 (τpos i))
      ((close i q hq).mono (by decide) le_rfl) b z (Metric.self_subset_cthickening _ hz) u hu
    rw [← mul_assoc] at hh
    have hc : C * δ ≤ ε := (le_div_iff₀' hC).mp hδε.2
    exact ⟨hh.contDiffAt, fun k hk => (hh.bound k hk).trans
      (mul_le_mul_of_nonneg_right hc (τpos i).le)⟩
  -- Now use the coupled estimates on the two runs, started at
  -- the same point at the first end (forwards), respectively
  -- at the same point at the second end (backwards).
  have red i q := h.tour_red i hr.trail q
  refine ⟨?_, ?_, bias_bound h hp hz l⟩
  · have hc := h.root.compact.prod hs
    obtain ⟨_, he, hk⟩ := tour h hp hz hc hr.trail
      (fun u e hu i x hx => fit false i x hx u e hu) (.inl (.refl (ident hc).twoProj))
    rw [hr.K] at hk
    refine ⟨tight false, he.diff.via ?_, ?_, hk⟩
    · intro i x
      change (D.tour i a l b).go.red x.1 x.2 - _ = _
      rw [red, ideal, hr.equiv]
      rfl
    · intro i q hq z hz
      have hh := compare false i q hq z hz l (by simp)
      rw [probe_false, probe_false, hr.run_nominal, ← red] at hh
      exact hh
  · have hc := h.root.compact.prod (hs.image w.continuous_act)
    let u : SeqPt d := fun i x => (run (D.table i x.1).act l).symm x.2
    let v : SeqPt d := fun _ x => w.rev.act x.2
    have hu i (x : Loc d) : ((D.tour i a l b).map true).f x = u i x := by
      unfold u
      rw [← red]
      rfl
    have hi : Matched D (w.act '' s) (after D l u) (ideal l v) := by
      refine (Coupled.refl (ident hc).twoProj).via (fun _ _ => Equiv.apply_symm_apply ..)
        fun i x => ?_
      rw [ideal, hr.equiv]
      exact w.equiv.apply_symm_apply _
    obtain ⟨hs, _, hk⟩ := tour h hp hz hc hr.trail
      (fun k e ha i x hx => fit true i x hx k e ha) (.inr hi)
    refine ⟨tight true, hs.diff.via (fun i x => congrArg (· - _) (hu i x)), ?_, ?_⟩
    · intro i q hq z hz
      have hh := compare true i q hq z hz [] (by simp)
      rw [probe_true_nil, probe_true_nil, hr.run_nominal, ← red] at hh
      exact hh
    · rw [hr.K] at hk
      refine hk.opp.via fun i x => ?_
      have hg : (D.tour i a l b).go⁻¹.eval x = (x.1, u i x) := Prod.ext rfl (hu i x)
      change (D.tour i a l b).go⁻¹.K x - _ - (-D.bias seed l i x.1) = _
      rw [Arr.K_inv, hg, Word.K_rev]
      unfold u v
      vector

end Bias

public theorem biasSpec : Sync.Estimate → BiasSpec := Bias.spec

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
