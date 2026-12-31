module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Ambient chart around a station

Take all symmetric periodic metric variations (high but finite order) and
small knob variations. Kit readings are available on this Banach space
near the station—they need not vanish.

`Screen`: an actual parameterized family realizing released voltages,
obeying the detuning constraints. `Trial`: a probing cube thereof.
The rule obtained here says that an obstruction on a fat set leads to a
nontrivial *taxed* test (linear combination with station readings)
which is deficient on every probe menu.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
noncomputable section

open Filter Topology
open Ultra Bichar Code
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

open Hb

@[expose] public section

structure Panel where
  j : Job
  B : Finset Stab.Meter
  kit : MarkKit
  knobs : Rel B → Knob → ℝ

namespace Panel
open SmoothBranching.Extensions

variable (h : Panel)

def M := h.j.loss + 20
abbrev Fields := Tensor h.j.P h.M
abbrev Space := h.Fields × Rel h.B
abbrev Det := h.j.c.nodes → ℝ
abbrev Fees := h.j.rows → ℝ

def captureAux (g : Met) (c : Rel h.B) : h.Space := (capture _ _ g, c)

section
variable (x : h.Space)

def metric := x.1.met
def z := h.knobs x.2
def scan := h.kit.scan h.j (h.metric x) (h.z x) 0
def sample := h.kit.sample h.j (h.metric x) (h.z x) 0
def eval := h.kit.eval h.j (h.metric x) (h.z x) 0 0
def d : h.Det := fun n => h.kit.detune h.j (h.metric x) n
end

def tax (w : h.Fees) (x : h.Space) :=
  ∑ r : h.j.rows, w r * h.eval x r

structure Base (x : h.Space) (U : Set (V 4)) (s : Program) : Prop where
  sliced : ∀ y ∈ U, Sliced (h.metric x y)
  works : h.kit.Works h.j 20
  top : h.j.tier = .top
  knobs (k : Knob) : ContDiff ℝ h.M (fun c => h.knobs c k)
  mounted : h.kit.Mounted h.j U (h.metric x) (h.z x) s
  onto : Function.Surjective (fderiv ℝ h.d x)

structure Screen (G : Params h.B → h.Space) (p : Page) (U : Set (V 4)) (s : Program) : Prop
    extends h.Base (G (p,0)) U s where
  board : ∀ r, .row r ∈ h.B ↔ r ∈ h.j.rows
  fine : Fine (p,0) G
  pin : ∀ᶠ q in 𝓝 (p,0), h.d (G q) = 0
  pay : ∀ᶠ q in 𝓝 (p,0), ∀ r (hr : .row r ∈ h.B), h.eval (G q) r = q.2 ⟨_,hr⟩

/-- Other releases have negligible mixed signal. -/
def Change {B : Finset Stab.Meter} (q : HC (Params B)) :=
  ∀ j : B, (∀ r, j.1 ≠ .row r) → Dim (coef duo (q.2 j))

structure Trial (G : Params h.B → h.Space) (p : Page) (q : HC (Params h.B))
    (v : HC h.Space) : Prop where
  match' : Match duo v (G q)
  reg : Regular duo v
  root : Ev (vertex ∅ v = G (p,0))
  change : Change q

structure Extra (G : Params h.B → h.Space) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Params h.B → E) (p : Page) (q : HC (Params h.B)) (v : HC (h.Space × E)) : Prop where
  trial : h.Trial G p q v.1
  match' : Match duo v.2 (g q)
  reg : Regular duo v.2
  root : Ev (vertex ∅ v.2 = g (p,0))

lemma metric_cd : ContDiff ℝ h.M (fun z : h.Space × V 4 => h.metric z.1 z.2) :=
  (Tensor.met_cd _ _).comp (contDiff_fst.fst.prodMk contDiff_snd)

variable {h} {x : h.Space} {U : Set (V 4)} {s : Program}

namespace Base

lemma d_zero (hx : h.Base x U s) : h.d x = 0 :=
  funext fun n => hx.mounted.calibrated.zero n n.property

lemma eval_zero (hx : h.Base x U s) {r} (hr : r ∈ h.j.rows) : h.eval x r = 0 :=
  hx.mounted.calibrated.rows r hr

lemma z_cd (hx : h.Base x U s) (k) : ContDiff ℝ h.M (fun v => h.z v k) :=
  (hx.knobs k).comp contDiff_snd

lemma path (hx : h.Base x U s) : MetricPath h.j h.M U h.metric x where
  cd _ _ := h.metric_cd.contDiffAt
  sliced y hy := (((h.metric_cd.continuous.tendsto (x,y)).eventually
    (hx.sliced y hy).eventually_symm)).mono fun v d => d (v.1.1.shape.symm _)
  periodic := .of_forall fun v => congrFun v.1.shape.period

lemma regular (hx : h.Base x U s) {y} (hy : y ∈ U) : Bichar.Regular (h.metric x) y :=
  ⟨x.1.cd.contDiffAt.of_le (by exact_mod_cast (by unfold M; omega : 2 ≤ h.M)),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hx.path.sliced y hy)⟩

lemma tendsMetric (hx : h.Base x U s) {ι : Type} {l : Filter ι} {v : ι → h.Space}
    (hv : Tendsto v l (𝓝 x)) :
    TendsMetric h.j h.M U l (fun i => h.metric (v i)) (h.metric x) where
  base _ hy := hx.regular hy
  sliced y hy := (Tendsto.prodMk_nhds (hv.comp tendsto_fst) tendsto_snd).eventually
    (hx.path.sliced y hy)
  periodic := congrFun x.1.shape.period
  eventuallyPeriodic := .of_forall fun i => congrFun (v i).1.shape.period
  tends y _ := by
    have d : TendsCAt h.M l (fun i y => (v i,y)) (fun y => (x,y)) y :=
      (tendsCAt_const hv).prodMk contDiffAt_id.tendsCAt
    exact d.andThen h.metric_cd.contDiffAt.tendsCAt

variable [MarkAPI]

lemma run (hx : h.Base x U s) :
    h.kit.Execution h.j 20 U (⊥ : Filter Unit) (fun _ => h.metric) h.metric (fun _ => h.z) h.z
      (fun _ => 0) 0 x :=
  MarkAPI.execute_path hx.works hx.mounted.accepts
    ((hx.path.mono interior_subset).of_le (by unfold M; omega))
    (fun k _ => (hx.z_cd k).contDiffAt.of_le (Nat.cast_le.mpr (by unfold M; omega)))

lemma d_cd (hx : h.Base x U s) :
    ContDiffAt ℝ (20 + h.j.depth + 20 : ℕ) h.d x :=
  contDiffAt_pi.mpr fun n => (hx.run.detunePlot.detune n n.property).contDiffAt

lemma sample_cd (hx : h.Base x U s) :
    TendsSampleAt h.j (20 + h.j.depth) (⊥ : Filter Unit) (fun _ => h.sample) h.sample x :=
  hx.run.sample_more (fun k _ =>
    ((hx.z_cd k).contDiffAt.of_le (Nat.cast_le.mpr (by
      unfold M; have := h.j.loss_bound; omega))).tendsCAt)

lemma eval_cd (hx : h.Base x U s) {r} (hr : r ∈ h.j.rows) :
    ContDiffAt ℝ 20 (fun v => h.eval v r) x := by
  have e := hx.run.eval (v := fun _ _ => 0) (v₀ := fun _ => 0)
    (fun _ _ => contDiffAt_const.tendsCAt) hr
  exact e.contDiffAt

lemma tax_cd (hx : h.Base x U s) (w : h.Fees) :
    ContDiffAt ℝ 20 (h.tax w) x :=
  ContDiffAt.sum fun r _ => contDiffAt_const.mul (hx.eval_cd r.property)

lemma privacy (hx : h.Base x U s) (W : Set Socket) :
    ∀ᶠ v in 𝓝 x, Quiet h.j s W (h.metric x) (h.metric v) →
      h.kit.Private h.j W (h.metric x) (h.metric v) (h.z x) := by
  refine (eventually_inf_principal (s := {v | Quiet h.j s W (h.metric x) (h.metric v)})).mp ?_
  apply MarkAPI.privacy hx.works hx.mounted
  · exact (((hx.tendsMetric (tendsto_id.mono_left inf_le_left)).of_le (by unfold M; omega)).mono
      interior_subset)
  · exact eventually_inf_principal.mpr (.of_forall fun _ h => h)

lemma pinned_near (hx : h.Base x U s) :
    ∀ᶠ v in 𝓝 x, h.d v = 0 → ∀ n ∈ h.j.c.nodes, ((h.scan v).cell n).Pinned h.j.P (h.metric v) := by
  filter_upwards [hx.run.accepts] with v a
  exact fun e n hn => ⟨a.valid.cell n hn,congrFun e ⟨n,hn⟩,a.periodic⟩

end Base

variable {G : Params h.B → h.Space} {p : Page} {q : HC (Params h.B)} {v : HC h.Space}

lemma Trial.eventually (t : h.Trial G p q v) {P : h.Space → Prop}
    (near : ∀ᶠ v in 𝓝 (G (p,0)), P v) : Ev (OnCube duo (P v)) := by
  refine ev_cube.mpr fun b hb => ?_
  have c := (t.reg.close_vertex hb).trans (.of_ev t.root)
  exact (show Ev (P (vertex b v)) from c.tendsto.eventually near)

lemma Screen.cut (b : h.Screen G p U s) (a : Path (p,0) q)
    (change : Change q)
    {S : Set (V 4)}
    (faint : DimField h.j.P h.M duo (h.metric (G (p,0))) S (h.metric (G q))) :
    ∃ w : HC h.Fields, h.Trial G p q (w,(G q).2) ∧
      Tube duo (h.metric (G (p,0))) S w.met := by
  obtain ⟨w,m,r,tube⟩ := faint.cut
  simp only [metric,capture_met] at m
  refine ⟨w,⟨m.pair .rfl,r.pair (a.regular b.fine).snd,?_,change⟩,tube⟩
  filter_upwards [tube.root,a.root] with _ e e'
  exact Prod.ext (Tensor.ext e) (congrArg (fun x => (G x).2) e')

namespace Screen

/-- Weights for the active rows extracted from the full covector. -/
def fees (b : h.Screen G p U s) (w : Rel h.B →L[ℝ] ℝ) : h.Fees :=
  fun r => w (Pi.single ⟨.row r,(b.board _).mpr r.property⟩ 1)

lemma fees_gap (b : h.Screen G p U s) (a : Path (p,0) q) (change : Change q)
    (w : Rel h.B →L[ℝ] ℝ) :
    Dim (coef duo (w q.2 - h.tax (b.fees w) (G q))) := by
  let j (r : h.j.rows) : h.B := ⟨.row r,(b.board _).mpr r.property⟩
  let L : Rel h.B →ₗ[ℝ] ℝ :=
    w.toLinearMap - ∑ r, (b.fees w r) • LinearMap.proj (j r)
  have eq (c) : L c = w c - ∑ r, b.fees w r * c (j r) := by
    simp [L,LinearMap.sum_apply]
  have jl (r : h.j.rows) : L (Pi.single (j r) 1) = 0 := by
    rw [eq]
    have inj : Function.Injective j := by intro r t e; simpa [j] using e
    simp only [Pi.single_apply,inj.eq_iff]
    simp [fees,j]
  have expand (c) : L c = ∑ i, c i * L (Pi.single i 1) := by
    have v : c = ∑ i, c i • Pi.single i 1 := by
      ext; simp [Pi.single_apply]
    nth_rw 1 [v]
    simp
  have d : Dim (L (coef duo q.2)) := by
    refine (Dim.sum Finset.univ (fun i => coef duo q.2 i * L (Pi.single i 1)) ?_).congr
      (.of_forall (expand _).symm)
    intro i _
    by_cases k : ∀ r, i.1 ≠ .row r
    · exact Dim.mul ((change i k).congr (.of_forall (coef_map duo (LinearMap.proj i) q.2))) (.const _)
    push Not at k
    obtain ⟨r,e⟩ := k
    obtain ⟨r,rfl⟩ : ∃ r, i = j r :=
      ⟨⟨r,(b.board r).mp (e ▸ i.property)⟩,Subtype.ext e⟩
    simpa only [jl,mul_zero] using Dim.zero
  refine d.congr ?_
  filter_upwards [a.eventually b.pay] with _ pay
  rw [← coef_map]
  apply coef_congr
  intro i hi
  rw [eq,tax]
  congr 1
  exact Finset.sum_congr rfl fun r _ => congrArg _ (pay hi r (j r).property).symm

variable [MarkAPI]
  {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {a : A} {I : Type} {l : Filter I} [l.NeBot] {x : I → Page} {y : I → A}

/-- Deficiency with an extra tested parameter (which can depend on
the auxiliaries). -/
theorem rule_extra (b : h.Screen G p U s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {g : Params h.B → E} (hg : Fine (p,0) g)
    {j : E × A → E'} (dj : ContDiffAt ℝ 3 j (g (p,0),a))
    {F : (h.Space × E') × A → D}
    (df : ContDiffAt ℝ 3 F ((G (p,0),j (g (p,0),a)),a))
    (hd : Module.finrank ℝ A < Module.finrank ℝ D)
    (hp : Tendsto x l (𝓝 p)) (ha : Tendsto y l (𝓝 a)) (hr : Tendsto x l (residual Page))
    (hz : ∀ᶠ i in l, F ((G (x i,0),j (g (x i,0),y i)), y i) = 0) :
    ∃ L : D →L[ℝ] ℝ, L ≠ 0 ∧ ∃ w : h.Fees,
      Rule (p,0) (h.Extra G (fun q => j (g q,a)) p)
        (fun v => Dim (coef duo (L (F (v,a)) + h.tax w v.1))) := by
  let f (z : (h.Space × E) × A) := F ((z.1.1,j (z.1.2,z.2)),z.2)
  have dh : ContDiffAt ℝ 3 f ((G (p,0),g (p,0)),a) := by
    unfold f; fun_prop
  obtain ⟨L,ne,w,r⟩ := Generic.rule (b.fine.pair hg) dh hd hp ha hr hz
  let t := h.tax (b.fees w)
  let u (v : h.Space × E') := L (F (v,a)) + t v.1
  have dt : ContDiffAt ℝ 3 t (G (p,0)) := (b.toBase.tax_cd _).of_le (by decide)
  let V (q) := (G q,j (g q,a))
  have du : ContDiffAt ℝ 3 u (V (p,0)) := by unfold u V; fun_prop
  refine ⟨L,ne,b.fees w,r.transfer (fun q path v e => ⟨q,rfl,?_⟩)⟩
  have m : Match duo (V q) v := (e.trial.match'.pair e.match').symm
  have mv : Match duo (u (V q)) (u v) :=
    m.smooth (e.trial.reg.pair e.reg) ((Close.of_ev e.trial.root).pair (.of_ev e.root))
      (du.of_le (by rw [card_duo]; rfl))
  have c := mv duo (by rfl)
  have gap := b.fees_gap path e.trial.change w
  suffices eq : Ev (coef duo (L (f ((G q,g q),a)) + w q.2) =
      coef duo (u (V q)) + coef duo (w q.2 - t (G q))) by
    constructor
    · intro d
      exact ((Dim.close d c).add gap).congr (eq.mono Eq.symm)
    · intro d
      exact Dim.close ((d.sub gap).congr (eq.mono fun h => sub_eq_iff_eq_add.mpr h)) c.symm
  refine .of_forall ?_
  intro
  simp only [u,V,f,coef_add,coef_sub]
  abel

/-- Deficiency on trials. The testing constraints can be local on
the family. No uniformity of their definition over other families is
required. -/
theorem rule (b : h.Screen G p U s)
    {F : h.Space × A → D}
    (df : ContDiffAt ℝ 3 F (G (p,0),a))
    (hd : Module.finrank ℝ A < Module.finrank ℝ D)
    (hp : Tendsto x l (𝓝 p)) (ha : Tendsto y l (𝓝 a)) (hr : Tendsto x l (residual Page))
    (hz : ∀ᶠ i in l, F (G (x i,0), y i) = 0) :
    ∃ L : D →L[ℝ] ℝ, L ≠ 0 ∧ ∃ w : h.Fees,
      Rule (p,0) (h.Trial G p)
        (fun v => Dim (coef duo (L (F (v,a)) + h.tax w v))) := by
  obtain ⟨L,ne,w,r⟩ := b.rule_extra (j := Prod.fst)
    (F := fun z => F (z.1.1,z.2)) b.fine contDiffAt_fst (by fun_prop) hd hp ha hr hz
  exact ⟨L,ne,w,r.transfer fun _ _ v t => ⟨(v,v),⟨t,t.match',t.reg,t.root⟩,Iff.rfl⟩⟩

end Screen

namespace Base

lemma retract [MarkAPI] (hx : h.Base x U s) :
    ∃ r : h.Space → h.Space, ContDiffAt ℝ (20 + h.j.depth + 20 : ℕ) r x ∧
      ∀ᶠ v in 𝓝 x, h.d (r v) = 0 ∧ (h.d v = 0 → r v = v) := by
  let D := fderiv ℝ h.d x
  obtain ⟨k,e⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hx.onto)
  let K := k.toContinuousLinearMap
  let F (z : h.Space × h.Det) := h.d (z.1 + K z.2)
  have eq : x + K 0 = x := by simp
  have cd : ContDiffAt ℝ (20 + h.j.depth + 20 : ℕ) h.d (x + K 0) := by rw [eq]; exact hx.d_cd
  have d : ContDiffAt ℝ (20 + h.j.depth + 20 : ℕ) F (x,0) :=
    cd.comp (f := fun z => z.1 + K z.2) (x,0) (by fun_prop)
  have ff : F (x,0) = 0 := by simp [F,hx.d_zero]
  have le : (1 : WithTop ℕ∞) ≤ (20 + h.j.depth + 20 : ℕ) := by norm_cast; omega
  have der := ((cd.of_le le).differentiableAt_one.hasFDerivAt.comp 0
    (K.hasFDerivAt.const_add x)).fderiv
  have di : (fderiv ℝ (fun v => F (x,v)) 0).IsInvertible := by
    rw [show fderiv ℝ (fun v => F (x,v)) 0 = _ from der,eq]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,DFunLike.ext _ _ fun y => (DFunLike.congr_fun e y).symm⟩
  obtain ⟨_,g,dg,_,_,gg,_,ug⟩ := TendsCAt.exists_implicit (l := (⊥ : Filter Unit))
    d.tendsCAt le ff di
  refine ⟨fun v => v + K (g v), contDiffAt_id.add (K.contDiff.comp_contDiffAt _ dg.contDiffAt), ?_⟩
  filter_upwards [gg,(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ug] with v g uq
  simp only [id_eq] at uq
  exact ⟨g,fun h => by rw [← uq (by simpa [F] using h)]; simp⟩

end Base

end Panel

section Mute

variable {P : ℝ} {M : ℕ}

lemma Shape.sub {f g : Met} (h : Shape P f) (k : Shape P g) : Shape P (f-g) :=
  ⟨fun x => (h.symm x).sub (k.symm x),
    show shift P f - shift P g = f - g by rw [h.period,k.period]⟩

lemma Tame.sub {f g : Hy Met} (h : Tame P M f) (k : Tame P M g) : Tame P M (f-g) where
  shape := (h.shape.and k.shape).mono fun e => e.1.sub e.2
  cd := (h.cd.and k.cd).mono fun e => e.1.sub e.2
  bound x := Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..))
    ((h.cd.and k.cd).mono fun e => jnorm_sub e.1.contDiffAt e.2.contDiffAt))
    ((h.bound x).add (k.bound x))

/-- A probe whose coefficients are tiny except for an allowed change in
the top coefficient. -/
structure Muffled (P : ℝ) (M : ℕ) (s : Finset ℕ) (g : Met) (S : Set (V 4))
    (v : HC Met) (w : Hy Met) : Prop where
  axes : s.Nonempty
  root : Ev (vertex ∅ v = g)
  tame : ∀ t ⊆ s, Tame P (M+1) (coef t v)
  change : Tame P (M+1) w
  tiny : ∀ t ⊂ s, t.Nonempty → Faint M S (coef t v)
  top : Faint M S (coef s v - w)

namespace Muffled

variable {s : Finset ℕ} {g : Met} {S : Set (V 4)} {v : HC Met} {w : Hy Met}

lemma center (h : Muffled P M s g S v w) : (capture P M g).met = g := by
  have q := h.tame ∅ (Finset.empty_subset _)
  simp only [coef_empty] at q
  obtain ⟨_,r,e⟩ := (h.root.and (q.of_le (Nat.le_succ M)).capture.1).exists_point
  rwa [r] at e

/-- If this probe actually zeros a localized observable, the
change must lie in the kernel of its linearization (up to tiny error). -/
lemma mute (h : Muffled P M s g S v w) (d : Met → ℝ)
    (cd : ContDiffAt ℝ (s.card+1 : ℕ) (fun x => d x.met) (capture P M g))
    (mute : ∀ᶠ x in 𝓝 (capture P M g), (∀ y ∈ S, x.met =ᶠ[𝓝 y] g) → d x.met = 0)
    (dv : Ev (OnCube s (d v = 0))) :
    deriv (fun t : ℝ => d (g+t • w)) 0 ≺[poly] 1 := by
  let y : HC Met := rebuild fun t => if t = s then coef t v - w else coef t v
  have ye [UIdx] (t) : coef t y = if t = s then coef t v - w else coef t v := coef_rebuild _ _
  have dfg : DimField P M s g S y := by
    refine ⟨?_,fun t ht => ?_,fun t ht nt => ?_⟩
    · simpa only [← coef_empty,ye,ite_eq_right (Ne.symm h.axes.ne_empty)] using h.root
    · simp only [ye]
      by_cases k : t = s
      · simpa only [ite_eq_left k] using (h.tame t ht).sub h.change
      · simpa only [ite_eq_right k] using h.tame t ht
    · simp only [ye]
      by_cases k : t = s
      · subst t; simpa using h.top
      · simpa only [ite_eq_right k] using h.tiny t (ssubset_of_subset_of_ne ht k) nt
  obtain ⟨z,m,r,tube⟩ := dfg.cut
  let a := capture P M g
  let X : HC (Tensor P M) := capture P M v
  let Y : HC (Tensor P M) := capture P M y
  have ya : Ev (vertex ∅ Y = a) := dfg.root.mono fun h => congrArg _ h
  have za : Ev (vertex ∅ z = a) :=
    tube.root.mono fun e => Tensor.ext (e.trans h.center.symm)
  let f (x : Tensor P M) := d x.met
  have dz : Ev (OnCube s (f z = 0)) := by
    refine ev_cube.mpr fun t ht => ?_
    filter_upwards [tube.agrees,((r.close_vertex ht).trans (.of_ev za)).tendsto.eventually mute]
      with _ agr q using q (@agr ⟨t⟩ ht)
  obtain ⟨xc,xr⟩ := capture_cube fun t ht => (h.tame t ht).of_le (Nat.le_succ M)
  have dx : Ev (OnCube s (f X = 0)) := by
    filter_upwards [dv,xc] with _ dv xc using fun _ i => (congrArg d (xc i)).trans (dv i)
  have mq : Match s (f X) (f Y) :=
    ((Match.of_ev dx).trans (Match.of_ev dz).symm).trans
      (m.smooth dfg.regular (.of_ev ya) cd)
  have mm (t) (ht : t ⊂ s) : Match t X Y := by
    intro u hu
    simp only [X,Y,coef_map,ye,ite_eq_right (ssubset_of_subset_of_ssubset hu ht).ne]
    exact .rfl
  have cp := close_apply_top (f := f) h.axes ((localJ_const cd).move (.of_ev ya))
    xr dfg.regular mm
  have zero : Close (coef s (f X - f Y)) 0 := by
    simpa only [coef_sub,Close,sub_zero] using mq.coeff
  have ww := (h.change.of_le (Nat.le_succ M)).capture
  have diff : DifferentiableAt ℝ f a := cd.differentiableAt (by simp)
  have tiny : Close (deriv (fun t : ℝ => d (g+t • w)) 0) 0 := by
    refine Close.trans (.of_ev ?_) (cp.symm.trans zero)
    filter_upwards [ya, ww.1] with _ ya ww
    change _ = (fderiv ℝ f (vertex ∅ Y)) (coef s (X - Y))
    rw [ya,coef_sub]
    simp only [X,Y,coef_map,ye,↓reduceIte,map_sub,sub_sub_cancel]
    have fe : (fun t : ℝ => d (g + t • w)) = f ∘ fun t => a + t • capture P M w :=
      funext fun t => by simp [f,a,h.center,ww]
    rw [fe]
    apply HasDerivAt.deriv
    refine HasFDerivAt.comp_hasDerivAt _ (by simpa using diff.hasFDerivAt) ?_
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (capture P M w)).const_add a)
  unfold Close at tiny
  simp only [sub_zero] at tiny
  intro bad
  exact tiny (bad.trans (.of_abs_le (.of_forall (by simp))))

end Muffled
end Mute

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
