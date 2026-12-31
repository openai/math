module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Back
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The test space on paths

Realizing the adiabatic argument (PRS I.D.6–7) via the fan calculus.
Here we're generic in the target E of the input paths. We'll use
`E = Pace.Point X Y`; we have a specified family of constant states
(the stationary arc).

* `Base.scene` of slow inputs and their window markings.
* `Base.raw` lens: inputs themselves play (there is a secant test
  at exactly synchronized times).
* `Base.lip`, `Base.smooth_test` pull out required update properties
  from its playing/glowing. `Base.match_test` for verifying mode symbols.
  `Base.history` for verifying exponential asymptotics.
* `Display`: an organization of secant probes for the mode analysis.
  It extracts continuous complex-linear outputs, given the panel tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

open scoped FilterAll

open Ultra

open Pace (Window Cost)

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-! ## Panels built from samples -/

variable {A : Type}

structure Sample (S : Scene A) (a : ℝ) where
  u : Hy (Bool → A)
  s : Hy ℝ
  mark : ∀ b : Bool, S.Mark (u b) s a
  d : Hy ℝ
  pos : Ev (0 < d)
  tiny : d ⇢ 0

variable {S : Scene A} {a : ℝ}

def panel (w : Tri → ℝ) (x : Tri → Sample S a) : Panel S where
  u i := (x i).u
  s i := (x i).s
  a := a
  d i := (x i).d
  w := w
  mark i := (x i).mark
  pos i := (x i).pos
  tiny i := (x i).tiny

def link (i : Tri) : ℝ :=
  if i = 0 then 1 else if i = 1 then -1 else 0

/-- Test comparison: first and second slots. -/
def Sample.compare (x y : Sample S a) : Panel S :=
  panel link (fun i => if i = 0 then x else y)

/-! The repeated-sample case uses `panel link (fun _ => x)`
for better definitional equalities. -/

section link

variable [NormedSpace ℝ E]

lemma Fan.mix_link {p : Fan} (hp : p.w = link) (x : Tri → E) :
    p.mix x = x 0 - x 1 := by
  rw [mix, hp, show link 2 = 0 from rfl, show link 0 = 1 from rfl,
    show link 1 = -1 from rfl, zero_smul, add_zero, one_smul,
    neg_smul, one_smul, sub_eq_add_neg]

lemma Fan.Beam.pass {p : Fan} {x : Hy (Tri → E)} (h : p.Beam x)
    (hp : p.w = link) {v : E} (hv : x 1 ⇢ v) :
    x 0 ⇢ v :=
  hv.of_diffV (h.bal.congr (filter_all _ => Fan.mix_link hp x))

lemma Fan.Beam.of_link {p : Fan} (hp : p.w = link) {x : Hy (Tri → E)}
    (h : ∀ i : Tri, ‖x i‖ ≲ 1) (e : x 0 - x 1 ⇢ 0) : p.Beam x :=
  ⟨h, e.congr (filter_all _ => (Fan.mix_link hp x).symm)⟩

lemma Fan.Beam.of_rep {p : Fan} (hp : p.w = link) {x : Hy E}
    (h : ‖x‖ ≲ 1) : p.Beam (fun _ => x) :=
  .of_link hp (fun _ => h) (by simp only [sub_self]; exact .const _)

lemma Fan.Beam.pass_back {p : Fan} {x : Hy (Tri → E)} (h : p.Beam x)
    (hp : p.w = link) {v : E} (hv : x 0 ⇢ v) :
    x 1 ⇢ v := by
  have hb : x 0 - x 1 ⇢ 0 :=
    h.bal.congr (filter_all _ => Fan.mix_link hp x)
  simpa using hv.sub hb

/-- Compactness extraction on function domains by linked tests. -/
lemma Fan.shadow {p : Fan} (hp : p.w = link)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [FirstCountableTopology K] [ProperSpace E]
    {f : Hy (Tri → C(K, E))}
    (h : ∀ x (t : Hy (Tri → K)), (∀ i : Tri, t i ⇢ x) →
      p.Beam (fun i => f i (t i))) :
    ∃ g, f 0 ⇢ g := by
  apply shadowC
  intro x
  obtain ⟨a,e⟩ := ((h x _ (fun _ => .const x)).b 1).nearV
  refine ⟨a, fun y hy => ?_⟩
  have ht (i : Tri) : (if i = 0 then y else x) ⇢ x := by
    by_cases hi : i = 0
    · simpa [hi]
    · simp only [ite_eq_right hi]; exact .const x
  exact (h x _ ht).pass hp e

end link

/-! ## Path scene -/

structure Base (E : Type) where
  point : ℝ → E
  c : ℝ

namespace Base
open scoped RealArith

variable (B : Base E)

structure Good (x : Hy (ℝ → E)) : Prop where
  cont : Ev (Continuous x)
  frozen : ∀ s : Hy ℝ,
    ∃ a ∈ Icc (-1) 1, Window x s (fun _ => B.point a)

def scene : Scene (ℝ → E) where
  c := B.c
  good := B.Good
  sees x s a := Window x s (fun _ => B.point a)
  covered hx := hx.frozen

/-- Constant path. -/
def still (a : ℝ) : ℝ → E := fun _ => B.point a

lemma still_mark {a : ℝ} (ha : a ∈ Icc (-1) 1) (s : Hy ℝ) :
    B.scene.Mark (B.still a) s a :=
  ⟨⟨ev_const.mpr continuous_const, fun _ => ⟨a,ha,fun _ _ _ => .const _⟩⟩, ha,
    fun _ _ _ => .const _⟩

variable {B} {x y : Hy (ℝ → E)} {s r : Hy ℝ}

lemma eval (h : B.scene.Mark x s a) {t : Hy ℝ} (ht : t ≲ 1) :
    x (s+t) ⇢ B.point a :=
  let ⟨_,he⟩ := ht.nearS
  h.sees _ _ he

lemma eval0 (h : B.scene.Mark x s a) : x s ⇢ B.point a := by
  simpa only [add_zero] using eval h (Bound.const 0)

lemma move (h : B.scene.Mark x s a) (hr : r ≲ 1) :
    B.scene.Mark x (s+r) a :=
  ⟨h.good,h.mem,fun _ _ e => by
    simpa only [add_assoc] using eval h (hr.add e.bS)⟩

lemma mark_at (ha : a ∈ Icc (-1) 1) (h : B.scene.good x)
    (e : x s ⇢ B.point a) : B.scene.Mark x s a := by
  obtain ⟨b,g⟩ := Scene.cover h s
  refine ⟨h, ha, fun t r er => ?_⟩
  rw [e.unique (eval0 g)]
  exact g.sees t r er

variable [NormedSpace ℝ E]

def raw (B : Base E) : Lens B.scene where
  test P := ∀ t : Hy ℝ, t ≲ 1 →
    P.Lit (B.point P.a) (fun i b => P.u i b (P.s i+t))
  flat P _ e _ ht :=
    ⟨fun i b => eval (P.mark i b) ht, Fan.Beam.of_tiny (fun i =>
      (Near.const 0).congr (filter_all _ => by
        rw [¡(e i), sec, sub_self, smul_zero]))⟩

lemma raw_plays (B : Base E) : B.raw.Plays (fun x => x) B.point := by
  intro P p
  exact p.test

/-- Secants with cost also at bounded negative offsets. -/
def Paid (B : Base E) (x y : Hy (ℝ → E)) (s d : Hy ℝ) : Prop :=
  ∀ t : Hy ℝ, After s t → ‖x t - y t‖ ≲ cost B.c s d t

variable {d : Hy ℝ}

lemma Paid.b (h : B.Paid x y s d) (hr : r ≲ 1) :
    ‖sec d (x (s+r)) (y (s+r))‖ ≲ 1 :=
  ((h _ (.add hr)).trans (cost_local _ (by simpa)).1).zoomV

omit [NormedSpace ℝ E] in
lemma Paid.move (h : B.Paid x y s d) {t : Hy ℝ} (ht : After s t) :
    B.Paid x y t (cost B.c s d t) := by
  intro r hr
  simpa only [cost_trans] using h r (ht.trans hr)

omit [NormedSpace ℝ E] in
lemma Paid.mark (h : B.Paid x y s d) (hx : B.scene.good x)
    (hy : B.scene.Mark y s a) (he : d ⇢ 0) :
    B.scene.Mark x s a := by
  refine mark_at hy.mem hx ((eval0 hy).of_diffV ?_)
  have h0 := h s (.of_le (filter_all _ => le_rfl))
  simp only [cost, sub_self, mul_zero, Real.exp_zero, mul_one] at h0
  exact (h0.trans_strict he.tinyS).zeroV

lemma raw_fits {P : Panel B.scene}
    (paid : ∀ i : Tri, B.Paid (P.u i true) (P.u i false) (P.s i) (P.d i))
    (beams : ∀ t : Hy ℝ, t ≲ 1 → P.Beam
      (fun i => sec (P.d i) (P.u i true (P.s i+t)) (P.u i false (P.s i+t)))) :
    B.raw.Fits P where
  test _ ht := ⟨fun i b => eval (P.mark i b) ht, beams _ ht⟩
  future i t ht e := by
    obtain ⟨a,h⟩ := Scene.cover (P.mark i false).good t
    have q := (paid i).move ht
    have g (b : Bool) : B.scene.Mark (P.u i b) t a := by
      cases b
      · exact h
      · exact q.mark (P.mark _ true).good h e
    exact ⟨a, g, fun _ hr => ⟨fun _ b => eval (g b) hr,
      .of_zero rfl (fun _ => q.b hr)⟩⟩

def Paid.sample (h : B.Paid x y s d) (hd : Ev (0 < d)) (he : d ⇢ 0)
    (hx : B.scene.good x) (hy : B.scene.Mark y s a) : Sample B.scene a where
  u b := if b then x else y
  s := s
  d := d
  pos := hd
  tiny := he
  mark b := by
    cases b
    · exact hy
    · exact h.mark hx hy he

lemma paid_fits (q : Sample B.scene a)
    (h : B.Paid (q.u true) (q.u false) q.s q.d) :
    B.raw.Fits (panel link (fun _ => q)) :=
  raw_fits (fun _ => h) (fun _ ht => Fan.Beam.of_rep rfl (h.b ht))

/-! ### Comparing two samples with common input profile -/

def Shape (q : Sample B.scene a) (g : ℝ → E) : Prop :=
  B.Paid (q.u true) (q.u false) q.s q.d ∧
  Window (fun t => sec q.d (q.u true t) (q.u false t)) q.s g

lemma Shape.compare {q q' : Sample B.scene a} {g : ℝ → E}
    (h : Shape q g) (h' : Shape q' g) :
    B.raw.Fits (q.compare q') := by
  let P := q.compare q'
  let v (i : Tri) := if i = 0 then q else q'
  have j (i : Tri) : Shape (v i) g := by
    dsimp only [v]
    split <;> assumption
  refine raw_fits (P := P) (fun i => (j i).1) ?_
  intro t ht
  obtain ⟨_,e⟩ := ht.nearS
  exact .of_link rfl (fun i => (j i).1.b ht)
    ((h.2 _ _ e).diffV (h'.2 _ _ e))

lemma shape_of_cost {g : ℝ → E} (hd : Ev (0 < d))
    (h : Cost B.c x y s d) (gw : Window (fun t => sec d (x t) (y t)) s g) :
    B.Paid x y s d := by
  intro t ht
  rcases ht.split with e|e
  · exact h t e
  obtain ⟨_,he⟩ := e.nearS
  have gh := gw _ _ he
  simp only [add_sub_cancel] at gh
  exact (gh.bV.unzoomV (hd.mono fun he => he.ne')).trans (cost_local _ e).2

/-! ### Clipping -/

def cut (x : ℝ → E) (s t : ℝ) : E := x (max t s)

omit [NormedSpace ℝ E] in
lemma cut_good (hx : B.scene.good x) (s : Hy ℝ) :
    B.scene.good (cut x s) := by
  have hx' : B.Good x := hx
  refine ⟨filter_all _ => (¡hx'.cont).comp (continuous_id.max continuous_const),
    fun r => ?_⟩
  obtain ⟨a,ha⟩ := Scene.cover hx (max r s)
  refine ⟨a,ha.mem,fun t v hv => ?_⟩
  have b : max (r+v) s - max r s ≲ 1 := by
    apply hv.bV.transS
    filter_upwards with i
    simp only [Real.norm_eq_abs]
    simpa using abs_max_sub_max_le_abs (r+v) r s
  simpa [cut] using eval ha b

omit [NormedSpace ℝ E] in
lemma cut_paid (h : Cost B.c x y s d) : B.Paid (cut x s) (cut y s) s d := by
  intro t ht
  by_cases e : Ev (s ≤ t)
  · exact (h t e).congr (filter_all _ => by simp [cut, max_eq_left ¡e])
      (filter_all _ => rfl)
  have h0 := h s (filter_all _ => le_rfl)
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h0
  exact (h0.trans (cost_local _ (ht.split.resolve_left e)).2).congr
    (filter_all _ => by simp [cut, max_eq_right (le_of_not_ge ¡(ev_not.mpr e))])
    (filter_all _ => rfl)

/-! ## Extracting the model tests -/

def Causal (B : Base E) (f : (ℝ → E) → ℝ → F) : Prop :=
  ∀ ⦃x y : Hy (ℝ → E)⦄, B.scene.good x → B.scene.good y →
    ∀ s : Hy ℝ, Ev (∀ t ≥ s, x t = y t) → Ev (f x s = f y s)

variable {f : (ℝ → E) → ℝ → F} {f₀ : ℝ → F}

omit [NormedSpace ℝ E] [NormedAddCommGroup F] in
lemma Causal.eq_cut (hc : B.Causal f) (hx : B.scene.good x)
    (ht : Ev (s ≤ r)) : Ev (f (cut x s) r = f x r) :=
  hc (cut_good hx s) hx r (filter_all _ => fun _ he => by
    rw [cut, max_eq_left ((¡ht).trans he)])

variable [NormedSpace ℝ F]

lemma lip (hc : B.Causal f) (hp : B.raw.Plays f f₀)
    (hx : B.scene.good x) (hy : B.scene.good y)
    (h : Cost B.c x y s d) :
    ‖f x s - f y s‖ ≲ d := by
  by_cases k : 1 ≲ d
  · exact ((hp.b hx s).subV (hp.b hy s)).trans k
  by_cases e : Ev (d = 0)
  · have he := hc hx hy s (by
      refine ev_forall.mpr (fun t => ev_imp.mpr (fun ht => ?_))
      have eq := bound_zero_iff.mp ((h t ht).trans (.of_ev_eq
        (filter_all _ => by simp only [¡e, zero_mul])))
      exact filter_all _ => sub_eq_zero.mp (norm_eq_zero.mp ¡eq))
    exact .of_ev_eq (filter_all _ => by rw [¡e, ¡he, sub_self, norm_zero])
  have h' : Cost B.c x y s |d| := by
    intro t ht
    exact (h t ht).trans ((abs_same _).2.mul .rfl)
  obtain ⟨_,g⟩ := Scene.cover (cut_good hy s) s
  let q := (cut_paid h').sample
    (filter_all _ => abs_pos.mpr ¡(ev_not.mpr e))
    (((abs_same _).1.trans_strict k).zeroS)
    (cut_good hx s) g
  have hh : ‖f (cut x s) s - f (cut y s) s‖ ≲ |d| :=
    (hp.here (paid_fits q (cut_paid h'))).diff 0
  exact (hh.trans (abs_same _).1).congr
    (filter_all _ => by rw [¡(hc.eq_cut hx (s := s) (filter_all _ => le_rfl)),
      ¡(hc.eq_cut hy (s := s) (filter_all _ => le_rfl))]) (filter_all _ => rfl)

lemma smooth_test (hc : B.Causal f) (hp : B.raw.Glows f f₀)
    (sh : ∀ P : Panel B.scene, B.raw.Fits P → P.w = link →
      ∃ v, sec (P.d 0) (f (P.u 0 true) (P.s 0)) (f (P.u 0 false) (P.s 0)) ⇢ v)
    (hx : B.scene.good x) (hy : B.scene.good y)
    (hd : Ev (0 < d)) (he : d ≺ 1) (h : Cost B.c x y s d) :
    ∃ v, ∀ t : Hy ℝ, Ev (s ≤ t) → t-s ≺ 1 → sec d (f x t) (f y t) ⇢ v := by
  obtain ⟨_,g⟩ := Scene.cover (cut_good hy s) s
  let q := (cut_paid h).sample hd he.zeroS (cut_good hx s) g
  have p := paid_fits q (cut_paid h)
  obtain ⟨v,hv⟩ := sh _ p rfl
  change sec d (f (cut x s) s) (f (cut y s) s) ⇢ v at hv
  refine ⟨v, fun t ht hr => ?_⟩
  have e (i : Tri) : (if i = 1 then t-s else 0) ⇢ 0 := by
    by_cases hi : i = 1
    · simpa only [ite_eq_left hi] using hr.zeroS
    · simp only [ite_eq_right hi]; exact .const _
  have H : sec d (f (cut x s) (s+(t-s))) (f (cut y s) (s+(t-s))) ⇢ v :=
    (hp p _ e).beam.pass_back rfl (show
      sec d (f (cut x s) (s+0)) (f (cut y s) (s+0)) ⇢ v by simpa)
  exact H.congr (filter_all _ => by rw [add_sub_cancel, ¡(hc.eq_cut hx ht), ¡(hc.eq_cut hy ht)])

lemma match_test (hp : B.raw.Plays f f₀)
    (hx : B.scene.good x) (hy : B.scene.Mark y s a)
    (hd : Ev (0 < d)) (he : d ≺ 1) (h : Cost B.c x y s d)
    {g : ℝ → E} (gw : Window (fun t => sec d (x t) (y t)) s g)
    {q : Sample B.scene a} (hq : Shape q g)
    {v : F} (hv : sec q.d (f (q.u true) q.s) (f (q.u false) q.s) ⇢ v) :
    sec d (f x s) (f y s) ⇢ v :=
  let h1 := shape_of_cost hd h gw
  let hs : Shape (h1.sample hd he.zeroS hx hy) g := ⟨h1,gw⟩
  (hp.here (hs.compare hq)).beam.pass rfl hv

/-! ### Exponential past comparison -/

omit [NormedSpace ℝ E] in
/-- Transfer an exponential comparison to other observations.
`goal s δ` is typically a uniform error estimate with tolerance δ.
It suffices to show it if there is a much smaller scale d passing
the cost test (`Paid`); then use `paid_fits` to invoke a panel test. -/
lemma history (hc : 0 < B.c) (hx : B.scene.good x) (hy : B.scene.good y)
    (early : Ev (∃ b : ℝ, 0 < b ∧ ∀ᶠ s in atBot, ‖x s - y s‖ ≤ Real.exp (b*s)))
    (goal : Hy (ℝ → ℝ → Prop))
    (hg : ∀ s d δ : Hy ℝ, Ev (0 < d) → Ev (0 < δ) → δ ⇢ 0 → d ≺ δ →
      B.Paid x y s d → Ev (goal s δ)) :
    Ev (∃ b : ℝ, 0 < b ∧ ∀ᶠ s in atBot, goal s (Real.exp (b*s))) := by
  obtain ⟨b,hb⟩ := ev_exists.mp early
  let v : Hy ℝ := min b B.c / 4
  have vp : Ev (0 < v) := filter_all _ =>
    div_pos (lt_min ¡hb.left hc) (by norm_num)
  refine ev_exists.mpr ⟨v, vp.and ?_⟩
  by_contra bad
  obtain ⟨η,hη⟩ := exists_near (𝓝[>] (0:ℝ))
  have e : Ev (∃ s, s ≤ 0 ∧ Real.exp (v*s) ≤ η ∧
      (∀ t ≤ s/2, ‖x t - y t‖ ≤ Real.exp (b*t)) ∧ ¬goal s (Real.exp (v*s))) := by
    filter_upwards [ev_not.mpr bad, vp, hb.right, hη.mem_of_within]
      with i bad vpos early ηpos
    by_contra none
    apply bad
    have lim : Tendsto (fun s => Real.exp (v*s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot vpos)
    obtain ⟨r,hr⟩ := eventually_atBot.mp early
    filter_upwards [lim.eventually (gt_mem_nhds ηpos), eventually_le_atBot 0,
      eventually_le_atBot (2*r)] with s hs hs0 hs'
    by_contra h
    exact none ⟨s, hs0, hs.le, (fun t ht => hr _ (by rarith [ht,hs'])), h⟩
  obtain ⟨s,hs⟩ := ev_exists.mp e
  have ew : Real.exp (v*s) ⇢ 0 :=
    hη.of_within.squeezeV (filter_all _ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (¡hs).2.1)
  let d : Hy ℝ := Real.exp (2*(v*s))
  have dw : d ≺ Real.exp (v*s) := by
    simpa only [d, two_mul, Real.exp_add, one_mul] using
      ew.tinyS.mul_bound (.refl (Real.exp (v*s))) (filter_all _ => (Real.exp_pos _).ne')
  suffices p : B.Paid x y s d from
    ev_not.mp hs.right.right.right
      (hg s d _ (filter_all _ => Real.exp_pos _) (filter_all _ => Real.exp_pos _) ew dw p)
  intro t ht
  by_cases he : Ev (t ≤ s / 2)
  · have low : d ≲ cost B.c s d t := by
      rcases ht.split with h|h
      · exact .of_le (filter_all _ => (Real.exp_pos _).le)
          (filter_all _ => le_mul_of_one_le_right (Real.exp_pos _).le
            (Real.one_le_exp_iff.mpr (mul_nonneg hc.le (sub_nonneg.mpr ¡h))))
      · exact (cost_local _ h).2
    apply low.transV
    filter_upwards [he, hb.left, hs] with i h hp hs
    refine (hs.2.2.1 t h).trans (Real.exp_le_exp.mpr ?_)
    have le : 4*v ≤ b := by dsimp [v]; rarith [min_le_left b B.c]
    rarith [h * hp, le * (neg_nonneg.mpr hs.1)]
  · obtain ⟨_,e1⟩ := Scene.cover hx t
    obtain ⟨_,e2⟩ := Scene.cover hy t
    apply ((eval0 e1).bV.subV (eval0 e2).bV).trans
    apply Bound.of_le (ev_const.mpr zero_le_one)
    filter_upwards [ev_not.mpr he, hs.left] with i hi hs
    have le : 4*v ≤ B.c := by dsimp [v]; rarith [min_le_right b B.c]
    unfold cost d
    rw [← Real.exp_add, Real.one_le_exp_iff]
    rarith [(lt_of_not_ge hi) * hc, le * (neg_nonneg.mpr hs)]

end Base

/-! ## Extracting mode responses

We only take real secants. Mode computations can be arranged in
terms of complex amplitudes: we extract responses by two tests
related by a quarter turn, then they hold for arbitrary phase. -/

open Complex (I)

/-- Real view of a complex amplitude space. -/
structure View (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  rp : X →L[ℝ] E
  put : E →L[ℝ] X
  left : ∀ x, rp (put x) = x
  cross : ∀ x, rp (I • put x) = 0
  right : ∀ z, put (rp z) + I • put (rp (-I • z)) = z

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

namespace View

variable (V : View E X)

def ip (z : X) : E := V.rp (-I • z)

def pair (z : X) : E × E := (V.rp z, V.ip z)

def join (x : E × E) : X := V.put x.1 + I • V.put x.2

lemma continuous_join : Continuous V.join :=
  (V.put.continuous.comp continuous_fst).add
    (continuous_const.smul (V.put.continuous.comp continuous_snd))

lemma rp_join (x : E × E) : V.rp (V.join x) = x.1 := by
  rw [join, map_add, V.left, V.cross, add_zero]

lemma ip_join (x : E × E) : V.ip (V.join x) = x.2 := by
  rw [ip, join, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
    one_smul, map_add, V.left, neg_smul, map_neg, V.cross, neg_zero, zero_add]

def equiv : X ≃ₗ[ℝ] (E × E) where
  toFun := V.pair
  invFun := V.join
  left_inv := V.right
  right_inv x := Prod.ext (V.rp_join x) (V.ip_join x)
  map_add' x y := by simp [pair, ip, smul_add]
  map_smul' r x := by simp [pair, ip, smul_comm (-I) r]

lemma ext {x y : X} (hr : V.rp x = V.rp y) (hi : V.ip x = V.ip y) : x = y :=
  V.equiv.injective (Prod.ext hr hi)

lemma ext' {x y : X} (h : ∀ z : ℂ, V.rp (z • x) = V.rp (z • y)) : x = y :=
  V.ext (by simpa only [one_smul] using h 1) (h _)

lemma smul_read (z : ℂ) (x : X) :
    V.rp (z • x) = z.re • V.rp x - z.im • V.ip x := by
  conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul,
    Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul]
  rw [ip, neg_smul, map_neg, smul_neg, sub_neg_eq_add]

lemma wave_read (lam : ℂ) (x : X) (z : ℂ) (t : ℝ) :
    Pace.wave lam (V.pair x) z t = V.rp ((z * osc lam t) • x) :=
  (V.smul_read ..).symm

/-- Reconstitute both components of the response. -/
lemma xp_join (z : ℂ) (x y : E) :
    V.rp (z • V.join (x,y)) = z.re • x - z.im • y := by
  rw [V.smul_read, V.rp_join, V.ip_join]

def scalar : View ℝ ℂ where
  rp := Complex.reCLM
  put := Complex.ofRealCLM
  left _ := Complex.ofReal_re _
  cross x := by
    change (I * (x:ℂ)).re = 0
    simp
  right z := by
    change (z.re:ℂ) + I * ((-I * z).re:ℂ) = z
    apply Complex.ext <;> simp

def prod (W : View F Y) : View (E × F) (X × Y) where
  rp := V.rp.prodMap W.rp
  put := V.put.prodMap W.put
  left x := Prod.ext (V.left x.1) (W.left x.2)
  cross x := Prod.ext (V.cross x.1) (W.cross x.2)
  right z := Prod.ext (V.right z.1) (W.right z.2)

def contMap (K : Type) [TopologicalSpace K] [CompactSpace K] :
    View C(K, E) C(K, X) where
  rp := V.rp.compLeftContinuous ℝ K
  put := V.put.compLeftContinuous ℝ K
  left x := ContinuousMap.ext fun t => V.left (x t)
  cross x := ContinuousMap.ext fun t => V.cross (x t)
  right z := ContinuousMap.ext fun t => V.right (z t)

open scoped BoundedContinuousFunction in
def bounded (K : Type) [TopologicalSpace K] : View (K →ᵇ E) (K →ᵇ X) where
  rp := V.rp.compLeftContinuousBounded K
  put := V.put.compLeftContinuousBounded K
  left x := BoundedContinuousFunction.ext fun t => V.left (x t)
  cross x := BoundedContinuousFunction.ext fun t => V.cross (x t)
  right z := BoundedContinuousFunction.ext fun t => V.right (z t)

end View

/-- Experiments around one station, at a mode lam. Z is the space
of raw complex amplitudes; the real-linear map `read` extracts
a perturbation (including passage to the real part).
We can use a mode that grows in the past: cut at one large
negative time. No support restriction on
trials. Allow even unlimited amplitudes: only the normalization
scale will depend on the amplitude, to stay among slow trials. -/
structure Bench (B : Base E) (a : ℝ) (lam : ℂ)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z] where
  read : Z →L[ℝ] E
  cut : Hy ℝ
  eps : Hy ℝ
  mem : a ∈ Icc (-1) 1
  right : 0 ≤ lam.re
  far : Near atBot cut
  tiny : Near (𝓝[>] (0:ℝ)) eps

variable {B : Base E} {lam : ℂ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

namespace Bench

def make (B : Base E) (ha : a ∈ Icc (-1) 1) (hl : 0 ≤ lam.re) (read : Z →L[ℝ] E) :
    Bench B a lam Z where
  read := read
  cut := (exists_near (atBot (α := ℝ))).choose
  eps := (exists_near (𝓝[>] (0:ℝ))).choose
  mem := ha
  right := hl
  far := (exists_near (atBot (α := ℝ))).choose_spec
  tiny := (exists_near (𝓝[>] (0:ℝ))).choose_spec

variable (b : Bench B a lam Z)

def d [UIdx] (z : Z) : ℝ :=
  b.eps / (1 + ‖osc lam b.cut‖ * ‖z‖)

def probe [UIdx] (z : Z) (s : ℝ) : E :=
  B.point a + b.d z • b.read (osc lam (max s b.cut) • z)

lemma pos (z : Hy Z) : Ev (0 < b.d z) :=
  filter_all _ => div_pos ¡b.tiny.mem_of_within (by positivity)

lemma small (z : Hy Z) : b.d z ⇢ 0 :=
  b.tiny.of_within.squeezeV (filter_all _ => by
    rw [Real.norm_of_nonneg (¡(b.pos z)).le]
    exact div_le_self (show 0 < b.eps from ¡b.tiny.mem_of_within).le
      (le_add_of_nonneg_right (by positivity)))

lemma mark (z : Hy Z) (s : Hy ℝ) : B.scene.Mark (b.probe z) s a := by
  have h (t : Hy ℝ) : b.probe z t ⇢ B.point a := by
    have h0 : b.d z • (osc lam (max t b.cut) • z) ⇢ 0 := by
      apply b.tiny.of_within.squeezeV
      filter_upwards [b.pos z] with i hi
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hi.le]
      refine (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (osc_le b.right (le_max_right t b.cut))
          (norm_nonneg z)).trans (le_add_of_nonneg_left zero_le_one)) hi.le).trans ?_
      exact (div_mul_cancel₀ _ (by positivity)).le
    simpa only [map_zero, add_zero, probe, map_smul] using
      (Near.const (B.point a)).add (h0.map_nhds b.read.continuous.continuousAt)
  refine ⟨⟨?_, fun _ => ⟨_, b.mem, fun _ _ _ => h _⟩⟩, b.mem, fun _ _ _ => h _⟩
  filter_upwards
  intro i
  unfold probe osc
  fun_prop

def sample (z : Hy Z) (s : Hy ℝ) : Sample B.scene a where
  u j := if j then b.probe z else B.still a
  s := s
  mark j := by
    cases j
    · exact B.still_mark b.mem _
    · exact b.mark z s
  d := b.d z
  pos := b.pos z
  tiny := b.small z

def readout [UIdx] (f : (ℝ → E) → ℝ → F) (z : Z) (s : ℝ) : F :=
  sec (b.d z) (f (b.probe z) s) (f (B.still a) s)

lemma not_cut {s : Hy ℝ} (h : After 0 s) : Ev (b.cut ≤ s) := by
  obtain ⟨c,e⟩ := h
  exact filter_all _ => (¡(b.far.ev (eventually_le_atBot (0+c)))).trans ¡e

lemma formula {s : Hy ℝ} (h : After 0 s) (z : Hy Z) :
    Ev (sec (b.d z) (b.probe z s) (B.still a s) = b.read (osc lam s • z)) :=
  filter_all _ => by
    rw [sec, probe, Base.still, max_eq_left ¡(b.not_cut h), add_sub_cancel_left,
      inv_smul_smul₀ (¡(b.pos z)).ne']

lemma osc_bound (hl : 0 ≤ lam.re) {s : Hy ℝ} (h : After 0 s) :
    ‖osc lam s‖ ≲ 1 := by
  obtain ⟨c,e⟩ := h
  exact (Bound.const _).transV (filter_all _ => osc_le hl ¡e)

lemma paid (hc : 0 < B.c) {z : Hy Z} (hz : ‖z‖ ≲ 1) :
    B.Paid (b.probe z) (B.still a) 0 (b.d z) := by
  intro t ht
  have hb : ‖osc lam t • z‖ ≲ 1 := by
    simp only [norm_smul]
    exact (osc_bound b.right ht).mulLS hz
  have hr : ‖b.read (osc lam t • z)‖ ≲ 1 := by
    simpa using (Bound.const ‖b.read‖).applyV hb
  have he : ‖sec (b.d z) (b.probe z t) (B.still a t)‖ ≲ 1 :=
    hr.congr (filter_all _ => by rw [¡(b.formula ht z)]) (ev_const.mpr rfl)
  refine (he.unzoomV (filter_all _ => (¡(b.pos z)).ne')).trans ?_
  rcases ht.split with h|h
  · exact .of_le (filter_all _ => (¡(b.pos z)).le)
      (filter_all _ => le_mul_of_one_le_right (¡(b.pos z)).le
        (Real.one_le_exp_iff.mpr (mul_nonneg hc.le (sub_nonneg.mpr ¡h))))
  · exact (cost_local _ h).2

lemma shape (hc : 0 < B.c) (z : Z) :
    Base.Shape (b.sample z 0) (fun t => b.read (osc lam t • z)) := by
  refine ⟨b.paid hc (.const _), fun t s e => ?_⟩
  change sec (b.d z) (b.probe z (0+s)) (B.still a (0+s)) ⇢ _
  simp only [zero_add]
  exact (((e.map_nhds (osc_deriv ..).continuousAt).smul (.const z)).map_nhds
    b.read.continuous.continuousAt).congr
      (filter_all _ => (¡(b.formula (.of_sub (by simpa using e.bS)) z)).symm)

def panels (w : Tri → ℝ) (z : Tri → Hy Z) (s : Tri → Hy ℝ) : Panel B.scene :=
  panel w (fun i => b.sample (z i) (s i))

end Bench

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- A display tests for a response from a space of *effective*
amplitudes D, a projection/transform of Z. It suffices for
the effective amplitudes to be densely reachable. -/
structure Display (b : Bench B a lam Z) (L : Lens B.scene)
    (proj : Z →ₗ[ℂ] D) : Prop where
  dense : DenseRange proj
  panels : ∀ (w : Tri → ℝ) (z : Tri → Hy Z) (s : Tri → Hy ℝ),
    (∀ i : Tri, s i ≲ 1) →
    ∀ d : Tri → D,
    (∀ i : Tri, osc lam (s i) • proj (z i) ⇢ d i) →
    w 0 • d 0 + w 1 • d 1 + w 2 • d 2 = 0 →
    L.Fits (b.panels w z s)

/-- Output observable with compact secants under the lens. -/
structure Channel (a : ℝ) (L : Lens B.scene) (f : (ℝ → E) → ℝ → F) : Prop where
  beam : ∀ P : Panel B.scene, P.a = a → L.Fits P →
    P.Beam (fun i => sec (P.d i)
      (f (P.u i true) (P.s i)) (f (P.u i false) (P.s i)))
  compact : ∀ P : Panel B.scene, P.a = a → L.Fits P → P.w = link →
    ∃ v, sec (P.d 0) (f (P.u 0 true) (P.s 0)) (f (P.u 0 false) (P.s 0)) ⇢ v

variable {L : Lens B.scene} {proj : Z →ₗ[ℂ] D} {f : (ℝ → E) → ℝ → F}

omit [NormedSpace ℝ E] in
lemma Lens.Plays.channel [ProperSpace F] {f₀ : ℝ → F} (h : L.Plays f f₀) (a : ℝ) :
    Channel a L f where
  beam _ _ p := (h.here p).beam
  compact _ _ p _ := ((h.here p).beam.b 0).nearV

namespace Bench

/-- Specification of the response from the display: reproducing
all probe secants at finite times, including probes just
*approximating* an effective amplitude. -/
def Reads (b : Bench B a lam Z) (proj : Z →ₗ[ℂ] D) (V : View F Y)
    (f : (ℝ → E) → ℝ → F) (r : D →L[ℂ] Y) : Prop :=
  ∀ (z : Hy Z) (s : Hy ℝ), s ≲ 1 → ∀ d : D,
    osc lam s • proj z ⇢ d → b.readout f z s ⇢ V.rp (r d)

/-- Response (default zero). -/
def resp (b : Bench B a lam Z) (proj : Z →ₗ[ℂ] D) (V : View F Y)
    (f : (ℝ → E) → ℝ → F) : D →L[ℂ] Y := by
  classical
  exact if h : ∃ r, b.Reads proj V f r then h.choose else 0

end Bench

namespace Display

variable {b : Bench B a lam Z}

lemma lift_all (H : Display b L proj) :
    ∃ g : Hy (D → Z), ∀ d (v : Hy D), v ⇢ d → proj (g v) ⇢ d := by
  have e : Ev (∃ g : D → Z, ∀ v, dist v (proj (g v)) < b.eps) := by
    filter_upwards [b.tiny.mem_of_within] with i hi
    choose g hg using fun v => H.dense.exists_dist_lt v hi
    exact ⟨g,hg⟩
  obtain ⟨g,hg⟩ := ev_exists.mp e
  exact ⟨g, fun d v hv => hv.trans_dist
    (b.tiny.of_within.squeezeV (filter_all _ => by
      rw [Real.norm_of_nonneg dist_nonneg]
      exact ((¡hg) v).le))⟩

lemma lift (H : Display b L proj) (d : D) : ∃ z : Hy Z, proj z ⇢ d :=
  let ⟨_,h⟩ := H.lift_all
  ⟨_, h d _ (.const d)⟩

variable (H : Display b L proj) (C : Channel a L f)
include H C

private lemma at0 (d : D) : ∃ x : F, ∀ z : Hy Z, ∀ s : Hy ℝ, s ≲ 1 →
    osc lam s • proj z ⇢ d → b.readout f z s ⇢ x := by
  obtain ⟨v,hv⟩ := H.lift d
  have e : osc lam 0 • proj v ⇢ d := by simpa only [osc_zero, one_smul] using hv
  have mix : link 0 • d + link 1 • d + link 2 • d = 0 := by
    change (1:ℝ) • d + (-1:ℝ) • d + (0:ℝ) • d = 0
    simp
  have p := H.panels link (fun _ => v) (fun _ => 0) (fun _ => .zero) _ (fun _ => e) mix
  obtain ⟨x,hx⟩ := C.compact _ rfl p rfl
  refine ⟨x, fun z s hs hd => ?_⟩
  have q := H.panels link
    (fun i => if i = 0 then z else v)
    (fun i => if i = 0 then s else 0)
    (by
      intro i
      by_cases hi : i = 0
      · simpa only [ite_eq_left hi] using hs
      · simp only [ite_eq_right hi]
        exact .zero)
    (fun _ => d) (by
      intro i
      by_cases hi : i = 0
      · simpa only [ite_eq_left hi] using hd
      · simpa only [ite_eq_right hi] using e)
    mix
  exact (C.beam _ rfl q).pass rfl hx

private lemma linear :
    ∃ r : D →L[ℝ] F, ∀ (z : Hy Z) (s : Hy ℝ), s ≲ 1 → ∀ d : D,
      osc lam s • proj z ⇢ d → b.readout f z s ⇢ r d := by
  choose r hr using H.at0 C
  obtain ⟨g,hg⟩ := H.lift_all
  have e (d : D) (v : Hy D) (hv : v ⇢ d) :
      osc lam 0 • proj (g v) ⇢ d := by simpa [osc_zero] using hg d v hv
  have cr : Continuous r :=
    continuous_shadow (f := fun v => b.readout f (g v) 0)
      (fun d v hv => hr d _ 0 .zero (e d v hv))
  have add (x y : D) : r (x+y) = r x + r y := by
    let d : Tri → D := fun i => if i = 0 then x else if i = 1 then y else x+y
    let w : Tri → ℝ := fun i => if i = 2 then -1 else 1
    have p := H.panels w (fun i => g (d i)) (fun _ => 0) (fun _ => .zero)
      d (fun i => e _ _ (.const (d i)))
      (by change (1:ℝ) • x + (1:ℝ) • y + (-1:ℝ) • (x+y) = 0
          simp only [one_smul, neg_smul, add_neg_cancel])
    have j := (C.beam _ rfl p).eq_of_lim (a := fun i => r (d i))
      (fun i => hr (d i) _ 0 .zero (e _ _ (.const (d i))))
    change (1:ℝ) • r x + (1:ℝ) • r y + (-1:ℝ) • r (x+y) = 0 at j
    rw [one_smul, one_smul, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] at j
    exact j.symm
  exact ⟨(AddMonoidHom.mk' r add).toRealLinearMap cr, fun z s h d => hr d z s h⟩

lemma reads (V : View F Y) : b.Reads proj V f (b.resp proj V f) := by
  obtain ⟨r,hr⟩ := H.linear C
  let R (d : D) := V.join (r d, r (-I • d))
  have e (z : ℂ) (d : D) : V.rp (z • R d) = r (z • d) := by
    rw [V.xp_join]
    conv_rhs => rw [← Complex.re_add_im z, add_smul, mul_smul,
      Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul]
    rw [neg_smul, map_neg, smul_neg, sub_neg_eq_add]
  have ok : ∃ R', b.Reads proj V f R' := by
    let R' : D →L[ℂ] Y :=
      { toFun := R
        map_add' := fun x y => V.ext' (fun z => by
          rw [smul_add, map_add, e, e, e, smul_add, map_add])
        map_smul' := fun c x => V.ext' (fun z => by
          change V.rp (z • R (c • x)) = V.rp (z • c • R x)
          rw [e, smul_smul, smul_smul, e])
        cont := V.continuous_join.comp
          (r.continuous.prodMk (r.continuous.comp (continuous_const.smul continuous_id))) }
    refine ⟨R', fun z s hs d ed => ?_⟩
    change _ ⇢ V.rp (V.join _)
    rw [V.rp_join]
    exact hr _ _ hs d ed
  rw [Bench.resp, dite_eq_left ok]
  exact ok.choose_spec

end Display

lemma compact_shadow {M N : Type} [MetricSpace N] {S : Set M} {r : M → N}
    (g : Hy (M → N)) (h : ∀ x ∈ S, g x ⇢ r x)
    (c : ∀ x : Hy M, Ev (x ∈ S) → ∃ y, g x ⇢ y) :
    IsCompact (closure (r '' S)) := by
  apply IsSeqCompact.isCompact
  intro y hy
  obtain ⟨n,en,hn⟩ := overspill
    (fun n => ∃ x ∈ S, dist (y n) (g x) < 1/(n+1 : ℝ)) (by
      intro k
      obtain ⟨_, ⟨x,hx,rfl⟩, he⟩ := Metric.mem_closure_iff.mp (hy k)
        (1/(k+1 : ℝ)) (by positivity)
      exact ev_exists.mpr ⟨x, (ev_const.mpr hx).and
        (((Near.const _).dist (h x hx)).ev_lt (.const _) he)⟩)
  obtain ⟨x,hx⟩ := ev_exists.mp hn
  obtain ⟨v,e⟩ := c x hx.left
  have hv : y n ⇢ v :=
    e.trans_dist ((en.map tendsto_one_div_add_atTop_nhds_zero_nat).squeezeV
      (filter_all _ => by
        rw [Real.norm_of_nonneg dist_nonneg, dist_comm]
        exact (¡hx.right).le))
  refine ⟨v,hv.closed isClosed_closure (filter_all _ => hy _),
    MapClusterPt.tendsto_subseq (mapClusterPt_iff_frequently.mpr ?_)⟩
  intro s hs he
  exact (ev_not.mp (en.ev he)) (hv.mem hs)

namespace Bench.Reads

variable {b : Bench B a lam Z} {V : View F Y} {r : D →L[ℂ] Y}

lemma window (h : b.Reads proj V f r) {z : Hy Z} {d : D} (hz : proj z ⇢ d)
    {s : Hy ℝ} {t : ℝ} (hs : s ⇢ t) :
    b.readout f z s ⇢ V.rp (osc lam t • r d) := by
  rw [← map_smul]
  exact h z s hs.bS _ ((hs.map_nhds (osc_deriv ..).continuousAt).smul hz)

lemma here (h : b.Reads proj V f r) (z : Z) :
    b.readout f z 0 ⇢ V.rp (r (proj z)) :=
  h z 0 .zero _ (by simp only [osc_zero, one_smul]; exact .const _)

/-- Compactness on bounded *raw* amplitudes. -/
lemma compact (h : b.Reads proj V f r) (hc : 0 < B.c)
    (C : Channel a B.raw f) :
    IsCompactOperator (r.toLinearMap.comp proj) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one).mpr
  apply compact_shadow (fun z =>
    V.join (b.readout f z 0, b.readout f (-I • z) 0))
  · intro z _
    have g := h.here (-I • z)
    rw [map_smul, map_smul] at g
    change _ ⇢ r (proj z)
    have hv := ((h.here z).prodMk g).map_nhds V.continuous_join.continuousAt
    rwa [View.join, V.right] at hv
  · have aux (z : Hy Z) (hz : ‖z‖ ≲ 1) : ∃ x, b.readout f z 0 ⇢ x := by
      have p := Base.paid_fits (b.sample z 0) (b.paid hc hz)
      have out := C.compact _ rfl p rfl
      exact out
    intro z e
    have hz : ‖z‖ ≲ 1 :=
      Bound.rfl.transV (filter_all _ => mem_closedBall_zero_iff.mp ¡e)
    obtain ⟨_,hz1⟩ := aux z hz
    obtain ⟨_,hz2⟩ := aux (-I • z) (by simpa [norm_smul])
    exact ⟨_, (hz1.prodMk hz2).map_nhds V.continuous_join.continuousAt⟩

end Bench.Reads

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
