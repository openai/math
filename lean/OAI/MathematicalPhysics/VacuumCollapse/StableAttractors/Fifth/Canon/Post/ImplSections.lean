module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.ImplOperator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Post.ImplCovariance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

/-!
# Slab jet sections for post-superposition comparison

Concrete arena for the calculation of `Impl.Covariance` (for the proof
guide see `Canon.Compare`):

* differential algebra of all sections of the jet ring on the slab;
* admissibility link: degree zero represented by slow fields,
  degree one by retarded conormal waves;
* the background pair lifted to sections;
* separate link for taking weighted sums, used to pass the source
  certificate identities (with their error estimates) through mesh
  superposition;
* instantiate retarded estimates using `Ret.API`;
* transfer the actual calculation through a plot along its arc;
* apply the algebraic comparison, choosing representatives and
  identifying the result with the comparison of interest.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Post

set_option autoImplicit false
open scoped Price VDom

open ER Ret DualNumber Scale
open scoped Accelerate Reckon.DualCache
open Ep (K)

variable [Epoch]
variable {a p d e : ℝ} {ι : Type}
variable {b δ : ℋ Base} {c : ℋ GFix} {g : ℋ Front}
variable {x : ℋ (X 4)}

abbrev Pt := {x : ℋ (X 4) // Slab x}

/-- A jet-valued section over the slab. All sections are allowed; having
a field as representative is a separate property, as is admissibility.
Likewise the pricing W and cutting are pointwise (`rates`). -/
abbrev Sec := Pt → Germ

abbrev D : Diff (Fin 4) Sec := K.diff4.pi

abbrev W : Worth Sec := (K.jetWorth 1).pi

lemma rates [ladd : Ladder] : Rates W D where
  slope := (slope 1).pi
  cut := by
    obtain ⟨_, _, _, _, _, k⟩ := K.jetCut (ι := Fin 4) 1 (q := q) (by price)
    exact ⟨_, inferInstance, inferInstance, _, _, k.pi⟩

/-! ### Slab interpolation and section prices -/

lemma slab_near (hx : Slab x) (hd : Ep.l ≤ d)
    {y : ℋ (X 4)} (h : K.Fine d (y-x)) : Slab y := by
  have l : 0 < Ep.l := Epoch.tiny_pos _
  refine ⟨World.near hx.1 (by price) h, ?_⟩
  have t : K.Bd (-d) (y 0 - x 0) := h.bd.coord 0
  have u : K.Bd (-Ep.l) (y 0 - x 0) := by vdom [t, hd]
  simpa using u.add hx.2

lemma out_slab (hx : Out x) : Slab x :=
  ⟨hx.1, hx.2.mono (by have hp : 0 < Ep.l := Epoch.tiny_pos _; price)⟩

lemma raise {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}
    (hf : Priced d a f) (hd : d ≤ e) (ha : a ≤ p) : Priced e p f :=
  fun _ hx => ((hf _ hx).kcost hd).kmono ha

def Rep (f : ℋ (X 4 → ℂ)) (z : Sec) : Prop :=
  ∀ x : Pt, K.HasJet x.val f (z x)

lemma Rep.unique {f g : ℋ (X 4 → ℂ)} {z w : Sec}
    (j : Rep f z) (k : Rep g w)
    (h : ∀ x : ℋ (X 4), Slab x → K.Negl (f x - g x)) : z = w :=
  funext fun x => sub_eq_zero.mp (((j x).sub (k x)).unique
    (vanish (slab_near x.property le_rfl)
      (fun _ hy => ⟨_, (j ⟨_, hy⟩).sub (k ⟨_, hy⟩)⟩) h))

/-- Section of a wavefield. -/
def shadow (f : ℋ (WaveField ι)) : ι → Sec :=
  fun i x => Jc x.val f i

/-- Representation, vector version of `Rep`. -/
def Trace (f : ℋ (WaveField ι)) (z : ι → Sec) : Prop :=
  ∀ x : Pt, K.CJ x.val f (evalPi z x)

namespace Trace
variable {f g : ℋ (WaveField ι)} {z w : ι → Sec}

lemma apply (h : Trace f z) (i : ι) : Rep (fun x => f x i) (z i) :=
  fun x => h x i

lemma add (h : Trace f z) (k : Trace g w) : Trace (f+g) (z+w) :=
  fun x i => (h x i).add (k x i)

lemma sub (h : Trace f z) (k : Trace g w) : Trace (f-g) (z-w) :=
  fun x i => (h x i).sub (k x i)

variable [Fintype ι]

lemma of_price (hf : Priced d p f) : Trace f (shadow f) :=
  fun x => CJ.of_sym (hf _ x.property)

lemma cost (h : Trace f z) : W.vec p z ↔ Priced 1 p f :=
  ⟨fun t x hx => (h ⟨x, hx⟩).sym_iff.mpr (fun i => t i ⟨x, hx⟩),
   fun t i x => (h x).sym_iff.mp (t _ x.property) i⟩

lemma bd (h : Trace f z) (t : W.vec p z) (hx : Slab x) : K.Bd p (f x) :=
  ((h.cost.mp t) _ hx).kval

/-- Traces "just see values"; in particular an equation holds for
sections iff, on representatives, it holds within negligible error. -/
lemma eq (j : Trace f z) (k : Trace g w) :
    z = w ↔ ∀ x : ℋ (X 4), Slab x → K.Negl (f x - g x) := by
  constructor
  · rintro rfl x hx p
    have t := j.sub k
    rw [sub_self] at t
    exact t.bd .zero hx
  · exact fun h => funext fun i => (j.apply i).unique (k.apply i)
      (fun x hx p => (h x hx p).coord i)

end Trace

/-! ### Slow and conormal representatives -/

/-- Admissible at grade zero: slow representative on all of World,
so we can use as a coefficient on CM. -/
def Slow (z : Sec) : Prop :=
  ∃ (f : ℋ (X 4 → ℂ)) (a : ℝ), Rep f z ∧
    ∀ x : ℋ (X 4), World x → K.Sym Ep.z a f x

namespace Slow
variable {z w : Sec}

lemma zero : Slow 0 :=
  ⟨0, 0, fun _ => HasJet.zero, fun _ _ => Gauge.Sym.zero⟩

lemma rat (r : ℚ) : Slow (algebraMap ℚ Sec r) :=
  ⟨fun _ => algebraMap ℚ ℂ r, 0, fun _ => HasJet.rat r,
    fun _ _ => Gauge.Sym.kfixed _⟩

lemma add (h : Slow z) (k : Slow w) : Slow (z+w) := by
  obtain ⟨f, a, jf, t⟩ := h
  obtain ⟨g, b, jg, u⟩ := k
  exact ⟨f+g, max a b, fun x => (jf x).add (jg x),
    fun _ hx => ((t _ hx).kmono (le_max_left ..)).add
      ((u _ hx).kmono (le_max_right ..))⟩

lemma mul (h : Slow z) (k : Slow w) : Slow (z*w) := by
  obtain ⟨f, a, jf, t⟩ := h
  obtain ⟨g, b, jg, u⟩ := k
  exact ⟨f*g, a+b, fun x => (jf x).mul (jg x),
    fun _ hx => (t _ hx).kmul (u _ hx)⟩

lemma diff (h : Slow z) (i) : Slow (D i z) := by
  obtain ⟨f, a, jf, t⟩ := h
  exact ⟨pd i f, a+Ep.z, fun x => (jf x).pd i, fun _ hx => (t _ hx).kpd i⟩

end Slow

/-- Admissible at grade one: CM representative (for WKB closure), priced
on the slab at derivative cost e (for `Ret.Sol` and energy).
Slow and Pulse have similar short proofs for closure, except only Slow
forms an algebra; keep explicit below. -/
def Pulse (e d : ℝ) (g : ℋ Front) (z : Sec) : Prop :=
  ∃ (f : ℋ (X 4 → ℂ)) (a : ℝ), Rep f z ∧ Priced e a f ∧ CM d g f

structure Window (e d : ℝ) : Prop where
  fast : Ep.z ≤ e
  slow : Ep.z ≤ d
  cap : e ≤ 1

def twoGrades (w : Window e d) (g : ℋ Front) : MidGrades D D where
  p x _ := Slow x
  q x _ := Pulse e d g x
  p_zero := Slow.zero
  rat := Slow.rat
  p_add := Slow.add
  p_mul := Slow.mul
  p_diff i h := Slow.diff h i
  q_zero := ⟨0, 0, fun _ => HasJet.zero, fun _ _ => Gauge.Sym.zero, CM.zero⟩
  q_add := by
    rintro _ _ _ _ ⟨f, a, jf, t, hf⟩ ⟨k, b, jk, u, hk⟩
    exact ⟨f+k, max a b, fun x => (jf x).add (jk x),
      fun _ hx => ((t _ hx).kmono (le_max_left ..)).add
        ((u _ hx).kmono (le_max_right ..)), hf.add hk⟩
  q_mul := by
    rintro _ _ _ _ ⟨f, a, jf, t⟩ ⟨k, b, jk, u, hk⟩
    exact ⟨f*k, a+b, fun x => (jf x).mul (jk x),
      fun _ hx => ((t _ hx.1).kcost w.fast).kmul (u _ hx),
      hk.coeff (fun _ hx => (t _ hx).kcost w.slow)⟩
  q_diff := by
    rintro _ _ i ⟨f, a, jf, t, hf⟩
    exact ⟨pd i f, a+e, fun x => (jf x).pd i, fun _ hx => (t _ hx).kpd i, hf.pd i⟩

/-- The admissibility self-link. -/
def medium (w : Window e d) (g : ℋ Front) : RateLink 0 D D := (twoGrades w g).link

variable {w : Window e d}

lemma medium_zero {x y : Sec} :
    (medium w g).rel 0 x y ↔ Slow x :=
  (twoGrades w g).link_zero x y

lemma medium_one {x y : Sec} :
    (medium w g).rel 1 x y ↔ Pulse e d g x :=
  (twoGrades w g).link_one x y

lemma Trace.admissible [Fintype ι] {f : ℋ (WaveField ι)} {z : ι → Sec}
    (j : Trace f z) (t : Priced e p f) (h : ∀ i, CM d g (fun y => f y i)) :
    (medium w g).vec 1 z z :=
  fun i => medium_one.mpr ⟨_, p, j.apply i, fun _ hx => (t _ hx).apply i, h i⟩

lemma represent [Fintype ι] {z : ι → Sec} (h : (medium w g).vec 1 z z) :
    ∃ (f : ℋ (WaveField ι)) (a : ℝ),
      Trace f z ∧ Priced e a f ∧ ∀ i, CM d g (fun y => f y i) := by
  choose f a j t hf using fun i => medium_one.mp (h i)
  obtain ⟨p, hp⟩ := (Set.finite_range a).bddAbove
  exact ⟨fun x i => f i x, p, fun x i => j i x, fun _ hx =>
    Gauge.Sym.pi (fun i => (t i _ hx).kmono (hp (Set.mem_range_self i))), hf⟩

/-! ### The two background sheets -/

def sheet (b : ℋ Base) : Sheet Sec :=
  fun i x => Base.germ b x.val i

def state (b δ : ℋ Base) : Sheet Sec[ε] :=
  pairVar (sheet b) (sheet δ)

def vector (c : ℋ GFix) : Four Sec :=
  fun i x => Jr x.val c.v i

def boost (b δ : ℋ Base) (c : ℋ GFix) : Sec :=
  fun x => Js x.val (c.boost b δ)

lemma sheet_good (h : Base.Ok b) : (sheet b).Good :=
  Sheet.good_pi.mpr fun x => (h.lift' x.property.1).good

lemma state_good (h : Base.Ok b) (δ : ℋ Base) : (state b δ).Good :=
  Sheet.good_dual.mpr (sheet_good h)

lemma sheet_adm (h : Base.Sized b p) :
    (medium w g).vec 0 (sheet b) (sheet b) :=
  fun i => medium_zero.mpr ⟨_, p, fun x => h.state_jet x.property.1 i,
    fun _ hx => ((h.state hx).apply i).clm Complex.ofRealCLM⟩

lemma sheet_fields (h : Base.Ok b) :
    (medium w g).Fields (sheet b) (sheet b) := by
  have eval (x : Pt) := (sheet_good h).pi_link K.diff4 x
  refine fields_zero.mpr ⟨sheet_adm h.toSized, ?_, ?_⟩
  · intro i
    refine medium_zero.mpr ⟨_, 0, ?_, fun _ hx =>
      ((h.inv_sym hx).apply i).clm Complex.ofRealCLM⟩
    intro x
    have e : (sheet b).u i x = (Base.germ b x.val).u i := (eval x).u i
    rw [e]
    exact (h.lift' x.property.1).invTen i
  · refine medium_zero.mpr ⟨_, 0, ?_, fun _ hx =>
      (h.normalizer_sym hx).clm Complex.ofRealCLM⟩
    intro x
    have e : (sheet b).r x = (Base.germ b x.val).r := (eval x).r
    rw [e]
    exact (h.lift' x.property.1).r_jet

private def collect (f : Pt → DGerm) : Sec[ε] :=
  ⟨fun x => (f x).fst, fun x => (f x).snd⟩

private lemma dcost {u : DGerm} (h : (dCost d).pay p u) (hd : d ≤ 1) :
    (dCost 1).pay p u :=
  ⟨JBd.cost h.1 hd, JBd.cost h.2 hd⟩

private lemma collect_pay {f : Pt → DGerm} (hd : d ≤ 1)
    (h : ∀ x, (dCost d).pay p (f x)) : (W.dual variationGap).pay p (collect f) :=
  ⟨fun x => (dcost (h x) hd).1, fun x => (dcost (h x) hd).2⟩

variable [ladd : Ladder]
include ladd

private lemma background (h : Clean b δ c) {k : ℋ Base}
    (hm : @k = @δ ∨ @k = (fun [Cur] => c.trim b δ))
    (hk : Base.Sized k p) (hp : p ≤ 1) :
    Background W (medium w g) (state b k) where
  paid := by
    have c : W.vec 1 (sheet k) :=
      fun i x => ((hk.cost x.property.1 (by price)) i).mono hp
    refine Sheet.funded_dual.mpr ⟨Sheet.funded_pi.mpr
      (fun x => h.regular.funded' x.property.1 (by price)),
      fun i => c _, fun i => (c _).mono (by price), (c _).mono (by price),
      fun i => (c _).mono (by price)⟩
  scaled := by
    let s (x : Pt) := Base.duoScale b k x.val
    have sc (x : Pt) := h.scaled' x.property.1 hm
    refine ⟨collect s, collect (fun x => Ring.inverse (s x)), ⟨?_, fun i => ?_⟩,
      collect_pay (by price) (fun x => (sc x).2.1), collect_pay (by price) (fun x => (sc x).2.2)⟩
    · exact TrivSqZeroExt.ext
        (funext fun x => congrArg TrivSqZeroExt.fst (sc x).1.mul)
        (funext fun x => congrArg TrivSqZeroExt.snd (sc x).1.mul)
    · exact TrivSqZeroExt.ext
        (funext fun x => congrArg TrivSqZeroExt.fst ((sc x).1.grad i))
        (funext fun x => congrArg TrivSqZeroExt.snd ((sc x).1.grad i))
  admissible := sheet_fields h.regular.toOk
  variation := sheet_adm hk

private lemma dlow {u : DGerm} (h : (dCost Ep.l).pay (-1.975*Ep.b) u) :
    (dCost 1).pay q u :=
  (dcost h (by price)).mono (by price)

omit ladd in
lemma eval_act (h : Base.Ok b) (v : Four Sec) (l : Sec) (u : Ten Sec) (x : Pt) :
    evalPi ((sheet b).act D v l u) x =
      (Base.germ b x.val).act K.diff4 (evalPi v x) (l x) (evalPi u x) := by
  exact funext ((sheet_good h).pi_link K.diff4 x |>.act
    (RateLink.vec_pi _ _ _) rfl (RateLink.vec_pi _ _ _))

/-- Lift both backgrounds (from `Clean` ≈ analytic `Pair`), using
`Impl.Patch` on each fiber. -/
lemma pair_of_clean (h : Clean b δ c) :
    Pair W (medium w g) (state b δ) (state b (c.trim b δ)) (vector c) (boost b δ c) where
  actual := background h (Or.inl rfl) h.sized (by price)
  canon := background h (Or.inr rfl) h.trim_size (by price)
  chart := by
    refine ⟨Eq.refl (sheet b), funext fun i => funext fun x => ?_,
      fun i => funext fun x => (h.repositions' x.property.1).scale i⟩
    change _ = _ + evalPi ((sheet b).act _ _ _ _) x i
    rw [eval_act h.regular.toOk]
    exact congrFun (h.repositions' x.property.1).metric i
  v_cost := fun i x =>
    let m := ((h.chart.v _ x.property.1).kcost (e := 1) (by price)).kmono (b := 1) (by price)
    (RJ.of_sym m).sym_iff.mp m i
  l_cost := fun x =>
    let m := ((h.boost_ok x.property.1).1.kcost (e := 1) (by price)).kmono (b := 1) (by price)
    (RealJet.of_sym m).sym_iff.mp m
  v_adm := fun i => medium_zero.mpr
    ⟨_, _, fun x => RJ.of_sym (h.chart.v _ x.property.1) i,
      fun _ hx => ((h.chart.v _ hx).apply i).clm Complex.ofRealCLM⟩
  l_adm := medium_zero.mpr
    ⟨_, _, fun x => RealJet.of_sym (h.boost_ok x.property.1).1,
      fun _ hx => (h.boost_ok hx).1.clm Complex.ofRealCLM⟩
  lam := ⟨fun x => (dlow (h.actual' x.property.1).1).1,
          fun x => (dlow (h.actual' x.property.1).1).2⟩
  f := down_vec fun x i => dlow ((h.actual' x.property.1).2.1 i)
  C := by
    refine down_vec fun x => ?_
    rw [down_C K.diff4 (state_good h.regular.toOk _)]
    exact fun i => dlow ((h.actual' x.property.1).2.2.1 i)
  F := by
    refine down_vec fun x => ?_
    rw [down_F K.diff4 (state_good h.regular.toOk _)]
    exact fun i => dlow ((h.actual' x.property.1).2.2.2 i)
  lam_zero := funext fun x => (h.canonical' x.property.1).1
  f_zero := funext fun i => funext fun x => congrFun (h.canonical' x.property.1).2.1 i
  C_zero := by
    refine funext fun i => funext fun x => ?_
    change sndV (down x ((state _ _).C D.onDual)) i = 0
    rw [down_C K.diff4 (state_good h.regular.toOk _)]
    exact congrFun (h.canonical' x.property.1).2.2 i

/-! ### Passing seal errors through the weighted mesh sum -/

namespace Mesh

omit ladd
variable {I : Type} {m : ℋ (Finset I)}

omit [Epoch] in
lemma pd_sum {f : ℋ (I → X 4 → ℂ)} (hw : ℋ (I → ℂ))
    (r : ∀ i : ℋ I, Ev (i ∈ m) → UCAt ⊤ (f i) x) (k : Fin 4) :
    Ev ((pd k fun y => ∑ i ∈ m, hw i * f i y) =ᶠ[nhds x]
      fun y => ∑ i ∈ m, hw i * pd k (f i) y) := by
  evt [UCAt.summands r 1 le_top] with h
  have near : ∀ᶠ y in nhds x, ∀ i ∈ m, CAt 1 (f i) y :=
    (Filter.eventually_all_finset m).mpr fun i hi => (h i hi).ev_nat
  refine near.mono fun y hy => ?_
  exact (pds_sum [k] (f := fun i y => hw i * f i y)
    (fun i hi => contDiffAt_const.mul (hy i hi))).trans (Finset.sum_congr rfl
      (fun i hi => pd_clm k (ContinuousLinearMap.mul ℝ ℂ (hw i)) ((hy i hi).diff le_rfl)))

variable {wt : ℋ (I → ℂ)}

abbrev Node (m : ℋ (Finset I)) := {i : ℋ I // Ev (i ∈ m)}

/-- Grade-one relation: `y` represented by a weighted sum of
representatives for `z`. -/
def Comb (wt : ℋ (I → ℂ)) (z : Node m → Sec) (y : Sec) : Prop :=
  ∃ f : ℋ (I → X 4 → ℂ),
    (∀ i : Node m, Rep (f i.val) (z i)) ∧ Rep (fun x => ∑ i ∈ m, wt i * f i x) y

variable {z z' : Node m → Sec} {y y' : Sec}

lemma Comb.zero : Comb (m := m) wt 0 0 := by
  refine ⟨fun _ _ => 0, fun _ _ => HasJet.zero, ?_⟩
  simp only [mul_zero, Finset.sum_const_zero]
  exact fun _ => HasJet.zero

lemma Comb.add (h : Comb wt z y) (g : Comb wt z' y') :
    Comb wt (z+z') (y+y') := by
  obtain ⟨f, j, t⟩ := h
  obtain ⟨f', j', t'⟩ := g
  refine ⟨fun i x => f i x + f' i x, fun i x => (j i x).add (j' i x), ?_⟩
  simp only [mul_add, Finset.sum_add_distrib]
  exact fun x => (t x).add (t' x)

lemma Comb.diff (h : Comb wt z y) (k) : Comb wt (D.pi k z) (D k y) := by
  obtain ⟨f, j, t⟩ := h
  exact ⟨fun i => pd k (f i), fun i x => (j i x).pd k,
    fun x => ((t x).pd k).congr ((pd_sum wt (fun i hi => (j ⟨i, hi⟩ x).uc) k).mono
      (fun e => e.symm))⟩

lemma Comb.mul (h : Slow y) (e : z = fun _ => y) (g : Comb wt z' y') :
    Comb wt (z*z') (y*y') := by
  subst z
  obtain ⟨f, _, j, -⟩ := h
  obtain ⟨f', j', t'⟩ := g
  refine ⟨fun i x => f x * f' i x, fun i x => (j x).mul (j' i x), ?_⟩
  intro x
  convert! (j x).mul (t' x) using 1
  funext _ t
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def grades (m : ℋ (Finset I)) (wt : ℋ (I → ℂ)) :
    MidGrades (D.pi (σ := Node m)) D where
  p z y := Slow y ∧ z = fun _ => y
  q := Comb wt
  p_zero := ⟨Slow.zero, rfl⟩
  rat q := ⟨Slow.rat q, rfl⟩
  p_add h g := ⟨h.1.add g.1, by rw [h.2, g.2]; rfl⟩
  p_mul h g := ⟨h.1.mul g.1, by rw [h.2, g.2]; rfl⟩
  p_diff i h := ⟨h.1.diff i, by rw [h.2]; rfl⟩
  q_zero := Comb.zero
  q_add := Comb.add
  q_mul h := Comb.mul h.1 h.2
  q_diff i h := h.diff i

structure Size (m : ℋ (Finset I)) (wt : ℋ (I → ℂ)) : Prop where
  card : K.Bd 100000 (m.card : ℋ ℝ)
  weight (i : ℋ I) (hi : Ev (i ∈ m)) : K.Bd 100000 (wt i)

lemma Size.sum (h : Size m wt) {f : ℋ (I → X 4 → ℂ)}
    (g : ∀ i : Node m, Priced 1 a (f i.val)) :
    Priced 1 (a+200000) (fun x => ∑ i ∈ m, wt i * f i x) := by
  intro x hx
  have t (i : ℋ I) hi : K.Sym 1 (100000+a) (fun y => wt i * f i y) x :=
    (Gauge.Sym.kconst (h.weight i hi)).kmul (g ⟨i, hi⟩ x hx)
  exact (Gauge.Sym.hsum_card t).mono (by vdom [h.card])

lemma Comb.cost (h : Comb wt z y) (g : Size m wt)
    (t : ∀ i, W.pay a (z i)) : W.pay (a+200000) y := by
  obtain ⟨f, j, k⟩ := h
  have c := g.sum (f := f) (a := a) fun i x hx => (j i ⟨x, hx⟩).jBd_iff.mp (t i _)
  exact fun x => (k x).jBd_iff.mpr (c _ x.property)

variable {a c : Sheet Sec[ε]} {v : Four Sec}

def repeatV (m : ℋ (Finset I)) (z : ι → Sec) :
    ι → Node m → Sec := fun j _ => z j

def repeatD (m : ℋ (Finset I)) (a : Sheet Sec[ε]) :
    Sheet (Node m → Sec)[ε] :=
  pairVar (repeatV m a.fst) (repeatV m a.snd)

lemma repeat_good (ha : a.Good) : (repeatD m a).Good :=
  down_good.mpr fun _ => ha

lemma echo (h : (medium w g).rel 0 y y) (hy : ∀ i, z i = y) :
    (grades m wt).link.rel 0 z y :=
  ((grades m wt).link_zero _ _).mpr ⟨medium_zero.mp h, funext hy⟩

lemma echo_fields (h : Background W (medium w g) a) :
    ((grades m wt).link.dual 0).Fields (repeatD m a) a := by
  have ha := h.paid.toGood
  have ga : (repeatD m a).Good := repeat_good ha
  refine fields_dual ga ha ?_ (fun i => echo (h.variation i) (fun _ => rfl))
  obtain ⟨sheet, u, r⟩ := fields_zero.mp h.admissible
  have eval := (Sheet.good_dual.mp ga).pi_link D
  exact fields_zero.mpr ⟨fun i => echo (sheet i) fun _ => rfl,
    fun i => echo (u i) fun n => (eval n).u i, echo r fun n => (eval n).r⟩

include ladd

/-- The weighted sum preserves seal bounds, losing the mesh size and weights. -/
lemma errors_sum {l : Sec} {s : Ink → Node m → Sec} {t : Ink → Sec}
    (b : Pair W (medium w g) a c v l) (size : Size m wt)
    (comb : ∀ i, Comb wt (s i) (t i))
    (local_cost : ∀ i : Node m, (W.dual variationGap).vec (-1.97*Ep.b)
      (errors D a c v (evalPi s i))) :
    (W.dual variationGap).vec q (errors D a c v t) := by
  let loc := errors D.pi (repeatD m a) (repeatD m c) (repeatV m v) s
  have tr : ((grades m wt).link.dual 0).vec 1 loc (errors D a c v t) :=
    errors_link (echo_fields b.actual) (echo_fields b.canon)
      (fun i => echo (b.v_adm i) fun _ => rfl)
      (fun i => ((grades m wt).link_one _ _).mpr (comb i))
  have cost : (W.pi.dual variationGap).vec (-1.97*Ep.b) loc := by
    refine down_vec fun i => ?_
    unfold loc
    rw [down_errors D (repeat_good b.actual.paid.toGood)
      (repeat_good b.canon.paid.toGood)]
    exact local_cost i
  intro i
  obtain ⟨t₀, t₁⟩ := tr i
  rw [add_zero] at t₁
  rw [MidGrades.link_one] at t₀ t₁
  exact ⟨(Comb.cost t₀ size (cost i).1).mono (by price),
    (Comb.cost t₁ size (cost i).2).mono (by price)⟩

omit ladd in
lemma comb_of_sum {f : ℋ (I → X 4 → ℂ)} (size : Size m wt)
    (local_fit : ∀ i : Node m, Rep (f i.val) (z i))
    (local_cost : ∀ i : Node m, Priced 1 100000 (f i.val))
    {u : ℋ (X 4 → ℂ)} (j : Rep u y)
    (sum : ∀ x : ℋ (X 4), Slab x → K.Negl ((∑ i ∈ m, wt i * f i x) - u x)) :
    Comb wt z y := by
  let s : ℋ (X 4 → ℂ) := fun x => ∑ i ∈ m, wt i * f i x
  let js : Sec := fun x => K.jet x.val s
  have cost := size.sum local_cost
  have r : Rep s js := fun x => hasJet_sym (cost _ x.property)
  exact ⟨f, local_fit, r.unique j sum ▸ r⟩

end Mesh

open Mesh

variable {I : Type} {m : ℋ (Finset I)} {wt : ℋ (I → ℂ)}
variable {s : ℋ (I → WaveField Ink)} {S : ℋ Plate}

def ink (g : ℋ Front) (S : ℋ Plate) : Ink → Sec := shadow (forcing g S)

/-- Pass the seal: the synthesized channels form a pair of compatible
sources, as needed for `compare`. -/
lemma backed (h : Clean b δ c)
    (mesh : Backs b δ c g S m wt s)
    (cost : Priced e 201000 (forcing g S))
    (cm : ∀ i, CM d g (fun y => forcing g S y i)) :
    Sources W (medium w g) (state b δ) (state b (c.trim b δ)) (vector c)
      (Ink.actual (ink g S)) (Ink.canon (ink g S)) (fun i => ink g S (.lift i)) := by
  have trace : Trace (forcing g S) (ink g S) := .of_price cost
  have up := raise cost w.cap le_rfl
  refine sources_of_errors (trace.cost.mpr up) (trace.admissible cost cm) ?_

  have cert (i : Node m) := mesh.cert i.val i.property
  have fit (i : Node m) : Priced 1 100000 (s i.val) :=
    fun _ hx => (cert i).cost _ hx.1
  have size : Size m wt := ⟨mesh.card, mesh.weight⟩
  refine errors_sum (s := fun j i => shadow (s i.val) j)
    (pair_of_clean (w := w) (g := g) h) size ?_ ?_
  · intro j
    refine comb_of_sum (f := fun i x => s i x j) size
      (fun i => (Trace.of_price (fit i)).apply j)
      (fun i _ hx => (fit i _ hx).apply j)
      (trace.apply j) ?_
    intro x hx p
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using (mesh.synth x hx p).coord j
  · intro i
    refine down_vec fun x => ?_
    rw [down_errors K.diff4 (state_good h.regular.toOk _) (state_good h.regular.toOk _)]
    exact errors_of_sealed ((cert i).sealed _ x.property.1)

/-! ### Retarded energy and solutions for sections -/

open Wave ShortWave

lemma window (hs : Setup e d b.p g) : Window e d where
  fast := by have := hs.slow; have := hs.fast; price
  slow := by have := hs.slow; price
  cap := by have := hs.cap; price

omit ladd

lemma flight_le (hs : Setup e d b.p g) : Ep.l ≤ e := by
  have pos : 0 < Ep.l := Epoch.tiny_pos _
  have := hs.fast; have := hs.slow
  price

section
variable [Fintype ι]

/-- Compatibility of an operator in the algebra with a short wave PDE. -/
def Model (p : ℋ (LinearEq ι)) (L : (ι → Sec) → (ι → Sec)) : Prop :=
  ∀ ⦃u : ℋ (WaveField ι)⦄ ⦃z⦄, Trace u z → Trace (P p u) (L z)

variable {p : ℋ (LinearEq ι)} {L : (ι → Sec) → (ι → Sec)}

lemma Model.solve (m : Model p L) (hs : Setup e d p g) : Solve (medium w g) L := by
  intro y hy
  obtain ⟨f, _, j, _, hf⟩ := represent hy
  obtain ⟨u, hu, cu⟩ := hs.retarded hf
  obtain ⟨_, pu⟩ := hu.reg
  have ju := Trace.of_price pu
  exact ⟨_, ju.admissible pu cu, ((m ju).eq j).mpr hu.wave⟩

lemma compact_of_cm (hs : Setup e d b.p g) {u : ℋ (WaveField ι)}
    (h : ∀ i, CM d g (fun x => u x i)) : Compact u := by
  intro x hx n
  by_contra z
  apply n
  have t (i : ι) : K.Negl (u x i) := by
    by_contra a; exact z ((h i).compact hs x hx a)
  exact fun p => .pi fun i => t i p

lemma Model.estimate
    (m : Model p L) (hs : Setup e d b.p g) (hp : Ret.Good p) :
    Estimate W (medium w g) L 10 := by
  intro z hz q t
  obtain ⟨_, _, j, cost, cm⟩ := represent hz
  refine j.cost.mpr ?_
  simpa only [mul_one] using hp.energy ((flight_le hs).trans w.cap)
    (compact_of_cm hs cm) ⟨_, raise cost w.cap le_rfl⟩
    (fun _ hx => (m j).bd t hx)

end

/-! ### Operator realizations -/

open ER.Sheet (wave)

omit [Epoch] in
private lemma eval_eq {σ : Type} (x : σ) {z : ι → σ → Germ} {y : ι → Germ}
    (h : (RateLink.atPi K.diff4 x).vec p z y) : evalPi z x = y :=
  funext h

lemma sheet_point (h : Base.Ok b) (x : Pt) :
    (RateLink.atPi K.diff4 x).Fields (sheet b) (Base.germ b x.val) :=
  (sheet_good h).pi_link K.diff4 x

lemma model_e (h : Base.Ok b) :
    Model b.p (fun z => (sheet b).linF D (wave z)) := by
  intro u z j x
  rw [eval_eq x ((sheet_point h x).linF (RateLink.vec_pi _ _ z).wave)]
  exact (h.lift' x.property.1).linFℂ (j x)

lemma model_c (h : Base.Ok b) :
    Model (b.frozen.cWave b.g) ((sheet b).cAux D) := by
  intro u z j x
  rw [eval_eq x ((sheet_point h x).cAux (RateLink.vec_pi _ _ z))]
  exact (h.lift' x.property.1).cFℂ (j x)

lemma model_x (h : Base.Ok b) :
    Model (b.frozen.xWave b.g) ((sheet b).xAux D) := by
  intro u z j x
  rw [eval_eq x ((sheet_point h x).xAux (RateLink.vec_pi _ _ z))]
  exact (h.lift' x.property.1).xFℂ (j x)

private lemma switch {j : Type} [Fintype j] {p : ℋ (LinearEq j)}
    (hs : Setup e d b.p g) (hp : Ret.Good p)
    (eq : ∀ [Cur] (x), (p x).p = (b.p x).p) :
    Setup e d p g :=
  ⟨hp, hs.slow, hs.fast, hs.cap, hs.freq, hs.pos, hs.center, hs.time, hs.screen,
    hs.qreg, fun x hx => by simp only [eq]; exact hs.close x hx,
    hs.sreg, hs.phase, hs.eik, hs.root, hs.velocity,
    hs.ray, hs.ray_s, hs.ray_vel, hs.ray_self, hs.ray_comp⟩

/-- Uniqueness when comparing trace of a priced compact representative
to an algebraic admissible solution. -/
lemma uniqueness (h : Base.Ok b) (hs : Setup e d b.p g)
    {u : ℋ (WaveField IdS)} (cu : Compact u) (pu : Priced e p u)
    {z v : Ten Sec} (j : Trace u z) (adm : (medium w g).vec 1 v v)
    (eq : (sheet b).linF D (wave z) = (sheet b).linF D (wave v)) : z = v := by
  obtain ⟨f, k, jf, pf, cm⟩ := represent adm
  have u_sol : Ret.Sol e b.p (P b.p f) u :=
    ⟨cu, ⟨_, pu⟩, ((model_e h j).eq (model_e h jf)).mp eq⟩
  have f_sol : Ret.Sol e b.p (P b.p f) f :=
    ⟨compact_of_cm hs cm, ⟨_, pf⟩, fun _ _ => Negl.refl⟩
  exact (j.eq jf).mpr (hs.toGood.unique (flight_le hs) u_sol f_sol)

include ladd in
lemma retarded (hs : Setup e d b.p g) (h : Base.Regular b) :
    Retarded W (medium w g) (sheet b) where
  solve := (model_e h.toOk).solve hs
  vector := (model_x h.toOk).solve (switch hs h.good_x (fun _ => rfl))
  energy := (model_e h.toOk).estimate hs hs.toGood
  energy_c := (model_c h.toOk).estimate hs h.good_c
  energy_x := (model_x h.toOk).estimate hs h.good_x

/-! ### Columns after synthesis -/

lemma force_column (den : Density d p g S) (j : IdS → Ink) (hx : Slab x) :
    Ev (forcing g (column S j) x = fun i => forcing g S x (j i)) := by
  have c : Ev (∀ t ∈ Set.uIcc (-6 : ℝ) 6, ContinuousAt S (x, t)) := by
    refine Ev.forall_iff.mpr (fun t => Ev.imp_iff.mpr fun ht => ?_)
    have ht' : Freq t := by
      refine ⟨6, by norm_num, ?_⟩
      evt [ht]
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact abs_le.mpr ht
    exact ((den.sym x hx.1 t ht').uc 0 le_top).mono fun h => h.continuousAt
  evt [c]
  let f (t : ℝ) := expi (g.L * t * g.s x) • S (x, t)
  have cf : ContinuousOn f (Set.uIcc (-6) 6) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (show ContinuousAt (fun t => expi (g.L * t * g.s x)) t by
      unfold expi; clear c; fun_prop).smul
      ((c t ht).comp (f := fun t => (x, t)) (by clear c; fun_prop))
  let L : (Ink → ℂ) →L[ℂ] (IdS → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j i)
  have eq : (∫ t in (-6 : ℝ)..6, L (f t)) = L (∫ t in (-6 : ℝ)..6, f t) :=
    L.intervalIntegral_comp_comm cf.intervalIntegrable
  change _ • (_ • ∫ t in (-6 : ℝ)..6, L (f t)) = _
  rw [eq]; rfl

lemma forcing_price (hs : Setup e d b.p g) (den : Density d 200000 g S) :
    Priced e 201000 (forcing g S) :=
  raise (hs.forcing_priced_any den) le_rfl (by have := hs.cap; price)

lemma ink_column (hs : Setup e d b.p g) (den : Density d 200000 g S) (k : IdS → Ink) :
    Trace (forcing g (column S k)) (fun i => ink g S (k i)) := by
  intro x i
  refine (Trace.of_price (forcing_price hs den) x (k i)).congr ?_
  exact monad_nhds (K := K) fun y hy =>
    (force_column den k (slab_near x.property le_rfl hy.fine)).mono (congrFun · i)

/-! ### Reading the actual track along an arc -/

variable {t : ℋ Track}

def delta [Cur] {ι : Type} (t : Track) (f : ℝ → WaveField ι) : WaveField ι :=
  t.gain • K.pcoeff .arc f 1 - t.reset • f 0

def operated (t : Track) (r : ℝ) : WaveField IdS :=
  P (t.env r).p (t.u r)

/-- Read the solution through first variation on the track. -/
def twin (t : ℋ Track) : Ten Sec[ε] :=
  pairVar (shadow (t.u 0)) (shadow t.du)

/-- Transfer from the arc at degree one (so use the reset variation). -/
def Reads {ι : Type} (t : ℋ Track) (f : ℋ (ℝ → WaveField ι))
    (z : ι → Sec[ε]) : Prop :=
  Trace (f 0) (fstV z) ∧ Trace (delta t f) (sndV z)

private lemma reads_iff {f : ℋ (ℝ → WaveField ι)} {z : ι → Sec[ε]} :
    Reads t f z ↔ ∀ x : Pt, K.CJ x.val (f 0) (fstV (down x z)) ∧
      K.CJ x.val (delta t f) (sndV (down x z)) :=
  forall_and.symm

lemma delta_negl [Fintype ι] {f : ℋ (ℝ → WaveField ι)} (ht : Track.Ok e t b δ)
    (h : ∀ r : ℋ ℝ, K.Bd 0 r → K.Negl (f r x)) :
    K.Negl (delta t f x) := by
  simp only [delta, Pi.sub_apply, Pi.smul_apply, pcoeff_apply]
  intro p
  have t := pcoeff_bd (K := K) (m := .arc) (f := fun t => f t x)
    (fun _ hr => h _ hr (p-1000)) 1
  exact ((ht.gain.smul t).sub (ht.reset.smul (h _ Bd.zero (p-1000)))).mono (by price)

lemma delta_sub [Fintype ι] {f k : ℋ (ℝ → WaveField ι)}
    (ht : Track.Ok e t b δ)
    (h : ∀ r : ℋ ℝ, K.Bd 0 r → K.Negl (f r x - k r x)) :
    K.Negl (delta t f x - delta t k x) := by
  convert! delta_negl (f := fun r => f r - k r) ht h using 1
  funext
  simp only [delta, pcoeff_sub, smul_sub, Pi.sub_apply]
  abel

lemma du_compact (ht : Track.Ok e t b δ) : Compact t.du := by
  intro x hx h
  by_contra k
  exact h <| delta_negl ht fun r hr => by
    by_contra hz; exact k ((ht.sol r hr).comp x hx hz)

include ladd

lemma track_priced (hs : Setup e d b.p g) (ht : Track.Ok e t b δ)
    (r : ℋ ℝ) (hr : K.Bd 0 r) : Priced e 200001 (t.u r) := by
  have := hs.cap
  exact raise ((ht.regular r hr).good_e.price (flight_le hs) (ht.sol r hr) (ht.cost r hr))
    le_rfl (by price)

lemma du_priced (hs : Setup e d b.p g) (ht : Track.Ok e t b δ) :
    Priced e 201001 t.du := by
  intro x hx
  have hc : K.Sym e 200001 (K.pcoeff .arc t.u 1) x :=
    sym_pcoeff (K := K) (m := .arc) (fun r hr => track_priced hs ht r hr x hx) 1
  exact (((Gauge.Sym.kconst ht.gain).ksmul hc).sub
    ((Gauge.Sym.kconst ht.reset).ksmul (track_priced hs ht 0 Bd.zero x hx))).kmono (by price)

lemma reads_twin (hs : Setup e d b.p g) (ht : Track.Ok e t b δ) :
    Reads t t.u (twin t) :=
  ⟨Trace.of_price (track_priced hs ht 0 Bd.zero), Trace.of_price (du_priced hs ht)⟩

/-- At each point of the slab, apply the velocity link on the arc:
degree-zero related sheets (sx) and degree-one related waves (ux).
Thus also the linC and linF outputs are related; hence transfer of
variations. -/
lemma reads (h : Clean b δ c) (hs : Setup e d b.p g) (ht : Track.Ok e t b δ) :
    Reads t t.constraint ((state b δ).linC D.onDual (wave (twin t))) ∧
    Reads t (operated t) ((state b δ).linF D.onDual (wave (twin t))) := by
  have pu := track_priced hs ht
  have he := flight_le hs
  have arc : Base.Arc 0.001 b δ t.env t.gain t.reset :=
    ⟨ht.gain.modt, ht.reset.modt, h.regular.toOk, h.sized, fun r hr => (ht.regular r hr).toOk,
      ht.close, ht.arc, ht.base, ht.base_var⟩
  rw [reads_iff, reads_iff, ← forall_and]
  intro x
  let s := Base.path t.env x.val
  have sx : (K.velocity t.gain t.reset).Fields s (down x (state b δ)) := arc.fields x.property.1
  have lift (r : K.Param .arc) := (ht.regular _ r.property).lift' x.property.1
  have good : s.Good := Sheet.good_pi.mpr fun r => (lift r).good
  let u : Ten K.ArcJet := fun i r => shadow (t.u r.val) i x
  have j (r : K.Param .arc) : K.CJ x.val (t.u r.val) (evalPi u r) :=
    Trace.of_price (pu _ r.property) x
  have ux : (K.velocity t.gain t.reset).vec 1 u (down x (twin t)) := by
    rw [velocity_cj arc.gain_mod arc.reset_mod j]
    simp only [one_mul]
    refine ⟨fun w => ?_, reads_iff.mp (reads_twin hs ht) x⟩
    exact plot_local_pds (K := K) (m := .arc) (fs := t.u)
      (fun _ hr _ hy => pu _ hr _ (slab_near x.property he hy))
      (fun _ hy => ht.u_arc _ (slab_near x.property he hy)) w
  have field (r : K.Param .arc) : (RateLink.atPi K.diff4 r).Fields s
      (Base.germ (t.env r.val) x.val) := good.pi_link K.diff4 r
  have sb := state_good h.regular.toOk δ
  rw [down_linC K.diff4 sb, down_linF K.diff4 sb]
  constructor
  · have out (r : K.Param .arc) : K.CJ x.val (t.constraint r.val)
        (evalPi (s.linC K.diff4.pi (wave u)) r) := by
      rw [eval_eq r ((field r).linC (RateLink.vec_pi _ _ u).wave)]
      exact (lift r).linCℂ (j r)
    have result := sx.linC ux.wave
    rw [add_zero, velocity_cj arc.gain_mod arc.reset_mod out] at result
    simpa only [one_mul, delta] using result.2
  · have out (r : K.Param .arc) : K.CJ x.val (operated t r.val)
        (evalPi (s.linF K.diff4.pi (wave u)) r) := by
      rw [eval_eq r ((field r).linF (RateLink.vec_pi _ _ u).wave)]
      exact (lift r).linFℂ (j r)
    have result := sx.linF ux.wave
    rw [mul_zero, add_zero, velocity_cj arc.gain_mod arc.reset_mod out] at result
    simpa only [one_mul, delta] using result.2

/-! ### The twin is the actual dual solution -/

lemma twin_eq (h : Clean b δ c) (hs : Setup e d b.p g) (den : Density d 200000 g S)
    (ht : Track.Ok e t b δ) (act : Tracks g S t) :
    (state b δ).linF D.onDual (wave (twin t)) = (Ink.actual (ink g S)).f := by
  have rd := (reads h hs ht).2
  apply dual_ext
  · exact (rd.1.eq (ink_column hs den Ink.F)).mpr fun x hx =>
      ((ht.sol 0 Bd.zero).wave x hx).trans (act.source x hx)
  · refine (rd.2.eq (ink_column hs den Ink.dF)).mpr fun x hx => ?_
    exact (delta_sub (f := operated t) (x := x) (k := t.source) ht
      (fun r hr => (ht.sol r hr).wave x hx)).trans (act.dSource x hx)

/-- The abstract actual solution is the twin. The latter solves the same
equation in sections (`twin_eq`) but a priori isn't admissible. Compare
representatives using uniqueness, first nominal then variation. -/
lemma twin_identified (h : Clean b δ c) (hs : Setup e d b.p g)
    (den : Density d 200000 g S) (ht : Track.Ok e t b δ) (act : Tracks g S t)
    {u : Ten Sec[ε]} (sol : Sol (medium w g) (state b δ) (Ink.actual (ink g S)) u) :
    twin t = u := by
  let L v := (state b δ).linF D.onDual (wave v)
  let P v := (sheet b).linF D (wave v)
  have sys : System P L := sysF (state_good h.regular.toOk _) _
  have eq : L (twin t) = L u := (twin_eq h hs den ht act).trans sol.equation.symm
  obtain ⟨jn, jv⟩ := reads_twin hs ht
  obtain ⟨an, av⟩ := adm.mp sol.admissible
  have n : fstV (twin t) = fstV u := by
    refine uniqueness h.regular.toOk hs (ht.sol 0 Bd.zero).comp
      (track_priced hs ht 0 Bd.zero) jn an ?_
    change P _ = P _
    rw [← sys.fst, ← sys.fst, eq]
  have v : sndV (twin t) = sndV u := by
    refine uniqueness h.regular.toOk hs (du_compact ht) (du_priced hs ht) jv av ?_
    have e : sndV (L (pairVar (fstV (twin t)) (sndV (twin t)))) =
        sndV (L (pairVar (fstV u) (sndV u))) := congrArg sndV eq
    rw [sys.snd, sys.snd _ (sndV u), n] at e
    exact add_left_cancel e
  exact dual_ext n v

/-! ### Reading estimates on representatives -/

section
variable (h : Clean b δ c) (hs : Setup e d b.p g)
  (den : Density d 200000 g S) (ht : Track.Ok e t b δ)

include h hs den ht

lemma nominal (act : Tracks g S t) :
    Ret.Sol e b.p (forcing g (column S Ink.F)) (t.u 0) := by
  have r := ht.sol 0 Bd.zero
  refine ⟨r.comp, r.reg, ?_⟩
  refine ((model_e h.regular.toOk (reads_twin hs ht).1).eq (ink_column hs den Ink.F)).mp ?_
  have z := (sysF (state_good h.regular.toOk δ) D).fst (twin t)
  rw [twin_eq h hs den ht act] at z
  exact z.symm

variable {U : Ten Sec[ε]} {u : ℋ (WaveField IdS)}
    (same : fstV U = fstV (twin t)) (ju : Trace u (sndV U))

include same ju in
lemma variation (cu : Compact u) (pu : Priced e p u)
    (sol : Sol (medium w g) (state b (c.trim b δ)) (Ink.canon (ink g S)) U) :
    Ret.Sol e b.p
      (varSource (b.dp (c.trim b δ)) g (column S Ink.new) (t.u 0)) u := by
  let acc : ℋ (WaveField IdS) :=
    fun x => ((b.dp (c.trim b δ)) x).acc (t.u 0) x
  have jn : Trace (t.u 0) (fstV U) := same.symm ▸ (reads_twin hs ht).1
  have q : Trace (P b.p u - acc)
      (sndV ((state b (c.trim b δ)).linF D.onDual (wave U))) := by
    intro x
    change K.CJ _ _ (sndV (down x ((state b (c.trim b δ)).linF D.onDual (wave U))))
    rw [down_linF K.diff4 (state_good h.regular.toOk _)]
    exact Base.variation_wave (U := down x U)
      h.regular.toOk h.trim_size x.property.1 (jn x) (ju x)
  rw [sol.equation] at q
  refine ⟨cu, ⟨p, pu⟩, fun x hx => ?_⟩
  have ne := (q.eq (ink_column hs den Ink.new)).mp rfl x hx
  exact ne.congr (Ev.all (by
    intro
    rw [Pi.sub_apply, varSource, sub_sub, add_comm (acc x)]))

omit ladd h ht in
lemma without_stripe [Fintype ι] {f : ℋ (WaveField ι)} {z : ι → Sec}
    (j : Trace f z) (k : ι → Ink) (cost : W.vec p (z - fun i => ink g S (k i)))
    (hx : Out x) : K.Bd p (f x) := by
  let stripe : ℋ (WaveField ι) := fun x i => forcing g S x (k i)
  have k' : Trace stripe (fun i => ink g S (k i)) :=
    fun x i => Trace.of_price (forcing_price hs den) x (k i)
  have u : K.Bd p (stripe x) := .pi fun i => (hs.forcing_out den hx p).coord (k i)
  simpa only [Pi.sub_apply, sub_add_cancel] using ((j.sub k').bd cost (out_slab hx)).add u

omit ladd h ht in
lemma without_stripe_dual {z : Four Sec[ε]}
    (j : Reads t t.constraint z)
    (cost : (W.dual variationGap).vec p (z - (Ink.actual (ink g S)).g)) (hx : Out x) :
    K.Bd p (t.constraint 0 x) ∧ K.Bd (p+variationGap) (delta t t.constraint x) := by
  obtain ⟨a, b⟩ := both.mp cost
  exact ⟨without_stripe hs den j.1 Ink.G a hx,
    without_stripe hs den j.2 Ink.dG b hx⟩

lemma constraints (ac : Controlled W D (state b δ) (Ink.actual (ink g S)) (twin t))
    (hx : Out x) :
    K.Bd (-1.95 * Ep.b) (t.constraint 0 x) ∧
    K.Bd (-0.07 * Ep.b) (t.dConstraint x) := by
  obtain ⟨nom, var⟩ := without_stripe_dual hs den (reads h hs ht).1 ac.constraint hx
  refine ⟨nom.mono (by price), ?_⟩
  have v := var.mono (show _ ≤ -0.07 * Ep.b by price)
  have reset := ht.reset.smul nom
  change K.Bd _ (t.dConstraint x - t.reset • t.constraint 0 x) at v
  simpa only [sub_add_cancel] using v.add (reset.mono (by price))

omit ladd h hs den ht in
lemma residual_eq (U : Ten Sec[ε]) (lift J : Ten Sec) :
    let act := (sheet b).act D (vector c) (boost b δ c) (fstV (twin t))
    residual D (state b δ) (vector c) (boost b δ c) (twin t) U lift - J =
      sndV U - (sndV (twin t) + act + J) - lift := by
  intro act
  change sndV U - (_ + act) - lift - J = _
  abel

include ju in
lemma comparison {z : Four Sec} {V : ℋ (WaveField (Fin 4))} (j : Trace V z)
    (cost : W.vec (q+variationGap+207000)
      (residual D (state b δ) (vector c) (boost b δ c) (twin t) U
        (fun i => ink g S (.lift i)) - (sheet b).J D z))
    (hx : Out x) :
    K.Bd (-0.07 * Ep.b)
      (u x - (t.du x + c.actC b δ (t.u 0) x + b.frozen.Jℂ b.g V x)) := by
  obtain ⟨jn, jv⟩ := reads_twin hs ht
  have chart : Trace (c.actC b δ (t.u 0))
      ((sheet b).act D (vector c) (boost b δ c) (fstV (twin t))) := by
    intro x
    rw [eval_act h.regular.toOk]
    exact h.act_cj x.property.1 (jn x)
  have lie : Trace (b.frozen.Jℂ b.g V) ((sheet b).J D z) := by
    intro x
    rw [eval_eq x ((sheet_point h.regular.toOk x).J (RateLink.vec_pi _ _ z))]
    exact (h.regular.lift' x.property.1).Jℂ (j x)
  rw [residual_eq] at cost
  exact (without_stripe hs den (ju.sub ((jv.add chart).add lie)) Ink.lift cost hx).mono (by price)

/-- Conclude post-superposition comparison. -/
lemma finish (mesh : Backs b δ c g S m wt s) (act : Tracks g S t) :
    ∃ (u : ℋ (WaveField IdS)) (V : ℋ (WaveField (Fin 4))),
      Compared e d b δ c g S t u V := by
  -- Apply the algebraic core.
  have pair := pair_of_clean (w := window hs) (g := g) h
  have ready := retarded (w := window hs) hs h.regular
  obtain ⟨actual, U, z, solve, sol, same, ac, -, vz, v_cost, cost⟩ :=
    compare rates pair ready
      (backed h mesh (forcing_price hs den) (hs.forcing_cm den))
  -- Actual dual wave identified on the track.
  obtain rfl := twin_identified h hs den ht act solve
  -- Choose representatives for the canonical variation and gauge vector.
  obtain ⟨u, _, ju, pu, cu⟩ := represent (adm.mp sol.admissible).2
  obtain ⟨V, _, j, -, cm⟩ := represent vz
  refine ⟨u, V,
    nominal h hs den ht act,
    variation h hs den ht same ju (compact_of_cm hs cu) pu sol,
    fun _ hx => (constraints h hs den ht ac hx).1,
    fun _ hx => (constraints h hs den ht ac hx).2,
    ?_, fun _ hx => comparison h hs den ht ju j cost hx⟩
  intro x hx
  have bd (y : ℋ (X 4)) (hy : Out y) : K.Bd 300000 (V y) :=
    (j.bd v_cost (out_slab hy)).mono (by price)
  exact Gauge.Sym.pi fun i => (cm i).wkb hs (fun y hy => (bd y hy).coord i) hx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Post
