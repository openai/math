module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Mirror
public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Folner
import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Engine

import Mathlib.NumberTheory.Bertrand
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Single-copy girth at the mirror horizon

A list independent over the low field stays no closer to zero than
`exp(-O(H))` on nonzero combinations with slow integer coefficients.
Thus a similar bound holds up to `exp(c H)` for some c > 0. We then
choose the simulation radix.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim
open Filter Real

variable {s : Horizon}

structure Dial (s : Horizon) where
  p : ℕ → ℕ
  prime : ∀ i, (p i).Prime
  e : ℝ
  pos : 0 < e
  lo : ∀ᶠ i in fog, e*s.H i ≤ log (p i)
  hi : ∀ᶠ i in fog, log (p i) ≤ (2*e)*s.H i

namespace Dial

def g (d : Dial s) (i : ℕ) := log (d.p i)

instance (d : Dial s) (i : ℕ) : Fact (d.p i).Prime := ⟨d.prime i⟩

theorem exists_eq (s : Horizon) {e : ℝ} (hp : 0 < e) :
    ∃ d : Dial s, d.e = e := by
  let t i := exp (e*s.H i)
  have tp (i) : 0 < t i := exp_pos _
  choose p prime lo hi using fun i ↦
    Nat.exists_prime_lt_and_le_two_mul ⌈t i⌉₊ (Nat.ceil_pos.mpr (tp i)).ne'
  have pp (i) : (0 : ℝ) < p i := by exact_mod_cast (prime i).pos
  refine ⟨⟨p,prime,e,hp,?_,?_⟩,rfl⟩
  · exact Eventually.of_forall fun i ↦ (le_log_iff_exp_le (pp i)).mpr
      ((Nat.le_ceil (t i)).trans (by exact_mod_cast (lo i).le))
  · filter_upwards [(s.mul_big hp).eventually (eventually_ge_atTop 4)] with i hi'
    have low : 4 ≤ t i := by unfold t; linarith [add_one_le_exp (e*s.H i)]
    have pu : (p i : ℝ) ≤ 2*⌈t i⌉₊ := by exact_mod_cast hi i
    rw [log_le_iff_le_exp (pp i), mul_assoc, two_mul, exp_add]
    change (p i : ℝ) ≤ t i * t i
    nlinarith [Nat.ceil_lt_add_one (tp i).le]

variable (d : Dial s)

theorem big : Tendsto d.g fog atTop := tendsto_atTop_mono' _ d.lo (s.mul_big d.pos)

theorem g_pos (i : ℕ) : 0 < d.g i := log_pos (by exact_mod_cast (d.prime i).one_lt)

theorem exp_g (i : ℕ) : exp (d.g i) = d.p i :=
  exp_log (by exact_mod_cast (d.prime i).pos)

variable {R : Type} [NormedRing R] {x : ℕ → R}

theorem slow_lt (hx : s.Slow x) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in fog, ‖x i‖ < exp (a*d.g i) := by
  have p := mul_pos ha d.pos
  filter_upwards [(hx _ (half_pos p)).strict (half_lt_self p),d.lo] with i hi low
  rw [mul_assoc] at hi
  exact hi.trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_left low ha.le))

theorem tiny (hx : s.Tiny x) (τ : ℝ) :
    ∀ᶠ i in fog, ‖x i‖ ≤ exp (-(τ*d.g i)) := by
  filter_upwards [hx (-|τ| *(2*d.e)),d.hi] with i hi high
  apply hi.trans
  rw [exp_le_exp, mul_assoc, neg_mul, neg_le_neg_iff]
  exact mul_le_mul (le_abs_self _) high (d.g_pos i).le (abs_nonneg _)

theorem pays (a : ℝ) :
    ∀ᶠ A in (atTop : Filter ℝ), ∀ᶠ i in fog, a*s.H i ≤ A*d.g i := by
  filter_upwards [eventually_ge_atTop (a/d.e), eventually_ge_atTop (0:ℝ)] with A pay pos
  filter_upwards [d.lo, s.positive] with i low h
  exact le_trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ d.pos).mp pay) h.le)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left low pos)

theorem tame (hx : s.Tame x) :
    ∀ᶠ A in (atTop : Filter ℝ), ∀ᶠ i in fog, ‖x i‖ ≤ exp (A*d.g i) := by
  obtain ⟨a,h⟩ := hx
  filter_upwards [d.pays a] with A hA
  filter_upwards [h,hA] with i hi pay
  exact hi.trans (exp_le_exp.mpr pay)
end Dial

namespace Mirror

open NumberTheory.Langlands

variable {K F X : Type} [NormedField K] [Field F] {M : Mirror s K F} [Fintype X]

/-- A lifted list. -/
def Album (M : Mirror s K F) (w : ℕ → X → K) (v : X → F) : Prop :=
  ∀ i, M.Lifts (fun n ↦ w n i) (v i)


variable {w : ℕ → X → K} {v : X → F}

omit [Fintype X] in
theorem album_exists (M : Mirror s K F) (v : X → F) :
    ∃ w, M.Album w v := by
  choose x hx using fun i ↦ M.lift_exists (v i)
  exact ⟨fun n i ↦ x i n,hx⟩

theorem Album.tame (h : M.Album w v) (d : Dial s) :
    ∀ᶠ A in (atTop : Filter ℝ), ∀ᶠ n in fog, ∀ i, ‖w n i‖ ≤ exp (A*d.g n) := by
  simp only [eventually_all]
  exact fun i ↦ d.tame (h i).tame

theorem Album.dot_lifts (h : M.Album w v) {z : ℕ → X → ℤ} {p : X → M.low}
    (hp : ∀ i, M.Pen (fun n ↦ z n i) (p i)) :
    M.Lifts (fun n ↦ dot (w n) (z n)) (∑ i, p i • v i) :=
  Lifts.sum (fun i ↦ (hp i).lifts.mul (h i)) Finset.univ

variable [Ground K]

theorem Album.null (h : M.Album w v) (ind : LinearIndependent M.low v)
    (z : ℕ → X → ℤ) (hz : ∀ i, s.Slow (fun n ↦ z n i))
    (tiny : s.Tiny (fun n ↦ dot (w n) (z n))) :
    ∀ᶠ n in fog, z n = 0 := by
  choose p hp using fun i ↦ M.realize (hz i)
  have eq := (h.dot_lifts hp).zero.mpr tiny
  have each (i) : ∀ᶠ n in fog, z n i = 0 := by
    apply (hp i).vanishes
    rw [Fintype.linearIndependent_iff.mp ind p eq i]; rfl
  exact (eventually_all.mpr each).mono fun _ h' ↦ funext h'

theorem Album.girth (h : M.Album w v) (ind : LinearIndependent M.low v) :
    ∃ c r, 0 < c ∧ ∀ᶠ n in fog, Girth (w n) (c*s.H n) (r*s.H n) := by
  by_contra! hn
  have bad (k : ℕ) : ∀ᶠ n in fog,
      ¬ Girth (w n) ((k+1 : ℝ)⁻¹*s.H n) ((k:ℝ)*s.H n) := by
    apply hn; positivity
  obtain ⟨k,hk,fail⟩ := UFrame.omega.diagonal bad
  have kr : Tendsto (fun n ↦ (k n : ℝ)) fog atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have wit : ∀ᶠ n in fog, ∃ z, Narrow z (((k n:ℝ)+1)⁻¹*s.H n) ∧ z ≠ 0 ∧
      ‖dot (w n) z‖ < exp (-((k n:ℝ)*s.H n)) := by
    filter_upwards [fail] with n hn
    simpa [Girth] using hn _ le_rfl
  obtain ⟨z,hz⟩ := UFrame.omega.eventually_exists.mp wit
  have slow (i) : s.Slow (fun n ↦ z n i) := by
    intro a ha
    filter_upwards [hz, kr.eventually (eventually_ge_atTop a⁻¹), s.positive]
      with n hn high pos
    have gap : ((k n:ℝ)+1)⁻¹ ≤ a := by
      rw [inv_le_comm₀ (by positivity) ha]
      linarith
    exact (hn.1 i).trans (exp_le_exp.mpr (by gcongr))
  have tiny : s.Tiny (fun n ↦ dot (w n) (z n)) := by
    intro a
    filter_upwards [hz,kr.eventually (eventually_ge_atTop (-a)),s.positive]
      with n hn high pos
    exact hn.2.2.le.trans (exp_le_exp.mpr (by nlinarith))
  obtain ⟨n,hn,e⟩ := (hz.and (h.null ind z slow tiny)).exists
  exact hn.2.1 e

theorem Album.sight (h : M.Album w v) (ind : LinearIndependent M.low v) :
    ∃ δ, 0 < δ ∧ ∀ d : Dial s, d.e ≤ δ →
      ∀ᶠ A in (atTop : Filter ℝ), ∀ᶠ n in fog,
        Girth (w n) (300*d.g n) (A*d.g n) := by
  obtain ⟨c,r,pos,girth⟩ := h.girth ind
  refine ⟨c/600,by positivity,fun d small ↦ ?_⟩
  filter_upwards [d.pays r] with A pay
  filter_upwards [girth,pay,d.hi,s.positive] with n gn pn hi npos
  have hi' : d.g n ≤ (2*d.e)*s.H n := hi
  exact gn.mono (by nlinarith) pn

end Mirror
end OAI.ArithmeticGeometry.Langlands.Pack.Sim
/-! The finite simulation theorem at the mirror. -/

namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim.Mirror

open Filter Real Finset

variable {K F : Type} [NontriviallyNormedField K] [Field F]
    {s : Horizon} {M : Mirror s K F}
    {X : Type} [Fintype X]

/-- Factoring the configurations into workspaces. -/
structure Plan (M : Mirror s K F) (v : X → F) where
  I : Type
  [ft : Fintype I]
  card : (Fintype.card I : ℝ) = price M.low v
  z : ℕ → I → K
  z' : I → F
  lifts : M.Album z z'
  ind : LinearIndependent M.low z'
  coef : X → I → M.low
  sum : ∀ i, ∑ j, coef i j • z' j = v i
  m : ℕ → X → I → ℤ
  pen : ∀ i j, M.Pen (fun n ↦ m n i j) (coef i j)

attribute [instance] Plan.ft

theorem plan (M : Mirror s K F) (v : X → F) : Nonempty (Plan M v) := by
  obtain ⟨f⟩ := Frame.nonempty M.low v
  obtain ⟨d,dn,-,clear⟩ := M.common (Function.uncurry f.coef)
  have has (i j) : ∃ z, M.Pen z ((d*f.coef i j : M.low):F) := clear (i,j)
  choose m hm using has
  obtain ⟨z,hz⟩ := M.album_exists (fun j ↦ d⁻¹ • f.basis j)
  refine ⟨⟨_,f.card,z,_,hz,?_,fun i j ↦ d*f.coef i j,?_,
    fun n i j ↦ m i j n,hm⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro a h
    apply Fintype.linearIndependent_iff.mp f.indep
    have key (j) : d • a j • d⁻¹ • f.basis j = a j • f.basis j := by
      rw [smul_comm d, smul_inv_smul₀ dn]
    have t := congrArg (d • ·) h
    simpa only [smul_sum,key,smul_zero] using t
  · intro i
    rw [← f.sum i]
    refine sum_congr rfl (fun j _ ↦ ?_)
    rw [mul_comm, mul_smul, smul_inv_smul₀ dn]

variable {v : X → F}

namespace Plan

theorem model (P : Plan M v) {w : ℕ → X → K} (lifts : M.Album w v)
    (d : Dial s) {μ : ℝ} (mp : 0 < μ) (τ : ℝ) :
    ∀ᶠ n in fog, Model (w n) (P.z n) (P.m n) (μ*d.g n) (τ*d.g n) := by
  have width (i j) : ∀ᶠ n in fog, |(P.m n i j : ℝ)| ≤ exp (μ*d.g n) :=
    (d.slow_lt (P.pen i j).slow mp).mono fun _ h ↦ h.le
  have approx (i) : ∀ᶠ n in fog,
      ‖w n i - dot (P.z n) (P.m n i)‖ ≤ exp (-(τ*d.g n)) :=
    d.tiny (((lifts i).eq (P.lifts.dot_lifts (P.pen i))).mp (P.sum i).symm) _
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (width i)),
    eventually_all.mpr approx] with n wd ap
  exact ⟨wd,ap⟩

theorem unit_pen {y : ℕ → ℤ} {r : F} (hy : M.Pen y r) (ne : r ≠ 0) (d : Dial s) :
    ∀ᶠ n in fog, (y n : ZMod (d.p n)) ≠ 0 := by
  filter_upwards [hy.nonzero ne, d.slow_lt hy.slow zero_lt_one] with n yn small
  rw [one_mul,d.exp_g] at small
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  have bad : (d.p n:ℤ) ≤ |y n| := Int.le_of_dvd (abs_pos.mpr yn) (by
    rcases abs_choice (y n) with e|e <;> rw [e] <;> simpa using h)
  refine not_lt_of_ge bad ?_
  change |(y n : ℝ)| < (d.p n : ℝ) at small
  exact_mod_cast small

variable [Ground K]

/-- Transfer of a zero-one pattern to model rows. -/
theorem pattern (P : Plan M v) (d : Dial s)
    (S T : Set X) (f : F →ₗ[M.low] M.low)
    (hS : ∀ i ∈ S, f (v i) = 0) (hT : ∀ i ∈ T, f (v i) = 1) :
    ∀ᶠ n in fog, ∃ l : P.I → ZMod (d.p n), ∀ i,
      (i ∈ S → ∑ j, P.m n i j • l j = 0) ∧
      (i ∈ T → ∑ j, P.m n i j • l j = 1) := by
  obtain ⟨r,ne,⟨y,hy⟩,clear⟩ := M.common (f ∘ P.z')
  have ne' : (r : F) ≠ 0 := fun e ↦ ne (Subtype.ext e)
  have get (j) : ∃ a, M.Pen a ((r * f (P.z' j) : M.low) : F) := clear j
  choose a ha using get
  let val n i := ∑ j, P.m n i j * a j n
  have eval (i) : M.Pen (fun n ↦ val n i) ((r * f (v i) : M.low) : F) := by
    have key : r * f (v i) = ∑ j, P.coef i j * (r * f (P.z' j)) := by
      rw [← P.sum i,map_sum,mul_sum]
      exact sum_congr rfl (fun _ _ ↦ by rw [map_smul,smul_eq_mul,mul_left_comm])
    rw [key]
    push_cast
    exact Pen.sum (fun j ↦ (P.pen i j).mul (ha j)) univ
  have evalS (i) : ∀ᶠ n in fog, i ∈ S → val n i = 0 := by
    rw [eventually_all]
    exact fun hi ↦ (eval i).vanishes (by rw [hS i hi]; simp)
  have evalT (i) : ∀ᶠ n in fog, i ∈ T → val n i = y n := by
    rw [eventually_all]
    exact fun hi ↦ (eval i).equal hy (by rw [hT i hi,mul_one])
  filter_upwards [eventually_all.mpr evalS,eventually_all.mpr evalT,unit_pen hy ne' d]
    with n hS' hT' yn
  refine ⟨fun j ↦ (a j n : ZMod (d.p n)) * (y n : ZMod (d.p n))⁻¹, fun i ↦ ?_⟩
  have eq : ∑ j, P.m n i j •
        ((a j n : ZMod (d.p n)) * (y n : ZMod (d.p n))⁻¹) =
      (val n i : ZMod (d.p n)) * (y n : ZMod (d.p n))⁻¹ := by simp [val,sum_mul,mul_assoc]
  rw [eq]
  exact ⟨fun hi ↦ by simp [hS' i hi], fun hi ↦ by rw [hT' i hi,mul_inv_cancel₀ yn]⟩

theorem rich (P : Plan M v) (d : Dial s) :
    ∀ᶠ n in fog, Rich M.low v (d.p n) (P.m n) := by
  have h (S T : Set X) : ∀ᶠ n in fog,
      (∃ f : F →ₗ[M.low] M.low, (∀ i ∈ S, f (v i) = 0) ∧ (∀ i ∈ T, f (v i) = 1)) →
        ∃ l : P.I → ZMod (d.p n), ∀ i,
          (i ∈ S → ∑ j, P.m n i j • l j = 0) ∧
          (i ∈ T → ∑ j, P.m n i j • l j = 1) := by
    rw [eventually_all]
    rintro ⟨f,fS,fT⟩
    exact P.pattern d S T f fS fT
  filter_upwards [eventually_all.mpr (fun S ↦ eventually_all.mpr (h S))] with n hn
  intro f
  exact hn {i | f (v i) = 0} {i | f (v i) = 1} ⟨f,fun _ hi ↦ hi,fun _ hi ↦ hi⟩

end Plan

omit [Fintype X] in
theorem plus_album {w : ℕ → X → K} (lifts : M.Album w v)
    {J : Type} (h : J → X) (z : K) :
    M.Album (fun n ↦ plus (w n) h z) (plus v h (M.incl z)) := by
  rintro (i|j)
  · exact lifts _
  · exact (M.const_lifts z).mul (lifts _)

theorem reply {w : ℕ → X → K} (lifts : M.Album w v)
    (z : K) (d : Dial s) {μ : ℝ} (mp : 0 < μ) (τ η D : ℝ) :
    ∀ᶠ n in fog, ∀ dev, Prices dev (w n) (d.g n) μ τ η D →
      dev.Friendly (price M.low (plus v id (M.incl z)) + η - Fintype.card X) D z := by
  obtain ⟨P⟩ := plan M (plus v id (M.incl z))
  have card : (Fintype.card P.I : ℝ) ≤ 2*Fintype.card X := by
    rw [P.card, two_mul]
    apply (price_card ..).trans
    simp
  filter_upwards [P.model (plus_album lifts id z) d mp τ] with n model
  intro dev prices
  simpa only [P.card] using prices z _ _ card model

/-- The finite simulation theorem at any horizon. For extension of
scalars to larger fields see `Simulates.ascend`. -/
public theorem simulates [Ground K] (M : Mirror s K F) {b : PhaseBase K} (hb : GoodPhase b) :
    Simulates b M.low (fun z y ↦ M.incl z = y) := by
  intro η G D hp X J A Y _ _ _ _ _ w h z z' rz joint a a' ra y y' ry
  obtain rfl := rz
  obtain rfl : a' = M.incl ∘ a := (funext ra).symm
  obtain rfl : y' = M.incl ∘ y := (funext ry).symm
  have inj : Function.Injective h := by
    intro i j e
    exact Sum.inr_injective (joint.injective (show _ * w (h i) = _ * w (h j) by rw [e]))
  obtain ⟨zlow,lifts⟩ := M.album_exists w
  obtain ⟨P⟩ := plan M (effects w (M.incl ∘ y))
  have ym : M.Album (fun n ↦ effects (zlow n) y) (effects w (M.incl ∘ y)) :=
    fun i ↦ (M.const_lifts _).mul (lifts _)
  obtain ⟨δ,dpos,see⟩ := (plus_album lifts h z).sight joint
  obtain ⟨σ,spos,sep⟩ := P.lifts.sight P.ind
  obtain ⟨d,de⟩ := Dial.exists_eq s (lt_min dpos spos)
  obtain ⟨cost,cpos,tame,jsep,ssep⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((lifts.tame d).and ((see d (by rw [de]; exact min_le_left ..)).and
      (sep d (by rw [de]; exact min_le_right ..))))).exists
  obtain ⟨μ,τ,mp,eng⟩ :=
    engine (X := X) (J := J) (Y := Y) (I := P.I) hb cpos hp G D
  obtain ⟨n,e,t,j,u,m,r,f⟩ := ((d.big.eventually eng).and
    (tame.and (jsep.and (ssep.and ((P.model ym d mp τ).and ((P.rich d).and
      (eventually_all.mpr (fun i ↦ reply lifts (a i) d mp τ η D)))))))).exists
  obtain ⟨dev,valid,lower,prices,watch⟩ := e (d.p n) rfl (zlow n) h z inj t j y _ _ u m
  refine ⟨dev,valid,lower, fun i ↦ f i dev prices, ?_⟩
  simpa only [P.card] using watch M.low _ r

end OAI.ArithmeticGeometry.Langlands.Pack.Sim.Mirror
