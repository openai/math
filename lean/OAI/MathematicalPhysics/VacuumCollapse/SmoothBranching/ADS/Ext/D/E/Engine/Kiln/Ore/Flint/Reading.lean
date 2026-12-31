module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Flint.Flint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Bench
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Formula
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Leading prices through calibrated windows
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Flint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped RealArith

open ZoomCalc Place Elastic Elastic.Symbol Pane Elastic.Taylor Elastic.Taylor.Oven Forge
open scoped Matrix

section
/-! ## Multilinearity, including with inactive legs -/

section
variable {R σ A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] {F : (σ → A) → B}

lemma scale_all {L} (h : Tree.Multi R L F) (w : σ → R) (a : σ → A) :
    F (fun i => w i • a i) = (∏ i ∈ L, w i) • F a := by
  classical
  let b (I : Finset σ) i := if i ∈ I then w i • a i else a i
  have key (I : Finset σ) (hI : I ⊆ L) : F (b I) = (∏ i ∈ I, w i) • F a := by
    induction I using Finset.induction_on with
    | empty => simp [b]
    | @insert i I hi ih =>
        obtain ⟨hiL, hI⟩ := Finset.insert_subset_iff.mp hI
        rw [Finset.prod_insert hi, mul_smul, ← ih hI]
        rw [h.lin (a := b I) (b := b I) (s := w i) (t := 0) hiL, zero_smul, add_zero]
        · simp [b, hi]
        · intro j _ hji; simp [b, hji]
  rw [← key L (by exact le_rfl)]
  exact h.congr fun i hi => by simp [b, hi]

lemma multi_sum [Fintype σ] [DecidableEq σ]
    (h : Tree.Multi R Finset.univ F) (a : σ → Fin 2 → A) (w : σ → Fin 2 → R) :
    F (fun i => ∑ j, w i j • a i j) =
      ∑ u : σ → Fin 2, (∏ i, w i (u i)) • F (fun i => a i (u i)) := by
  let f : MultilinearMap R (fun _ : σ => A) B := {
    toFun := F
    map_update_add' := by
      intro _ m i x y
      rw [h.lin (a := Function.update m i x) (b := Function.update m i y)
        (s := 1) (t := 1) (Finset.mem_univ i), one_smul, one_smul]
      · simp
      · intro j _ hji; simp [hji]
    map_update_smul' := by
      intro _ m i c x
      rw [h.lin (a := Function.update m i x) (b := Function.update m i x)
        (s := c) (t := 0) (Finset.mem_univ i), zero_smul, add_zero]
      · simp
      · intro j _ hji; simp [hji] }
  exact (f.map_sum (fun i j => w i j • a i j)).trans (Finset.sum_congr rfl fun u _ =>
    f.map_smul_univ (fun i => w i (u i)) (fun i => a i (u i)))
end

/-! ## The pilot in plane geometry -/

variable [Zoom] {σ : Type} (s : Sample σ K) (f : σ → SW.Lane KC)

def pilot : Pilot σ where
  g := cm Symbol.eta
  p i := cv (s.w i • s.p i)
  h i := SW.writeTT (purePol (s.p i)) (f i)

lemma cv_zero : cv 0 = 0 := funext fun _ => KC.ofK_zero

lemma cv_smul (c : K) (v : K4) : cv (c • v) = (c : KC) • cv v :=
  funext fun _ => KC.ofK_mul _ _

lemma cm_pair (x y : SW.Mat K) : EE.pair (cm x) (cm y) = ↑(EE.pair x y) := by
  simp [EE.pair, cm, KC.ofK_sum, KC.ofK_mul]

lemma cm_tt {u : SW.Mat K} {p v h} (a : SW.TT u p v h) :
    SW.TT (cm u) (cv p) (cv v) (cm h) := by
  refine ⟨⟨a.1.1.map KC.ofK, ?_⟩, ?_, ?_⟩
  · rw [← cm_vec, a.1.2, cv_zero]
  · rw [← cm_vec, ← cm_vec, a.2.1, cv_zero]
  · rw [cm_pair, a.2.2, KC.ofK_zero]

lemma eta_inv : (Symbol.eta : SW.Mat K)⁻¹ = Symbol.eta :=
  Matrix.inv_eq_left_inv eta_sq

lemma inv_eta : (cm Symbol.eta)⁻¹ = cm Symbol.eta := by
  apply Matrix.inv_eq_left_inv
  rw [← cm_mul, eta_sq]
  exact map_one (algebraMap K KC).mapMatrix

lemma pilot_metric : EE.IsMetric (pilot s f).g := by
  show EE.IsMetric (cm Symbol.eta)
  have m : EE.IsMetric (Symbol.eta : SW.Mat K) := eta_metric
  refine ⟨m.1.map KC.ofK, ?_⟩
  rw [cm_det]
  exact m.2.map (algebraMap K KC)

open SW.Rosen in
lemma polarizations (i : σ) (j : Fin 2) :
    cm (Gen.pol 1 1 (s.velocity i) j) = purePol (s.p i) j := by
  have c : co 1 1 (s.velocity i) = pureCo (s.p i) := by
    funext n
    fin_cases n <;>
      simp [co, vec, pureCo, Sample.p, Sample.velocity, dotProduct, Fin.sum_univ_two]
  rw [Gen.pol, c, purePol]
  generalize pureCo (s.p i) = r
  ext k l : 1
  by_cases h : j = 0
  · simp [SW.pols, h, Matrix.vecMulVec, cm, cv, KC.ofK_mul, KC.ofK_sub]
  · simp [SW.pols, h, EE.sym, cm, cv, KC.ofK_mul, KC.ofK_add]

open SW.Rosen SW.Theory in
lemma pure_tt [SW.Theory] (i : σ) (j : Fin 2) :
    SW.TT (cm Symbol.eta) (cv (s.p i)) (cv (gauge 1)) (purePol (s.p i) j) := by
  have r := frame_pols
    (setup_rosen Matrix.isSymm_one (one_mul _) (one_mul _) (s.velocity i))
    (sq_rosen _ _ _)
    (coframe_rosen (pol := 1) Matrix.isSymm_one (one_mul _) (by simp) (one_mul _) _)
  have e : mom 1 (s.velocity i) 1 = s.p i := by rw [mom, s.omega, one_smul]; rfl
  rw [rosen_metric, e] at r
  rw [← polarizations]
  exact cm_tt (r.tt j)

lemma pilot_polar [SW.Theory] (i : σ) :
    Tree.Polar (pilot s f).g ((pilot s f).p i) ((pilot s f).h i) := by
  have h : SW.TT (cm Symbol.eta) (cv (s.p i)) (cv (SW.Rosen.gauge 1)) ((pilot s f).h i) := by
    dsimp [pilot]
    rw [SW.writeTT, Fin.sum_univ_two]
    exact ((pure_tt s i 0).smul _).add ((pure_tt s i 1).smul _)
  have g : (pilot s f).g⁻¹ = cm Symbol.eta := inv_eta
  refine ⟨?_, h.1.1, ?_, g.symm ▸ h.2.2⟩
  · rw [Tree.sq, Tree.dot, g]
    change SW.sq _ (cv _) = _
    rw [cm_sq, ← rosen_metric, ← s.mom, SW.Theory.sq_rosen, KC.ofK_zero]
  · have p : (pilot s f).p i = (s.w i : KC) • _ := cv_smul _ _
    rw [g, p, Matrix.mulVec_smul, Matrix.mulVec_smul, h.2.1, smul_zero]

lemma pilot_dual (i : σ) :
    (pilot s f).g⁻¹ *ᵥ (pilot s f).p i = (s.w i : KC) • cv (s.k i) := by
  dsimp [pilot]
  rw [inv_eta, ← cm_vec, Matrix.mulVec_smul, s.eta_p, cv_smul]

lemma pilot_dot (i : σ) (o : K4) :
    Tree.dot (pilot s f).g (cv o) ((pilot s f).p i) =
      (s.w i : KC) * KC.ofK (o ⬝ᵥ s.k i) := by
  rw [Tree.dot, pilot_dual, dotProduct_smul, cv_dot]; rfl

lemma pilot_mom (L : Finset σ) :
    Tree.mom (pilot s f).p L = cv (s.moment L) := by
  funext n
  simp [pilot, Tree.mom, cv, Sample.moment, Finset.sum_apply, KC.ofK_sum]

lemma pilot_long (L : Finset σ) :
    Tree.mom (pilot s f).p L 0 = ↑(s.long L) := by
  rw [pilot_mom]
  simp [cv, Sample.long, Sample.moment, Sample.p, Finset.sum_apply]

lemma pilot_sq (L : Finset σ) :
    Tree.sq (pilot s f).g (Tree.mom (pilot s f).p L) = ↑(s.square L) := by
  rw [pilot_mom, Tree.sq, Tree.dot]
  have g : (pilot s f).g⁻¹ = cm Symbol.eta := inv_eta
  rw [g, ← cm_vec, cv_dot]; rfl

/-! ## Tree amplitudes and optics -/

lemma pilot_map (L : Finset σ) :
    Tree.Map (algebraMap K KC) L (SW.Rosen.metric 1) (pilot s f).g
      (Gen.momenta 1 s.velocity s.w) (pilot s f).p :=
  ⟨by rw [rosen_metric]; rfl, fun i _ => by rw [s.momenta]; rfl⟩

section
variable [Tree.Theory] [Fintype σ]

lemma pure_amp (u : σ → Fin 2) :
    Tree.amp (pilot s f).g (pilot s f).p (fun i => purePol (s.p i) (u i)) Finset.univ =
      ↑(s.action u) :=
  Eq.symm <| (pilot_map s f Finset.univ).amp (h := Gen.basis 1 1 s.velocity u)
    (fun i _ => polarizations s i (u i))

lemma pilot_amp [DecidableEq σ] :
    Tree.amp (pilot s f).g (pilot s f).p (pilot s f).h Finset.univ =
      ∑ u, (∏ i, f i (u i)) * KC.ofK (s.action u) :=
  (multi_sum (Tree.treeFacts (pilot s f).g (pilot s f).p Finset.univ).multi_amp
    (fun i => purePol (s.p i)) f).trans <|
  Finset.sum_congr rfl fun u _ => congrArg (_ * ·) (pure_amp s f u)

omit [Tree.Theory] [Fintype σ] in
lemma white (h : ∀ i, f i 1 = 0) :
    (pilot s f).h = fun i => f i 0 • purePol (s.p i) 0 := by
  funext i
  simp [pilot, SW.writeTT, Fin.sum_univ_two, h]

lemma pilot_amp_white (h : ∀ i, f i 1 = 0) :
    Tree.amp (pilot s f).g (pilot s f).p (pilot s f).h Finset.univ =
      (∏ i, f i 0) * KC.ofK (s.action 0) := by
  rw [white s f h, ← pure_amp s f]
  exact scale_all (Tree.treeFacts _ _ _).multi_amp
    (fun i => f i 0) (fun i => purePol (s.p i) 0)

lemma pure_optic {L : Finset σ} (hL : 2 ≤ L.card) (u : σ → Fin 2) :
    Tree.optic (pilot s f).g (pilot s f).p (fun i => purePol (s.p i) (u i)) axis L =
      ↑(s.optic L u) := by
  refine Eq.symm ((pilot_map s f L).optic (h := Gen.basis 1 1 s.velocity u)
    (fun i _ => polarizations s i (u i)) ?_ hL)
  funext n
  fin_cases n <;> simp [axis, SW.Rosen.gauge, SW.Rosen.vec]

lemma pilot_optic_white {L : Finset σ} (hL : 2 ≤ L.card) (h : ∀ i, f i 1 = 0) :
    Tree.optic (pilot s f).g (pilot s f).p (pilot s f).h axis L =
      KC.ofK (s.optic L 0) * ∏ i ∈ L, f i 0 := by
  rw [white s f h, ← pure_optic s f hL, mul_comm]
  exact scale_all ((Tree.treeFacts _ _ _).multi_optic _ hL)
    (fun i => f i 0) (fun i => purePol (s.p i) 0)
end

/-! ## Receiver contraction -/

/-- Test for a specified polarization basis. -/
def tester (h : Fin 2 → KM) : KM →ₗ[KC] SW.Lane KC where
  toFun F j := EE.pair (h j) F
  map_add' _ _ := funext fun _ => (SW.lin_pair _).map_add _ _
  map_smul' _ _ := funext fun _ => (SW.lin_pair _).map_smul _ _

/-- Test for a soft receiver on the axis. -/
def stripes : KM →ₗ[KC] SW.Lane KC where
  toFun F := ![F 1 1 - F 2 2, 2 * F 1 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring

def receive (q : Option (K × K)) : KM →ₗ[KC] SW.Lane KC :=
  if q.isSome then tester (purePol (receiver q)) else stripes

open Matrix (vecMulVec)

lemma beat (c : Fin 2 → SW.Vec KC) (v : SW.Vec KC) :
    tester (SW.pols c) (vecMulVec v v) = spin (c 1 ⬝ᵥ v) (c 0 ⬝ᵥ v) := by
  have prod (x y : SW.Vec KC) :
      (x ⬝ᵥ v) * (y ⬝ᵥ v) = ∑ i, ∑ j, x i * y j * (v i * v j) := by
    rw [dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  funext j
  change EE.pair (SW.pols c j) (vecMulVec v v) = _
  fin_cases j
  · simp [spin, SW.pols, EE.pair, vecMulVec, pow_two, prod, sub_mul,
      Finset.sum_sub_distrib]
  · have aux (z x : KC) : 2 * z * x = z*x + x*z := by ring
    simp [spin, SW.pols, EE.pair, EE.sym, vecMulVec, aux, prod, add_mul,
      Finset.sum_add_distrib]

lemma pattern_recv (q : Option (K × K)) (i : σ) :
    receive q (vecMulVec (cv (s.k i)) (cv (s.k i))) =
      KC.ofK ∘ pattern q s i := by
  rcases q with _|⟨x,z⟩
  · funext j
    fin_cases j <;>
      simp [receive, stripes, vecMulVec, cv, Sample.k, pattern, spin,
        KC.ofK_mul, KC.ofK_sub, KC.ofK_neg, KC.ofK_pow, KC.ofK_ofNat] <;> ring
  · simp only [receive, Option.isSome_some, ↓reduceIte, purePol, beat, cv_dot]
    have dz : pureCo (receiver (some (x,z))) 0 ⬝ᵥ s.k i = -(s.z i - z) := by
      simp [pureCo, receiver, Sample.k, dotProduct, Fin.sum_univ_four]; ring
    have dx : pureCo (receiver (some (x,z))) 1 ⬝ᵥ s.k i = -(s.x i - x) := by
      simp [pureCo, receiver, Sample.k, dotProduct, Fin.sum_univ_four]; ring
    rw [dz, dx]
    funext j
    fin_cases j <;> simp [pattern, spin, KC.ofK_sub,
      KC.ofK_pow, KC.ofK_mul, KC.ofK_ofNat] <;> ring

variable [Fintype σ]

lemma column_recv (q : Option (K × K)) :
    (-2 : KC) • receive q (stress (pilot s f) Finset.univ (cv (receiver q))) =
      Tree.amp (pilot s f).g (pilot s f).p (pilot s f).h Finset.univ •
        (KC.ofK ∘ column q s) := by
  rw [stress, map_smul, neg_smul, neg_smul, smul_neg, neg_neg, smul_comm]
  congr 1
  rw [map_sum, Finset.smul_sum]
  funext j
  rw [Finset.sum_apply, Function.comp_apply, column, Finset.sum_apply, KC.ofK_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [pilot_dot, pilot_dual, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    map_smul, map_smul, map_smul, pattern_recv]
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, KC.ofK_mul, KC.ofK_div]
  suffices ∀ w d v : KC,
      2 * ((2 * (w * d))⁻¹ * (w * (w * v))) = w / d * v from this _ _ _
  intro w d v
  by_cases h : w = 0
  · simp [h]
  rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev]
  field_simp

omit [Fintype σ] in
lemma split (c : KC) (a : K) (v : Fin 2 → K) :
    (c * KC.ofK a) • (KC.ofK ∘ v) = c • (KC.ofK ∘ (a • v)) := by
  rw [mul_smul]
  congr 1
  exact funext fun _ => (KC.ofK_mul _ _).symm

lemma read_stress [Tree.Theory] [DecidableEq σ] (q : Option (K × K)) :
    (-2 : KC) • receive q (stress (pilot s f) Finset.univ (cv (receiver q))) =
      ∑ u, (∏ i, f i (u i)) • (KC.ofK ∘ (s.action u • column q s)) := by
  rw [column_recv, pilot_amp, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => split _ _ _

lemma read_stress_white [Tree.Theory] (h : ∀ i, f i 1 = 0) (q : Option (K × K)) :
    (-2 : KC) • receive q (stress (pilot s f) Finset.univ (cv (receiver q))) =
      (∏ i, f i 0) • (KC.ofK ∘ (s.action 0 • column q s)) := by
  rw [column_recv, pilot_amp_white s f h, split]
end

/-! ## Estimates -/

section
variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {x y : A} {p q : ℝ}

lemma inherit_price (hy : Price p y) (e : Price q (x-y)) (h : p ≤ q) : Price p x := by
  simpa only [sub_add_cancel] using (e.mono h).add hy

lemma inherit_low (hy : Low p y) (e : Price q (x-y)) (h : p < q) : Low p x := by
  simpa only [sub_sub_cancel] using hy.sub (e.sub_symm.high h)
end

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {a : Atlas b}

/-! ## Rays in through a pane -/

structure Hall (a : Atlas b) : Prop extends a.Tariff where
  venue : a.Venue
  receipt {c j} : a.works c j → a.Receipt c j
  blades {c j} : a.works c j → a.Blades c j
  pilot {c r} : a.works c r.node.job → Price 0 (a.line c r).pilot
  close {c r} : a.works c r.node.job → ∀ i, Price (b.i 13)
    ((a.line c r).level i - if i = (r.node.date, .head) then (a.line c r).pilot else 0)
  conserve {c n} : a.works c n.job → ∀ e,
    dims.bill (fun i => (a.lines c n i).pilot • (a.lines c n i).momentum) e = 0

namespace Hall
variable (h : Hall a)
include h

lemma base_le (n : Node b.page) : Rung.freq * b.d ≤ rate b n := by
  apply le_add_of_nonneg_right; exact mul_nonneg (by positivity) (by eprice [h.f])

lemma freq (n : Node b.page) : ExactPrice (-rate b n) (a.freq n) := by
  unfold rate
  rw [neg_add, ← neg_mul _ (b.i 16)]
  exact h.base.mul (ExactPrice.mon _)

lemma large (n : Node b.page) : b.d ≤ rate b n - b.i 15 := by
  apply le_sub_iff_add_le.mpr
  exact le_trans (by eprice [h.f]) (h.base_le n)

lemma gap : b.i 15 < b.i 51 := by eprice [h.f]
lemma soft : b.i 51 < b.d / 1000 := by eprice [h.f]
lemma pos : 0 < b.i 51 := by eprice [h.f]
lemma pos15 : 0 < b.i 15 := by eprice [h.f]
lemma gain : b.i 12 < b.i 15 := by eprice [h.f]
lemma pos12 : 0 < b.i 12 := by eprice [h.f]
lemma top : 100*b.i 50 < b.i 51 := by eprice [h.f]

lemma lifts (r : Ray b.page) :
    Lifts (fun p : a.Cell × Chit b.page K => fee a p.1 r p.2) := by
  have l : Lifts (fun p : a.Cell × Chit b.page K => (a.line p.1 r).level) :=
    (h.venue.read.level.apply r).comp LiftsOn.id.fst (fun _ _ => trivial)
  exact (LiftsOn.const _).mul <| .sum fun i _ =>
    (LiftsOn.id.snd.apply i).mul (l.apply i)

end Hall

structure Valid (a : Atlas b) (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) : Prop where
  works : a.works c r.node.job
  small : Bazaar.Small b x
  visible : r.Visible x
  ne : x ≠ 0

namespace Valid

variable {c : a.Cell} {r : Ray b.page} {x : Chit b.page K} (v : Valid a c r x)

include v

lemma price : Price (-b.i 4) x := fun i => (v.small i).2

variable (h : Hall a)
include h

lemma low : Low (b.i 15) (a.weight c r x) :=
  (h.blades v.works).weight _ _ rfl v.visible v.small v.ne

lemma weight : Price (-b.i 15) (a.weight c r x) := by
  have p : Price 0 (a.line c r).level := fun i =>
    inherit_price (by split; exact h.pilot v.works; exact .zero)
      (h.close v.works i) (by eprice [h.f])
  exact (v.price.dotZ p).mono (by eprice [h.f])

lemma weight_err (head : x (r.node.date, .head) = 1) :
    Price (b.i 12) (a.weight c r x - (a.line c r).pilot) := by
  let y : Chit b.page K := Pi.single (r.node.date, .head) (a.line c r).pilot
  have e : Price (b.i 13) ((a.line c r).level - y) := by
    intro i
    simpa [y, Pi.single_apply] using h.close v.works i
  have d := v.price.dotZ e
  rw [dotProduct_sub, show x ⬝ᵥ y = (a.line c r).pilot from by simp [y, head]] at d
  exact d.mono (by eprice [h.f])

lemma fee_low : Low (-rate b r.node + b.i 15) (fee a c r x) :=
  (h.freq _).low.mul (v.low h)

lemma fee_price : Price (-rate b r.node - b.i 15) (fee a c r x) :=
  (h.freq _).price.mul (v.weight h)

lemma line : Price 0 (a.line c r).momentum := by
  have l := (h.venue.turf v.works).line (r := r) rfl
  have p : Price 0 (a.line c r).vZ := l.z.mono (by eprice [h.f])
  unfold Line.momentum Line.cost
  zprice [p, l.x]

lemma sharp {q} (hq : q ∈ Glass.patch) :
    Price (b.i 51) ((fee a c r x)⁻¹ • (bench a c r x q).p - (a.line c r).momentum) := by
  let y : Slate b.page K := Pi.single r x
  have own : Slate.Owned y r.node.job := by
    intro s hn
    by_cases hr : s = r
    · subst s; rfl
    · exact (hn (by simp [y, hr])).elim
  have p : Price (-b.i 4) y := by
    intro s
    simp only [y, Pi.single_apply]
    split
    · exact v.price
    · exact .zero
  have bell : a.bell c y q = (bench a c r x q).p := by
    rw [Atlas.bell, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · simp only [y, Pi.single_eq_same]; rfl
    · intro s _ ne
      simp [y, ne, Atlas.graver, Atlas.weight]
  let m := b.boost r.node.date * a.weight c r x
  have blade : a.blade c y = m • (a.line c r).momentum := by
    rw [Atlas.blade, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · simp only [y, Pi.single_eq_same, m]
    · intro s _ ne; simp [y, ne, Atlas.weight]
  have low : Low (0 + b.i 15) m := (h.boost_low _).mul (v.low h)
  have e := ((h.receipt v.works).clear own p).bell hq
  rw [bell, blade] at e
  have d := low.inv.smul e
  rw [smul_sub, inv_smul_smul₀ low.ne_zero, smul_smul, ← mul_inv_rev] at d
  have fee_eq : fee a c r x = a.base * m := mul_assoc _ _ _
  rw [fee_eq]
  exact d.mono (by norm_num; rarith [h.d, h.soft, h.gap])

lemma eik {q} (hq : q ∈ Glass.patch) :
    Price (0.1*b.d) (SW.sq (metric a c q)⁻¹ (bench a c r x q).p / a.base) :=
  (h.receipt v.works).eik rfl v.price _ hq

end Valid

omit [Request] [Design] [Forecast] in
lemma cm_inv (u : SW.Mat K) : cm u⁻¹ = (cm u)⁻¹ := by
  by_cases d : u.det = 0
  · have n : ¬ IsUnit u.det := by simp [d]
    have n' : ¬ IsUnit (cm u).det := by simp [cm_det, d]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ n, Matrix.nonsing_inv_apply_not_isUnit _ n']
    exact map_zero (algebraMap K KC).mapMatrix
  · exact cm_inverse d

/-- Accurate secular frame. -/
structure Scan (b : Book) (B : Bench) (Q : K4) : Prop extends BenchLaw B where
  price : Price 0 B.complexQ
  q_err : Price (b.i 51) (B.complexQ - cv Q)
  near_inv : Price (b.i 51) (B.complexU⁻¹ - cm B.g)
  near_pol : Price (b.i 51) (B.h - purePol Q)

lemma Hall.flat (h : Hall a) (c) {q} (hq : q ∈ Glass.patch) :
    Price (b.i 51) (metric a c q - Glass.plane) :=
  ((h.venue.lit c).flat hq).mono (by norm_num; rarith [h.soft, h.d])

lemma Valid.scan [Pane.Factory] {c r x} (v : Valid a c r x) (h : Hall a)
    {q} (hq : q ∈ Glass.patch) (symm : (metric a c q).IsSymm) :
    Scan b (bench a c r x q) (a.line c r).momentum := by
  let B := bench a c r x q
  let Q := (a.line c r).momentum
  let z := fee a c r x
  let p := z⁻¹ • B.p
  have low := v.fee_low h
  have sharp : Price (b.i 51) (p - Q) := v.sharp h hq
  have sharp0 : Price (b.i 51) (p 0 - 1) := sharp 0
  have l : Low 0 (p 0) := inherit_low ExactPrice.one.low sharp0 h.pos
  have long : Low (-rate b r.node + b.i 15) (B.p 0) := by
    have u := low.mul l
    change Low _ (z * (z⁻¹ * _)) at u
    rwa [mul_inv_cancel_left₀ low.ne_zero, add_zero] at u
  have err : Price (b.i 51) (B.q - Q) := by
    have n : B.q = (p 0)⁻¹ • p := by
      change (B.p 0)⁻¹ • _ = (z⁻¹ * B.p 0)⁻¹ • (z⁻¹ • B.p)
      rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul₀ low.ne_zero]
    have w := l.inv.smul (sharp.sub_trans (by
      simpa only [add_zero, sub_smul, one_smul] using sharp0.sub_symm.smul (v.line h) :
      Price (b.i 51) (Q - (p 0) • Q)))
    rw [smul_sub, inv_smul_smul₀ l.ne_zero, neg_zero, zero_add] at w
    rw [n]; exact w
  have sq : Price (b.i 51) (SW.sq B.g⁻¹ B.q) := by
    have e : Price (0.1*b.d) (SW.sq B.g⁻¹ B.p / a.base) := v.eik h hq
    have g := long.inv.mul (long.inv.mul (e.mul h.base.price))
    rw [div_mul_cancel₀ _ h.base.ne_zero] at g
    rw [Bench.q, SW.sq, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact g.mono (by
      rw [show (0.1 : ℝ) = 1/10 from by norm_num]
      rarith [h.base_le r.node, h.large r.node, h.gap, h.soft, h.d])
  have flat : Price (b.i 51) (B.g - Glass.plane) := h.flat c hq
  have pq : Price 0 B.q := inherit_price (v.line h) err h.pos.le
  have law : BenchLaw B :=
    Pane.Factory.bench ⟨symm, flat.high h.pos, long.ne_zero, pq, sq.high h.pos⟩
  refine ⟨law, price_cv pq, err_cv err, ?_, (law.polar h.pos.le sq flat err).2⟩
  change Price _ ((cm B.u)⁻¹ - cm B.g)
  rw [← cm_inv]; exact err_cm (law.near sq).2

omit [Zoom] [Forecast] in
lemma size : 4 ≤ (Finset.univ : Finset Part).card := by
  simp only [Finset.card_univ, Place.Part, Dim.Part, ZMod.card]
  exact le_trans (by decide) dims.big

namespace Hall
variable (h : Hall a)
include h

lemma low_freq (n : Node b.page) : Low (-b.d) (a.freq n) :=
  (h.freq _).low.mono (by rarith [h.large n, h.pos15])

lemma wide : 100*b.i 50 ≤ b.d := by rarith [h.soft, h.d, h.top]

/-- Loss parameters in the rough and leading uses of Forge. -/
lemma rough :
    0 < b.i 35 ∧ 1000000*b.i 35 < b.i 50 ∧
    b.i 15 ≤ b.i 35 ∧ loss Part (b.i 35) ≤ b.i 40 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · eprice [h.f]
  · eprice [h.f]
  · eprice [h.f]
  · simp only [loss, Nat.card_eq_fintype_card, Place.Part, Dim.Part, ZMod.card]
    change ((Rung.order : ℝ) + 1) * _ * _ ≤ _
    eprice [h.f]

lemma leading :
    1000000*(2*b.i 10) < b.i 50 ∧
    loss Part (2*b.i 10) ≤ b.i 11 := by
  refine ⟨by eprice [h.f], ?_⟩
  simp only [loss, Nat.card_eq_fintype_card, Place.Part, Dim.Part, ZMod.card]
  change ((Rung.order : ℝ) + 1) * _ * _ ≤ _
  eprice [h.f]

lemma pos10 : 0 < b.i 10 := by eprice [h.f]
lemma gain11 : 2*b.i 10 < b.i 11 := by eprice [h.f]
lemma gain12 : 1000*b.i 11 < b.i 12 := by eprice [h.f]

end Hall

omit [Request] [Design] [Forecast] in
lemma half_mul (a : K) : EE.half * a = a/2 := by
  norm_num [EE.half]; ring

namespace Cast
open scoped ZoomCalc.FPrice
variable (t : Cast a)

abbrev P (q) := pilot t.sample (fun i => t.f i q)
abbrev w (i) := a.weight t.c (t.ray i) (t.x i)
abbrev target := a.old t.c t.node
abbrev o := cv (receiver t.target)

structure Clear : Prop extends t.Bright where
  hall : Hall a

lemma velocity (i) : t.sample.p i = (a.line t.c (t.ray i)).momentum := by
  rw [Sample.p, Sample.cost, half_mul]; rfl

lemma k_shape (n : K) (I q) :
    t.k n I q = cv (n⁻¹ • t.Hz I q) := by
  rw [cv_smul, KC.ofK_inv]; rfl

lemma k_sum (I q) :
    t.k t.n I q = ∑ i ∈ I, t.k t.n {i} q := by
  funext j
  simp only [Bar.k, cvec, Pi.smul_apply, Function.comp_apply, Finset.sum_apply,
    Bar.Hz, KC.ofK_sum, Finset.sum_singleton, Finset.smul_sum]

namespace Clear
variable {t} (g : t.Clear) {q : K4}
include g

lemma valid (i) : Valid a t.c (t.ray i) (t.x i) := by
  refine ⟨g.works, g.x i, g.visible i, ?_⟩
  intro e
  have h := g.head i
  simp [e] at h

lemma symm (hq : q ∈ t.S) : (metric a t.c q).IsSymm := by
  have s := (g.hot.metric q hq).1
  rw [g.bg q hq] at s
  ext i j : 1
  exact (algebraMap K KC).injective (s.apply i j)

lemma bench [Pane.Factory] (hq : q ∈ t.S) (i) :
    Scan b (t.lot i q) (t.sample.p i) :=
  t.velocity i ▸ (g.valid i).scan g.hall (g.patch hq) (g.symm hq)

lemma wave (i) : Price 0 (cv (t.sample.p i)) :=
  price_cv (t.velocity i ▸ (g.valid i).line g.hall)

lemma weight_err (i) : Price (b.i 12) ((t.w i : KC) - ↑(t.sample.w i)) := by
  rw [← KC.ofK_sub]
  exact ((g.valid i).weight_err g.hall (g.head i)).ofK

lemma pilot_weight (i) : Price 0 (t.sample.w i) := g.hall.pilot (g.valid i).works

lemma weight (i) : Price 0 (t.w i : KC) :=
  inherit_price (g.pilot_weight i).ofK (g.weight_err i) g.hall.pos12.le

lemma k_single (hq : q ∈ t.S) (i) :
    t.k t.n {i} q = cv (t.n⁻¹ • (t.lot i q).p) := by
  rw [k_shape, Bar.Hz, Finset.sum_singleton, g.note i _ hq]

lemma razor (hq : q ∈ t.S) (i) :
    Price (b.i 51) (t.k t.n {i} q - (t.w i : KC) • cv (t.sample.p i)) := by
  have ne := ((g.valid i).low g.hall).ne_zero
  have d := (g.weight i).smul (err_cv ((g.valid i).sharp g.hall (g.patch hq)))
  change Price _ (_ • (cv ((t.n * t.w i)⁻¹ • (t.lot i q).p) - _)) at d
  rw [zero_add, smul_sub, ← cv_smul, mul_inv_rev, mul_smul, smul_inv_smul₀ ne] at d
  rw [g.k_single hq, velocity]; exact d

lemma note_err (hq : q ∈ t.S) (i) :
    Price (b.i 12) (t.k t.n {i} q - (t.P q).p i) := by
  apply ((g.razor hq i).mono (g.hall.gain.trans g.hall.gap).le).sub_trans
  have d := (g.weight_err i).smul (g.wave i)
  rw [add_zero, sub_smul, ← cv_smul (t.sample.w i)] at d
  exact d

lemma k_err (hq : q ∈ t.S) (I) :
    Price (b.i 12) (t.k t.n I q - Tree.mom (t.P q).p I) := by
  rw [k_sum, Tree.mom, ← Finset.sum_sub_distrib]
  exact .sum fun i _ => g.note_err hq i

lemma pilot_price (q I) : Price 0 (Tree.mom (t.P q).p I) := by
  refine Price.sum fun i _ => ?_
  change Price 0 (cv (_ • _))
  rw [cv_smul]
  simpa only [add_zero] using (g.pilot_weight i).ofK.smul (g.wave i)

lemma slope (hq : q ∈ t.S) (I) : Price 0 (t.k t.n I q) :=
  inherit_price (g.pilot_price q I) (g.k_err hq I) g.hall.pos12.le

lemma drift (hq : q ∈ t.S) : Price (b.i 12) (t.g q - (t.P q).g) := by
  rw [g.bg q hq]
  exact err_cm ((g.hall.flat _ (g.patch hq)).mono (g.hall.gain.trans g.hall.gap).le)

lemma inv_price (hq : q ∈ t.S) : Price 0 (t.g q)⁻¹ := by
  have d := g.hot.det q hq
  rw [← sub_neg_eq_add] at d
  have low := inherit_low ExactPrice.one.neg.low d (by rarith [g.hot.pos])
  simpa using (g.hot.price q hq).matrix_invZ low

omit g in
lemma pilot_inv (t : Cast a) (q) : Price 0 (t.P q).g⁻¹ := by
  change Price 0 (cm Symbol.eta)⁻¹
  rw [inv_eta]
  exact price_cm price_plane

lemma inv_err (hq : q ∈ t.S) : Price (b.i 12) ((t.g q)⁻¹ - (t.P q).g⁻¹) := by
  have d := ((g.inv_price hq).matMul (g.drift hq).sub_symm).matMul (pilot_inv t q)
  have p : EE.IsMetric (t.P q).g := pilot_metric _ _
  rwa [mul_sub, sub_mul, mul_assoc, Matrix.mul_nonsing_inv _ p.2, mul_one,
    Matrix.nonsing_inv_mul _ (g.hot.metric q hq).2, one_mul, zero_add, add_zero] at d

lemma sq_err (hq : q ∈ t.S) (I) :
    Price (b.i 12) (Tree.sq (t.g q) (t.k t.n I q) - KC.ofK (t.sample.square I)) := by
  have p := g.pilot_price q I
  have e := g.k_err hq I
  have m := g.inv_price hq
  have x := e.dotZ (m.mulVec (g.slope hq I))
  have y := p.dotZ (m.mulVec e)
  have z := p.dotZ ((g.inv_err hq).mulVec p)
  rw [sub_dotProduct, add_zero, add_zero] at x
  rw [Matrix.mulVec_sub, dotProduct_sub, zero_add, zero_add] at y
  rw [Matrix.sub_mulVec, dotProduct_sub, add_zero, zero_add] at z
  rw [← pilot_sq t.sample (fun i => t.f i q)]
  exact (x.sub_trans y).sub_trans z

lemma sq_low (hq : q ∈ t.S) {I} (hs : Low (b.i 10) (t.sample.square I)) :
    Low (b.i 10) (Tree.sq (t.g q) (t.k t.n I q)) :=
  inherit_low hs.ofK (g.sq_err hq I) (by eprice [g.hall.f])

lemma virtual {I} (eqs : t.Solves I) (full : t.Full I)
    (hl : Low (b.i 10) (t.sample.long I)) (hs : Low (b.i 10) (t.sample.square I)) :
    t.Virtual (2*b.i 10) t.n I := by
  have le : b.i 10 ≤ 2*b.i 10 := by rarith [g.hall.pos10]
  refine ⟨eqs, fun _ hq => (g.sq_low hq hs).mono le, ?_⟩
  intro q hq
  refine ⟨axis, ?_, ?_, full q hq⟩
  · have p : Price 0 (axis : SW.Vec KC) := by
      intro i
      rw [axis, Pi.single_apply]
      split
      · exact .one
      · exact .zero
    exact p.mono (by rarith [g.hall.pos10])
  · have l : Low (b.i 10) (Tree.mom (t.P q).p I 0) :=
      (pilot_long _ _ _).symm ▸ hl.ofK
    simpa [axis] using (inherit_low l (g.k_err hq I 0) (by eprice [g.hall.f])).mono le

/-! ## Preparing Forge estimates -/

variable [Pane.Factory]

lemma paid {e} (pos : 0 < e) (cheap : 1000000*e < b.i 50) :
    t.Paid (b.i 50) e t.n t.price := by
  refine ⟨pos, cheap, ?_, fun I _ hq => (g.slope hq I).mono (by rarith [pos]), ?_⟩
  · exact (g.hall.low_freq _).mono (by rarith [g.hall.wide])
  · intro i q hq
    apply inherit_price _ (g.lead i q hq)
    · exact le_add_of_nonneg_right (by eprice [g.hall.f])
    · exact Price.sum fun j _ => by
        simpa using (g.launch i q hq j).smul ((g.bench hq i).h j)

lemma lit [SW.Theory] (L) :
    t.Lit (b.i 50) (2*b.i 10) t.n t.price (b.i 12) L t.P := by
  refine ⟨g.paid (by rarith [g.hall.pos10]) g.hall.leading.1, ?_, ?_,
    fun _ _ => pilot_metric _ _, fun _ _ _ _ => pilot_polar _ _ _,
    fun _ => g.drift, fun _ hq i _ => g.note_err hq i, ?_⟩
  · rarith [g.hall.leading.2, g.hall.gain12, g.hall.pos12]
  · eprice [g.hall.f]
  · intro q hq i _
    refine ((g.lead i q hq).mono (add_le_add le_rfl (by eprice [g.hall.f]))).sub_trans ?_
    change Price _ (_ - SW.writeTT _ _)
    rw [SW.writeTT, SW.writeTT, ← Finset.sum_sub_distrib]
    refine Price.sum fun j _ => ?_
    rw [← smul_sub]
    have p := (g.bench hq i).near_pol.mono (g.hall.gain.trans g.hall.gap).le
    exact (g.launch i q hq j).smul (p j)

/-- Use the actual bench along a ray whenever the momentum points that way. -/
lemma balance (hq : q ∈ t.S)
    {r x} (v : Valid a t.c r x)
    {e I c k} (w : t.Block I (t.old r x))
    (ep : 0 ≤ e) (low : Low e (c : KC))
    (cheap : Price 0 c)
    (d : Price (b.i 51) (t.k k I q - c • cv (a.line t.c r).momentum)) :
    t.BalancedAt (b.i 50) e k I q (t.old r x q) := by
  have s := v.scan g.hall (g.patch hq) (g.symm hq)
  have le : -e ≤ 0 := by rarith [ep]
  have gain : 10*b.i 50 ≤ b.i 51 := by rarith [g.hall.top, g.hot.pos]
  refine ⟨s.setup, s.price.mono le, (price_cm s.u).mono le, s.h.mono le, ?_,
    ⟨c, cheap.mono le, low, ?_⟩, w.four q hq, w.read q hq, w.full q hq⟩
  · rw [g.bg q hq]; exact s.near_inv.mono gain
  · have u := cheap.smul s.q_err.sub_symm
    rw [smul_sub, zero_add] at u
    exact (d.sub_trans u).mono gain

/-! ## Star -/

lemma opposite (hq : q ∈ t.S) (star : t.Star) (i) :
    t.BalancedAt (b.i 50) (b.i 35) t.n (univ.erase i) q (t.lot i q) := by
  have low := ((g.valid i).low g.hall).ofK.neg.mono g.hall.rough.2.2.1
  refine g.balance hq (g.valid i) (star.block i) g.hall.rough.1.le low
    (g.weight i).neg ?_
  have all : Price (b.i 51) (t.k t.n univ q) :=
    ((g.hall.low_freq t.node).ofK.inv.smul (price_cv (star.cheap q hq))).mono
      (by rarith [g.hall.soft, g.hall.d])
  have split : t.k t.n univ q =
      t.k t.n (univ.erase i) q + t.k t.n {i} q := by
    rw [k_sum _ univ, k_sum _ (univ.erase i), Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [neg_smul, sub_neg_eq_add, ← t.velocity i]
  have d := all.sub (g.razor hq i)
  rwa [split, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right] at d

lemma rough (hq : q ∈ t.S) (star : t.Star) (I : Finset Part)
    (hn : I.Nonempty) (hi : I ≠ univ) :
    Price ((∑ i ∈ I, t.price i) - b.i 40) (t.y I q) := by
  have paid := g.paid g.hall.rough.1 g.hall.rough.2.1
  refine (g.math.price paid I hn ?_ q hq).mono
    (sub_le_sub le_rfl g.hall.rough.2.2.2)
  intro J hJ pos
  by_cases hmid : J.card + 2 ≤ univ.card
  · exact .inl (star.virtual J ⟨pos,hmid⟩)
  have lt : J.card < univ.card :=
    Finset.card_lt_card ((lt_of_le_of_lt hJ)
      (lt_of_le_of_ne (Finset.subset_univ _) hi))
  have eq : (univ \ J).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ]; omega
  obtain ⟨i,e⟩ := Finset.card_eq_one.mp eq
  have je : J = univ.erase i := by
    rw [← Finset.sdiff_singleton_eq_erase, ← e]
    ext x; simp [univ]
  rw [je]
  exact .inr (fun _ hq => ⟨_, g.opposite hq star i⟩)

/-- Through a half-channel use the pole gauge on the last channel. -/
lemma incident [SW.Theory] {L} (side : t.Side L) :
    t.Incident (b.i 50) (2*b.i 10) t.n t.price (b.i 12) L t.P := by
  have gain : b.i 9 ≤ b.i 10 := by eprice [g.hall.f]
  have le : b.i 10 ≤ 2*b.i 10 := by rarith [g.hall.pos10]
  refine ⟨g.lit L, side.size.1, ?_, ?_, ?_⟩
  · intro I hI pos
    have midI : mid I := ⟨pos, (Nat.add_le_add_right (Finset.card_le_card hI) _).trans side.size.2⟩
    have eqs := (side.virtual I midI).solves
    have sq := (side.sq I pos hI).mono gain
    rcases lt_or_eq_of_le hI with strict|rfl
    · exact g.virtual eqs (side.full _ pos strict)
        ((side.long I (by omega) strict).mono gain) sq
    refine ⟨eqs, fun _ hq => (g.sq_low hq sq).mono le, ?_⟩
    intro q hq
    obtain ⟨r,d,slice⟩ := side.gauge q hq
    refine ⟨_, ?_, ?_, slice⟩
    · exact ((g.inv_price hq).mulVec (inherit_price (g.slope hq I)
        d.sub_symm g.hall.pos12.le)).mono (by rarith [g.hall.pos10])
    · have e := (g.slope hq I).dotZ ((g.inv_price hq).mulVec d.sub_symm)
      rw [Matrix.mulVec_sub, dotProduct_sub] at e
      exact (inherit_low (g.sq_low hq sq) e (by eprice [g.hall.f])).mono le
  · intro I hI pos q hq
    refine ⟨(side.full I pos hI q hq).2, ?_⟩
    rw [P, pilot_long]
    exact (side.long I (by omega) hI).ofK.mono (gain.trans le)
  · intro q _
    rw [P, pilot_long, side.incident, KC.ofK_zero]

lemma half [SW.Theory] [Tree.Theory] {L} (side : t.Side L) (hq : q ∈ t.S) :
    Price ((∑ i ∈ L, t.price i) + b.i 11)
      (t.y L q 0 0 + KC.ofK (t.sample.optic L 0) * ∏ i ∈ L, t.color i q) := by
  have p := g.math.optic (g.incident side) q hq
  rw [P, pilot_optic_white _ _ side.size.1 (fun i => side.blank i _ hq)] at p
  exact p.mono (by rarith [g.hall.gain12, g.hall.pos12])
end Clear

/-! ## Pilot gaps on a pair or cut -/

structure Brass : Prop where
  long (I) (pos : 1 ≤ I.card) (small : I.card + 1 ≤ univ.card) :
    Low (b.i 10) (t.sample.long I)
  sq (I) (mid : mid I) : Low (b.i 10) (t.sample.square I)
  old : Supported t.target
  dot (i) : Low (b.i 10) (receiver t.target ⬝ᵥ t.sample.k i)
  tag : Price (-(2*b.i 10)) t.tag

lemma brass [Boards] (hp : ScopeGlass.Prints a t.node)
    (works : a.works t.c t.node.job)
    (kind : t.node.kind = .cut ∨ t.node.kind = .pair)
    (corner : ∃ b, t.ask.edge = dims.corner t.node.kind b) : t.Brass := by
  obtain ⟨d,e⟩ := corner
  have v := hp.verified works (x := none) trivial kind
  have edge : t.sample = (a.inset t.c t.node none).edge d := by
    unfold sample; rw [e]; rfl
  refine ⟨?_, ?_, v.old, ?_, ?_⟩
  · intro I pos small
    rw [edge]
    exact v.warm.gap (.long d ⟨I, pos, by simpa only [univ, Finset.card_univ] using small⟩)
  · intro I mid
    rw [edge]
    exact v.warm.gap (.square d ⟨I, mid.1, by simpa only [univ, Finset.card_univ] using mid.2⟩)
  · intro i
    rw [edge]
    exact v.pair.dot (d,i)
  · unfold tag; rw [e]; exact v.badge _ _

variable {t}

lemma cut_brass [Boards] (hp : ScopeGlass.Prints a t.node)
    (works : a.works t.c t.node.job) (kind : t.node.kind = .cut) : t.Brass := by
  have any {k} (e : Edge k) (hk : k = .cut) : ∃ d, e = dims.corner k d := by
    subst k; exact ⟨e,rfl⟩
  exact t.brass hp works (.inl kind) (any _ kind)

lemma pair_brass [Boards] (hp : ScopeGlass.Prints a t.node)
    (works : a.works t.c t.node.job) {r x} (pair : t.Pair r x) : t.Brass := by
  obtain ⟨k,c⟩ := (dims.feature_iff_corner _).mp pair.feature
  exact t.brass hp works (.inr k) c

lemma Brass.wt (h : t.Brass) (i) : Low (b.i 10) (t.sample.w i) := by
  have two : 2 ≤ univ.card := le_trans (by decide) size
  simpa only [Sample.long, Finset.sum_singleton] using
    h.long {i} (by simp) (by simpa using two)

omit [Request] [Design] [Forecast] in
lemma target_price {q} (h : Supported q) : Price 0 (cv (receiver q)) := by
  apply price_cv
  rcases q with _|⟨x,z⟩
  · rw [receiver]; zprice []
  · change Price 0 x ∧ Price 0 z at h
    rw [receiver, half_mul]; zprice [h.1, h.2]

omit [Forecast] [Zoom] in
lemma erase_ready (i : Part) : (univ.erase i).Nonempty ∧ univ.erase i ≠ univ := by
  have e : (univ.erase i).card + 1 = univ.card :=
    Finset.card_erase_add_one (Finset.mem_univ _)
  have s : 4 ≤ univ.card := size
  exact ⟨Finset.card_pos.mp (by omega), fun h => by rw [h] at e; omega⟩

namespace Clear
variable (g : t.Clear)
include g

lemma conserved (q) : Tree.mom (t.P q).p univ = 0 := by
  rw [P, pilot_mom, ← cv_zero]
  apply congrArg
  apply Eq.trans _ (g.hall.conserve g.works t.ask.edge)
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (t.velocity i)

/-! ## Applying the burst estimate -/

lemma incoming_null (i) {q κ} (hq : q ∈ t.S) (hk : Low (-b.d) κ) :
    Price (b.i 12) (KC.ofK (t.n / κ) * Tree.sq (t.g q) (t.k t.n {i} q)) := by
  let m := (metric a t.c q)⁻¹
  rw [g.bg q hq, g.k_single hq]
  change Price _ (_ * SW.sq (cm _)⁻¹ _)
  rw [← cm_inv, cm_sq, ← KC.ofK_mul]
  apply Price.ofK
  let p := (t.lot i q).p
  have e : t.n / κ * SW.sq m (t.n⁻¹ • p) = κ⁻¹ * (SW.sq m p / t.n) := by
    rw [SW.sq, SW.sq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_assoc]
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ (show t.n ≠ 0 from (g.hall.freq _).ne_zero)]
    ring
  have d : Price (0.1*b.d) (SW.sq m p / a.base) :=
    (g.valid i).eik g.hall (g.patch hq)
  have d' := d.mul g.hall.base.price
  rw [div_mul_cancel₀ _ g.hall.base.ne_zero] at d'
  rw [e]
  exact (hk.inv.mul (d'.div (g.hall.freq _).low)).mono (by
    rw [show (0.1 : ℝ) = 1/10 from by norm_num]
    rarith [g.hall.d, g.hall.gain, g.hall.gap, g.hall.soft, g.hall.base_le t.node])

lemma burst [Pane.Factory] [SW.Theory] (hard : t.Hard) (h : t.Brass)
    {H : ℝ} (high : b.d ≤ H) {κ : K4 → K}
    (scale : ∀ q ∈ t.S, ExactPrice (-H) (κ q))
    (slow : ∀ q ∈ t.S, Price (b.i 12) (κ q / t.n))
    (total : ∀ q ∈ t.S, Price (b.i 12) (t.k (κ q) univ q - t.o)) :
    t.Burst (b.i 50) (2*b.i 10) t.n t.price (b.i 12) univ t.P κ (fun _ => t.o) := by
  refine g.math.burst ⟨g.lit univ, size, ?_,
    fun i _ => hard.solves _ (erase_ready i).1 (erase_ready i).2,
    fun i _ => hard.full _ (erase_ready i).1 (erase_ready i).2,
    fun q _ => g.conserved q, ?_, ?_, ?_, ⟨H,g.hall.wide.trans high,scale⟩,
    slow, total, fun i _ _ hq => g.incoming_null i hq
      ((scale _ hq).low.mono (neg_le_neg high))⟩
  · intro I _ pos small
    have n : I.Nonempty := Finset.card_pos.mp (by omega)
    have i : I ≠ univ := fun he => by rw [he] at small; omega
    exact g.virtual (hard.solves _ n i) (hard.full _ n i)
      (h.long I (by omega) (by omega)) (h.sq I ⟨pos,small⟩)
  · exact fun _ _ => (target_price h.old).mono (by rarith [g.hall.pos10])
  · intro i _ q _
    change Low _ (KC.ofK (t.sample.w i * 1))
    rw [mul_one]
    exact (h.wt i).ofK.mono (by rarith [g.hall.pos10])
  · intro i _ q _
    rw [o, P, pilot_dot, two_mul]
    exact (h.wt i).ofK.mul (h.dot i).ofK

end Clear

lemma no_target (cut : t.node.kind = .cut) : t.target = none := by
  have lemma₁ (n : Node b.page) (h : n.kind = .cut) : n.prev? = none := by
    cases n using Node.cases
    · rfl
    · cases h
  rw [target, Atlas.old, lemma₁ _ cut]; rfl

omit [Request] [Design] [Forecast] in
lemma stripes_price {p : ℝ} {x : KM} (h : Price p x) :
    Price p ((2 : KC) • stripes x) := by
  have two : Price 0 (2 : KC) := by fprice []
  have y : Price p (stripes x) := by
    intro i
    fin_cases i
    · exact (h 1 1).sub (h 2 2)
    · change Price _ (2 * x 1 2)
      simpa using two.mul (h 1 2)
  simpa using two.smul y

lemma Clear.cut [Pane.Factory] [Tree.Theory] [SW.Theory] (g : t.Clear)
    {H κ} (h : t.Cut H κ) (brass : t.Brass) (q) (hq : q ∈ t.S) :
    let F := KC.ofK (κ q / t.n^3) • t.pre univ q
    Price (t.sum - b.i 11) F ∧
    Price (t.sum + H / 2) (F *ᵥ t.k (κ q) univ q) ∧
    Price (t.sum + 100*b.i 11)
      ((2 : KC) • stripes F + (∏ i, t.color i q) • (KC.ofK ∘ t.tag)) := by
  have no := no_target h.cut
  have burst := g.burst h.toHard brass h.high h.scale h.slow (fun x hx => by
    rw [k_shape, o, no,
      show receiver none = (Pi.single 3 1 : K4) by funext i; fin_cases i <;> rfl]
    exact err_cv (h.fee x hx))
  dsimp only
  refine ⟨(burst.price q hq).mono (sub_le_sub le_rfl g.hall.leading.2), ?_, ?_⟩
  · rw [Matrix.smul_mulVec]
    exact burst.transverse (fun I hi hn => h.solves I hn (ne_of_lt hi)) q hq (h.scale q hq)
  · have e :
        (-2 : KC) • receive t.target (stress (t.P q) univ t.o) =
          (∏ i, t.color i q) • (KC.ofK ∘ t.tag) :=
      read_stress_white t.sample (fun i => t.f i q) (fun i => h.blank i q hq) t.target
    have r : receive t.target = stripes := by rw [no]; rfl
    rw [← e, r, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← map_sub]
    exact (stripes_price (burst.leading q hq)).mono
      (add_le_add le_rfl (by rarith [g.hall.gain12, g.hall.pos12]))

namespace Pair
variable {r : Ray b.page} {x : Chit b.page K}
variable (pair : t.Pair r x)
include pair

lemma target : t.target = some ((a.line t.c r).vX, (a.line t.c r).vZ) := by
  rw [Cast.target, Atlas.old, pair.prev.choose_spec]; rfl

lemma receiver_eq : receiver t.target = (a.line t.c r).momentum := by
  rw [pair.target, receiver, half_mul]; rfl

lemma valid (g : t.Clear) : Valid a t.c r x := by
  have aux {n : Node b.page} {d} (h : n.prev? = some (r,d)) : n.job = r.node.job := by
    cases n using Node.cases
    · cases h
    · rw [Node.prev_kid] at h
      exact congrArg (fun p : Ray b.page × Bool => p.1.node.job) (Option.some.inj h)
  exact ⟨aux pair.prev.choose_spec ▸ g.works, pair.small, pair.visible, pair.ne⟩

lemma slow (g : t.Clear) : Price (b.i 12) (t.fee r x / t.n) := by
  have lt : r.node.date < t.node.date := Node.prior_lt pair.prev.choose_spec
  have d : (r.node.date.val : ℝ) + 1 ≤ t.node.date.val := by
    exact_mod_cast (show r.node.date.val + 1 ≤ t.node.date.val from lt)
  have step : 2*b.i 15 ≤ b.i 16 := by eprice [g.hall.f]
  have gap : rate b r.node + b.i 16 ≤ rate b t.node := by
    unfold rate
    have pos : 0 ≤ b.i 16 := by rarith [g.hall.pos15, step]
    rarith [mul_le_mul_of_nonneg_right d pos]
  exact (((pair.valid g).fee_price g.hall).div (g.hall.freq t.node).low).mono
    (by rarith [gap, step, g.hall.gain])

lemma total (g : t.Clear) (q) (hq : q ∈ t.S) :
    Price (b.i 51) (t.k (t.fee r x) univ q - t.o) := by
  rw [k_shape, o, pair.receiver_eq]
  apply err_cv
  have v := pair.valid g
  have d := (v.fee_low g.hall).inv.smul (pair.fee q hq)
  rw [smul_sub] at d
  exact (d.mono (by rarith [g.hall.large r.node, g.hall.soft, g.hall.d])).sub_trans
    (v.sharp g.hall (g.patch hq))

lemma balanced [Pane.Factory] (g : t.Clear) (q) (hq : q ∈ t.S) :
    t.BalancedAt (b.i 50) (2*b.i 10) (t.fee r x) univ q (t.old r x q) := by
  have pos : 0 ≤ 2*b.i 10 := by rarith [g.hall.pos10]
  refine g.balance hq (pair.valid g) pair.block pos (ExactPrice.one.low.mono pos) .one ?_
  rw [one_smul, ← pair.receiver_eq]; exact pair.total g q hq

lemma burst [Pane.Factory] [SW.Theory] (g : t.Clear) (h : t.Brass) :
    t.Burst (b.i 50) (2*b.i 10) t.n t.price (b.i 12) univ t.P
      (fun _ => t.fee r x) (fun _ => t.o) := by
  have v := pair.valid g
  have low := v.fee_low g.hall
  obtain ⟨p,d⟩ := between (v.fee_price g.hall) low
  refine g.burst pair.toHard h (H := -p)
    (by rarith [d.low_iff.mp low, g.hall.large r.node])
    (fun _ _ => by rw [neg_neg]; exact d) (fun _ _ => pair.slow g) ?_
  exact fun q hq => (pair.total g q hq).mono (g.hall.gain.trans g.hall.gap).le

end Pair

omit [Request] [Design] [Forecast] in
lemma test_price {p q} {d : Fin 2 → KM} {F : KM} (h : Price p d) (k : Price q F) :
    Price (p+q) (tester d F) :=
  fun i => Price.sum (s := Finset.univ) fun j _ => Price.sum (s := Finset.univ) fun l _ =>
    (h i j l).mul (k j l)

omit [Request] [Design] [Forecast] in
lemma tester_sub (d e : Fin 2 → KM) (F : KM) :
    tester d F - tester e F = tester (d-e) F := by
  funext i
  change EE.pair (d i) F - EE.pair (e i) F = EE.pair (d i - e i) F
  simp only [EE.pair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma Clear.old [Pane.Factory] [Tree.Theory] [SW.Theory] (g : t.Clear)
    {r x} (pair : t.Pair r x) (h : t.Brass) (q) (hq : q ∈ t.S) :
    Price (t.sum + b.i 11)
      (KC.ofK (-(2 * t.fee r x) / t.n^3) •
        (t.old r x q).test (t.F univ q) - t.out q) := by
  let c := KC.ofK (t.fee r x / t.n^3)
  let D := (t.old r x q).h
  let e := purePol (a.line t.c r).momentum
  have e_eq : receive t.target = tester e := by
    rw [receive, ite_eq_left (by rw [pair.target]; rfl), pair.receiver_eq]
  have s := (pair.valid g).scan g.hall (g.patch hq) (g.symm hq)
  have err : Price (b.i 51) (D-e) := s.near_pol
  have cheap := inherit_price s.h err.sub_symm g.hall.pos.le
  have burst := pair.burst g h
  let pre := c • t.pre univ q
  have main : Price (t.sum + b.i 12 / 2)
      (tester D (c • t.F univ q) - tester e (stress (t.P q) univ t.o)) := by
    apply Price.sub_trans (b := tester D pre)
    · rw [← map_sub]
      unfold pre
      rw [Bar.pre, Pi.sub_apply, ← smul_sub, sub_sub_cancel]
      exact burst.correction (fun _ => rfl) (pair.balanced g) q hq
    apply Price.sub_trans (b := tester e pre)
    · rw [tester_sub]
      exact (test_price err (burst.price q hq)).mono (by
        unfold Cast.sum
        rarith [g.hall.leading.2, g.hall.gain12, g.hall.pos12, g.hall.gain, g.hall.gap])
    · rw [← map_sub]
      exact (test_price cheap (burst.leading q hq)).mono (by rw [zero_add])
  have out : (-2 : KC) • tester e (stress (t.P q) univ t.o) = t.out q := by
    rw [← e_eq]
    exact read_stress _ _ t.target
  have eq : KC.ofK (-(2*t.fee r x) / t.n^3) = -2 * c := by
    unfold c; rw [neg_div, mul_div_assoc, KC.ofK_neg, KC.ofK_mul, KC.ofK_ofNat, neg_mul]
  change Price _ (_ • tester D (t.F univ q) - _)
  rw [← out, eq, mul_smul, ← smul_sub, ← map_smul]
  have p : Price 0 (-2 : KC) := by fprice []
  exact (p.smul main).mono (by rarith [g.hall.gain12, g.hall.pos12])

lemma Clear.reading [Pane.Factory] [Tree.Theory] [SW.Theory] [Boards]
    (g : t.Clear) (hp : ScopeGlass.Prints a t.node) : t.Reading where
  old h := g.old h (pair_brass hp g.works h)
  cut h := g.cut h (cut_brass hp g.works h.cut)
  priceTag cut := (cut_brass hp g.works cut).tag.mono (neg_le_neg g.hall.gain11.le)
  price h I hn hi _ hq := g.rough hq h I hn hi
  half h _ := g.half h

end Cast

omit [Request] [Design] [Forecast] [Zoom] in
public theorem makeTheory [Pane.Factory] [Tree.Theory] [SW.Theory] : Theory where
  works := by
    intro _ _ _ _ _ _ b a _ _ _ _ h hp
    have g : Hall a := {
      toTariff := h.tariff
      venue := h.toVenue
      receipt := h.receipt
      blades := h.blades
      pilot := fun hw => (h.line _ hw).pilot
      close := fun hw => (h.line _ hw).close
      conserve := fun hw => (h.prepared _ hw).conserved }
    exact {
      freq := g.freq
      fee_lifts := g.lifts
      fee := fun {c r x} hw hx hv hn =>
        have v : Valid a c r x := ⟨hw,hx,hv,hn⟩
        ⟨v.fee_price g,v.fee_low g⟩
      reads := fun t ht => Cast.Clear.reading ⟨ht,g⟩ (hp t.node) }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Flint.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Flint
