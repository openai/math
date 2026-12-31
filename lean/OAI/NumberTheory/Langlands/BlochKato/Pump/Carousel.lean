module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Rack
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Pressurized
public import OAI.NumberTheory.Langlands.EN.EntropyPull
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegreeAPI
import OAI.NumberTheory.Langlands.BlochKato.Earn
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.CAT0ConvexMinimization

/-!
# Rack at each replica stage

Interpret a stage point in calibrated units as a raw physical point
(`wind`), so it inserts unscaled into the replica.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F] {A A' : Lab finiteKit}

structure Carousel (F : Fam B.D) [Scene F] [Gates F] where
  K : Kit F
  good : K.Valid
  d : PosReal

namespace Carousel

variable (R : Carousel F) {n : ℕ}

abbrev X := R.K.X
abbrev E := R.K.engine.repl R.d
abbrev Z := replica R.d R.X

@[instance_reducible] def rack (n : ℕ) : Rack F where
  K := R.K
  valid := R.good
  u := repScale R.d n
  pos := repScale_pos ..
  Y := R.X.pull (rep n)
  f := rep n
  load := repeated
  base _ := rfl
  iso _ _ := rfl
  onto _ y := ⟨y, rfl⟩
  load_push _ _ := rfl
  load_tens _ _ := rfl

abbrev Y (n) := (R.rack n).Y
abbrev u (n) := repScale R.d n

lemma pos (n) : 0 < R.u n := repScale_pos ..

def load (x : State (R.Y n) A) : State R.X (rep n A) := x

def wind (x : State (R.Y n) A) := dilate (R.u n)⁻¹ (R.load x)

lemma load_dist (x y : State (R.Y n) A) : dist (R.load x) (R.load y) = dist x y := rfl

variable [RackAPI]

lemma cone : IsCone R.X := R.good.cart.cone

lemma unwind (x : State (R.Y n) A) : dilate (R.u n) (R.wind x) = R.load x := by
  have := R.cone
  rw [wind, dilate_dilate _ (R.pos n).le (by exact inv_nonneg.mpr (R.pos n).le),
    mul_inv_cancel₀ (R.pos n).ne', one_dilate]

lemma wound (x : State R.X (rep n A)) : ∃ y : State (R.Y n) A, R.wind y = x := by
  have := R.cone
  refine ⟨(dilate (R.u n) x : State R.X (rep n A)), ?_⟩
  change dilate _ (dilate _ x) = x
  rw [dilate_dilate _ (inv_nonneg.mpr (R.pos n).le) (R.pos n).le,
    inv_mul_cancel₀ (R.pos n).ne', one_dilate]

lemma dist_wind (x y : State (R.Y n) A) :
    R.u n * dist (R.wind x) (R.wind y) = dist x y := by
  have := R.cone
  rw [← dist_dilate _ _ (R.pos n).le, R.unwind, R.unwind, R.load_dist]

lemma inj {x y : State (R.Y n) A} (e : R.wind x = R.wind y) : x = y := by
  apply dist_eq_zero.mp
  rw [← R.dist_wind, e, dist_self, mul_zero]

lemma wind_zero (n A) : R.wind (0 : State (R.Y n) A) = 0 := by
  have := R.cone
  change dilate _ (0 : State R.X (rep n A)) = _
  simp

lemma wind_push (e : Gate A A') (x : State (R.Y n) A) :
    R.wind (push e x) = push ((rep n).gate e) (R.wind x) := by
  have := R.cone
  rw [wind, wind, push_dilate]; rfl

lemma wind_tens (x : State (R.Y n) A) (y : State (R.Y n) A') :
    R.wind (x ⊗ₑ y) = repTens (R.wind x) (R.wind y) := by
  have := R.cone
  rw [wind, repTens, wind, wind, ← dilate_tens, push_dilate]; rfl

variable [ReplicaAPI]

def insert (n) : (R.Y n).Embed R.Z where
  app x := repEmbed R.d (R.wind x)
  map_zero A := by rw [R.wind_zero, repEmbed_zero]
  map_push e x := by rw [R.wind_push, repEmbed_push]
  map_tens x y := by rw [R.wind_tens, repEmbed_tens]
  isometry A := Isometry.of_dist_eq fun x y =>
    (dist_repEmbed ..).trans (R.dist_wind x y)

lemma foot (x : State R.Z A) (n) :
    ∃ y, ∀ z, dist x (R.insert n y)^2 + dist (R.insert n y) (R.insert n z)^2 ≤
      dist x (R.insert n z)^2 := by
  let g := (R.insert n).app (A := A)
  have hc : GeoConvex (Set.range g) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t _ _
    exact ⟨_, (R.insert n).map_interp a b t⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (hc.strong_dist_sq x).exists_min zero_lt_one
    ((R.insert n).isometry A).isClosedEmbedding.isClosed_range.isComplete ⟨_, Set.mem_range_self 0⟩
    ((continuous_const.dist continuous_id).pow 2).continuousOn ⟨0, fun _ _ => sq_nonneg _⟩
  refine ⟨y, fun z => ?_⟩
  simpa only [one_mul] using hy (g z) (Set.mem_range_self z)

def near (x : State R.Z A) (n) := (R.foot x n).choose

lemma near_le (x : State R.Z A) (z : State (R.Y n) A) :
    dist (R.insert n (R.near x n)) x ≤ dist (R.insert n z) x := by
  rw [dist_comm, dist_comm _ x]
  apply le_of_sq_le_sq _ dist_nonneg
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans ((R.foot x n).choose_spec z)

lemma converges (x : State R.Z A) :
    Tendsto (fun n => R.insert n (R.near x n)) UFrame.omega.f (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (repTo_realizer x).tendsto ε hε] with n h
  obtain ⟨z, hz⟩ := R.wound (repRealizer x n)
  rw [← hz] at h
  exact (R.near_le x z).trans_lt h

lemma near_symm {x : State R.Z A} {e : Gate A A} (h : push e x = x) (n) :
    push e (R.near x n) = R.near x n := by
  let y := R.near x n
  have hy := (R.foot x n).choose_spec (push e y)
  rw [(R.insert n).dist_eq, (R.insert n).map_push] at hy
  change dist x (R.insert n y)^2 + dist y (push e y)^2 ≤ _ at hy
  have g := dist_push e x (R.insert n y)
  rw [h] at g
  rw [g] at hy
  symm
  apply dist_eq_zero.mp
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [hy]) (sq_nonneg _))

/-! ## Fees of insertion -/

end Carousel

namespace Carousel

variable (R : Carousel F) {n : ℕ}

abbrev T := R.rack

abbrev grades : Grades R.X := R.K.toCart.free

abbrev pot := R.grades.mix 1 1

abbrev roof := R.E.free.mix 1 1

abbrev deck (n) := (R.T n).D
abbrev pin (n A) := (R.T n).pin A
abbrev plot (x : State (R.Y n) A) := (R.T n).draw (R.pin n A) x

variable [RackAPI]

lemma law : R.grades.Law := R.good.cart.free.law

omit [RackAPI] in
lemma plot_eq (x : State (R.Y n) A) : R.plot x = R.K.draw (R.pin n A).p (R.load x) :=
  (R.T n).pin_draw x

lemma load_dom (x : State (R.Y n) A) :
    R.load x ∈ (R.pot _).dom ↔ R.plot x ∈ ((R.deck n).pair F.free).dom := by
  rw [R.plot_eq]
  exact and_congr ((R.good.cart.free.draw _ false).mem _ _) ((R.good.cart.free.draw _ true).mem _ _)

lemma fee (x : State (R.Y n) A) : (R.T n).fee x = -(R.u n * R.pot _ (R.load x)) := by
  change -(R.u n * F.free.pot false (R.plot x) + R.u n * F.free.pot true (R.plot x)) =
    -(R.u n * (R.grades _).mix 1 1 (R.load x))
  rw [← mul_add, R.plot_eq, DegreePair.mix_apply _ zero_lt_one zero_lt_one, one_mul, one_mul]
  rw [← (R.good.cart.free.draw _ false).eq, ← (R.good.cart.free.draw _ true).eq]
  rfl

variable [ReplicaGradesAPI]

lemma tunnel : R.pot.Replicates R.roof := by
  have := R.cone
  exact ReplicaGradesAPI.mix R.law 1 1

lemma load_price {x : State (R.Y n) A} (h : R.wind x ∈ (R.pot _).dom) :
    R.load x ∈ (R.pot _).dom ∧ R.pot _ (R.load x) = R.u n * R.pot _ (R.wind x) := by
  rw [← R.unwind]
  exact R.tunnel.stageLaw.map_dilate h (R.pos n).le

lemma wind_dom {x : State (R.Y n) A} (h : R.load x ∈ (R.pot _).dom) :
    R.wind x ∈ (R.pot _).dom :=
  (R.tunnel.stageLaw.map_dilate h (inv_nonneg.mpr (R.pos n).le)).1

lemma wind_price {x : State (R.Y n) A} (h : R.wind x ∈ (R.pot _).dom) :
    (R.T n).fee x = -(R.u n ^ 2 * R.pot _ (R.wind x)) := by
  rw [R.fee, (R.load_price h).2, pow_two, mul_assoc]

lemma cheap [ReplicaAPI] {x : State (R.Y n) A} {k} (h : (R.T n).Fine x k) :
    Free R.E ((R.T n).fee x) (R.insert n x) := by
  have hw := R.wind_dom ((R.load_dom x).2 h.fit.dom)
  have := R.cone
  have w := R.tunnel.stageLaw.dominates (R.tunnel.recovers A) hw
  rw [R.wind_price hw]
  exact ⟨w.1, neg_le_neg w.2⟩

lemma load_slope {x : State (R.Y n) A} {k} (h : (R.pot _).SlopeLe (R.wind x) k) :
    (R.pot _).SlopeLe (R.load x) k := by
  have := R.cone
  refine ⟨(R.load_price h.mem).1, h.nonneg, fun y hy => ?_⟩
  let z : State (R.Y n) A := y
  change R.pot _ (R.load z) - R.pot _ (R.load x) ≤ k * dist (R.load x) (R.load z)
  have hw := R.wind_dom (x := z) hy
  rw [(R.load_price h.mem).2, (R.load_price hw).2, R.load_dist, ← R.dist_wind,
    mul_left_comm k, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.le hw) (R.pos n).le

lemma fit {x : State (R.Y n) A} {k} (h : (R.pot _).SlopeLe (R.wind x) k) :
    (R.deck n).Fit (R.plot x) (R.u n * k) := by
  have s := (R.grades _).slopeLe_of_mix zero_lt_one zero_lt_one
    ((R.law.reserve _).ray zero_lt_one zero_lt_one) (R.load_slope h)
  simp only [mul_zero, sub_zero, Real.sqrt_sq h.nonneg, div_one] at s
  intro i
  rw [R.plot_eq]
  apply (slope_scale _ (R.pos n) ..).mpr
  rw [mul_div_cancel_left₀ _ (R.pos n).ne']
  apply (R.good.cart.free.exactOn i _).slopeLe.mp
  cases i
  · exact s.1
  · exact s.2

lemma soften (x : State (R.Y n) A) :
    ∃ y,
      (R.deck n).Fit (R.plot y) (dist x y) ∧
      (R.T n).fee y + dist x y ^ 2 / 2 = -(R.u n ^ 2 * (R.pot _).M 1 (R.wind x)) ∧
      ∀ g : Gate A A, push g x = x → push g y = y := by
  obtain ⟨y, e⟩ := R.wound ((R.pot _).prox 1 (R.wind x))
  have m := (R.pot _).M_eq zero_lt_one (R.wind x)
  have s := (R.pot _).slopeLe_prox zero_lt_one (R.wind x)
  rw [← e] at m s
  refine ⟨y, ?_, ?_, fun g hx => ?_⟩
  · rw [div_one] at s
    simpa only [R.dist_wind] using R.fit s
  · rw [R.wind_price s.mem, ← R.dist_wind, m]; ring
  apply R.inj
  rw [R.wind_push]
  obtain ⟨d, v⟩ := R.tunnel.stageLaw.map_push ((rep n).gate g) s.mem
  refine Eq.trans ((R.pot _).prox_eq zero_lt_one (R.wind x) d ?_).symm e.symm
  rw [m, v]
  have h := dist_push ((rep n).gate g) (R.wind x) (R.wind y)
  rw [← R.wind_push, hx] at h
  rw [h]

variable [ReplicaAPI]

lemma soft {x : State R.Z A} {h c} (hx : Free R.E h x) (hc : 0 < c) (hcost : h < c^2/2) :
    ∀ᶠ n in UFrame.omega.f, ∃ y,
      (R.deck n).Fit (R.plot y) c ∧
      dist (R.near x n) y ≤ c ∧
      (R.T n).fee y < c^2/2 ∧
      ∀ g : Gate A A, push g x = x → push g y = y := by
  have b : -(R.roof A).M 1 x < c^2/2 :=
    ((neg_le_neg ((R.roof A).le_M_self zero_lt_one hx.mem)).trans hx.le).trans_lt hcost
  have v : RepTo (fun n => R.wind (R.near x n)) x := R.converges x
  filter_upwards [((R.tunnel.recovers A).tendsto_M v zero_lt_one).neg.eventually
    (gt_mem_nhds b)] with n hn
  obtain ⟨y, fy, cy, sy⟩ := R.soften (R.near x n)
  have p := cy.trans_lt hn
  have m := R.tunnel.stageLaw.nonpos ((R.load_dom y).2 fy.dom)
  have v0 : 0 ≤ (R.T n).fee y := by
    rw [R.fee]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (R.pos n).le m)
  have d : dist (R.near x n) y ≤ c := le_of_sq_le_sq (by linarith only [v0, p]) hc.le
  exact ⟨y, fy.mono d, d, (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))).trans_lt p,
    fun g e => sy g (R.near_symm e n)⟩

end Carousel
end OAI.NumberTheory.Langlands.BlochKato.Pump
