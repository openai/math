module

public import OAI.NumberTheory.BSD.C03.ExtD.Opt.Lex
public import OAI.NumberTheory.BSD.C03.ExtD.Opt.Reach
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Spec
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD

open HeckeWeil.AR
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open Filter Topology

variable (I : Input)

/-- Operations allowed in request references. -/
abbrev Label (x y : I.S.Obj) :=
  PLift (x = y) ⊕ (I.m.obj y).Cut ⊕ {z // x ⊗ₚ z = y} ⊕ (y ⟶ₚ x)

variable {I}

def sameLabel (x : I.S.Obj) : Label I x x := .inl ⟨rfl⟩

namespace Trial
variable (T : Trial I) {x y : I.S.Obj}

def eval : Label I x y → T.Cut x → T.Cut y
| .inl ⟨h⟩, U => h ▸ U
| .inr (.inl V), _ => T.A.old V
| .inr (.inr (.inl ⟨z,h⟩)), U => h ▸ T.A.right z U
| .inr (.inr (.inr f)), U => (T.A.model.map f).comap U

lemma eval_same (U : T.Cut x) : T.eval (sameLabel x) U = U := rfl

section Limit
variable {ι : Type 1} {u : Ultrafilter ι} {t : ι → Trial I} (L : Limit u t)

lemma Limit.eval_cut (l : Label I x y) (a : ∀ i, (t i).Cut x) :
    L.trial.eval l (L.lim a) = L.lim (fun i => (t i).eval l (a i)) := by
  rcases l with ⟨⟨rfl⟩⟩ | (U|⟨z,rfl⟩|f)
  · rfl
  · exact (L.lim_old U).symm
  · exact (L.lim_right z a).symm
  · exact (L.lim_comap f a).symm

lemma Limit.gap_lim (a b : ∀ i, (t i).Cut x) :
    Tendsto (fun i => gap (a i) (b i)) u (𝓝 (gap (L.lim a) (L.lim b))) := by
  unfold gap
  rw [← L.lim_inf]
  exact (L.len_lim a).sub (L.len_lim _)

lemma Limit.usc (a : ∀ i, (t i).Cut x) (ha : ∀ i, ((t i).cost.d x).reg (a i)) (d : ℝ)
    (hd : ∀ᶠ i in (u : Filter ι), d ≤ ((t i).cost.d x).d (a i)) :
    (L.trial.cost.d x).reg (L.lim a) ∧ d ≤ (L.trial.cost.d x).d (L.lim a) :=
  L.d_lim a tendsto_const_nhds (hd.mono fun i h => ⟨ha i, h⟩)

end Limit

lemma game_bound (I : Input) (x : I.S.Obj) :
    ∃ C, ∀ (T : Trial I) (a), (T.cost.d x).reg a → (T.cost.d x).d a ≤ C := by
  obtain ⟨c, hc, h⟩ := bounded_exists I x
  exact ⟨c * (I.m.obj x).vol, fun T a ha => ((h T).upper ha).trans
    (mul_le_mul_of_nonneg_left ((len_le_total a).trans_eq (T.vol _)) hc)⟩

end Trial

variable (I : Input)

abbrev Req (x : I.S.Obj) := Ask (fun _ => Bid) (Label I) x
abbrev Ix := Ask.Idx (fun _ => Bid) (Label I)
abbrev Ptr (x : I.S.Obj) := Ask.Ptr (fun _ => Bid) (Label I) x

variable {I} {x y : I.S.Obj}

def ask (b : Bid) (p : Penalty (Ptr I x)) : Req I x :=
  Ask.make b p.entries

lemma ask_data (b : Bid) (p : Penalty (Ptr I x)) :
    (ask b p).data = b := rfl

instance : Nonempty (Req I x) :=
  ⟨ask ⟨0, 1, one_pos⟩ 0⟩

def pointers (r : Req I x) : Penalty (Ptr I x) := ⟨r.deps⟩

lemma ptr_lt {r : Req I x} {a} (ha : a ∈ pointers r) :
    a.2.2.idx < r.idx :=
  let ⟨_, h⟩ := Penalty.mem_iff.mp ha
  r.dep_lt h

def direct (r : Req I x) : Ptr I x := ⟨x, sameLabel x, r⟩

structure Assign (T : Trial I) where
  pick (i : Ix I) : T.Cut i.sort

namespace Assign

variable {T T' : Trial I} (A : Assign T)

/-- Generator. -/
def get (r : Req I x) : T.Cut x := A.pick r.idx

def Regular : Prop := ∀ i, (T.cost.d i.sort).reg (A.pick i)

lemma Regular.get {A : Assign T} (h : A.Regular) (r : Req I x) :
    (T.cost.d x).reg (A.get r) := h r.idx

/-- Evaluate a pointer. -/
def read (a : Ptr I x) : T.Cut x := T.eval a.2.1 (A.get a.2.2)

lemma read_direct (r : Req I x) : A.read (direct r) = A.get r := T.eval_same _

/-- Tilt used in scoring. -/
def refs (r : Req I x) : Penalty (T.Cut x) :=
  (pointers r).push A.read

lemma refs_ask (b : Bid) (p : Penalty (Ptr I x)) :
    A.refs (ask b p) = p.push A.read :=
  congrArg (fun p => Penalty.push p A.read) (Penalty.ext (by
    change (Ask.make b p.entries : Req I x).deps = p.entries
    exact Ask.deps_make ..))

/-- Re-evaluated score at an arbitrary cut. -/
def payoff (r : Req I x) (X : T.Cut x) : ℝ :=
  r.data.prize ((T.cost.d x).d X - (A.refs r).cost X) (len X)

/-- Score at the chosen cut. -/
def score (i : Ix I) : ℝ := A.payoff i.node (A.pick i)

lemma score_idx (r : Req I x) : A.score r.idx = A.payoff r (A.get r) := rfl

lemma payoff_bot (r : Req I x) : A.payoff r ⊥ = 0 := by simp [payoff, Bid.prize_zero]

/-- Re-evaluate one request without affecting earlier scores. -/
lemma reset (hA : A.Regular) (i : Ix I) (X : T.Cut i.sort) (hX : (T.cost.d i.sort).reg X) :
    ∃ B : Assign T, B.Regular ∧ (∀ j < i, B.score j = A.score j) ∧
      B.score i = A.payoff i.node X := by
  let B : Assign T := ⟨Function.update A.pick i X⟩
  have hi : B.pick i = X := Function.update_self ..
  have ho (j) (h : j ≠ i) : B.pick j = A.pick j := Function.update_of_ne h ..
  have hp (j) (hj : j ≤ i) : B.payoff j.node = A.payoff j.node := by
    have href : B.refs j.node = A.refs j.node := by
      refine Penalty.push_congr _ fun a ha => ?_
      exact congrArg (T.eval a.2.1) (ho a.2.2.idx ((ptr_lt ha).trans_le hj).ne)
    funext x
    unfold payoff
    rw [href]
  refine ⟨B, fun j => ?_, fun j hj => ?_, ?_⟩
  · by_cases h : j = i
    · subst j; rwa [hi]
    · rw [ho j h]
      exact hA j
  · unfold score
    rw [hp j hj.le, ho j hj.ne]
  · unfold score
    rw [hp i le_rfl, hi]

def push (f : ∀ {x}, T.Cut x → T'.Cut x) : Assign T' :=
  ⟨fun i => f (A.pick i)⟩

lemma Regular.push {A : Assign T} (hA : A.Regular)
    (f : ∀ {x}, T.Cut x → T'.Cut x)
    (h : ∀ x X, (T.cost.d x).reg X → (T'.cost.d x).reg (f X)) :
    (A.push f).Regular :=
  fun i => h _ _ (hA i)

/-- Transport can decrease costs: if pointer operations in the target
give larger cuts, the new penalty refers to larger cuts. -/
lemma cost_push_le
    (f : ∀ {x}, T.Cut x → T'.Cut x)
    (h : ∀ {x y} (l : Label I x y) X, f (T.eval l X) ≤ T'.eval l (f X))
    (r : Req I x) (Y : T'.Cut x) :
    ((A.push f).refs r).cost Y ≤ ((A.refs r).push f).cost Y := by
  unfold refs
  rw [Penalty.push_push]
  exact Penalty.cost_push_anti _ (fun a _ => h a.2.1 (A.get a.2.2)) _

end Assign

/-! ## Lexicographic choice -/

/-- A starting trial. The mixed-grid hypothesis providing this won't
be used in the choice argument itself. -/
class HasStart (I : Input) : Prop where
  initial : ∃ T : Trial I, T.err = 0

section Choice

def game (I : Input) [HasStart I] :
    Game (Ix I) (Σ T : Trial I, {A : Assign T // A.Regular}) where
  err s := s.1.err
  score s := s.2.1.score
  init := by
    obtain ⟨T, h⟩ := HasStart.initial (I := I)
    exact ⟨⟨T, ⟨fun _ => ⊥⟩, fun _ => Degree.reg_bot _⟩, h.le⟩
  reset := by
    rintro ⟨T, A, hA⟩ i
    obtain ⟨B, hB, hp, hi⟩ := A.reset hA i _ (Degree.reg_bot _)
    exact ⟨⟨T,B,hB⟩, le_rfl, hp, (hi.trans (A.payoff_bot _)).ge⟩
  bounded i := by
    obtain ⟨C, h⟩ := Trial.game_bound I i.sort
    refine ⟨C + |i.node.data.t| * (I.m.obj i.sort).vol + (I.m.obj i.sort).vol ^ 2 * i.node.data.β,
      ?_⟩
    rintro ⟨T, A, hA⟩
    have hl := (len_le_total (A.pick i)).trans_eq (T.vol _)
    exact i.node.data.prize_bound
      ((sub_le_self _ ((A.refs i.node).cost_nonneg _)).trans (h T _ (hA i)))
      (len_nonneg _) hl

variable [HasStart I]

def value (i : Ix I) : ℝ := (game I).value i

namespace Assign
variable {T : Trial I}

/-- A zero-error trial and assignment realizing all maxima. -/
structure Best (A : Assign T) : Prop where
  err : T.err = 0
  reg : A.Regular
  lower (i) : value i ≤ A.score i

variable {A : Assign T}

lemma Best.payoff_le (h : A.Best) (r : Req I x) {X} (hX : (T.cost.d x).reg X) :
    A.payoff r X ≤ value r.idx := by
  obtain ⟨B, hB, hp, hi⟩ := A.reset h.reg r.idx X hX
  exact hi.ge.trans <| (game I).score_le r.idx (t := ⟨T,B,hB⟩) h.err.le
    (fun j hj => (h.lower j).trans_eq (hp j hj).symm)

lemma Best.eq_value (h : A.Best) (i) : A.score i = value i :=
  le_antisymm (h.payoff_le i.node (h.reg i)) (h.lower i)

lemma Best.maximal (h : A.Best) (r : Req I x) {X} (hX : (T.cost.d x).reg X) :
    A.payoff r X ≤ A.payoff r (A.get r) :=
  (h.payoff_le r hX).trans (h.lower r.idx)

/-- Realize maxima by relaxation. -/
lemma exists_best [Trial.Ops] (I : Input) [HasStart I] :
    ∃ (T : Trial I) (A : Assign T), A.Best := by
  obtain ⟨ι, u, s, hfree, he, h⟩ := (game I).ultraFeasible.{_, _, 1}
  let t := fun j => (s j).1
  let B (j) : Assign (t j) := (s j).2.1
  obtain ⟨L⟩ := Trial.Ops.limit u t hfree he
  let A : Assign L.trial := ⟨fun i => L.lim (fun j => (B j).pick i)⟩
  have lim_read {x} (a : Ptr I x) : A.read a = L.lim (fun j => (B j).read a) :=
    L.eval_cut a.2.1 (fun j => (B j).get a.2.2)
  have realize (i : Ix I) : (L.trial.cost.d i.sort).reg (A.pick i) ∧ value i ≤ A.score i := by
    let X := fun j => (B j).pick i
    have lim_cost : Tendsto (fun j => ((B j).refs i.node).cost (X j)) (u : Filter ι)
        (𝓝 ((A.refs i.node).cost (A.pick i))) := by
      simp only [refs, Penalty.push_cost]
      refine (pointers i.node).tendsto_sum fun a _ => ?_
      rw [lim_read a]
      exact L.gap_lim X _
    exact lim_prize i.node.data (L.usc X (fun j => (s j).2.2 i))
      lim_cost (L.len_lim X) (h i)
  exact ⟨L.trial, A, L.err, fun i => (realize i).1, fun i => (realize i).2⟩

/-- Small expected positive excess after any re-evaluation. -/
lemma expected_reset (r : Req I x) (a : ℝ) (ha : 0 < a) :
    ∃ b > 0, ∀ {ι : Type} [Fintype ι] (w : ι → ℝ), (∀ k, 0 ≤ w k) →
    ∀ (t : ι → Trial I) (B : ∀ k, Assign (t k)), (∀ k, (B k).Regular) →
      (∀ k, (t k).err ≤ b) →
      (∀ j < r.idx, 0 ≤ mean w (fun k => (B k).score j - value j)) →
      ∀ (X : ∀ k, (t k).Cut x), (∀ k, ((t k).cost.d x).reg (X k)) →
      mean w (fun k => max ((B k).payoff r (X k) - value r.idx) 0) ≤ (∑ k, w k) * a := by
  obtain ⟨b, hb, h⟩ := (game I).expected r.idx a ha
  refine ⟨b, hb, ?_⟩
  intro ι _ w hw t B hB he hp X hX
  choose C hC hc hi using fun k => (B k).reset (hB k) r.idx _ (hX k)
  have hprev (j) (hj : j < r.idx) : 0 ≤ mean w (fun k => (C k).score j - value j) := by
    simpa only [fun k => hc k j hj] using hp j hj
  have hpost := h w hw (fun k => ⟨t k, C k, hC k⟩) he hprev
  exact (mean_mono hw (fun k => max_le_max (sub_le_sub (hi k).ge le_rfl) le_rfl)).trans hpost

end Assign

end Choice

/-! ## Closure of the generators -/

namespace Assign

variable {T : Trial I} (A : Assign T)

/-- Retained cuts. -/
def kept (x : I.S.Obj) : Set (T.Cut x) :=
  closure (Set.range A.get)

lemma closed_kept (x : I.S.Obj) : IsClosed (A.kept x) := isClosed_closure

lemma get_mem (r : Req I x) : A.get r ∈ A.kept x :=
  subset_closure (Set.mem_range_self r)

lemma pick_mem (i : Ix I) : A.pick i ∈ A.kept i.sort := A.get_mem i.node

lemma kept_induction {p : T.Cut x → Prop} (hp : IsClosed {X | p X})
    (hg : ∀ r, p (A.get r)) {X} (hX : X ∈ A.kept x) : p X :=
  closure_minimal (Set.range_subset_iff.mpr hg) hp hX

variable [HasStart I] {A}

namespace Best

lemma keep_pair (h : A.Best) (u v : Ptr I x)
    (hu : (T.cost.d x).reg (A.read u)) (hv : (T.cost.d x).reg (A.read v)) :
    A.read u ⊓ A.read v ∈ A.kept x ∧ A.read u ⊔ A.read v ∈ A.kept x := by
  apply retain_pair (T.cost.d x) _ hu hv
  intro b c hc
  let p := Penalty.one c u + Penalty.one c v
  let r := ask b p
  refine ⟨A.get r, Set.mem_range_self _, fun a ha => ?_⟩
  simpa only [payoff, r, ask_data, refs_ask, p, Penalty.add_push, Penalty.one_push,
    Penalty.add_cost, Penalty.one_cost, max_eq_left hc] using h.maximal r ha

lemma eval_get_mem (h : A.Best) (l : Label I x y) (r : Req I x)
    (hr : (T.cost.d y).reg (T.eval l (A.get r))) :
    T.eval l (A.get r) ∈ A.kept y := by
  let u : Ptr I y := ⟨x,l,r⟩
  change A.read u ∈ A.kept y
  simpa only [inf_idem] using (h.keep_pair u u hr hr).1

lemma eval_mem (h : A.Best) (l : Label I x y) (hc : Continuous (T.eval l))
    (hr : ∀ X, (T.cost.d x).reg X → (T.cost.d y).reg (T.eval l X)) {X} (hX : X ∈ A.kept x) :
    T.eval l X ∈ A.kept y :=
  A.kept_induction ((A.closed_kept y).preimage hc)
    (fun r => h.eval_get_mem l r (hr _ (h.reg.get r))) hX

private lemma keep_pair_gen (h : A.Best) (r s : Req I x) :
    A.get r ⊓ A.get s ∈ A.kept x ∧ A.get r ⊔ A.get s ∈ A.kept x := by
  have good (r) : (T.cost.d x).reg (A.read (direct r)) :=
    (A.read_direct _).symm ▸ h.reg.get r
  simpa only [read_direct] using h.keep_pair _ _ (good r) (good s)

lemma inf_mem (h : A.Best) {X Y} (hX : X ∈ A.kept x) (hY : Y ∈ A.kept x) :
    X ⊓ Y ∈ A.kept x :=
  A.kept_induction ((A.closed_kept x).preimage (continuous_id.inf continuous_const))
    (fun r => A.kept_induction ((A.closed_kept x).preimage (continuous_const.inf continuous_id))
      (fun s => (h.keep_pair_gen r s).1) hY) hX

lemma sup_mem (h : A.Best) {X Y} (hX : X ∈ A.kept x) (hY : Y ∈ A.kept x) :
    X ⊔ Y ∈ A.kept x :=
  A.kept_induction ((A.closed_kept x).preimage (continuous_id.sup continuous_const))
    (fun r => A.kept_induction ((A.closed_kept x).preimage (continuous_const.sup continuous_id))
      (fun s => (h.keep_pair_gen r s).2) hY) hX

lemma dense (h : A.Best) {X} (hX : X ∈ A.kept x) :
    X ∈ closure {Y | Y ∈ A.kept x ∧ (T.cost.d x).reg Y} := by
  change X ∈ closure (Set.range A.get) at hX
  refine closure_mono ?_ hX
  exact Set.range_subset_iff.mpr fun r => ⟨A.get_mem r, h.reg.get r⟩

end Best
end Assign

/-! ## Comparing tilted optima

Take a penalty with retained references. Approximate them by generators
and use a small positive quadratic coefficient to create a request mimicking
the tilted objective. This request is also usable on random new trials,
provided the weighted mean of each gap is controlled. We get an upper
bound in terms of a *generator's* performance at the original objective in
the original trial.

We'll specialize two ways: (1) to a deterministic pushforward (including the
identity); (2) to the finite sampling in the conditioning procedure.
-/

lemma mean_sum_le {ι α : Type*} [Fintype ι] (w : ι → ℝ)
    (p : Penalty α) {f : ι → α → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ p, mean w (fun i => f i a) ≤ g a) :
    mean w (fun i => p.sum (f i)) ≤ p.sum g := by
  induction p using Penalty.induction with
  | zero => rw [show (fun i => (0 : Penalty α).sum (f i)) = (fun _ => 0) by rfl,
      mean_zero, Penalty.zero_sum]
  | cons c hc a p ih =>
    simp only [Penalty.add_sum, Penalty.one_sum, mean_add, mean_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (le_max_right ..))
      (ih (fun a ha => h a ((Penalty.mem_add ..).mpr (.inr ha))))

def tiltscore (T : Trial I) (p : Penalty (T.Cut x)) (t : ℝ) (X : T.Cut x) : ℝ :=
  (T.cost.d x).d X - p.cost X - t * len X

namespace Assign

variable {T : Trial I} {A : Assign T}

private lemma approximate_gen (p : Penalty (T.Cut x))
    (hp : ∀ Y ∈ p, Y ∈ A.kept x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : T.Cut x → Req I x,
      p.sum (fun Y => gap (A.get (r Y)) Y) ≤ δ ∧
      p.sum (fun Y => gap Y (A.get (r Y))) ≤ δ := by
  obtain ⟨ε, he, hε⟩ := room p.mass hδ
  have near (Y) (hY : Y ∈ p) :
      ∃ r, gap (A.get r) Y ≤ ε ∧ gap Y (A.get r) ≤ ε := by
    obtain ⟨_, ⟨r,rfl⟩, hr⟩ := Metric.mem_closure_iff.mp (hp Y hY) ε he
    rw [dist_eq_d1] at hr
    exact ⟨r, (gap_le_d1 ..).trans ((d1_comm ..).trans_le hr.le), (gap_le_d1 ..).trans hr.le⟩
  choose! r hr using near
  have small : p.sum (fun _ => ε) ≤ δ := (p.sum_const ε).trans_le hε.le
  exact ⟨r, (p.sum_mono fun Y hY => (hr Y hY).1).trans small,
    (p.sum_mono fun Y hY => (hr Y hY).2).trans small⟩

private lemma compare_tilt {a r b e d c v m s : ℝ}
    (he : 0 ≤ e) (hd : 0 ≤ d)
    (hv : v ≤ s + (d + d))
    (ha : a - b - r ≤ m)
    (hc : b - c ≤ e) :
    max (a - c - r - s) 0 ≤ max (m - v) 0 + (e + (d + d)) := by
  apply max_le
  · refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    linear_combination hv + ha + hc
  · exact add_nonneg (le_max_right ..) (add_nonneg he (add_nonneg hd hd))

private lemma compare_base {v a b c r k d : ℝ}
    (ha : v ≤ a - b - r + k) (hc : c - b ≤ d) (hk : k ≤ d) :
    v ≤ a - c - r + (d + d) := by
  linear_combination ha + hc + hk

variable [HasStart I]

/-- Uniform control of a randomly transported tilted objective above a
deterministic generator score. In addition to the gap condition, the key
hypothesis is that the transports do not reduce any request score *in
expectation*. -/
theorem Best.random (h : A.Best) (p : Penalty (T.Cut x))
    (hp : ∀ Y ∈ p, Y ∈ A.kept x) (t δ : ℝ) (hδ : 0 < δ) :
    ∃ (r : Req I x), ∃ η > 0,
    ∀ {ι : Type} [Fintype ι] (w : ι → ℝ), (∀ k, 0 ≤ w k) →
    ∀ (t' : ι → Trial I) (f : ∀ k {y}, T.Cut y → (t' k).Cut y),
      (∀ k, (t' k).err ≤ η) →
      (∀ k, (A.push (f k)).Regular) →
      (∀ i, 0 ≤ mean w (fun k => (A.push (f k)).score i - value i)) →
      (∀ Y Z : T.Cut x, mean w (fun k => gap (f k Y) (f k Z)) ≤ (∑ k, w k) * gap Y Z) →
      ∀ X : ∀ k, (t' k).Cut x, (∀ k, ((t' k).cost.d x).reg (X k)) →
      mean w (fun k =>
        max (tiltscore (t' k) (p.push (f k)) t (X k) - tiltscore T p t (A.get r)) 0)
        ≤ (∑ k, w k) * δ := by
  let d := δ/4
  have hd : 0 < d := div_pos hδ (by norm_num)
  obtain ⟨q, hq, hq'⟩ := approximate_gen p hp hd
  obtain ⟨β, hβ, hsmall⟩ := room ((total (T.Cut x))^2) hd
  let b : Bid := ⟨t, β, hβ⟩
  let r := ask b (p.push fun Y => direct (q Y))
  have refEq {T' : Trial I} (B : Assign T') :
      B.refs r = p.push (fun Y => B.get (q Y)) := by
    simp only [r, refs_ask, Penalty.push_push, read_direct]
  let g (Y) := A.get (q Y)
  have hbase : value r.idx ≤ tiltscore T p t (A.get r) + (d + d) := by
    have cb := (p.cost_push_sub_le id g (A.get r)).trans hq
    rw [Penalty.push_id, ← refEq A] at cb
    exact compare_base ((h.lower r.idx).trans
      (b.prize_hi _ (len_nonneg (A.get r)) (len_le_total _))) cb hsmall.le
  obtain ⟨η, hη, he⟩ := expected_reset r d hd
  refine ⟨r, η, hη, ?_⟩
  intro ι _ w hw t' f herr hr hpast hgap X hX
  let W := ∑ k, w k
  have hW : 0 ≤ W := Finset.sum_nonneg fun k _ => hw k
  let B (k) := A.push (f k)
  let excess (k) := max ((B k).payoff r (X k) - value r.idx) 0
  have hm : mean w excess ≤ W * d :=
    he w hw t' B hr herr (fun j _ => hpast j) X hX
  let e (k) := p.sum (fun Y => gap (f k Y) (f k (g Y)))
  have hcost : mean w e ≤ W * d :=
    (mean_sum_le w p (f := fun k Y => gap (f k Y) (f k (g Y)))
      (g := fun Y => W * gap Y (g Y)) (fun Y _ => hgap Y (g Y))).trans
      ((p.sum_mul' ..).trans_le (mul_le_mul_of_nonneg_left hq' hW))
  calc
    _ ≤ mean w (fun k => excess k + (e k + (d+d))) := by
      refine mean_mono hw (fun k => ?_)
      have hc : ((B k).refs r).cost (X k) - (p.push (f k)).cost (X k) ≤ e k := by
        rw [refEq]
        exact p.cost_push_sub_le (fun Y => f k (g Y)) (f k) (X k)
      exact compare_tilt (show 0 ≤ e k from p.sum_nonneg fun _ _ => gap_nonneg ..)
        hd.le hbase (b.prize_lo _ _) hc
    _ ≤ W * d + (W * d + W * (d+d)) := by
      rw [mean_add, mean_add, mean_const]
      exact add_le_add hm (add_le_add hcost le_rfl)
    _ = W * δ := by dsimp only [d]; ring

/-- Deterministic specialization. -/
lemma Best.single (h : A.Best) (p : Penalty (T.Cut x))
    (hp : ∀ Y ∈ p, Y ∈ A.kept x) (t δ : ℝ) (hδ : 0 < δ)
    {T' : Trial I} (f : ∀ {y}, T.Cut y → T'.Cut y)
    (hf : (A.push f).Best)
    (hgap : ∀ Y Z : T.Cut x, gap (f Y) (f Z) = gap Y Z) :
    ∃ r : Req I x, ∀ X, (T'.cost.d x).reg X →
      tiltscore T' (p.push f) t X ≤ tiltscore T p t (A.get r) + δ := by
  obtain ⟨r, η, hη, he⟩ := h.random p hp t δ hδ
  let w (_ : Unit) := (1:ℝ)
  refine ⟨r, fun X hX => sub_le_iff_le_add'.mp ?_⟩
  have h' := he w (fun _ => zero_le_one) (fun _ => T') (fun _ => f)
    (fun _ => hf.err.trans_le hη.le) (fun _ => hf.reg)
    (fun i => mean_nonneg (fun _ => zero_le_one) (fun _ => sub_nonneg.mpr (hf.lower i)))
    (fun Y Z => le_of_eq ((mean_const _ _).trans (congrArg _ (hgap Y Z))))
    (fun _ => X) (fun _ => hX)
  refine (le_max_left _ 0).trans ?_
  simpa only [mean_const, w, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
    one_smul, one_mul] using h'

end Assign

end OAI.NumberTheory.BSD.C03.ExtD
