module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Row
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Triples
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff

/-!
# Central operators along the construction

This file treats **one output** (before applying its outgoing Tx).
A performance consists of a palette (atom data and incoming Tx),
the actual collisions and a common gain. We give the central
operation, also with its real tangent; purity, disc regularity,
convergence comparison.

For convenience we extend each ray integral by a Hamel linear
extension. This doesn't change it anywhere on the discs in question
and gives literal multilinearity.

Later, `Station` builds gates and certifies that this central operation
represents exactly a physical step (of central propagation).

Contents:
* `Atom.raw`, `Stream`, `Performance.render`, `Clear.tame`
* coalescence estimate `Clear.models`
* rank-one scores from density synthesis, `Score.Works.attains`
* triple smoothing API `Stream.PreSmooth`, `Weaves.smoothing_after`.

Follow the first part down to `Attains`: the desired signal jet from
cut-input jet (x,v) is specified up to infinitesimal errors; the
coalescence estimate lets us instead calculate on the model, where
geometry is fixed standard and "copies" can simply be identical.

Two independent mechanisms follow. Scores prescribe desired
rank-one modes. Three-hop smoothing gives a regularizing effect
through a triple according to certain geometric templates; this
will work despite only knowing *approximation* by the templates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Gauge
open scoped Accelerate FastAdditive
open Ep (K)
variable {n : ℕ}

/-! ## Coalescing geometry -/

/-- Actual and limit collision. -/
structure Near (P : ℋ (Collision n)) (P₀ : Collision n) : Prop where
  limit : P₀.Ok
  ok : Ev P.Ok
  cv : Cv P P₀

theorem cv_unit {x : ℋ ℝ} {a : ℝ} (h : Cv x a) (hne : a ≠ 0) :
    ordinary.Dom (1 : ℋ ℝ) x := by
  by_contra h'
  have : Cv x 0 := cv_zero_iff.mpr (fun h => h' (h.trans (Dom.refl.norm)))
  exact hne (tendsto_nhds_unique h this)

theorem Frame.of_cv {L : ℋ Label} {L₀ : Label} (h : Cv L L₀) (h₀ : L₀.Ok)
    (hok : Ev L.Ok) : Frame ordinary L where
  ok := hok
  ray := (h.post Label.continuous_ray.continuousAt).dom
  proj := (h.post Label.continuous_proj.continuousAt).dom
  lift := (h.post (Label.continuousAt_lift h₀.freq_ne)).dom
  freq := Cv.dom ((h.post Label.continuous_freq.continuousAt).inv₀ h₀.freq_ne)

namespace Near
variable {P : ℋ (Collision n)} {P₀ : Collision n} (h : Near P P₀)

theorem fixed (hp : P₀.Ok) : Near P₀ P₀ :=
  ⟨hp, Ev.all hp, cv_const⟩

include h

theorem leaf (i : Fin n) : Cv (P.leaf i) (P₀.leaf i) :=
  h.cv.post (Collision.continuous_atLeg (.some i)).continuousAt

theorem out : Cv P.out P₀.out := h.cv.post Collision.continuous_out.continuousAt

theorem coeff (hv ho) : Cv (P.coeff hv ho) (P₀.coeff hv ho) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (h.cv.post h.limit.coeff_continuous) hv) ho

theorem shape : Shape ordinary P where
  ok := h.ok
  leaf i := .of_cv (h.leaf i) (h.limit.leaf i) (by evt [h.ok] with g; exact g.leaf i)
  out := .of_cv h.out h.limit.out (by evt [h.ok] with g; exact g.out)
  sep i j hij := by
    have a := (h.leaf j).post Label.continuous_cov.continuousAt
    have b := (h.leaf i).post Label.continuous_ray.continuousAt
    have c : Continuous fun z : X 4 × X 4 => z.1 ⬝ᵥ z.2 := by fun_prop
    have d := Cv.post (a.prodMk_nhds b) c.continuousAt
    refine cv_unit d ?_
    rw [← Label.mv_cov (P₀.leaf i), ← Mat.bil_eq_dot]
    exact (h.limit.leaf j).bil_cov_ne (h.limit.leaf i) (h.limit.inj.ne hij.symm)
  coeff hv ho := (h.coeff hv ho).dom

end Near

theorem Frame.gauge {L : ℋ Label} (h : Frame ordinary L) (G : Gauge) : Frame G L :=
  ⟨h.ok, h.ray.of_ordinary, h.proj.of_ordinary, h.lift.of_ordinary, h.freq.of_ordinary⟩

theorem Shape.gauge {P : ℋ (Collision n)} (h : Shape ordinary P) (G : Gauge) : Shape G P :=
  ⟨h.ok, fun i => (h.leaf i).gauge G, h.out.gauge G,
    fun i j e => (h.sep i j e).of_ordinary,
    fun hv ho => (h.coeff hv ho).of_ordinary⟩

theorem Lens.of_fixed {T : ℋ Tx} {A : Mat 3}
    (hok : Ev T.Ok) (h : Ev (T.A = A)) (G : Gauge) : Lens G T where
  ok := hok
  linear := (Dom.const A).congr (by evt [h]; exact h.symm)
  inverse := (Dom.const A.inv).congr (by evt [h]; rw [h])
  coeff i := by
    apply Dom.of_norm
    exact (Dom.const (Real.sqrt A.det)⁻¹).congr (by evt [h, hok]; rw [hok.norm_coeff, h])

/-! ## The multilinear atomic value -/

def transmit (T : Tx) : Signal →ₗ[ℝ] Signal where
  toFun := T.send
  map_add' f g := by funext y h; exact mul_add ..
  map_smul' c f := by funext y h; exact mul_smul_comm c (T.coeff h) (f _ h)

namespace Atom
open MultilinearMap MeasureTheory

theorem affine (a : Atom n) : Affine a.phase a.v :=
  ⟨fun _ => by simp [phase]⟩

def signMap (i : Fin n) : ℂ →ₗ[ℝ] ℂ where
  toFun := Far.signAct i
  map_add' := by unfold Far.signAct; split <;> simp
  map_smul' := by unfold Far.signAct; split <;> simp

def densityMap (a : Atom n) (P : Collision n) (hv : Fin n → Hel) (ho : Hel) (z : X 4) :
    MultilinearMap ℝ (fun _ : Fin n => Signal) ℂ :=
  (P.coeff hv ho * Complex.exp (Complex.I * a.phase z)) •
    (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compLinearMap fun i =>
      (signMap i).comp <|
        (LinearMap.proj (hv i)).comp <|
          (LinearMap.proj ((P.leaf i).proj.mv z)).comp (transmit (a.tx i))

/-- Central contribution up to pricing, before wire-out. Includes
incoming transports and the affine mismatch. -/
def raw (a : Atom n) (P : Collision n) :
    MultilinearMap ℝ (fun _ : Fin n => Signal) Signal :=
  MultilinearMap.pi fun y => MultilinearMap.pi fun ho => ∑ hv,
    (Hamel.integral volume).compMultilinearMap (
      MultilinearMap.pi fun t : ℝ => a.densityMap P hv ho (P.out.rayAt y t))

section
variable (a : Atom n) (P : Collision n) (f : Fin n → Signal)

theorem raw_apply (y : X 3) (ho : Hel) :
    a.raw P f y ho = ∑ hv, Hamel.integral volume
      (fun t => density P a.phase (a.send f) hv ho (P.out.rayAt y t)) := by
  rw [raw, MultilinearMap.pi_apply, MultilinearMap.pi_apply, sum_apply]
  rfl

theorem raw_eq (h : AbsInt P a.phase (a.send f)) :
    a.raw P f = P.scatter a.phase (a.send f) := by
  funext y ho
  rw [raw_apply]
  exact Finset.sum_congr rfl fun hv _ => Hamel.integral_eq (h hv ho y)

theorem factor_zero (hf : ∀ i, Pure (f i)) (z : X 4)
    (hv : Fin n → Hel) (hn : hv ≠ fun _ => .pos) : P.factor (a.send f) z hv = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, hv i ≠ .pos := Function.ne_iff.mp hn
  have hi' : hv i = .neg := by
    cases e : hv i with
    | pos => exact (hi e).elim
    | neg => rfl
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi', Far.signAct, send, Tx.send, hf i _]

theorem pure_raw (hp : P.Ok) (hf : ∀ i, Pure (f i)) :
    Pure (a.raw P f) := by
  intro y
  rw [raw_apply]
  apply Finset.sum_eq_zero
  intro hv _
  refine Eq.trans (congrArg (Hamel.integral volume) ?_) (_root_.map_zero _)
  funext t
  by_cases hn : hv = fun _ => .pos
  · have h : P.coeff hv .neg = 0 := by rw [hn]; exact hp.coeff_flip .pos
    simp [density, h]
  · simp [density, factor_zero a P f hf _ hv hn]

end

/-! ## Cost and bounds -/

theorem one_le_cost (a : Atom n) (m : ℕ) : 1 ≤ a.cost m :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_wgt ..) (one_le_wgt ..))
    (Finset.one_le_prod₀ (fun _ _ => one_le_wgt ..))

theorem cost_pos (a : Atom n) (m : ℕ) : 0 < a.cost m :=
  one_pos.trans_le (one_le_cost ..)

theorem cost_pow (a : Atom n) (m : ℕ) : a.cost m = a.cost 1 ^ m := by
  simp [cost, mul_pow, Finset.prod_pow, wgt]

theorem constituents (a : Atom n) (m : ℕ) :
    wgt m a.c ≤ a.cost m ∧ wgt m a.v ≤ a.cost m ∧
      ∀ i, wgt m (a.tx i).d ≤ a.cost m := by
  have hc := one_le_wgt m a.c
  have hv := one_le_wgt m a.v
  have hv' := one_le_mul_of_one_le_of_one_le hc hv
  have hd : 1 ≤ ∏ i, wgt m (a.tx i).d :=
    Finset.one_le_prod₀ fun _ _ => one_le_wgt ..
  have h : _ ≤ a.cost m := le_mul_of_one_le_right (zero_le_one.trans hv') hd
  refine ⟨(le_mul_of_one_le_right (wgt_pos ..).le hv).trans h,
    (le_mul_of_one_le_left (wgt_pos ..).le hc).trans h, fun i => ?_⟩
  apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans hd) hv')
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (wgt_pos ..).le (Finset.one_le_prod₀ fun _ _ => one_le_wgt ..)

/-- Cost bounded: phase parameters and translations controlled. -/
structure Mild (G : Gauge) (a : ℋ (Atom n)) : Prop where
  small : G.Dom (a.cost 1) 1

variable {a : ℋ (Atom n)} {G : Gauge}

theorem Mild.costs (h : Mild G a) (m : ℕ) : G.Dom (a.cost m) 1 := by
  simp_rw [cost_pow _ m]
  simpa using h.small.pow m

private theorem part (h : Mild G a) {E : Type} [NormedAddCommGroup E]
    (x : ℋ E) (hx : Ev (wgt 1 x ≤ a.cost 1)) : G.Dom x 1 := by
  apply (dom_wgt x).trans
  apply Dom.trans _ h.small
  apply dom_nn (by evt []; positivity)
  simpa [wgt] using hx

theorem Mild.c (h : Mild G a) : G.Dom a.c 1 :=
  part h _ (Ev.all (constituents ..).1)

theorem Mild.v (h : Mild G a) : G.Dom a.v 1 :=
  part h _ (Ev.all (constituents ..).2.1)

theorem Mild.d (h : Mild G a) (i : Fin n) : G.Dom (a.tx i).d 1 :=
  part h _ (Ev.all ((constituents ..).2.2 i))

theorem lenses {A : Mat 3} (hok : Ev (a.Ok A)) (i : Fin n) (G : Gauge) :
    Lens G (a.tx i) := .of_fixed (A := A)
      (by evt [hok]; exact (hok i).1)
      (by evt [hok]; exact (hok i).2) G

theorem weight_le (a : Atom n) (m k : ℕ) (h : m ≤ k) :
    wgt m a.v * ∏ i, wgt k (a.tx i).d ≤ a.cost k :=
  mul_le_mul_of_nonneg_right
    ((wgt_mono _ h).trans (le_mul_of_one_le_left (wgt_pos ..).le (one_le_wgt ..)))
    (Finset.prod_nonneg fun _ _ => (wgt_pos ..).le)

theorem bound {P : ℋ (Collision n)} {A : Mat 3} {m : ℕ}
    (hok : Ev (a.Ok A)) (hp : Shape ordinary P)
    {f : ℋ (Fin n → Signal)} (hf : ∀ i : Fin n, (Xm m).O (f i) 1) :
    (Xm m).O (a.raw P f) (a.cost (4+m)) ∧
    Ev (a.raw P f = P.scatter a.phase (a.send f)) := by
  have h i : (Xm m).O (a.send f i) (wgt (4+m) (a.tx i).d) := by
    simpa only [one_mul, send] using (lenses hok i ordinary).xm (hf i)
  obtain ⟨h₁, h₂⟩ := hp.xm (Ev.all a.affine) h
  have e : Ev (a.raw P f = P.scatter a.phase (a.send f)) := by
    evt [h₂]; exact raw_eq _ _ _ h₂
  exact ⟨(h₁.trans (dom_nn (by evt []; unfold wgt; positivity)
    (Ev.all (weight_le a m (4+m) (by omega))))).congr (by evt [e]; exact e.symm), e⟩

end Atom

/-! ## Streams -/

/-- Central operator from cut inputs: one profile and its tangent. -/
abbrev Stream := Op Sheet Signal

namespace Stream

/-- Disc regularity and preservation of positive helicity. -/
structure Tame (s : ℋ Stream) : Prop where
  reg (m : ℕ) : Op.Regular (Xall m) (Xm m) s
  pure : Ev (∀ x v, PureAll x → PureAll v → Pure (s.f x) ∧ Pure (s.d x v))

/-- Tangent is regularizing. -/
def Smooth (s : ℋ Stream) : Prop :=
  ∀ {x v : ℋ Sheet}, SchwartzAll x → (Xall 0).O v 1 → Schwartz (s.d x v)

def zero : Stream := Op.linear 0

def input (i : Socket) : Stream := Op.linear (LinearMap.proj i)

theorem zero_tame : Tame zero := by
  refine ⟨fun _ => ?_, Ev.all fun _ _ _ _ => ⟨Pure.zero, Pure.zero⟩⟩
  apply Op.Regular.linear
  exact fun _ => Disc.O.zero

theorem zero_smooth : Smooth zero := fun _ _ => Schwartz.zero

theorem input_tame (i : ℋ Socket) : Tame (input i) := by
  refine ⟨fun _ => ?_, Ev.all fun _ _ hx hv => ⟨hx i, hv i⟩⟩
  apply Op.Regular.linear
  exact fun hx => hx.eval i

variable {s : ℋ Stream} {x v : ℋ Sheet}

theorem Tame.value (h : Tame s) (hx : SchwartzAll x) : Schwartz (s.f x) :=
  .of fun m => Op.Regular.value (h.reg m) (hx.xall m)

theorem Tame.tangent (h : Tame s) (hx : SchwartzAll x) (hv : SchwartzAll v) :
    Schwartz (s.d x v) :=
  .of fun m => (Op.Regular.bounded (h.reg m) (hx.xall m) (hv.xall m)).2

theorem Tame.congr (h : Tame s) {s' : ℋ Stream} (e : Ev (s = s')) : Tame s' :=
  ⟨fun m => Op.Regular.congr (h.reg m) e, by evt [h.pure, e] with hp e; rwa [← e]⟩

theorem Smooth.congr (h : Smooth s) {s' : ℋ Stream} (e : Ev (s = s')) : Smooth s' :=
  fun hx hv => .of fun m => ((h hx hv).xm m).congr (by evt [e]; rw [e])

end Stream

/-! ## The performance -/

/-- Performance data for one output: one key per row. The atoms
in the palette prescribe the transports and phase. -/
structure Performance (n : ℕ) extends Palette n where
  /-- Actual collisions. -/
  obs : Addr → Collision n
  gain : ℝ

namespace Performance
open Function

abbrev Pool (n : ℕ) (α : Type) := Addr → Fin n → α

def insertAt {α : Type} (x : Fin n → α) (v : Fin n → α) (i : Fin n) : Fin n → α :=
  update x i (v i)

section
variable (p : Performance n)

/-- Combined value on inputs supplied independently for each row. -/
def play (x : Pool n Signal) : Signal :=
  ∑ k ∈ p.keys, p.gain • (p.row k).raw (p.obs k) (x k)

/-- Multilinear map with `play` as diagonal. -/
def multi : MultilinearMap ℝ (fun _ : Fin n => Pool n Signal) Signal :=
  ∑ k ∈ p.keys, p.gain • ((p.row k).raw (p.obs k)).compLinearMap
    (fun i => { toFun := fun x => x k i
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl })

theorem multi_apply (x : Fin n → Pool n Signal) :
    p.multi x = p.play (fun k i => x i k i) := by
  rw [multi, sum_apply]
  rfl

def before (u : Pool n Stream) : Op Sheet (Pool n Signal) :=
  Op.pi fun k => Op.pi fun i => if k ∈ p.keys then u k i else Stream.zero

/-- Assemble with child streams. -/
def render (u : Pool n Stream) : Stream :=
  (Op.diag p.multi).comp (p.before u)

theorem play_congr {x x' : Pool n Signal} (e : ∀ k ∈ p.keys, x k = x' k) :
    p.play x = p.play x' :=
  Finset.sum_congr rfl fun k hk => by rw [e k hk]

theorem render_f (u : Pool n Stream) (x : Sheet) :
    (p.render u).f x = p.play (fun k i => (u k i).f x) := by
  change p.multi (fun _ => (p.before u).f x) = _
  rw [multi_apply]
  refine p.play_congr fun k hk => funext fun i => ?_
  simp [before, Op.pi, hk]

theorem render_d (u : Pool n Stream) (x v : Sheet) :
    (p.render u).d x v =
    ∑ i, p.play fun k => insertAt (fun j => (u k j).f x) (fun j => (u k j).d x v) i := by
  change (Op.diag p.multi).d ((p.before u).f x) ((p.before u).d x v) = _
  rw [Op.diag_d]
  apply Finset.sum_congr rfl
  intro i _
  rw [multi_apply]
  refine p.play_congr fun k hk => funext fun j => ?_
  by_cases hj : j = i
  · subst j; simp [before, Op.pi, hk, insertAt]
  · simp [hj, before, Op.pi, hk, insertAt]

end

private theorem pure_sum {ι : Type} {s : Finset ι} {f : ι → Signal}
    (h : ∀ i ∈ s, Pure (f i)) : Pure (∑ i ∈ s, f i) := by
  intro y
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi y

theorem inserted {α : Type} {R : α → Prop}
    {x v : Fin n → α} (hx : ∀ j, R (x j)) (hv : ∀ j, R (v j)) (i j : Fin n) :
    R (insertAt x v i j) := by
  by_cases h : j = i <;> simp [insertAt, h, hx, hv]

theorem insert_hyper {α : Type} {R : (ℋ α) → Prop}
    {x v : ℋ (Fin n → α)} (hx : ∀ j : Fin n, R (x j)) (hv : ∀ j : Fin n, R (v j))
    (i j : Fin n) : R (insertAt x v i j) := by
  by_cases h : j = i <;> simp [insertAt, h, hx, hv]

/-- Ready for uniform estimates and coalescence as the number of
keys varies. -/
structure Clear (p : ℋ (Performance n)) (P₀ : Collision n) (A : Mat 3) : Prop where
  ok : Ev (p.toPalette.Ok A)
  light : Palette.Light p.toPalette p.gain
  pos : Ev (0 < p.gain)
  near (k : ℋ Addr) (_ : Ev (k ∈ p.keys)) : Near (p.obs k) P₀

namespace Clear
variable {p : ℋ (Performance n)} {P₀ : Collision n} {A : Mat 3}
variable (h : Clear p P₀ A)
include h

theorem row (k : ℋ Addr) (hk : Ev (k ∈ p.keys)) : Ev ((p.row k).Ok A) := by
  evt [h.ok, hk] with ho hk
  exact ho.2 _ hk

theorem mass (m : ℕ) : ordinary.Dom (∑ k ∈ p.keys, |p.gain * (p.row k).cost m|) 1 := by
  refine (h.light m).congr ?_
  evt [h.pos] with hg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (abs_of_pos (mul_pos hg (Atom.cost_pos ..))).symm

theorem bound {m : ℕ} {x : ℋ (Pool n Signal)}
    (hx : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin n, (Xm m).O (x k i) 1) :
    (Xm m).O (p.play x) 1 := by
  refine Disc.O.hsum _ (h.mass (4+m)) ?_
  intro k hk
  have hraw := Atom.bound (h.row k hk) (h.near k hk).shape (hx k hk)
  simp only [mul_one]
  exact hraw.1.smul .refl

theorem schwartz {x : ℋ (Pool n Signal)}
    (hx : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin n, Schwartz (x k i)) :
    Schwartz (p.play x) :=
  .of fun m => h.bound fun k hk i => (hx k hk i).xm m

theorem play_regular (m : ℕ) :
    Op.Regular (((Xm m).pi (Fin n)).pi Addr) (Xm m) (Op.diag p.multi) := by
  apply Op.MultiBdd.regular
  intro x hx
  simp_rw [multi_apply]
  exact h.bound fun k _ i => ((hx i).eval k).eval i

variable {u : ℋ (Pool n Stream)}
variable (hu : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin n, Stream.Tame (u k i))
include hu

theorem tame : Stream.Tame (p.render u) where
  reg m := by
    apply Op.Regular.comp (h.play_regular m)
    apply Op.Regular.pi
    intro k
    apply Op.Regular.pi
    intro i
    apply Stream.Tame.reg
    by_cases hk : Ev (k ∈ p.keys)
    · obtain ⟨j, e⟩ := Ev.exists_const i
      exact (hu k hk j).congr (by evt [hk, e]; simp [hk, e])
    · replace hk := Ev.not_iff.mpr hk
      exact Stream.zero_tame.congr (by evt [hk]; simp [hk])
  pure := by
    have ho : Ev (∀ k ∈ p.keys, (p.obs k).Ok) :=
      Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => (h.near k hk).ok
    have hp : Ev (∀ k ∈ p.keys, ∀ i x v, PureAll x → PureAll v →
        Pure ((u k i).f x) ∧ Pure ((u k i).d x v)) :=
      Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => Ev.forall_finite.mpr
        fun i => (hu k hk i).pure
    evt [ho, hp]
    intro x v hx hv
    have hp' k hk i := hp k hk i x v hx hv
    have H {y : Pool n Signal} (hy : ∀ k ∈ p.keys, ∀ i, Pure (y k i)) : Pure (p.play y) := by
      apply pure_sum
      intro k hk z
      rw [Pi.smul_apply, Pi.smul_apply, Atom.pure_raw _ _ _ (ho k hk) (hy k hk) z, smul_zero]
    rw [render_f, render_d]
    refine ⟨H fun k hk i => (hp' k hk i).1, pure_sum fun i _ => H fun k hk j => ?_⟩
    exact inserted (fun j => (hp' k hk j).1) (fun j => (hp' k hk j).2) i j

theorem smooth
    (hs : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin n, Stream.Smooth (u k i)) :
    Stream.Smooth (p.render u) := by
  intro x v hx hv
  simp_rw [render_d]
  refine .of fun m => Disc.O.sum _ fun i _ => h.bound fun k hk j => Schwartz.xm ?_ m
  exact insert_hyper (fun j => (hu k hk j).value hx) (fun j => hs k hk j hx hv) i j

end Clear
end Performance

/-! ## Comparisons -/

/-- Schwartz on both sides; same up to infinitesimal errors. -/
structure Models (f g : ℋ Signal) : Prop where
  left : Schwartz f
  right : Schwartz g
  approx : Agrees f g

variable {f g : ℋ Signal}

theorem Schwartz.congr (h : Schwartz f) (e : Ev (f = g)) : Schwartz g :=
  .of fun m => (h.xm m).congr e

theorem Schwartz.models (h : Schwartz f) : Models f f := ⟨h, h, .refl⟩

namespace Models

theorem trans {k : ℋ Signal} (h : Models f g) (h' : Models g k) : Models f k :=
  ⟨h.left, h'.right, h.approx.trans h'.approx⟩

theorem congr {f' g' : ℋ Signal} (h : Models f g) (el : Ev (f = f')) (er : Ev (g = g')) :
    Models f' g' :=
  ⟨h.left.congr el, h.right.congr er, fun y hy =>
    (h.approx y hy).congr_ev (by evt [el, er]; rw [el, er])⟩

theorem sum {ι : Type} {s : Finset ι} {f g : ℋ (ι → Signal)} (h : ∀ i : ι, Models (f i) (g i)) :
    Models (∑ i ∈ s, f i) (∑ i ∈ s, g i) where
  left := .of fun m => Disc.O.sum _ fun i _ => (h i).left.xm m
  right := .of fun m => Disc.O.sum _ fun i _ => (h i).right.xm m
  approx y hy := by
    simp only [Finset.sum_apply, ← Finset.sum_sub_distrib]
    simpa using tendsto_finsetSum s fun i _ => (h i).approx y hy

end Models

/-- Converge to the same standard point. -/
def Twin {E : Type} [TopologicalSpace E] (x y : ℋ E) :=
  ∃ z : E, Cv x z ∧ Cv y z

namespace Twin

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
variable {x y : ℋ E} {u v : ℋ F}

theorem fixed {z : E} (h : Cv x z) : Twin x z := ⟨z, h, cv_const⟩

theorem prod (h : Twin x y) (h' : Twin u v) : Twin (x, u) (y, v) := by
  obtain ⟨z, hx, hy⟩ := h
  obtain ⟨w, hu, hv⟩ := h'
  exact ⟨(z, w), hx.prodMk_nhds hu, hy.prodMk_nhds hv⟩

theorem map (h : Twin x y) (l : E → F) (hl : Continuous l) : Twin (l x) (l y) := by
  obtain ⟨z, hx, hy⟩ := h
  exact ⟨_, hx.post hl.continuousAt, hy.post hl.continuousAt⟩

theorem pi {ι : Type} {f g : ℋ (ι → E)} (h : ∀ i : ι, Twin (f i) (g i)) : Twin f g := by
  choose z hz using h
  exact ⟨z, tendsto_pi_nhds.mpr (fun i => (hz i).1), tendsto_pi_nhds.mpr (fun i => (hz i).2)⟩

end

variable {E : Type} [NormedAddCommGroup E] {x y : ℋ E}

theorem cv (h : Twin x y) : Cv (x - y) 0 := by
  obtain ⟨z, hx, hy⟩ := h
  simpa using hx.sub hy

theorem left (h : Twin x y) : ordinary.Dom x 1 :=
  let ⟨_, hx, _⟩ := h; hx.dom

theorem sub (h : Twin x y) {u v : ℋ E} (h' : Twin u v) : Twin (x-u) (y-v) :=
  (h.prod h').map (fun t => t.1 - t.2) (by fun_prop)

theorem mul {x y u v : ℋ ℂ} (h : Twin x y) (h' : Twin u v) : Twin (x*u) (y*v) :=
  (h.prod h').map (fun t => t.1 * t.2) (by fun_prop)

theorem mv {d e : ℕ} {A B : ℋ (Mat d e)} {x y : ℋ (X e)}
    (h : Twin A B) (h' : Twin x y) : Twin (A.mv x) (B.mv y) :=
  (h.prod h').map (fun t => t.1.mv t.2) (by unfold Mat.mv; fun_prop)

variable [ProperSpace E]

theorem of (h : ordinary.Dom x 1) (hc : Cv (x - y) 0) : Twin x y := by
  obtain ⟨a, ha⟩ := h.exists_cv
  exact ⟨a, ha, by simpa using ha.sub hc⟩

theorem refl (h : ordinary.Dom x 1) : Twin x x :=
  let ⟨_, hx⟩ := h.exists_cv; ⟨_, hx, hx⟩

end Twin

theorem Schwartz.lip (hf : Schwartz f) (x y : ℋ (X 3)) :
    ordinary.Dom (f x - f y) ‖x-y‖ := by
  rw [show (fun [Cur] => ‖x-y‖) = (fun [Cur] => 1 * ‖x-y‖) by simp]
  apply dom_segment
  intro z _
  have h := rapid_iff.mp hf z 0
  simp only [wgt_zero, inv_one, mul_one] at h
  exact ⟨h.uc.diff le_top, fun i => by simpa using (h.pd (l := 0) i le_top).val⟩

theorem Models.twin {x y : ℋ (X 3)} (h : Models f g) (e : Twin x y) :
    Twin (f x) (g y) := by
  apply Twin.of (h.left.point x)
  have hc : Cv ‖x-y‖ 0 := by simpa using e.cv.norm
  simpa using (h.approx x e.left).add ((h.right.lip x y).cv_zero hc)

/-! ## Ray integrals and coalescence

Claim: at limited y, replacing collisions by the common model and
inputs by approximants produces only infinitesimal errors. We do
this on the density summed over rows (beam). By decay bounds we
need only the estimate at limited ray parameter. By lightness,
we can in effect reduce to mild atoms; and here all ingredients
inserted into the densities converge.
-/

open MeasureTheory Topology

namespace Atom
variable {a : ℋ (Atom n)} {A : Mat 3} {P : ℋ (Collision n)} {P₀ : Collision n}

/-- Ray integrand. -/
def rad (a : Atom n) (P : Collision n) (f : Fin n → Signal)
    (hv : Fin n → Hel) (ho : Hel) (y : X 3) (t : ℝ) : ℂ :=
  density P a.phase (a.send f) hv ho (P.out.rayAt y t)

private theorem twin_prod {x y : ℋ (Fin n → ℂ)} (h : ∀ i : Fin n, Twin (x i) (y i)) :
    Twin (∏ i, x i) (∏ i, y i) :=
  (Twin.pi h).map (fun f => ∏ i, f i) (by fun_prop)

variable (hok : Ev (a.Ok A)) {x x' : ℋ (Fin n → Signal)}
include hok

private theorem sent (hx : ∀ i : Fin n, Schwartz (x i)) (i : Fin n) :
    (Xm 0).O (a.send x i) (wgt 4 (a.tx i).d) := by
  simpa only [send, one_mul] using (lenses hok i ordinary).xm ((hx i).xm 0)

theorem rad_cont (hx : ∀ i : Fin n, Schwartz (x i)) (hv ho) (y : ℋ (X 3)) :
    Ev (Continuous (a.rad P x hv ho y)) := by
  have c := Ev.forall_finite.mpr fun i => (sent hok hx i).decay.continuous
  evt [c]
  exact (density_continuous a.affine.continuous c _ _).comp
    (continuous_const.add (continuous_id.smul continuous_const))

theorem rad_bound (hp : Shape ordinary P) (hx : ∀ i : Fin n, Schwartz (x i))
    (hv ho) (y : ℋ (X 3)) (t : ℋ ℝ) :
    ordinary.Dom (a.rad P x hv ho y t) (a.cost 4 * (wgt 4 t)⁻¹) := by
  have h := hp.density_sym (Path.zero (m := 0)) .refl (Ev.all a.affine)
    (fun i => (sent hok hx i).decay.shift .refl (Path.zero.mv (hp.leaf i).proj))
    (δ := 0) (by evt []; simp) hv ho (P.out.rayAt y t)
  have v := h.val
  simp only [add_zero, Finset.prod_mul_distrib, ← mul_assoc] at v
  apply v.trans
  apply Dom.mul
  · exact dom_nn (by evt []; unfold wgt; positivity) (Ev.all (a.weight_le 0 4 (by decide)))
  · simpa only [wgt_zero, inv_one, one_mul] using hp.bonus (r := fun _ => 4) (d := 0) y t
      ⟨0, lt_of_lt_of_le (by decide) hp.many⟩ (fun _ _ => Nat.zero_le _) (fun _ => le_rfl)

theorem rad_twin (hp : Near P P₀) (hm : Mild ordinary a)
    (hx : ∀ i : Fin n, Models (x i) (x' i))
    (hv ho) {y : ℋ (X 3)} {t : ℋ ℝ} (hy : ordinary.Dom y 1) (ht : ordinary.Dom t 1) :
    Twin (a.rad P x hv ho y t) (a.rad P₀ x' hv ho y t) := by
  have hz : Twin (P.out.rayAt y t) (P₀.out.rayAt y t) := by
    have h₁ := hp.out.post (Label.continuousAt_lift hp.limit.out.freq_ne)
    have h₂ := hp.out.post Label.continuous_ray.continuousAt
    exact (((Twin.fixed h₁).mv (.refl hy)).prod ((Twin.refl ht).prod (.fixed h₂))).map
      (fun p => p.1 + p.2.1 • p.2.2) (by fun_prop)
  unfold rad density
  apply Twin.mul
  · apply (Twin.fixed (hp.coeff hv ho)).mul
    exact ((Twin.refl hm.c).prod ((Twin.refl hm.v).prod hz)).map
      (fun p => Complex.exp (Complex.I * (↑(p.1 + p.2.1 ⬝ᵥ p.2.2) : ℂ))) (by fun_prop)
  · unfold Collision.factor
    refine twin_prod fun i => ?_
    have hL := (hp.leaf i).post Label.continuous_proj.continuousAt
    have lens := lenses hok i ordinary
    have e := (Twin.refl lens.inverse).mv
      (((Twin.fixed hL).mv hz).sub (.refl (hm.d i)))
    exact ((Twin.refl (lens.coeff (hv i))).mul
      (((hx i).twin e).map (fun v => v (hv i)) (continuous_apply _))).map _ (continuous_sign i)

end Atom

/-- Sufficient envelope for passing to ray integral limits. -/
structure Envelope (f : ℋ (ℝ → ℂ)) : Prop where
  cont : Ev (Continuous f)
  bound (t : ℋ ℝ) : ordinary.Dom (f t) (wgt 4 t)⁻¹

namespace Envelope
variable {f g : ℋ (ℝ → ℂ)}

theorem sub (hf : Envelope f) (hg : Envelope g) : Envelope (f - g) where
  cont := by evt [hf.cont, hg.cont] with a b; exact a.sub b
  bound t := (hf.bound t).sub (hg.bound t)

/-- Even for Hamel integrals. -/
theorem tiny (hf : Envelope f)
    (hc : ∀ t : ℋ ℝ, ordinary.Dom t 1 → Cv (f t) 0) :
    Cv (Hamel.integral volume f) 0 := by
  have h (t : ℋ ℝ) : Cv (wgt 3 t * ‖f t‖) 0 := by
    by_cases ht : ordinary.Dom t 1
    · apply Dom.cv_zero
      · simpa using (wgt_limited ht 3).mul_right ‖f t‖
      · simpa using (hc t ht).norm
    · refine Dom.cv_zero (dom_wgti.mp ?_) (cv_inv_one ht)
      exact (hf.bound t).congr_right (by
        evt []; rw [show 4 = 1+3 from rfl, wgt_add, mul_inv]; simp only [wgt, pow_one])
  obtain ⟨a, ha, e⟩ := Spillover.tiny (fun a => ∀ t, wgt 3 t * ‖f t‖ ≤ a)
    fun _ hp => Ev.forall_iff.mpr fun t => (h t).ev (ge_mem_nhds hp)
  have hm : ordinary.MassDom volume f a := by
    refine (MassDom.majorant (wgti_integrable (n := 3) (by simp)) a).mono ?_ fun t => ?_
    · evt [hf.cont] with c
      exact c.aestronglyMeasurable
    · apply Dom.trans _ .self_norm
      apply dom_wgti.mpr
      exact dom_nn (by evt []; unfold wgt; positivity) (by evt [e]; exact e t)
  refine (hm.dom.cv_zero ha).congr_ev ?_
  evt [hm.int] with hi
  exact (Hamel.integral_eq hi).symm

theorem cv (hf : Envelope f) (hg : Envelope g)
    (hc : ∀ t : ℋ ℝ, ordinary.Dom t 1 → Cv (f t - g t) 0) :
    Cv (Hamel.integral volume f - Hamel.integral volume g) 0 := by
  simpa only [map_sub] using (hf.sub hg).tiny hc

end Envelope

namespace Performance

/-- Put all rows exactly at the coalescence model, still distinguishing them by key. -/
def flat (p : Performance n) (P₀ : Collision n) : Performance n :=
  { p with obs := fun _ => P₀ }

/-- Summed ray integrand, still per helicity choices. -/
def beam (p : Performance n) (x : Pool n Signal) (hv : Fin n → Hel)
    (ho : Hel) (y : X 3) : ℝ → ℂ :=
  ∑ k ∈ p.keys, p.gain • (p.row k).rad (p.obs k) (x k) hv ho y

theorem play_eq (p : Performance n) (x : Pool n Signal) (y : X 3) (ho : Hel) :
    p.play x y ho = ∑ hv, Hamel.integral volume (p.beam x hv ho y) := by
  simp only [play, Finset.sum_apply, Pi.smul_apply, Atom.raw_apply, Finset.smul_sum,
    beam, map_sum, map_smul]
  rw [Finset.sum_comm]
  rfl

namespace Clear
variable {p : ℋ (Performance n)} {P₀ : Collision n} {A : Mat 3}
variable (h : Clear p P₀ A) {x x' : ℋ (Pool n Signal)}
include h

theorem model_ok : P₀.Ok := by
  obtain ⟨k, hk⟩ : ∃ k : ℋ Addr, Ev (k ∈ p.keys) := by
    apply Ev.exists_iff.mp
    evt [h.ok] with ho
    exact ho.1
  exact (h.near k hk).limit

theorem flat : Clear (p.flat P₀) P₀ A :=
  ⟨h.ok, h.light, h.pos, fun _ _ => .fixed h.model_ok⟩

theorem sum_bound {f : ℋ (Addr → ℂ)} {r : ℋ ℝ} {m : ℕ}
    (hf : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ordinary.Dom (f k) ((p.row k).cost m * r)) :
    ordinary.Dom (∑ k ∈ p.keys, p.gain • f k) r := by
  refine Dom.trans (Dom.hsum (w := fun k => p.gain * ((p.row k).cost m * r)) ?_) ?_
  · exact fun k hk => Dom.refl.smul (hf k hk)
  simpa [← mul_assoc, Finset.sum_mul] using (h.mass m).mul (Dom.refl.norm (x := r))

theorem envelope (hx : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin n, Schwartz (x k i))
    (hv ho) (y : ℋ (X 3)) :
    Envelope (p.beam x hv ho y) where
  cont := by
    have c : Ev (∀ k ∈ p.keys, Continuous ((p.row k).rad (p.obs k) (x k) hv ho y)) :=
      Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk =>
        Atom.rad_cont (h.row k hk) (hx k hk) ..
    evt [c]
    change Continuous (fun t => p.beam x hv ho y t)
    simp only [beam, Finset.sum_apply, Pi.smul_apply]
    exact continuous_finsetSum _ fun k hk => (c k hk).const_smul p.gain
  bound t := by
    simp only [beam, Finset.sum_apply, Pi.smul_apply]
    exact h.sum_bound fun k hk =>
      Atom.rad_bound (h.row k hk) (h.near k hk).shape (hx k hk) ..

/-- For vanishing, need only test mild rows (others suppressed by
an extra power in the weight). -/
theorem sum_cv {f : ℋ (Addr → ℂ)} {m : ℕ}
    (hb : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ordinary.Dom (f k) ((p.row k).cost m))
    (hc : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → Atom.Mild ordinary (p.row k) → Cv (f k) 0) :
    Cv (∑ k ∈ p.keys, p.gain • f k) 0 := by
  suffices hs : ∀ ε : ℝ, 0 < ε → Ev (∀ k ∈ p.keys, ‖f k‖ ≤ (p.row k).cost (m+1)*ε) by
    obtain ⟨a, ha, e⟩ := Spillover.tiny _ hs
    exact (h.sum_bound fun k hk => Dom.of_le (by
      evt [e, hk]
      exact (e k hk).trans (le_abs_self _))).cv_zero ha
  intro ε he
  refine Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => ?_
  by_cases hm : ordinary.Dom (ε * (p.row k).cost 1) 1
  · have mild : Atom.Mild ordinary (p.row k) := by
      constructor
      simpa [← mul_assoc, he.ne'] using (Dom.const ε⁻¹).mul hm
    have hz : Cv ‖f k‖ 0 := by simpa using (hc k hk mild).norm
    evt [hz.ev (ge_mem_nhds he)] with g
    exact g.trans (le_mul_of_one_le_left he.le (Atom.one_le_cost ..))
  · evt [(hb k hk).factor_big hm] with g
    rw [abs_of_pos (Atom.cost_pos ..), abs_of_pos (mul_pos he (Atom.cost_pos ..))] at g
    apply g.trans_eq
    rw [(p.row k).cost_pow m, (p.row k).cost_pow (m+1), pow_succ]; ring

/-- Coalescing approximation, allowing independent approximations in
all row arguments. No dependence of the tolerance on the key count. -/
theorem models (hx : ∀ k : ℋ Addr, Ev (k ∈ p.keys) →
    ∀ i : Fin n, Models (x k i) (x' k i)) :
    Models (p.play x) ((p.flat P₀).play x') := by
  have hl k hk i := (hx k hk i).left
  have hr k hk i := (hx k hk i).right
  refine ⟨h.schwartz hl, h.flat.schwartz hr, ?_⟩
  intro y hy
  refine tendsto_pi_nhds.mpr fun ho => ?_
  simp only [Pi.sub_apply, play_eq, ← Finset.sum_sub_distrib, Pi.zero_apply]
  rw [← Finset.sum_const_zero (s := Finset.univ (α := Fin n → Hel))]
  refine tendsto_finsetSum _ fun hv _ =>
    (h.envelope hl hv ho y).cv (h.flat.envelope hr hv ho y) ?_
  intro t ht
  simp only [beam, Performance.flat, Finset.sum_apply, Pi.smul_apply,
    ← Finset.sum_sub_distrib, ← smul_sub]
  apply h.sum_cv (m := 4)
  · intro k hk
    refine Dom.trans ((Atom.rad_bound (h.row k hk) (h.near k hk).shape (hl k hk) ..).sub
      (Atom.rad_bound (h.row k hk) (Near.fixed h.model_ok).shape (hr k hk) ..)) ?_
    simpa using (wgti_one (G := ordinary) 4 t).mul_left ((p.row k).cost 4)
  · intro k hk hm
    exact (Atom.rad_twin (h.row k hk) (h.near k hk) hm (hx k hk) _ _ hy ht).cv

end Clear
end Performance

/-- Attain the desired jet to infinitesimal error. -/
structure Attains (s : ℋ Stream) (x v : ℋ Sheet) (f g : ℋ Signal) : Prop where
  base : Models (s.f x) f
  tangent : Models (s.d x v) g

theorem Attains.congr {s s' : ℋ Stream} {x v : ℋ Sheet} {f' g' : ℋ Signal}
    (h : Attains s x v f g) (es : Ev (s = s')) (ef : Ev (f = f')) (eg : Ev (g = g')) :
    Attains s' x v f' g' :=
  ⟨h.base.congr (by evt [es]; rw [es]) ef, h.tangent.congr (by evt [es]; rw [es]) eg⟩

namespace Performance

/-- Attainment transfers through a performance. All inputs realize the same
ideal base value `b`; variations are independent. The outgoing jet thus
agrees to infinitesimals with the one calculated at coalescence. -/
theorem Clear.attains {p : ℋ (Performance n)} {P : Collision n} {A : Mat 3}
    (h : Clear p P A) {b : ℋ Signal} (d : ℋ (Pool n Signal))
    {x v : ℋ Sheet} {u : ℋ (Pool n Stream)}
    (hu : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin n, Attains (u k i) x v b (d k i)) :
    Attains (p.render u) x v ((p.flat P).play (fun _ _ => b))
      (∑ i, (p.flat P).play (fun k => insertAt (fun _ => b) (d k) i)) where
  base := by
    simp only [render_f]
    exact h.models fun k hk i => (hu k hk i).base
  tangent := by
    simp only [render_d]
    refine Models.sum fun i => h.models fun k hk j => ?_
    by_cases hij : j = i
    · subst j
      simpa only [insertAt, Function.update_self] using (hu k hk i).tangent
    · simpa only [insertAt, Function.update_of_ne hij] using (hu k hk j).base

end Performance

/-! ## Rank-one scores

With the density-level synthesis lemma as input, construct palettes here
whose *performance* implements rank-one responses on replicated inputs,
including tangents. We allow a few modes, with their own inputs.
-/

section
variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped ContDiff in
theorem sym_compact {f : E → F} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (x : ℋ E) (n : ℕ) :
    ordinary.Sym ⊤ f x (fun _ => 1) (wgt n x)⁻¹ := by
  refine .of_tsupport fun hx => ?_
  obtain ⟨y, _, hy⟩ := exists_cv_mem hs hx
  refine (CvJet.fixed hf.contDiffAt hy).sym.mono ?_
  refine cv_unit (a := (wgt n y)⁻¹) ?_ (inv_ne_zero (wgt_ne n y))
  exact (hy.post (f := wgt n) (by unfold wgt; fun_prop)).inv₀ (wgt_ne n y)

end

theorem Schwartz.smul (h : Schwartz f) {c : ℋ ℂ} (hc : ordinary.Dom c 1) :
    Schwartz (c • f) :=
  rapid_iff.mpr fun x m => by
    simpa only [one_mul] using! (Gauge.Sym.const hc).smul (rapid_iff.mp h x m)

theorem probe_smul (t : X 3 → ℂ) (c : ℂ) (f : Signal) :
    probe t (c • f) = c * probe t f := by
  simp [probe, mul_left_comm _ c, integral_const_mul]

theorem probe_dom {t : ℋ (X 3 → ℂ)} (ht : ordinary.Rapid t 1) (hf : Schwartz f) :
    ordinary.Dom (probe t f) 1 := by
  refine ((MassDom.majorant (wgti_integrable (n := 4) (by simp)) 1).mono ?_ ?_).dom
  · have hc : Ev (Continuous t) := by
      simp only [continuous_iff_continuousAt]
      refine Ev.forall_iff.mpr fun x => ?_
      evt [(rapid_iff.mp ht x 0).uc.diff le_top] with h
      exact h.continuousAt
    evt [hc, (hf.xm 0).decay.continuous] with hc h
    exact (hc.mul ((continuous_apply _).comp h)).aestronglyMeasurable
  · intro x
    apply Dom.trans _ .self_norm
    have h := (rapid_iff.mp hf x 0).apply Hel.pos
    simpa only [wgt_zero, inv_one, one_mul, mul_one] using (rapid_iff.mp ht x 4).val.mul h.val

theorem probes_dom {t : ℋ (X 3 → ℂ)} (ht : ordinary.Rapid t 1)
    {x : ℋ (Fin n → Signal)} (hx : ∀ i : Fin n, Schwartz (x i)) :
    ordinary.Dom (probes t x) 1 := by
  choose a ha using fun i => (probe_dom ht (hx i)).exists_cv
  exact Cv.dom (tendsto_finsetProd _ fun i _ => (ha i).post (continuous_sign i).continuousAt)

abbrev Mode := Fin 3

/-- Desired saturation on the three groups of keys. -/
structure Score where
  test : X 3 → ℂ
  target : Signal
  c : Mode → ℂ

namespace Score

structure Good (s : ℋ Score) : Prop where
  test : ordinary.Rapid s.test 1
  target : Schwartz s.target
  pure : Ev (Pure s.target)
  c (m : Mode) : ordinary.Dom (s.c m) 1
  normalized : Ev (∑ m, s.c m = 1)

def pingBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
def ping (t : ℝ) : ℂ := pingBump.normed volume t

theorem sym_ping (t : ℋ ℝ) (m : ℕ) : ordinary.Sym ⊤ ping t (fun _ => 1) (wgt m t)⁻¹ :=
  (sym_compact pingBump.contDiff_normed pingBump.hasCompactSupport_normed t m).clm Complex.ofRealCLM

theorem ping_avg : (∫ t : ℝ, ping t) = 1 := by
  simp [ping, integral_complex_ofReal, pingBump.integral_normed]

/-- Field w in `Palette.Sings`. Divide out scattering coefficient
and use a unit-mass bump along each ray. -/
def field (s : Score) (P : Collision n) (m : Mode) (z : X 4) : ℂ :=
  (s.c m * (P.coeff (fun _ => .pos) .pos)⁻¹) *
  (s.target (P.out.proj.mv z) .pos * ping (z 0 / P.out.freq))

private theorem ray_wgt {L : Label} (h : L.Ok) (z : ℋ (X 4)) (d : ℕ) :
    ordinary.Dom ((wgt d (L.proj.mv z))⁻¹ * (wgt d (z 0 / L.freq))⁻¹) (wgt d z)⁻¹ := by
  have frame := Frame.of_cv cv_const h (Ev.all h)
  have hz {a : ℋ ℝ} (hx : ordinary.Dom (1 + ‖L.proj.mv z‖) a)
      (ht : ordinary.Dom (1 + ‖z 0 / L.freq‖) a) :
      ordinary.Dom z a := by
    simpa only [h.rayAt_proj] using frame.rayAt ((dom_wgt _).trans hx) ((dom_wgt _).trans ht)
  rcases Dom.total (G := ordinary)
    (1 + ‖L.proj.mv z‖) (1 + ‖z 0 / L.freq‖) with hl | hr
  · simpa only [one_mul] using (wgti_one d _).mul (wgti (hz hl .refl) d)
  · simpa only [mul_one] using (wgti (hz .refl hr) d).mul (wgti_one d _)

variable {s : ℋ Score} {P : Collision n}

theorem Good.field (hs : Good s) (hp : P.Ok) (m : Mode) :
    ordinary.Rapid (s.field P m) 1 := by
  refine rapid_iff.mpr fun z d => ?_
  have hy : ordinary.Drift ⊤ (fun z => P.out.proj.mv z) z (fun _ => 1) 1 :=
    Drift.of_linear P.out.proj.clm fun i => by simp only [one_mul]; exact .const _
  have ht : ordinary.Drift ⊤ (fun z => z 0 / P.out.freq) z (fun _ => 1) 1 := by
    simp only [div_eq_inv_mul]
    exact Drift.of_linear ((P.out.freq)⁻¹ • (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ)) fun i => by
      simp only [one_mul]; exact .const _
  have h₁ := ((rapid_iff.mp hs.target _ d).apply Hel.pos).comp hy.fits_one
  have h₂ := (sym_ping _ d).comp ht.fits_one
  unfold Score.field
  apply ((Gauge.Sym.const ((hs.c m).mul (.const _))).mul (h₁.mul h₂)).mono
  simpa only [one_mul] using ray_wgt hp.out z d

/-- Desired response. -/
def echo (s : Score) (m : Mode) (x : Fin n → Signal) : Signal :=
  (s.c m * probes s.test x) • s.target

theorem Good.echo (hs : Good s) {x : ℋ (Fin n → Signal)}
    (hx : ∀ i : Fin n, Schwartz (x i)) (m : Mode) : Schwartz (s.echo m x) :=
  hs.target.smul (by simpa using (hs.c m).mul (probes_dom hs.test hx))

theorem target_eq {s : Score} (hs : Pure s.target)
    (hp : P.Ok) (hn : P.coeff (fun _ => .pos) .pos ≠ 0)
    (m : Mode) (x : Fin n → Signal) (ho : Hel) (y : X 3) (t : ℝ) :
    P.coeff (fun _ => .pos) ho * (s.field P m (P.out.rayAt y t) * probes s.test x) =
      s.echo m x y ho * ping t := by
  rw [field, hp.out.proj_rayAt, P.out.rayAt_time, mul_div_cancel_right₀ _ hp.out.freq_ne]
  simp only [echo, Pi.smul_apply, smul_eq_mul]
  cases ho with
  | pos => field_simp
  | neg =>
    have h : P.coeff (fun _ => .pos) .neg = 0 := hp.coeff_flip .pos
    simp [h, hs y]

def setup (p : Palette n) (P : Collision n) (g : ℝ) : Performance n :=
  ⟨p, fun _ => P, g⟩

theorem setup_beam (p : Palette n) (P : Collision n) (g : ℝ)
    (x : Fin n → Signal) (hv : Fin n → Hel) (ho : Hel) (y : X 3) (t : ℝ) :
    (setup p P g).beam (fun _ => x) hv ho y t =
    P.coeff hv ho * (g • ∑ k ∈ p.keys, (p.row k).response P x (P.out.rayAt y t) hv) := by
  simp only [Performance.beam, setup, Finset.sum_apply, Pi.smul_apply,
    Atom.rad, density, Atom.response, Finset.smul_sum, Finset.mul_sum, mul_assoc,
    mul_smul_comm]

theorem ping_envelope {c : ℋ ℂ} (hc : ordinary.Dom c 1) :
    Envelope (fun t => c * ping t) where
  cont := Ev.all (continuous_const.mul
    (Complex.continuous_ofReal.comp pingBump.continuous_normed))
  bound t := by simpa using hc.mul (sym_ping t 4).val

theorem ping_hamel (c : ℂ) : Hamel.integral volume (fun t => c * ping t) = c := by
  have hi : Integrable (fun t => c * ping t) :=
    (pingBump.integrable_normed.ofReal).const_mul _
  rw [Hamel.integral_eq hi, integral_const_mul, ping_avg, mul_one]

variable {g : ℋ ℝ} {A : Mat 3}

/-- Implement one mode in coalescence. After including the scattering
coefficient, `Sings` (in the all-positive hv term)
compares the integrand with a ping bump carrying the desired response. -/
theorem single {p : ℋ (Palette n)} {m : Mode} (hs : Good s)
    (hn : P.coeff (fun _ => .pos) .pos ≠ 0)
    (hc : Performance.Clear (setup p P g) P A)
    (hr : Palette.Sings p P g (s.field P m) s.test)
    {x : ℋ (Fin n → Signal)} (hx : ∀ i : Fin n, Schwartz (x i)) :
    Models ((setup p P g).play (fun _ => x)) (s.echo m x) := by
  have he := hs.echo hx m
  have hp := hc.model_ok
  refine ⟨hc.schwartz (fun _ _ => hx), he, fun y hy => tendsto_pi_nhds.mpr fun ho => ?_⟩
  have term (hv : Fin n → Hel) :
      Cv (Hamel.integral volume ((setup p P g).beam (fun _ => x) hv ho y) -
        (if hv = (fun _ => .pos) then s.echo m x y ho else 0)) 0 := by
    have hd : ordinary.Dom
        (if hv = (fun _ => .pos) then s.echo m x y ho else 0) 1 := by
      split_ifs
      · simpa [wgt_zero] using ((rapid_iff.mp he y 0).apply ho).val
      · exact .zero
    suffices hc' : ∀ t : ℋ ℝ, ordinary.Dom t 1 →
        Cv ((setup p P g).beam (fun _ => x) hv ho y t -
          (if hv = (fun _ => .pos) then s.echo m x y ho else 0) * ping t) 0 by
      simpa only [ping_hamel] using
        (hc.envelope (fun _ _ => hx) hv ho y).cv (ping_envelope hd) hc'
    intro t ht
    have hz := (Near.fixed hp).shape.out.rayAt hy ht
    have ht' := (hr x hx _ hz hv).const_mul (P.coeff hv ho)
    rw [mul_zero] at ht'
    refine Cv.congr_ev ht' ?_
    evt [hs.pure] with hu
    rw [mul_sub, setup_beam]
    split_ifs with h
    · subst hv
      rw [target_eq hu hp hn]
    · rw [mul_zero, zero_mul]
  simp only [Pi.sub_apply, Pi.zero_apply, Performance.play_eq]
  simpa [Finset.sum_sub_distrib] using tendsto_finsetSum Finset.univ fun hv _ => term hv

/-- Label a key by its mode. -/
def tag (m : Mode) (k : Addr) : Addr := m.val :: k

def mode (k : Addr) : Mode := Fin.ofNat _ (k.headD 0)

def join (p : Mode → Palette n) : Palette n where
  keys := Finset.univ.biUnion fun m => (p m).keys.image (tag m)
  row k := (p (mode k)).row k.tail

@[simp] theorem mode_tag (m : Mode) (k : Addr) : mode (tag m k) = m := by
  simp [mode, tag]

@[simp] theorem join_row (p : Mode → Palette n) (m : Mode) (k : Addr) :
    (join p).row (tag m k) = (p m).row k := by
  simp only [join, mode_tag]
  rfl

theorem sum_join {E : Type} [AddCommMonoid E] (p : Mode → Palette n) (f : Addr → E) :
    ∑ k ∈ (join p).keys, f k = ∑ m : Mode, ∑ k ∈ (p m).keys, f (tag m k) := by
  simp only [join]
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun m _ => Finset.sum_image (by simp [tag, Set.InjOn])
  · intro m _ m' _ h
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨j, _, e⟩ := Finset.mem_image.mp hk'
    exact h (by simpa using congrArg mode e.symm)

theorem ok_join {p : Mode → Palette n} (hp : ∀ m, (p m).Ok A) : (join p).Ok A := by
  constructor
  · obtain ⟨k, hk⟩ := (hp 0).1
    exact ⟨_, Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_univ 0, Finset.mem_image.mpr ⟨_, hk, rfl⟩⟩⟩
  · intro k hk
    obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨k, hkm, rfl⟩ := Finset.mem_image.mp hm
    rw [join_row]
    exact (hp m).2 k hkm

theorem light_join {p : ℋ (Mode → Palette n)}
    (hp : ∀ m : Mode, Palette.Light (p m) g) : Palette.Light (join p) g := by
  intro k
  simp only [sum_join, join_row]
  simp only [Finset.mul_sum]
  refine Dom.sum _ fun m _ => ?_
  simpa only [Finset.mul_sum] using hp m k

/-- Clarification on the palette: all three modes at the **same**
arity and limiting collision; each with its own requested inputs. -/
def palette (s : Score) (r : Composer n) (P : Collision n) (A : Mat 3) (g : ℝ) :
    Palette n :=
  join fun m => r P A g (s.field P m) s.test

/-- Palette implements this score on replicas. -/
structure Works (s : ℋ Score) (P : Collision n) (A : Mat 3)
    (g : ℋ ℝ) (p : ℋ (Palette n)) : Prop where
  ok : Ev (p.Ok A)
  light : Palette.Light p g
  plays (x : ℋ (Mode → Fin n → Signal))
      (hx : ∀ (m : Mode) (i : Fin n), Schwartz (x m i)) :
    Models ((setup p P g).play (fun k => x (mode k))) (∑ m, s.echo m (x m))

theorem works (hp : P.Ok) (hn : P.coeff (fun _ => .pos) .pos ≠ 0)
    (hA : UnitMatrix A) {r : ℋ (Composer n)} (hr : Composer.Good r)
    (hg : FineGain g) (hs : Good s) :
    Works s P A g (s.palette r P A g) := by
  have H m := hr P hp A hA g hg _ (hs.field hp m) s.test hs.test
  refine ⟨?_, light_join fun m => (H m).2.1, ?_⟩
  · evt [Ev.forall_finite.mpr fun m => (H m).1] with h
    exact ok_join h
  · intro x hx
    have hm (m : Mode) := single hs hn
      (A := A) ⟨(H m).1, (H m).2.1, hg.pos, fun _ _ => .fixed hp⟩
      (H m).2.2 (hx m)
    simpa only [Performance.play, setup, palette, sum_join, mode_tag, join_row] using
      Models.sum (s := Finset.univ) hm

/-- Desired first-variation coefficient. -/
def slope (s : Score) (d : Mode → Fin n → Signal) : ℂ :=
  ∑ m, s.c m * ∑ i, Far.signAct i (probe s.test (d m i))

open Performance

section
variable (s : Score) (b : Signal) (hb : probe s.test b = 1)
include hb

theorem echo_base (hc : ∑ m, s.c m = 1) :
    (∑ m, s.echo m (fun _ : Fin n => b)) = s.target := by
  simp [echo, probes, hb, Far.signAct, ← Finset.sum_smul, hc]

theorem echo_tangent (d : Mode → Fin n → Signal) :
    (∑ i, ∑ m, s.echo m (insertAt (fun _ => b) (d m) i)) =
    s.slope d • s.target := by
  rw [Finset.sum_comm]
  simp only [echo, slope, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  have : probes s.test (insertAt (fun _ => b) (d m) i) =
      Far.signAct i (probe s.test (d m i)) := by
    rw [probes, Finset.prod_eq_single i]
    · simp [insertAt]
    · intro j _ hne
      simp [insertAt, hne, hb, Far.signAct]
    · simp
  rw [this]

end

/-- On replicated input jets within each mode, implement the requested
value and slope. -/
theorem Works.attains {p : ℋ (Performance n)}
    (h : Works s P A p.gain p.toPalette) (hc : Clear p P A)
    (hs : Good s) {b : ℋ Signal} (hb : Schwartz b) (h1 : Ev (probe s.test b = 1))
    (d : ℋ (Mode → Fin n → Signal)) (hd : ∀ (m : Mode) (i : Fin n), Schwartz (d m i))
    {x v : ℋ Sheet} {u : ℋ (Pool n Stream)}
    (hu : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin n,
      Attains (u k i) x v b (d (mode k) i)) :
    Attains (p.render u) x v s.target (s.slope d • s.target) := by
  obtain ⟨j, k⟩ := hc.attains (fun a => d (mode a)) hu
  constructor
  · refine (j.trans (h.plays (fun _ _ => b) (fun _ _ => hb))).congr (.all rfl) ?_
    evt [h1, hs.normalized] with h1 e
    exact echo_base _ _ h1 e
  · refine (k.trans (Models.sum fun i =>
      h.plays (fun m => insertAt (fun _ => b) (d m) i)
        (fun m j => insert_hyper (fun _ => hb) (hd m) i j))).congr (.all rfl) ?_
    evt [h1]
    exact echo_tangent _ _ h1 d

end Score

/-! ## Three-hop smoothing

In the synchronization layers there are boundedly many terms per
output, and their translations and frequencies are bounded. To reason
about paths without fixing a global circuit, use the following
continuation formulation. For signal `u`, say `SmoothAfter l u` if,
after processing *any* suffix of individual row variations following
the template list `l` (all of it), the result is Schwartz. Thus e.g.
a finite sum at the next stage also inherits the tail condition.

Across three steps with the Far triple condition, initial X₀ suffices.
Proof: compensate output translations by linear displacements in
the three ray-time integrations, so the varied leaf has zero shift.
Use the `Shift` calculus.

We specialize here to cubic rows.
-/

def spoke (P : Collision 3) (i : Fin 3) : Far.Step := ⟨P.leaf i, P.out⟩

theorem spoke_ok {P : Collision 3} (hp : P.Ok) (i : Fin 3) : (spoke P i).Ok :=
  ⟨hp.leaf i, hp.out, hp.sep i⟩

/-- Step data echo a model spoke. -/
def Echoes (p : ℋ Far.Step) (P : Collision 3) :=
  ∃ i : Fin 3, Cv p.minus (P.leaf i) ∧ Cv p.plus P.out

theorem Near.echoes {p : ℋ (Collision 3)} {P : Collision 3} (h : Near p P) (i : Fin 3) :
    Echoes (spoke p i) P := ⟨i, h.leaf i, h.out⟩

theorem Echoes.congr {p q : ℋ Far.Step} {P : Collision 3}
    (h : Echoes p P) (e : Ev (p = q)) : Echoes q P :=
  let ⟨i, hl, hr⟩ := h
  ⟨i, hl.congr_ev (by evt [e]; rw [e]), hr.congr_ev (by evt [e]; rw [e])⟩

def linearTx (U : Mat 3) : Tx := ⟨U, 0, Mat.one 2⟩

/-- Triple condition for all paths at coalescence. -/
structure Weaves (P Q R : Collision 3) (U V : Mat 3) : Prop where
  lok : P.Ok
  mok : Q.Ok
  rok : R.Ok
  det (i j k : Fin 3) :
    Far.Triple.det
      ⟨spoke P i, spoke Q j, spoke R k, linearTx U, linearTx V⟩ ≠ 0

namespace Weaves
variable {P Q R : Collision 3} {U V : Mat 3} (h : Weaves P Q R U V)
variable {T : ℋ Far.Triple}
include h

theorem determinant (hp : Echoes T.p P) (hq : Echoes T.q Q) (hr : Echoes T.r R)
    (hu : Ev (T.pq.A = U)) (hv : Ev (T.qr.A = V)) :
    ∃ d : ℝ, d ≠ 0 ∧ Cv T.det d := by
  obtain ⟨i, hi, hi'⟩ := hp
  obtain ⟨j, hj, hj'⟩ := hq
  obtain ⟨k, hk, hk'⟩ := hr
  refine ⟨_, h.det i j k, Far.Triple.tendsto_det (T := @T)
    (spoke_ok h.lok i) (spoke_ok h.mok j) hi hi' hj hj' hk hk' ?_ ?_⟩
  · exact cv_const.congr_ev (by evt [hu]; rw [hu]; rfl)
  · exact cv_const.congr_ev (by evt [hv]; rw [hv]; rfl)

end Weaves

/-- One layer of a smoothing triple. Matrix on the incoming edge. -/
abbrev Template := Collision 3 × Mat 3

/-- One term in a synchronized-layer first variation. -/
structure Hop (t : Template) where
  atom : ℋ (Atom 3)
  obs : ℋ (Collision 3)
  x : ℋ (Fin 3 → Signal)
  i : Fin 3
  ok : Ev (atom.Ok t.2)
  mild : Atom.Mild ordinary atom
  near : Near obs t.1
  base (j : Fin 3) : Schwartz (x j)

namespace Hop
open Function
variable {t : Template} (h : Hop t)

def op : ℋ (Signal →ₗ[ℝ] Signal) :=
  (h.atom.raw h.obs).toLinearMap h.x h.i

def step : ℋ Far.Step := spoke h.obs h.i
def tx : ℋ Tx := h.atom.tx h.i

theorem shape : Shape ordinary h.obs := h.near.shape
theorem step_ok : Ev h.step.Ok := by evt [h.near.ok] with e; exact spoke_ok e _
theorem tx_ok : Ev h.tx.Ok := by evt [h.ok] with e; exact (e _).1
theorem tx_template : Ev (h.tx.A = t.2) := by evt [h.ok] with e; exact (e _).2
theorem lens : Lens ordinary h.tx := Atom.lenses h.ok _ _

theorem inputs (hf : (Xm 0).O f 1) (j : Fin 3) :
    (Xm 0).O (update h.x h.i f j) 1 := by
  by_cases hj : j = h.i
  · simpa [hj] using hf
  · simpa [hj] using (h.base j).xm 0

theorem out (hf : (Xm 0).O f 1) : (Xm 0).O (h.op f) 1 :=
  (Atom.bound h.ok h.shape (h.inputs hf)).1.trans (h.mild.costs _)

/-- Displacement of the varied input as induced by output and
ray-time displacements. -/
def back (μ : ℋ (Move (X 3))) (τ : ℋ (Move ℝ)) : ℋ (Move (X 3)) :=
  fun δ => h.tx.A.inv.mv (h.step.back (μ δ) (τ δ))

variable {m : ℕ} {μ : ℋ (Move (X 3))} {τ : ℋ (Move ℝ)}
variable (hμ : Path ordinary m μ) (hτ : Path ordinary m τ)
include hμ hτ

theorem path : Path ordinary m (h.back μ τ) :=
  (((h.shape.out.path hμ hτ).mv (h.shape.leaf h.i).proj).mv h.lens.inverse)

/-- One layer of propagation of shifted regularity. -/
theorem shift (hf : (Xm 0).O f 1) {d : ℕ} (hd : 2 ≤ d)
    (hs : Shift ordinary m d 1 (h.back μ τ) f 1) :
    Shift ordinary m (4 + m) 1 μ (h.op f) 1 := by
  let r : Fin 3 → ℕ := update (fun _ => 4 + m) h.i d
  let y : ℋ (Fin 3 → Signal) := h.atom.send (update h.x h.i f)
  have c : Ev (∀ j, Continuous (y j)) :=
    Ev.forall_finite.mpr fun j => ((Atom.lenses h.ok j _).xm (h.inputs hf j)).decay.continuous
  have hy (j : Fin 3) : Shift ordinary m (r j) 1
      (fun δ => (h.obs.leaf j).proj.mv (h.obs.out.rayAt (μ δ) (τ δ))) (y j) 1 := by
    have lens := Atom.lenses h.ok j ordinary
    refine (lens.shift (a := 1) ?_).mono ?_
    · by_cases hj : j = h.i
      · subst j; simpa [r] using! hs
      · simp only [r, update_of_ne hj]
        exact ((h.base j).xm m).decay.shift .refl
          (((h.shape.out.path hμ hτ).mv (h.shape.leaf j).proj).mv lens.inverse)
    · simpa using wgt_limited (h.mild.d j) (r j)
  have he (j : Fin 3) : 2 ≤ r j := by
    by_cases hj : j = h.i
    · simpa [r, hj] using hd
    · simp only [r, update_of_ne hj]; omega
  have hshift := h.shape.shift (d := 4 + m) hμ hτ .refl (Ev.all h.atom.affine)
    hy c h.i (fun j hj => by simp [r, hj]) he
  have e := (Atom.bound h.ok h.shape (h.inputs hf)).2
  simp only [Finset.prod_const_one, mul_one] at hshift
  refine ⟨fun z δ hδ => ((hshift.mono (wgt_limited h.mild.v _)).sym z δ hδ).congr ?_⟩
  evt [e]
  exact Eventually.of_forall fun _ => congrFun e _

end Hop

/-- After paths following the indicated templates, get Schwartz. -/
def SmoothAfter : List Template → (ℋ Signal) → Prop
  | [], f => Schwartz f
  | t :: l, f => ∀ h : Hop t, SmoothAfter l (h.op f)

namespace SmoothAfter

variable {l : List Template}

theorem congr (hf : SmoothAfter l f) (e : Ev (f = g)) : SmoothAfter l g := by
  induction l generalizing f g with
  | nil => exact Schwartz.congr hf e
  | cons t l ih => exact fun h => ih (hf h) (by evt [e]; rw [e])

theorem sum {ι : Type} {s : Finset ι} {x : ℋ (ι → Signal)}
    (hx : ∀ i ∈ s, SmoothAfter l (x i)) :
    SmoothAfter l (∑ i ∈ s, x i) := by
  induction l generalizing x with
  | nil => exact Schwartz.of fun m => Disc.O.sum _ fun i hi => Schwartz.xm (hx i hi) m
  | cons t l ih =>
    intro h
    simp only [map_sum]
    exact ih (fun i hi => hx i hi h)

theorem hsum {ι : Type} {s : ℋ (Finset ι)} {x : ℋ (ι → Signal)}
    (hc : ordinary.Dom (s.card : ℋ ℝ) 1)
    (hx : ∀ i : ℋ ι, Ev (i ∈ s) → SmoothAfter l (x i)) :
    SmoothAfter l (∑ i ∈ s, x i) := by
  induction l generalizing x with
  | nil =>
    refine Schwartz.of fun m => Disc.O.hsum (fun _ => 1) (by simpa using hc) fun i hi => ?_
    simpa using Schwartz.xm (hx i hi) m
  | cons t l ih =>
    intro h
    simp only [map_sum]
    exact ih (fun i hi => hx i hi h)

end SmoothAfter

namespace Palette.Light
variable {p : ℋ (Palette n)} {g : ℋ ℝ}

theorem count (h : Palette.Light p g) : ordinary.Dom (g * p.keys.card) 1 := by
  simpa [Atom.cost, wgt_zero] using h 0

theorem single (h : Palette.Light p g) (m : ℕ) (k : ℋ Addr) (hk : Ev (k ∈ p.keys)) :
    ordinary.Dom (g * (p.row k).cost m) 1 := by
  refine Dom.trans ?_ (h m)
  apply Dom.mul .refl
  exact dom_nn (Ev.all (Atom.cost_pos ..).le) (by
    evt [hk]
    exact Finset.single_le_sum (f := fun i => (p.row i).cost m)
      (fun _ _ => (Atom.cost_pos ..).le) hk)

end Palette.Light

/-- Like `Stream.Smooth` with templates remaining. -/
def Stream.PreSmooth (s : ℋ Stream) (l : List Template) :=
  ∀ ⦃x v : ℋ Sheet⦄, SchwartzAll x → (Xall 0).O v 1 →
    SmoothAfter l (s.d x v)

theorem Stream.PreSmooth.congr {s s' : ℋ Stream} {l : List Template}
    (h : Stream.PreSmooth s l) (e : Ev (s = s')) : Stream.PreSmooth s' l :=
  fun _ _ hx hv => (h hx hv).congr (by evt [e]; rw [e])

namespace Performance.Clear

/-- Propagate the smoothing condition through one layer. -/
theorem preSmooth {p : ℋ (Performance 3)} {P : Collision 3} {U : Mat 3}
    (h : Clear p P U) (hg : Ev (p.gain = 1)) {u : ℋ (Pool 3 Stream)} {l : List Template}
    (ht : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin 3, Stream.Tame (u k i))
    (hr : ∀ k : ℋ Addr, Ev (k ∈ p.keys) → ∀ i : Fin 3,
      Stream.PreSmooth (u k i) ((P, U) :: l)) :
    Stream.PreSmooth (p.render u) l := by
  intro x v hx hv
  simp only [render_d, play, insertAt]
  have hc := h.light.count.congr (x' := (p.keys.card : ℋ ℝ)) (by evt [hg]; rw [hg, one_mul])
  refine SmoothAfter.sum fun i _ => SmoothAfter.hsum hc fun k hk => ?_
  let hop : Hop (P, U) :=
    ⟨p.row k, p.obs k, fun j => (u k j).f x, i, h.row k hk,
      ⟨(h.light.single 1 k hk).congr (by evt [hg]; rw [hg, one_mul])⟩,
      h.near k hk, fun j => (ht k hk j).value hx⟩
  exact (hr k hk i hx hv hop).congr (by evt [hg]; rw [hg, one_smul]; rfl)

end Performance.Clear

namespace Hop

private theorem mat {t : Template} (p : Hop t) : ordinary.Dom p.step.A 1 := by
  simpa only [one_mul] using!
    (p.shape.leaf p.i).proj.mm p.shape.out.lift

private theorem vel {t : Template} (p : Hop t) : ordinary.Dom p.step.v 1 :=
  limited_mv (p.shape.leaf p.i).proj p.shape.out.ray

variable {t u v : Template} (p : Hop t) (q : Hop u) (r : Hop v)

def triple : ℋ Far.Triple := ⟨p.step, q.step, r.step, q.tx, r.tx⟩

private theorem triple_mat :
    ordinary.Dom (triple p q r).A 1 ∧ ordinary.Dom (triple p q r).B 1 := by
  let T : ℋ Far.Triple := triple p q r
  have h : ordinary.Dom T.pqA 1 := by
    simpa only [one_mul] using! p.mat.mm q.lens.inverse
  have h' : ordinary.Dom T.qrA 1 := by
    simpa only [one_mul] using! q.mat.mm r.lens.inverse
  constructor
  · simpa only [one_mul] using! h.mm (h'.mm r.mat)
  · apply Dom.tp
    apply Dom.pi
    intro i
    fin_cases i
    · exact p.vel
    · exact limited_mv h q.vel
    · exact limited_mv h (limited_mv h' r.vel)

private theorem compensation (m : ℕ) (w : Weaves t.1 u.1 v.1 u.2 v.2) :
    ∃ τ : ℋ (Move (X 3)), Path ordinary m τ ∧
      Ev (p.back
        (q.back (r.back id (fun δ => τ δ 2)) (fun δ => τ δ 1))
        (fun δ => τ δ 0) = fun _ => 0) := by
  let T : ℋ Far.Triple := triple p q r
  obtain ⟨d, hd, h⟩ := w.determinant (T := T) (p.near.echoes p.i)
    (q.near.echoes q.i) (r.near.echoes r.i) q.tx_template r.tx_template
  have he : Ev (T.det ≠ 0) := h.ev (compl_singleton_mem_nhds hd)
  have hok : Ev T.Ok := by
    evt [he, p.step_ok, q.step_ok, r.step_ok, q.tx_ok, r.tx_ok] with d a b c i j
    exact ⟨a, b, c, i, j, d⟩
  obtain ⟨hA, hB⟩ := triple_mat p q r
  have hi : ordinary.Dom T.B.inv 1 := by
    simpa using! hB.mat_inv (Cv.dom (h.inv₀ hd))
  refine ⟨T.adjust, ⟨fun δ hδ => ?_⟩, ?_⟩
  · exact (((Path.identity (m := m)).mv hA |>.mv hi).sym δ hδ).neg
  · evt [hok]
    funext δ
    have e := (T.linear_back δ (T.adjust δ)).trans (hok.adjust_eq δ)
    exact (congrArg p.tx.A.inv.mv e).trans (Mat.mv_zero _)

/-- Smoothing along any qualified triple. -/
theorem smoothing (w : Weaves t.1 u.1 v.1 u.2 v.2) (hf : (Xm 0).O f 1) :
    Schwartz (r.op (q.op (p.op f))) := by
  refine Schwartz.of fun m => Decay.xm (Shift.decay ?_ Dom.refl)
  obtain ⟨τ, hτ, e⟩ := compensation p q r m w
  have hr := r.path Path.identity (hτ.coord 2)
  have hq := q.path hr (hτ.coord 1)
  apply r.shift Path.identity (hτ.coord 2) (q.out (p.out hf)) (d := 4+m) (by omega)
  apply q.shift hr (hτ.coord 1) (p.out hf) (d := 4+m) (by omega)
  apply p.shift hq (hτ.coord 0) hf (d := 4) (by decide)
  refine ⟨fun y δ hδ => ((hf.decay.stationary m).sym y δ hδ).congr ?_⟩
  evt [e]; rw [e]

end Hop

theorem Weaves.smoothing_after {t u v : Template} (w : Weaves t.1 u.1 v.1 u.2 v.2)
    (hf : (Xm 0).O f 1) : SmoothAfter [t, u, v] f := by
  rw [SmoothAfter]
  intro p
  rw [SmoothAfter]
  intro q
  rw [SmoothAfter]
  intro r
  rw [SmoothAfter]
  exact Hop.smoothing p q r w hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
