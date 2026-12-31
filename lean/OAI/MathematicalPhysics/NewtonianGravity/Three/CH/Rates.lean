module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.DispatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Kit
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CalDefs
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Index.IndexOps
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Gate layout (§CH)

The nonlinear subroutine has two sandwiches. Outer: a dilation, target
in old units (with adjusted amplitude), then inverse dilation. The
adjusted target is compiled via the firing schedule. Inner: to fire
a shot, dilate, use a pulse block, undo. Every linear step (including
dilations) uses SK.

Needs no private settings as input beyond the gate request itself, gate
index, and n. In particular the firing parameters
are exact unreduced rationals and need no runtime-prediction algorithm.

In the second half, calibration, truncation depths, SK stretches, coefficient bounds and
epoch counts are compared in powers of X. We need two separations:

* The nonlinear targets use an external stretch and geometric-series
  coefficients of bounded size (K first, then ε very small).
* After fixing shot templates we can take sch so small that the
  **solution** coefficients are still small (with slow growth: big-O of X^(ε/1000)),
  even though they see the epoch.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open NC Filter SK

/-- Exponent (in powers of X) of the virtual shrinkage. -/
abbrev μ : ℝ := 0.000001

/-- Exponent of the small translation step. -/
abbrev ε (k : Knobs) := k.lo 10200

/-- Precision with room for losses (measured in powers of L). -/
def precision (k : Knobs) := k.gate + 100

/-- Compilation data. -/
structure Machine (D : Dim) (k : Knobs) extends Kit D where
  sk : Solver D.d T.k (precision k) (k.A * ε k / 1000)

/-! ## Exact access to firing parameters -/

namespace Param

variable {K : ℕ}

private def Accessible (u : Param K → ℚ) (r : Param K → RawQ) : Prop :=
  (∀ p, (r p).toRat = u p) ∧
  ∀ {α : Type} {C : Ctx α} {p : α → Param K},
    (∀ i, Runs .nc C (fun x => p x i)) →
    Runs .nc C (fun x => r (p x))

private theorem accessible {u} (hu : u ∈ polys K) : ∃ r, Accessible u r := by
  induction hu using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨fun p => p i, fun _ => rfl, fun hp => hp i⟩
  | algebraMap q =>
    exact ⟨_, fun _ => RawQ.toRat_ofRat q, fun _ => Runs.const _⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a, e, h⟩ := ha
    obtain ⟨b, e', h'⟩ := hb
    refine ⟨fun p => a p + b p, fun p => ?_, ?_⟩
    · rw [RawQ.toRat_add, e, e']; rfl
    · intro _ _ _ hp; nc [h hp, h' hp]
  | mul _ _ _ _ ha hb =>
    obtain ⟨a, e, h⟩ := ha
    obtain ⟨b, e', h'⟩ := hb
    refine ⟨fun p => a p * b p, fun p => ?_, ?_⟩
    · rw [RawQ.toRat_mul, e, e']; rfl
    · intro _ _ _ hp; nc [h hp, h' hp]

@[no_expose] def raw (u : Param K → ℚ) := Classical.epsilon (Accessible u)

theorem raw_eq {u} (hu : u ∈ polys K) (p) : (raw u p).toRat = u p :=
  (Classical.epsilon_spec (accessible hu)).1 p

theorem raw_nc {u} (hu : u ∈ polys K) {α : Type} {C : Ctx α} {p : α → Param K}
    (hp : ∀ i, Runs .nc C (fun x => p x i)) :
    Runs .nc C (fun x => raw u (p x)) :=
  (Classical.epsilon_spec (accessible hu)).2 hp

end Param

variable {D : Dim}

abbrev Tag (D : Dim) := Shape D.d ⊕ D.Sensor × Bool

def tag : VGate D.d → Tag D
  | .inl (s, _) => .inl s
  | .inr (i, b) => .inr (D.sensor i, b)

def scalar : VGate D.d → RawQ
  | .inl (_, q) => q
  | .inr _ => 0

/-! ### Amplitudes

The adjusted targets use geometric-series coefficients: with y=d₃ F / η
we approximate 1 by 1−(1−y)^K and thereby approximate d₃ and 1/d₃ using
powers y^j and the available seed coefficients d₃² F and F.

The outer dilation makes all amplitudes small; no division by measured
data is needed. -/

def stretch (k : Knobs) (n : ℕ) : RawQ :=
  2 ^ ⌈(0.4 * μ * k.A) * n⌉₊

def shrink (k : Knobs) (n : ℕ) : RawQ := (2 ^ k.rvBits n)⁻¹

def smallInv (k : Knobs) (n : ℕ) : RawQ := 2 ^ k.etaBits n

def factor (k : Knobs) (K n j : ℕ) : RawQ :=
  (-1) ^ j * (K.choose (j + 1) : RawQ) * (smallInv k n) ^ (j + 1)

def amplitude (k : Knobs) (K n : ℕ) (m : Aim D) (t : RawQ) (j : ℕ) : RawQ :=
  match m with
  | .translate _ => t * (shrink k n / stretch k n) * factor k K n j
  | .cube _ => (t / 3) * ((shrink k n)⁻¹ / stretch k n ^ 3) * factor k K n j
  | .sensor _ => if j = 0 then (t / 2) / stretch k n ^ 2 else 0

namespace Machine

variable {k : Knobs} (M : Machine D k)

/-- Cost in blocks to implement a linear. -/
def cost (n : ℕ) := M.sk.cost * (n + 1) ^ 2

/-- Cost of one shot. -/
def stride (n : ℕ) := M.cost n + 1 + M.cost n

def innerCost (n : ℕ) (m : Aim D) := (M.shots m).length * M.stride n

def aimCost (n : ℕ) (m : Aim D) := M.cost n + M.innerCost n m + M.cost n

/-- Capacity in blocks per gate. -/
def cap (n : ℕ) := k.letters n / M.length

def start (n j : ℕ) := j * M.cap n

def segment (w : List (Symbol D.d)) := w.flatMap M.linear

def lin (n : ℕ) (r : Request D.d) := M.segment (M.sk.solve n r)

/-- Dilate, act, undo. -/
def sandwich (n : ℕ) (a : Axis D.d) (d : RawQ) (w : List (Letter D.d)) :=
  M.lin n (.inr a, d) ++ w ++ M.lin n (.inr a.swap, d)

def shot (n : ℕ) (m : Aim D) (p : Param M.K) (s : M.Instruction m) :=
  M.sandwich n m.axis (Param.raw s.u p) (M.hit m s)

def inner (n : ℕ) (m : Aim D) (p : Param M.K) :=
  (M.shots m).flatMap (M.shot n m p)

/-- Parameters of the firing solution. To get the (hypothetical) first
firing epoch, add the costs of the outer dilation and first inner dilation. -/
def param (n e : ℕ) (m : Aim D) (t : RawQ) : Param M.K
  | .epoch => (↑(e + M.cost n + M.cost n) : RawQ)
  | .stride => M.stride n
  | .amp j => amplitude k M.K n m t j

def aim (n e : ℕ) (m : Aim D) (t : RawQ) :=
  M.sandwich n m.axis (stretch k n) (M.inner n m (M.param n e m t))

abbrev qStep (D : Dim) := Aim.translate (D := D) (.inl 0)
abbrev pStep (D : Dim) := Aim.translate (D := D) (.inr 0)

/-- Central shift by translation commutator. -/
def central (n e : ℕ) (t : RawQ) :=
  let a := M.aimCost n (qStep D)
  let b := M.aimCost n (pStep D)
  M.aim n e (qStep D) (-t) ++
    M.aim n (e + a) (pStep D) 1 ++
    M.aim n (e + a + b) (qStep D) t ++
    M.aim n (e + a + b + a) (pStep D) (-1)

def core (n e : ℕ) (t : RawQ) : Tag D → List (Letter D.d)
  | .inl .ct => M.central n e t
  | .inl (.quad a) => M.lin n (.inl (.long a), t)
  | .inl (.mix a b) => M.lin n (.inl (.short a b), t)
  | .inl (.lin a) => M.aim n e (.translate a) t
  | .inl (.cubic a) => M.aim n e (.cube a) t
  | .inr (s, b) => M.aim n e (.sensor s) (if b then 1 else -1)

def centralCost (n : ℕ) :=
  let a := M.aimCost n (qStep D)
  let b := M.aimCost n (pStep D)
  a + b + a + b

def coreCost (n : ℕ) : Tag D → ℕ
  | .inl .ct => M.centralCost n
  | .inl (.quad _) | .inl (.mix ..) => M.cost n
  | .inl (.lin a) => M.aimCost n (.translate a)
  | .inl (.cubic a) => M.aimCost n (.cube a)
  | .inr (s, _) => M.aimCost n (.sensor s)

def fill (b : ℕ) := M.segment (List.replicate b none)

def gate (n j : ℕ) (a : Tag D) (t : RawQ) :=
  M.core n (M.start n j) t a ++ M.fill (M.cap n - M.coreCost n a)

/-- Compilation algorithm. -/
def compiler : Compiler D.d :=
  fun n j g => M.gate n j (tag g) (scalar g)

/-! ### Cost checks -/

variable (n : ℕ)

theorem length_segment (w) : (M.segment w).length = w.length * M.length :=
  UniformBlocks.length (fun s _ => (M.linear_block s).length)

theorem length_lin (r) : (M.lin n r).length = M.cost n * M.length := by
  rw [lin, length_segment, M.sk.length]; rfl

theorem length_sandwich (a d w) {b} (h : w.length = b * M.length) :
    (M.sandwich n a d w).length = (M.cost n + b + M.cost n) * M.length := by
  simp only [sandwich, List.length_append, length_lin, h, add_mul]

theorem length_shot (m p s) : (M.shot n m p s).length = M.stride n * M.length :=
  M.length_sandwich n _ _ _ ((M.hit_block m s).length.trans (one_mul _).symm)

theorem length_inner (m p) : (M.inner n m p).length = M.innerCost n m * M.length := by
  rw [innerCost, mul_assoc]
  exact UniformBlocks.length (fun _ _ => M.length_shot ..)

theorem length_aim (e m t) : (M.aim n e m t).length = M.aimCost n m * M.length :=
  M.length_sandwich n _ _ _ (M.length_inner ..)

theorem length_central (e t) : (M.central n e t).length = M.centralCost n * M.length := by
  simp only [central, centralCost, List.length_append, length_aim, add_mul]

theorem length_core (e t a) : (M.core n e t a).length = M.coreCost n a * M.length := by
  rcases a with (_ | _ | _ | _ | _) | ⟨_, _⟩ <;>
    first | exact M.length_central .. | exact M.length_lin .. | exact M.length_aim ..

theorem length_fill (b) : (M.fill b).length = b * M.length := by
  rw [fill, length_segment, List.length_replicate]

theorem length_gate (j a t) (h : M.coreCost n a ≤ M.cap n) :
    (M.gate n j a t).length = M.cap n * M.length := by
  rw [gate, List.length_append, length_core, length_fill, ← add_mul, Nat.add_sub_of_le h]

theorem cap_ok : ∀ᶠ n in atTop, M.cap n * M.length = k.letters n :=
  (k.eventually_dvd_letters M.length_pos).mono fun _ h => Nat.div_mul_cancel h

theorem poly_cost : NC.IsPoly atTop id M.cost :=
  .mul (.const _) (.pow (.add .self (.const _)) _)

theorem poly_stride : NC.IsPoly atTop id M.stride :=
  .add (.add M.poly_cost (.const _)) M.poly_cost

theorem poly_aim (m) : NC.IsPoly atTop id (fun n => M.aimCost n m) :=
  .add (.add M.poly_cost (.mul (.const _) M.poly_stride)) M.poly_cost

theorem poly_core (a) : NC.IsPoly atTop id (fun n => M.coreCost n a) := by
  have h : NC.IsPoly atTop id M.centralCost :=
    .add (.add (.add (M.poly_aim _) (M.poly_aim _)) (M.poly_aim _)) (M.poly_aim _)
  rcases a with (_ | _ | _ | _ | _) | ⟨_, _⟩ <;>
    first | exact h | exact M.poly_cost | exact M.poly_aim _

theorem fits : ∀ᶠ n in atTop, ∀ a, M.coreCost n a ≤ M.cap n := by
  apply eventually_all.mpr
  intro a
  have h := ((M.poly_core a).mul (.const M.length)).size_polylog.rate.eventually_lt_exp
    tendsto_id (half_pos (k.lo_pos 16000))
  exact h.mono fun n hn => (Nat.le_div_iff_mul_le M.length_pos).mpr
    (Nat.cast_le.mp (hn.le.trans (k.letters_ge n)))

/-! ### NC indexing -/

variable {α : Type} {C : Ctx α}

private theorem stretch_nc : Runs .nc C (fun x => stretch k (C.n x)) := by
  unfold stretch μ
  nc

private theorem amplitude_nc (m : Aim D) (j) {t} (ht : Runs .nc C t) :
    Runs .nc C (fun x => amplitude k M.K (C.n x) m (t x) j) := by
  have hs : Runs .nc C (fun x => shrink k (C.n x)) := by
    unfold shrink Knobs.rvBits; nc
  have hf : Runs .nc C (fun x => factor k M.K (C.n x) j) := by
    unfold factor smallInv Knobs.etaBits; nc
  have hd := stretch_nc (k := k) (C := C)
  cases m <;> simp only [amplitude] <;> nc

private theorem param_nc (m) {e t} (he : Runs .nc C e) (ht : Runs .nc C t) (i) :
    Runs .nc C (fun x => M.param (C.n x) (e x) m (t x) i) := by
  cases i with
  | epoch => simp only [param, cost]; nc
  | stride => simp only [param, stride, cost]; nc
  | amp j => exact M.amplitude_nc m j ht

private theorem aimCost_nc (m) : Runs .nc C (fun x => M.aimCost (C.n x) m) := by
  unfold aimCost innerCost stride cost
  nc

private theorem segment_nc {w} (hw : Index .nc C w) :
    Index .nc C (fun x => M.segment (w x)) := by
  refine hw.flatMap (.const M.length) (.of_forall fun _ s _ => (M.linear_block s).length) ?_
  exact fun _ _ h _ => Index.finite_bind h fun _ => .const _

private theorem lin_nc {r} (hr : Runs .nc C r) :
    Index .nc C (fun x => M.lin (C.n x) (r x)) :=
  M.segment_nc (M.sk.index .n .self hr)

private theorem sandwich_nc (a) {d w} (hd : Runs .nc C d) (hw : Index .nc C w) :
    Index .nc C (fun x => M.sandwich (C.n x) a (d x) (w x)) :=
  .append (.append (M.lin_nc (.pair (.const _) hd)) hw) (M.lin_nc (.pair (.const _) hd))

private theorem aim_nc (m) {e t} (he : Runs .nc C e) (ht : Runs .nc C t) :
    Index .nc C (fun x => M.aim (C.n x) (e x) m (t x)) := by
  apply M.sandwich_nc _ stretch_nc
  let p x := M.param (C.n x) (e x) m (t x)
  suffices ∀ w : List (M.Instruction m), (∀ s ∈ w, Shot.Valid (Param.polys _) s) →
      Index .nc C (fun x => w.flatMap (M.shot (C.n x) m (p x))) from
    this _ (M.shots_valid m)
  intro w hw
  induction w with
  | nil => exact .const _
  | cons s w ih =>
    obtain ⟨hs, hw⟩ := List.forall_mem_cons.mp hw
    simp only [List.flatMap_cons]
    exact .append
      (M.sandwich_nc _ (Param.raw_nc hs.1 (M.param_nc _ he ht)) (.const _))
      (ih hw)

private theorem central_nc {e t} (he : Runs .nc C e) (ht : Runs .nc C t) :
    Index .nc C (fun x => M.central (C.n x) (e x) (t x)) := by
  have hq := M.aimCost_nc (C := C) (qStep D)
  have hp := M.aimCost_nc (C := C) (pStep D)
  simp only [central]
  apply Index.append
  · apply Index.append
    · apply Index.append
      · exact M.aim_nc _ he (by nc)
      · exact M.aim_nc _ (by nc) (.const _)
    · exact M.aim_nc _ (by nc) ht
  · exact M.aim_nc _ (by nc) (.const _)

private theorem core_nc (a) {e t} (he : Runs .nc C e) (ht : Runs .nc C t) :
    Index .nc C (fun x => M.core (C.n x) (e x) (t x) a) := by
  rcases a with a | ⟨s, b⟩
  · cases a <;> simp only [core]
    all_goals
      first
        | exact M.central_nc he ht
        | exact M.lin_nc (.pair (.const _) ht)
        | exact M.aim_nc _ he ht
  exact M.aim_nc _ he (.const _)

private theorem gate_nc (a) {j t} (hj : Runs .nc C j) (ht : Runs .nc C t) :
    Index .nc C (fun x => M.gate (C.n x) (j x) a (t x)) := by
  have hcap : Runs .nc C (fun x => M.cap (C.n x)) := by unfold cap; nc
  have hc : Index .nc C (fun x => M.core (C.n x) (M.start (C.n x) (j x)) (t x) a) :=
    M.core_nc _ (by unfold start; nc) ht
  have hl := hc.length
  simp only [length_core] at hl
  have hk : Runs .nc C (fun x => M.coreCost (C.n x) a) := by
    have h : Runs .nc C (fun x => M.coreCost (C.n x) a * M.length / M.length) := by nc
    simpa only [Nat.mul_div_cancel _ M.length_pos] using h
  exact hc.append (M.segment_nc (.replicate (by nc) (.const _)))

private theorem sensor_nc {i} (hi : Runs .nc C i) : Runs .nc C (fun x => D.sensor (i x)) := by
  unfold Dim.sensor
  apply Runs.dite (by nc) _ (.const _)
  exact Runs.finite (by nc; exact hi.pull _) _

private theorem tag_nc {g : α → VGate D.d} (hg : Runs .nc C g) :
    Runs .nc C (fun x => tag (g x)) := by
  apply hg.sum_cases <;> intro _ _ _ _ v hv e
  · exact hv.fst.inl.congr (e.mono fun _ h => (congrArg tag h).symm)
  · exact ((sensor_nc hv.fst).pair hv.snd).inr.congr (e.mono fun _ h => (congrArg tag h).symm)

private theorem scalar_nc {g : α → VGate D.d} (hg : Runs .nc C g) :
    Runs .nc C (fun x => scalar (g x)) := by
  apply hg.sum_cases <;> intro _ _ _ _ v hv e
  · exact hv.snd.congr (e.mono fun _ h => (congrArg scalar h).symm)
  · exact (Runs.const 0).congr (e.mono fun _ h => (congrArg scalar h).symm)

/-- Complexity side of the contract. -/
theorem easy : M.compiler.Easy k where
  length := by
    filter_upwards [M.fits, M.cap_ok] with n hf hc
    intro i g _ _
    exact (M.length_gate _ _ _ _ (hf _)).trans hc
  index := by
    intro α C i g _ hi hg _
    exact Index.finite_bind (f := fun x a => M.gate (C.n x) (i x) a (scalar (g x)))
      (tag_nc hg) (fun a => M.gate_nc a hi (scalar_nc hg))

end Machine
end OAI.MathematicalPhysics.NewtonianGravity.Three.CH

/-! ## Rates -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH
open Filter Asymptotics NC Cal

variable {D : Dim} {k : Knobs}

/-- Nominal accuracy exponent in powers of X (negative). -/
def err (k : Knobs) := -(precision k) / k.A

/-- Exponent of H. -/
def σ (k : Knobs) := k.sch / k.A

theorem σ_pos (k : Knobs) : 0 < σ k := div_pos (k.lo_pos _) (k.lo_pos _)

theorem ε_pos (k : Knobs) : 0 < ε k := k.lo_pos _

theorem μ_eq : μ = 0.000001 := rfl

theorem err_le (k : Knobs) : err k ≤ -100 := by
  unfold err precision Knobs.A Knobs.gate
  est [k.hi_pos 10000, k.lo_le_one 1000, k.lo_pos 1000]

theorem err_out (k : Knobs) : k.A * (err k + 90) ≤ -k.gate - 1 := by
  unfold err precision Knobs.A Knobs.gate
  est [k.lo_pos 1000, k.lo_le_one 1000]

structure Rates (k : Knobs) : Prop where
  letter : precision k ≤ k.letter
  eps : ε k ≤ μ / 1000
  sch : σ k ≤ ε k / 1000
  sym : k.symRate < k.sch / 2

theorem rates : ∀ᶠ k in hierarchy, Rates k := by
  filter_upwards [show ∀ᶠ k in hierarchy, precision k ≤ k.letter ∧ ε k ≤ μ / 1000 ∧
    σ k ≤ ε k / 1000 ∧ k.symRate < k.sch / 2 by unfold precision μ σ; knobs] with k h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem Rates.rules (r : Rates k) :
    μ = 0.000001 ∧ err k ≤ -100 ∧ 0 < ε k ∧ ε k ≤ μ / 1000 ∧ 0 < σ k ∧ σ k ≤ ε k / 1000 :=
  ⟨μ_eq, err_le k, ε_pos k, r.eps, σ_pos k, r.sch⟩

variable {ι κ : Type} {l : Filter ι}

/-- Asymptotic setting for compilation. -/
structure Site (D : Dim) (k : Knobs) (l : Filter ι) extends Cal.Model D l where
  n : ι → ℕ
  large : Tendsto n l atTop
  levels : X = k.X ∘ n
  rates : Rates k

def Site.reindex (B : Site D k l) {u : Filter κ} {ρ : κ → ι} (h : Tendsto ρ u l) : Site D k u where
  toModel := B.toModel.reindex h
  n := B.n ∘ ρ
  large := B.large.comp h
  levels := congrArg (· ∘ ρ) B.levels
  rates := B.rates

/-- Size bound on coefficients or parameters. -/
def O {E : Type} [Norm E] (s : Scale l) (p : ℝ) (f : ι → E) : Prop := f =O[l] s.w p

namespace O

variable {s : Scale l} {p q : ℝ} {E : Type} [NormedAddCommGroup E] {f g : ι → E}

theorem big (hf : O s p f) : f =O[l] s.w p := hf

theorem mono (hf : O s p f) (h : p ≤ q) : O s q f :=
  hf.big.trans (s.big h)

theorem self (s : Scale l) (p) : O s p (s.w p) := isBigO_refl _ _

theorem const (a : E) : O s 0 (fun _ => a) := by
  rw [O, s.w_zero]
  exact isBigO_of_le' (c := ‖a‖) _ fun _ => by simp

theorem add (hf : O s p f) (hg : O s p g) : O s p (fun i => f i + g i) := hf.big.add hg

theorem congr (hf : O s p f) (e : f =ᶠ[l] g) : O s p g := hf.big.congr' e .rfl

theorem of_le {r : ι → ℝ} (hr : O s p r) (h : ∀ᶠ i in l, ‖f i‖ ≤ r i) : O s p f :=
  (IsBigO.of_bound 1 (h.mono fun _ hi => hi.trans (by rw [one_mul]; exact le_abs_self _))).trans hr.big

theorem bdd (hf : O s p f) (hp : p ≤ 0) : f =O[l] (1 : ι → ℝ) :=
  s.w_zero ▸ (hf.mono hp).big

theorem eventually_le (hf : O s p f) (h : p < q) : ∀ᶠ i in l, ‖f i‖ ≤ s.w q i := by
  filter_upwards [(hf.big.trans_isLittleO (s.little h)).bound zero_lt_one] with i hi
  rwa [one_mul, Real.norm_of_nonneg (s.w_pos _ _).le] at hi

theorem reindex (hf : O s p f) {u : Filter κ} {ρ : κ → ι} (h : Tendsto ρ u l) :
    O (s.reindex h) p (f ∘ ρ) := hf.big.comp_tendsto h

variable {a b : ι → ℝ}

theorem mul (ha : O s p a) (hb : O s q b) : O s (p + q) (fun i => a i * b i) := by
  rw [O, s.w_add]; exact ha.big.mul hb

theorem pow (ha : O s p a) (n : ℕ) : O s (p * n) (fun i => a i ^ n) := by
  rw [O, s.w_mul_nat]; exact ha.big.pow _

end O

namespace Site

variable (B : Site D k l)

theorem Lw (p : ℝ) (i) : scaleL (B.n i) ^ (k.A * p) = B.w p i :=
  (Real.rpow_mul (scaleL.pos _).le ..).trans
    (congrArg (· ^ p) (congrFun B.levels.symm i))

def H (i : ι) : ℝ := scaleL (B.n i) ^ k.sch

theorem wσ : B.w (σ k) = B.H := funext fun i => by
  rw [← B.Lw, σ, mul_div_cancel₀ _ (k.lo_pos 1000).ne']; rfl

theorem H_pos (i) : 0 < B.H i := Real.rpow_pos_of_pos (scaleL.pos _) _

theorem H_size : O B.scale (σ k) B.H := B.wσ ▸ O.self _ _

theorem H_inv_size : O B.scale (-σ k) (fun i => (B.H i)⁻¹) :=
  B.wσ ▸ (B.w_neg (σ k) ▸ O.self _ _ : O B.scale (-σ k) (B.w (σ k))⁻¹)

abbrev rv (i : ι) := k.rv (B.n i)
abbrev eta (i : ι) := k.eta (B.n i)

/-- Outer dilation. -/
def d (i : ι) : ℝ := (stretch k (B.n i)).toRat

private theorem grain_size {r p : ℝ} (e : r = k.A * p) :
    O B.scale (-p) (fun i => grain r (B.n i)) :=
  (O.self _ _).of_le <| .of_forall fun i => by
    rw [Real.norm_of_nonneg (grain_pos _ _).le, ← B.Lw, mul_neg, ← e]
    exact grain_le ..

private theorem grain_inv_size {r p : ℝ} (e : r = k.A * p) (hr : 0 ≤ r) :
    O B.scale p (fun i => (grain r (B.n i))⁻¹) :=
  isBigO_of_le' (c := 2) _ fun i => by
    rw [Real.norm_of_nonneg (inv_pos.mpr (grain_pos _ _)).le,
      Real.norm_of_nonneg (B.w_pos _ _).le, ← B.Lw, ← e, grain, inv_inv, mul_comm (2 : ℝ)]
    exact pow_ceil_le hr _

theorem rv_size : O B.scale (-μ) B.rv := B.grain_size (by unfold μ; est)

theorem rv_inv_size : O B.scale μ (B.rv)⁻¹ := B.grain_inv_size (by unfold μ; est) (by positivity)

theorem eta_size : O B.scale (-ε k) B.eta := B.grain_size (mul_comm ..)

theorem eta_inv_size : O B.scale (ε k) (B.eta)⁻¹ := B.grain_inv_size (mul_comm ..) (by positivity)

theorem d_eq (i) : B.d i = (grain (0.4 * μ * k.A) (B.n i))⁻¹ := by simp [d, stretch, grain]

theorem d_one (i) : 1 ≤ B.d i := by rw [B.d_eq, grain, inv_inv]; exact one_le_pow₀ one_le_two

theorem d_pos (i) : 0 < B.d i := zero_lt_one.trans_le (B.d_one _)

theorem d_size : O B.scale (0.4 * μ) B.d :=
  (funext B.d_eq).symm ▸ B.grain_inv_size (mul_comm ..) (by unfold μ; positivity)

theorem d_inv_size : O B.scale (-(0.4 * μ)) (B.d)⁻¹ :=
  (B.grain_size (mul_comm ..)).congr <| .of_forall fun i => by rw [Pi.inv_apply, B.d_eq, inv_inv]

theorem err_eq (i) : B.w (err k) i = scaleL (B.n i) ^ (-precision k) := by
  rw [← B.Lw, err, mul_div_cancel₀ _ (k.lo_pos 1000).ne']

/-- Admissible epoch. -/
def Time (t : ι → ℕ) := O B.scale (σ k) (fun i => (t i : ℝ))

namespace Time

variable {B} {t v : ι → ℕ}

theorem size (h : B.Time t) : O B.scale (σ k) (fun i => (t i : ℝ)) := h

theorem const (n : ℕ) : B.Time (fun _ => n) := (O.const _).mono (σ_pos _).le

theorem reindex (ht : B.Time t) {u : Filter κ} {ρ : κ → ι} (h : Tendsto ρ u l) :
    (B.reindex h).Time (t ∘ ρ) := ht.size.reindex h

theorem of_le (ht : B.Time t) (h : ∀ᶠ i in l, v i ≤ t i) : B.Time v := by
  apply ht.size.of_le
  filter_upwards [h] with i hi
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr hi

theorem add (ht : B.Time t) (hv : B.Time v) : B.Time (fun i => t i + v i) :=
  (ht.size.add hv.size).congr (.of_forall fun _ => (Nat.cast_add ..).symm)

theorem of_rate {r} (hr : RateBound l B.n r (fun i => (t i).size)) (h : r < k.sch) :
    B.Time t :=
  B.H_size.of_le <| (hr.eventually_lt_exp B.large h).mono fun _ hx => by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hx.le

end Time

theorem slots_time : B.Time (fun i => k.slots (B.n i)) :=
  Time.of_rate k.rate_slots (by est [B.rates.sym])

theorem poly_time {t} (h : NC.IsPoly atTop id t) : B.Time (fun i => t (B.n i)) := by
  have h' := h.size_polylog.rate.eventually_lt_exp tendsto_id (k.lo_pos 16000)
  apply B.H_size.of_le
  filter_upwards [B.large.eventually h'] with i hi
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hi.le

variable (M : Machine D k)

theorem cost_time : B.Time (fun i => M.cost (B.n i)) := B.poly_time M.poly_cost

theorem stride_time : B.Time (fun i => M.stride (B.n i)) := B.poly_time M.poly_stride

theorem aim_time (m) : B.Time (fun i => M.aimCost (B.n i) m) :=
  B.poly_time (t := fun n => M.aimCost n m) (M.poly_aim m)

theorem cap_time : B.Time (fun i => M.cap (B.n i)) := by
  have h : B.Time (fun i => k.letters (B.n i)) :=
    Time.of_rate k.rate_letters (half_lt_self (k.lo_pos 16000))
  exact h.of_le (.of_forall fun _ => Nat.div_le_self ..)

theorem start_time {j : ι → ℕ} (hj : ∀ᶠ i in l, j i ≤ k.pulses (B.n i)) :
    B.Time (fun i => M.start (B.n i) (j i)) :=
  B.slots_time.of_le (hj.mono fun _ h => Nat.mul_le_mul h (Nat.div_le_self ..))

end Site

/-! ## Growth budget of the firing solution -/

namespace Param

variable {K : ℕ}

/-- Growth for data of size X^r. -/
def Growth (u : Param K → ℚ) (d : ℝ) : Prop :=
  ∀ {ι : Type} {l : Filter ι} (s : Scale l) {r : ℝ}, 0 ≤ r →
  ∀ (x : ι → Param K), (∀ v, O s r (fun i => (val v (x i) : ℝ))) →
    O s (d * r) (fun i => (u (x i) : ℝ))

theorem Growth.mono {u : Param K → ℚ} {d e} (h : Growth u d) (hde : d ≤ e) :
    Growth u e :=
  fun s _ hr x hx => (h s hr x hx).mono (mul_le_mul_of_nonneg_right hde hr)

theorem exists_growth {u : Param K → ℚ} (h : u ∈ polys K) :
    ∃ d, Growth u d := by
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    exact ⟨1, fun _ _ _ _ hx => (hx v).mono (one_mul _).symm.le⟩
  | algebraMap q =>
    exact ⟨0, fun _ _ _ _ _ => (O.const (q : ℝ)).mono (zero_mul _).symm.le⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨e, he⟩ := hb
    exact ⟨max d e, fun s _ hr x hx =>
      ((hd.mono (le_max_left ..) s hr x hx).add
        (he.mono (le_max_right ..) s hr x hx)).congr
          (.of_forall fun _ => (Rat.cast_add ..).symm)⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨e, he⟩ := hb
    exact ⟨d + e, fun s _ hr x hx =>
      (((hd s hr x hx).mul (he s hr x hx)).mono (add_mul ..).ge).congr
        (.of_forall fun _ => (Rat.cast_mul ..).symm)⟩

end Param

namespace Kit

variable (B : Kit D)

private def Budget (d : ℝ) : Prop :=
  ∀ m, ∀ s ∈ B.shots m, Param.Growth s.u d ∧ Param.Growth (s.u ^ B.deg m.axis s.index) d

private theorem budget : ∃ d, B.Budget d := by
  apply Eventually.exists (f := atTop)
  unfold Budget
  apply eventually_all.mpr
  intro m
  apply (eventually_all_finite (B.shots m).finite_toSet).mpr
  intro s hs
  have hu := (B.shots_valid m s hs).1
  obtain ⟨d, hd⟩ := Param.exists_growth hu
  obtain ⟨e, he⟩ := Param.exists_growth (pow_mem hu (B.deg m.axis s.index))
  filter_upwards [eventually_ge_atTop d, eventually_ge_atTop e] with _ h h'
  exact ⟨hd.mono h, he.mono h'⟩

/-- Growth multiplicity needed by the firing solution. -/
@[no_expose] def growth := B.budget.choose

end Kit

/-- Meet both growth and precision constraints. K controls geometric
series. h controls BCH order, jet discard and weight discard. -/
structure Meter (B : Kit D) (k : Knobs) : Prop where
  K_deep : -0.0001 * B.K ≤ err k - 20
  K_cap : ε k * B.K ≤ μ / 100
  h_deep : -(ε k / 16) * B.h ≤ err k - 20
  firing : B.growth * σ k ≤ ε k / 1000

/-- The needed meter inequalities hold even with a kit depending arbitrarily
on the first 15,000 knobs (except for K and h fixed to earlier order knobs).
In particular the kit can depend on the rank-14000 degree bound for letter logs. -/
theorem meter (B : Knobs → Kit D)
    (hK : ∀ k, (B k).K = k.ord 10100)
    (hh : ∀ k, (B k).h = k.ord 10300)
    (hb : ∀ k t, B (hybrid 15000 k t) = B k) :
    ∀ᶠ k in hierarchy, Meter (B k) k := by
  have hf : ∀ᶠ k in hierarchy, (B k).growth * σ k ≤ ε k / 1000 := by
    apply (hierarchy_split 15000).mpr
    apply Eventually.of_forall
    intro k
    simp only [hb]
    change ∀ᶠ t in hierarchy, (B k).growth * (t.sch / k.A) ≤ ε k / 1000
    knobs
  have hr : ∀ᶠ k in hierarchy,
      -0.0001 * (B k).K ≤ err k - 20 ∧ ε k * (B k).K ≤ μ / 100 ∧
      -(ε k / 16) * (B k).h ≤ err k - 20 := by
    simp only [hK, hh, err, precision, μ]
    knobs
  exact (hr.and hf).mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

/-! ## Adjusted targets -/

namespace Site

variable (B : Site D k l)

/-- Translate/cube: apart from unit correction.
Sensor: entire multiplier. -/
def multiplier (m : Aim D) (t : ι → ℝ) (i : ι) : ℝ :=
  match m with
  | .translate _ => t i * (B.rv i * (B.d i)⁻¹)
  | .cube _ => (t i * 3⁻¹) * ((B.rv i)⁻¹ * (B.d i)⁻¹ ^ 3)
  | .sensor _ => (t i * 2⁻¹) * (B.d i)⁻¹ ^ 2

theorem multiplier_size (m) {t} (ht : O B.scale 0 t) :
    O B.scale (-(μ / 10)) (B.multiplier m t) := by
  cases m with
  | translate => exact (ht.mul (B.rv_size.mul B.d_inv_size)).mono (by unfold μ; est)
  | cube =>
    exact ((ht.mul (O.const (3 : ℝ)⁻¹)).mul (B.rv_inv_size.mul (B.d_inv_size.pow 3))).mono
      (by unfold μ; push_cast; est)
  | sensor =>
    exact ((ht.mul (O.const (2 : ℝ)⁻¹)).mul (B.d_inv_size.pow 2)).mono (by unfold μ; push_cast; est)

def geomFactor (K j : ℕ) (i : ι) : ℝ :=
  (-1) ^ j * (K.choose (j + 1) : ℝ) * (B.eta i)⁻¹ ^ (j + 1)

def correction (K : ℕ) (m : Aim D) (j : ℕ) : ι → ℝ :=
  match m with
  | .sensor _ => fun _ => if j = 0 then 1 else 0
  | _ => B.geomFactor K j

theorem correction_size (M : Kit D) (h : Meter M k) (m) (j : Fin M.K) :
    O B.scale (μ / 100) (B.correction M.K m j) := by
  have hz : O B.scale (μ / 100) (B.geomFactor M.K j) := by
    have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fin.isLt j)) (ε_pos k).le
    exact ((O.const _).mul (B.eta_inv_size.pow (j.val + 1))).mono
      (by rw [zero_add]; exact he.trans h.K_cap)
  cases m with
  | sensor => exact (O.const _).mono (by unfold μ; est)
  | translate | cube => exact hz

private theorem shrink_val (i) : ((shrink k (B.n i)).toRat : ℝ) = B.rv i := by
  simp [shrink, rv, Knobs.rv_def]

private theorem factor_val (K i j) :
    ((factor k K (B.n i) j).toRat : ℝ) = B.geomFactor K j i := by
  simp [factor, smallInv, geomFactor, eta, Knobs.eta_def]

abbrev scalarVal (t : ι → RawQ) (i : ι) : ℝ := (t i).toRat

private theorem amplitude_val (K m t j i) :
    ((amplitude k K (B.n i) m (t i) j).toRat : ℝ) =
      B.multiplier m (scalarVal t) i * B.correction K m j i := by
  cases m with
  | translate | cube =>
    simp [amplitude, multiplier, correction, d, scalarVal, shrink_val, factor_val,
      div_eq_mul_inv]
  | sensor =>
    by_cases hj : j = 0 <;>
      simp [amplitude, multiplier, correction, d, scalarVal, hj, div_eq_mul_inv]

variable (M : Machine D k)

def params (e : ι → ℕ) (m : Aim D) (t : ι → RawQ) (i) :=
  M.param (B.n i) (e i) m (t i)

theorem amp (e m t j i) :
    (Param.val (.amp j) (B.params M e m t i) : ℝ) =
      B.multiplier m (scalarVal t) i * B.correction M.K m j i :=
  B.amplitude_val ..

theorem epoch (e m t i) :
    Param.val .epoch (B.params M e m t i) =
      ((e i + M.cost (B.n i) + M.cost (B.n i) : ℕ) : ℚ) :=
  RawQ.toRat_natCast _

theorem stride (e m t i) :
    Param.val .stride (B.params M e m t i) = (M.stride (B.n i) : ℚ) :=
  RawQ.toRat_natCast _

/-- Inner schedule parameters have prescribed stride and grow at
most on the scale of the epoch. -/
structure Safe (x : ι → Param M.K) : Prop where
  stride (i) : Param.val .stride (x i) = (M.stride (B.n i) : ℚ)
  size (v) : O B.scale (σ k) (fun i => (Param.val v (x i) : ℝ))

theorem safe_params (h : Meter M.toKit k) {e} (he : B.Time e) (m)
    {t} (ht : O B.scale 0 (scalarVal t)) :
    B.Safe M (B.params M e m t) := by
  refine ⟨B.stride M e m t, ?_⟩
  intro v
  cases v with
  | epoch =>
    simp only [B.epoch, Rat.cast_natCast]
    exact ((he.add (B.cost_time M)).add (B.cost_time M)).size
  | stride =>
    simp only [B.stride, Rat.cast_natCast]
    exact (B.stride_time M).size
  | amp j =>
    simp only [B.amp]
    exact ((B.multiplier_size m ht).mul (B.correction_size _ h m j)).mono
      (by est [μ_eq, σ_pos k])

variable {B M} {m : Aim D} {x : ι → Param M.K}

theorem Safe.shot (hx : B.Safe M x) (h : Meter M.toKit k) {s} (hs : s ∈ M.shots m) :
    O B.scale (ε k / 1000) (fun i => (s.u (x i) : ℝ)) ∧
    O B.scale (ε k / 1000)
      (fun i => ((s.u (x i) ^ M.deg m.axis s.index : ℚ) : ℝ)) :=
  let g := M.toKit.budget.choose_spec m s hs
  ⟨(g.1 _ (σ_pos k).le x hx.size).mono h.firing, (g.2 _ (σ_pos k).le x hx.size).mono h.firing⟩

end Site

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH
