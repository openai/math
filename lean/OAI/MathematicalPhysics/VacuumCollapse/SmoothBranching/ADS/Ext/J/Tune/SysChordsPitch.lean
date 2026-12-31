module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysDoubles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysHalves
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysEcho
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Hearing the linear correction

ADS jbelt. Right inverse, its adjoint, and its calibration for Tanner probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped DPrice Stamp StampCalc ZoomCalc.ZMove ZoomCalc.ZMove.Side

/-!
## Right inverse on tuning coordinates

ADS jbelt, modulated system. We invert the leading map from tuning
variables to equations. This will give both a correction step and
the adjoint needed for the echo formula.

On changing the powers:

* At DC invert the swap unrestricted.
* At other beats use the resolvent, inverting **on the span**, and
  use the remaining degrees of freedom to pay the Ward rows.
  The velocity variable picks up the slack.
-/

section
namespace Inverse

open ZoomCalc Pod
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd

variable [Zoom] {b : Book}

section

variable (m : b.Wave → K) (g : b.Wave → b.Wave → K)

open Classical in
def matrix (u : Beat) (i j : b.Wave) : K :=
  if u = 0 then (if b.bond i = j then (m i)⁻¹ else 0)
  else g i j

def respond (u : Beat) (z : b.Wave → KC) (i : b.Wave) : KC :=
  ∫ᶻ j, matrix m g u i j • z j ∂tabZ b.Wave

/-- Velocity picking up the slack. -/
def slack (u : Beat) (z : b.Wave → KC) (i : b.Wave) : KC :=
  z i - m i • respond m g u z (b.bond i)

variable (y : Halves b)

def wanted (u : Beat) (i : b.Wave) : KC :=
  y.power u i - m i • y.vel u (b.bond i)

def solution (u : Beat) : Slice b
  | .E i => y.vel u i + respond m g u (wanted m y u) i
  | .W i => slack m g u (wanted m y u) i
  | .L h => y.phase u h
  | .Z a => y.script u a

end

variable [Request] [Design] [Forecast]

structure Data (s : Stage) (k : b.Net) (m : b.Wave → K) (g : b.Wave → b.Wave → K) : Prop where
  book : b.Valid s
  net : k.Algebra s
  mass : b.Mass s m
  resolvent : k.Resolvent s m g

namespace Data

variable {s : Stage} {k : b.Net} {m : b.Wave → K} {g : b.Wave → b.Wave → K}
variable (h : Data s k m g)

include h

theorem matrix_symm (u i j) : matrix m g u i j = matrix m g u j i := by
  simp only [matrix]
  split
  · split
    · rename_i e
      subst j
      rw [h.book.bond_bond, h.mass.symm, ite_eq_left rfl]
    · rename_i ne
      exact (ite_eq_right fun e => ne (by rw [← e, h.book.bond_bond])).symm
  · exact h.resolvent.symm ..

theorem team {u i j} (ne : b.team i ≠ b.team j) : matrix m g u i j = 0 := by
  rw [matrix]
  split
  · refine ite_eq_right fun e => ne ?_
    rw [← e, Book.team, Book.team, h.book.weight_bond]
  · exact h.resolvent.team _ _ ne

theorem lifts_matrix :
    Lifts (fun z : Beat × b.Wave × b.Wave => matrix m g z.1 z.2.1 z.2.2) := by
  classical
  unfold matrix
  apply LiftsOn.if_then_else ((LiftsOn.id.fst).eq (.const _))
  · refine .if_then_else (((LiftsOn.id.snd.fst).post h.book.lifts_bond).eq (.snd (.snd .id)))
      (((LiftsOn.id.snd.fst).post h.mass.lifts).inv (fun _ _ => (h.mass.low _).ne_zero))
      (.const _)
  exact LiftsOn.id.snd.post h.resolvent.lifts

variable [GenericTheory]

omit h [Request] [Design] [Forecast] in
theorem respond_dc (m : b.Wave → K) (g : b.Wave → b.Wave → K) (z i) :
    respond m g 0 z i = (m i)⁻¹ • z (b.bond i) := by
  rw [respond, tabInt_single (b.bond i)]
  · simp [matrix]
  · intro j ne
    simp [matrix, Ne.symm ne]

theorem slack_dc (z i) : slack m g 0 z i = 0 := by
  rw [slack, respond_dc, h.book.bond_bond, h.mass.symm, smul_smul,
    mul_inv_cancel₀ (h.mass.low i).ne_zero, one_smul, sub_self]

attribute [local zmove] LiftsOn.integralZ_finite

open Classical in
theorem slack_ann (u z) : Annihilates b (slack m g u z) := by
  classical
  by_cases hu : u = 0
  · rw [hu, show slack m g 0 z = 0 from funext (h.slack_dc z)]
    exact fun _ _ => Word.dot_zero _
  let r j i := (if i = j then 1 else 0) - g j (b.bond i) * m i
  have gone (j) : Annihilates b (r j) := by
    refine fun d hc => h.net.clear_dot (f := r j) ?_ ?_ hc
    · unfold r
      refine .sub (.if_then_else (LiftsOn.id.eq (.const _)) (.const _) (.const _)) ?_
      zmove [h.resolvent.lifts, h.book.lifts_bond,h.mass.lifts]; zside
    · intro a
      change (k.basis a).dot
        ((fun i => if i = j then (1 : K) else 0) - (fun i => g j (b.bond i) * m i)) = 0
      rw [Word.dot_sub, h.resolvent.left]
      apply sub_eq_zero.mpr
      simpa [Word.vec] using (k.basis a).dot_single j (1 : K)
  have eq (i) : slack m g u z i = ∫ᶻ j, r j i • z j ∂tabZ b.Wave := by
    simp only [r, sub_smul, integralZ_sub]
    rw [slack, respond, ← integralZ_smul, tabInt_single (f := fun j =>
      (if i = j then (1:K) else 0) • z j) i (fun _ n => by simp [Ne.symm n]),
      ite_eq_left rfl,one_smul]
    congr 1
    exact integralZ_congr fun j _ => by rw [smul_smul, matrix, ite_eq_right hu,
      h.resolvent.symm, mul_comm]
  intro d hc
  calc
    _ = ∫ᶻ j, d.word.dot (fun i => r j i • z j) ∂tabZ b.Wave := by
      simp only [Word.dot_def, eq, zsmul_eq_mul, integralZ_sum, integralZ_const_mul_c]
    _ = 0 := by
      refine tabInt_zero fun j => ?_
      let l := (LinearMap.toSpanSingleton K KC (z j)).toAddMonoidHom
      rw [show (fun i => r j i • z j) = (fun i => l (r j i)) from rfl,
        ← d.word.map_dot, gone j d hc, map_zero]

theorem cut_respond {u} (hu : u ≠ 0) {z} (hz : Lifts z) (i) :
    cut k (respond m g u z) i = 0 := by
  classical
  have eq (j) : (∫ᶻ l, k.N i l * g l j ∂tabZ b.Wave) = 0 := by
    simp only [Book.Net.N, sub_mul, integralZ_sub, h.resolvent.span_eq]
    rw [tabInt_single i]
    · rw [ite_eq_left rfl, one_mul, sub_self]
    · intro l n
      rw [ite_eq_right (Ne.symm n), zero_mul]
  simp only [cut, respond, matrix, ite_eq_right hu, ← integralZ_smul, smul_smul]
  rw [integralZ_swap_finite]
  · simp only [integralZ_smul_const, eq, zero_smul, integralZ_zero]
  · zmove [h.net.lifts_N,h.resolvent.lifts,hz] <;> zside

theorem lifts_respond {u} {z} (hz : Lifts z) : Lifts (respond m g u z) := by
  unfold respond
  zmove [h.lifts_matrix,hz] <;> zside

theorem adjoint {u} {z z'} (hz : Lifts z) (hz' : Lifts z') :
    (∫ᶻ i, respond m g u z i * z' i ∂tabZ b.Wave) =
    ∫ᶻ i, z i * respond m g u z' i ∂tabZ b.Wave := by
  simp only [respond, ← integralZ_mul_const_c, ← integralZ_const_mul_c]
  rw [integralZ_swap_finite]
  · exact integralZ_congr fun i _ => integralZ_congr fun j _ => by
      rw [h.matrix_symm, KC.smul_def, KC.smul_def,mul_assoc,mul_left_comm]
  · zmove [h.lifts_matrix,hz,hz'] <;> zside

variable {y : Halves b} {w : ℝ}

omit [GenericTheory] in
theorem lifts_wanted (hy : Smooth y) :
    Lifts (Function.uncurry (wanted m y)) := by
  unfold Function.uncurry wanted
  zmove [hy.E,hy.W,h.book.lifts_bond,h.mass.lifts] <;> zside

theorem smooth (hy : Smooth y) : Smooth (solution m g y) := by
  have hr : Lifts (fun z : Beat × b.Wave => respond m g z.1 (wanted m y z.1) z.2) := by
    unfold respond
    zmove [h.lifts_matrix,h.lifts_wanted hy] <;> zside
  refine ⟨hy.W.add hr, (h.lifts_wanted hy).sub ?_, hy.L,hy.Z⟩
  exact .smul (LiftsOn.id.snd.post h.mass.lifts)
    ((LiftsOn.id.fst.pair (.post (.snd .id) h.book.lifts_bond)).post hr)

theorem valid (hy : ValidBase s w y) : ValidX s w (solution m g y) := by
  have zero (u) (e : ∀ i, y.power u i = 0) (v : ∀ i, y.vel u i = 0) :
      (∀ i, solution m g y u (.E i) = 0) ∧ (∀ i, solution m g y u (.W i) = 0) := by
    simp [solution,e,v,wanted,slack,respond,integralZ_zero]
  have bar (u i) : wanted m y (-u) i = conj (wanted m y u i) := by
    simp [wanted,hy.bar_E,hy.bar_W,KC.smul_def]
  have rb (u i) : respond m g (-u) (wanted m y (-u)) i =
      conj (respond m g u (wanted m y u) i) := by
    simp only [respond,conj_integralZ,matrix,bar,KC.smul_def, map_mul, KC.conj_ofK,
      neg_eq_zero]
  refine { h.smooth hy.toSmooth with
    high := hy.high
    bar_L := hy.bar_L
    bar_Z := hy.bar_Z
    fast_L := hy.fast_L
    fast_E := fun u i n => (zero u (fun _ => hy.fast_E _ _ n) (fun _ => hy.fast_W _ _ n)).1 i
    fast_W := fun u i n => (zero u (fun _ => hy.fast_E _ _ n) (fun _ => hy.fast_W _ _ n)).2 i
    dc := fun _ => h.slack_dc ..
    ann := fun u => h.slack_ann u _
    bar_E := fun u i => by simp [Halves.power,solution,hy.bar_W,rb]
    bar_W := fun u i => by simp [Halves.vel,solution,slack,rb,bar,KC.smul_def]
    band := ?_
  }
  · intro u c n
    by_contra bad
    have no (c) : y u c = 0 := not_not.mp fun m => bad (hy.band u c m)
    obtain ⟨e,v⟩ := zero u (fun _ => no _) (fun _ => no _)
    cases c with
    | E i => exact n (e i)
    | W i => exact n (v i)
    | L i => exact n (no _)
    | Z i => exact n (no _)

theorem right (hy : ValidY s k w y) :
    Lop m k (solution m g y) = y := by
  funext u c
  cases c with
  | E i =>
    rw [Lop, lop, solution,solution, slack,smul_add,wanted]
    change _ = y.power u i
    abel
  | W i =>
    change _ = y.vel u i
    rw [Lop, lop]
    split
    · rename_i dc; rw [dc,hy.dc]
    rename_i ne
    simp only [solution,cut,smul_add, integralZ_add]
    exact (congrArg₂ (·+·) (hy.trimmed u i)
      (h.cut_respond ne
        ((LiftsOn.pair (.const u) .id).post (h.lifts_wanted hy.toSmooth)) i)).trans (add_zero _)
  | L | Z => rfl

omit h [GenericTheory] in
theorem pole_interval (s : Stage) (w : Weight) :
    s.pole .tanPort ≤ s.pole w ∧ s.pole w ≤ s.pole .tanNode := by
  have e : (0 : ℝ) ≤ s.fy s.e' := by stamp_price s.weight_pos
  simp [Params.pole]
  split <;> simp [e]

omit [GenericTheory] in
theorem price_mass (i) :
    Price (-s.pole .tanNode - s.ny (s.v 230.47)) (m i) :=
  (h.mass.price i).mono (by stamp_calc s.weight_pos [(pole_interval s (b.weight i)).2])

omit [GenericTheory] in
theorem price_matrix (u i j) :
    Price (s.pole .tanPort - s.ny (s.v 230.475)) (matrix m g u i j) := by
  rw [matrix]
  split
  · split
    · exact (h.mass.low _).inv.mono (by stamp_calc s.weight_pos [(pole_interval s (b.weight i)).1])
    exact .zero
  exact h.resolvent.price ..

theorem price_respond {u z} (hz : Lifts z) {i} {p : ℝ}
    (ba : ∀ j, b.team i = b.team j → Price p (z j)) :
    Price (p + s.pole .tanPort - s.ny (s.v 230.4751)) (respond m g u z i) := by
  refine (price_tabInt (q := (s.pole .tanPort - s.ny (s.v 230.475)) + p)
    h.book.wave_card ?_ ?_).mono ?_
  · zmove [h.lifts_matrix,hz]; zside
  · intro j
    by_cases e : b.team i = b.team j
    · exact (h.price_matrix ..).smul (ba j e)
    rw [h.team e, zero_smul]
    exact .zero
  · stamp_price s.weight_pos

omit [GenericTheory] in
theorem price_wanted {p : ℝ} (py : BallY s p y) (u i) :
    Price (p - s.reward (b.side i) - s.ny (s.v 230.47)) (wanted m y u i) :=
  ((py u (.E i)).mono (by dsimp only [yCost]; stamp_price s.weight_pos)).sub
    (((h.price_mass i).smul (py u (.W (b.bond i)))).mono (by
      dsimp only [yCost, Book.side]; rw [h.book.weight_bond]
      stamp_price s.weight_pos))

theorem price {p} (hy : Smooth y) (py : BallY s p y) :
    BallX s (p - s.ny (s.v 230.476)) (solution m g y) := by
  intro u c
  have le := (pole_interval s .tanPort).2
  have ba (i) := h.price_respond (i := i) (u := u)
    ((LiftsOn.pair (.const u) .id).post (h.lifts_wanted hy))
    (p := p - s.reward (b.side i) - s.ny (s.v 230.47))
    (fun j e => by
      rw [show b.side i = b.side j from congrArg Team.side e]
      exact h.price_wanted py u j)
  cases c <;> dsimp only [solution,xCost]
  case E i =>
    exact ((py u (.W i)).mono (by dsimp only [yCost]; stamp_calc s.weight_pos [le])).add
      ((ba i).mono (by stamp_price s.weight_pos))
  case W i =>
    exact ((h.price_wanted py u i).mono (by stamp_calc s.weight_pos [le])).sub
      (((h.price_mass i).smul (ba (b.bond i))).mono (by
        dsimp only [Book.side]; rw [h.book.weight_bond]; stamp_price s.weight_pos))
  case L i =>
    exact (py u (.L i)).mono (by dsimp only [yCost]; stamp_price s.weight_pos)
  case Z i =>
    exact (py u (.Z i)).mono (by dsimp only [yCost]; stamp_price s.weight_pos)

end Data
end Inverse
end

/-!
## Listening after linear correction

Suppose the current readings are small but a costly row vector `P`
is about to be added. We solve for `x` to compensate the sum.
How will this change the readings on a test?

By transposing through the right inverse, one need only listen
to `P`. Here `P` may have large even and phase rows, while its Ward
rows are still small.
-/

section
namespace Inverse

open ZoomCalc Pod
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] {b : Book}

def listen (T : b.Wave → KC) (τ : b.Lock → KC) (ξ : Slice b) : KC :=
  (∫ᶻ i, ξ (.E i) * T i ∂tabZ b.Wave) +
  ∫ᶻ h, ξ (.L h) * τ h ∂tabZ b.Lock

variable [Request] [Design] [Forecast]

structure Mic (s : Stage) (T : b.Wave → KC) (τ : b.Lock → KC) : Prop where
  lifts_T : Lifts T
  lifts_τ : Lifts τ
  price_T (i) :
    Price (s.reward (b.side i) - s.pole .tanPort - s.ny (s.v 230.475)) (T i)
  price_τ : Price (-s.ny (s.v 230.475)) τ

/-- The adjoint formula's requested accuracy. -/
abbrev fee (s : Stage) := s.ny (s.v 230.480)

namespace Data

variable [GenericTheory] {s : Stage} {k : b.Net} {m : b.Wave → K} {g : b.Wave → b.Wave → K}
variable (h : Data s k m g)

include h

variable {T : b.Wave → KC} {τ : b.Lock → KC}

theorem mic_respond (ht : Mic s T τ) (u i) :
    Price (s.reward (b.side i) - s.ny (s.v 230.476)) (respond m g u T i) :=
  (h.price_respond (p := s.reward (b.side i) - s.pole .tanPort - s.ny (s.v 230.475))
    ht.lifts_T (fun j e => by
      rw [show b.side i = b.side j from congrArg Team.side e]
      exact ht.price_T j)).mono (by stamp_price s.weight_pos)

variable {y P : Halves b} {p : ℝ}

theorem listen_price
    (hy : Smooth y) (hP : Smooth P) (u)
    (total : BallY s p (y + P))
    (small : ∀ i, Price (p + yCost s (.W i)) (P.vel u i))
    (ht : Mic s T τ) :
    Price (p - fee s)
      (listen T τ (solution m g y u) + listen (respond m g u T) τ (P u)) := by
  have vel i : Price (p + (-s.reward (b.side i) + s.pole .tanNode)) (y.vel u i) := by
    simpa [yCost, Halves.vel] using (total u (.W i)).sub (small i)
  -- Combine Ward cost with the tested correction.
  simp only [listen,solution, add_mul, integralZ_add]
  rw [h.adjoint (z := wanted m y u) ((LiftsOn.pair (.const u) .id).post (h.lifts_wanted hy)) ht.lifts_T]
  -- now (V+E+L) + E'+L'
  rw [add_add_add_comm (_+_), add_assoc (∫ᶻ x, y.vel u x * T x ∂tabZ b.Wave)]
  refine Price.add (.add ?_ ?_) ?_
  · refine (price_tabInt (q := p - s.ny (s.v 230.477)) h.book.wave_card
      (((LiftsOn.pair (.const u) .id).post hy.W).mul ht.lifts_T)
      (fun i => ((vel i).mul (ht.price_T i)).mono (by
        stamp_calc s.weight_pos [(pole_interval s .tanPort).2]))).mono ?_
    stamp_price s.weight_pos
  · simp only [← integralZ_add, ← add_mul]
    have f : Lifts (fun i => wanted m y u i + P u (.E i)) :=
      (LiftsOn.pair (.const u) .id).post ((h.lifts_wanted hy).add hP.E)
    refine (price_tabInt (q := p - s.ny (s.v 230.477)) h.book.wave_card
      (f.mul (h.lifts_respond ht.lifts_T)) ?_).mono (by stamp_price s.weight_pos)
    intro i
    rw [wanted, sub_add_eq_add_sub]
    have a : Price (p - s.reward (b.side i) - s.ny (s.v 230.47))
        (y.power u i + P u (.E i) - m i • y.vel u (b.bond i)) :=
      ((total u (.E i)).mono (by dsimp only [yCost]; stamp_price s.weight_pos)).sub
        (((h.price_mass i).smul (vel _)).mono (by
          dsimp only [Book.side]; rw [h.book.weight_bond]; stamp_price s.weight_pos))
    exact (a.mul (h.mic_respond ht u i)).mono (by stamp_price s.weight_pos)
  · simp only [← integralZ_add, ← add_mul]
    exact (price_tabInt (q := p+0 + -s.ny (s.v 230.475)) h.book.lock_card
      (((LiftsOn.pair (.const u) .id).post (hy.L.add hP.L)).mul ht.lifts_τ)
      (fun i => (total u (.L i)).mul (ht.price_τ i))).mono (by stamp_price s.weight_pos)

theorem correct {w R j} (hy : ValidY s k w R)
    (by' : BallY s (s.digit j + s.ny (s.v 230.482)) R)
    (hP : ValidY s k w P)
    (bp : BallY s (s.digit j - s.ny (s.v 230.47)) P)
    (small : ∀ u i, Price ((s.digit j + s.ny (s.v 230.482)) + yCost s (.W i)) (P.vel u i)) :
    ∃ x, ValidX s w x ∧ BallX s (s.digit j - s.ny (s.v 230.4801)) x ∧
      R + Lop m k x + P = 0 ∧
      ∀ {T τ}, Mic s T τ → ∀ u, Price (s.digit j + s.ny (s.v 230.481))
        (listen T τ (x u) + listen (respond m g u T) τ (P u)) := by
  let y := -(R + P)
  have hy' : ValidY s k w y := (hy.add hP).neg
  have total : BallY s (s.digit j + s.ny (s.v 230.482)) (y + P) := by
    rw [show y + P = -R by simp [y]]
    exact fun u c => (by' u c).neg
  have ball : BallY s (s.digit j - s.ny (s.v 230.47)) y :=
    fun u c => (((by' u c).mono (by stamp_price s.weight_pos)).add (bp u c)).neg
  refine ⟨solution m g y, h.valid hy'.toValidBase,
    fun u c => (h.price hy'.toSmooth ball u c).mono (by stamp_price s.weight_pos), ?_, ?_⟩
  · rw [h.right hy']
    dsimp [y]
    abel
  · exact fun ht u =>
      (h.listen_price hy'.toSmooth hP.toSmooth u total (small u) ht).mono (by stamp_price s.weight_pos)

end Data
end Inverse
end

/-!
## The levy on payments

When the leading linear solve makes a power or a phase
correction, the associated tested change can be computed as
a levy on the original expenditures. Here we set up this
linear bill and its evaluation on a probe.
-/

section

open ZoomCalc Pod Soft
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] {b : Book}

namespace Levy

variable (k : b.Net) (W : b.Wave → KC) (C : b.Lock → KC) (p : Atom b → KC)

def even (i : b.Wave) : KC :=
  p (1,i) + p (-1,i)

def odd (i : b.Wave) : KC :=
  p (1,i) - p (-1,i)

def dual (h : b.Lock) : KC :=
  ∫ᶻ i, k.dual (.inl h) i • odd p i ∂tabZ b.Wave

def bill : KC :=
  (∫ᶻ i, even p i * W i ∂tabZ b.Wave) / 2 +
  (∫ᶻ h, dual k p h * C h ∂tabZ b.Lock)

theorem zero : bill k W C 0 = 0 := by
  simp [bill,dual,even,odd,integralZ_zero]

variable {k W C}
section
variable {X R : Type} [Reps X R] {f : X → Atom b → KC}
variable (lk : Lifts (Function.uncurry k.dual)) (lw : Lifts W) (lc : Lifts C)
variable (lf : Lifts (Function.uncurry f))
include lf

theorem lifts_even :
    Lifts (fun q : X × b.Wave => even (f q.1) q.2) := by
  unfold even; zmove [lf] <;> zside

theorem lifts_odd :
    Lifts (fun q : X × b.Wave => odd (f q.1) q.2) := by
  unfold odd; zmove [lf] <;> zside

variable [GenericTheory]
include lk

theorem lifts_dual :
    Lifts (fun q : X × b.Lock => dual k (f q.1) q.2) := by
  apply LiftsOn.tabInt
  unfold odd
  zmove [lf, lk]
  · exact .inl LiftsOn.id.fst.snd
  all_goals zside

include lw lc

theorem lifts :
    Lifts (fun x => bill k W C (f x)) := by
  simp only [bill, div_eq_mul_inv]
  exact (LiftsOn.mul ((lifts_even lf).mul (LiftsOn.id.snd.post lw)).tabInt (.const _)).add
    ((lifts_dual lk lf).mul (LiftsOn.id.snd.post lc)).tabInt

theorem integrate [Tabular X] :
    bill k W C (fun a => ∫ᶻ x, f x a ∂tabZ X) =
      ∫ᶻ x, bill k W C (f x) ∂tabZ X := by
  have d (h) : dual k (fun a => ∫ᶻ x, f x a ∂tabZ X) h =
      ∫ᶻ x, dual k (f x) h ∂tabZ X := by
    simp only [dual,odd, ← integralZ_sub, ← integralZ_smul]
    symm
    exact integralZ_swap_finite (((LiftsOn.pair (.const _) .id).post lk |>.comp
      LiftsOn.id.snd (fun _ _ => Set.mem_univ _)).smul ((lifts_odd lf).restrict _))
  simp only [bill,d,even,← integralZ_add]
  rw [integralZ_add]
  simp only [div_eq_mul_inv]
  congr 1
  · rw [integralZ_mul_const_c (tabZ X)]
    congr 1
    simp only [← integralZ_mul_const_c]
    symm
    exact integralZ_swap_finite (((lifts_even lf).mul (LiftsOn.id.snd.post lw)).restrict _)
  · simp only [← integralZ_mul_const_c]
    symm
    exact integralZ_swap_finite (((lifts_dual lk lf).mul (LiftsOn.id.snd.post lc)).restrict _)

end

variable [GenericTheory]

omit [GenericTheory] in
theorem flip {p p' : Atom b → KC}
    (hw : ∀ i, conj (W i) = W i) (hc : ∀ h, conj (C h) = -C h)
    (hp : ∀ a, p' a = conj (p (-a.1,a.2))) :
    bill k W C p' = conj (bill k W C p) := by
  have e i : conj (even p i) = even p' i := by simp [even, hp, add_comm]
  have d h : conj (dual k p h) = -dual k p' h := by
    simp [dual, odd, conj_integralZ, hp, KC.smul_def, ← integralZ_neg,
      ← mul_neg]
  simp [bill, conj_integralZ, e, d, hw, hc, map_ofNat]

variable (k W C)

open Classical in
theorem on_probe (o : b.Probe) (ho : ∀ i, |b.probe o i| ≤ 1) {p : Atom b → KC}
    {z : KC} (hp : ∀ a, p a = if a ∈ (b.probe o).ink then z else 0) :
    bill k W C p = z *
      ((∑ i ∈ (b.probe o).support, W i) / 2 +
        ∫ᶻ h, k.link o h • C h ∂tabZ b.Lock) := by
  have e (i) : even p i = (if i ∈ (b.probe o).support then z else 0) ∧
      odd p i = (b.probe o).vec i • z := by
    simp [even,odd,hp,Word.mem_ink, Word.vec]
    rcases show b.probe o i = 0 ∨ b.probe o i = 1 ∨ b.probe o i = -1 by
      have := (abs_le.mp (ho i)); omega with g|g|g <;> simp [g]
  have d h : dual k p h = k.link o h • z := by
    have link := (tabInt_word (b.probe o) (k.dual (.inl h))).symm
    change k.link o h = ∫ᶻ i, (b.probe o).vec i * _ ∂tabZ b.Wave at link
    rw [link, ← integralZ_smul_const]
    exact integralZ_congr fun i _ => by rw [(e i).2, smul_smul, mul_comm]
  rw [bill, mul_add]
  congr 1
  · rw [tabInt_finset (b.probe o).support]
    · rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [(e i).1, ite_eq_left hi]
    · intro i hi; rw [(e i).1, ite_eq_right hi, zero_mul]
  · rw [← integralZ_const_mul_c]
    exact integralZ_congr fun h _ => by rw [d,KC.smul_def, KC.smul_def]; ring

end Levy
end

/-!
## Power part of the echo

Through the linear correction step, one power payment resonates
against a test via the adjoint resolvent. On the letters in a probe
we compute this response accurately. We compare:

* the adjoint response to even payments associated to unit charge;
* the nominal **power correction** in the Tanner detector measurement.

Besides the use of nominal versus actual powers, the measurement
takes a leading-term formula (using an auxiliary dummy).
-/

section
open ZoomCalc Soft Inverse
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Wage facts -/

namespace Polar

variable {a : Album} {s : Stage} {A : a.Wave → K} (ha : a.Valid s)
variable (h : Polar a s A)

/-- Nominal powers. -/
theorem nominal (ha : a.Valid s) : Polar a s a.amp := by
  have one (i) := div_self (ha.amp_pos i).ne'
  exact ⟨ha.lifts_amp, fun i => by rw [one]; exact .one,
    fun i _ => by rw [one, sub_self]; exact .zero⟩

include h ha

omit ha in
theorem ne (i) : A i ≠ 0 := fun hn =>
  (h.price i).ne_zero (by rw [hn,zero_div])

omit h in
theorem eq (i) : A i = A i / a.amp i * a.amp i :=
  (div_mul_cancel₀ _ (ha.amp_pos i).ne').symm

theorem port_low (i) (hi : a.weight i = .tanPort) :
    Low (2 * s.tCost + s.ny (s.v 230.1)) (A i ^ 2) := by
  rw [eq (A := A) ha i]
  exact (((h.price i).low.mul (ha.port_low i hi)).pow 2).mono (by stamp_price s.weight_pos)

theorem power (i) :
    Price (s.reward (a.side i) + s.pole (a.weight i) - s.pole .tanPort -
      s.ny (s.v 230.31)) (A i ^ 2) := by
  have nom : Price (s.amplitude (a.weight i) - s.ny 10) (a.amp i) := by
    by_cases hi : a.weight i = .tanPort
    · rw [hi]; exact ha.port_price i hi
    exact (ha.amp_price i hi).price.mono (by stamp_price s.weight_pos)
  rw [eq (A := A) ha i]
  refine (((h.price i).price.mul nom).pow 2).mono ?_
  unfold Book.side
  cases a.weight i <;>
    simp [Params.pole, Params.amplitude, Params.reward, Weight.side, Team.side, Weight.team] <;>
    stamp_price s.weight_pos

omit ha in
theorem ratio_power (i) (hi : a.team i = .tanner) :
    Price (0.09 * s.pole .tanPort) ((A i / a.amp i)^2 - 1) := by
  rw [show ∀ x : K, x^2 - 1 = (x-1)*(x+1) by intro x; ring]
  simpa only [add_zero] using
    (h.tanner i hi).mul ((h.price i).price.add .one)

end Polar

/-! ## Echo setup -/

section

variable (S : Seats) (s : Stage) (G : Rest) (k : S.Net)
variable (g : S.Wave → S.Wave → K)

/-- Adjoint response per leg: even payments. -/
def ringing (A : S.Wave → K) (u : Beat) (v : Ribbon) (i : S.Wave) : KC :=
  (A i ^ 2)⁻¹ • respond (S.swapRate s G) g u (tonePower S s G A v) i

/-- Leading resonant coefficient for a leg in a slow probe. -/
def peak (p : S.Probe) (i j : S.Wave) : K :=
  (S.probe p).vec i * (k.dummy p).vec j / k.cross (S.swapRate s G) p

def leading (p : S.Probe) (i j : S.Wave) : K :=
  if S.tone p = 0 then matrix (S.swapRate s G) g 0 i j
  else peak S s G k p i j

/-- Nominal comparison: nominal powers, leading resonant coefficient. -/
def nominalLeg (p : S.Probe) (v : Ribbon) (i : S.Wave) : KC :=
  (S.power i)⁻¹ •
    ∫ᶻ j, leading S s G k g p i j • tonePower S s G S.amp v j ∂tabZ S.Wave

end

variable [Det.Temper] [Casting]

structure Venue (S : Seats) (s : Stage) (G : Rest) (k : S.Net)
    (g : S.Wave → S.Wave → K) : Prop
    extends Data s k (S.swapRate s G) g where
  stage : s.Valid
  calm : Calm s G
  chair : S.Chair s k
  ready : S.Ready s G .tanner
  stock : S.Stock s G .tanner
  benefits : S.Benefits s G .tanner
  valid : k.Valid s

namespace Venue

variable {S : Seats} {s : Stage} {G : Rest} {k : S.Net} {g : S.Wave → S.Wave → K}
variable (h : Venue S s G k g)
include h

variable {A : S.Wave → K} (ha : Polar S.toAlbum s A)
variable {v : Ribbon} (hv : Det.Eligible s 0 v) (sz : Det.Sized s G 0 v)

theorem fees : S.Fees s G := h.benefits.fees rfl

theorem nominal : Polar S.toAlbum s S.amp :=
  .nominal h.stock.valid

include ha hv in
theorem lifts_tonePower : Lifts (tonePower S s G A v) := by
  unfold tonePower
  zmove [h.stock.lifts_response v hv, h.mass.lifts, ha.lifts, h.book.lifts_bond,
    h.benefits.lifts_reaction v hv]; zside

include ha hv sz in
theorem price_swap_power (i) :
    Price (s.reward (S.side i) - s.pole .tanPort - s.ny (s.v 230.475))
      ((S.swapRate s G i * A (S.bond i)^2) • S.reaction s G v i) :=
  (((h.mass.price i).mul (ha.power h.stock.valid _)).smul
    (h.benefits.price_reaction _ hv sz i)).mono (by
      dsimp only [Book.side]; rw [h.book.weight_bond]; stamp_price s.weight_pos)

include ha hv sz in
theorem price_tonePower (i) :
    Price (s.reward (S.side i) - s.pole .tanPort - s.ny (s.v 230.475))
      (tonePower S s G A v i) :=
  ((h.benefits.price_response _ hv sz i).mono (by
    dsimp only [Params.reward]
    split <;> stamp_price s.weight_pos)).add (h.price_swap_power ha hv sz i)

include ha hv sz in
theorem tonePower_diff (i) (ti : S.team i = .tanner) :
    Price (2 * s.tCost - s.pole .tanPort + s.ny (s.v 230.52))
      (tonePower S s G A v i - tonePower S s G S.amp v i) := by
  rw [tonePower,tonePower,add_sub_add_left_eq_sub]
  let d := (A (S.bond i) / S.amp (S.bond i))^2 - 1
  have pd : Price (0.09 * s.pole .tanPort) d :=
    ha.ratio_power _ (by rw [Book.team,h.book.weight_bond]; exact ti)
  have gross := pd.smul (h.price_swap_power h.nominal hv sz i)
  rw [smul_smul, show d * _ =
      S.swapRate s G i * A (S.bond i)^2 - S.swapRate s G i * S.amp (S.bond i)^2 from ?_,
      sub_smul] at gross
  · exact gross.mono (by
      rw [show S.side i = 1 from congrArg Team.side ti]
      simp only [Params.reward,Params.pole]; simp
      stamp_price s.weight_pos)
  · simp only [d, sub_mul, one_mul]
    rw [mul_left_comm, ← mul_pow, div_mul_cancel₀ _ (h.stock.valid.amp_pos _).ne']

variable [GenericTheory]

include ha hv sz in
theorem price_ringing (i) (hi : S.weight i = .tanPort) (u) :
    Price (-s.ny (s.v 230.477)) (ringing S s G g A u v i) := by
  have mic : Mic s (tonePower S s G A v) 0 :=
    ⟨h.lifts_tonePower ha hv,.const _,h.price_tonePower ha hv sz,.zero⟩
  exact ((ha.port_low h.stock.valid i hi).inv.smul (h.mic_respond mic u i)).mono (by
    rw [Book.side,hi]
    change _ ≤ _ + (2 * s.tCost - _)
    stamp_price s.weight_pos)

include ha hv sz in
theorem ringing_diff (i) (hi : S.weight i = .tanPort) (u) :
    Price (s.ny (s.v 230.51))
      (ringing S s G g A u v i - ringing S s G g S.amp u v i) := by
  have ti : S.team i = .tanner := by rw [Book.team,hi]; rfl
  have e := h.price_respond (i := i) (u := u)
    ((h.lifts_tonePower ha hv).sub (h.lifts_tonePower h.nominal hv))
    (fun j e => h.tonePower_diff ha hv sz j (e.symm.trans ti))
  simp only [respond, smul_sub, integralZ_sub] at e
  have e₁ := (h.nominal.port_low h.stock.valid i hi).inv.smul e
  have e₂ := (ha.ratio_power i ti).smul (h.price_ringing ha hv sz i hi u)
  rw [sub_smul,one_smul,ringing,smul_smul,div_pow,mul_comm (_/_),← mul_div_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (ha.ne _)),one_div] at e₂
  rw [smul_sub] at e₁
  rw [← sub_add_sub_cancel _ ((S.amp i ^ 2)⁻¹ •
    respond (S.swapRate s G) g u (tonePower S s G A v) i)]
  have f := e₂.neg
  rw [neg_sub] at f
  exact (f.mono (by simp [Params.pole]; stamp_price s.weight_pos)).add
    (e₁.mono (by stamp_price s.weight_pos))

include hv sz in
theorem leading_diff (p : S.Probe) (i) (hi : i ∈ (S.probe p).support) :
    Price (s.ny (s.v 230.51))
      (ringing S s G g S.amp (S.tone p) v i - nominalLeg S s G k g p v i) := by
  have wi := h.book.probe_support p i hi
  have ti : S.team i = .tanner := by rw [Book.team,wi]; rfl
  by_cases hu : S.tone p = 0
  · simp [ringing,respond,nominalLeg,Album.power,leading,hu]
  simp only [ringing,respond,nominalLeg,Album.power,leading,matrix,
    ite_eq_right hu, ← smul_sub, ← integralZ_sub, ← sub_smul]
  have dl : Lifts (fun j => g i j - peak S s G k p i j) := by
    have l : Lifts ((k.dummy p).vec) :=
      ((LiftsOn.const (k.dummy p)).word_apply .id).standard _
    simp only [peak,div_eq_mul_inv]
    exact (((LiftsOn.const i).pair .id).post h.resolvent.lifts).sub
      ((LiftsOn.mul (.const _) l).mul (.const _))
  refine ((h.nominal.port_low h.stock.valid i wi).inv.smul
    (price_tabInt (q := 2 * s.tCost + s.ny (s.v 230.52))
      h.book.wave_card (dl.smul (h.lifts_tonePower h.nominal hv)) ?_)).mono
    (by stamp_price s.weight_pos)
  intro j
  by_cases tj : S.team j = .tanner
  · exact ((h.resolvent.echo p i j hi).smul (h.price_tonePower h.nominal hv sz j)).mono (by
      rw [show S.side j = 1 from congrArg Team.side tj]
      simp [Params.reward,Params.pole]
      stamp_price s.weight_pos)
  · have nj : j ∉ (k.dummy p).support :=
      fun e => tj (by rw [Book.team,h.valid.team_dummy _ _ e]; rfl)
    simp [h.resolvent.team i j (fun e => tj (e.symm.trans ti)),
      peak, Word.vec, Finsupp.notMem_support_iff.mp nj]

theorem nominal_dc (p) (dc : S.tone p = 0) (i) :
    nominalLeg S s G k g p v i =
      Det.Tanner.perLeg S.toAlbum (S.swapRate s G) (S.reaction s G v)
        (S.response s G v) i := by
  have atZero : leading S s G k g p i = matrix (S.swapRate s G) g 0 i :=
    funext fun _ => ite_eq_left dc
  rw [nominalLeg,atZero]
  rw [← respond,Data.respond_dc]
  have nz : S.swapRate s G i * S.power i ≠ 0 :=
    mul_ne_zero (h.mass.low i).ne_zero (pow_ne_zero _ (h.stock.valid.amp_pos i).ne')
  rw [tonePower, h.book.bond_bond, h.benefits.bond_reaction,h.mass.symm,
    smul_smul, ← mul_inv_rev, smul_add, smul_smul,
    show S.amp i ^ 2 = S.power i from rfl, inv_mul_cancel₀ nz, one_smul,add_comm]
  rfl

omit h [Casting] [Det.Temper] in
theorem nominal_slow (p) (slow : S.tone p ≠ 0) (i) :
    nominalLeg S s G k g p v i =
      ((S.probe p).vec i * (S.power i)⁻¹ / k.cross (S.swapRate s G) p) •
        (k.dummy p).dot (tonePower S s G S.amp v) := by
  have eq := (tabInt_word (k.dummy p) (tonePower S s G S.amp v)).symm
  change (k.dummy p).dot _ = ∫ᶻ j, (k.dummy p).vec j • _ ∂tabZ S.Wave at eq
  rw [nominalLeg, eq, ← integralZ_smul, ← integralZ_smul]
  apply integralZ_congr
  intro j _
  dsimp only
  rw [leading, ite_eq_right slow, peak, smul_smul,smul_smul]
  congr 1
  ring

theorem nominal_power (p) (M : Det.Input S.toBook)
    (notes : M.n = S.heard s G) :
    (∑ i ∈ (S.probe p).support, nominalLeg S s G k g p v i) / 2 =
      Det.Tanner.power S.toAlbum k s G M p v := by
  rw [Det.Tanner.power,notes]
  split
  · rename_i dc
    simp only [h.nominal_dc p dc]
    rfl
  · rename_i sl
    change _ = ((S.probe p).dot (fun i => (S.power i)⁻¹) /
      (2 * k.cross (S.swapRate s G) p)) • (k.dummy p).dot (tonePower S s G S.amp v)
    simp only [nominal_slow p sl, ← Finset.sum_smul,← Finset.sum_div]
    have eq := (S.probe p).dot_def (fun i => (S.power i)⁻¹)
    simp only [zsmul_eq_mul] at eq
    unfold Word.vec
    rw [← eq]
    simp only [KC.smul_def, KC.ofK_div, KC.ofK_mul, KC.ofK_ofNat]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

include ha hv sz in
/-- Accuracy of the power measurement, including baseline replacement. -/
theorem echo_power (p) (M : Det.Input S.toBook) (notes : M.n = S.heard s G) :
    Price (s.ny (s.v 230.51)) (
      (∑ i ∈ (S.probe p).support, ringing S s G g A (S.tone p) v i) / 2 -
      Det.Tanner.power S.toAlbum k s G M p v) := by
  rw [← h.nominal_power p M notes, ← sub_div,← Finset.sum_sub_distrib]
  have half {p : ℝ} {z : KC} (hz : Price p z) : Price p (z / 2) := by
    have low : Low 0 (2 : KC) := by dprice []
    simpa only [sub_zero] using hz.div low
  apply half
  exact Price.sum fun i hi =>
    (h.ringing_diff ha hv sz i (h.book.probe_support p i hi) _).sub_trans
      (h.leading_diff hv sz p i hi)

end Venue
end

/-!
## Pitch of a lock

To accompany the power part of the echo: phase measurements.
Here we relate the lock calibration to the tested phase reading;
the latter thus gives a good microphone for the linear correction.
-/

open ZoomCalc Soft Pod Inverse
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

def pitch (S : Seats) (s : Stage) (G : Rest) (v : Ribbon) (h : S.Lock) : KC :=
  (S.instrument s G).t h (Det.dimmer v) / (S.instrument s G).j h

variable {s : Stage} {v : Ribbon}

theorem rev_eligible (hv : Det.Eligible s 0 v) : Det.Eligible s 0 (revR v) :=
  ⟨hv.tick, hv.pure, hv.pad.revR, by rw [keep_revR,hv.free]⟩

namespace Venue

variable [Det.Temper] [Casting]
variable {S : Seats} {G : Rest} {k : S.Net} {g : S.Wave → S.Wave → K} (h : Venue S s G k g)
variable {A : S.Wave → K} (ha : Polar S.toAlbum s A)
variable (hv : Det.Eligible s 0 v) (sz : Det.Sized s G 0 v)

include h hv

include sz in
theorem price_pitch (l) : Price (-s.ny (s.v 230.461)) (pitch S s G v l) :=
  h.fees.dim l v hv sz

theorem lifts_toneLock : Lifts (toneLock S s G v) :=
  ((h.benefits.renders.lifts_t _ hv).sub (h.benefits.renders.lifts_t _ (rev_eligible hv))).div
    h.benefits.renders.lifts_j (fun l _ => (h.fees.charge l).2.ne_zero)

variable [BookTheory]

omit hv in
theorem short (l) : (S.lock l).ink.card ≤ s.shelves :=
  (h.book.decoding.lock_len l).2.trans (by eprice [])

variable [RoundKit] [GenericTheory] [ColdTheory] [Test] [ModeTheory]

theorem pitch_eq (l) : pitch S s G v l = toneLock S s G v l / 2 := by
  let m := (S.lock l).ink
  let π := S.booth s G
  have pad := (h.benefits.booth_valid.splash_pad (h.short l)).padded
  have tv := Prim.testIn hv
  have tr := Prim.testIn (rev_eligible hv)
  have sub := tv.sub tr
  have rules := Book.rules h.stage h.book
  have zz : π.tested m (v - revR v) = π.tested m v - π.tested m (revR v) := by
    rw [eq_sub_iff_add_eq]
    simp only [Prism.Valid.tested_eq]
    rw [show π.G = G from rfl, ← rules.tested_add_right h.calm _ pad sub.pad.padded tr.pad.padded
      (fun _ => sub) (fun _ => tr), sub_add_cancel]
  have lin : π.tested m (Det.dimmer v) = (1/2 : KC) * π.tested m (v - revR v) := by
    simp only [Prism.Valid.tested_eq]
    exact rules.tested_smul_right h.calm _ pad sub.pad.padded (fun _ => sub) _
  change π.tested m (Det.dimmer v) / _ =
    (π.tested m v - π.tested m (revR v)) / _ / 2
  rw [lin,zz]
  ring

theorem lifts_pitch : Lifts (pitch S s G v) := by
  rw [funext (h.pitch_eq hv)]
  simp only [div_eq_mul_inv]
  exact (h.lifts_toneLock hv).mul (.const _)

theorem imag (rv : conjR v = v) (l) :
    conj (pitch S s G v l) = - pitch S s G v l := by
  rw [h.pitch_eq hv l, toneLock]
  let π := S.booth s G
  have pm := h.benefits.booth_valid
  let m := (S.lock l).ink
  have test₁ := Prim.testIn hv
  have test₂ := Prim.testIn (rev_eligible hv)
  have flip := pm.tested_flip (h.short l) test₂.pad.padded (fun _ => test₂)
  rw [conjR_revR,rv,pm.tested_rev (h.short l) test₁.pad.padded (fun _ => test₁)] at flip
  change conj ((π.tested m v - π.tested m (revR v)) / π.action m / 2) = _
  change π.tested m v = conj (π.tested m (revR v)) at flip
  change _ = -((π.tested m v - π.tested m (revR v)) / π.action m / 2)
  rw [flip,map_div₀,map_ofNat,map_div₀,map_sub,starRingEnd_self_apply,
    pm.action_conj (h.short l),← neg_div,← neg_div,neg_sub]

include ha sz in
theorem mic : Mic s (tonePower S s G A v) (toneLock S s G v) := by
  refine ⟨h.lifts_tonePower ha hv,h.lifts_toneLock hv,h.price_tonePower ha hv sz,?_⟩
  intro l
  have e : toneLock S s G v l = pitch S s G v l * 2 := by rw [h.pitch_eq hv]; ring
  rw [e]
  exact ((h.price_pitch hv sz l).mul (show Price 0 (2 : KC) by dprice [])).mono
    (by stamp_price s.weight_pos)

omit [BookTheory] [ColdTheory] [RoundKit] [Test] [ModeTheory] in
include ha in
theorem lifts_ringing (u) : Lifts (ringing S s G g A u v) :=
  ((ha.lifts.pow 2).inv (fun _ _ => pow_ne_zero _ (ha.ne _))).smul
    (h.lifts_respond (h.lifts_tonePower ha hv))

omit [BookTheory] [ColdTheory] [RoundKit] [Test] [ModeTheory] [GenericTheory] in
theorem real (A) (rv : conjR v = v) (u i) :
    conj (ringing S s G g A u v i) = ringing S s G g A u v i := by
  simp [ringing,respond,tonePower,conj_integralZ,KC.smul_def,
    h.benefits.conj_response _ _ hv rv,h.benefits.conj_reaction _ _ hv rv]

theorem levy (A) (P : Bill S.toBook) (u) :
    Inverse.listen (respond (S.swapRate s G) g u (tonePower S s G A v)) (toneLock S s G v)
      (rows s k A P u) =
    Levy.bill k (ringing S s G g A u v) (pitch S s G v) (P.pay u) := by
  simp only [Inverse.listen, Levy.bill, rows,row]
  congr 1
  · conv_rhs => rw [div_eq_mul_inv, ← integralZ_mul_const_c]
    refine integralZ_congr fun i _ => ?_
    rw [ringing,KC.smul_def,KC.ofK_inv,KC.ofK_pow,Levy.even]
    simp only [Bill.pay, div_eq_mul_inv,mul_inv_rev]
    ring
  · refine integralZ_congr fun l _ => ?_
    rw [h.pitch_eq hv, Levy.dual]
    simp only [← integralZ_mul_const_c]
    exact integralZ_congr fun i _ => by simp only [Levy.odd,Bill.pay,KC.smul_def]; ring

end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune
