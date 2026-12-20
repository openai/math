module
public import OAI.NumberTheory.BSD.C05.Var.Call.Interval
public import OAI.NumberTheory.BSD.C05.Grid.Select.ShiftLaw

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open Paints Variation Filter
open scoped Matrix Topology

variable {P : Paint}

structure Shadow (C : Canvas P) (block : Bool → P.I) (ι : Type) where
  unit : ∑ i, C.w i = 1
  Z (b : Bool) : Matrix (P.axis (block b)) ι ℝ
  k : ℕ
  chain : Fin (k+1) → C.Cut
  mono : Monotone chain
  first : chain 0 = ⊥
  last : chain (Fin.last k) = ⊤
  mass_pos (i : Fin k) : 0 < C.r 0 (chain i.succ) - C.r 0 (chain i.castSucc)
  tag : Fin k → Bool → Herm ι ℝ

variable {ι : Type}

namespace Shadow

variable {C : Canvas P} {block : Bool → P.I} (S : Shadow C block ι)

def lo (i : Fin S.k) : C.Cut := S.chain i.castSucc
def hi (i : Fin S.k) : C.Cut := S.chain i.succ
theorem le (i) : S.lo i ≤ S.hi i := Fin.monotone_iff_le_succ.mp S.mono i

def mass (i : Fin S.k) : ℝ := C.r 0 (S.hi i) - C.r 0 (S.lo i)

theorem pos (i) : 0 < S.mass i := S.mass_pos i

theorem sum_mass : ∑ i, S.mass i = 1 := by
  have h := (Fin.sum_univ_succ (fun i => C.r 0 (S.chain i))).symm.trans
    (Fin.sum_univ_castSucc _)
  rw [S.first, S.last, C.r_bot C.zero_mem, C.r_top C.zero_mem] at h
  simp only [factor_zero, mul_one, S.unit, zero_add] at h
  unfold mass hi lo
  rw [Finset.sum_sub_distrib, h]
  ring

def laneTag (i : C.Lane) (b : Bool) : Herm ι ℝ :=
  (C.g i (block b)).push (S.Z b)ᵀ

def lanes : FinProb where
  Ω := C.Lane
  mass := C.w
  pos := C.w_pos
  unit := S.unit

def steps : FinProb where
  Ω := Fin S.k
  mass := S.mass
  pos := S.pos
  unit := S.sum_mass

def samples : Bool → FinProb
  | false => S.lanes
  | true => S.steps

def stage : ShiftStage ι where
  P := S.samples
  g
    | false => S.laneTag
    | true => S.tag

theorem diff_eq (test : (Bool → Herm ι ℝ) → ℝ) :
    S.stage.diff test =
      ∑ i, S.mass i * test (S.tag i) - ∑ i, C.w i * test (S.laneTag i) :=
  rfl

variable [Fintype ι]

def test (b : Bool) (v : ι → ℝ) : P.Swatch :=
  P.probe (block b) (S.Z b *ᵥ v)

def callErr (b : Bool) (v : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin S.k,
    |C.call (S.lo i) (S.hi i) (S.test b v) s - S.mass i * ((S.tag i b).quad v - s)⁺|

end Shadow

variable {paints : ℕ → Paint} {C : ∀ n, Canvas (paints n)} {block : ∀ n, Bool → (paints n).I}
variable [Fintype ι]

structure ShadowLaw (S : ∀ n, Shadow (C n) (block n) ι) (β K : ℝ) : Prop where
  shift : ShiftLaw (fun n => (S n).stage) β K
  unif (b : Bool) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v s, ‖v‖ ≤ R → |s| ≤ R → (S n).callErr b v s < ε

theorem ShadowLaw.tendsto_callErr {S : ∀ n, Shadow (C n) (block n) ι} {β K : ℝ}
    (h : ShadowLaw S β K) (b v s) :
    Tendsto (fun n => (S n).callErr b v s) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.unif b (max ‖v‖ |s|) ε hε] with n hn
  have : 0 ≤ (S n).callErr b v s := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg this]
  exact hn v s (le_max_left ..) (le_max_right ..)

end OAI.NumberTheory.BSD.C05
