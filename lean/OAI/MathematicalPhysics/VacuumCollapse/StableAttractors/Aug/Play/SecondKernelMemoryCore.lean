module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelEvolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.OrbitBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralContour
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi

/-!
# The spectral dichotomy, quantitative

History bounds are first proved on seams. We follow both spectral projections.
The stable one is propagated forward, zero far to the left; this allows
a constant or slowly decaying envelope. The unstable one can be prescribed
at any seam; this allows slow exponential growth to its left.

* `Seed`: user criterion to enter at the desired depth k (work or workHi).
  Snapshots at all times have this much regularity.
* `DepthBound` (see `depth_flat`, `depth_exp`): full moment bound on
  each block by (geometric envelope for the forcing + seamU).
* `seam_back`: bound on seamU at block i in terms of seamU at block j
  (`i ≤ j`), with arbitrarily slow exponential growth in `j-i`.
* `ret_moments` and `silent_cost`: uniform bound through any fixed time
  from a fixed start, and crude forward growth of a homogeneous tail.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

@[expose] public section
noncomputable section

open Kernel Set Filter ER

variable {c : Source.Config} {p : Play c}

/-! ## Seeding -/

abbrev depth (c : Source.Config) (high : Bool) := if high then workHi c else work c
abbrev price (c : Source.Config) (high : Bool) := if high then forceReg c else c.r + 1000

variable {high : Bool} {f : Tensor ℝ} {M : ℝ} {x : Run c ℝ} {i : ℤ}
local notation "d" => (depth c high)
local notation "r" => (price c high)

private theorem low : work c ≤ d := by
  unfold depth workHi work; split <;> omega

private theorem depth_good [c.Ready] : Working c d := by
  unfold depth; split
  · exact workHi_working
  · exact work_working

private theorem depth_ok : 5 ≤ d := (by unfold work; omega : 5 ≤ work c).trans low

private theorem cheap : c.r + 1000 ≤ r := by
  unfold price forceReg; split <;> omega

private theorem payable : d + 500 ≤ r := by
  unfold depth price work workHi forceReg; split <;> omega

/-- A response, purely unstable far to the left. -/
structure Seed (p : Play c) (high : Bool) (f : Tensor ℝ) (x : Run c ℝ) (M : ℝ) : Prop where
  force : CBd (price c high) f M
  lin : p.Lin univ (.ofForce f) x
  early : ∀ᶠ i : ℤ in atBot, ∃ b : p.Unstable, p.Reads (depth c high) x (i*p.L) b.val.val

def seamState (p : Play c) (x : Run c ℝ) (i : ℤ) : State c := p.linState 0 x (i*p.L)

/-- Local allowance on echo i; to cost a silence after the source stops,
we can replace the acceleration by zero. -/
def Allows (p : Play c) (high : Bool) (f : Tensor ℝ) (i : ℤ) (m : ℝ) : Prop :=
  ∃ g, CBd (price c high) g m ∧ EqOn (ER.shift (i*p.L) f) g (p.lab p.block)

private theorem enter (hf : CBd r f M) : p.Admits d (.ofForce f) :=
  armed ⟨_, hf.lower payable⟩

theorem Allows.of_cost (hf : CBd r f M) : p.Allows high f i M :=
  ⟨_, hf.translate _, fun _ _ => rfl⟩

theorem Allows.of_stop (hf : During (Iio (i*p.L)) f) (hm : 0 ≤ M) : p.Allows high f i M := by
  refine ⟨0, CBd.zero.mono hm, fun y hy => hf (y + X.cons (i*p.L) 0) ?_⟩
  have ht := ((Charts.lab _).mp hy).2.1
  exact not_lt.mpr (le_add_of_nonneg_left ht)

private theorem Allows.nonneg {m} (h : p.Allows high f i m) : 0 ≤ m :=
  let ⟨_, hb, _⟩ := h
  hb.nonneg

theorem Seed.cheaper (hs : p.Seed high f x M) : CBd (c.r+1000) f M :=
  hs.force.lower cheap

namespace Host

variable [c.Ready] (h : p.Host)
include h

private theorem highU (b : p.Unstable) : b.val.val.Has d := by
  unfold depth
  split
  · exact h.unstable_has _
  · exact b.val.property

private theorem continued_at (b : p.Unstable) (i : ℤ) :
    p.Reads d (p.continued b) (i*p.L) ((p.act ^ i) b).val.val := by
  have t := h.reads_continued b i
  exact { t with has := h.highU _ }

theorem continue_seed (b : p.Unstable) : p.Seed high 0 (p.continued b) 0 :=
  ⟨.zero, (h.continued_spec b).1.lin, Eventually.of_forall fun i => ⟨_, h.continued_at b i⟩⟩

theorem continue_seam (b : p.Unstable) (i : ℤ) : p.seamU (p.continued b) i = (p.act ^ i) b := by
  simp only [seamU, (h.continued_spec b).2, h.part_val, h.take_unstable]

theorem ret_seed (hf : Retarded c f) (hb : CBd r f M) : p.Seed high f (p.ret f) M := by
  obtain ⟨hx, a, ha⟩ := h.ret_spec hf
  refine ⟨hb, hx.lin, ?_⟩
  filter_upwards [eventually_le_atBot ⌊a/p.L⌋] with i hi
  have ht := (le_div_iff₀ h.stage.pos).mp (Int.le_floor.mp hi)
  exact ⟨0, h.reads_past .zero hx.reg (ha.symm.mono (Iic_subset_Iic.mpr ht)) (h.reads_zero _)⟩

private theorem reads_sub {k} (hk : 5 ≤ k) {y t v w}
    (hx : p.Reg univ c.W x) (hy : p.Reg univ c.W y)
    (hv : p.Reads k x t v) (hw : p.Reads k y t w) :
    p.Reads k (x-y) t (v-w) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.reads_add hk (mem_univ _)
    hx (hy.smul _) hv (h.reads_smul hk (mem_univ _) hy hw (-1))

theorem cool_seed (hs : p.Seed high f x M) (b : p.Unstable) :
    p.Seed high f (x - p.continued b) M := by
  have hy := (h.continued_spec b).1.lin
  refine ⟨hs.force, ?_, ?_⟩
  · simpa using hs.lin.sub hy h (p.canRead_univ _)
  filter_upwards [hs.early] with i ⟨v, hv⟩
  exact ⟨v-_, h.reads_sub depth_ok hs.lin.reg hy.reg hv (h.continued_at b i)⟩

private theorem seed_reads (hs : p.Seed high f x M) (i : ℤ) :
    p.Reads d x (i*p.L) (p.seamState x i) := by
  have he {i : ℤ} {v} (hv : p.Reads d x (i*p.L) v) : p.Reads d x (i*p.L) (p.seamState x i) := by
    rwa [seamState, h.reads_encode depth_ok hv]
  obtain ⟨j, hj, b, hb⟩ := ((eventually_le_atBot i).and hs.early).exists
  induction i, hj using Int.leInduction with
  | base => exact he hb
  | succ i _ ih =>
    refine he (v := p.stepR (.ofForce (ER.shift (i*p.L) f)) (p.seamState x i)) ?_
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm]
    exact h.circuit_echo depth_good hs.lin (enter hs.force) ih
      (right_mem_Icc.mpr h.stage.pos.le)

omit h [c.Ready] in
private theorem low_has {v : State c} (hv : v.Has d) : v.Has (work c) :=
  hv.lower (Nat.cast_le.mpr low)

private theorem subtract (v : Space c (work c)) (w : p.Unstable) :
    p.part (v.val - w.val.val) = p.part v.val - w := by
  simp only [← HScale.Space.val_sub, h.part_val, map_sub, h.take_unstable]

theorem cool_seam (hs : p.Seed high f x M) (b : p.Unstable) (i : ℤ) :
    p.seamU (x - p.continued b) i = p.seamU x i - (p.act ^ i) b := by
  have hv := h.seed_reads hs i
  have hz := h.reads_sub depth_ok hs.lin.reg (h.continued_spec b).1.reg hv (h.continued_at b i)
  exact (congrArg p.part (h.reads_encode depth_ok hz)).trans
    (h.subtract ⟨_, low_has hv.has⟩ _)

theorem seed_drives (hs : p.Seed high f x M) : p.FollowsKicks f (p.seamU x) :=
  h.drives hs.lin (armed_work ⟨_, hs.cheaper⟩) fun i =>
    let hv := h.seed_reads hs i
    { hv with has := low_has hv.has }

end Host

/-! ## Filling in each block -/

/-- Bounds at a moment in time. -/
structure Moment (p : Play c) (k : ℕ) (x : Run c ℝ) (t R : ℝ) : Prop where
  reads : p.Reads k x t (p.linState 0 x t)
  state : (p.linState 0 x t).Bd k R
  slots (w : List Unit) : w.length ≤ c.W → ‖pds w x.slots t‖ ≤ R
  g (y : X 4) (hy : y ∈ p.domain) (ht : y 0 = t) (w : List (Fin 4)) :
    w.length ≤ c.W → ‖pds w x.g y‖ ≤ R

namespace Host

variable [c.Ready] (h : p.Host)
include h

private theorem seed_shift (hs : p.Seed high f x M) {g}
    (he : EqOn (ER.shift (i*p.L) f) g (p.lab p.block)) :
    p.Lin p.block (.ofForce g) (x.shift (i*p.L)) ∧
      p.Reads d (x.shift (i*p.L)) 0 (p.seamState x i) :=
  ⟨(h.shift_lin hs.lin i _).change_feed rfl he, (h.reads_shift_zero i).mpr (h.seed_reads hs i)⟩

private theorem seed_adv (hs : p.Seed high f x M) {g m} (hf : CBd r g m)
    (he : EqOn (ER.shift (i*p.L) f) g (p.lab p.block)) {t} (ht : t ∈ p.block) :
    p.Reads d x (t+i*p.L) (p.propR false 0 t (.ofForce g) (p.seamState x i)) := by
  obtain ⟨hx, hv⟩ := h.seed_shift hs he
  rw [← h.reads_shift]
  exact h.circuit_block depth_good hx (enter hf) hv ht

variable (high) in
private theorem moment_cost :
    ∃ K > (0 : ℝ), ∀ {f x M}, p.Seed high f x M → ∀ {i m v},
      p.Allows high f i m → (p.seamState x i).Bd d v →
        ∀ t, t - i*p.L ∈ p.block → Moment p d x t (K*(m+v)) := by
  obtain ⟨K, hk, hK⟩ := h.blockCost .empty (depth_good (high := high))
  refine ⟨K, hk, fun {f x M} hs {i m v} ⟨g, hb, he⟩ hv t ht => ?_⟩
  obtain ⟨hz, hz'⟩ := h.seed_shift hs he
  have cost := hK false 0 p.L (h.window _) h.stage.pos _ _ _ (m+v) hz
    Source.Valid.zero rfl ((Host.force_bound (hb.lower payable)).mono
      (le_add_of_nonneg_right hv.nonneg)) hz'.agree
    (hv.mono (le_add_of_nonneg_left hb.nonneg)) (hz'.real h.stage depth_ok)
  have rd := h.seed_adv hs hb he ht
  have rc := (h.reads_shift i _).mpr rd
  rw [sub_add_cancel] at rd
  have e := h.reads_encode depth_ok rd
  refine ⟨by rwa [e], ?_, ?_, ?_⟩
  · rw [e, ← h.reads_encode depth_ok rc]
    exact cost.state _ ht
  · intro w hw
    have cst : ‖pds w (fun z => x.slots (z+i*p.L)) (t-i*p.L)‖ ≤ _ := cost.slots w hw _ ht
    rwa [CBd.pds_translate, sub_add_cancel] at cst
  · intro y hy ht' w hw
    let e : X 4 := X.cons (i*p.L) 0
    have he : e 0 = i*p.L := rfl
    have hy' : y - e ∈ p.lab p.block :=
      (Charts.lab _).mpr ⟨(h.solves.charts.domain_shift h.stage i).mp
        (by rwa [show X.cons _ _ = e from rfl, sub_add_cancel]), by simpa [he, ht']⟩
    have cst : ‖pds w (fun z => x.g (z+e)) (y-e)‖ ≤ _ := cost.g w hw _ hy'
    rwa [CBd.pds_translate, sub_add_cancel] at cst

/-! ## Seam splitting

`vec_outer` identifies the outer spectral projection of the state
in the complex space at depth d with the unstable seam state,
defined over ℝ at the lower working level. The inclusion from unstable
to the d-space is continuous (finite dimensional source). We check
the vanishing of inner in the remote past, and a one-step bound.
-/

-- Bundle for the estimate via the complex stable projection.

private def seamVec (p : Play c) (high : Bool) (x : Run c ℝ) (i : ℤ) : Space c (depth c high) :=
  ((p.seamState x i).realBundle _).val

private theorem vec_raw (hs : p.Seed high f x M) (i : ℤ) :
    (seamVec p high x i).val = p.seamState x i := by
  have hv := h.seed_reads hs i
  exact State.raw_realBundle hv.has (hv.real h.stage depth_ok)

private theorem vec_outer (hs : p.Seed high f x M) (i : ℤ) :
    (outerProj (p.mono d) 1 (seamVec p high x i)).val = (p.seamU x i).val.val := by
  refine (h.part_high depth_good low ((p.seamState x i).realBundle _)).symm.trans ?_
  change (p.part (seamVec p high x i).val).val.val = _
  rw [h.vec_raw hs]; rfl

variable (high) in
private theorem outer_cost :
    ∃ K : ℝ, ∀ {f x M}, p.Seed high f x M → ∀ i u, ‖p.seamU x i‖ ≤ u →
      ‖outerProj (p.mono d) 1 (seamVec p high x i)‖ ≤ K * u := by
  let L : p.Unstable →ₗ[ℝ] Space c d :=
    { toFun := fun b => ⟨b.val.val, h.highU b⟩
      map_add' := fun _ _ => HScale.Space.ext rfl
      map_smul' := fun _ _ => HScale.Space.ext rfl }
  have := h.unstable_finite
  refine ⟨‖L.toContinuousLinearMap‖, fun hs i _ hu => ?_⟩
  rw [show outerProj _ _ _ = L (p.seamU _ i) from HScale.Space.ext (h.vec_outer hs i)]
  exact L.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl hu

private theorem inner_early (hs : p.Seed high f x M) :
    ∀ᶠ i : ℤ in atBot, (1 - outerProj (p.mono d) 1) (seamVec p high x i) = 0 := by
  filter_upwards [hs.early] with i ⟨b, hb⟩
  have he : p.seamState x i = b.val.val := h.reads_encode depth_ok hb
  have he' : p.seamU x i = b := by
    change p.part (p.seamState x i) = b
    rw [he, h.part_val, h.take_unstable]
  rw [sub_apply]
  refine sub_eq_zero.mpr (HScale.Space.ext ?_)
  change (seamVec p high x i).val = _
  rw [h.vec_raw hs, he, h.vec_outer hs, he']

variable (high) in
private theorem defect_cost :
    ∃ C : ℝ, ∀ {f x M}, p.Seed high f x M → ∀ {i m}, p.Allows high f i m →
      ‖seamVec p high x (i+1) - p.mono d (seamVec p high x i)‖ ≤ C*m := by
  obtain ⟨C, hb⟩ := h.impulse_cost (depth_good (high := high))
  refine ⟨C, fun {f x M} hs {i m} ⟨g, hf, he⟩ => ?_⟩
  have ht : p.L ∈ p.block := right_mem_Icc.mpr h.stage.pos.le
  have ez :
      (seamVec p high x (i+1) - p.mono d (seamVec p high x i)).val =
        p.stepR (.ofForce g) 0 := by
    rw [HScale.Space.val_sub, h.mono_val depth_good, h.vec_raw hs, h.vec_raw hs,
      sub_eq_iff_eq_add]
    have e := h.reads_encode depth_ok (h.seed_adv hs hf he ht)
    rw [seamState, Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm, e]
    exact h.prop_split depth_good (h.window _) h.stage.pos.le (enter hf).ofReal (h.seed_reads hs i).has
  change (level c).norm d _ ≤ _
  rw [ez]
  exact (hb (hf.lower payable)).norm_le

end Host

/-! ## A trap for driven recurrences

Think of `x_{i+1} ≈ A x_i` with errors of size `D m_i`,
where the bath temperature m scales by v per step.
We only care about the component observed by `U 0`; `U n` means
first apply n steps of A. If those powers only grow like q < v,
we can trap the component at size m by trapping *all powers*
at size `q^n m`. We'll use this in both directions of time.
-/

private theorem trap {E F : Type} [NormedAddCommGroup E] [FunLike F E E]
    [AddMonoidHomClass F E E] (A : E → E) (U : ℕ → F)
    {q v C : ℝ} (hq : 0 < q) (hv : q < v)
    (next : ∀ n x, U n (A x) = U (n+1) x)
    (cost : ∀ n x, ‖U n x‖ ≤ C * q^n * ‖x‖)
    (D : ℝ) :
    ∃ (K : ℝ) (InTrap : ℝ → E → Prop),
      (∀ {m x}, 0 ≤ m → ((∀ n, U n x = 0) ∨ ‖x‖ ≤ m) → InTrap m x) ∧
      (∀ {m x y}, InTrap m x → ‖y - A x‖ ≤ D*m → InTrap (v*m) y) ∧
      (∀ {m x}, InTrap m x → ‖U 0 x‖ ≤ K*m) := by
  let K := max |C| (|C| * D / (v-q))
  have hc : C ≤ K := (le_abs_self _).trans (le_max_left ..)
  have slack : |C| * D ≤ K*(v-q) := (div_le_iff₀ (sub_pos.mpr hv)).mp (le_max_right ..)
  refine ⟨K, fun m x => 0 ≤ m ∧ ∀ n, ‖U n x‖ ≤ K*q^n*m, ?_, ?_, ?_⟩
  · intro m x hm hx
    refine ⟨hm, fun n => ?_⟩
    rcases hx with hx | hx
    · rw [hx, norm_zero]
      positivity
    · exact (cost n x).trans (by gcongr)
  · intro m x y hx herr
    obtain ⟨hm, hx⟩ := hx
    refine ⟨mul_nonneg (hq.trans hv).le hm, fun n => ?_⟩
    refine (norm_le_norm_sub_add _ (U n (A x))).trans ?_
    rw [← map_sub, next]
    have err : ‖U n (y - A x)‖ ≤ |C| * q^n * (D*m) := by
      have h := le_abs_self C
      exact (cost n _).trans (by gcongr)
    refine (add_le_add err (hx (n+1))).trans ?_
    rw [pow_succ]
    linear_combination (q^n*m) * slack
  · exact fun hx => by simpa only [pow_zero, mul_one] using hx.2 0

/-! ## Forward stable estimate -/

private theorem stable_trap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A Q : E →L[ℂ] E) (comm : Commute A Q)
    {q v C : ℝ} (hq : 0 < q) (hv : q < v)
    (cost : ∀ n : ℕ, ‖A^n * Q‖ ≤ C*q^n)
    (D : ℝ) :
    ∃ K : ℝ, ∀ (x : ℤ → E) (m : ℤ → ℝ),
      (∀ᶠ i in atBot, Q (x i) = 0) →
      (∀ i, 0 ≤ m i) → (∀ i, m (i+1) = v*m i) →
      (∀ i, ‖x (i+1) - A (x i)‖ ≤ D*m i) →
      ∀ i, ‖Q (x i)‖ ≤ K*m i := by
  let U (n : ℕ) := A^n * Q
  have next n x : U n (A x) = U (n+1) x := by
    change (A^n * Q * A) _ = (A^(n+1) * Q) _
    rw [mul_assoc, comm.symm.eq, ← mul_assoc, ← pow_succ]
  obtain ⟨K, T, enter, step, read⟩ := trap A U hq hv next
    (fun n => (U n).le_of_opNorm_le (cost n)) D
  refine ⟨K, fun x m hz hp hm hx i => ?_⟩
  suffices T (m i) (x i) by simpa only [U, pow_zero, one_mul] using read this
  obtain ⟨j, hj, hj'⟩ := ((eventually_le_atBot i).and hz).exists
  induction i, hj using Int.leInduction with
  | base =>
    refine enter (hp j) (.inl fun n => ?_)
    change (A^n) (Q (x j)) = 0
    rw [hj', map_zero]
  | succ i _ ih => rw [hm]; exact step ih (hx i)

/-- Allowances with common ratio v give, up to unstable projection, matching
bounds within every block. -/
def DepthBound (p : Play c) (high : Bool) (v : ℝ) :=
  ∃ A B : ℝ, ∀ {f x M}, p.Seed high f x M →
    ∀ m : ℤ → ℝ, (∀ i, m (i+1) = v * m i) →
      (∀ i, p.Allows high f i (m i)) →
        ∀ i u, ‖p.seamU x i‖ ≤ u → ∀ t, t - i*p.L ∈ p.block →
          Moment p (depth c high) x t (A*m i + B*u)

namespace Host
variable [c.Ready] (h : p.Host)
include h

variable (high) in
private theorem depth_ratios : ∃ q < (1 : ℝ), ∀ v, q < v → p.DepthBound high v := by
  let A := p.mono d
  let Q := 1 - outerProj A 1
  have gap := (h.mono_quasi (depth_good (high := high))).left
  have comm : Commute A Q := (Commute.one_right A).sub_right gap.commute
  obtain ⟨q, C, hq, hq', -, hpow⟩ := gap.pow_inner_bound
  refine ⟨q, hq', fun v hv => ?_⟩
  obtain ⟨D, hD⟩ := h.defect_cost high
  obtain ⟨K, hK⟩ := stable_trap A Q comm hq hv hpow D
  obtain ⟨B, hB⟩ := h.outer_cost high
  obtain ⟨R, -, hR⟩ := h.moment_cost high
  refine ⟨R*(1+K), R*B, fun {f x M} hs m hm hb i u hu => ?_⟩
  rw [show R*(1+K)*m i + R*B*u = R*(m i + (K*m i + B*u)) by ring]
  apply hR hs (hb i)
  refine HScale.bd_iff.mpr ⟨(h.seed_reads hs i).has, ?_⟩
  rw [← h.vec_raw hs]
  have hin := hK _ m (h.inner_early hs) (fun j => (hb j).nonneg) hm (fun j => hD hs (hb j)) i
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hin (hB hs i u hu))

theorem depth_flat : p.DepthBound high 1 :=
  let ⟨_, hq, hb⟩ := h.depth_ratios high
  hb _ hq

theorem depth_exp :
    ∃ ε > (0 : ℝ), ∀ η, η ≤ ε → ∀ high, p.DepthBound high (Real.exp (-η*p.L)) := by
  obtain ⟨a, ha, ha'⟩ := h.depth_ratios false
  obtain ⟨b, hb, hb'⟩ := h.depth_ratios true
  have ht : ∀ᶠ ε in nhds (0 : ℝ), max a b < Real.exp (-ε*p.L) :=
    (show ContinuousAt (fun ε => Real.exp (-ε*p.L)) 0 by fun_prop).eventually
      (lt_mem_nhds (a := max a b) (by simpa using max_lt ha hb))
  obtain ⟨ε, he, he'⟩ := (eventually_mem_nhdsWithin.and (ht.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  refine ⟨ε, he, fun η hη flag => ?_⟩
  have hm := max_lt_iff.mp (he'.trans_le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hη) h.stage.pos.le)))
  cases flag
  · exact ha' _ hm.1
  · exact hb' _ hm.2

variable (high) in
theorem ret_moments (a T : ℝ) : ∃ C : ℝ, ∀ {f M}, CBd r f M → During (Ici a) f →
    ∀ t, t ≤ T → Moment p d (p.ret f) t (C*M) := by
  obtain ⟨A, B, hd⟩ := h.depth_flat (high := high)
  obtain ⟨K, hK⟩ := h.ret_seam_bound a T
  refine ⟨A+B*K, fun {f M} hf ha t ht => ?_⟩
  obtain ⟨i, hi, hi'⟩ := h.floor_time t
  rw [add_mul, mul_assoc]
  have hs := h.ret_seed ⟨⟨_, hf.lower cheap⟩, _, ha⟩ hf
  exact hd hs (fun _ => M) (fun _ => (one_mul M).symm) (fun _ => .of_cost hf)
    i _ (hK hs.cheaper ha i ((sub_pos.mp hi).le.trans ht)) _ ⟨hi.le, hi'⟩

end Host

/-! ## Backward unstable estimate -/

open Real

private theorem backward_trap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) {η C : ℝ} (he : 0 < η)
    (cost : ∀ n : ℕ, ∀ x, ‖(A.symm ^ n) x‖ ≤ C * exp (η/2*n) * ‖x‖)
    (D : ℝ) :
    ∃ K : ℝ, ∀ (x : ℤ → E) (M : ℝ), 0 ≤ M → (∀ l, ‖x (l+1) - A (x l)‖ ≤ D*M) →
      ∀ i j, i ≤ j → ‖x i‖ ≤ K * ((M + ‖x j‖) * exp (η*(j-i))) := by
  simp only [mul_comm (η/2), exp_nat_mul] at cost
  let B := A.symm.toContinuousLinearMap
  have next (n : ℕ) x : (A.symm ^ n) (B x) = (A.symm ^ (n+1)) x := by
    rw [pow_succ]
    rfl
  obtain ⟨K, T, enter, step, read⟩ := trap B _ (exp_pos _) (exp_lt_exp.mpr (half_lt_self he))
    next cost (‖B‖ * |D|)
  refine ⟨K, fun x M hp hx i j hij => ?_⟩
  let m (l : ℤ) := (M + ‖x j‖) * exp (η*(j-l))
  suffices T (m i) (x i) by
    have t := read this
    rw [pow_zero] at t
    exact t
  induction i, hij using Int.leInductionDown with
  | base =>
    rw [show m j = M + ‖x j‖ by simp [m]]
    exact enter (by positivity) (.inr (le_add_of_nonneg_left hp))
  | pred i hij ih =>
    rw [show m (i-1) = exp η * m i by
      unfold m
      rw [Int.cast_sub, Int.cast_one, mul_left_comm (exp η), ← exp_add]
      ring_nf]
    apply step ih
    have hm : M ≤ m i :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (le_mul_of_one_le_right (by positivity)
        (one_le_exp (mul_nonneg he.le (sub_nonneg.mpr (Int.cast_le.mpr hij)))))
    rw [show x (i-1) = B (A (x (i-1))) from (A.symm_apply_apply _).symm, norm_sub_rev,
      ← map_sub, mul_assoc]
    have h := hx (i-1)
    rw [sub_add_cancel] at h
    exact B.le_of_opNorm_le_of_le le_rfl
      (h.trans (mul_le_mul (le_abs_self _) hm hp (abs_nonneg _)))

namespace Host
variable [c.Ready] (h : p.Host)
include h

/-- Backward, with arbitrarily slow exponential growth. -/
theorem seam_back {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, ∀ {high f x M}, p.Seed high f x M → ∀ i j : ℤ, i ≤ j →
      ‖p.seamU x i‖ ≤ K * ((M + ‖p.seamU x j‖) * Real.exp (η*(j-i))) := by
  obtain ⟨C, hC⟩ := h.backward (η/2) (half_pos he)
  obtain ⟨D, hD⟩ := h.kick_bound
  obtain ⟨K, hK⟩ := backward_trap p.act he hC D
  refine ⟨K, fun hs => hK _ _ hs.force.nonneg (fun i => ?_)⟩
  rw [h.seed_drives hs, add_sub_cancel_left]
  exact hD (hs.cheaper.translate _)

/-! ## Crude growth of a silent tail -/

variable (high) in
/-- After forcing stops, growth at most exponential in duration, times the
size of seam data. Here we only need the field itself. -/
theorem silent_cost :
    ∃ C A : ℝ, 0 ≤ A ∧ ∀ {f x M}, p.Seed high f x M → ∀ i v, (p.seamState x i).Bd d v →
      During (Iio (i*p.L)) f →
      ∀ y ∈ p.lab (Ici (i*p.L)), ‖x.g y‖ ≤ C * (exp (A*(y 0-i*p.L)) * v) := by
  obtain ⟨C, hc, cost⟩ := h.moment_cost high
  have hl := h.stage.pos
  let A := C/p.L
  have ha : 0 ≤ A := (div_pos hc hl).le
  have hstep : C ≤ exp (A*p.L) := by
    rw [show A*p.L = C from div_mul_cancel₀ _ hl.ne']
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine ⟨C, A, ha, fun {f x M} hs i v hv hf => ?_⟩
  have hp := hv.nonneg
  let E (t : ℝ) := exp (A*(t-i*p.L)) * v
  have moment {j : ℤ} (hj : i ≤ j) (hj' : (p.seamState x j).Bd d (E (j*p.L))) (t : ℝ)
      (ht : t-j*p.L ∈ p.block) : Moment p d x t (C * E (j*p.L)) := by
    have le : i*p.L ≤ j*p.L := by gcongr
    have h0 : p.Allows high f j 0 := .of_stop (hf.mono (Iio_subset_Iio le)) le_rfl
    simpa only [zero_add] using cost hs h0 hj' t ht
  have seam {j : ℤ} (hj : i ≤ j) : (p.seamState x j).Bd d (E (j*p.L)) := by
    induction j, hj using Int.leInduction with
    | base => simpa [E] using hv
    | succ j hj ih =>
      rw [seamState, Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm]
      apply (moment hj ih _ (by rw [add_sub_cancel_right]; exact ⟨hl.le, le_rfl⟩)).state.mono
      unfold E
      rw [add_sub_assoc, mul_add A, exp_add, mul_assoc]
      gcongr
  intro y hy
  have ⟨hy', hy''⟩ := (Charts.lab _).mp hy
  let j := ⌊y 0/p.L⌋
  have hj : i ≤ j := Int.le_floor.mpr ((le_div_iff₀ hl).mpr hy'')
  have lo : j*p.L ≤ y 0 := (le_div_iff₀ hl).mp (Int.floor_le _)
  have hi : y 0 < j*p.L + p.L := by
    simpa only [add_mul, one_mul] using (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (y 0/p.L))
  have hm := moment hj (seam hj) (y 0)
    ⟨sub_nonneg.mpr lo, (sub_lt_iff_lt_add'.mpr hi).le⟩
  refine (hm.g y hy' rfl [] (Nat.zero_le _)).trans ?_
  unfold E
  gcongr

end Host

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
