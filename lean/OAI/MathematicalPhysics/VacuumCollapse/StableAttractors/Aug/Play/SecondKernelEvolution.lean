module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelForce
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondKernelSpectral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Join
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

/-!
# Whole-line augmented evolution on a host

[V] I1.3; this file and `Spectral` implement the `Dynamics` API.

We work in the real form of the augmented linearized evolution. No profile
or speed variation here, just lab acceleration `f` (forcing) and/or
incoming unstable state. Two levels of description:

* Continuous time: the actual linearized equations on the play's
  domain. Runs are given by fields; they are only unique *on the
  domain* (`Same`). Thus the operators here are generally linear, echo
  covariant etc. only in this sense.
* Discrete time: read seam states, the ambient data representing
  snapshots at times `i*p.L`. The recurrence is exact equality.
  We take care to read from fields of sufficient regularity; for lower
  regularity one can still compare snapshots on the slice.

`Reads` bridges the two. `agree_now` uses uniqueness from a seam,
`circuit_block` computes actual reads on a block, and `circuit_exists`
uses the augmented chaining theorem to get a whole-line solution
given seam data following the recurrence. Both `ret_spec` (retarded
solution) and `continued_spec` (homogeneous solution with unstable
states) use this last construction.

We then focus on the unstable projection of the discrete dynamics,
isolating the forcing contribution in each block (`kick`).
This gives a clean recurrence and the eventual unstable coefficient
`retU`. For uniform estimates beyond the two continuity results
`kick_bound` and `retU_bound` here, see `Memory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

public section
noncomputable section

open Kernel Set Filter Topology

variable {c : Source.Config} {p : Play c}

variable {k : ℕ} {x y : Run c ℝ} {f g : Tensor ℝ}
  {i : ℤ} {a t : ℝ} {v w : State c}

/-! ## Reading a snapshot -/

/-- Reading the state of a run without profile/speed input. -/
abbrev Reads (p : Play c) (k : ℕ) (x : Run c ℝ) (t : ℝ) (v : State c) :=
  p.Holds k t (p.linSnap 0 x t).ofReal v

theorem lab_mono {I J} (h : I ⊆ J) : p.lab I ⊆ p.lab J := by
  simp only [subset_def, Charts.lab]
  exact fun _ hy => ⟨hy.1, h hy.2⟩

/-- Admission of acceleration input from a uniform derivative bound. -/
theorem armed (hb : ∃ M, CBd (k+500) f M) : p.Admits k (.ofForce f) :=
  ⟨⟨Source.Valid.zero, hb⟩, Or.inl rfl⟩

theorem armed_work (hb : ∃ M, CBd (c.r+1000) f M) :
    p.Admits (work c) (.ofForce f) := by
  obtain ⟨_, hb⟩ := hb
  exact armed ⟨_, hb.lower (by unfold work; omega)⟩

/-- The discrete echo law for unstable seam states. -/
@[expose] def FollowsKicks (p : Play c) (f : Tensor ℝ) (b : ℤ → p.Unstable) :=
  ∀ i, b (i+1) = p.act (b i) + p.kick (ER.shift (i*p.L) f)

namespace Host
open scoped Source.Config

variable (h : p.Host)
include h

/-- Block index, with the convention that the right endpoint belongs to the block. -/
theorem floor_time (t : ℝ) : ∃ i : ℤ, 0 < t - i*p.L ∧ t - i*p.L ≤ p.L := by
  obtain ⟨i, hi⟩ := existsUnique_sub_zsmul_mem_Ioc h.stage.pos t 0
  exact ⟨i, by simpa using hi.1⟩

theorem reads_encode (hk : 5 ≤ k) (hv : p.Reads k x t v) :
    p.linState 0 x t = v :=
  hv.encode_eq h.stage hk

theorem reads_work (hx : p.IsRun (.ofForce f) x) (t) :
    p.Reads (work c) x t (p.linState 0 x t) :=
  h.stage.holds_encode five_work (show (p.linSnap 0 x t).Has .. from hx.has t)

variable [c.Ready]

theorem reads_shift (i : ℤ) (t : ℝ) :
    p.Reads k (x.shift (i*p.L)) t v ↔ p.Reads k x (t + i*p.L) v := by
  have he := h.linSnap_shift i 0 x t
  change p.linSnap 0 _ _ = _ at he
  unfold Reads
  rw [he]
  constructor
  · exact fun h' => h'.shift h.stage i
  · intro hv
    simpa only [Int.cast_neg, neg_mul, add_neg_cancel_right] using hv.shift h.stage (-i)

theorem reads_shift_zero (i : ℤ) :
    p.Reads k (x.shift (i*p.L)) 0 v ↔ p.Reads k x (i*p.L) v := by
  rw [h.reads_shift, zero_add]

theorem reads_same {a b} (hab : a < b) (hx : p.Reg (Icc a b) c.W x)
    (hy : p.Reg (Icc a b) c.W y) (hxy : p.Same (Icc a b) x y)
    (ht : t ∈ Icc a b) (hv : p.Reads k x t v) : p.Reads k y t v :=
  hv.congr (Snap.agree_real.mpr (h.linSnap_congr hab Source.Valid.zero rfl rfl hx hy hxy ht))

theorem reads_zero (t : ℝ) : p.Reads k 0 t 0 := by
  have e : Snap.Agree (p.slice t) (0 : Snap c ℝ).ofReal (p.linSnap 0 0 t).ofReal :=
    Snap.agree_real.mpr (h.linSnap_zero t).symm
  exact (Stage.Holds.zero h.stage).congr e

theorem reads_past (hx : p.Reg univ c.W x) (hy : p.Reg univ c.W y)
    (hxy : p.Same (Iic t) x y) (hv : p.Reads k x t v) : p.Reads k y t v := by
  have hlt : t - 1 < t := sub_lt_self _ zero_lt_one
  exact h.reads_same hlt (hx.mono (subset_univ _)) (hy.mono (subset_univ _))
    (hxy.mono Icc_subset_Iic_self) (right_mem_Icc.mpr hlt.le) hv

omit h [c.Ready] in
private theorem snap_real_add (a b : Snap c ℝ) :
    (a + b).ofReal = a.ofReal + b.ofReal := by
  repeat' first | apply Prod.ext | apply funext | intro
  all_goals exact Complex.ofReal_add _ _

omit h [c.Ready] in
private theorem snap_real_smul (r : ℝ) (a : Snap c ℝ) :
    (r • a).ofReal = (r : ℂ) • a.ofReal := by
  repeat' first | apply Prod.ext | apply funext | intro
  all_goals exact Complex.ofReal_mul _ _

theorem reads_add (hk : 5 ≤ k) {I} (ht : t ∈ I)
    (hx : p.Reg I c.W x) (hy : p.Reg I c.W y)
    (hv : p.Reads k x t v) (hw : p.Reads k y t w) :
    p.Reads k (x+y) t (v+w) := by
  have e := h.linSnap_add (u := 0) (v := 0) Source.Valid.zero hx ht Source.Valid.zero hy
  rw [add_zero] at e
  have e := Snap.agree_real.mpr e
  rw [snap_real_add] at e
  exact (hv.add h.stage hk hw).congr e.symm

theorem reads_smul (hk : 5 ≤ k) {I} (ht : t ∈ I)
    (hx : p.Reg I c.W x) (hv : p.Reads k x t v) (r : ℝ) :
    p.Reads k (r • x) t (r • v) := by
  have e := h.linSnap_smul (u := 0) Source.Valid.zero hx ht r
  rw [smul_zero] at e
  have e := Snap.agree_real.mpr e
  rw [snap_real_smul] at e
  simpa only [Reads, Complex.coe_smul] using (hv.smul h.stage hk (r : ℂ)).congr e.symm

/-! ## Uniqueness

`agree_now` reads the block `[iL,t]` in seam coordinates: shift,
determine the snapshot at the left end, use short-interval uniqueness
(shared starting data and same forcing), and return to the original
coordinates. It suffices to state the result on the last slice.
For `past_unique`, iterate: `reach` extends agreement up through one
block, or part of one for the last step.
-/

theorem shift_lin (hx : p.Lin univ (.ofForce f) x)
    (i : ℤ) (I : Set ℝ) :
    p.Lin I (.ofForce (ER.shift (i*p.L) f)) (x.shift (i*p.L)) :=
  hx.shift h i fun _ _ => mem_univ _

private theorem agree_now (hx : p.Lin univ (.ofForce f) x)
    (hy : p.Lin univ (.ofForce g) y)
    (hfg : EqOn f g (p.lab (Iic t)))
    (hi : 0 < t - i*p.L) (hi' : t - i*p.L ≤ p.L)
    (hv : p.Reads k x (i*p.L) v) (hw : p.Reads k y (i*p.L) v) :
    p.Same {t} x y := by
  let J := Icc 0 (t - i*p.L)
  let d : X 4 := X.cons (i*p.L) 0
  have hd : d 0 = i*p.L := rfl
  have tr (z) : z + d ∈ p.domain ↔ z ∈ p.domain :=
    h.solves.charts.domain_shift h.stage i
  have hf : EqOn (ER.shift (i*p.L) g) (ER.shift (i*p.L) f) (p.lab J) := by
    intro z hz
    obtain ⟨hz, _, hz'⟩ := (Charts.lab _).mp hz
    refine hfg.symm (show z + d ∈ _ from (Charts.lab _).mpr ⟨(tr z).mpr hz, ?_⟩)
    rw [mem_Iic, Pi.add_apply, hd]; exact le_sub_iff_add_le.mp hz'
  have hv := ((h.reads_shift_zero i).mpr hv).agree
  have hw := ((h.reads_shift_zero i).mpr hw).agree
  have win : p.Window false 0 (t - i*p.L) := ⟨by rwa [zero_add], fun _ => rfl⟩
  have hs := h.unique hi win (u := .ofForce _) Source.Valid.zero (h.shift_lin hx i J)
    ((h.shift_lin hy i J).change_feed rfl hf)
    (Snap.agree_real.mp (hv.trans hw.symm))
  have ht : t - i*p.L ∈ J := ⟨hi.le, le_rfl⟩
  constructor
  · rintro z (hz : z = t)
    subst z
    simpa using (show x.slots (_ + _) = y.slots (_ + _) from hs.slots ht)
  · intro z hz
    obtain ⟨hz, ht' : z 0 = t⟩ := (Charts.lab _).mp hz
    have hd : z - d ∈ p.lab J := (Charts.lab _).mpr ⟨(tr _).mp (by simpa), by simpa [hd, ht']⟩
    simpa using (show x.g (_ + d) = y.g (_ + d) from hs.g hd)

omit h [c.Ready] in
private theorem by_instants {I} (h : ∀ t ∈ I, p.Same {t} x y) : p.Same I x y where
  slots t ht := (h t ht).slots rfl
  g _ hz :=
    let ⟨hz, ht⟩ := (Charts.lab _).mp hz
    (h _ ht).g ((Charts.lab _).mpr ⟨hz, rfl⟩)

/-- If two global runs agree in the remote past and have agreeing forcing
up through time t, then they agree throughout this past as well. -/
private theorem past_unique (hx : p.IsRun (.ofForce f) x)
    (hy : p.Lin univ (.ofForce g) y) (ha : p.Same (Iic a) x y)
    (hfg : EqOn f g (p.lab (Iic t))) : p.Same (Iic t) x y := by
  obtain ⟨i, hi, _⟩ := h.floor_time a
  have old (j : ℤ) (hj : j ≤ i) : p.Same (Iic (j*p.L)) x y :=
    ha.mono (Iic_subset_Iic.mpr ((mul_le_mul_of_nonneg_right
      (Int.cast_le.mpr hj) h.stage.pos.le).trans (sub_pos.mp hi).le))
  have reach {b : ℝ} {j : ℤ} (hb : b ≤ t) (hb' : b ≤ j*p.L + p.L)
      (hxy : p.Same (Iic (j*p.L)) x y) : p.Same (Iic b) x y := by
    have hv := h.reads_work hx (j*p.L)
    refine by_instants fun r (hr : r ≤ b) => ?_
    rcases le_or_gt r (j*p.L) with hl | hl
    · exact hxy.mono (singleton_subset_iff.mpr hl)
    exact h.agree_now hx.lin hy (hfg.mono (lab_mono (Iic_subset_Iic.mpr (hr.trans hb))))
      (sub_pos.mpr hl) (by linarith only [hr, hb']) hv (h.reads_past hx.reg hy.reg hxy hv)
  obtain ⟨j, hj, hj'⟩ := h.floor_time t
  apply reach (j := j) le_rfl (by linarith only [hj'])
  clear hj'
  rcases le_total j i with hj | hj'
  · exact old j hj
  induction j, hj' using Int.leInduction with
  | base => exact old _ le_rfl
  | succ j _ ih =>
    have e : ((j+1 : ℤ) : ℝ)*p.L = j*p.L + p.L := by
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul]
    exact reach (sub_pos.mp hj).le e.le (ih (by rw [e] at hj; linarith only [hj, h.stage.pos]))

/-! ## Blocks, seams and whole-line existence -/

/-- Reading at the two ends (or an arbitrary intermediate time)
commutes with block propagation. -/
theorem circuit_block (hk : Working c k) (hx : p.Lin p.block (.ofForce f) x)
    (hf : p.Admits k (.ofForce f)) (hv : p.Reads k x 0 v) (ht : t ∈ p.block) :
    p.Reads k x t (p.propR false 0 t (.ofForce f) v) :=
  h.holds hk (h.window _) h.stage.pos hf hv.has hx
    (show Snap.Agree _ (p.linSnap 0 x 0).ofReal _ from hv.agree) ht

theorem circuit_echo (hk : Working c k) (hx : p.Lin univ (.ofForce f) x)
    (hf : p.Admits k (.ofForce f)) (hv : p.Reads k x (i*p.L) v) (ht : t ∈ p.block) :
    p.Reads k x (t+i*p.L) (p.propR false 0 t (.ofForce (ER.shift (i*p.L) f)) v) := by
  rw [← h.reads_shift]
  exact h.circuit_block hk (h.shift_lin hx i _) (hf.shift _) ((h.reads_shift_zero i).mpr hv) ht

private theorem circuit_all (hk : Working c k) (hx : p.Lin univ (.ofForce f) x)
    (hf : p.Admits k (.ofForce f)) {v : ℤ → State c}
    (hv : ∀ i : ℤ, p.Reads k x (i*p.L) (v i)) (t) :
    (p.linSnap 0 x t).Has (p.slice t) k := by
  obtain ⟨i, hi, hi'⟩ := h.floor_time t
  have hr := h.circuit_echo hk hx hf (hv i) (t := t-i*p.L) ⟨hi.le, hi'⟩
  rw [sub_add_cancel] at hr
  exact hr.hasC

private theorem circuit_exists {v : ℤ → State c}
    (hf : p.Admits (work c) (.ofForce f))
    (hv : ∀ i : ℤ, (v i).Has (work c)) (hr : ∀ i : ℤ, (v i).Real)
    (he : ∀ i : ℤ, p.stepR (.ofForce (ER.shift (i*p.L) f)) (v i) = v (i+1)) :
    ∃ x, p.IsRun (.ofForce f) x ∧ ∀ i : ℤ, p.Reads (work c) x (i*p.L) (v i) := by
  obtain ⟨_, hb⟩ := hf.force
  have hw : 5*c.W ≤ work c + 500 := by budget c []
  obtain ⟨x, hx, hv⟩ := h.chain (u := .ofForce f) work_working
    (fun _ _ => (hb.lower hw).reg.contDiffAt) hv hr
    (fun i => ⟨_, hf.shift (i*p.L), rfl, rfl, fun _ _ => rfl, he i⟩)
  exact ⟨x, ⟨hx, hx.reg, h.circuit_all work_working hx hf hv⟩, hv⟩

/-! ## Retarded evolution -/

omit h [c.Ready] in
/-- Start with the common fixed point on the far left; now just iterate. -/
private theorem recur {A : Type} (T : ℤ → A → A) (P : A → Prop)
    (a : A) (k : ℤ) (hp : P a) (ht : ∀ i x, P x → P (T i x)) (he : ∀ i < k, T i a = a) :
    ∃ v : ℤ → A, (∀ i ≤ k, v i = a) ∧ (∀ i, P (v i)) ∧ ∀ i, T i (v i) = v (i+1) := by
  let u : ℕ → A := Nat.rec a (fun j => T (k+j))
  refine ⟨fun i => u (i-k).toNat, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro i hi
    rw [show (i-k).toNat = 0 by omega]
    rfl
  · intro i
    generalize (i-k).toNat = j
    induction j with
    | zero => exact hp
    | succ j ih => exact ht _ _ ih
  · intro i
    rcases lt_or_ge i k with h | h
    · rw [show (i-k).toNat = 0 by omega, show (i+1-k).toNat = 0 by omega]
      exact he i h
    · rw [show (i+1-k).toNat = (i-k).toNat+1 by omega]
      exact congrArg (fun j => T j (u (i-k).toNat)) (show i = k + ↑(i-k).toNat by omega)

private theorem lin_zero (I) : p.Lin I (.ofForce 0) 0 := LinWith.zero h _ _

omit h [c.Ready] in
private theorem force_end {I} (hf : Retarded c f) (hd : During I f)
    {x} (hx : x 0 ∈ closure Iᶜ) : f x = 0 := by
  obtain ⟨_, hb⟩ := hf.bounded
  have h : EqOn f 0 ((· 0) ⁻¹' Iᶜ) := fun _ hz => hd _ hz
  exact h.closure hb.reg.continuous continuous_const
    ((isOpenMap_eval 0).preimage_closure_subset_closure_preimage hx)

omit h [c.Ready] in
private theorem early_lab (hf : Retarded c f) (ha : During (Ici a) f) (ht : t ≤ a) :
    EqOn f 0 (p.lab (Iic t)) := by
  intro x hx
  apply force_end hf ha
  rw [compl_Ici, closure_Iio]
  exact le_trans ((Charts.lab _).mp hx).2 ht

theorem circuit_zero (hk : Working c k) (hk' : 5 ≤ k)
    (hf : p.Admits k (.ofForce f))
    (he : EqOn f 0 (p.lab p.block)) : p.stepR (.ofForce f) 0 = 0 := by
  have hz : p.Lin p.block (.ofForce f) 0 :=
    (h.lin_zero _).change_feed rfl he.symm
  have ht := h.circuit_block hk hz hf (h.reads_zero _) (right_mem_Icc.mpr h.stage.pos.le)
  exact ht.unique h.stage hk' (h.reads_zero _)

theorem ret_spec (hf : Retarded c f) :
    p.IsRun (.ofForce f) (p.ret f) ∧ ∃ a, p.Same (Iic a) (p.ret f) 0 := by
  let T (i : ℤ) := p.stepR (.ofForce (ER.shift (i*p.L) f))
  let P (x : State c) := x.Has (work c) ∧ x.Real
  obtain ⟨a, ha⟩ := hf.start
  obtain ⟨k, hk, _⟩ := h.floor_time a
  have wk : p.Admits (work c) (.ofForce f) := armed_work hf.bounded
  have p0 : P 0 := by
    have t := h.reads_zero (k := work c) 0
    exact ⟨t.has, t.real h.stage five_work⟩
  have pass (i v) (hv : P v) : P (T i v) :=
    ⟨h.prop_has work_working (h.window _) h.stage.pos.le
        (wk.shift (i*p.L)).ofReal hv.1,
      h.prop_real work_working (h.window _) h.stage.pos.le (wk.shift (i*p.L)) hv.1 hv.2⟩
  have early (i : ℤ) (hi : i < k) : T i 0 = 0 := by
    apply h.circuit_zero work_working five_work (wk.shift (i*p.L))
    intro z hz
    obtain ⟨_, _, hz : z 0 ≤ p.L⟩ := (Charts.lab _).mp hz
    apply ha (z + X.cons (i*p.L) 0)
    change ¬a ≤ z 0 + i*p.L
    have : (i : ℝ)+1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hi
    linarith only [hz, hk, mul_le_mul_of_nonneg_right this h.stage.pos.le]
  -- Realize the resulting sequence of states by an actual solution.
  obtain ⟨v, v0, hv, he⟩ := recur T P 0 k p0 pass early
  obtain ⟨x, hx, hr⟩ := h.circuit_exists wk (fun i => (hv i).1) (fun i => (hv i).2) he
  unfold ret
  refine Classical.epsilon_spec
    (show ∃ x, p.IsRun (.ofForce f) x ∧ ∃ a, p.Same (Iic a) x 0 from ?_)
  -- Check past vanishing by uniqueness from the relevant seam.
  refine ⟨x, hx, k*p.L, by_instants ?_⟩
  intro t (ht : t ≤ k*p.L)
  obtain ⟨i, hi, hi'⟩ := h.floor_time t
  have hik : (i : ℝ) < k := (mul_lt_mul_iff_of_pos_right h.stage.pos).mp
    ((sub_pos.mp hi).trans_le ht)
  have e := hr i
  rw [v0 i (by exact_mod_cast hik.le)] at e
  exact h.agree_now hx.lin (h.lin_zero _) (early_lab hf ha (ht.trans (sub_pos.mp hk).le))
    hi hi' e (h.reads_zero _)

private theorem ret_past (hf : Retarded c f)
    (hy : p.Lin univ (.ofForce g) y) (h0 : ∃ a, p.Same (Iic a) y 0)
    (he : EqOn f g (p.lab (Iic a))) : p.Same (Iic a) (p.ret f) y := by
  obtain ⟨hx, t, hx'⟩ := h.ret_spec hf
  obtain ⟨s, hy'⟩ := h0
  exact h.past_unique hx hy
    ((hx'.mono (Iic_subset_Iic.mpr (min_le_left t s))).trans
      (hy'.symm.mono (Iic_subset_Iic.mpr (min_le_right t s)))) he

theorem ret_run (hf : Retarded c f) : p.IsRun (.ofForce f) (p.ret f) :=
  (h.ret_spec hf).1

theorem ret_start (hf : Retarded c f) (ha : During (Ici a) f) :
    p.Same (Iic a) (p.ret f) 0 :=
  h.ret_past hf (h.lin_zero _) ⟨a, .refl _⟩ (early_lab hf ha le_rfl)

theorem ret_unique (hf : Retarded c f)
    (hx : p.Lin univ (.ofForce f) x) (h0 : ∃ a, p.Same (Iic a) x 0) :
    p.Same univ (p.ret f) x :=
  by_instants fun t _ => (h.ret_past (a := t) hf hx h0 fun _ _ => rfl).mono
    (singleton_subset_iff.mpr self_mem_Iic)

theorem ret_congr (hf : Retarded c f) (hg : Retarded c g) :
    EqOn f g (p.lab (Iic a)) → p.Same (Iic a) (p.ret f) (p.ret g) :=
  h.ret_past hf (h.ret_run hg).lin (h.ret_spec hg).2

theorem ret_echo (hf : Retarded c f) (i : ℤ) :
    p.Same univ ((p.ret f).shift (i*p.L)) (p.ret (ER.shift (i*p.L) f)) := by
  apply Same.symm
  refine h.ret_unique (hf.shift _) (h.shift_lin (h.ret_run hf).lin i _) ?_
  obtain ⟨a, ha⟩ := (h.ret_spec hf).2
  refine ⟨a-i*p.L, fun _ ht => ha.slots (show _ ≤ a from le_sub_iff_add_le.mp ht), ?_⟩
  intro z hz
  obtain ⟨hz, ht⟩ := (Charts.lab _).mp hz
  apply ha.g ((Charts.lab _).mpr
    ⟨(h.solves.charts.domain_shift h.stage i).mpr hz,
      show z 0 + _ ≤ a from le_sub_iff_add_le.mp ht⟩)

theorem line_add (hx : p.Lin univ (.ofForce f) x) (hy : p.Lin univ (.ofForce g) y) :
    p.Lin univ (.ofForce (f+g)) (x+y) :=
  (hx.add hy h (p.canRead_univ _)).change_feed (show (0 : Speed ℝ)+0 = 0 from add_zero _)
    (fun _ _ => rfl)

theorem line_smul (hx : p.Lin univ (.ofForce f) x) (r : ℝ) :
    p.Lin univ (.ofForce (r • f)) (r • x) :=
  (hx.smul h (p.canRead_univ _) r).change_feed
    (show r • (0 : Speed ℝ) = 0 from smul_zero _) (fun _ _ => rfl)

theorem ret_add (hf : Retarded c f) (hg : Retarded c g) :
    p.Same univ (p.ret (f + g)) (p.ret f + p.ret g) := by
  obtain ⟨hx, t, hx'⟩ := h.ret_spec hf
  obtain ⟨hy, s, hy'⟩ := h.ret_spec hg
  refine h.ret_unique (hf.add hg) (h.line_add hx.lin hy.lin) ⟨min t s, ?_⟩
  simpa using (hx'.mono (Iic_subset_Iic.mpr (min_le_left t s))).add
    (hy'.mono (Iic_subset_Iic.mpr (min_le_right t s)))

theorem ret_smul (hf : Retarded c f) (r : ℝ) :
    p.Same univ (p.ret (r • f)) (r • p.ret f) := by
  obtain ⟨hx, t, hx'⟩ := h.ret_spec hf
  exact h.ret_unique (hf.smul r) (h.line_smul hx.lin r) ⟨t, by simpa using hx'.smul r⟩

/-! ## Whole-line unstable continuations -/

omit h [c.Ready] in
private theorem unstep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) (i : ℤ) (x : E) : (A ^ (-(i+1))) (A x) = (A ^ (-i)) x := by
  rw [show -i = -(i+1) + 1 by omega, ZEcho.add, zpow_one]

theorem continued_spec (b : p.Unstable) :
    p.IsRun 0 (p.continued b) ∧
      ∀ i : ℤ, p.linState 0 (p.continued b) (i*p.L) = ((p.act ^ i) b).val.val := by
  let z (i : ℤ) := (p.act ^ i) b
  have wk : p.Admits (work c) (.ofForce 0) := Admits.zero
  have hr (i) : (z i).val.val.Real :=
    RealSpace.real ⟨(z i).val, (z i).property.1⟩
  have he (i : ℤ) :
      p.stepR (.ofForce (ER.shift (i*p.L) 0)) (z i).val.val = (z (i+1)).val.val := by
    have e : z (i+1) = p.act (z i) := ZEcho.succ ..
    rw [e, h.act_val, h.mono_val work_working]; rfl
  obtain ⟨x, hx, hv⟩ := h.circuit_exists wk (fun i => (z i).val.property) hr he
  unfold continued
  refine Classical.epsilon_spec
    (show ∃ x, p.IsRun 0 x ∧ ∀ i : ℤ, p.linState 0 x (i*p.L) = (z i).val.val from
      ⟨x, hx, fun i => h.reads_encode five_work (hv i)⟩)

theorem reads_continued (b : p.Unstable) (i : ℤ) :
    p.Reads (work c) (p.continued b) (i*p.L) (((p.act ^ i) b).val.val) := by
  rw [← (h.continued_spec b).2]
  exact h.reads_work (f := 0) (h.continued_spec b).1 _

theorem continued_unique {b : p.Unstable} (hx : p.Lin univ 0 x)
    (hv : ∀ i : ℤ, p.Reads (work c) x (i*p.L) (((p.act ^ i) b).val.val)) :
    p.Same univ (p.continued b) x := by
  refine by_instants fun t _ => ?_
  obtain ⟨i, hi, hi'⟩ := h.floor_time t
  exact h.agree_now (f := 0) (g := 0) (h.continued_spec b).1.lin hx (fun _ _ => rfl) hi hi'
    (h.reads_continued b i) (hv i)

theorem continued_echo (b : p.Unstable) (i : ℤ) :
    p.Same univ ((p.continued b).shift (i*p.L)) (p.continued ((p.act ^ i) b)) := by
  refine Same.symm (h.continued_unique
    ((h.continued_spec b).1.lin.shift h i fun _ _ => mem_univ _) ?_)
  intro j
  rw [h.reads_shift]
  simpa only [Int.cast_add, add_mul, ZEcho.add] using h.reads_continued b (j+i)

theorem continued_add (a b : p.Unstable) :
    p.Same univ (p.continued (a+b)) (p.continued a + p.continued b) := by
  have x := (h.continued_spec a).1.lin
  have y := (h.continued_spec b).1.lin
  have z := x.add y h (p.canRead_univ _)
  rw [add_zero] at z
  apply h.continued_unique z
  intro i
  rw [map_add]
  exact h.reads_add five_work (mem_univ _) x.reg y.reg
    (h.reads_continued a i) (h.reads_continued b i)

theorem continued_smul (r : ℝ) (b : p.Unstable) :
    p.Same univ (p.continued (r • b)) (r • p.continued b) := by
  have x := (h.continued_spec b).1.lin
  have z := x.smul h (p.canRead_univ _) r
  rw [smul_zero] at z
  apply h.continued_unique z
  intro i
  rw [map_smul, Submodule.coe_smul_of_tower, HScale.Space.val_smul_real]
  exact h.reads_smul five_work (mem_univ _) x.reg (h.reads_continued b i) r

/-! ## Kicks and unstable projection -/

theorem part_add (hv : v.Has (work c)) (hw : w.Has (work c)) :
    p.part (v+w) = p.part v + p.part w := by
  let v' : Space c (work c) := ⟨v, hv⟩
  let w' : Space c (work c) := ⟨w, hw⟩
  change p.part (v'+w').val = p.part v'.val + p.part w'.val
  rw [h.part_val, h.part_val, h.part_val, map_add]

theorem part_smul (hv : v.Has (work c)) (r : ℝ) : p.part (r • v) = r • p.part v := by
  let v' : Space c (work c) := ⟨v, hv⟩
  change p.part (_ • v'.val) = _ • p.part v'.val
  rw [← HScale.Space.val_smul_real, h.part_val, h.part_val, map_smul]

theorem part_zero : p.part 0 = 0 :=
  (h.part_val 0).trans (map_zero p.take)

theorem part_step (hv : v.Has (work c)) (hf : p.Admits (work c) (.ofForce f)) :
    p.part (p.stepR (.ofForce f) v) = p.act (p.part v) + p.kick f := by
  change p.part (p.prop false 0 p.L _ v) = _
  have hw := h.window false
  have hp := h.stage.pos.le
  have h0 := (h.reads_zero (k := work c) 0).has
  rw [h.prop_split work_working hw hp hf.ofReal hv, add_comm,
    h.part_add (h.prop_has work_working hw hp .zero hv)
      (h.prop_has work_working hw hp hf.ofReal h0)]
  rw [← h.part_mon hv]; rfl

theorem kick_block (hf : Retarded c f)
    (hx : p.Lin p.block (.ofForce f) x)
    (hv : (p.linSnap 0 x 0).Has (p.slice 0) (work c)) :
    p.seamU x 1 = p.act (p.seamU x 0) + p.kick f := by
  have hf' := armed_work (p := p) hf.bounded
  have hv' := h.stage.holds_encode five_work hv
  have hr := h.circuit_block work_working hx hf' hv' (right_mem_Icc.mpr h.stage.pos.le)
  unfold seamU
  rw [Int.cast_one, one_mul, Int.cast_zero, zero_mul, h.reads_encode five_work hr]
  exact h.part_step hv'.has hf'

theorem drives {f : Tensor ℝ} (hx : p.Lin univ (.ofForce f) x)
    (hf : p.Admits (work c) (.ofForce f))
    (hv : ∀ i : ℤ, p.Reads (work c) x (i*p.L) (p.linState 0 x (i*p.L))) :
    p.FollowsKicks f (p.seamU x) := by
  intro i
  have hr := h.circuit_echo work_working hx hf (hv i) (right_mem_Icc.mpr h.stage.pos.le)
  unfold seamU
  rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm,
    h.reads_encode five_work hr]
  exact h.part_step (hv i).has (hf.shift _)

theorem seam (hf : Retarded c f) (i : ℤ) :
    p.seamU (p.ret f) (i+1) =
      p.act (p.seamU (p.ret f) i) + p.kick (ER.shift (i*p.L) f) :=
  let hx := h.ret_run hf
  h.drives hx.lin (armed_work hf.bounded) (fun _ => h.reads_work hx _) i

private theorem seam_one (hf : Retarded c f) :
    p.seamU (p.ret f) 1 = p.act (p.seamU (p.ret f) 0) + p.kick f :=
  h.kick_block hf ((h.ret_run hf).lin.mono (subset_univ _)) ((h.ret_run hf).has _)

theorem kick_congr (hf : Retarded c f) (hg : Retarded c g)
    (he : EqOn f g (p.lab p.block)) : p.kick f = p.kick g :=
  add_left_cancel ((h.seam_one hf).symm.trans (h.kick_block hg
    (((h.ret_run hf).lin.mono (subset_univ _)).change_feed rfl he) ((h.ret_run hf).has _)))

private theorem seam_of (hf : Retarded c f)
    (hx : p.Reg univ c.W x) (he : p.Same (Iic (i*p.L)) x (p.ret f))
    (hv : p.Reads (work c) x (i*p.L) v) :
    p.seamU (p.ret f) i = p.part v :=
  congrArg p.part (h.reads_encode five_work (h.reads_past hx (h.ret_run hf).reg he hv))

theorem seam_congr (hf : Retarded c f) (hg : Retarded c g)
    (he : EqOn f g (p.lab (Iic (i*p.L)))) :
    p.seamU (p.ret f) i = p.seamU (p.ret g) i :=
  h.seam_of hf (h.ret_run hg).reg (h.ret_congr hf hg he).symm (h.reads_work (h.ret_run hg) _)

theorem seam_early (hf : Retarded c f) (ha : During (Ici (i*p.L)) f) :
    p.seamU (p.ret f) i = 0 :=
  (h.seam_of hf .zero (h.ret_start hf ha).symm (h.reads_zero _)).trans h.part_zero

theorem seam_add (hf : Retarded c f) (hg : Retarded c g) (i : ℤ) :
    p.seamU (p.ret (f + g)) i = p.seamU (p.ret f) i + p.seamU (p.ret g) i := by
  have x := h.ret_run hf
  have y := h.ret_run hg
  have hv := h.reads_work x (i*p.L)
  have hw := h.reads_work y (i*p.L)
  exact (h.seam_of (hf.add hg) (x.reg.add y.reg)
    ((h.ret_add hf hg).symm.mono (subset_univ _))
    (h.reads_add five_work (mem_univ _) x.reg y.reg hv hw)).trans (h.part_add hv.has hw.has)

theorem seam_smul (hf : Retarded c f) (r : ℝ) (i : ℤ) :
    p.seamU (p.ret (r • f)) i = r • p.seamU (p.ret f) i := by
  have x := h.ret_run hf
  have hv := h.reads_work x (i*p.L)
  exact (h.seam_of (hf.smul r) (x.reg.smul r)
    ((h.ret_smul hf r).symm.mono (subset_univ _))
    (h.reads_smul five_work (mem_univ _) x.reg hv r)).trans (h.part_smul hv.has r)

theorem seam_echo (hf : Retarded c f) (i j : ℤ) :
    p.seamU (p.ret (ER.shift (j*p.L) f)) i = p.seamU (p.ret f) (i+j) := by
  have x := h.ret_run hf
  apply h.seam_of (hf.shift _) ((h.shift_lin x.lin j _).reg)
    ((h.ret_echo hf j).mono (subset_univ _))
  rw [h.reads_shift, Int.cast_add, add_mul]
  exact h.reads_work x _

private theorem kick_via_ret (hf : Retarded c f) :
    p.kick f = p.seamU (p.ret f) 1 - p.act (p.seamU (p.ret f) 0) :=
  eq_sub_of_add_eq' (h.seam_one hf).symm

theorem kick_add (hf : Retarded c f) (hg : Retarded c g) :
    p.kick (f + g) = p.kick f + p.kick g := by
  simp only [h.kick_via_ret hf, h.kick_via_ret hg, h.kick_via_ret (hf.add hg),
    h.seam_add hf hg, map_add, add_sub_add_comm]

theorem kick_smul (hf : Retarded c f) (r : ℝ) :
    p.kick (r • f) = r • p.kick f := by
  simp only [h.kick_via_ret hf, h.kick_via_ret (hf.smul _),
    h.seam_smul hf, map_smul, smul_sub]

theorem kick_zero : p.kick 0 = 0 := by
  simpa using h.kick_smul (f := 0) .zero 0

/-! ## The unstable output for a transient force -/

/-- Once forcing stops, the seam read already gives the eventual answer. -/
private theorem coeff_stop (hf : Retarded c f) (ha : During (Iic (i*p.L)) f) :
    p.coeff (p.ret f) i = p.retU f := by
  have next (j : ℤ) (hj : i ≤ j) : p.coeff (p.ret f) (j+1) = p.coeff (p.ret f) j := by
    have he : EqOn (ER.shift (j*p.L) f) 0 (p.lab p.block) := by
      intro z hz
      apply force_end hf ha
      rw [compl_Iic, closure_Ioi]
      change i*p.L ≤ z 0 + j*p.L
      exact (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj) h.stage.pos.le).trans
        (le_add_of_nonneg_left ((Charts.lab _).mp hz).2.1)
    change (p.act ^ (-(j+1))) (p.seamU _ _) = (p.act ^ (-j)) (p.seamU _ _)
    simp only [h.seam hf j, h.kick_congr (hf.shift _) .zero he, h.kick_zero,
      add_zero, unstep]
  have e : ∀ᶠ j : ℤ in atTop, p.coeff (p.ret f) j = p.coeff (p.ret f) i := by
    filter_upwards [eventually_ge_atTop i] with j hj
    induction j, hj using Int.leInduction with
    | base => rfl
    | succ j hj ih => exact (next j hj).trans ih
  have e' := Classical.epsilon_spec
    (show ∃ b, ∀ᶠ j : ℤ in atTop, p.coeff (p.ret f) j = b from ⟨_, e⟩)
  obtain ⟨j, hj, hj'⟩ := (e.and e').exists
  exact hj.symm.trans hj'

theorem seam_late (hf : Retarded c f) (ha : During (Iic (i*p.L)) f) :
    p.seamU (p.ret f) i = (p.act ^ i) (p.retU f) := by
  simp only [← h.coeff_stop hf ha, coeff, seamU, ZEcho.cancel]

theorem seam_eventually (hf : Transient c f) :
    ∀ᶠ i : ℤ in atTop, p.seamU (p.ret f) i = (p.act ^ i) (p.retU f) := by
  obtain ⟨a, ha⟩ := hf.stop
  filter_upwards [eventually_ge_atTop ⌈a/p.L⌉] with i hi
  exact h.seam_late hf.toRetarded (ha.mono (Iic_subset_Iic.mpr
    ((div_le_iff₀ h.stage.pos).mp (Int.ceil_le.mp hi))))

theorem retU_eq (hf : Transient c f) {b : p.Unstable}
    (he : ∀ᶠ i : ℤ in atTop, p.seamU (p.ret f) i = (p.act ^ i) b) :
    p.retU f = b := by
  obtain ⟨i, h₁, h₂⟩ := ((h.seam_eventually hf).and he).exists
  exact (p.act ^ i).injective (h₁.symm.trans h₂)

theorem retU_echo (hf : Transient c f) (j : ℤ) :
    p.retU (ER.shift (j*p.L) f) = (p.act ^ j) (p.retU f) := by
  apply h.retU_eq (hf.shift _)
  refine ((tendsto_atTop_add_const_right _ j tendsto_id).eventually
    (h.seam_eventually hf)).mono fun i hi => ?_
  exact ((h.seam_echo hf.toRetarded i j).trans hi).trans (ZEcho.add ..)

theorem retU_add (hf : Transient c f) (hg : Transient c g) :
    p.retU (f+g) = p.retU f + p.retU g := by
  apply h.retU_eq (hf.add hg)
  filter_upwards [h.seam_eventually hf, h.seam_eventually hg] with i hi hi'
  simp only [h.seam_add hf.toRetarded hg.toRetarded, hi, hi', map_add]

theorem retU_smul (hf : Transient c f) (r : ℝ) :
    p.retU (r • f) = r • p.retU f := by
  apply h.retU_eq (hf.smul r)
  filter_upwards [h.seam_eventually hf] with i hi
  simp only [h.seam_smul hf.toRetarded, hi, map_smul]

theorem retU_congr (hf : Transient c f) (hg : Transient c g)
    (he : EqOn f g p.domain) : p.retU f = p.retU g := by
  apply h.retU_eq hf
  filter_upwards [h.seam_eventually hg] with i hi
  exact (h.seam_congr hf.toRetarded hg.toRetarded
    (he.mono fun _ hx => ((Charts.lab _).mp hx).1)).trans hi

theorem retU_zero_of_end (hf : Transient c f) (he : p.Same (Ioi a) (p.ret f) 0) :
    p.retU f = 0 := by
  apply h.retU_eq hf
  filter_upwards [eventually_gt_atTop ⌊a/p.L⌋] with i hi
  have hlt := (div_lt_iff₀ h.stage.pos).mp (Int.floor_lt.mp hi)
  have hs : Icc (i*p.L) (i*p.L+1) ⊆ Ioi a := fun _ hz => hlt.trans_le hz.1
  have hw := h.ret_run hf.toRetarded
  have hr := h.reads_same (lt_add_one _) .zero (hw.reg.mono (subset_univ _)) (he.symm.mono hs)
    (left_mem_Icc.mpr (lt_add_one _).le) (h.reads_zero (k := work c) _)
  simp only [map_zero, seamU, h.reads_encode five_work hr, h.part_zero]

/-! ## Finite cost bounds -/

theorem part_bound {r} (hv : v.Bd (work c) r) : ‖p.part v‖ ≤ ‖p.take‖ * r := by
  let x : Space c (work c) := ⟨v, hv.has⟩
  change ‖p.part x.val‖ ≤ _
  rw [h.part_val]
  exact p.take.le_of_opNorm_le_of_le le_rfl hv.norm_le

omit h [c.Ready] in
theorem force_bound {f : Tensor ℝ} {k : ℕ} {r : ℝ} {B} (hf : CBd k f r) :
    Feed.Bound c B k r (.ofForce f) := by
  have h0 : Feed.Bound c B k r (0 : Feed ℝ) := Feed.Bound.zero.mono hf.nonneg
  exact ⟨h0.speed, h0.support, h0.profile, hf⟩

/-- Cost of a unit-block impulse in a working norm. -/
theorem impulse_cost (hk : Working c k) : ∃ C : ℝ, ∀ {f M}, CBd (k+500) f M →
    (p.stepR (.ofForce f) 0).Bd k (C*M) := by
  obtain ⟨C, -, hC⟩ := h.cost .empty hk (move := false) (by simp)
  refine ⟨C, fun {f M} hf => ?_⟩
  have wf := (armed (p := p) ⟨_, hf⟩).ofReal
  exact (hC false 0 p.L (h.window _) h.stage.pos.le _ 0 M
    ⟨wf.1.toReg, wf.2.toReg⟩ (fun _ => rfl) (force_bound hf).ofReal
    (((level c).bd_zero _).mono hf.nonneg)).1

theorem kick_bound : ∃ C : ℝ, ∀ {f M}, CBd (c.r + 1000) f M → ‖p.kick f‖ ≤ C * M := by
  obtain ⟨C, hC⟩ := h.impulse_cost work_working
  refine ⟨‖p.take‖ * C, fun hf => ?_⟩
  rw [mul_assoc]
  exact h.part_bound (hC (hf.lower (by unfold work; omega)))

/-- Forward, over a fixed number of echoes. -/
theorem kick_span (n : ℕ) :
    ∃ K : ℝ, ∀ {f b M}, p.FollowsKicks f b → CBd (c.r+1000) f M →
      ∀ i, ‖b (i+n)‖ ≤ K * (M + ‖b i‖) := by
  obtain ⟨A, hA⟩ := h.kick_bound
  induction n with
  | zero =>
    refine ⟨1, fun _ hf i => ?_⟩
    rw [Nat.cast_zero, add_zero, one_mul]
    exact le_add_of_nonneg_left hf.nonneg
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    let B := p.act.toContinuousLinearMap
    refine ⟨‖B‖ * K + A, fun hb hf i => ?_⟩
    rw [Nat.cast_succ, ← add_assoc, hb, add_mul, mul_assoc]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · exact B.le_of_opNorm_le_of_le le_rfl (hK hb hf i)
    · exact hA ((hf.translate _).mono (le_add_of_nonneg_right (norm_nonneg _)))

theorem ret_seam_bound (a T : ℝ) : ∃ C : ℝ, ∀ {f M}, CBd (c.r+1000) f M →
    During (Ici a) f → ∀ i : ℤ, i*p.L ≤ T → ‖p.seamU (p.ret f) i‖ ≤ C*M := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T-a)/p.L)
  obtain ⟨C, hC⟩ := h.kick_span n
  refine ⟨C, fun {f M} hf ha i hi => ?_⟩
  have hr : Retarded c f := ⟨⟨_, hf⟩, a, ha⟩
  have ht : ((i-n : ℤ) : ℝ)*p.L ≤ a := by
    rw [Int.cast_sub, Int.cast_natCast, sub_mul, sub_le_iff_le_add]
    exact hi.trans (sub_le_iff_le_add'.mp ((div_le_iff₀ h.stage.pos).mp hn.le))
  simpa only [sub_add_cancel, h.seam_early hr (ha.mono (Ici_subset_Ici.mpr ht)),
    norm_zero, add_zero] using hC (h.seam hr) hf (i-n)

theorem retU_bound (a b : ℝ) : ∃ C : ℝ, ∀ {f M}, CBd (c.r + 1000) f M →
    During (Icc a b) f → ‖p.retU f‖ ≤ C * M := by
  let j := ⌈b/p.L⌉
  have hj : b ≤ j*p.L := (div_le_iff₀ h.stage.pos).mp (Int.le_ceil _)
  obtain ⟨K, hK⟩ := h.ret_seam_bound a (j*p.L)
  let B := (p.act ^ (-j)).toContinuousLinearMap
  refine ⟨‖B‖ * K, fun {f M} hf hd => ?_⟩
  have hr := (Transient.of_during hf hd).toRetarded
  have ha := hK hf (hd.mono Icc_subset_Ici_self) j le_rfl
  have late : During (Iic (j*p.L)) f := hd.mono fun _ hx => hx.2.trans hj
  rw [← h.coeff_stop hr late, mul_assoc]
  exact B.le_of_opNorm_le_of_le le_rfl ha

end Host

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
