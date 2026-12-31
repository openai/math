module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraGlobal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIConeDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.Support
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair

/-!
# Building the harness

Construction of the path Hamiltonian and the order-zero substitute.

* Spatial lift / `Gear` (instantaneity, spatial symbolic control,
  and spacetime estimates).
* Symmetrizer.
* Symbol algebra: sampling and division.
* Symbol estimates.
* Assembly: Hamiltonian; substitute.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix FilterAll RealArith

open Ultra Micro RM
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "WOp" => COp WaveIx WaveIx
local notation "Slice" => SOp WaveIx WaveIx
local notation "Data" => SpatialSym WaveIx WaveIx

/-! ## Exact slices -/

section
variable [Period] [TimeAPI]

theorem local_tt [JointAPI] : LocalTime projectTT (fun _ => sprojectTT) :=
  LocalTime.const (rowFin_jointDegree _) (colFin_jointDegree _)

theorem local_reflect [JointAPI] (r : Reflection) :
    LocalTime (reflectWave r) (fun _ => sreflectWave r) :=
  LocalTime.const (rowFin_sreflectWave _) (colFin_sreflectWave _)

variable {Z : WOp} {S : ℝ → Slice}

theorem Narrow.slice (hn : Narrow Z) (hs : LocalTime Z S) (t : ℝ) : SliceNarrow (S t) := by
  intro q p h
  obtain ⟨k, hk⟩ := (hs.support q p).mp ⟨t, h⟩
  rw [fiberBlock_get] at hk
  have e := hn.entry hk
  exact ⟨e.1, e.2.1⟩

variable [JointAPI]

theorem Strapped.slice_tt (hz : Strapped true Z) (hs : LocalTime Z S) (t : ℝ) :
    S t ⊚ sprojectTT = S t :=
  ((hs.mul local_tt).iff_eq hs).mp (hz.image rfl) t

theorem Strapped.to_exact [BaseAPI] {d : Bool} (hz : Strapped d Z) (hb : Balanced Z)
    (hn : Narrow Z) (hs : LocalTime Z S) : Exact Z S where
  dag := hz.dag
  tt := hz.tt
  sense := hz.sense
  bar := hb.bar
  reflect := hb.reflect
  narrow := hn
  localTime := hs
  sdag := (hs.dag.iff_eq hs).mp hz.dag
  stt := ((hs.mul local_tt).iff_eq (local_tt.mul hs)).mp hz.tt
  sbar := (hs.cbar.iff_eq hs).mp hb.bar
  sreflect r :=
    ((hs.mul (local_reflect r)).iff_eq ((local_reflect r).mul hs)).mp (hb.reflect r)
  snarrow := hn.slice hs

end

/-! ## Gears -/

section
variable [HPeriod]

/-- Gearing: local time and spatial Roll of order `m`. -/
structure Gear (A : Hy ℝ) (m : ℝ) (k : ℕ) (X : Hy WOp) (a : Hy Data) : Prop where
  localTime : Ev (LocalTime X (readSlice X))
  roll (t : Hy ℝ) : Roll .base A m k (readSlice X t) (fun q => a (t, q))

variable {A B : Hy ℝ} {m n : ℝ} {k : ℕ} {X Y : Hy WOp} {a b : Hy Data}

namespace Gear
variable [SpatAPI]

theorem mono (hx : Gear A m k X a) (h : A ≲[.base] B) : Gear B m k X a where
  localTime := hx.localTime
  roll t := (hx.roll t).mono h

theorem congr_sym (hx : Gear A m k X a) (h : Ev (∀ x ξ, ξ ≠ 0 → a x ξ = b x ξ)) :
    Gear A m k X b where
  localTime := hx.localTime
  roll t := (hx.roll t).congr (.of_forall rfl) (h.mono fun h' q => h' (t, q))

variable [TimeAPI]

theorem of_slices (S : Hy (ℝ → Slice)) (hl : Ev (LocalTime X S))
    (hr : ∀ t : Hy ℝ, Roll .base A m k (S t) (fun q => a (t, q))) :
    Gear A m k X a where
  localTime := hl.mono fun h => h.read.symm ▸ h
  roll t := (hr t).congr (hl.mono fun h => congrFun h.read.symm t) (.of_forall fun _ _ _ => rfl)

theorem add (hx : Gear A m k X a) (hy : Gear A m k Y b) : Gear A m k (X + Y) (a + b) :=
  of_slices (fun t => readSlice X t + readSlice Y t)
    (filter_all _ => (¡hx.localTime).add ¡hy.localTime)
    (fun t => (hx.roll t).add (hy.roll t))

theorem sub (hx : Gear A m k X a) (hy : Gear A m k Y b) : Gear A m k (X - Y) (a - b) :=
  of_slices (fun t => readSlice X t - readSlice Y t)
    (filter_all _ => (¡hx.localTime).sub ¡hy.localTime)
    (fun t => (hx.roll t).sub (hy.roll t))

theorem smul (hx : Gear A m k X a) (c : ℂ) : Gear A m k (c • X) (c • a) :=
  of_slices (fun t => c • readSlice X t)
    (filter_all _ => (¡hx.localTime).smul c)
    (fun t => ((hx.roll t).smul c).mono (Budget.base.of_bound (.const_mul _ .rfl)))

theorem avg (hx : Gear A m k X a) (hy : Gear A m k Y b) :
    Gear A m k (avg X Y) (avg a b) :=
  (hx.add hy).smul _

theorem zero : Gear A m k 0 0 :=
  of_slices (fun _ => 0) (.of_forall .zero) (fun _ => Roll.zero)

theorem one : Gear 1 0 k 1 (fun _ _ => 1) :=
  of_slices (fun _ => 1) (.of_forall .one) (fun _ => Roll.one)

theorem dag (hx : Gear A m k X a) : Gear A m k X† (fun x ξ => (a x ξ)ᴴ) :=
  of_slices (fun t => (readSlice X t)†)
    (filter_all _ => (¡hx.localTime).dag)
    (fun t => (hx.roll t).dag)

theorem mul (hx : Gear A m k X a) (hy : Gear B n k Y b) :
    Gear (A * B) (m + n) k (X ⊚ Y) (fun x ξ => a x ξ * b x ξ) :=
  of_slices (fun t => readSlice X t ⊚ readSlice Y t)
    (filter_all _ => (¡hx.localTime).mul ¡hy.localTime)
    (fun t => (hx.roll t).mul (hy.roll t))

theorem mul_left (hx : Gear A m k X a) (hy : Gear 1 0 k Y b) :
    Gear A m k (X ⊚ Y) (fun x ξ => a x ξ * b x ξ) := by
  simpa only [mul_one, add_zero] using hx.mul hy

theorem mul_right (hx : Gear 1 0 k X a) (hy : Gear B n k Y b) :
    Gear B n k (X ⊚ Y) (fun x ξ => a x ξ * b x ξ) := by
  simpa only [one_mul, zero_add] using hx.mul hy

theorem sum {ι : Type*} (s : Finset ι) (Z : Hy (ι → WOp)) (g : Hy (ι → Data))
    (h : ∀ i ∈ s, Gear A m k (Z i) (g i)) :
    Gear A m k (∑ i ∈ s, Z i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable [JointAPI]

theorem wave : Gear 1 1 k waveOp (fun _ ξ => rad ξ • 1) := by
  let T : Slice := RM.sp fun _ n => n
  refine of_slices (fun _ => T) (.of_forall ?_) (fun _ => roll_sp_n)
  rw [waveOp, csp]
  refine LocalTime.const ?_ ?_
  · joint_norm; exact rowFin_jointDegree _
  · joint_norm; exact colFin_jointDegree _

theorem tt : Gear 1 0 k projectTT (fun _ => ttMat) :=
  of_slices (fun _ => sprojectTT) (.of_forall local_tt) (fun _ => roll_sprojectTT)

omit [HPeriod] [SpatAPI] [TimeAPI] [JointAPI] in
theorem sense_eq (s : Sense) :
    senseCut s = csp fun u _ _ => if u = s then 1 else 0 := by
  unfold senseCut spectralCut
  congr 1
  funext u _ _
  split <;> rfl

theorem sense (s : Sense) : Gear 1 0 k (senseCut s) (fun _ _ => senseMat s) := by
  let T := RM.sp fun u _ => if u = s then 1 else 0
  refine of_slices (fun _ => T) (.of_forall ?_) (fun _ => roll_sp_sense _)
  rw [sense_eq, csp]
  refine LocalTime.const ?_ ?_
  · joint_norm; exact rowFin_jointDegree _
  · joint_norm; exact colFin_jointDegree _

end Gear

/-! ## Compression -/

/-- Symbol of `band`. -/
def bandMat (i : Sense × Bool) (ξ : V 3) : Matrix WaveIx WaveIx ℂ :=
  senseMat i.1 * (if i.2 then ttMat ξ else 1 - ttMat ξ)

/-- Algebraic hypothesis on a symbol value: fixed by compression,
Hermitian. -/
def Compress (ttOnly : Bool) (ξ : V 3) (M : Matrix WaveIx WaveIx ℂ) : Prop :=
  (∑ i ∈ active ttOnly, bandMat i ξ * (M * bandMat i ξ)) = M ∧ Mᴴ = M

variable {ttOnly : Bool}

namespace Gear
variable [SpatAPI] [TimeAPI] [JointAPI]

theorem band (i : Sense × Bool) : Gear 1 0 k (band i) (fun _ => bandMat i) := by
  unfold Harness.band bandMat
  split
  · exact (sense _).mul_left tt
  · exact (sense _).mul_left (one.sub tt)

theorem clamp (hx : Gear A m k X a)
    (h : Ev (∀ x ξ, ξ ≠ 0 → Compress ttOnly ξ (a x ξ))) :
    Gear A m k (clamp ttOnly X) a := by
  let F : Hy (Sense × Bool → Data) :=
    fun i x ξ => bandMat i ξ * (a x ξ * bandMat i ξ)
  have hp : Gear A m k (pinch ttOnly X) a := by
    refine (Gear.sum _ _ F (fun i _ => (band i).mul_right (hx.mul_left (band i)))).congr_sym ?_
    filter_upwards [h] with _ hc
    intro x ξ hξ
    simp only [Finset.sum_apply]
    exact (hc x ξ hξ).1

  have hd : Gear A m k (pinch ttOnly X)† a :=
    hp.dag.congr_sym (h.mono fun hc _ _ hξ => (hc _ _ hξ).2)
  simpa only [Harness.clamp, avg_self] using hp.avg hd

end Gear

/-! ## Real/geometric flips -/

/-- Flipped spatial symbol. -/
def turnSpatial : Flip → Data → Data
  | .real, d => fun x ξ => barFiber (d x (-ξ))
  | .geo r, d => fun x ξ =>
      viaWave x.2 * d (r.map x) (Reflection.rot x.2 *ᵥ ξ) * viaWave (r.space x.2)

namespace Gear
variable [SpatAPI] [TimeAPI] [BaseAPI] [JointAPI]

theorem turn (hx : Gear A m k X a) (f : Flip) :
    Gear A m k (turn f X) (turnSpatial f a) := by
  cases f with
  | real =>
    exact of_slices (fun t => scbarMat (readSlice X t))
      (hx.localTime.mono fun h => h.cbar) (fun t => (hx.roll t).cbar)
  | geo r =>
    exact of_slices (fun t => sreflectWave r ⊚ readSlice X t ⊚ sreflectWave r)
      (hx.localTime.mono fun h => (local_reflect _).mul (h.mul (local_reflect _)))
      (fun t => (hx.roll t).reflectWave r)

theorem balance (hx : Gear A m k X a)
    (he : ∀ f, Ev (∀ x ξ, ξ ≠ 0 → turnSpatial f a x ξ = a x ξ)) :
    Gear A m k (balance X) a := by
  refine balance_induct (fun Y => Gear A m k Y a) ?_ ?_ hx
  · intro _ _ hu hv
    simpa only [avg_self] using hu.avg hv
  · exact fun hu f => (hu.turn f).congr_sym (he f)

theorem balance_exists (hx : Gear A m k X a) :
    ∃ b : Hy Data, Gear A m k (Harness.balance X) b := by
  refine balance_induct (fun Y => ∃ b : Hy Data, Gear A m k Y b) ?_ ?_ ⟨_, hx⟩
  · rintro _ _ ⟨_, hu⟩ ⟨_, hv⟩
    exact ⟨_, hu.avg hv⟩
  · rintro _ ⟨_, hu⟩ f
    exact ⟨_, hu.turn f⟩

end Gear

/-! ## Spacetime estimates -/

theorem Gear.omb [TimeAPI] [SpatAPI] (hx : Gear A m k X a) : OMB .base (cspat m) 1 X A := by
  -- Uniform bound on the slices.
  obtain ⟨d, hd, _, hb⟩ := (opGauge_evValid (spat m) 1).uniform_const
    (R := Budget.base.Bound) (fun _ => True) (fun t => (readSlice X t).run) A
    (fun t _ => by
      have hr : OMB .base (spat m) 1 (readSlice X t) A := by
        simpa only [zero_add, SobWt.zero] using (hx.roll t).omb 0
      exact hr)
  refine ⟨d, ?_, hd⟩
  filter_upwards [hx.localTime, hb] with _ hl ht
  have hi := hl.mbd_spat_iff m 0 d
  rw [SobWt.zero, SobWt.zero] at hi
  exact hi.mpr fun t => ht t trivial

omit [HPeriod] in
theorem ratio_pow (s : ℝ) {y x : ℝ} (hy : 0 < y) (hx : 0 < x)
    (h : y ≤ 2 * x ∧ x ≤ 2 * y) : y ^ s ≤ (2:ℝ) ^ |s| * x ^ s := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) hx.le]
    exact Real.rpow_le_rpow hy.le h.1 hs
  · have hm := Real.rpow_le_rpow_of_nonpos hx h.2 hs
    rw [Real.mul_rpow (by positivity) hy.le] at hm
    rw [abs_of_nonpos hs, Real.rpow_neg (by positivity)]
    exact (le_inv_mul_iff₀ (by positivity)).mpr hm

omit [HPeriod] in
theorem mbd_transfer [Period] {Z : WOp} (hn : Narrow Z)
    {d : ℝ} (hm : 0 ≤ m) (h : MBd (cspat m) 1 Z d) (s : ℝ) :
    MBd (full (s + m)) (full s) Z (d * (2:ℝ) ^ |s|) := by
  refine h.change (by positivity) ?_
  intro q p he
  rw [full_apply, full_apply, cspat_apply, Real.rpow_add (lam_pos _)]
  change _ / 1 ≤ _
  rw [div_one]
  apply (ratio_pow s (lam_pos _) (lam_pos _) (hn.lam_ratio he)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (slam_pos _) _)).mpr
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (slam_pos _).le (slam_le_lam _) hm)
    (Real.rpow_nonneg (lam_pos _).le _)

theorem Gear.shift [TimeAPI] [SpatAPI] (hx : Gear A m k X a) (hm : 0 ≤ m) (hn : Ev (Narrow X)) :
    Shift .base A m .F .F X where
  bound s := by
    obtain ⟨d, hd, hc⟩ := hx.omb
    refine ⟨d * (2:ℝ) ^ |s|, filter_all _ => mbd_transfer ¡hn hm ¡hd _, ?_⟩
    simp only [mul_comm _ ((2:ℝ) ^ |s|)]
    exact (Budget.base.of_bound (.const_mul _ .rfl)).trans hc

omit [HPeriod] in
theorem mbd_spread_inverse [JointAPI] :
    MBd 1 (cspat 1) (csp (fun _ _ n => (n : ℂ)⁻¹)) 3 := by
  rw [csp_eq]
  apply mbd_cjoint _ (by positivity)
  intro q p n _ _ h hd
  have hp : (1 : ℝ) ≤ waveFreq (S3.deg p.1.2) n := by exact_mod_cast one_le_waveFreq _ _
  rw [norm_inv, Complex.norm_natCast, cspat_apply, Real.rpow_one, slam, h, ← div_eq_mul_inv]
  change _ ≤ 3 * 1
  apply (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr
  rarith [hp, abs_le.mp (bridge_deg hd)]

theorem Gear.relative [TimeAPI] [SpatAPI] [JointAPI] (hx : Gear A 1 k X a)
    (hA : A ≺ 1) (c : ℝ) (hc : 0 < c) :
    Ev (MBd 1 1 (X ⊚ csp (fun _ _ n => (n : ℂ)⁻¹)) c) := by
  obtain ⟨d, hd, hb⟩ := hx.omb
  filter_upwards [hd, ((Budget.bound_base.mp hb).trans_strict hA).lt_mul
      (show 0 < c / 3 by positivity)] with _ he hm
  rw [abs_one, mul_one] at hm
  apply Bd.mono (MBd.mul he mbd_spread_inverse)
  rarith [(le_abs_self _).trans hm.le]

/-! ## Gloss

Existentially forgetting side completion choices, to manipulate
symbol-tagged operators directly.
-/

abbrev WSides := Bool → FSym WaveIx WaveIx
abbrev SpSides := Bool → Data

def Glossy (A : Hy ℝ) (m : ℝ) (k : ℕ) (X : Hy WOp) (σ : Hy WSides) : Prop :=
  ∃ Y : Hy (Bool → WOp), Glazed .base A m .F .F k X Y σ

namespace Glossy

variable {σ τ : Hy WSides}

theorem rough (hx : Glossy A m k X σ) : Rough .base A m .F .F X :=
  hx.elim fun _ h => h.rough

theorem symbol (hx : Glossy A m k X σ) (s : Bool) : Symbol .base A m (σ s) :=
  hx.elim fun _ h => (h.principal s).symbol

variable [SeamAPI]

theorem same {u : Hy (FSym WaveIx WaveIx)} (h : Principal .base A m X u) :
    Glossy A m k X (fun _ => u) :=
  ⟨_, .mk (.smooth_ff h.smooth) fun _ => h⟩

variable [SymbolAPI]

theorem congr (hx : Glossy A m k X σ) (he : Ev (X = Y))
    (hs : ∀ s : Bool, Ev (∀ q p, 1 < ‖p‖ → σ s q p = τ s q p)) :
    Glossy A m k Y τ := by
  obtain ⟨_, h⟩ := hx
  exact ⟨_, .mk (h.toSewn.congr he (.of_forall rfl))
    fun s => (h.principal s).congr (.of_forall rfl) (hs s)⟩

theorem congr_sym (hx : Glossy A m k X σ)
    (hs : ∀ s : Bool, Ev (∀ q p, 1 < ‖p‖ → σ s q p = τ s q p)) :
    Glossy A m k X τ := hx.congr (.of_forall rfl) hs

theorem adjust (hx : Glossy A m k X σ) {l : ℕ} (hA : A ≲[.base] B)
    (hm : m ≤ n) (hk : m - k ≤ n - l) : Glossy B n l X σ := by
  obtain ⟨_, h⟩ := hx
  exact ⟨_, .mk ((h.toSewn.weaken hm hk).mono hA) fun s => (h.principal s).adjust hA hm⟩

theorem mono (hx : Glossy A m k X σ) (hA : A ≲[.base] B) :
    Glossy B m k X σ := hx.adjust hA le_rfl le_rfl

theorem zero : Glossy A m k 0 0 := same Principal.zero

theorem dag (hx : Glossy A m k X σ) : Glossy A m k X† (fun s q p => (σ s q p)ᴴ) := by
  obtain ⟨_, h⟩ := hx
  exact ⟨_, .mk h.toSewn.dag fun s => (h.principal s).dag⟩

theorem add (hx : Glossy A m k X σ) (hy : Glossy A m k Y τ) :
    Glossy A m k (X + Y) (σ + τ) := by
  obtain ⟨_, h⟩ := hx
  obtain ⟨_, g⟩ := hy
  exact ⟨_, .mk (h.toSewn.add g.toSewn) fun s => (h.principal s).add (g.principal s)⟩

theorem smul (hx : Glossy A m k X σ) (c : ℂ) : Glossy A m k (c • X) (c • σ) := by
  obtain ⟨_, h⟩ := hx
  apply mono (A := ‖c‖ * A) _ (Budget.base.of_bound (.const_mul _ .rfl))
  exact ⟨_, .mk (h.toSewn.smul c) fun s => (h.principal s).smul c⟩

theorem sub (hx : Glossy A m k X σ) (hy : Glossy A m k Y τ) :
    Glossy A m k (X - Y) (σ - τ) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using hx.add (hy.smul (-1))

theorem avg (hx : Glossy A m k X σ) (hy : Glossy A m k Y τ) :
    Glossy A m k (avg X Y) (avg σ τ) := (hx.add hy).smul _

theorem avg_same (hx : Glossy A m k X σ) (hy : Glossy A m k Y σ) :
    Glossy A m k (Harness.avg X Y) σ := by simpa only [avg_self] using hx.avg hy

theorem mul (hx : Glossy A m k X σ) (hy : Glossy B n k Y τ) :
    Glossy (A * B) (m + n) k (X ⊚ Y) (σ * τ) := by
  obtain ⟨_, h⟩ := hx
  obtain ⟨_, g⟩ := hy
  exact ⟨_, .mk (h.toSewn.mul g.toSewn) fun s => (h.principal s).mul (g.principal s)⟩

theorem sum {ι : Type*} (s : Finset ι) (Z : Hy (ι → WOp)) (g : Hy (ι → WSides))
    (h : ∀ i ∈ s, Glossy A m k (Z i) (g i)) :
    Glossy A m k (∑ i ∈ s, Z i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Glossy

end

/-! ## (Finite) band algebra -/

abbrev WMat := Matrix WaveIx WaveIx ℂ

def w (p : V 4) : WMat := coneDiag 0.82 0.91 p

theorem diagCone (a b : ℝ) (p : V 4) :
    coneDiag a b p = senseDiag (fun s => coneSwitch a b s (-p 0) (rad (space p))) := by
  rw [senseDiag, coneDiag]

theorem cone_herm (a b : ℝ) (p : V 4) :
    (coneDiag a b p)ᴴ = coneDiag a b p := by
  ext i j
  by_cases h : i = j
  · subst j; simp [coneDiag]
  · simp [coneDiag, h, Ne.symm h]

theorem cone_dead (a b : ℝ) {p : V 4} (hp : space p = 0) : coneDiag a b p = 0 := by
  simp [coneDiag, coneSwitch, hp]

theorem senseMul (f g : Sense → ℂ) : senseDiag f * senseDiag g = senseDiag (f * g) := by
  simp only [senseDiag, Matrix.diagonal_mul_diagonal]
  rfl

theorem senseComm (f g : Sense → ℂ) :
    senseDiag f * senseDiag g = senseDiag g * senseDiag f := by
  rw [senseMul, senseMul, mul_comm f]

theorem senseIdem (s : Sense) : senseMat s * senseMat s = senseMat s := by
  unfold senseMat
  rw [senseMul]
  exact congrArg _ (funext fun t => by simp [Pi.mul_apply])

theorem senseSum : ∑ s, senseMat s = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst j; simp [senseMat, senseDiag]
  · simp [senseMat, senseDiag, h]

theorem bandSum (ttOnly : Bool) (ξ : V 3) :
    (∑ i ∈ active ttOnly, bandMat i ξ) = if ttOnly then ttMat ξ else 1 := by
  rw [active, Finset.sum_filter, Fintype.sum_prod_type]
  cases ttOnly <;>
    simp [bandMat, ← Matrix.mul_add, ← Matrix.sum_mul, senseSum]

theorem bandComm (i : Sense × Bool) (ξ : V 3) {M : WMat}
    (ht : ttMat ξ * M = M * ttMat ξ)
    (hs : ∀ s, senseMat s * M = M * senseMat s) :
    bandMat i ξ * M = M * bandMat i ξ := by
  unfold bandMat
  rw [mul_assoc, ← mul_assoc M, ← hs, mul_assoc]
  split
  · rw [ht]
  · rw [sub_mul, mul_sub M, one_mul, mul_one, ht]

section
variable [SpectralAPI]

theorem bandIdem (i : Sense × Bool) {ξ : V 3} (hξ : ξ ≠ 0) :
    bandMat i ξ * bandMat i ξ = bandMat i ξ := by
  let P := if i.2 then ttMat ξ else 1 - ttMat ξ
  have hP : P * P = P := by
    unfold P; split
    · exact ttMat_mul hξ
    · rw [sub_mul, one_mul, mul_sub, mul_one, ttMat_mul hξ, sub_self, sub_zero]
  have hc : P * senseMat i.1 = senseMat i.1 * P := by
    unfold P senseMat; split
    · exact ttMat_comm ..
    · rw [sub_mul, mul_sub, one_mul, mul_one, ttMat_comm]
  change (senseMat i.1 * P) * (senseMat i.1 * P) = _
  rw [mul_assoc, ← mul_assoc P, hc, mul_assoc, hP, ← mul_assoc, senseIdem]
  rfl

theorem Compress.mk {ttOnly : Bool} {ξ : V 3} {M : WMat} (hξ : ξ ≠ 0) (hh : Mᴴ = M)
    (ht : ttMat ξ * M = M * ttMat ξ)
    (hs : ∀ s, senseMat s * M = M * senseMat s)
    (hi : ttOnly = true → M * ttMat ξ = M) :
    Compress ttOnly ξ M := by
  refine ⟨?_, hh⟩
  calc
    _ = M * ∑ i ∈ active ttOnly, bandMat i ξ := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, bandComm i ξ ht hs, mul_assoc, bandIdem _ hξ]
    _ = _ := by
      rw [bandSum]
      split
      · exact hi ‹_›
      · exact mul_one _

theorem Compress.diag (f : Sense → ℝ) {ξ : V 3} (hξ : ξ ≠ 0) :
    Compress false ξ (senseDiag fun s => f s) := by
  refine Compress.mk hξ ?_ (ttMat_comm ..) (fun _ => senseComm ..) (by simp)
  ext i j
  by_cases h : i = j
  · subst j; simp [senseDiag]
  · simp [senseDiag, h, Ne.symm h]

def maskMat (i : Sense × Bool) (p : V 4) : WMat := bandMat i (space p) * w p

theorem maskMat_comm (i : Sense × Bool) (p : V 4) :
    maskMat i p = w p * bandMat i (space p) := by
  rw [maskMat, w, diagCone]
  exact bandComm _ _ (ttMat_comm ..) (fun _ => senseComm ..)

theorem mask_sum {ttOnly : Bool} {p : V 4} {M : WMat}
    (h : space p ≠ 0 → Compress ttOnly (space p) M) :
    (∑ i ∈ active ttOnly, maskMat i p * M * maskMat i p) = w p * M * w p := by
  by_cases hp : space p = 0
  · simp [maskMat, w, cone_dead _ _ hp]
  calc
    _ = w p * (∑ i ∈ active ttOnly,
          bandMat i (space p) * (M * bandMat i (space p))) * w p := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      nth_rw 1 [maskMat_comm]
      unfold maskMat
      simp only [mul_assoc]
    _ = _ := by rw [(h hp).1]
end

/-! ## Masks as spacetime operators -/

theorem coneSwitch_active {s : Sense} {t r a b : ℝ} (hab : a < b)
    (h : coneSwitch a b s t r ≠ 0) :
    0 < r ∧ |s.val * t - r| ≤ b * r := by
  exact ⟨by_contra fun hr => h (ite_eq_right hr),
    (lt_of_not_ge fun h' => h (coneSwitch_zero hab h')).le⟩

theorem tight_switch {s : Sense} {t r : ℝ}
    (h : coneSwitch 0.82 0.91 s t r ≠ 0) :
    9/100 * r ≤ |t| ∧ |t| ≤ 2 * r ∧ 0 < r := by
  obtain ⟨hr, ha⟩ := coneSwitch_active (by norm_num) h
  rw [show (0.91:ℝ) = 91/100 by norm_num] at ha
  have hs : |s.val * t| = |t| := by rw [abs_mul, Sense.abs_val, one_mul]
  obtain ⟨h₁, h₂⟩ := abs_le.mp ha
  rw [← hs, abs_of_nonneg (by rarith [hr, h₁])]
  exact ⟨by rarith [h₁], by rarith [hr, h₂], hr⟩

theorem maskMat_support (i : Sense × Bool) {p : V 4} (h : maskMat i p ≠ 0) :
    Spat.both (p 0) (rad (space p)) := by
  obtain ⟨s, hs⟩ : ∃ s, coneSwitch 0.82 0.91 s (-p 0) (rad (space p)) ≠ 0 := by
    by_contra! hn
    exact h (by simp [maskMat, w, coneDiag, hn])
  obtain ⟨h₁, h₂, hr⟩ := tight_switch hs
  rw [abs_neg] at h₁ h₂
  exact ⟨by rarith [hr, h₁], by rarith [hr, h₂]⟩

section
variable [Period] [JointAPI]

theorem mask_support_in (i : Sense × Bool) {q p} (h : (mask i).get q p ≠ 0) :
    Spat.both (tau p.1.1) (slam p.1.2) := by
  rw [mask, wideCut, coneBump] at h
  obtain ⟨r, _, hr⟩ := exists_mul_get h
  obtain ⟨n, hpos, hn, he⟩ := csp_support_in _ hr
  rw [Ne, Complex.ofReal_eq_zero] at he
  obtain ⟨h₁, h₂, _⟩ := tight_switch he
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  exact ⟨by rarith [hn', abs_le.mp hn, h₁], by rarith [one_le_slam p.1.2, abs_le.mp hn, h₂]⟩

theorem mask_support_out (i : Sense × Bool) {q p} (h : (mask i).get q p ≠ 0) :
    Spat.both (tau q.1.1) (slam q.1.2) := by
  apply mask_support_in i (q := p)
  rw [← dag_mask, MatOp.dag_get]
  exact (map_ne_zero _).mpr h

end

section
variable [HPeriod] [JointAPI] [BaseAPI] [RoughAPI] [SymbolAPI]

theorem principal_sense (s : Sense) :
    Principal .base 1 0 (senseCut s) (fun _ _ => senseMat s) := by
  apply (Coeff.const_std (senseMat s)).principal_matrixOp.congr _ (.of_forall fun _ _ _ => rfl)

  apply Ev.of_forall
  intro
  rw [matrixOp_const, senseCut_diag]
  ext ⟨j, b⟩ ⟨i, a⟩
  by_cases hji : j = i <;> by_cases hba : b = a <;>
    simp [MatOp.mmul_get, MatOp.diag_get, senseMat, senseDiag, hji, hba]

theorem principal_mask [ConeAPI] (i : Sense × Bool) :
    Principal .base 1 0 (mask i) (fun _ => maskMat i) := by
  have hw := principal_cone (a := 0.82) (b := 0.91) (by norm_num) (by norm_num) (by norm_num)
  have ht := principal_ttCone (a := 0.82) (b := 0.91) (by norm_num) (by norm_num) (by norm_num)
  have hs := principal_sense i.1
  unfold mask band maskMat bandMat
  simp only [mul_assoc]
  have e : ∀ [UIdx], ∀ X Y : WOp, (X ⊚ Y) ⊚ wideCut = X ⊚ Y ⊚ wideCut :=
    fun {_} => wideCut_colFin.mul_assoc
  simp only [e]
  split
  · simpa only [mul_one, add_zero] using! hs.mul ht
  · simp only [MatOp.sub_mul, MatOp.one_mul, sub_mul, one_mul]
    simpa only [mul_one, add_zero] using! hs.mul (hw.sub ht)

end

/-! ## Lifting

From spatial symbols to a geared operator `X`, with `foil X = W X W`
glossy (`W = wideCut`). We compress by `clamp` to hit the required
bands (TT or its complement; and sense) and give exact Hermiticity.
Spatially, compression preserves the symbol. In spacetime it's a little
more subtle: write the wide-cut, compressed operator using the mask
`band * W`, to apply `DoubleShot.paired` to the raw shot.
-/

section

def piecewise (σ : SpSides) : Data :=
  fun q => σ (decide (0 ≤ ESU.z q)) q

def foilSym (σ : SpSides) : WSides :=
  fun s q p => w p * σ s q (space p) * w p

def maskSym (i : Sense × Bool) (σ : SpSides) : WSides :=
  fun s q p => maskMat i p * σ s q (space p) * maskMat i p

variable [HPeriod]

/-- Input for lifting, including the compression hypothesis. -/
structure Load (ttOnly : Bool) (A : Hy ℝ) (m : ℝ) (k : ℕ) (σ : Hy SpSides) : Prop where
  steps : k = 1 ∨ k = 2
  symbol (s : Bool) : SpatialSymbol .base A m (σ s)
  seam : Spat.Match k σ
  compress : Ev (∀ s q ξ, ξ ≠ 0 → Compress ttOnly ξ (σ s q ξ))

structure Loaded (ttOnly : Bool) (A : Hy ℝ) (m : ℝ) (k : ℕ)
    (σ : Hy SpSides) (X : Hy WOp) : Prop where
  strapped : Ev (Strapped ttOnly X)
  tight : Ev (Tight 0 X)
  gear : Gear A m k X (piecewise σ)
  glossy : Glossy A m k (foil X) (foilSym σ)

variable {ttOnly : Bool} {A : Hy ℝ} {m : ℝ} {k : ℕ} {σ : Hy SpSides}

theorem Load.foil_herm (h : Load ttOnly A m k σ) :
    Ev (∀ s q p, (foilSym σ s q p)ᴴ = foilSym σ s q p) := by
  filter_upwards [h.compress] with _ hc s q p
  unfold foilSym w
  by_cases hp : space p = 0
  · simp [cone_dead _ _ hp]
  · simp [cone_herm, (hc s q _ hp).2, mul_assoc]

variable [RoughAPI] [SeamAPI] [SymbolAPI] [JointAPI] [ConeAPI] [BaseAPI] [SpectralAPI]

theorem shot_foil (h : Load ttOnly A m k σ) {ε R : ℝ}
    {X : Hy WOp} {Y : Hy (Bool → WOp)}
    (hx : Spat.DoubleShot .base A m k ε R X Y σ) :
    Glossy A m k (foil (clamp ttOnly X)) (foilSym σ) := by
  have block (i : Sense × Bool) :
      Glossy A m k (mask i ⊚ X ⊚ mask i) (maskSym i σ) := by
    obtain ⟨h₁, h₂⟩ := hx.paired (principal_mask i) (principal_mask i)
      (.of_forall fun _ _ => mask_support_in i)
      (.of_forall fun _ _ => mask_support_out i)
      (.of_forall fun _ _ _ => maskMat_support i)
      (.of_forall fun _ _ _ => maskMat_support i)
    exact ⟨_, .mk h₁ h₂⟩

  have pinch : Glossy A m k (foil (pinch ttOnly X)) (foilSym σ) := by
    simp only [foil_pinch]
    refine (Glossy.sum _ _ _ (fun i _ => block i)).congr_sym ?_
    intro s
    filter_upwards [h.compress] with _ hc q p _
    simp only [Finset.sum_apply]
    exact mask_sum (hc s q _)

  simp only [foil_clamp]
  exact pinch.avg_same (pinch.dag.congr_sym fun s =>
    h.foil_herm.mono fun he q p _ => he s q p)

theorem Load.lift [SpatAPI] [TimeAPI] (h : Load ttOnly A m k σ) :
    ∃ X : Hy WOp, Loaded ttOnly A m k σ X := by
  obtain ⟨X, Y, hx⟩ := SpatAPI.shoot h.steps h.symbol h.seam (1 / 10^9) (10^14) (by positivity)
  refine ⟨clamp ttOnly X, .mk (.of_forall (strapped_clamp ..)) ?_ ?_ (shot_foil h hx)⟩
  · filter_upwards [hx.main.narrow] with _ hn
    apply Tight.clamp
    apply Tight.start
    intro q p he
    exact ⟨(hn q p he).1.le, (hn q p he).2⟩
  · have hg : Gear A m k X (piecewise σ) := ⟨hx.main.localTime, hx.main.roll⟩
    exact hg.clamp (h.compress.mono fun hc x ξ => hc _ x ξ)

end

/-! ## Glossy symmetry

The geometric turn is a simple reflection (with its side swap accounted
for) conjugated further by smooth multipliers. More precisely we compose
inner actions `X ↦ F X F†`; associativity is justified by finite row
support.
-/

/-- Sandwich. -/
def van (F X : WOp) : WOp := F ⊚ X ⊚ F†

theorem van_mul {F G : WOp} (X : WOp) (hf : F.RowFin) (hg : G.RowFin) :
    van (F ⊚ G) X = van F (van G X) := by
  rw [van, van, van, MatOp.dag_mul, hf.mul_assoc, hg.mul_assoc, hf.dag.mul_assoc]

section
variable [HPeriod] {A : Hy ℝ} {m : ℝ} {k : ℕ} {X : Hy WOp} {σ : Hy WSides}

namespace Glossy
variable [SymbolAPI] [SeamAPI]

theorem mirror [BaseAPI] (hx : Glossy A m k X σ)
    (hh : ∀ s : Bool, Ev (FrameHomog m (σ s))) :
    Glossy A m k (van mirrorOp X)
      (fun s q p => σ (!s) (ESU.mirror q) (Reflection.rot4 q.2 *ᵥ p)) := by
  simp only [van, dag_mirrorOp]
  obtain ⟨_, h⟩ := hx
  exact ⟨_, .mk h.toSewn.mirror fun _ => (h.principal _).mirror_homog (hh _)⟩

theorem opposite [BaseAPI] (hx : Glossy A m k X σ) :
    Glossy A m k (van oppositeOp X) (fun s q => σ (!s) (ESU.opposite q)) := by
  simp only [van, dag_oppositeOp]
  obtain ⟨_, h⟩ := hx
  exact ⟨_, .mk h.toSewn.antipode fun _ => (h.principal _).opposite⟩

theorem cbar (hx : Glossy A m k X σ) :
    Glossy A m k (cbarMat X) (fun s q p => barFiber (σ s q (-p))) := by
  obtain ⟨_, h⟩ := hx
  exact ⟨_, .mk h.toSewn.cbar fun _ => (h.principal _).cbar⟩

variable [BaseAPI]

theorem flip (hx : Glossy A m k X σ) (hh : ∀ s : Bool, Ev (FrameHomog m (σ s)))
    (r : Reflection) :
    Glossy A m k (van (flipOp r) X)
      (fun s q p => σ (viaSide r s) (r.map q) (Reflection.rot4 q.2 *ᵥ p)) := by
  cases r
  · exact hx.mirror hh
  · have h := hx.opposite.mirror (fun s => (hh (!s)).mono fun he q => he (ESU.opposite q))
    apply h.congr
    · exact .of_forall (by
        intro
        rw [flipOp_inversion, ← mirrorOp_oppositeOp, van_mul _ rowFin_mirrorOp]
        rw [oppositeOp_diag]; exact .diag _)
    · have he (q : ESU) : ESU.opposite (ESU.mirror q) = Reflection.inversion.map q :=
        Prod.ext rfl (Subtype.ext (neg_neg (q.2⁻¹).1))
      exact fun _ => .of_forall fun _ _ _ => by rw [he, Bool.not_not]; rfl

omit [BaseAPI] in
theorem van_left (hx : Glossy A m k X σ)
    {F : Hy WOp} {a : Hy WSides} (hf : Glossy 1 0 k F a) :
    Glossy A m k (van F X) (fun s q p => a s q p * (σ s q p * (a s q p)ᴴ)) := by
  simpa only [mul_one, one_mul, zero_add, add_zero] using! hf.mul (hx.mul hf.dag)

variable [MirrorOK]

theorem geo (hx : Glossy A m k X σ) (hh : ∀ s : Bool, Ev (FrameHomog m (σ s)))
    (r : Reflection) :
    Glossy A m k (turn (.geo r) X)
      (fun s q p => viaWave q.2 *
        (σ (viaSide r s) (r.map q) (Reflection.rot4 q.2 *ᵥ p) * (viaWave q.2)ᴴ)) := by
  have m := MirrorOK.wave
  refine ((hx.flip hh r).van_left (.same ((m.coef r).principal_matrixOp))).congr ?_
    (fun _ => .of_forall fun _ _ _ => rfl)
  apply Ev.of_forall
  intro
  calc
    _ = van (reflectWave r) X := by
      rw [m.factor, van_mul _ _ (rowFin_flipOp r)]
      have h := (m.rowFin r).mul (rowFin_flipOp r)
      rw [m.factor, (colFin_flipOp r).mul_assoc, flipOp_mul_self, MatOp.mul_one] at h
      exact h
    _ = _ := by rw [van, m.dag, turn_geo]
end Glossy
end

section
variable [Request] [Design] [Scene] [Stage] [LiftAPI]
variable [SymbolAPI] [SeamAPI] [BaseAPI] [MirrorOK]

theorem Glossy.balance {A : Hy ℝ} {m : ℝ} {k : ℕ} {X : Hy WOp} {a : ASym WaveIx WaveIx}
    (hx : Glossy A m k X (splitSym a))
    (hc : CompactSym m a) (he : EquivariantSym viaWaveMat viaWaveMat a) :
    Glossy A m k (balance X) (splitSym a) := by
  refine balance_induct (fun Y => Glossy A m k Y (splitSym a)) (fun h g => h.avg_same g) ?_ hx
  rintro U h (_ | r)
  · refine h.cbar.congr_sym fun s => ?_
    filter_upwards [he.splitEquiv] with _ eq q p hp
    rw [(eq s q p (norm_pos_iff.mp (zero_lt_one.trans hp))).1, barFiber_barFiber]
  · refine (h.geo hc.splitHomog r).congr_sym fun s => ?_
    filter_upwards [he.splitEquiv] with _ eq q p hp
    have e := (eq s q p (norm_pos_iff.mp (zero_lt_one.trans hp))).2 r
    unfold viaWaveMat at e
    rw [← mul_assoc, ← e, mul_assoc, MirrorOK.wave.fiber_adj r,
      MirrorOK.wave.fiber_inv r, mul_one]

end

/-! ## Shift and deep symmetry -/

section
variable [HPeriod] [RoughAPI] {m : ℝ} {X Y : Hy WOp}

theorem shift_avg (hx : Shift .base 1 m .F .F X) (hy : Shift .base 1 m .F .F Y) :
    Shift .base 1 m .F .F (avg X Y) :=
  ((hx.add hy).smul _).mono (.const _)

theorem shift_mul {n : ℝ}
    (hx : Shift .base 1 m .F .F X) (hy : Shift .base 1 n .F .F Y) :
    Shift .base 1 (m + n) .F .F (X ⊚ Y) := by
  simpa only [one_mul] using hx.mul hy

theorem shift_turn [SeamAPI] [MirrorOK] (hx : Shift .base 1 m .F .F X) (f : Flip) :
    Shift .base 1 m .F .F (turn f X) := by
  cases f with
  | real => exact hx.cbar
  | geo r =>
    have hr := MirrorOK.wave.shift r .F
    simpa only [add_zero, zero_add] using! shift_mul hr (shift_mul hx hr)

theorem shift_balance [SeamAPI] [MirrorOK] (hx : Shift .base 1 m .F .F X) :
    Shift .base 1 m .F .F (balance X) :=
  balance_induct (fun Y => Shift .base 1 m .F .F Y) shift_avg shift_turn hx
end

section
variable [Request] [Design] [Scene]

theorem size_unit : kitSize ≲[.base] 1 := Budget.base.of_bound kitSize_small.bound

def Calm (X : Hy WOp) : Prop := Shift .base 1 0 .F .F X ∧ Deep X

variable [RoughAPI] [GalaxyAPI] {X Y : Hy WOp}

omit [GalaxyAPI] in
theorem Calm.norm (hx : Calm X) : OMB coarse 1 1 X 1 :=
  (hx.1.mono_budget (Budget.base_le _)).l2

theorem Calm.mul (hx : Calm X) (hy : Calm Y) : Calm (X ⊚ Y) :=
  ⟨by simpa only [zero_add] using shift_mul hx.1 hy.1,
    hx.2.mul₀ hy.2 hx.norm hy.norm⟩

theorem Calm.swap [BaseAPI] : Calm swapOp := by
  simp only [swapOp_eq]
  exact ⟨(Coeff.const_std _).shift_matrixOp,
    deep_matrixOp (.of_forall (MeasureTheory.memLp_const _))⟩

theorem Calm.balance [SeamAPI] [BaseAPI] [MirrorOK] (hx : Calm X) :
    Calm (balance X) := by
  apply balance_induct Calm _ _ hx
  · exact fun h g => ⟨shift_avg h.1 g.1, (h.2.add g.2).smul (.const _)⟩
  · rintro U h (_ | r)
    · simp only [turn, cbarMat_eq]
      have hb : Calm (barMat U) := ⟨h.1.bar, h.2.bar (h.1.bound 0).maps⟩
      exact swap.mul (.mul hb swap)
    · have hr : Calm (reflectWave r) := ⟨MirrorOK.wave.shift _ _, MirrorOK.wave.deep _⟩
      exact hr.mul (h.mul hr)

variable [SeamAPI] [BaseAPI] [MirrorOK] [JointAPI] [SymbolAPI] [Stage] [LiftAPI]

public theorem symmetrizer : Symmetrizer where
  symmetrize hx hc ha hd := by
    obtain ⟨Z, hz⟩ := Glossy.balance ⟨_, hx⟩ hc ha
    exact ⟨_, Z, hz, (Calm.balance ⟨hx.rough.shift.mono size_unit, hd⟩).2,
      .of_forall (balanced_balance _).bar, fun r => .of_forall ((balanced_balance _).reflect r)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Harness.symmetrizer

end

section Sampling
/-!
## Sampling at characteristic covectors

Pointwise symbol level of the harness construction. For the order-zero
symbol for B we sample at the actual characteristic, to have exact
agreement there. The difference between original and wide-cut sample
factors by the phase on a narrower cone.
-/

open Matrix
open scoped ContDiff

/-- Take columns from the corresponding sign. -/
def stripe (F : Sense → WMat) : WMat :=
  ∑ s, F s * senseMat s

theorem stripe_apply (F : Sense → WMat) (i j : WaveIx) :
    stripe F i j = F j.1 i j := by
  simp [stripe, Matrix.sum_apply, senseMat, senseDiag]

/-- Sample along characteristics of metric `g` at spatial frequency `ξ`. -/
def sample (g : Mat 4 4) (F : V 4 → WMat) (ξ : V 3) : WMat :=
  stripe fun s => F (rootCov g s ξ)

/-! ## Cone values -/

def switch (a b : ℝ) (s : Sense) (p : V 4) :=
  coneSwitch a b s (-p 0) (rad (space p))

def coneDeviation (s : Sense) (p : V 4) :=
  |s.val * (-p 0) - rad (space p)|

variable {a b : ℝ} {s t : Sense} {p : V 4}

structure Aperture (s : Sense) (b : ℝ) (p : V 4) : Prop where
  pos : 0 < rad (space p)
  bound : coneDeviation s p ≤ b * rad (space p)

theorem aperture_of_active (hab : a < b)
    (h : switch a b s p ≠ 0) : Aperture s b p := by
  obtain ⟨hr, hb⟩ := coneSwitch_active hab h
  exact ⟨hr, hb⟩

theorem Aperture.mono (h : Aperture s a p) (hab : a ≤ b) :
    Aperture s b p :=
  ⟨h.pos, h.bound.trans (mul_le_mul_of_nonneg_right hab h.pos.le)⟩

theorem Aperture.one (h : Aperture s a p) (hab : a < b) :
    switch a b s p = 1 := coneSwitch_one hab h.pos h.bound

theorem Aperture.wide (h : Aperture s 0.82 p) :
    switch 0.82 0.91 s p = 1 := h.one (by norm_num)

theorem Aperture.sign (h : Aperture s b p) (hb : b < 1) : 0 < s.val * (-p 0) := by
  linarith only [(abs_le.mp h.bound).1, mul_lt_mul_of_pos_right hb h.pos]

theorem Aperture.unique (h : Aperture s b p) (h' : Aperture t b p)
    (hb : b < 1) : s = t := by
  by_contra hne
  have he : t = -s := by cases t <;> cases s <;> first | rfl | contradiction
  have hp := h'.sign hb
  rw [he, Sense.val_neg, neg_mul] at hp
  exact (h.sign hb).not_ge (neg_nonneg.mp hp.le)

theorem Aperture.abs_le_rad (h : Aperture s b p) (hb : b < 1) :
    |p 0| ≤ 2 * rad (space p) := by
  have he : |p 0| = |s.val * (-p 0)| := by rw [abs_mul, Sense.abs_val, abs_neg, one_mul]
  rw [he, abs_of_pos (h.sign hb)]
  linarith only [(abs_le.mp h.bound).2, mul_lt_mul_of_pos_right hb h.pos]

theorem Aperture.d_pi (h : Aperture s 0.82 p) (g : Mat 4 4) :
    dPi g s p = s.val * (-p 0) - hroot g s (space p) := by
  have he : 1 ≤ 4 - |-p 0| / rad (space p) := by
    rw [abs_neg, le_sub_comm, div_le_iff₀ h.pos]
    linarith only [h.abs_le_rad (by norm_num), h.pos]
  simp only [dPi, freeDisp, ite_eq_left h.pos, Real.smoothTransition.one_of_one_le he]
  have hw := h.wide
  unfold switch at hw
  rw [hw, one_pow, one_mul, one_mul]
  ring

theorem cone_matrix (a b : ℝ) (p : V 4) :
    coneDiag a b p = diagonal (fun i => (switch a b i.1 p : ℂ)) := rfl

theorem w_matrix (p : V 4) :
    w p = diagonal (fun i => (switch 0.82 0.91 i.1 p : ℂ)) := rfl

/-! ## Phase and root -/

def phase (g : Mat 4 4) (p : V 4) : WMat :=
  diagonal (fun i => dPi g i.1 p)

def offset (g : Mat 4 4) (ξ : V 3) : WMat :=
  senseDiag (fun s => ((hroot g s ξ - rad ξ : ℝ) : ℂ))

theorem phase_empty (p : V 4) : phase ESU.eta p = freeDiag p := by
  simp [phase, freeDiag, dPi, WGeo.Ray.hroot_eta]

theorem offset_foil (g : Mat 4 4) (p : V 4) :
    w p * offset g (space p) * w p = -(phase g p - phase ESU.eta p) := by
  rw [w_matrix, offset, senseDiag, diagonal_mul_diagonal, diagonal_mul_diagonal,
    phase_empty, phase, freeDiag]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq, Matrix.neg_apply, Matrix.sub_apply, dPi, switch]
    push_cast
    ring
  · simp [h]

theorem ham_of_offset (g : Mat 4 4) (ξ : V 3) :
    rad ξ • (1 : WMat) + offset g ξ = senseDiag (fun s => hroot g s ξ) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [offset, senseDiag, Complex.real_smul]
  · simp [offset, senseDiag, h]

/-! ## TT blocks -/

structure Grain (ξ : V 3) (M : WMat) : Prop where
  herm : Mᴴ = M
  tt : ttMat ξ * M = M
  sense (i j : WaveIx) : i.1 ≠ j.1 → M i j = 0

variable {ξ : V 3} {M : WMat}

theorem Grain.compress [SpectralAPI] (h : Grain ξ M) (hξ : ξ ≠ 0) :
    Compress true ξ M := by
  have ht := congrArg conjTranspose h.tt
  rw [conjTranspose_mul, h.herm, ttMat_herm] at ht
  refine Compress.mk hξ h.herm (h.tt.trans ht.symm) ?_ fun _ => ht
  intro s
  rw [senseMat, senseDiag]
  ext i j
  by_cases he : i.1 = j.1
  · simp [he, mul_comm]
  · simp [h.sense i j he]

theorem Grain.stripe {F : Sense → WMat} (h : ∀ s, Grain ξ (F s)) :
    Grain ξ (stripe F) where
  herm := by
    ext i j
    rw [conjTranspose_apply, stripe_apply, stripe_apply, ← conjTranspose_apply, (h _).herm]
    by_cases he : i.1 = j.1
    · rw [he]
    · rw [(h _).sense i j he, (h _).sense i j he]
  tt := by
    rw [Harness.stripe, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, (h s).tt]
  sense i j he := by rw [stripe_apply, (h _).sense i j he]

theorem Grain.sample (g : Mat 4 4) (ξ : V 3) {F : V 4 → WMat}
    (h : ∀ p, Grain (space p) (F p)) : Grain ξ (sample g F ξ) :=
  .stripe fun s => by simpa only [WGeo.Ray.space_rootCov] using h (rootCov g s ξ)

theorem Grain.smul (h : Grain ξ M) (c : ℝ) : Grain ξ (c • M) where
  herm := by rw [conjTranspose_smul, star_trivial, h.herm]
  tt := by rw [Matrix.mul_smul, h.tt]
  sense i j he := by simp [h.sense i j he]

def qw := ttConeDiag 0.82 0.91

theorem grain_qw [SpectralAPI] (p : V 4) (h : Mᴴ = M) :
    Grain (space p) (qw p * M * qw p) := by
  have hc : qw p = w p * ttMat (space p) := by
    rw [qw, ttConeDiag, w, diagCone, ttMat_comm]
  have hh : (qw p)ᴴ = qw p := by
    nth_rw 1 [hc]
    rw [conjTranspose_mul, ttMat_herm, w, cone_herm]
    rfl
  constructor
  · rw [conjTranspose_mul, conjTranspose_mul, h, hh, mul_assoc]
  · by_cases hp : space p = 0
    · simp [qw, ttConeDiag, cone_dead _ _ hp]
    rw [← mul_assoc, ← mul_assoc, qw, ttConeDiag,
      ← mul_assoc (ttMat (space p)) (ttMat _), ttMat_mul hp]
  · intro i j he
    nth_rw 1 [hc]
    have : qw p = ttMat (space p) * w p := rfl
    rw [this, ← mul_assoc, mul_assoc (w p), mul_assoc (w p), w_matrix,
      mul_diagonal, diagonal_mul]
    by_cases h₁ : switch 0.82 0.91 i.1 p = 0
    · simp [h₁]
    by_cases h₂ : switch 0.82 0.91 j.1 p = 0
    · simp [h₂]
    exact (he ((aperture_of_active (by norm_num) h₁).unique
      (aperture_of_active (by norm_num) h₂) (by norm_num))).elim

/-! ## Division -/

def bridge (g : Mat 4 4) (s : Sense) (p : V 4) (u : ℝ) : V 4 :=
  let q := rootCov g s (space p)
  q + u • (p - q)

def quotPiece (g : Mat 4 4) (F : V 4 → WMat) (p : V 4) (s : Sense) : WMat :=
  -s.val • ∫ u : ℝ in Set.Icc 0 1, pd 0 F (bridge g s p u)

def quotient (g : Mat 4 4) (F : V 4 → WMat) (p : V 4) : WMat :=
  stripe (quotPiece g F p) * w p

theorem space_bridge (g : Mat 4 4) (s : Sense) (p : V 4) (u : ℝ) :
    space (bridge g s p u) = space p := by
  funext i
  change bridge g s p u i.succ = p i.succ
  simp [bridge, rootCov, vecT_succ, show space p i = p i.succ by rfl]

theorem quotPiece_spec {F : V 4 → WMat} (hf : ContDiff ℝ 1 F) (g : Mat 4 4)
    (h : Aperture s 0.82 p) :
    dPi g s p • quotPiece g F p s = F p - F (rootCov g s (space p)) := by
  let q := rootCov g s (space p)
  let δ := dPi g s p * -s.val
  have he : p - q = δ • Pi.single 0 1 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [q, δ, rootCov, Pi.sub_apply, vecT_zero, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, h.d_pi, mul_one]
      linear_combination -(p 0) * WGeo.Ray.val_sq s
    · simp [q, rootCov, vecT_succ, show space p j = p j.succ by rfl]
  let l := bridge g s p
  have hl (u : ℝ) : HasDerivAt l (p - q) u := by
    have ht := (hasDerivAt_id' u).smul_const (p - q)
    rw [one_smul] at ht
    exact ht.const_add q
  have hd (u : ℝ) : HasDerivAt (F ∘ l) (δ • pd 0 F (l u)) u := by
    have hcomp := (hf.differentiable (by decide) (l u)).hasFDerivAt.comp_hasDerivAt u (hl u)
    rw [he, map_smul] at hcomp
    exact hcomp
  have hc : Continuous (fun u => δ • pd 0 F (l u)) :=
    (continuous_const (y := δ)).smul (((hf.continuous_fderiv (by decide)).comp
      (continuous_iff_continuousAt.mpr fun u => (hl u).continuousAt)).clm_apply
        (continuous_const (y := Pi.single 0 1)))
  rw [quotPiece, smul_smul, ← MeasureTheory.integral_smul,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  convert intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable 0 1) using 1
  simp [l, bridge]

def innerCut := coneDiag 0.1 0.2

theorem quotient_spec {F : V 4 → WMat} (hf : ContDiff ℝ 1 F)
    (hgrain : ∀ p, Grain (space p) (F p)) (g : Mat 4 4) (p : V 4) :
    (F p - w p * sample g F (space p) * w p) * innerCut p =
      quotient g F p * phase g p * innerCut p := by
  rw [innerCut, cone_matrix, phase, quotient, sample, w_matrix]
  ext i j
  rw [mul_diagonal, mul_diagonal]
  by_cases hz : switch 0.1 0.2 j.1 p = 0
  · simp [hz]
  have ha : Aperture j.1 0.82 p :=
    (aperture_of_active (by norm_num) hz).mono (by norm_num)
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_diagonal, mul_diagonal,
    stripe_apply, stripe_apply, ha.wide, Complex.ofReal_one, mul_one, mul_one]
  have he := congrArg (fun M : WMat => M i j) (quotPiece_spec hf g ha)

  rw [Matrix.smul_apply, Complex.real_smul, Matrix.sub_apply] at he
  rw [mul_comm _ (dPi g j.1 p : ℂ), he]
  by_cases hij : i.1 = j.1
  · rw [hij, ha.wide, Complex.ofReal_one, one_mul]
  · rw [(hgrain (rootCov _ _ _)).sense i j hij, mul_zero]

/-! ## Support of the quotient -/

theorem norm_space (p : V 4) : ‖space p‖ ≤ ‖p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm p i.succ

theorem w_support {p : V 4} (h : w p ≠ 0) :
    ‖p‖ ≤ 2 * rad (space p) ∧ ‖p‖ < 30 * |p 0| := by
  obtain ⟨s, hs⟩ : ∃ s, switch 0.82 0.91 s p ≠ 0 := by
    by_contra! hf
    exact h (by simp [w_matrix, hf])
  have ha := aperture_of_active (by norm_num) hs
  have hn : ‖p‖ ≤ 2 * rad (space p) := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) ha.pos.le)).mpr
    intro i
    refine Fin.cases (ha.abs_le_rad (by norm_num)) (fun j => ?_) i
    exact (norm_le_pi_norm (space p) j).trans ((norm_le_rad _).trans
      (le_mul_of_one_le_left ha.pos.le (by norm_num)))
  refine ⟨hn, ?_⟩
  have hs' : s.val * - (p 0) ≤ |p 0| := by
    simpa only [abs_mul, Sense.abs_val, one_mul, abs_neg] using le_abs_self (s.val * - (p 0))
  linarith only [hn, hs', (abs_le.mp ha.bound).1, ha.pos]

theorem rad_le_two (ξ : V 3) : rad ξ ≤ 2 * ‖ξ‖ :=
  (rad_le _).trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_iff).mpr (by norm_num)) (norm_nonneg _))

theorem quotient_zero (h : 30 * |p 0| ≤ ‖p‖) (g : Mat 4 4) (F : V 4 → WMat) :
    quotient g F p = 0 := by
  have hw : w p = 0 := by_contra fun hw => h.not_gt (w_support hw).2
  rw [quotient, hw, mul_zero]

open scoped Topology in
theorem quotient_axis (h : 4 * ‖space p‖ < ‖p‖) :
    ∀ᶠ p' in 𝓝 p, ∀ g F, quotient g F p' = 0 := by
  have hc : Continuous (fun q : V 4 => 4 * ‖space q‖) :=
    continuous_const.mul (continuous_pi fun i => continuous_apply i.succ).norm
  filter_upwards [(isOpen_lt hc continuous_norm).mem_nhds h] with q hq g F
  have hw : w q = 0 := by
    by_contra hw
    have hq' : 4 * ‖space q‖ < ‖q‖ := hq
    linarith only [(w_support hw).1, hq', rad_le_two (space q)]
  rw [quotient, hw, mul_zero]

end Sampling

open Filter WGeo.Ray
open scoped Topology ContDiff FastInstances.Normed

local notation "Jet" => AllJetAt Budget.base

section Testing

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : Hy (D → V 4)} {z : Hy D} {p : Hy (D → V 3)} {k : Hy ℝ}

/-! ## Testing jets with a spatial component

Used for the symbol jets in normalized boxes; also with auxiliary
variables in the divided-difference argument. A test has a base-chart
component x with bounded jets and a spatial-frequency component p of
size k (nonvanishing), with jets on that scale. The root graph has
jet bounds on scale k by homogeneity.
-/

structure Test (x : Hy (D → V 4)) (p : Hy (D → V 3)) (z : Hy D) (k : Hy ℝ) : Prop where
  chart : Ev (‖x z‖ ≤ 1/4)
  base : Jet 1 x z
  spatial : Jet k p z
  lower : k ≲[.base] ‖p z‖
  nonzero : Ev (0 < ‖p z‖)

section
variable [Request] [Design] [Scene] [Stage] [StageCost] [LocalGeoAPI]

/-- Composition with a homogeneous characteristic quantity. We also
estimate the change from empty by comparing jets on a compact set. -/
theorem Test.root_jet (h : Test x p z k) (s : Hy Patch) (b : Bool)
    (F : Mat 4 4 → V 3 → E)
    (hc : ∀ {g ξ}, RootOpen g → ξ ≠ 0 →
      ContDiffAt ℝ ∞ (Function.uncurry F) (g, ξ))
    (hs : ∀ {r : ℝ}, 0 < r → ∀ g ξ, F g (r • ξ) = r • F g ξ) :
    Jet k (fun y => F (splitMetric b (s.pt (x y))) (p y)) z ∧
    Jet (kitSize * k) (fun y => F (splitMetric b (s.pt (x y))) (p y) - F ESU.eta (p y)) z := by
  let g : Hy (D → Mat 4 4) := fun y => splitMetric b (s.pt (x y))
  let u : Hy (D → V 3) := fun y => ‖p z‖⁻¹ • p y

  have hg : Jet kitSize (fun y => g y - ESU.eta) z :=
    h.base.comp_left (Patch.jet_of_coeff s (StageCost.metric b)
      (h.chart.mono fun h => h.trans (by norm_num)))
  have hu : Jet 1 u z :=
    ((h.spatial.mono h.lower).const_smul .rfl).mono
      (.of_ev_eq (h.nonzero.mono fun h => inv_mul_cancel₀ h.ne'))

  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp eta_reg.base.eventually
  have hg' : Ev (g z ∈ Metric.closedBall ESU.eta r) := by
    filter_upwards [((Budget.bound_base.mp hg.val).trans_strict kitSize_small).lt_mul hr]
      with _ hz
    rw [abs_one, mul_one, abs_norm] at hz
    exact Metric.mem_closedBall.mpr ((dist_eq_norm ..).trans_le hz.le)
  have hu' : Ev (u z ∈ Metric.sphere (0 : V 3) 1) := by
    filter_upwards [h.nonzero] with _ hz
    simpa [u, norm_smul] using inv_mul_cancel₀ hz.ne'

  have hf (n : ℕ) :
      PairAt .base n kitSize (fun y => F (g y) (u y)) (fun y => F ESU.eta (u y)) z z := by
    have hg'' := PairAt.of_right (.const (.const _)) size_unit (hg n)
    refine (hg''.prodMk (.refl (hu n))).map_compact (q := Function.uncurry F)
      ((isCompact_closedBall ESU.eta r).prod (isCompact_sphere (0 : V 3) 1)) ?_
      (hg'.and hu') ((Ev.of_forall (Metric.mem_closedBall_self hr.le)).and hu')
    rintro ⟨_, _⟩ ⟨hg, hu⟩
    simp only [Metric.mem_sphere, dist_zero_right] at hu
    exact (hc (hr' hg) (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))).of_le (by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact_mod_cast le_top (α := ℕ∞))

  have he : Ev (∀ g y, F g (p y) = ‖p z‖ • F g (u y)) := by
    filter_upwards [h.nonzero] with _ hz g y
    rw [← hs hz]
    simp [u, smul_smul, hz.ne']
  constructor
  · have hj := AllJetAt.const_smul (fun n => (hf n).left) h.spatial.val
    simp only [mul_one] at hj
    exact hj.congr (he.mono fun he => .of_forall fun y => he _ y)
  · have hj := AllJetAt.const_smul (fun n => (hf n).sub_jet) h.spatial.val
    simp only [smul_sub] at hj
    refine (hj.mono (.of_ev_eq (.of_forall (mul_comm ..)))).congr ?_
    exact (he.mono fun he => .of_forall fun y => congrArg₂ _ (he _ y) (he _ y))

theorem Test.root (h : Test x p z k) (s : Hy Patch) (b : Bool) (a : Sense) :
    Jet k (fun y => rootCov (splitMetric b (s.pt (x y))) a (p y)) z :=
  (h.root_jet s b (fun g => rootCov g a)
    (fun {g ξ} hg => hg.cd_rootCov (x := (g, ξ)) a contDiffAt_fst contDiffAt_snd)
    (fun hr g => rootCov_smul g a hr.le)).1

end

section
variable {n : ℕ} {x : Hy (V 4)}

theorem box_id : Jet 1 (fun y : V 4 × V n => y) 0 :=
  .id (by simp only [norm_zero]; exact .zero)

theorem box_x (hx : Ev (‖x‖ ≤ 1/4)) :
    Jet 1 (fun y : V 4 × V n => x + y.1) 0 :=
  AllJetAt.add (.const (.trans (.of_le (.of_forall (norm_nonneg _)) hx) (.const _))) box_id.fst

theorem box_p (p : Hy (V n)) :
    Jet (brk p) (fun y : V 4 × V n => p + brk p • y.2) 0 := by
  refine AllJetAt.add (.const (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_brk _)))) ?_
  simpa only [mul_one] using (box_id (n := n)).snd.const_smul (.refl (brk p))

theorem box_lower {p : Hy (V n)} {c : ℝ} (hc : 0 < c) (hp : Ev (c ≤ ‖p‖)) :
    brk p ≲[.base] ‖p‖ := by
  refine .trans (.of_le (.of_forall (brk_nonneg _)) (.of_forall (brk_le _)))
    (.add ?_ (.mul_left (.const _) .rfl))
  rw [← inv_mul_cancel₀ hc.ne']
  exact .mul_left (.const _) (.of_le (.of_forall hc.le) hp)

theorem box_test (hx : Ev (‖x‖ ≤ 1/4))
    {ξ : Hy (V 3)} {c : ℝ} (hc : 0 < c) (hξ : Ev (c ≤ ‖ξ‖)) :
    Test (fun y : V 4 × V 3 => x + y.1) (fun y => ξ + brk ξ • y.2) 0 (brk ξ) where
  chart := by simpa using hx
  base := box_x hx
  spatial := box_p ξ
  lower := by simpa using box_lower hc hξ
  nonzero := by simpa using hξ.mono (lt_of_lt_of_le hc)

end

/-! ## The Hamiltonian offset -/

theorem offset_empty (ξ : V 3) : offset ESU.eta ξ = 0 := by
  simp [offset, hroot_eta, senseDiag]

theorem cd_offset {g : Mat 4 4} {ξ : V 3} (hg : RootOpen g) (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry offset) (g, ξ) := by
  have hr : ContDiffAt ℝ ∞ (fun w => rad w.2) (g, ξ) := by
    simpa only [hroot_eta] using eta_reg.base.cd_hroot Sense.pos
      (x := (g, ξ)) contDiffAt_const contDiffAt_snd hξ
  rw [contDiffAt_zee]
  intro i j
  simp only [Function.uncurry, offset, senseDiag, Matrix.diagonal_apply]
  split
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((hg.cd_hroot _ (x := (g, ξ)) contDiffAt_fst contDiffAt_snd hξ).sub hr)
  · exact contDiffAt_const

theorem offset_smul {r : ℝ} (hr : 0 < r) (g : Mat 4 4) (ξ : V 3) :
    offset g (r • ξ) = r • offset g ξ := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [offset, senseDiag, hroot_smul _ _ hr.le, rad_smul, abs_of_pos hr, Complex.real_smul,
      mul_sub]
  · simp [offset, senseDiag, h]

def offsets [StagePt] : SpSides :=
  fun b q => offset (splitMetric b q)

section
variable [Request] [Design] [Scene] [Stage] [StageCost]

theorem metric_wall :
    Ev (∀ q : ESU, ESU.z q = 0 → splitMetric true q = splitMetric false q) :=
  StageCost.metric_match.mono fun h => h [] (by decide)

theorem metric_open (b : Bool) : Ev (∀ q : ESU, RootOpen (splitMetric b q)) := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp eta_reg.base.eventually
  rw [ev_forall]
  intro q
  have h : ‖splitMetric b q - ESU.eta‖ ≲ kitSize :=
    Budget.bound_base.mp ((StageCost.metric b).bound [] q)
  filter_upwards [(h.trans_strict kitSize_small).lt_mul hr] with _ h'
  apply hr'
  simpa only [Metric.mem_ball, dist_eq_norm, abs_norm, abs_one, mul_one] using h'

variable [RoughAPI]

theorem metric_coeff (b : Bool) : Coeff .base 1 (splitMetric b) := by
  have h := ((StageCost.metric b).mono size_unit).add (.const_std ESU.eta)
  simpa only [sub_add_cancel] using h

theorem offsets_match : Spat.Match 2 offsets where
  val _ _ := metric_wall.mono fun he q hq _ _ => by rw [offsets, offsets, he q hq]
  der _ c hc := by
    filter_upwards [metric_wall, StageCost.metric_match, metric_open true, metric_open false,
      (metric_coeff true).cm 1, (metric_coeff false).cm 1]
      with _ he hm ht hf ct cf q hq ξ hξ i
    have hd (g : Mat 4 4) (hg : RootOpen g) :
        DifferentiableAt ℝ (fun g => offset g ξ) g := by
      have hξ' := norm_pos_iff.mp (hc.trans_le hξ)
      exact ((cd_offset hg hξ').comp g (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by decide)
    have e : frD _ _ i (splitMetric true) q = frD ESU ESU.frame i (splitMetric false) q :=
      hm [i] (by simp) q hq
    unfold offsets Ederiv
    rw [frD_postcomp _ (ct q) (hd _ (ht q)), frD_postcomp _ (cf q) (hd _ (hf q)), e, he q hq]

theorem offsets_load [LocalGeoAPI] [SpectralAPI] :
    Load false kitSize 1 2 offsets where
  steps := .inr rfl
  compress := .of_forall fun _ _ _ hξ => .diag _ hξ
  seam := offsets_match
  symbol b := {
    per := (metric_coeff b).per.mono fun hp ξ _ q => congrArg (fun g => offset g ξ) (hp q)
    jet s x hx c hc ξ hξ := by
      have h := ((box_test hx hc hξ).root_jet s b offset cd_offset offset_smul).2
      simpa only [offset_empty, sub_zero, Real.rpow_one] using! h
  }

end

/-! ## Testing a spacetime symbol above the spatial frequency -/

theorem Test.cost (h : Test x p z k) {v : Hy (V 4)} (hv : Ev (space v = p z)) :
    k ≲[.base] brk v :=
  h.lower.trans (.of_le (.of_forall (norm_nonneg _))
    (hv.mono fun he => by rw [← he]; exact (norm_space _).trans (norm_le_brk _)))

theorem Test.pull {m : ℝ} {w : Hy (D → V 4)}
    (h : Test x p z k) (hw : Jet k w z) (he : Ev (space (w z) = p z))
    {f : Hy (PS 4 → E)} (hf : SymbolAt .base 1 m f (x z) (w z)) :
    Jet (brk (w z) ^ m) (fun y => f (x y, w y)) z := by
  simpa only [one_mul] using hf.pull (u := fun y => (x y, w y))
    (.of_forall rfl) (h.base.sub (.const h.base.val)) (hw.mono (h.cost he))

theorem jet_mul {f g : Hy (D → WMat)} (hf : Jet k f z) (hg : Jet 1 g z) :
    Jet k (fun y => f y * g y) z := by
  obtain ⟨L, hL⟩ := BracketMul.bilinear (E := WMat) (F := WMat) (G := WMat)
  simpa only [hL, mul_one] using hf.bilinear L hg

theorem jet_stripe {f : Hy (D → Sense → WMat)}
    (h : ∀ a : Sense, Jet k (fun y => f y a) z) :
    Jet k (fun y => stripe (f y)) z :=
  AllJetAt.sum fun _ _ => jet_mul (h _) (.const (.const _))

/-! ## Order-zero symbol -/

/-- Side symbols arranged to agree on the wall. -/
structure Cloth [HPeriod] (σ : Hy WSides) : Prop where
  global (b : Bool) : GlobalSymbol .base 1 0 (σ b)
  seam : Ev (∀ q : ESU, ESU.z q = 0 → σ true q = σ false q)
  grain : Ev (∀ b q p, Grain (space p) (σ b q p))

def sampled [StagePt] (σ : WSides) : SpSides :=
  fun b q => sample (splitMetric b q) (σ b q)

def dividendQuot [StagePt] (σ : WSides) : WSides :=
  fun b q => quotient (splitMetric b q) (σ b q)

namespace Cloth

variable {σ : Hy WSides}

section
variable [HPeriod]

theorem per (hc : Cloth σ) (b : Bool) : Ev (Per (σ b)) :=
  (hc.global b).per.mono fun h q => funext fun p => h p q

theorem jet_pd (hc : Cloth σ) (b : Bool) (s : Hy Patch) (x r : Hy (V 4))
    (hx : Ev (‖x‖ ≤ 1/4)) :
    SymbolAt .base 1 (-1) (fun y => pd 0 (σ b (s.pt y.1)) y.2) x r := by
  have h := (hc.global b).jet s x r hx
  rw [← zero_sub]
  refine (h.pξ 0).congr ?_
  filter_upwards [h.cd 1] with _ hj
  exact (hj.eventually (by simp)).mono fun y hy =>
    (pξ_eq_pd (hy.differentiableAt (by simp)) _).symm

theorem cd [LocalGeoAPI] (hc : Cloth σ) (b : Bool) :
    Ev (∀ q, ContDiff ℝ 1 (σ b q)) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  intro q r
  obtain ⟨s, hs⟩ := ev_exists.mp (.of_forall (Patch.cover q))
  obtain ⟨x, hx⟩ := ev_exists.mp hs
  have h := (hc.global b).jet s x r (hx.mono fun h => h.1.trans (by norm_num))
  filter_upwards [h.cd 1, hx] with _ h hx
  rw [← hx.2]
  exact h.comp r (contDiffAt_const.prodMk contDiffAt_id)

end

variable [Request] [Design] [Scene] [Stage] [StageCost] [RoughAPI] [LocalGeoAPI]

omit [RoughAPI] in
theorem jet_sample (hc : Cloth σ) (h : Test x p z k) (b : Bool) (s : Hy Patch) :
    Jet 1 (fun y => sampled σ b (s.pt (x y)) (p y)) z := by
  unfold sampled sample
  refine jet_stripe fun a => ?_
  simpa only [Real.rpow_zero] using h.pull (h.root s b a) (.of_forall (space_rootCov ..))
    ((hc.global b).jet s _ _ h.chart)

theorem load [SpectralAPI] (hc : Cloth σ) :
    Load true 1 0 1 (sampled σ) where
  steps := .inl rfl
  symbol b := {
    per := by
      filter_upwards [(metric_coeff b).per, hc.per b] with _ hm hp ξ _ q
      simp only [sampled, hm q, hp q]
    jet s x hx c hpos ξ hξ := by
      simp only [Real.rpow_zero, mul_one]
      exact hc.jet_sample (box_test hx hpos hξ) b s
  }
  seam := {
    val _ _ := by
      filter_upwards [metric_wall, hc.seam] with _ hm hp q hq ξ _
      simp only [sampled, hm q hq, hp q hq]
    der h := by contradiction
  }
  compress := hc.grain.mono fun hg b q ξ hξ => (Grain.sample _ ξ (hg b q)).compress hξ

/-! ### Divided differences

Inside the wide cone the spatial component keeps the whole integration
segment away from the low end relative to the frequency size.
-/

variable {r : Hy (D → V 4)}

omit [RoughAPI] in
theorem jet_segment (hc : Cloth σ)
    (h : Test x (fun y => space (r y)) z k) (hr : Jet k r z)
    (hk : Ev (0 < k)) (s : Hy Patch) (b : Bool) (a : Sense)
    {u : Hy (D → ℝ)} (hu : Jet 1 u z) :
    Jet k⁻¹ (fun y =>
      let q := s.pt (x y)
      pd 0 (σ b q) (bridge (splitMetric b q) a (r y) (u y))) z := by
  let v : Hy (D → V 4) := fun y => bridge (splitMetric b (s.pt (x y))) a (r y) (u y)
  have hv : Jet k v z := by
    have hp := h.root s b a
    exact hp.add (by simpa only [one_mul] using hu.smul (hr.sub hp))
  have he : Ev (space (v z) = space (r z)) := .of_forall (space_bridge ..)
  refine (h.pull hv he (hc.jet_pd b s _ _ h.chart)).mono ?_
  simp only [Real.rpow_neg_one]
  have hw := h.cost he
  calc
    _ ≲[.base] (k⁻¹ * k * (brk (v z))⁻¹) :=
      .of_ev_eq (hk.mono fun h => by rw [inv_mul_cancel₀ h.ne', one_mul])
    _ ≲[.base] (k⁻¹ * brk (v z) * (brk (v z))⁻¹) := .mul (.mul .rfl hw) .rfl
    _ ≲[.base] k⁻¹ := .of_ev_eq (.of_forall (mul_inv_cancel_right₀ (brk_pos _).ne' _))

omit [RoughAPI] in
theorem jet_piece (hc : Cloth σ)
    (h : Test x (fun y => space (r y)) 0 k) (hr : Jet k r 0)
    (hk : Ev (0 < k)) (s : Hy Patch) (b : Bool) (a : Sense) :
    Jet k⁻¹ (fun y =>
      let q := s.pt (x y)
      quotPiece (splitMetric b q) (σ b q) (r y) a) 0 := by
  unfold quotPiece
  refine (AllJetAt.const_smul (AllJetAt.setIntegral_compact
    (A := k⁻¹) (.of_forall (by intro; exact isCompact_Icc)) ?_) (.const _)).mono ?_
  · intro u hu
    have hi : Jet 1 (fun y : D × ℝ => y) (0, u) := by
      apply AllJetAt.id
      refine .of_le (.of_forall (norm_nonneg _)) (hu.mono fun h => ?_)
      rw [Prod.norm_def, norm_zero, Real.norm_of_nonneg h.1]
      exact max_le zero_le_one h.2
    have h' : Test (fun y => x y.1) (fun y : D × ℝ => space (r y.1)) (0, u) k :=
      ⟨h.chart, hi.fst.comp_left h.base, hi.fst.comp_left h.spatial, h.lower, h.nonzero⟩
    exact hc.jet_segment h' (hi.fst.comp_left hr) hk s b a hi.snd

  · simp only [one_mul]
    exact .mul_right .rfl (.const _)

theorem quotient_symbol [ConeAPI] (hc : Cloth σ) (b : Bool) :
    Symbol .base 1 (-1) (dividendQuot σ b) where
  per := by
    filter_upwards [(metric_coeff b).per, hc.per b] with _ hm hp _ _ q
    simp only [dividendQuot, hm q, hp q]
  jet s x p hx hp := by
    have h : Ev (4 * ‖space p‖ < ‖p‖) ∨ Ev (‖p‖ ≤ 4 * ‖space p‖) :=
      ev_or.mp (.of_forall (lt_or_ge ..))
    rcases h with h|h
    · refine SymbolAt.zero.congr ?_
      filter_upwards [h] with _ h
      exact ((continuous_snd.tendsto (x, p)).eventually (quotient_axis h)).mono fun _ he =>
        he _ _
    let r : Hy (PS 4 → V 4) := fun y => p + brk p • y.2
    have ht : Test (fun y => x + y.1) (fun y => space (r y)) 0 (brk p) := by
      refine ⟨by simpa using hx, box_x hx, AllJetAt.pi fun i => (box_p p).apply i.succ, ?_, ?_⟩
      · simp only [r, Prod.snd_zero, smul_zero, add_zero]
        exact (box_lower zero_lt_one (hp.mono le_of_lt)).trans
          ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) h).trans (.mul_left (.const _) .rfl))
      · simp only [r, Prod.snd_zero, smul_zero, add_zero]
        filter_upwards [h, hp] with _ h' hp'
        rarith [h', hp']

    have hw : Symbol .base 1 0 (fun _ => w) :=
      (principal_cone (by norm_num) (by norm_num) (by norm_num)).symbol
    apply SymbolAt.of_box
    simp only [one_mul, Real.rpow_neg_one, dividendQuot, quotient]
    apply jet_mul
    · exact jet_stripe fun a => hc.jet_piece ht (box_p p) (.of_forall (brk_pos _)) s b a
    · simpa only [Real.rpow_zero, mul_one] using (hw.jet s x p hx hp).box

end Cloth

end Testing

/-! ## Hamiltonian symmetries -/

theorem rot4_ortho (q : S3) : (Reflection.rot4 q)ᵀ * Reflection.rot4 q = 1 :=
  ESU.mirrorRot_transpose_mul (0, q)

theorem rot_rad (q : S3) (ξ : V 3) : rad (Reflection.rot q *ᵥ ξ) = rad ξ := by
  have ho : (Reflection.rot q)ᵀ * Reflection.rot q = 1 := ESU.mirrorO_transpose_mul (0, q)
  rw [rad, rad, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec, ho, Matrix.one_mulVec]

theorem offset_rotate (q : S3) (g : Mat 4 4) (ξ : V 3) :
    offset (Reflection.rot4 q * g * (Reflection.rot4 q)ᵀ) (Reflection.rot q *ᵥ ξ) =
      offset g ξ := by
  simp only [offset, rot_rad, hroot_rot _ _ (rot4_ortho q) (ESU.spatialBlock_mulVec_vecT _)]

theorem offset_via (q : S3) (g : Mat 4 4) (ξ : V 3) :
    viaWave q * offset g ξ = offset g ξ * viaWave q := by
  ext i j
  rw [offset, senseDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i.1 = j.1
  · rw [h, mul_comm]
  · simp [viaWave, h]

theorem offset_bar (g : Mat 4 4) (ξ : V 3) : barFiber (offset g (-ξ)) = offset g ξ := by
  ext i j
  rw [barFiber_apply]
  by_cases h : i = j
  · subst j
    have hi : (Swap.rev i).1 = -i.1 := rfl
    simp [offset, senseDiag, hi, hroot_neg]
  · have h' : Swap.rev i ≠ Swap.rev j :=
      fun e => h (Function.Involutive.injective Swap.involutive e)
    simp [offset, senseDiag, h, h']

def which (q : ESU) := decide (0 ≤ ESU.z q)

theorem offsets_piece [StagePt] (q : ESU) (ξ : V 3) :
    piecewise offsets q ξ = offset (bothMetric q) ξ := by
  have h : onSide (which q) q := by
    by_cases h : 0 ≤ ESU.z q <;> simp [which, onSide, h, not_le.mp]
  exact congrArg (fun g => offset g ξ) (splitMetric_eq h)

section
variable [Request] [Design] [Scene] [Stage] [StageCost]

theorem which_rot (r : Reflection) :
    Ev (∀ q : ESU, splitMetric (which (r.map q)) (r.map q) =
      splitMetric (viaSide r (which q)) (r.map q)) := by
  filter_upwards [metric_wall] with _ hm q
  cases r
  · have hz : ESU.z (Reflection.wall.map q) = -ESU.z q := ESU.z_mirror q
    rcases lt_trichotomy (ESU.z q) 0 with h|h|h
    · simp [which, viaSide, hz, h.le, h.not_ge]
    · simp only [which, viaSide, hz, h, neg_zero, le_refl, decide_true]
      exact hm _ (by rw [hz, h, neg_zero])
    · simp [which, viaSide, hz, h.le, h.not_ge]
  · have hz : ESU.z (Reflection.inversion.map q) = ESU.z q := ESU.z_inversion q
    simp [which, viaSide, hz]

theorem turn_offsets [MirrorOK] (f : Flip) :
    Ev (∀ q ξ, turnSpatial f (piecewise offsets) q ξ = piecewise offsets q ξ) := by
  cases f with
  | real => exact .of_forall fun _ _ => offset_bar ..
  | geo r =>
    filter_upwards [which_rot r, StageCost.metric_map] with _ hw hm q ξ
    change viaWave q.2 * offset (splitMetric (which _) _) _ * viaWave _ =
      offset (splitMetric (which q) q) ξ
    rw [hw, hm, offset_rotate, offset_via, mul_assoc, MirrorOK.wave.fiber_inv r, mul_one]
end

/-! Compact form of the wide-cut symbol (for symmetrization). -/

def gap : ASym WaveIx WaveIx := -(symPi - (fun q _ => symPi q 1))

theorem compact_gap [KitSym] [KitSymOK] : CompactSym 1 gap :=
  (KitSymOK.pi.sub KitSymOK.pi.freeze).neg

theorem equiv_gap [KitSym] [KitSymOK] : EquivariantSym viaWaveMat viaWaveMat gap := by
  refine (KitSymOK.pi_equiv.sub ?_).neg
  apply Eventually.of_forall
  intro _ q ζ h
  obtain ⟨h₁, h₂⟩ := Filter.Eventually.self_of_nhds KitSymOK.pi_equiv q ζ h
  exact ⟨h₁, by simpa only [mul_one, mul_eq_one_comm.mp (rot4_ortho q)] using h₂⟩

theorem pi_empty (q : S3) (p : V 4) : symPi q 1 p = phase ESU.eta p := by
  rw [symPi, Matrix.transpose_one, one_mul, mul_one, phase]

theorem foil_offsets [StagePt] : foilSym offsets = splitSym gap := by
  funext b q p
  rw [foilSym, offsets, offset_foil, splitSym]
  simp only [gap, Pi.neg_apply, Pi.sub_apply, pi_empty]
  rfl

/-! ## The Hamiltonian -/

section
variable [Period] [JointAPI]

theorem wide_cut {a : ℝ} (ha : a ≤ 0.82) : wideCut ⊚ coneCut a = coneCut a := by
  nth_rw 1 [← coneCut_mul_coneCut ha]
  rw [← wideCut_rowFin.mul_assoc, wideCut, coneBump_inner (by norm_num), coneCut_mul_coneCut ha]

theorem Narrow.foil_eq {X : WOp} (h : Narrow X) :
    foil X ⊚ coneCut 0.8 = X ⊚ coneCut 0.8 :=
  h.sandwich_eq (b := 0.82) (by norm_num) (by norm_num) (by norm_num) _ wideCut_rowFin
    (wide_cut (by norm_num)) (wide_cut le_rfl)
end

section
variable [Request] [Design] [Scene]

theorem deep_local [TimeAPI] [GalaxyAPI]
    {X : Hy WOp} {A : Hy ℝ} {m : ℝ}
    (h : Ev (LocalTime X (readSlice X))) (hs : Shift .base A m .F .F X) :
    DeepLane .F .F X := by
  refine .of_comm (hs.bound 0).maps fun i => ?_
  filter_upwards [h] with _ h
  have sh := tile_shutter i
  exact (h.comm_scalar (a := fun t => tileFn i t)
    (fun t => congrArg _ (sh.periodic t))
    (Complex.continuous_ofReal.comp sh.smooth.continuous)).symm

theorem deep_foil [RoughAPI] [GalaxyAPI] [ConeAPI] [ConeDeep]
    {X : Hy WOp} {m : ℝ} (h : DeepLane .F .F X) (hs : Shift .base 1 m .F .F X) :
    Deep (foil X) := by
  have rw : Rough coarse 1 0 .F .F wideCut :=
    (principal_cone (by norm_num) (by norm_num) (by norm_num)).smooth.rough.mono_budget
      (Budget.base_le _)
  have w := (deep_cone (by norm_num) (by norm_num) (by norm_num)).lane rw
  have hx := hs.mono_budget (Budget.base_le coarse)
  refine (w.mul (h.mul w hx rw.shift) rw.shift (s := m) ?_).deep
  simpa only [mul_one, add_zero] using! hx.mul rw.shift

end

/-- Support data kept after balance. -/
structure Dressed [Period] (d : Bool) (X : WOp) : Prop where
  strapped : Strapped d X
  balanced : Balanced X
  tight : Tight 20 X

theorem Dressed.narrow [Period] [JointAPI] {d : Bool} {X : WOp} (h : Dressed d X) : Narrow X :=
  h.tight.narrow (by norm_num) h.strapped.sense

theorem Loaded.dressed [HPeriod] [JointAPI] [BaseAPI]
    {d : Bool} {A : Hy ℝ} {m : ℝ} {k : ℕ} {σ : Hy SpSides} {X : Hy WOp}
    (h : Loaded d A m k σ X) : Ev (Dressed d (balance X)) := by
  filter_upwards [h.strapped, h.tight] with _ h₁ h₂
  exact ⟨h₁.balance, balanced_balance _, h₂.balance⟩

section
variable [Request] [Design] [Scene] [Stage]
variable [RoughAPI] [BaseAPI] [JointAPI] [TimeAPI] [GalaxyAPI] [SpatAPI]
variable [ConeAPI] [ConeDeep]

theorem tension_add (X : Hy WOp)
    (hd : Ev (Dressed false X))
    (hg : Gear kitSize 1 2 X (piecewise offsets))
    (hw : Glossy kitSize 1 2 (foil X) (-subSym symPi)) :
    Tension (waveOp + X) (readSlice (waveOp + X)) := by
  have hn := hd.mono fun h => h.narrow
  have hs := hg.shift zero_le_one hn

  have hg' : Gear 1 1 2 (waveOp + X) ham :=
    (Gear.wave.add (hg.mono size_unit)).congr_sym
      (.of_forall fun q ξ _ => by
        simp only [Pi.add_apply, offsets_piece, ham_of_offset, ham])
  have hn' := hn.mono fun h => narrow_waveOp.add h
  have hs' := hg'.shift zero_le_one hn'

  refine {
    regular := filter_all _ =>
      (strapped_waveOp.add (¡hd).strapped).to_exact
        (balanced_waveOp.add (¡hd).balanced) ¡hn' ¡hg'.localTime
    shift := hs'
    deep := (deep_local hg'.localTime hs').deep
    roll := hg'.roll
    sub := ?_
    sub_spatial := ?_
    relative := ?_
    sub_narrow := ?_
    high := ?_
    wide_narrow := ?_
    wide_eq := ?_
    wide_deep := ?_
    wide_glazed := ?_
  }
  all_goals simp only [wide, add_sub_cancel_left]
  · exact hs
  · exact hg.omb
  · exact hg.relative kitSize_small _ (by norm_num)
  · exact hn
  · exact hd.mono fun h => h.tight.high (by norm_num)
  · exact hn.mono fun h => h.wide
  · exact hn.mono fun h => h.foil_eq
  · exact deep_foil (deep_local hg.localTime hs) (hs.mono size_unit)
  · exact hw

variable [StageCost] [KitSym] [KitSymOK] [MirrorOK] [LiftAPI]
variable [SymbolAPI] [SeamAPI] [SpectralAPI] [LocalGeoAPI]

public theorem hamiltonian : ∃ H : Hy WOp, Tension H (readSlice H) := by
  obtain ⟨X, hx⟩ := offsets_load.lift
  refine ⟨_, tension_add _ hx.dressed
    (hx.gear.balance fun f => (turn_offsets f).mono fun h q ξ _ => h q ξ) ?_⟩
  have h := hx.glossy
  simp only [foil_offsets] at h
  simp only [foil_balance]
  exact h.balance compact_gap equiv_gap

@[instance_reducible, expose] public def choose : Chosen where
  h := hamiltonian.choose
  slice := readSlice hamiltonian.choose

public theorem steer : @Steer _ _ _ _ choose := by
  let := choose
  exact ⟨hamiltonian.choose_spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Harness.choose SmoothBranching.ADS.Action.Harness.steer

end

/-! ## Spatial substitute for B

Prepare matching side symbols ("cloth"). The kit only tells us B is
sewn, so we choose symbols using the paired calculus, then compress
those symbols by TT projection and cone cutoff and Hermitian part, cutting
low frequencies at the end to have global symbols.

Then sample and lift. The remainder estimate runs through spacetime
calculations, so we replace the lift by its foil (wide-cut sandwich)
when acting on narrower cones. Likewise for H-N, the path correction
to empty dispersion N.
-/

section
variable [HPeriod] {X Y : Hy WOp} {σ τ : Hy WSides}

theorem Glossy.cut [SymbolAPI] [GlobalAlg] (h : Glossy 1 0 1 X σ) :
    Glossy 1 0 1 X (fun b => cutLow (σ b)) := by
  obtain ⟨_, hg⟩ := h
  refine ⟨_, .mk hg.toSewn fun b => ?_⟩
  have hp := hg.principal b
  refine hp.congr_high hp.symbol.cutLow.symbol 3 (.of_forall fun q p h => ?_)
  change σ b q p = cutLow (σ b) q p
  rw [cutLow, freqCap, Real.smoothTransition.one_of_one_le, one_smul]
  rw [← rad_sq]
  have := sq_le_sq' (by rarith [h, norm_le_rad p] : -rad p ≤ 3) (h.trans_le (norm_le_rad p)).le
  rarith [this]

theorem Glossy.prod [SeamAPI] [SymbolAPI] {m n : ℝ}
    (h : Glossy 1 m 1 X σ) (g : Glossy 1 n 1 Y τ) :
    Glossy 1 (m + n) 1 (X ⊚ Y) (σ * τ) := by
  simpa only [mul_one] using h.mul g

theorem Glossy.lower [PairAPI] [RoughAPI] (h : Glossy 1 0 1 X 0) :
    Shift .base 1 (-1) .F .F X := by
  obtain ⟨_, hg⟩ := h
  simpa only [zero_sub] using
    (hg.toPaired.lower_ff le_rfl hg.principal (.of_forall fun _ _ _ _ _ => rfl)).shift
end

def tw [Period] : WOp := projectTT ⊚ wideCut

section
variable [Period] [JointAPI]

theorem dag_tw : tw† = tw := by
  rw [tw, MatOp.dag_mul, dag_projectTT, dag_wideCut, wideCut, coneBump]
  joint_norm
  apply cjoint_congr
  intros; exact mul_comm ..

theorem compress_tw (X : WOp) (hd : X† = X)
    (ht : X ⊚ projectTT = X) (hc : X ⊚ coneCut 0.02 = X) :
    (tw ⊚ avg X X†) ⊚ tw = X := by
  have he : coneCut 0.02 ⊚ wideCut = coneCut 0.02 := by
    simpa only [MatOp.dag_mul, dag_wideCut, dag_coneCut] using
      congrArg MatOp.dag (wide_cut (a := 0.02) (by norm_num))
  have h : X ⊚ tw = X := by
    rw [tw, ← wideCut_colFin.mul_assoc, ht, ← hc, wideCut_colFin.mul_assoc, he]
  have h' := congrArg MatOp.dag h
  rw [MatOp.dag_mul, dag_tw, hd] at h'
  rw [hd, avg_self, h', h]
end

/-- TT sandwich of the Hermitian part. -/
def polish (p : V 4) (M : WMat) := qw p * avg M Mᴴ * qw p

theorem polish_grain [SpectralAPI] (p : V 4) (M : WMat) :
    Grain (space p) (polish p M) := by
  apply grain_qw
  simp [avg, add_comm]

section
variable [Request] [Design] [Scene] [Stage] [Kit] [KitBasic]

/-! ### Preparing B's symbol -/

theorem exists_cloth [KitSym] [Gloss] [KitGloss] [PairAPI] [SeamAPI] [JointAPI]
    [ConeAPI] [SymbolAPI] [SpectralAPI] [GlobalAlg] :
    ∃ σ : Hy WSides, Cloth σ ∧ Glossy 1 0 1 opB σ := by
  obtain ⟨a, ha, he⟩ := KitGloss.b.exists_match le_rfl
  have hb : Glossy 1 0 1 opB a := Glossy.mono ⟨_, .mk KitGloss.b ha⟩ size_unit
  have ht : Glossy 1 0 1 tw (fun _ _ => qw) :=
    .same (principal_ttCone (by norm_num) (by norm_num) (by norm_num))

  let pre : Hy WSides := fun b q p => polish p (a b q p)
  have hg : Glossy 1 0 1 opB pre := by
    have h := (ht.prod (hb.avg hb.dag)).prod ht
    simp only [add_zero] at h
    exact h.congr
      (filter_all _ => compress_tw opB ¡KitBasic.b_dag ¡KitBasic.b_tt ¡KitBasic.b_cone)
      (fun _ => .of_forall fun _ _ _ => rfl)

  refine ⟨_, .mk (fun b => (hg.symbol b).cutLow) ?_ ?_, hg.cut⟩
  · filter_upwards [he] with _ h q hq
    funext p
    simp only [cutLow, pre, h q hq]
  · exact .of_forall fun _ _ _ => (polish_grain ..).smul _

end

/-! ### Path operator with cone cutoff -/

def cc [Period] := coneBump 0.1 0.2

section
variable [Period] [JointAPI]

theorem cc_outer : coneCut 0.8 ⊚ cc = cc := by
  have h : coneCut 0.2 ⊚ cc = cc := coneBump_outer (by norm_num)
  rw [← h, ← (rowFin_coneCut _).mul_assoc, coneCut_mul_coneCut (by norm_num)]

theorem eq_cc {X Y : WOp} (h : X ⊚ coneCut 0.8 = Y ⊚ coneCut 0.8) :
    X ⊚ cc = Y ⊚ cc := by
  have hc : cc.ColFin := colFin_coneBump _ _
  rw [← cc_outer, ← hc.mul_assoc, h, hc.mul_assoc]

theorem balanced_senseTau : Balanced senseTau :=
  balanced_csp _ fun _ _ _ => by simp [tau_neg]

end

section
variable [Request] [Design] [Scene] [Stage] [Kit] [KitBasic] [JointAPI]

omit [Stage] in
theorem path_cc_eq : Ev ((opD - wideShift) ⊚ cc = opPath ⊚ cc) := by
  filter_upwards [KitBasic.pi_cone, KitBasic.pi_eq] with _ hc he
  rw [he, MatOp.add_mul, MatOp.add_mul] at hc
  exact eq_cc (add_right_cancel hc)

variable [ConeAPI] [SeamAPI] [SymbolAPI] [Path]

omit [Stage] [Kit] [KitBasic] [JointAPI] [SymbolAPI] [Path] in
theorem glossy_cc : Glossy 1 0 1 cc (fun _ _ => innerCut) :=
  .same (principal_cone (by norm_num) (by norm_num) (by norm_num))

theorem glossy_path : Glossy 1 1 1 (opPath ⊚ cc)
    (fun b q p => phase (splitMetric b q) p * innerCut p) := by
  have hd : Glossy 1 1 1 opD (fun _ _ => freeDiag) := .same principal_opD
  have hw : Glossy 1 1 1 wideShift (-subSym symPi) :=
    Glossy.adjust Path.tension.wide_glazed size_unit le_rfl (by norm_num)
  have h := (hd.sub hw).prod glossy_cc
  simp only [add_zero] at h
  refine h.congr path_cc_eq (fun b => .of_forall fun q p _ => ?_)
  change (freeDiag p - -(phase (splitMetric b q) p - symPi q.2 1 p)) * innerCut p = _
  rw [pi_empty, phase_empty, sub_neg_eq_add, add_sub_cancel]

end

/-! ### The remainder

After producing a factorization by the path operator (via the divided
difference), we can balance since B and the path operator already
have these symmetries. This avoids needing symbol invariance of our
particular side representatives.
-/

section
variable [Request] [Design] [Scene] [Kit]

def Factor (X : Hy WOp) : Prop :=
  ∃ G R : Hy WOp, Shift .base 1 (-1) .F .F G ∧ Shift .base 1 (-1) .F .F R ∧
    Ev ((opB - X) ⊚ cc = G ⊚ opPath ⊚ cc + R)

variable [Stage] [KitBasic] [JointAPI] [Path]

omit [Stage] [Path] in
theorem balanced_B : Ev (Balanced opB) := by
  filter_upwards [KitBasic.b_bar, KitBasic.b_reflect .wall, KitBasic.b_reflect .inversion]
    with _ hb hw hi
  exact .of hb (by rintro (_|_) <;> assumption)

theorem Factor.balance [BaseAPI] [RoughAPI] [SeamAPI] [MirrorOK]
    {X : Hy WOp} (h : Factor X) :
    Factor (balance X) := by
  obtain ⟨G, R, hg, hr, he⟩ := h
  refine ⟨_, _, shift_balance hg, shift_balance hr, ?_⟩
  filter_upwards [Path.tension.regular, he, balanced_B] with _ hx he hb
  have hc : cc.ColFin := colFin_coneBump _ _
  have hc' : Balanced cc := balanced_coneBump _ _
  have hp : opPath.ColFin := by
    have ht : Narrow senseTau := narrow_csp _
    exact ht.colFin.sub hx.narrow.colFin
  have hp' : Balanced opPath := balanced_senseTau.sub (.of hx.bar hx.reflect)
  apply_fun Harness.balance at he
  rw [balance_mul_right hc' hc, balance_sub, hb.on_balance, balance_add,
    ← hc.mul_assoc, balance_mul_right hc' hc, balance_mul_right hp' hp,
    hc.mul_assoc] at he
  exact he

variable [PairAPI] [StageCost] [ConeAPI] [LocalGeoAPI] [RoughAPI] [SeamAPI] [SymbolAPI]
variable {σ : Hy WSides}

theorem factor_sample {X : Hy WOp}
    (hc : Cloth σ) (hb : Glossy 1 0 1 opB σ)
    (hx : Loaded true 1 0 1 (sampled σ) X) :
    Factor X := by
  obtain ⟨G, _, h₁, h₂⟩ := Sewn.quant_ff (hc.quotient_symbol)
    (by norm_num : (0 : ℝ) < 30) (by
      filter_upwards [hc.seam, metric_wall] with _ he hm q p _ h
      unfold dividendQuot
      rcases h with h|h
      · rw [he q h, hm q h]
      · rw [le_div_iff₀' (by norm_num)] at h
        simp only [quotient_zero h])
  have hg : Glossy 1 (-1) 1 G (dividendQuot σ) := ⟨_, .mk h₁ h₂⟩

  have hf : Ev (foil X ⊚ cc = X ⊚ cc) := by
    filter_upwards [hx.strapped, hx.tight] with _ hs ht
    exact eq_cc (ht.narrow (by norm_num) hs.sense).foil_eq

  let R : Hy WOp := (opB - X) ⊚ cc - G ⊚ opPath ⊚ cc
  have hr : Glossy 1 0 1 R 0 := by
    have l := (hb.sub hx.glossy).prod glossy_cc
    have r := hg.prod glossy_path
    simp only [neg_add_cancel, add_zero] at l r
    refine (l.sub r).congr ?_ ?_
    · filter_upwards [hf] with _ h
      simp only [R, MatOp.sub_mul, h]
    · intro b
      filter_upwards [hc.cd b, hc.grain] with _ hcd hgrain q p _
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, ← mul_assoc]
      exact quotient_spec (hcd q) (hgrain b q) _ _

  exact ⟨G, R, hg.rough.shift, hr.lower, .of_forall (add_sub_cancel ..).symm⟩

/-! ### Finishing -/

variable [KitSym] [Gloss] [KitGloss] [BaseAPI] [MirrorOK] [GlobalAlg]
variable [SpectralAPI] [SpatAPI] [TimeAPI]

public theorem lower_exists : ∃ l : Lower, @Precise _ _ _ _ l := by
  obtain ⟨_, hc, hb⟩ := exists_cloth
  obtain ⟨X, hx⟩ := hc.load.lift
  obtain ⟨a, hg⟩ := hx.gear.balance_exists
  have hd := hx.dressed

  let l : Lower := { pt := ⟨balance X, readSlice (balance X)⟩ }
  refine ⟨l, {
    regular := ?_
    tt := hd.mono fun h => h.strapped.image rfl
    stt := filter_all _ => (¡hd).strapped.slice_tt ¡hg.localTime
    high := hd.mono fun h => h.tight.high (by norm_num)
    shift := hg.shift le_rfl (hd.mono fun h => h.narrow)
    roll := ⟨a, hg.roll⟩
    factor := (factor_sample hc hb hx).balance
  }⟩
  filter_upwards [hd, hg.localTime] with _ h hl
  exact h.strapped.to_exact h.balanced h.narrow hl

@[instance_reducible, expose] public def lower : Lower := lower_exists.choose
public theorem precise : @Precise _ _ _ _ lower := lower_exists.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Harness.lower SmoothBranching.ADS.Action.Harness.precise

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness
