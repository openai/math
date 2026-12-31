module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Core
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play

open scoped Names

open_stabilization_methods

/-!
# Playback: rank

Rank on played variations, including seam pins. See Hg.
Start with a recovered play as in `Core`. We want linear
surjectivity with controls (tape columns and finite auxiliary
variables), on true played variations at every unit twist.
As in `Core`, we use `RentAPI`, an estimate modulo tape columns.

* `matrix`: system we aim to cover. Probe a coefficient input to
  get a trial field, listen with a tape to that field and encode the
  response; want the coefficients back. Include row test `f`.
  Thus a compact perturbation of identity, augmented with control
  inputs and finite output.
* `Test`: criterion using trial error and the rent estimate.
  We require a raw correction with one smallness property (`gap`),
  and can then add tape to get true error small (`Test.hit`).
  Thus the matrix nearly covers the unit ball.
* `Test.pins`: finite-dimensioned input and matching test for
  injectivity of the matrix. `Test.high`: transfer this injectivity
  to played variations, testing now with a companion row `g`.
  Thus by Fredholm count for true returns (`PinAPI`), full rank!
* How to get the test: choose the codec to accommodate a changing
  unit twist, and aim using seed hypotheses and the smoothing size
  of the echo (`Desk.seed_aim`). Probes converge compactly.
  We can aim for the shadow probe and transport the correction,
  still with gap small by smoothing Taylor properties.
* `Desk.plays`: application at a recovered play (`Hit`), by
  choosing rows depending on the twist regime.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching SmoothBranching.Stab

open Phi Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Codec Branching.Micro SmoothBranching.Micro Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Set Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Cx ENat Quick
attribute [local instance 1900] Cx.instNormedSpaceReal

local notation "F" => Ground (Ten ℝ)
local notation "WC" => Cx F

variable {θ : Turf} {τ : Take θ} {p : Props} {r : Gear.Rack} {C : ℝ}

/-! ## Slow change of twist

On compact time intervals we can pass between twists even at
high regularity. We can detect smallness of a twisted error by
looking at a single compact window.
-/

section

variable {P : ℝ} {z : ℂ}

lemma spread {W : Type} [AddCommGroup W] {q : Gauge W}
    (hp : 0 < P) (hz : ‖z‖ = 1) {k : ℕ} {f : ℂ → ℝ → W} {a b r : ℝ}
    (hw : a + P + 2*k ≤ b)
    (tw : ∀ (n : ℤ) w t, f w (t + n • P) = f (w * z^n) t)
    (h : ∀ w, ‖w‖ ≤ 1 → q.cube k (Icc a b) (f w) r) :
    ∀ w, ‖w‖ ≤ 1 → q.cube k univ (f w) r := by
  induction k generalizing a b f r with
  | zero =>
    intro w wn
    refine Gauge.cube_zero_iff.mpr ⟨(Gauge.cube_zero_iff.mp (h w wn)).1, fun t _ => ?_⟩
    obtain ⟨n, hlo, hhi⟩ := (existsUnique_add_zsmul_mem_Ico hp t a).exists
    have e := tw (-n) w (t + n • P)
    rw [neg_smul, add_neg_cancel_right] at e
    rw [e]
    exact Gauge.cube_apply (h _ (by rwa [norm_mul, norm_zpow, hz, one_zpow, mul_one]))
      ⟨hlo, hhi.le.trans (by simpa using hw)⟩
  | succ k ih =>
    intro w wn
    refine Gauge.cube_succ_iff.mpr ⟨?_, fun u d hd hu => ?_⟩
    · have low := ih (show a + P + 2*k ≤ b from le_trans
          (add_le_add_right (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Nat.le_succ _)) (by norm_num)) _) hw)
        tw (fun w wn => Gauge.cube_of_le (h w wn) (Nat.le_succ _)) w wn
      exact Gauge.cube_zero_iff.mp (Gauge.cube_of_le low (Nat.zero_le _))
    · refine Gauge.cube_mono (ih (a := a+1) (b := b-1)
        (f := fun w t => f w (t+u) - f w t) ?_ ?_ ?_ w wn) (subset_univ _)
      · rw [Nat.cast_add, Nat.cast_one] at hw
        linarith only [hw]
      · intro n w t
        rw [add_right_comm, tw, tw]
      · intro w wn
        refine Gauge.cube_mono (Gauge.cube_delta (h w wn) hd.1 hd.2 hu) ?_
        rintro t ⟨ht, ht'⟩
        obtain ⟨hl, hr⟩ := abs_le.mp (hu.trans hd.2)
        refine ⟨⟨(le_add_of_nonneg_right zero_le_one).trans ht,
          ht'.trans (sub_le_self _ zero_le_one)⟩, ?_, ?_⟩
        · linarith only [ht,hl]
        · linarith only [ht',hr]

lemma spread_ws {v : WC} {a b r s : ℝ} {k : ℕ}
    (hp : 0 < P) (hz : ‖z‖ = 1) (hw : a + P + 2*k ≤ b)
    (tw : v.Twist P z) (h : (WS s k (Icc a b)).cx v r) :
    (WS s k univ).cx v r :=
  WS_valid.cx_unit_iff.mpr (spread hp hz hw (fun n => tw.zsmul n)
    (WS_valid.cx_unit_iff.mp h))

variable {v : WC} {k : ℕ} {T : Set ℝ}

lemma iso_rg_cx {r : ℝ} (hv : (Iso k T).cx v r) {i j} (h : i+j = k) :
    (Rg i j T).cx v r :=
  Drop.cx (show Drop (Iso k T : Gauge F) (Rg i j T) from
    ⟨fun g => Iso_rg g h.le⟩) |>.ball hv

lemma rg_iso_cx (b : ℕ → ℝ) (hv : ∀ i j : ℕ, i+j = k → (Rg i j T).cx v (b j)) :
    (Iso k T).cx v (2^k * ∑ j ∈ Finset.range (k+1), b j) := by
  refine Iso_valid.cx_unit_iff.mpr (fun w hw => Iso_of_rg fun i j h => Rg_valid.mono
    (Rg_valid.cx_unit_iff.mp (hv i j h) w hw) (Finset.single_le_sum (f := b) ?_ ?_))
  · intro l hl
    have le := Finset.mem_range.mp hl
    exact Rg_valid.cx.nonneg (hv (k-l) l (by omega))
  · exact Finset.mem_range.mpr (by omega)

lemma pitch_iso (P : ℝ) (z y : ℂ) (hv : (Iso k T).cx.mem v) :
    (Iso k T).cx.mem (pitch P z y v) :=
  let ⟨r, hv⟩ := hv
  ⟨_, rg_iso_cx (fun j => toll P j * r) (fun _ _ h =>
    mod_phase (Gauge.ofNorm_valid.cube ..) P (y/z) (iso_rg_cx hv h))⟩

lemma pitch_iso_near (P : ℝ) {y : Hy ℂ} (hz : ‖z‖ = 1) (hy : Near (𝓝 z) y)
    (hv : (Iso k univ).cx.mem v) (ht : Bornology.IsBounded T) :
    pitch P z y v - v ≺₀g[(Iso k T).cx] 1 := by
  obtain ⟨D, hD⟩ := ht.exists_norm_le
  obtain ⟨r, hv⟩ := hv
  have vt : (Iso k T).cx v r := Iso_valid.cx_unit_iff.mpr (fun w hw =>
    Iso_mono (Iso_valid.cx_unit_iff.mp hv w hw) (subset_univ _))
  refine ⟨_, .of_forall (rg_iso_cx (fun j => tollNear P j D (y/z) * r)
    (fun _ _ h => mod_phase_sub (Gauge.ofNorm_valid.cube ..) P (y/z) (iso_rg_cx vt h) hD)),
    Budget.little_base.mpr (little_one_iff.mpr (near_zero_iff.mp ?_))⟩
  have ratio := hy.tendsto.div_const z
  rw [div_self (unit_ne hz)] at ratio
  have one j := ((tollNear_tendsto P j D).comp ratio).mul_const r
  have sum := (tendsto_finsetSum (Finset.range (k+1)) (fun j _ => one j)).const_mul (2^k)
  simp only [zero_mul, Finset.sum_const_zero, mul_zero] at sum
  exact sum

lemma Chord.pitch {s : ℝ} {y : ℂ} (h : Chord (WS s k univ) P z v)
    (hp : 0 < P) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    Chord (WS s k univ) P y (pitch P z y v) :=
  ⟨h.toKey.pitch hp hz hy, let ⟨_, hv⟩ := h.mem; ⟨_, pitch_ws _ _ _ hv⟩⟩

lemma Chord.pitch_high [RegAPI] [Ha.PanelAPI] {y : ℂ} (h : Chord (High θ) P z v)
    (hv : θ.Valid) (hp : 0 < P) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    Chord (High θ) P y (Play.pitch P z y v) :=
  have low := (h.drop (high_limp hv)).pitch hp hz hy
  have iso := pitch_iso P z y (high_iso.cx.mem h.mem)
  ⟨low.toKey, mem_cx high_valid (fun w =>
    high_mem hv ((low.ok hv).canon w).1 (mem_probe iso w) le_rfl)⟩

end

/-! ## The codec at two twists -/

abbrev Thin (θ : Turf) := Rich θ θ.xlo univ

structure Dial where
  probe : Cx X →ₗ[ℝ] WC
  encode : WC →ₗ[ℝ] Cx X

structure Clear (θ : Turf) (P : ℝ) (z : ℂ) (d : Dial) : Prop where
  probe x : Chord (Limp θ) P z (d.probe x)
  cost : ∃ L : ℝ, ∀ x, ‖x‖ ≤ 1 → (Limp θ).cx (d.probe x) L
  back {v} (h : Chord (Thin θ) P z v) : d.probe (d.encode v) = v
  compact (r : ℝ) : ∃ K : Set (Cx X), IsCompact K ∧
    ∀ v, Key P z v → (Thin θ).cx v r → d.encode v ∈ K

def Brief (θ : Turf) (P : ℝ) (z : ℂ) (d : Dial) (fee : ℝ) : Prop :=
  ∀ v, Key P z v → (Thin θ).cx v fee → ‖d.encode v‖ < 1/2

section
variable [Radio]

def tuning (τ : Take θ) (z y : ℂ) : Dial where
  probe := (pitch τ.P z y ∘ₗ sing (panel τ) z).restrictScalars ℝ
  encode := (hum (panel τ) z ∘ₗ lower τ.P z y).restrictScalars ℝ

lemma probe_tuning (τ : Take θ) (z y : ℂ) (x) :
    (tuning τ z y).probe x = pitch τ.P z y (sing (panel τ) z x) := by
  simp only [tuning, LinearMap.restrictScalars_apply, LinearMap.comp_apply]

lemma encode_tuning (τ : Take θ) (z y : ℂ) (v) :
    (tuning τ z y).encode v = hum (panel τ) z (lower τ.P z y v) := by
  simp only [tuning, LinearMap.restrictScalars_apply, LinearMap.comp_apply]

structure Tone (τ : Take θ) (z : ℂ) : Prop where
  unit : ‖z‖ = 1
  good : (panel τ).Good
  facts : (panel τ).Facts

namespace Tone

variable {z y : ℂ} (h : Tone τ z)
include h

lemma sing_chord (x) : Chord (Limp θ) τ.P z (sing (panel τ) z x) :=
  ⟨sing_key h.facts h.good.pos h.unit x, sing_mem h.facts z x⟩

lemma brief : ∃ fee > (0 : ℝ), ∀ y : ℂ, ‖y‖ = 1 → Brief θ τ.P y (tuning τ z y) fee := by
  obtain ⟨L, hL, g⟩ := hum_bound h.facts h.good.pos
  have ht := toll_pos τ.P (θ.xt + 1)
  refine ⟨(1/3/L)/_, div_pos (div_pos (by norm_num) hL) ht, fun y hy v hv b => ?_⟩
  rw [encode_tuning]
  refine lt_of_le_of_lt (g h.unit (hv.lower h.good.pos h.unit hy) (lower_ws _ _ _ b)) ?_
  change L * (toll τ.P (θ.xt + 1) * _) < _
  rw [mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ hL.ne']
  norm_num

lemma clear [RegAPI] [Ha.PanelAPI] (hy : ‖y‖ = 1) :
    Clear θ τ.P y (tuning τ z y) where
  probe x := by rw [probe_tuning]; exact (h.sing_chord x).pitch h.good.pos h.unit hy
  cost := by
    simp only [probe_tuning]
    obtain ⟨L, g⟩ := sing_bound h.facts z
    exact ⟨_, fun x hx => pitch_ws _ _ _ (g.2 hx)⟩
  back {v} hv := by
    rw [probe_tuning, encode_tuning]
    obtain ⟨_, b⟩ := hv.mem
    have a := sing_hum h.facts h.good Ha.PanelAPI.goodI.out h.unit
      (hv.toKey.lower h.good.pos h.unit hy) ⟨_, lower_ws _ _ _ b⟩
    exact (congrArg (pitch τ.P z y) a).trans (pitch_lower ..)
  compact r := by
    simp only [encode_tuning]
    obtain ⟨K, hc, g⟩ := hum_compact h.facts h.good Ha.PanelAPI.goodI.out
      (toll τ.P (θ.xt + 1) * r)
    exact ⟨K, hc, fun _ k b => g h.unit (k.lower h.good.pos h.unit hy) (lower_ws _ _ _ b)⟩

end Tone
end

/-! ## Finite pin reduction

The system for the rank calculation is a compact perturbation,
augmented with tape controls and row conditions. First isolate
a sufficient test for full rank, by reduction to finite pins.
-/

variable [Cusp.Engine] [Tracks]

abbrev Stamp := WC →ₗ[ℂ] WC

variable (U O : Type) [AddCommGroup U] [Module ℝ U]
  [NormedAddCommGroup O] [NormedSpace ℝ O]

/-- A finite row, to be used on fields (+ auxiliaries). -/
abbrev Label := WC × U →ₗ[ℝ] O

/-- Pin row, to be used on full songs (+ auxiliaries). -/
abbrev PinRow (θ : Turf) (U O : Type) [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup O] [NormedSpace ℝ O] :=
  Cx (Song θ) × U →ₗ[ℝ] O

variable {U O}

/-- Field row and pin row agree when testing for injectivity. -/
def Matches (τ : Take θ) (z : ℂ) (f : Label U O) (g : PinRow θ U O) : Prop :=
  ∀ s c, g (s,c) = 0 → Normalized z s ∧
    ((z = 1 → Cx.map τ.signal (voice s) = 0) → f (voice s, c) = 0)

/-- Achievable rank at a twist with a given pin row. -/
structure HighRank (τ : Take θ) (z : ℂ) (g : PinRow θ U O) : Prop where
  controls : τ.Controls z (fun x => ∀ w, Page.Built θ (x w))
  onto (o : O) : ∃ (t : Sheet θ), ∃ s c, τ.Wind z t.val s ∧ g (s,c) = o

def matrix (p : Props) (τ : Take θ) (z : ℂ) (f : Label U O) (d : Dial) (A : Stamp) :
    Cx X × (Sheet θ × U) →ₗ[ℝ] Cx X × O where
  toFun x := (x.1 - d.encode (A (d.probe x.1) + reel p τ z x.2.1), f (d.probe x.1, x.2.2))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    refine Prod.ext ?_ (f.map_add (d.probe x.1, x.2.2) (d.probe y.1, y.2.2))
    simp only [Prod.fst_add]
    rw [sub_add_sub_comm, add_add_add_comm (d.encode _) (d.encode (A (d.probe y.1)))]
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    refine Prod.ext ?_ (f.map_smul c (d.probe x.1, x.2.2))
    rw [A.map_smul_of_tower, ← smul_add, map_smul, ← smul_sub]
    rfl

def gap (p : Props) (τ : Take θ) (u v : WC) : WC :=
  Cx.map (τ.send p) v - Cx.map (τ.echo p) (u+v)

abbrev Fine (θ : Turf) := Good θ θ.xlo univ

/-- Single-parameter criterion. For each unit target we need a
correction to the probe so that the gap (the residual accounting
for both probe and correction) is small and the row nearly right.
The fee and budget `ε` are used to tell "small", via the rent rule.
-/
structure Test (p : Props) (τ : Take θ) (z : ℂ) (f : Label U O)
    (d : Dial) (fee ε : ℝ) : Prop where
  unit : ‖z‖ = 1
  clear : Clear θ τ.P z d
  brief : Brief θ τ.P z d fee
  admits : Admits p τ
  rent : Rent p τ θ.xlo ε fee
  continuous : Continuous (fun x => f (d.probe x, 0))
  aim (y : Cx X × O) (hy : ‖y‖ ≤ 1) :
    ∃ v c, Chord (Loft θ θ.xlo) τ.P z v ∧
      (Fine θ).cx (gap p τ (d.probe y.1) v) ε ∧
      ‖f (d.probe y.1 + v, c) - y.2‖ < 1/2

section

variable {z : ℂ} {d : Dial} {A : Stamp} {f : Label U O}
  {fee ε : ℝ}

omit [Tracks] in
lemma matrix_eq (x) :
    matrix p τ z f d A x =
      (x.1 - d.encode (A (d.probe x.1) + reel p τ z x.2.1), f (d.probe x.1, x.2.2)) := rfl

namespace Test

variable (h : Test p τ z f d fee ε) (a : Listens p τ z A)
include h

omit [Tracks] in
lemma level : Step θ θ.xlo := lo h.admits.basic.valid

include a

lemma track_loft {u : WC} (ht : u.Twist τ.P z) (hb : (Limp θ).cx.mem u) :
    Chord (Loft θ θ.xlo) τ.P z (A u) := by
  obtain ⟨tw, wv, can, _⟩ := a.response ht hb
  obtain ⟨_, b⟩ := hb
  obtain ⟨_, g⟩ := a.bound
  refine ⟨⟨tw, fun w => filed (can w)⟩, mem_cx loft_valid fun w => ?_⟩
  exact h.level.loft ⟨_, Gauge.cx_apply (g _ _ ht b) w⟩ (mem_probe wv w)

lemma compact : ∃ K : Set (Cx X), IsCompact K ∧ ∀ x, ‖x‖ ≤ 1 →
    x - (matrix p τ z f d A (x,0)).1 ∈ K := by
  obtain ⟨L, b⟩ := h.clear.cost
  obtain ⟨M, g⟩ := a.bound
  obtain ⟨K, hc, mem⟩ := h.clear.compact (M * L)
  refine ⟨K, hc, fun x hx => ?_⟩
  rw [matrix_eq, Prod.fst_zero, map_zero, add_zero, sub_sub_cancel]
  have v := h.clear.probe x
  exact mem _ (h.track_loft a v.twist v.mem).toKey
    (h.level.plus_rich.cx.ball (g _ _ v.twist (b x hx)))

variable [TaylorAPI] [ColumnAPI]

lemma hit (y : Cx X × O) (hy : ‖y‖ ≤ 1) :
    ∃ x, ‖y - matrix p τ z f d A x‖ < 1/2 := by
  obtain ⟨v, c, hv, gap, e⟩ := h.aim y hy
  have low := hv.drop loft_soft
  have u := (h.clear.probe y.1).add WS_valid low
  have b := hv.sub loft_valid (h.track_loft a u.twist u.mem)
  have fit (w) : Fits p τ ((v - A (d.probe y.1 + v)) w)
      (Play.gap p τ (d.probe y.1) v w) :=
    Fits.sub
      (fun t => ((TaylorAPI.correct h.admits.trial).send (mem_probe low.mem w) t).symm)
      ((a.response u.twist u.mem).2.2.2 w)
  obtain ⟨s, hs⟩ := h.rent h.unit b fit gap
  have k := b.toKey.sub (reel_loft h.level h.admits h.unit s).toKey
  refine ⟨(y.1 + d.encode v, s, c), ?_⟩
  rw [norm_sub_rev, matrix_eq, map_add d.probe, h.clear.back (hv.drop loft_rich)]
  refine max_lt ?_ e
  dsimp only [Prod.fst_sub]
  rw [sub_right_comm, add_sub_cancel_left, ← map_sub, ← sub_sub]
  exact h.brief _ k hs

lemma pins [FiniteDimensional ℝ O] : Pinned (matrix p τ z f d A) := by
  obtain ⟨_, hc, hm⟩ := h.compact a
  refine pinned (P := fun n => (projC n).restrictScalars ℝ)
    (fun n => ?_) projC_le projC_tendsto (h.hit a) h.continuous hc hm
  have := finite_projC n
  have fd : Module.Finite ℝ (projC n).range := Module.Finite.trans ℂ _
  exact fd

omit [TaylorAPI] in
lemma wind {g : PinRow θ U O} (m : Matches τ z f g)
    {t : Sheet θ} {s c} (w : τ.Wind z t.val s) (hs : g (s,c) = 0) :
    matrix p τ z f d A (d.encode (voice s), t, c) = 0 ∧
      (d.encode (voice s) = 0 → t = 0 → s = 0) := by
  obtain ⟨n, row⟩ := m s c hs
  obtain ⟨tw,b,sig,eq,uniq⟩ := a.wind t.allowed w n
  have e : A (voice s) + reel p τ z t = voice s := eq
  have k := (h.track_loft a tw b).add loft_valid (reel_loft h.level h.admits h.unit t)
  have back : d.probe (d.encode (voice s)) = voice s := by
    apply h.clear.back
    rw [← e]
    exact k.drop loft_rich
  refine ⟨?_, fun h0 ht => uniq ?_ (ht ▸ rfl)⟩
  · simp only [matrix_eq, back, e, row sig, sub_self]
    rfl
  · exact back.symm.trans (by rw [h0, map_zero])

lemma high [StateAPI] [PinAPI] [FiniteDimensional ℝ O]
    {g : PinRow θ U O} (m : Matches τ z f g) {k} (v : τ.Venue k) :
    HighRank τ z g := by
  obtain ⟨N,_,_,_,γ,P,uniq⟩ := h.pins a
  let tape : N × O →ₗ[ℝ] Cx Page :=
    ((Cx.subspace _).subtype.restrictScalars ℝ) ∘ₗ LinearMap.fst .. ∘ₗ γ
  let i := LinearMap.fst ℝ (N × O) (Cx (Song θ))
  let j := LinearMap.snd ℝ (N × O) (Cx (Song θ))
  let input := d.encode ∘ₗ voice.restrictScalars ℝ ∘ₗ j
  let rhs := LinearMap.snd .. ∘ₗ γ ∘ₗ i
  let pin := (P ∘ₗ input.prod i).prod (g ∘ₗ j.prod rhs)
  have hi : ∀ x ∈ τ.windKernel z tape, pin x = 0 → x = 0 := by
    rintro ⟨e,s⟩ hx eq
    have w : τ.Wind z (γ e).1.val s := Take.mem_windKernel.mp hx
    have zero : g (s,(γ e).2) = 0 := congrArg Prod.snd eq
    obtain ⟨z, u⟩ := h.wind a m w zero
    obtain ⟨r, rfl⟩ := uniq _ e z (congrArg Prod.fst eq)
    exact Prod.ext rfl (u r (by rw [map_zero]; rfl))
  have cnt := PinAPI.wind v (v.pitch h.unit) tape
    (fun e w => ((γ e).1.built w).wrap)
  obtain ⟨controls, onto⟩ := cnt.pinned rfl pin hi
  refine ⟨controls.mono ?_, fun o => ?_⟩
  · rintro _ ⟨e,rfl⟩ w
    exact (γ e).1.built w
  · obtain ⟨⟨e,s⟩, x, y⟩ := onto (0,o)
    exact ⟨(γ e).1, s, (γ e).2, Take.mem_windKernel.mp x, congrArg Prod.snd y⟩

end Test
end

/-! ## Glide between twists -/

variable {z : ℂ} {y : Hy ℂ}

structure Glide (τ : Take θ) (z : ℂ) (y : Hy ℂ) (v : WC) (v' : Hy WC) : Prop where
  chord : Chord (Limp θ) τ.P z v
  actual : Ev (Chord (Limp θ) τ.P y v')
  near : Approaches θ.xlo θ.xt (Ev (y = z)) v' v

structure Arc [Radio] (τ : Take θ) (z : ℂ) (y : Hy ℂ) : Prop extends Tone τ z where
  pulse : Ev (‖y‖ = 1)
  near : Near (𝓝 z) y

section
omit [Cusp.Engine] [Tracks]
variable {v : WC} {v' : Hy WC}

lemma Glide.add {u : WC} {u' : Hy WC}
    (h : Glide τ z y u u') (k : Glide τ z y v v') :
    Glide τ z y (u+v) (u'+v') :=
  ⟨h.chord.add WS_valid k.chord, (h.actual.and k.actual).mono (fun b => b.1.add WS_valid b.2),
    h.near.add k.near⟩

variable [Radio] (a : Arc τ z y)
include a

lemma Arc.glide (c : Chord (Limp θ) τ.P z v) :
    Glide τ z y v (pitch τ.P z y v) :=
  ⟨c, a.pulse.mono (c.pitch a.good.pos a.unit),
    (Approaches.const c.mem).pitch_near _ a.unit a.near⟩

lemma Arc.glided {x : Hy (Cx X)} (hx : Ev (‖x‖ ≤ 1)) :
    ∃ w, Glide τ z y (sing (panel τ) z w) ((tuning τ z y).probe x) := by
  simp only [probe_tuning]
  obtain ⟨w, hw⟩ := sing_shadow a.facts z hx
  have c := a.sing_chord w
  exact ⟨w, c, a.pulse.mono (fun hy => (a.sing_chord x).pitch a.good.pos a.unit hy),
    (Approaches.global c.mem hw).pitch_near _ a.unit a.near⟩

end

/-! ## Transporting the gap -/

section
omit [Cusp.Engine] [Tracks]
variable {E : Type} [AddCommGroup E] [Module ℝ E] {q : Gauge E} {x : Hy (Cx E)}

lemma little_probe (h : x ≺₀g[q.cx] 1) (w : ℂ) :
    x w ≺₀g[q] 1 :=
  h.map_constant ‖w‖ (.of_forall fun b => by rw [mul_comm]; exact Gauge.cx_apply b w)

lemma little_cx (hq : q.Valid) (h : ∀ w, x w ≺₀g[q] 1) : x ≺₀g[q.cx] 1 := by
  have t (w : ℂ) : q.Tendsto (fun i => @x i w) uf 0 :=
    hq.tendsto_uf_iff.mpr (by simpa only [sub_zero] using h w)
  have a : q.cx.Tendsto (@x) uf 0 := hq.cx_tendsto.mpr ⟨t _, t _⟩
  simpa only [sub_zero] using hq.cx.tendsto_uf_iff.mp a

end

variable [Radio] [RegAPI] [Ha.PanelAPI] [TaylorAPI]

section
omit [Tracks]

omit [TaylorAPI] [Radio] [Cusp.Engine] in
lemma Chord.sendable (h : θ.Valid) {P v} (c : Chord (High θ) P z v) (w) :
    (v w).Per univ ∧ (Iso (θ.pct 72) univ).mem (v w) :=
  ⟨(((c.drop (high_limp h)).ok h).canon w).1, mem_probe (high_iso.cx.mem c.mem) w⟩

variable {η : Hy (Take θ)} (ref : Original p τ) (variant : Variant p τ η)
  (a : Arc τ z y)
  {u v : WC} {u' : Hy WC}
  (hu : Glide τ z y u u') (hv : Chord (High θ) τ.P z v)
include ref variant a hu hv

lemma gap_slab {n : ℕ} (hn : 0 < n) :
    gap p η u' (pitch τ.P z y v) - gap p τ u v
      ≺₀g[(Good θ θ.xlo (Icc 0 (n*τ.P))).cx] 1 := by
  refine little_cx WS_valid (fun w => ?_)
  have h := a.good.valid
  have g := hu.add (a.glide (hv.drop (high_limp h)))
  have echo := TaylorAPI.near_echo ref variant (.inr ⟨n,hn,rfl⟩)
    (mem_probe g.chord.mem w) (g.actual.mono fun c => mem_probe c.mem w)
    (little_probe (g.near.slab _ (.inr isCompact_Icc.isBounded)) w)
  have c := hv.sendable h w
  have send := TaylorAPI.near_send ref variant (.inr ⟨n,hn,rfl⟩) c.1 c.2
    (a.pulse.mono (fun e => (hv.pitch_high h a.good.pos a.unit e).sendable h w))
    (little_probe (pitch_iso_near τ.P a.unit a.near (high_iso.cx.mem hv.mem)
      isCompact_Icc.isBounded) w)
  exact (WS_valid.evValid.sub ((lo h).good_hi.ultra send) echo).congr
    (.of_forall (sub_sub_sub_comm ..))

lemma gap_global {ε : ℝ} (he : 0 < ε)
    (ad : Ev (Admits p η)) (b : (Fine θ).cx (gap p τ u v) (ε/2)) :
    Ev ((Fine θ).cx (gap p η u' (pitch τ.P z y v)) ε) := by
  have hp : 0 < τ.P := a.good.pos
  let k := θ.xt - 1
  obtain ⟨n, wn⟩ := exists_nat_gt ((τ.P + 2*k)/τ.P)
  have hn : 0 < n := by exact_mod_cast (lt_trans (by positivity) wn : (0 : ℝ) < n)
  have wide : 0 + τ.P + 2*k ≤ n * τ.P := by rw [zero_add]; exact ((div_lt_iff₀ hp).mp wn).le
  have tiny := WS_valid.cx.evValid.little_one.mp (gap_slab ref variant a hu hv hn) _ (half_pos he)
  filter_upwards [tiny, variant.fixed, ad, hu.actual, a.pulse] with _ t fix ad u'c hy
  refine spread_ws hp hy wide ?_ ?_
  · have c := TaylorAPI.correct ad.trial
    have g := (hv.drop (high_limp a.good.valid)).pitch hp a.unit hy
    have g' := u'c.add WS_valid g
    have send := (c.twist (z := y) g.mem (by rw [fix.1]; exact g.twist)).1
    have echo := (c.twist (z := y) g'.mem (by rw [fix.1]; exact g'.twist)).2
    rw [fix.1] at send echo
    exact send.sub echo
  · simpa only [sub_add_cancel, add_halves] using
      WS_valid.cx.add t (ws_mono_cx b (subset_univ _))

end

/-! ## The unit-ball correction test

Aim using a seed solution: at the seed we can hit the row exactly
with as small a gap as desired; this suffices with the uniform
rent estimate. The probe codec is chosen so compact convergence
works both for aiming and for the needed row continuity on probes.
-/

structure Address (p : Props) (τ : Take θ) (z : ℂ) (y : Hy ℂ)
    (f : Label U O) (l : Hy (Label U O)) : Prop extends Arc τ z y where
  color (o : O) :
    ∃ v c, Chord (High θ) τ.P z v ∧ Cx.map (act p τ) v = 0 ∧ f (v,c) = o
  close {u : WC} {u' : Hy WC} (hu : Glide τ z y u u') (c : U) :
    Near (𝓝 (f (u,c))) (l (u',c))

variable {f : Label U O} {l : Hy (Label U O)}

omit [Cusp.Engine] [Tracks] [RegAPI] [Ha.PanelAPI] [TaylorAPI] in
lemma Address.continuous [FiniteDimensional ℝ O]
    (b : Address p τ z y f l) :
    Ev (Continuous (fun x => l ((tuning τ z y).probe x, 0))) := by
  apply ev_continuous_of_precompact (L := l ∘ₗ (tuning τ z y).probe.prod 0)
  intro x hx
  obtain ⟨_, g⟩ := b.glided hx
  exact ⟨_, b.close g 0⟩

variable {A B J : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

variable {σ : Hy (Cut A B J)} {a : A} {D : Rows A B J}

variable [Gear.Climate]

namespace Desk

variable (h : Desk r p C τ a D σ) (b : Address p τ z y f l)
include h b

omit [Tracks] in
lemma seed_aim {ε : ℝ} (he : 0 < ε) (x : Cx X) (o : O) :
    ∃ v c, Chord (High θ) τ.P z v ∧
      (Fine θ).cx (gap p τ (sing (panel τ) z x) v) ε ∧
      f (sing (panel τ) z x + v, c) = o := by
  let S := sing (panel τ) z
  obtain ⟨L, g⟩ := sing_bound b.facts z
  obtain ⟨D, _, echo⟩ := h.echo_fee (lo h.valid)
  have t := (((projC_tendsto x).sub_const x).norm.const_mul L).const_mul D
  rw [sub_self, norm_zero, mul_zero, mul_zero] at t
  obtain ⟨n, hn⟩ := (t.eventually (ge_mem_nhds he)).exists
  obtain ⟨v, hv, av⟩ := h.source b.unit (b.sing_chord (projC n x))
    (sing_proj b.facts z x n _)
  obtain ⟨w, c, hw, aw, e⟩ := b.color (o - f (S x + v, 0))
  refine ⟨v+w,c,hv.add high_valid hw, ?_, ?_⟩
  · have eq : gap p τ (S x) (v+w) = Cx.map (τ.echo p) (S (projC n x - x)) := by
      change Cx.map (τ.send p) (v+w) - _ = _
      rw [add_comm (S x), map_add (Cx.map (τ.echo p)), ← sub_sub]
      change Cx.map (act p τ) (v+w) - _ = _
      rw [map_add, av, aw, add_zero, map_sub, map_sub]
    rw [eq]
    have low := g.2 (le_refl ‖projC n x - x‖)
    exact WS_valid.cx_unit_iff.mpr (fun w hw =>
      WS_valid.mono (echo (WS_valid.cx_unit_iff.mp low w hw)) hn)
  · have aim : f ((S x + v, 0) + (w,c)) = o := by rw [map_add, e, add_sub_cancel]
    rwa [Prod.mk_add_mk, add_assoc, zero_add] at aim

variable [FiniteDimensional ℝ O]
  {w : Hy (F × A)} {s : Hy (Strip θ)}

omit [Tracks] in
lemma aim {ε : ℝ} (he : 0 < ε) {η : Hy (Take θ)} (ad : Ev (Admits p η)) (var : Variant p τ η) :
    Ev (∀ t : Cx X × O, ‖t‖ ≤ 1 → ∃ v c, Chord (Loft θ θ.xlo) τ.P y v ∧
      (Fine θ).cx (gap p η ((tuning τ z y).probe t.1) v) ε ∧
      ‖l ((tuning τ z y).probe t.1 + v, c) - t.2‖ < 1/2) := by
  simp only [ev_forall, ev_imp]
  intro t ht
  obtain ⟨x, g⟩ := b.glided (x := t.1) (ht.mono fun e => (norm_fst_le _).trans e)
  obtain ⟨o, n⟩ := shadow (x := t.2) (ball_bound (ht.mono fun e => (norm_snd_le _).trans e))
  obtain ⟨v, c, hv, bill, row⟩ := h.seed_aim b (half_pos he) x o
  have r := (b.close (g.add (b.glide (hv.drop (high_limp h.valid)))) c).tendsto
  rw [row] at r
  have won := (r.sub n.tendsto).norm.eventually
    (gt_mem_nhds (show ‖o - o‖ < 1/2 from by norm_num))
  have cost := gap_global h.original var b.toArc g hv he ad bill
  filter_upwards [won, cost, b.pulse] with _ wr co hy
  have d := (high_loft h.valid).trans (lo h.valid).loft_hi
  exact ⟨_, c, (hv.pitch_high h.valid h.pos b.unit hy).drop d, co, wr⟩

lemma ranked [RentAPI] [LoaderAPI] [RetakeAPI] [StateAPI] [PinAPI] [ListenAPI] [ColumnAPI]
    (hit : Hit τ a σ w s)
    (venue : Ev (∃ k, (draw τ σ w s).Venue k))
    {g : Hy (PinRow θ U O)} (matches_ : Ev (Matches (draw τ σ w s) y l g)) :
    Ev (HighRank (draw τ σ w s) y g) := by
  obtain ⟨fee, hf, brief⟩ := b.brief
  obtain ⟨ε, he, rent⟩ := h.rent (lo h.valid) hf
  have ad := h.draw_admits hit.root s
  have aim := h.aim b he ad (h.variant hit.root s)
  filter_upwards [ad, hit.on, rent hit.root s, b.pulse, b.continuous, aim, matches_, venue]
    with _ ad on r unit cont aim m v
  have test : Test p (draw τ σ w s) y l (tuning τ z y) fee ε :=
    ⟨unit, b.clear unit, brief y unit, ad, r, cont, aim⟩
  obtain ⟨_, ls⟩ := ListenAPI.exists_listens on ad.check unit
  obtain ⟨_, vk⟩ := v
  exact test.high ls m vk

end Desk

/-! ## Periodic ranks vs punctured-circle ranks

At twist one we impose both the periodic rows and rate
conditions; to apply the pin lemma we include the periodic
rows but replace the rate conditions by a slot normalization
condition in the pin tests.

On genuinely twisted variations we need a uniform-rank argument
even arbitrarily close to twist one. We don't impose any rate or
normalization rows in this argument.
-/

def clasp : Song θ →ₗ[ℝ] Frame.Rates where
  toFun := Phi.norms
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Two (A : Type) := A × A

def twice {S : Type} [AddCommGroup S] [Module ℝ S]
    (f : S × U →ₗ[ℝ] O) : Cx S × Two U →ₗ[ℝ] Two O where
  toFun x := (f (x.1.re, x.2.1), f (x.1.im, x.2.2))
  map_add' x y := Prod.ext
    (f.map_add (x.1.re, x.2.1) (y.1.re, y.2.1))
    (f.map_add (x.1.im, x.2.2) (y.1.im, y.2.2))
  map_smul' c x := Prod.ext (f.map_smul c (x.1.re, x.2.1)) (f.map_smul c (x.1.im, x.2.2))

def labelOne (τ : Take θ) (D : Rows A B J) : Label (Two A) (Two (Swatch B)) :=
  twice (dye τ D)

def pinOne (θ : Turf) (D : Rows A B J) : PinRow θ (Two A) (Two (Swatch B)) :=
  twice ((D.periodic ∘ₗ (Body.u.comp Song.body).prodMap LinearMap.id).prod
    (clasp ∘ₗ LinearMap.fst ..))

def pinArc (θ : Turf) (D : Rows A B J) (z : ℂ) : PinRow θ (Cx A) (Cx J) :=
  D.circle z ∘ₗ (voice.restrictScalars ℝ).prodMap LinearMap.id

section
omit [Cusp.Engine] [Gear.Climate] [Tracks] [Radio] [RegAPI] [Ha.PanelAPI] [TaylorAPI]

lemma arc_matches (hz : z ≠ 1) :
    Matches τ z (D.circle z) (pinArc θ D z) :=
  fun _ _ h => ⟨fun e => (hz e).elim, fun _ => h⟩

lemma one_matches : Matches τ 1 (labelOne τ D) (pinOne θ D) := by
  intro s c e
  have er := congrArg Prod.fst e
  have ei := congrArg Prod.snd e
  constructor
  · have eq : Cx.map clasp s = 0 :=
      Cx.ext_pair (congrArg Prod.snd er) (congrArg Prod.snd ei)
    exact fun _ w => congrArg (Cx.probe w) eq
  · intro sig
    have sr := congrArg Cx.re (sig rfl)
    have si := congrArg Cx.im (sig rfl)
    have rr := congrArg Prod.fst er
    have ii := congrArg Prod.fst ei
    exact Prod.ext (Prod.ext rr sr) (Prod.ext ii si)

end

variable {w : Hy (F × A)} {s : Hy (Strip θ)} [FocusAPI]

namespace Desk

variable (h : Desk r p C τ a D σ)
include h

section
omit [Tracks]

omit [TaylorAPI] [Ha.PanelAPI] [RegAPI] in
lemma arc (hy : Ev (‖y‖ = 1)) (hz : Near (𝓝 z) y) : Arc τ z y := by
  have g : (panel τ).Good := ⟨h.valid, .inl rfl, h.pos⟩
  exact ⟨⟨isClosed_singleton.mem_of_tendsto hz.tendsto.norm hy, g, FocusAPI.facts g⟩, hy, hz⟩

lemma address_arc (root : Root τ a σ w)
    (hy : Ev (‖y‖ = 1 ∧ y ≠ 1)) (hz : Near (𝓝 z) y) :
    Address p τ z y (D.circle z) ((σ.rows w).circle y) := by
  have a := h.arc (hy.mono And.left) hz
  refine ⟨a, h.color_circle a.unit, ?_⟩
  intro u u' g c
  refine near_norm.mpr (h.edit.circle a.unit hy (near_norm.mp hz) root.near ?_)
  exact {
    seed := g.chord.ok h.valid
    actual := g.actual.mono fun h' => h'.ok h.valid
    size := g.near.size
    field _ _ _ := g.near.slab _ (.inr isCompact_Icc.isBounded)
    aux := near_norm.mp (.const c)
  }

variable [RetakeAPI] [SignalAPI]

omit [FocusAPI] [TaylorAPI] [Radio] in
lemma one_close (root : Root τ a σ w) (s : Hy (Strip θ)) {u : WC} {u' : Hy WC}
    (g : Glide τ 1 1 u u') (l : ℂ) (c : A) :
    Near (𝓝 (dye τ D (u l, c))) (dye (draw τ σ w s) (σ.rows w) (u' l, c)) := by
  have b := g.chord.one l
  have e := little_probe (g.near.slab univ (.inl (.of_forall rfl))) l
  have step : PairNear (Limp θ) τ.P (u l, c) (u' l, c) :=
    ⟨b.ok h.valid, g.actual.mono (fun a => (a.one _).ok h.valid), e,
      near_norm.mp (.const c)⟩
  have row := near_norm.mpr (h.edit.periodic root.near step)
  have ok := h.draw_ok root s
  have le := Nat.div_le_self θ.xt 1000
  have signal := near_norm.mpr (SignalAPI.tendsto h.seed.live
    (ok.live.mono (fun g => ⟨_, g⟩)) (.of_forall rfl) ok.red
    (limp_little h.valid ((hi h.valid).limp.ultra root.near.field) le)
    ⟨b.periodic, limp_iso h.valid b.mem le⟩ (step.actual.mono OK.periodic)
    (limp_little h.valid e le))
  exact row.tendsto.prodMk_nhds signal.tendsto

lemma address_one (root : Root τ a σ w) (s : Hy (Strip θ)) :
    Address p τ 1 1 (labelOne τ D) (labelOne (draw τ σ w s) (σ.rows w)) := by
  refine ⟨h.arc (.of_forall norm_one) (.const _), ?_, ?_⟩
  · intro o
    obtain ⟨⟨u,c⟩, hu, au, du⟩ := h.color o.1
    obtain ⟨⟨v,d⟩, hv, av, dv⟩ := h.color o.2
    refine ⟨Cx.pair u v, (c,d), Chord.of_one high_valid (fun l => ?_), ?_, ?_⟩
    · rw [Cx.pair_apply]
      exact (hu.smul high_valid _).sub high_valid (hv.smul high_valid _)
    · refine Cx.ext fun w => ?_
      dsimp only at au av
      rw [Cx.map_apply, Cx.pair_apply, map_sub, map_smul, map_smul, au, av,
        smul_zero, smul_zero, sub_self]
      rfl
    · change (dye τ D ((Cx.pair u v).re,c), dye τ D ((Cx.pair u v).im,d)) = o
      rw [Cx.pair_re, Cx.pair_im, du, dv]
  · intro u u' g c
    exact (h.one_close root s g 1 c.1).tendsto.prodMk_nhds
      (h.one_close root s g (-Complex.I) c.2).tendsto

end

variable [RetakeAPI] [LoaderAPI] [RentAPI] [StateAPI] [PinAPI] [ListenAPI] [ColumnAPI]

lemma high_one [SignalAPI] [FiniteDimensional ℝ B] (hit : Hit τ a σ w s)
    (venue : Ev (∃ k, (draw τ σ w s).Venue k)) :
    Ev (HighRank (draw τ σ w s) 1 (pinOne θ (σ.rows w))) :=
  h.ranked (h.address_one hit.root s) hit venue (.of_forall one_matches)

lemma high_arc [FiniteDimensional ℝ J] (hit : Hit τ a σ w s)
    (venue : Ev (∃ k, (draw τ σ w s).Venue k)) :
    Ev (∀ z : ℂ, ‖z‖ = 1 ∧ z ≠ 1 →
      HighRank (draw τ σ w s) z (pinArc θ (σ.rows w) z)) := by
  simp only [ev_forall, ev_imp]
  intro y hy
  obtain ⟨z, hz⟩ := shadow (x := y) (ball_bound (hy.mono fun e => e.1.le))
  exact h.ranked (h.address_arc hit.root hy hz) hit venue (hy.mono fun e => arc_matches e.2)

lemma plays [SignalAPI] [FiniteDimensional ℝ B] [FiniteDimensional ℝ J]
    (hit : Hit τ a σ w s) (venue : Ev (∃ k, (draw τ σ w s).Venue k)) :
    Ev (Plays σ (draw τ σ w s) w.2) := by
  filter_upwards [h.high_one hit venue, h.high_arc hit venue, hit.on, hit.root.eqn]
    with _ one arc on eq
  refine ⟨s.property, on, eq, ?_, ?_, ?_⟩
  · intro z hz
    by_cases e : z = 1
    · exact e ▸ one.controls
    · exact (arc z ⟨hz,e⟩).controls
  · intro b
    obtain ⟨t, u, c, hw, row⟩ := one.onto ((b,0),0)
    have e := congrArg Prod.fst (congrArg Prod.fst row)
    exact ⟨t.val 1, u 1, c.1, t.built 1, hw.loop 1, e⟩
  · intro z hz ne j
    obtain ⟨t, u, c, hw, row⟩ := (arc z ⟨hz,ne⟩).onto j
    exact ⟨t.val, u, c, t.built, hw, row⟩

end Desk

/-! ## Assembly -/

end

section
open SmoothBranching SmoothBranching.Stab
open Phi Branching.Ultra SmoothBranching.Ultra SmoothBranching.Stab.Codec Branching.Ground SmoothBranching.Ground

theorem makeRenderAPI
    [Cusp.Engine] [Gear.Climate] [Tracks] [Radio]
    [RentAPI] [RetakeAPI] [FocusAPI] [SignalAPI] [TaylorAPI] [LoaderAPI]
    [PhiAPI] [ColumnAPI] [ListenAPI] [StateAPI] [PinAPI] [RegAPI] [Ha.PanelAPI]
    [Take.Loom] :
    RenderAPI where
  render := by
    intro A B J _ _ _ _ _ _ _ _ _ θ r τ D a σ seed expos upgrade edit
    obtain ⟨p, C, ld⟩ := seed.mellow.exists_loaded seed.live'
    have h : Desk r p C τ a D σ := ⟨seed, ld, expos, upgrade, edit⟩
    obtain ⟨w,s,hit⟩ := h.hit
    have stock := h.stock hit.root s
    have venue : Ev (∃ k, (draw τ σ w s).Venue k) := by
      filter_upwards [hit.on,stock.actual] with _ o g
      exact ⟨_, Take.Loom.ready o g.check⟩
    exact ⟨draw τ σ w s, w.2, {
      period := .of_forall rfl
      scene := .of_forall rfl
      damp := .of_forall rfl
      freq := .of_forall rfl
      cut := .of_forall rfl
      rates := hit.root.adjust
      near := hit.root.near
      slots := (h.draw_ok hit.root s).slots
      plays := h.plays hit venue
    }, stock.mellow⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Play.makeRenderAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play
