module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Scene.AutonomousSplittingOnClockSpace
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Scene.Leaves
import OAI.Analysis.VectorCalculus.Identities


open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis.Scene

open Analysis.AsymptoticField Set Split
open scoped ContDiff FastVector

/-! ## Short-word estimates for splitting jobs -/

local notation "Ⅰ" => Icc (0 : ℝ) 1

namespace Job

variable {s : Scene} {T : s.Job}

namespace Budget

variable {i n : ℕ} {P : ℝ} {q : ℕ} {w : Word (T.α i)} (b : T.Budget i n P q w)

include b

theorem short : |P⁻¹ ^ 64| ≤ P⁻¹ ^ 64 := (abs_of_nonneg (b.program.nn _)).le

theorem short_mul {t} (ht : t ∈ Ⅰ) : |P⁻¹ ^ 64 * t| ≤ P⁻¹ ^ 64 := by
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans b.short

theorem short_q : |(q : ℝ)⁻¹| ≤ P⁻¹ ^ 64 :=
  b.duration ▸ b.program.keep b.short (T.σ i).pos

theorem residual_disp (j p) :
    Disp P (s.width i n p) p (residual (T.X i j) (T.Z i j) (T.σ i).degree w) ∧
    Disp P (s.width i n p) p (residualInv (T.X i j) (T.Z i j) (T.σ i).degree w) :=
  (b.window p).residual_disp (b.field j p) (b.goal j p) b.program.short (T.σ i).cases_degree

end Budget

namespace Plan

variable (u : T.Plan)

def h : RepresentativeSequence ℝ := fun i => (u.P i)⁻¹ ^ 64
def margin : RepresentativeSequence ℝ := fun i => (u.P i)⁻¹ ^ 20

theorem margin_tol : s.Tolerance u.margin where
  pos := u.budget.mono fun _ b => pow_pos (inv_pos.mpr b.program.Ppos) _
  cheap := (u.cheap.pow 20).congr (holds_of_all fun _ => by rw [margin, inv_pow, inv_inv])

/-- The graded displacement estimate on short words and corrections, in both
directions, will give both joint estimates at the global scale and spatial
estimates at the local weight scale for the resulting motions.

In fact we have a joint estimate at the weight scale before accelerating
to play the many slots on a unit schedule. -/
def Brief (g : ∀ i, s.J i → ℝ → Op) : Prop :=
  Ev i, ∀ j p, Disp (u.P i) (s.width i u.n p) p (g i j)

theorem brief_run {L : ∀ i, Word (T.α i)} (hl : Ev i, Short (u.P i) (L i)) :
    u.Brief (fun i j => run (T.X i j) (L i)) :=
  (u.budget.and hl).mono fun _ ⟨b, hl⟩ j p => (b.window p).run_disp (b.field j p) hl

def correction (i) (j : s.J i) : ℝ → Op :=
  residual (T.X i j) (T.Z i j) (T.σ i).degree (u.w i)

def correctionInv (i) (j : s.J i) : ℝ → Op :=
  residualInv (T.X i j) (T.Z i j) (T.σ i).degree (u.w i)

theorem brief_correction : u.Brief u.correction :=
  u.budget.mono fun _ b j p => (b.residual_disp j p).1

theorem brief_correctionInv : u.Brief u.correctionInv :=
  u.budget.mono fun _ b j p => (b.residual_disp j p).2

variable {u} {g : ∀ i, s.J i → ℝ → Op}

theorem Brief.jet (hg : u.Brief g) (θ : RepresentativeSequence ℝ)
    {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ Ⅰ)
    (j : s.Keys) (x : RepresentativeSequence R3) :
    JGood (s.l.weight x)
      (fun i (q : ℝ × R3) => slice (g i (j i) (u.h i * q.1)) (θ i) q.2 - q.2)
      (fun i => (t i, x i)) := by
  let W := s.l.weight x
  let p i := (θ i, x i)
  have h : JGood W
      (fun i (q : ℝ × Stage) => g i (j i) (u.h i * q.1) q.2 - q.2)
      (fun i => (t i, p i)) := by
    refine JGood.of ((W.cheap_pow u.n).mul (Cheap.const (4 : ℝ))) (Cheap.const (1 : ℝ))
      ((W.pow_pos u.n).mono fun _ hi => mul_pos hi (by norm_num)) ?_
    filter_upwards [u.budget, ht, hg] with i b ht hg k
    exact (hg (j i) (p i) b.short k (t i)
      ((abs_of_nonneg ht.1).trans_le ht.2)).weaken (b.program.tiny _)
  have r := JReg.id (P := W) (x := fun i => (t i, x i))
  exact h.snd.comp_reg (r.fst.prodMk ((JReg.const θ).prodMk r.snd))

theorem Brief.light (hg : u.Brief g) (θ : RepresentativeSequence ℝ)
    {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ Ⅰ) :
    s.Light (fun i j => slice (g i j (u.h i * t i)) (θ i)) :=
  fun j x => (hg.jet θ ht j x).comp_reg ((JReg.const t).prodMk .id)

theorem Brief.controlled (hg : u.Brief g) (θ : RepresentativeSequence ℝ)
    {F : s.Paths} (e : Ev i, ∀ j t, F i j t = slice (g i j (u.h i * t)) (θ i))
    {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ Ⅰ) : s.Controlled F t where
  light := (hg.light θ ht).congr (e.mono fun _ hi j => congrFun (hi j _))
  joint j x := ((hg.jet θ ht j x).weaken s.l.weight_H).congr
    (e.mono fun _ hi q => by rw [Motion.disp, hi])

theorem Brief.light_end (hg : u.Brief g) (θ : RepresentativeSequence ℝ) :
    s.Light (fun i j => slice (g i j (u.h i)) (θ i)) := by
  simpa only [mul_one] using
    hg.light θ (t := fun _ => 1) (holds_of_all fun _ => ⟨zero_le_one, le_rfl⟩)

theorem base_run (u : T.Plan) {L : ∀ i, Word (T.α i)}
    (hl : Ev i, Short (u.P i) (L i)) (θ : RepresentativeSequence ℝ) :
    s.BaseMap (fun i j => slice (run (T.X i j) (L i) (u.h i)) (θ i)) := by
  refine ⟨(u.brief_run hl).light_end θ, _,
    (u.brief_run (hl.mono fun _ hi => hi.rev)).light_end
      (fun i => θ i + u.h i * clock (T.c i) (L i)), ?_⟩
  filter_upwards [u.budget] with i b j
  have hd := fun l => (b.letter j l).toDrift
  exact (skew_run hd _ _).slice_inverse (run_left (fun l => (hd l).vc) _ _) _

end Plan

end Job

/-! ## Playing a splitting step -/

variable {s : Scene}

/-- The tolerance can be enlarged if the desired target (at the inputs to this
slot) is changed to a nearby one. No propagation through unknown pulses. -/
theorem Shadows.shift {i : ℕ} {δ ε η : ℝ} {g f : VF} {n : ℕ}
    (h : s.Shadows i δ g f n) {u v : VF}
    (he : ∀ x, dist (f (u x)) (v x) ≤ ε) (hle : δ + ε ≤ η) :
    s.Shadows i η (g ∘ u) v n := by
  obtain ⟨k, hk, hx⟩ := h
  refine ⟨k, hk, fun x => ?_⟩
  obtain ⟨y, hy, e⟩ := hx (u x)
  exact ⟨y, (dist_triangle ..).trans ((add_le_add hy (he x)).trans hle), e⟩

theorem slice_near {g : Op} {b θ : ℝ} {x : R3}
    (h : dist (g (θ, x)) (θ, x) ≤ b) : dist (slice g θ x) x ≤ b :=
  snd_near (p := g (θ, x)) (q := (θ, x)) h

namespace Job.Plan

variable {T : s.Job} (u : T.Plan)

/-- Exposure near the identity at a multiple of our margin. -/
def close (d : ℝ) : s.Aim :=
  fun i _ _ g n => s.Shadows i (d * u.margin i) g id n

/-- Pay a second margin to shadow identity instead of tracking the short motion. -/
private theorem shrink {g : ∀ i, s.J i → ℝ → Op} (hg : u.Brief g) (θ : RepresentativeSequence ℝ)
    {F : s.Paths} (e : Ev i, ∀ j t, F i j t = slice (g i j (u.h i * t)) (θ i))
    (h : s.Play (fun i j => F i j 1) (s.tracks F u.margin)) :
    s.Play (fun i j => slice (g i j (u.h i)) (θ i)) (u.close 2) := by
  apply h.use (e.mono fun _ hi j x => by rw [hi, mul_one]; rfl)
  filter_upwards [e, hg, u.budget] with i e hg b j _ _ f n ⟨t, ht, hf⟩
  rw [e] at hf
  exact ⟨n, Nat.le_succ _, hf.shift (u := id) (v := id)
    (fun x => slice_near ((hg j (θ i, x)).dist_le (b.short_mul ht))) (two_mul _).ge⟩

private theorem letter (l : T.Labels) {b : RepresentativeSequence ℝ}
    (hb : Ev i, |b i| ≤ u.P i) (θ : RepresentativeSequence ℝ) :
    s.Play (fun i j => slice (act (T.X i j (l i)) (b i * u.h i)) (θ i)) (u.close 2) := by
  let a i := b i * u.h i
  let v i j := slice (T.X i j (l i)) (θ i)
  let L i := [(l i, b i)]
  have short : Ev i, Short (u.P i) (L i) :=
    (hb.and u.budget).mono fun _ hi => short_one hi.2.program.base _ hi.1
  have fwd := u.brief_run short
  have bwd := u.brief_run (short.mono fun _ hi => hi.rev)
  have hex : Ev i, ∃ F : s.J i → Motion,
        (∀ j, Auto (s.support i) (a i • v i j) (F j)) ∧
        (∀ j t, F j t = slice (run (T.X i j) (L i) (u.h i * t)) (θ i)) ∧
        ∀ j t, (F j).symm t = slice (run (T.X i j) (rev (L i)) (u.h i * t)) (θ i) := by
    filter_upwards [u.budget] with i B
    choose F h eq using fun j => (B.letter j (l i)).action (θ i) (a i)
    refine ⟨F, h, fun j t => ?_, fun j t => ?_⟩
    · simp only [eq, a, L, run_cons, run_nil, Function.id_comp, mul_assoc]
    · rw [(h j).symm, eq, show rev (L i) = [(l i, -b i)] from rfl]
      simp only [a, run_cons, run_nil, Function.id_comp, neg_mul, mul_neg, mul_assoc]
  obtain ⟨F, hf⟩ := holds_exists_dep.mp hex
  rw [holds_and, holds_and] at hf
  obtain ⟨ha, he, he'⟩ := hf
  have seg : s.Segment v a F := {
    duration := (Cheap.const (1 : ℝ)).of_norm_le (by
      filter_upwards [u.budget, hb] with i B hb
      unfold a
      rw [Real.norm_eq_abs, abs_mul]
      rw [← pow_zero (u.P i)⁻¹]
      exact B.program.pay (hb.trans (pow_one _).ge) B.short (abs_nonneg _) (by decide))
    init := ha.mono fun _ hi j => (hi j).init
    velocity := ha.mono fun _ hi j => (hi j).velocity
    support := ha.mono fun _ hi j => (hi j).support
    tame := fun _ ht => ⟨fwd.controlled θ he ht, bwd.controlled θ he' ht⟩
  }
  simpa only [L, run_cons, run_nil, Function.id_comp] using
    u.shrink fwd θ he ((u.ok.reachable l θ).play seg u.margin_tol)

private theorem repair (θ : RepresentativeSequence ℝ) :
    s.Play (fun i j => slice (u.correction i j (u.h i)) (θ i)) (u.close 2) := by
  have hex : Ev i, ∃ F : s.J i → Motion,
        (∀ j, F j 0 = id) ∧
        (∀ j, (F j).SupportedIn (s.support i)) ∧
        (∀ j t, F j t = slice (u.correction i j (u.h i * t)) (θ i)) ∧
        ∀ j t, (F j).symm t = slice (u.correctionInv i j (u.h i * t)) (θ i) := by
    filter_upwards [u.budget] with i B
    choose F hi hs he he' using fun j => residual_motion
      (fun l => (B.letter j l).toDrift) (B.drift j) (T.σ i).pos
      (B.clock_eq B.program) (θ i) (u.h i)
    exact ⟨F, hi, hs, he, he'⟩
  obtain ⟨F, hf⟩ := holds_exists_dep.mp hex
  rw [holds_and, holds_and, holds_and] at hf
  obtain ⟨hi, hs, he, he'⟩ := hf
  have tiny : Ev i, ∀ j, ∀ t ∈ Ⅰ, ∀ x, ‖F i j t x - x‖ ≤ (s.l.prec i ^ 2)⁻¹ := by
    filter_upwards [u.budget, he] with i B he j t ht x
    rw [← dist_eq_norm, he]
    refine (slice_near (B.program.sharp (B.window (θ i, x)) (B.field j _) (B.goal j _)
      (B.applies j) (B.short_mul ht))).trans ?_
    rw [inv_pow, Levels.prec, ← pow_mul]
    exact inv_anti₀ (pow_pos (s.l.H.pos i) _) (pow_le_pow_left₀ (s.l.H.pos i).le B.large _)
  exact u.shrink u.brief_correction θ he
    (play_quiet (fun _ ht => ⟨u.brief_correction.controlled θ he ht,
      u.brief_correctionInv.controlled θ he' ht⟩) hi hs tiny u.margin_tol)

private theorem link {f v v' : s.Fields} {n m : RepresentativeSequence ℕ}
    (h : s.Play f (u.close 2))
    (he : Ev i, ∀ j x, f i j (v i j x) = v' i j x)
    (hd : Ev i, ∀ j x, dist (v i j x) x ≤ u.margin i) :
    s.Plays v v' (fun i => slot (u.close 3 i) (n i) (m i) (v i)) := by
  apply h.use he
  filter_upwards [hd] with i hd j _ _ g k hg
  refine ⟨k, Nat.le_succ _, fun _ _ => Shadows.shift hg (hd j) ?_⟩
  exact le_of_eq (by ring)

/-- The exact map for one step, as a vertical slice. -/
def step (θ : RepresentativeSequence ℝ) : s.Fields :=
  fun i j => slice (act (T.Z i j) ((u.q i : ℝ)⁻¹)) (θ i)

/-- Play one entire splitting step with exact endpoint and shadowing near id. -/
theorem play_step (θ : RepresentativeSequence ℝ) : s.Play (u.step θ) (u.close 3) := by
  let n i := (u.w i).length
  let L i k := (u.w i).take k
  let g i k j := run (T.X i j) (L i k) (u.h i)
  let v i k j := if k ≤ n i then slice (g i k j) (θ i) else u.step θ i j
  have cheap : Cheap s.l.H (fun i => (n i : ℝ)) :=
    (u.cheap.pow 2).of_le (u.budget.mono fun _ B => ⟨Nat.cast_nonneg _, B.program.short.length⟩)
  have short (m : RepresentativeSequence ℕ) : Ev i, Short (u.P i) (L i (m i)) :=
    u.budget.mono fun _ B => B.program.short.sublist (List.take_sublist ..)
  refine play_chain (n := fun i => n i + 1) v ?_ (holds_of_all fun _ => Nat.succ_pos _)
    ?_ ?_ ?_
  · simpa only [Nat.cast_add, Nat.cast_one] using cheap.add (Cheap.const 1)
  · exact holds_of_all fun _ _ => by funext; simp [v, g, L, slice]
  · exact holds_of_all fun _ _ => ite_eq_right (Nat.not_succ_le_self _)
  intro m hm
  have hm' : Ev i, m i ≤ n i := hm.mono fun _ hi => Nat.lt_succ_iff.mp hi
  have eq : Ev i, ∀ j, v i (m i) j = slice (g i (m i) j) (θ i) :=
    hm'.mono fun _ hi _ => ite_eq_left hi
  refine ⟨(u.base_run (short m) θ).congr (eq.mono fun _ hi j => congrFun (hi j)), ?_⟩
  have hd : Ev i, ∀ j x, dist (v i (m i) j x) x ≤ u.margin i := by
    filter_upwards [u.budget, u.brief_run (short m), eq] with i B hl he j x
    rw [he]
    exact slice_near ((hl j (θ i, x)).dist_le B.short)
  let τ i := θ i + u.h i * clock (T.c i) (L i (m i))
  have comp : Ev i, ∀ j f,
      slice f (τ i) ∘ v i (m i) j = slice (f ∘ g i (m i) j) (θ i) := by
    filter_upwards [u.budget, eq] with i B he j f
    rw [he]
    exact ((skew_run (fun l => (B.letter j l).toDrift) _ _).slice_comp f _).symm
  -- At old prefix m, with clock τ. More letters? Otherwise time for repair.
  rcases holds_or.mp (hm'.mono fun _ hi => hi.lt_or_eq) with lt | last
  · have hex : Ev i, ∃ a : T.α i × ℝ, |a.2| ≤ u.P i ∧
        L i (m i + 1) = L i (m i) ++ [a] := by
      filter_upwards [u.budget, lt] with i B hi
      exact ⟨_, B.program.short.coeff _ (List.getElem_mem hi), List.take_succ_eq_append_getElem hi⟩
    obtain ⟨a, ha⟩ := holds_exists_dep.mp hex
    obtain ⟨hb, ha⟩ := holds_and.mp ha
    refine u.link (u.letter (fun i => (a i).1) hb τ) ?_ hd
    filter_upwards [lt, ha, comp] with i hi ha hc j
    suffices slice (act (T.X i j (a i).1) ((a i).2 * u.h i)) (τ i) ∘ v i (m i) j =
        v i (m i + 1) j from congrFun this
    rw [hc, show v i (m i + 1) j = slice (g i (m i + 1) j) (θ i) from ite_eq_left hi]
    unfold g
    rw [ha, run_append, run_cons, run_nil, Function.id_comp]
  · refine u.link (u.repair τ) ?_ hd
    filter_upwards [u.budget, last, comp] with i B hi hc j
    suffices slice (u.correction i j (u.h i)) (τ i) ∘ v i (m i) j =
        v i (m i + 1) j from congrFun this
    rw [hc, show v i (m i + 1) j = u.step θ i j from ite_eq_right (by omega)]
    have hl : L i (m i) = u.w i := hi.symm ▸ List.take_length
    rw [correction, show g i (m i) j = run (T.X i j) (u.w i) (u.h i) by unfold g; rw [hl],
      residual_finish (fun l => (B.letter j l).toDrift), Plan.h, B.duration]
    rfl

private theorem small_error : Ev i, 3 * u.margin i + u.margin i ≤ (u.P i)⁻¹ := by
  filter_upwards [u.budget] with i B
  rw [← add_one_mul, margin]
  have h4 : 3 + 1 ≤ u.P i ^ 1 := by
    rw [pow_one]
    exact le_trans (by norm_num) B.program.four
  exact (B.program.pay (k := 1) h4 le_rfl (B.program.nn 20) (by decide)).trans (pow_one _).le

private theorem increment : Ev i, ∀ m j,
    ∀ t ∈ Icc (node (u.q i) m) (node (u.q i) (m + 1)), ∀ x,
      dist (T.F i j (node (u.q i) m) x) (T.F i j t x) ≤ u.margin i := by
  filter_upwards [u.budget] with i B m j t ht x
  let y := node (u.q i) m
  rw [dist_comm, ← B.advance j y t]
  refine slice_near (((B.window (y * T.d i, _)).act_disp (B.goal j _)).dist_le ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  refine (sub_le_sub_right ht.2 y).trans ?_
  unfold y
  rw [node_sub]
  exact (le_abs_self _).trans B.short_q

/-- Concatenate the steps to play the exact trajectory with synchronous exposure.
At any mesh point the endpoint is exact, so there is no large product to
estimate and the exposure error does not accumulate. -/
theorem play {δ : RepresentativeSequence ℝ} (hd : Ev i, (u.P i)⁻¹ ≤ δ i) :
    s.Play (fun i j => T.F i j 1) (s.sync T.F δ) := by
  have hq : Ev i, 0 < u.q i := u.budget.mono fun _ B => B.posQ
  apply play_chain (fun i m j => T.F i j (node (u.q i) m)) u.count hq
  · exact u.budget.mono fun _ B j => by rw [node_zero, B.init]
  · exact hq.mono fun _ hi j => by rw [node_last hi]
  intro m hm
  refine ⟨u.ok.base _ ((hq.and hm).mono fun _ hi => node_mem hi.1 hi.2.le), ?_⟩
  let θ i := node (u.q i) (m i) * T.d i
  apply (u.play_step θ).use
  · filter_upwards [u.budget] with i B j x
    have e := B.advance j (node (u.q i) (m i)) (node (u.q i) (m i + 1)) x
    rw [node_sub] at e
    exact e
  · filter_upwards [hd, u.small_error, u.increment] with i hi he hv j _ _ g k hg
    exact ⟨k, Nat.le_succ _, fun t ht =>
      Shadows.shift hg (hv (m i) j t ht) (he.trans hi)⟩

end Job.Plan

theorem Late.split (hl : s.Late) (T : s.Job) (ok : T.OK) {δ} (hd : s.Tolerance δ) :
    s.Play (fun i j => T.F i j 1) (s.sync T.F δ) := by
  obtain ⟨u, hu⟩ := ok.plan hl hd
  exact u.play hu

/-! ## Dispatching jobs to implement the engine and play general motions -/

variable {v w : s.Fields}

/-- Autonomous letter, no clock speed. -/
private def stand (v : VF) : Op := fun p => (0, v p.2)

private theorem stand_letter {K} {v : VF} (h : Regular K v) :
    Letter K 0 (stand v) where
  smooth := contDiff_const.prodMk (h.smooth.comp contDiff_snd)
  speed _ := rfl
  regular _ := h
  stationary _ _ := rfl

private theorem stand_graded (h : s.Solid v) :
    s.Graded (fun i j => stand (v i j)) :=
  fun j p => JGood.zero.prodMk ((h.spatial j _).comp_reg (JReg.id (x := p)).snd)

private theorem reach_choice (hv : s.Reach v) (hw : s.Reach w) (b : RepresentativeSequence Bool) :
    s.Reach (fun i => bif b i then v i else w i) := by
  obtain ⟨_ | _, e⟩ := holds_eq_fin b
  · exact hw.congr (e.mono fun _ hi => by rw [hi]; rfl)
  · exact hv.congr (e.mono fun _ hi => by rw [hi]; rfl)

namespace Late

section Auto

variable {α : ℕ → Type} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]

/-- Build an autonomous job to implement a binary or n-ary operation.
The `letters` assumption asks to represent any cheaply scaled composite. -/
private theorem autonomous (h : s.Late) (σ : ∀ i, Spec (α i))
    (hc : Cheap s.l.H (fun i => (Fintype.card (α i) : ℝ))) (hv : s.Solid v)
    (letters : ∀ r : RepresentativeSequence ℝ, Cheap s.l.N r →
      ∃ u : ∀ i, α i → s.J i → VF,
        (∀ l : ∀ i, α i, s.Reach (fun i => u i (l i))) ∧
        Ev i, ∀ j, (σ i).Applies (fun l => stand (u i l j)) (stand (r i • v i j))) :
    s.Reach v where
  toSolid := hv
  play {r F δ} seg hd := by
    obtain ⟨u, hu, he⟩ := letters r seg.duration
    let T : s.Job := {
      α := α, finite := inferInstance, populated := inferInstance, σ := σ
      X := fun i j l => stand (u i l j)
      Z := fun i j => stand (r i • v i j)
      c := fun _ _ => 0
      d := fun _ => 0
      F := F
    }
    have hz := hv.smul seg.duration
    have hu' : Ev i, ∀ l j, Regular (s.support i) (u i l j) :=
      holds_all_dep.mpr fun l => (hu l).toSolid.regular
    have rules : Ev i, T.Rules i := by
      filter_upwards [he, hu', hz.regular, seg.init, seg.velocity]
        with i he hu hz hi vel
      exact ⟨he, .inr ⟨fun _ => rfl, rfl⟩,
        fun j l => stand_letter (hu l j),
        fun j => (stand_letter (hz j)).toDrift, hi, vel⟩
    have ok : T.OK :=
      ⟨rules, hc, fun l => stand_graded (hu l).toSolid, stand_graded hz,
        fun l _ => hu l, fun _ ht => (seg.tame _ ht).base⟩
    exact (h.split T ok hd).use (holds_of_all fun _ _ _ => rfl)
      (holds_of_all fun _ _ t ht _ _ hi => ⟨_, Nat.le_succ _, t, ht, hi⟩)

theorem sum (h : s.Late) {v : ∀ i, α i → s.J i → VF}
    (hc : Cheap s.l.H (fun i => (Fintype.card (α i) : ℝ)))
    (hv : ∀ l : ∀ i, α i, s.Reach (fun i => v i (l i)))
    (hs : s.Spatial (fun i j => ∑ l, v i l j)) :
    s.Reach (fun i j => ∑ l, v i l j) := by
  apply h.autonomous (fun _ => .sum) hc (Solid.sum (fun l => (hv l).toSolid) hs)
  intro r hr
  refine ⟨fun i l j => r i • v i l j, fun l => (hv l).scale hr,
    holds_of_all fun i j => funext fun p => ?_⟩
  rw [Finset.sum_apply, Finset.smul_sum]
  exact Prod.ext (by simp [Prod.fst_sum, stand])
    (by simp only [Prod.snd_sum, stand, Finset.sum_apply])

end Auto

private theorem Dstand {v : VF} (h : Differentiable ℝ v) (p q : Stage) :
    fderiv ℝ (stand v) p q = (0, fderiv ℝ v p.2 q.2) := by
  have e := ((hasFDerivAt_const (0 : ℝ) p).prodMk
    ((h _).hasFDerivAt.comp p hasFDerivAt_snd)).fderiv
  exact congrArg (fun L : Stage →L[ℝ] Stage => L q) e

theorem bracket (h : s.Late) (hv : s.Reach v) (hw : s.Reach w) :
    s.Reach (fun i j => lieBracket (v i j) (w i j)) := by
  apply h.autonomous (fun _ => .bracket true false) (Cheap.const _)
    (hv.toSolid.bracket hw.toSolid)
  intro r hr
  have hv' := hv.scale hr
  refine ⟨fun i b => bif b then (fun j => r i • v i j) else w i, reach_choice hv' hw, ?_⟩
  filter_upwards [hv'.toSolid.regular, hw.toSolid.regular] with i hv hw j
  apply funext
  intro p
  change _ = fderiv ℝ (stand (w i j)) p (stand (r i • v i j) p) -
    fderiv ℝ (stand (r i • v i j)) p (stand (w i j) p)
  rw [Dstand ((hw j).smooth.differentiable (by simp)),
    Dstand ((hv j).smooth.differentiable (by simp)), fderiv_const_smul_field]
  simp [stand, lieBracket, advect_eq_fderiv, smul_sub]

theorem add (h : s.Late) (hv : s.Reach v) (hw : s.Reach w) :
    s.Reach (v + w) := by
  let u i b := bif b then v i else w i
  have e : (fun i j => ∑ b, u i b j) = v + w :=
    funext fun _ => funext fun _ => Fintype.sum_bool _
  rw [← e]
  apply h.sum (Cheap.const _) (reach_choice hv hw)
  rw [e]
  exact fun j x => (hv.spatial j x).add (hw.spatial j x)

theorem engine (h : s.Late) : s.Engine s.Reach where
  solid := Reach.toSolid
  congr := Reach.congr
  leaf := reach_leaf
  tiny := reach_tiny
  add := h.add
  scale := Reach.scale
  bracket := h.bracket
  sum := h.sum
  conjugate := Reach.conjugate

section Root

private def root (F : s.Paths) : s.Job where
  α _ := Bool
  finite _ := inferInstance
  populated _ := inferInstance
  σ _ := .sum
  X i j b p := bif b then (1, 0) else (0, (F i j).velocity p.1 p.2)
  Z i j p := (1, (F i j).velocity p.1 p.2)
  c _ b := bif b then 1 else 0
  d _ := 1
  F := F

variable (h : s.Late) {F : s.Paths} (f : s.Target F)
include h f

private theorem rootRules : Ev i, (root F).Rules i := by
  have vel : Ev i, ∀ t j, Regular (s.support i) ((F i j).velocity t) :=
    holds_all.mpr fun t => (f.reach t).toSolid.regular
  filter_upwards [f.init, vel, h.engine.zero.toSolid.regular] with i init vel hz
  have g (j c) : Drift (s.support i) c (fun p => (c, (F i j).velocity p.1 p.2)) :=
    ⟨contDiff_const.prodMk (F i j).smooth_velocity, fun _ => rfl, fun t => vel t j⟩
  refine ⟨?_, .inl ⟨rfl, ?_⟩, ?_, fun j => g j 1, init, ?_⟩
  · intro j
    change _ = ∑ b : Bool, _
    erw [Fintype.sum_bool]
    funext p
    change _ = ((1, 0) : Stage) + ((0, (F i j).velocity p.1 p.2) : Stage)
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  · exact (Fintype.sum_bool _).trans (add_zero _)
  · intro j l
    cases l with
    | false =>
      exact ⟨g j 0, fun θ t => by
        change (F i j).velocity (θ + t * 0) = (F i j).velocity θ
        rw [mul_zero, add_zero]⟩
    | true =>
      exact ⟨⟨contDiff_const, fun _ => rfl, fun _ => hz j⟩, fun _ _ => rfl⟩
  · intro j t
    change (F i j).velocity t = (F i j).velocity (t * 1)
    rw [mul_one]

private theorem rootOK : (root F).OK where
  rules := rootRules h f
  card := Cheap.const (Fintype.card Bool : ℝ)
  graded b j p := by
    obtain ⟨_ | _, e⟩ := holds_eq_fin (α := Bool) b
    · have hv := f.jet j (fun i => (p i).1) (fun i => (p i).2)
      exact (JGood.zero.prodMk hv).congr (e.mono fun _ hi _ => by dsimp only; rw [hi]; rfl)
    · exact (JGood.const (Cheap.const ((1, 0) : Stage))).congr
        (e.mono fun _ hi _ => by dsimp only; rw [hi]; rfl)
  gradedZ j p := (JGood.const (Cheap.const (1 : ℝ))).prodMk
    (f.jet j (fun i => (p i).1) (fun i => (p i).2))
  reachable b θ := by
    obtain ⟨_ | _, e⟩ := holds_eq_fin (α := Bool) b
    · exact (f.reach θ).congr (e.mono fun _ hi => funext fun _ => by rw [hi]; rfl)
    · exact h.engine.zero.congr (e.mono fun _ hi => funext fun _ => by rw [hi]; rfl)
  base t _ := f.base t

end Root

theorem play (h : s.Late) {F : s.Paths} {δ} (f : s.Target F) (hd : s.Tolerance δ) :
    s.Play (fun i j => F i j 1) (s.sync F δ) :=
  h.split (root F) (rootOK h f) hd

end Late

end VorticityPreparation.PotentialSynthesis.Scene

end

end OAI.MathematicalPhysics.NavierStokes
