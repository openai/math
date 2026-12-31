module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Band
public import OAI.Analysis.AsymptoticField.GridCutoff.Window
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Basic lemmas for working in the evaluation framework

We include convenience lemmas on reindexing families, etc.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Tropical estimates with the L/R bounds and optionally a fact
(e.g. sign of an extra weight). -/
syntax &"eval_bound " term:max (ppSpace colGt term)? : tactic

macro_rules
  | `(tactic| eval_bound $e $ha) =>
      `(tactic| trop [EvalParams.one_lt $e, EvalParams.large $e, $ha:term])
  | `(tactic| eval_bound $e) =>
      `(tactic| trop [EvalParams.one_lt $e, EvalParams.large $e])

/-! ## A choice of parameters for any valid bounds -/

namespace EvalParams

open GridCutoff

/-- Keep L if >1 (else use 2); enlarge R as needed. -/
def ofBounds (L R : ℝ) : EvalParams where
  L := if 1 < L then L else 2
  R := max ((if 1 < L then L else 2) ^ 32) R
  χ := pane (3 / 4) (3 / 4)
  one_lt := by split; assumption; norm_num
  large := le_max_left _ _
  band := by
    have reg := regular_pane (d := 3) (3 / 4) (3 / 4)
    refine .of_discMap zero_lt_one (by intro; simp [pane, window, asymptoticUnitVec]) reg.ni ?_
    exact .of_cjet (.univ_norm zero_lt_one) reg (fun _ _ => jetNorm_pane _ _ _)
  supp _ hp := pane_support hp
  one hp :=
    have h : (5 / 8 : 𝓡) ≤ 3 / 4 - 0.01 := by norm_num
    pane_one (hp.1.trans h) (hp.2.trans h)

lemma ofBounds_L {L R} (h : 1 < L) : (ofBounds L R).L = L := ite_eq_left h

lemma ofBounds_R {L R} (h : 1 < L) (hle : L ^ 32 ≤ R) : (ofBounds L R).R = R :=
  max_eq_right (by rw [ite_eq_left h]; exact hle)

end EvalParams

/-! ## Slot collars -/

section

variable {t t' z : 𝓡}

theorem Icc_collar : Icc (0 : 𝓡) 1 ⊆ collar :=
  subset_thicken zero_lt_one

theorem zero_collar : (0 : 𝓡) ∈ collar := Icc_collar ⟨le_rfl, zero_le_one⟩

theorem one_collar : (1 : 𝓡) ∈ collar := Icc_collar ⟨zero_le_one, le_rfl⟩

theorem collar_norm (ht : t ∈ collar) : ‖t‖ ≤ 1 := by
  obtain ⟨s, ⟨hs, hs'⟩, h⟩ := ht
  exact um_pass h.le ((norm_mono hs hs').trans_eq norm_one)

theorem collar_add (ht : t ∈ collar) (hz : ‖z‖ < 1) : t + z ∈ collar := by
  exact mem_thicken_of_close ht (by simpa)

theorem collar_open : IsOpen collar := isOpen_thicken

theorem collar_ord : collar.OrdConnected :=
  ordConnected_thicken ordConnected_Icc

theorem uIcc_collar (ht : t ∈ collar) (ht' : t' ∈ collar) : uIcc t t' ⊆ collar :=
  collar_ord.uIcc_subset ht ht'

end

variable {e : EvalParams} {big : Bool} {w w' : State} {F : Force} {T : Tape}

/-! ## States, tests and their constraints -/

namespace State

theorem ext (hx : ∀ b p, w.x b p = w'.x b p)
    (hN : ∀ b p, w.N b p = w'.N b p) : w = w' :=
  funext fun b => funext fun p => Prod.ext (hx b p) (hN b p)

/-- Paired-state view of the bandwidth constraints. -/
theorem OK.band (hw : w.OK e) (b) : Band e.R⁻¹ (w b) e.R :=
  ((hw.bx b).weaken (by eval_bound e)).prodMk (hw.bN b)

theorem OK.bound (hw : w.OK e) (b p) : ‖w b p‖ ≤ e.R := (hw.band b).bound p

theorem OK.good (hw : w.OK e) : w.Good e false := ⟨hw, by simp⟩

theorem OK.good_big (hw : w.OK e) (hc : w.SmallCurl e) : w.Good e true := ⟨hw, fun _ => hc⟩

theorem OK.disk_const (hw : w.OK e) : Disk e (fun _ => w) :=
  ⟨fun _ => hw, fun _ _ => Disc.const _⟩

end State

namespace Reader

namespace Test

variable (j : Test)

/-- Also view a test as a linear functional of the value at its room and point. -/
def proj : (AsymptoticVector3 × AsymptoticVector3) →L[𝓡] 𝓡 :=
  match j.part with
  | .x => (ContinuousLinearMap.proj j.i).comp (.fst ..)
  | .n => (ContinuousLinearMap.proj j.i).comp (.snd ..)

theorem eval_eq (w : State) : j.eval w = j.proj (w j.room j.point) := by
  rcases j with ⟨_, _, _ | _, _⟩ <;> rfl

theorem norm_eval_le (w : State) : ‖j.eval w‖ ≤ ‖w j.room j.point‖ := by
  unfold eval
  split
  · exact (norm_le_pi_norm _ _).trans (le_max_left ..)
  · exact (norm_le_pi_norm _ _).trans (le_max_right ..)

theorem eval_add (w w' : State) : j.eval (w + w') = j.eval w + j.eval w' := by
  rcases j with ⟨_, _, _ | _, _⟩ <;> rfl

theorem eval_sub (w w' : State) : j.eval (w - w') = j.eval w - j.eval w' := by
  rcases j with ⟨_, _, _ | _, _⟩ <;> rfl

theorem eval_smul (a : 𝓡) (w : State) : j.eval (a • w) = a * j.eval w := by
  rcases j with ⟨_, _, _ | _, _⟩ <;> rfl

theorem eval_disc {w : 𝓡 → State} (hw : State.Plot w) :
    Disc (fun z => j.eval (w z)) := by
  simp only [eval_eq]
  exact (hw _ _).map _

theorem eval_ext (h : ∀ j : Test, j.eval w = j.eval w') : w = w' :=
  State.ext (fun b p => funext fun i => h ⟨b, p, .x, i⟩)
    (fun b p => funext fun i => h ⟨b, p, .n, i⟩)

theorem bound_iff {A : ℝ} :
    (∀ j : Test, ‖j.eval w‖ ≤ A) ↔ (∀ b p, ‖w b p‖ ≤ A) := by
  refine ⟨fun h b p => ?_, fun h j => (j.norm_eval_le w).trans (h ..)⟩
  have hA := (norm_nonneg _).trans (h ⟨b, p, .x, 0⟩)
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hA, pi_norm_le_iff_of_nonneg hA]
  exact ⟨fun i => h ⟨b, p, .x, i⟩, fun i => h ⟨b, p, .n, i⟩⟩

end Test

theorem norm_normalizer (e : EvalParams) : ‖normalizer e‖ = e.R⁻¹ := by
  rw [normalizer, norm_cpowN, Real.exp_log (inv_pos.mpr e.R_pos)]

theorem normalizer_ne (e : EvalParams) : normalizer e ≠ 0 :=
  norm_pos_iff.mp ((norm_normalizer e).symm ▸ inv_pos.mpr e.R_pos)

variable {α : Type} {r : Reader α}

theorem OK.safe (hr : r.OK e) : r.Safe e false := ⟨hr, by simp⟩

variable [Inhabited α]

theorem eq_of_action_agrees (h : (r.action e F).Agrees w w') : w = w' :=
  Test.eval_ext fun j => mul_left_cancel₀ (normalizer_ne e) (h j)

end Reader

/-! ## Runs -/

namespace Tape

theorem mem_slots {q} : q ∈ T.slots ↔ q.1 < T.n ∧ q.2 ∈ collar := Iff.rfl

theorem mem_times {q} : q ∈ T.times ↔ q.1 ≤ T.n ∧ q.2 ∈ collar := Iff.rfl

theorem slots_subset_times (T : Tape) : T.slots ⊆ T.times :=
  fun _ h => ⟨(mem_slots.mp h).1.le, h.2⟩

theorem start_mem (T : Tape) : (0, 0) ∈ T.times := mem_times.mpr ⟨zero_le, zero_collar⟩

theorem end_mem (T : Tape) : (T.n, 0) ∈ T.times := mem_times.mpr ⟨le_rfl, zero_collar⟩

theorem OK.tiny (ht : T.OK e) (hF : F.OK e) (hw : w.OK e)
    {u : 𝓡} (hu : ‖u‖ ≤ 1) :
    T.Run e false F w (e.clock * u) :=
  ⟨ht, by simp, hF, hw.good, e.tiny_clock hu⟩

theorem Run.withInit {u} (hr : T.Run e big F w u) (hw : w'.Good e big) :
    T.Run e big F w' u :=
  { hr with init := hw }

end Tape

/-! ## Near-internal families -/

variable {ι J : Type} {ι₀ J₀ : ℕ → Type} [Model ι ι₀] [Model J J₀]
variable {s : Set ι} {s' : Set J} {g : J → ι}

namespace State.NIFam

variable {f : ι → State}

theorem comp (h : NIFam f s) (hg : NearlyInternalOn g s') (hm : MapsTo g s' s) :
    NIFam (fun i => f (g i)) s' :=
  fun b => (h b).compLeft hg hm

theorem const (hw : w.OK e) : NIFam (fun _ => w) s :=
  fun b => (hw.band b).ni.after NearlyInternalOn.id.snd

theorem x (h : NIFam f s) (b) :
    NearlyInternalOn (fun p : ι × AsymptoticVector3 => (f p.1).x b p.2) (s ×ˢ univ) := (h b).fst

theorem N (h : NIFam f s) (b) :
    NearlyInternalOn (fun p : ι × AsymptoticVector3 => (f p.1).N b p.2) (s ×ˢ univ) := (h b).snd

theorem at_point (h : NIFam f s) (b p) : NearlyInternalOn (fun i => f i b p) s :=
  (h b).holdRight (mem_univ p)

theorem test (h : NIFam f s) (j : Reader.Test) :
    NearlyInternalOn (fun i => j.eval (f i)) s := by
  simp only [Reader.Test.eval_eq]
  exact (h.at_point _ _).clm _

end State.NIFam

namespace Force.NIFam

variable {f : ι → Force}

theorem comp (h : NIFam f s) (hg : NearlyInternalOn g s') (hm : MapsTo g s' s) :
    NIFam (fun i => f (g i)) s' where
  a b := (h.a b).compLeft hg hm
  W b := (h.W b).compLeft hg hm
  d b := (h.d b).compLeft hg hm

theorem const (hF : F.OK e) : NIFam (fun _ => F) s where
  a b := (hF.ba b).ni.after NearlyInternalOn.id.snd
  W b := (hF.bW b).ni.after NearlyInternalOn.id.snd
  d b := (hF.bd b).ni.after NearlyInternalOn.id.snd

end Force.NIFam

namespace Scene.NIFam

variable {k : ι → Scene}

theorem comp (hk : NIFam e k s) (hg : NearlyInternalOn g s') (hm : MapsTo g s' s) :
    NIFam e (fun i => k (g i)) s' where
  A b := (hk.A b).compLeft hg hm
  B b := (hk.B b).compLeft hg hm
  h := hk.h.comp hg hm
  gate := hk.gate.comp hg hm
  P hg' hm' _ hf _ hs := hk.P (hg.comp hg' hm') (hm.comp hm') hf hs

theorem map (hk : NIFam e k s) {f : ι → Bool → AsymptoticVector3 → AsymptoticVector3}
    (hf : ∀ b, NearlyInternalOn (fun p : ι × AsymptoticVector3 => f p.1 b p.2) (s ×ˢ univ))
    {M} (hs : ∀ i ∈ s, Source e (f i) M) (b) :
    NearlyInternalOn (fun p : ι × AsymptoticVector3 => (k p.1).P (f p.1) b p.2) (s ×ˢ univ) :=
  hk.P NearlyInternalOn.id (mapsTo_id _) hf hs b

end Scene.NIFam

namespace Reader.NIFam

variable {α : Type}

theorem const {r : Reader α} (hr : r.OK e) : NIFam e (fun _ => r) s :=
  hr.ni.comp NearlyInternalOn.id.snd (fun _ h => h.2)

end Reader.NIFam

/-! ## Constant and congruent plots -/

theorem State.Plot.const (w : State) : Plot (fun _ => w) :=
  fun _ _ => Disc.const _

theorem State.Plot.congr {f g} (h : Plot f) (he : ∀ z : 𝓡, ‖z‖ < 1 → f z = g z) : Plot g :=
  fun b p => (h b p).congr fun _ hz => by rw [he _ hz]

theorem State.Plot.x {f} (h : Plot f) (b p) : Disc (fun z => (f z).x b p) :=
  (h b p).fst

theorem State.Plot.N {f} (h : Plot f) (b p) : Disc (fun z => (f z).N b p) :=
  (h b p).snd

theorem Force.Plot.const (F : Force) : Plot (fun _ => F) where
  a _ _ := Disc.const _
  W _ _ := Disc.const _
  d _ _ := Disc.const _

theorem Force.OK.disk_const (h : F.OK e) : Disk e (fun _ => F) :=
  ⟨fun _ => h, .const _⟩

theorem Scene.Plot.const (k : Scene) : Plot e (fun _ => k) where
  A _ _ := Disc.const _
  B _ _ := Disc.const _
  hinv := Disc.const _
  gate := Disc.const _
  P _ _ _ := Disc.const _

theorem Scene.Plot.congr {k k'} (h : Plot e k) (he : ∀ z : 𝓡, ‖z‖ < 1 → k z = k' z) :
    Plot e k' where
  A b p := (h.A b p).congr fun _ hz => by rw [he _ hz]
  B b p := (h.B b p).congr fun _ hz => by rw [he _ hz]
  hinv := h.hinv.congr fun _ hz => by rw [he _ hz]
  gate := h.gate.congr fun _ hz => by rw [he _ hz]
  P hf b p := (h.P hf b p).congr fun _ hz => by rw [he _ hz]

theorem Tape.Plot.const (T : Tape) : Plot e (fun _ => T) where
  n _ := rfl
  scene _ := .const _
  gain _ := Disc.const _

/-!
## Convergence helpers

Convenience lemmas for iterations with uniform geometric convergence.
-/

namespace EvalParams

variable {Y : Type*} [NormedAddCommGroup Y]
variable (e : EvalParams) {C : ℝ}

lemma decay (C : ℝ) : Tendsto (fun n : ℕ => e.L⁻¹ ^ n * C) atTop (𝓝 0) := by
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one e.Linv_pos.le e.Linv_lt).mul_const C

lemma eq_of_decay {x y : Y} (h : ∀ n : ℕ, ‖x - y‖ ≤ e.L⁻¹ ^ n * C) : x = y :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto (e.decay C) (.of_forall h)))

end EvalParams

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
