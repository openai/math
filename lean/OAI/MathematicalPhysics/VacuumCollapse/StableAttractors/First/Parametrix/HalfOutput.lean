module
import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusTrace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FirstStatAuxBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfDrawing

/-!
# Shell solution bounds and principal action through spatial rows

[V] D1.

* `matrixOp_cost`, `matrixOp_leads`: calculus for our spacetime shell operators
* `Spatial.leads_approx`: principal action through spatial analysis and synthesis
* `Bill`: estimates on both the half-wave solution and the individual ingredients
  for later leader calculations
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open scoped Dominance

open Beam Beam.Path Roll Semi Tay.Component
open Torus hiding Slow D
open Filter Topology
open scoped Accelerate ComplexConjugate

local notation "ii" => (Deck.spiral)
set_option synthInstance.maxSize 512 -- nested Pi spaces

attribute [local instance] Run.curr
open Gauge
open Stat
local notation "I" => (Complex.I)

-- Avoid unfolding the concrete slots (performance).

attribute [local irreducible] Beam.box

/-! ### Some auxiliaries for time support -/

lemma margin_large [Run] (n : ℕ) :
    Ev (∀ x, margin n x = 1 → Large (torCell x)) := by
  evt [zone_spec n] with hz
  intro x hx
  exact hz.2.1 _ (subset_tsupport _ (hx.trans_ne one_ne_zero))

lemma cons_step (z : X 4) (n : Z 4) (x : X 3) :
    X.cons ((z + Torus.step n) 0) x =
      X.cons (z 0) x + Torus.step (Pi.single 0 (n 0)) := by
  funext a
  cases a using Fin.cases <;> simp [step_apply]

lemma listen_slice_zero {M : ℕ} {f : X 4 → Audio} (hf : CPer f)
    {t : ℝ} (ht : |t| ≤ 2.8) (h : ∀ z ∈ Torus.cube 4, z 0 = t → f z = 0) :
    listen M f t = 0 := by
  funext i
  rw [listen_eq M hf]
  have he (x : X 3) : f (X.cons t x) = 0 := by
    rw [← show f (X.cons t (torCell x)) = f (X.cons t x) from (hf.slice t).2 x _]
    refine h _ (fun a => ?_) (by simp)
    cases a using Fin.cases with
    | zero =>
      rw [X.cons_zero]
      have ht := abs_lt.mp (ht.trans_lt (show (2.8 : ℝ) < Real.pi by
        linarith only [Real.pi_gt_three]))
      exact ⟨ht.1, ht.2.le⟩
    | succ a =>
      simpa using torCell_cube x a
  simp [he]

/-! ### Crude slab trace -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma slabTrace :
    ∃ C : ℝ, ∀ {κ : Type} [Fintype κ] (f : κ → X 4 → E), (∀ i, CPer (f i)) →
      (∀ i, ContDiff ℝ 1 (f i)) → ∀ t : ℝ,
      rss (fun i => mass (fun x => f i (X.cons t x))) ≤
      C * (rss (fun i => mass (f i)) + ∑ d : D, rss fun i => mass (pd d (f i))) := by
  let c := (Module.finrank ℝ E : ℝ) * traceCost 1 (0 + 1)
  refine ⟨‖c‖, fun f hf hc t => ?_⟩
  let x i := mass (f i)
  let y d i := mass (pd d (f i))
  have hd i d : CPer (pd d (f i)) :=
    ⟨((hc i).continuous_fderiv (by simp)).clm_apply continuous_const, (hf i).2.pd d⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left ((rss_add x _).trans
    (add_le_add le_rfl (rss_sum _ y))) (norm_nonneg _))
  rw [← rss_mul]
  refine rss_mono fun i => ?_
  simp only [Real.norm_of_nonneg (mass_nonneg _), Pi.add_apply]
  apply le_trans _ (le_abs_self _)
  unfold c
  rw [mul_assoc]
  exact ((((hf i).bd_mass.of_pd (hc i) (fun d => (hd i d).bd_mass)).trace_cons
    (by norm_num) t).lower (by norm_num)).mass_le

variable [Run] {s : Studio} {e : ℝ}

/-- Crude slab to slice estimate costing the upper band exponent,
by Sobolev trace and price of one derivative. -/
lemma trace_price {a p : ℝ} {f : ℋ (s.Fields E)}
    (hf : PriceT N a p .slab e f) (hp : 0 ≤ p) :
    PriceT N a p .slice (e+p) f := by
  obtain ⟨C, hC⟩ := slabTrace (E := E)
  refine ⟨hf.band, ToneT.slice_iff.mpr ⟨hf.tone.cper, fun u t => ?_⟩⟩
  let z : ℋ ℝ := rss fun ij : s.A × s.B => mass (f u ij.1 ij.2)
  let y : ℋ (D → ℝ) := fun d => rss fun ij : s.A × s.B => mass (pd d (f u ij.1 ij.2))
  have hs : N.Bd (e+p) (z + ∑ d, y d) := Scale.Bd.add
    (((ToneT.slab_iff.mp hf.tone).2 u).mono (le_add_of_nonneg_right hp))
    (Scale.Bd.sum _ fun d _ => (ToneT.slab_iff.mp (hf.pd s.few s.few' d).tone).2 u)
  apply (show N.Bd (e+p) (C * (z + ∑ d, y d)) by dominance only [hs]).mono_left
  evt [hf.tone.cper, price_cd hf 1] with hc hd
  rw [Real.norm_of_nonneg (rss_nonneg _)]
  exact (hC _ (fun _ => hc ..) (fun _ => hd ..) _).trans (le_abs_self _)

end

/-! ### Shell matrix symbols -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def entryC (a : Column) : CX →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj a.2).comp (.proj a.1 : CX →L[ℝ] (D → ℂ))

lemma matrixOp_eq (ε : ℝ) (b : Stage → Column → E) (f x) :
    matrixOp ε b f x =
      ∑ a, Semi.op ε (spanBox ε) (fun p => b p a) (entry a f) x := by
  simp [matrixOp, LinearMap.sum_apply, Finset.sum_apply]

lemma matrixOp_zero (ε : ℝ) {b : Stage → Column → E} {x}
    (h : ∀ ζ a, b (x, ζ) a = 0) (f) :
    matrixOp ε b f x = 0 := by simp [matrixOp_eq, op_apply, h]

variable [Run] [FiniteDimensional ℝ E]
variable {s : Studio} {m : Mode} {p e a b : ℝ} {ε : ℋ ℝ}

variable {f : ℋ (s.Fields CX)} {q : ℋ (Stage → Column → E)}

lemma matrixOp_cost (he : WaveLen ε p) (hq : ∀ l, Film (fun z => q z l))
    (hf : PriceT N a b m e f) :
    PriceT N (max p a) (min p b) m e (fun t i j => matrixOp ε q (f t i j)) := by
  have h₀ (l) := op_box he ((hq l).boxed he) (hf.clm (entryC l))
  apply (fixed_sum fun l => (h₀ l).1.inter (h₀ l).2).congr
  evt []
  funext t i j x
  exact (matrixOp_eq ..).symm

variable {r : Screen s ε p m e Column}

lemma matrixOp_leads (hq : ∀ l, Film (fun z => q z l))
    {b : ℋ (Stage → Column → CX)} (hf : Leads r f b) :
    Leads r (fun t i j => matrixOp ε q (f t i j))
      (fun z l => ∑ k : Column, b z l k.1 k.2 • q z k) := by
  refine (Leads.sum fun k : Column => ((hf.apply k.1).apply k.2).read
    (op_principal r.wl.soft (hq k).slow ((hq k).boxed r.wl).wrapped)).congr ?_ (Ev.all rfl)
  evt []
  funext t i j x
  exact (matrixOp_eq ..).symm

lemma matrixOp_basic (hq : ∀ l, Film (fun z => q z l))
    (hf : Leads r f (fun _ l => Tay.cx (unit l))) :
    Leads r (fun t i j => matrixOp ε q (f t i j)) q := by
  apply (matrixOp_leads hq hf).congr (Ev.all rfl)
  evt []
  funext z l
  simp [Tay.cx, unit]

/-- Start a leader calculation with the identity symbol on matrices. -/
lemma leads_basic (he : WaveLen ε p) (hf : PriceT N 0 p m e f) :
    ∃ r : Screen s ε p m e Column,
      Leads r f (fun _ l => Tay.cx (unit l)) := by
  obtain ⟨r, h⟩ := screen_exists he (f := fun a t i j x => entryC a (f t i j x))
    (fun a => hf.clm (entryC a))
  refine ⟨r, Leads.pi fun i => Leads.pi fun j =>
    (h (i, j)).congr (Ev.all rfl) ?_⟩
  evt []
  funext z l
  simp [Tay.cx, unit, eq_comm]

end

def amp : (Polar → ℝ) →L[ℝ] Audio :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (.proj i)

lemma amp_eq (f) (i) : amp f i = ↑(f i) := rfl

section
variable [Run] {g : ℋ Met}

lemma jump_film (hg : Climate g) (j : Chunk) (l : Column) :
    Film (fun z => promote (direct j g z l)) :=
  ((films hg j).2.1.apply l).clm promote

lemma forward_film (hg : Climate g) (j : Chunk) (l : Column) :
    Film (fun z => amp (via j g z l)) :=
  ((films hg j).2.2.1.apply l).clm amp

lemma slip_film (hg : Climate g) (j : Chunk) (l : Column) :
    Film (fun z => amp (slips j g z l)) :=
  ((films hg j).2.2.2.apply l).clm amp

end

/-! ### Spatial readers -/

def rest (k : Z 4) : Z 3 := fun i => k i.succ

lemma phase_per {M : ℕ} (i : Slot M) : Per (phase i) := by
  intro z n
  exact per_wave (k i) z.tail (rest n)

def single (i : Polar) : ℂ →L[ℝ] Audio :=
  ContinuousLinearMap.single ℝ (fun _ => ℂ) i

def emit (i : Polar) : Reader Audio where
  toFun f x := single i (f x)
  map_add' _ _ := funext fun _ => map_add (single i) _ _
  map_smul' _ _ := funext fun _ => map_smul (single i) _ _

lemma plane_slice (n : Z 4) (c : ℂ) (t : ℝ) (x : X 3) :
    plane n c (X.cons t x) = plane n c (X.cons t 0) * wave (lat (rest n)) x := by
  simp only [plane, wave, X.dot_tail (lat n), X.cons_zero, X.tail_cons,
    show (lat n).tail = lat (rest n) from rfl, dotProduct_zero, add_zero,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [mul_right_comm]

lemma listen_emit {M : ℕ} (i : Polar) (n : Z 4) (c : ℂ) (t : ℝ) (j : Slot M) :
    listen _ (emit i (plane n c)) t j =
      if k j = rest n ∧ j.2 = i then plane n c (X.cons t 0) else 0 := by
  rw [listen_eq]
  · change fc (fun y => (Pi.single i (plane n c (X.cons t y)) : Audio) j.2) _ = _
    simp only [Pi.single_apply]
    by_cases h : j.2 = i
    · simp only [h, ite_true, and_true]
      rw [funext (plane_slice n c t)]
      change fc (fun x => plane n c _ • wave _ x) _ = _
      rw [fc_smul, fc_wave]
      simp [Pi.single_apply]
    · simp [h]
  · exact ⟨(single i).continuous.comp ((continuous_wave_right _).mul continuous_const),
      fun x m => congrArg (single i) (congrArg (· * c) (per_wave n x m))⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

lemma read_row {M : ℕ} {ε : ℝ} {b : Phase → Polar → E}
    (hb : ∀ l : Z 3, l ∉ Beam.box M → ∀ z, b (z, ε • lat l) = 0) (i : Polar) :
    Reads ε (castRow (row ε b) ∘ₗ listen M ∘ₗ emit i)
      (fun p => b (p.1, p.2.tail) i) := by
  intro n c z
  change ∑ j : Slot M, listen M (emit i (plane n c)) (z 0) j • row ε b j z =
    plane n c z • b (z, ε • lat (rest n)) i
  simp only [listen_emit, ite_smul, zero_smul]
  by_cases hn : rest n ∈ Beam.box M
  · let j : Slot M := (⟨_, hn⟩, i)
    rw [Fintype.sum_eq_single j]
    · rw [ite_eq_left ⟨rfl, rfl⟩, row, smul_smul]
      have he := plane_slice n c (z 0) z.tail
      rw [X.cons_tail] at he
      rw [he]
      rfl
    · exact fun j' h => ite_eq_right (fun he => h (Prod.ext (Subtype.ext he.1) he.2))
  · rw [hb _ hn, Pi.zero_apply, smul_zero]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun he => hn ?_
    rw [← he.1]; exact j.1.property

variable [Run]

omit [IsScalarTower ℝ ℂ E] in
lemma voiced_of {M : ℋ ℕ} {b : ℋ (Slot M → X 4 → E)} {e : ℝ} {r : ℋ ℝ}
    (hr : N.Bd e r)
    (hp : Ev (∀ i, Per (b i)))
    (hs : ∀ (i : ℋ (Slot M)) (z : ℋ (X 4)),
      Air z r (fun x => conj (phase i x) • b i x)) :
    Voiced N b e :=
  ⟨hp, fun i z => (hs i z).mono (by dominance only [hr])⟩

omit [IsScalarTower ℝ ℂ E] in
lemma row_voice {M : ℋ ℕ} {b : ℋ (Phase → Polar → E)} {e : ℝ}
    (hp : Ev (Repeats b)) (hs : Calm e b) (ε : ℋ ℝ) :
    Voiced N (fun i : Slot M => row ε b i) e := by
  refine ⟨?_, fun i z => ?_⟩
  · evt [hp]
    intro i x n
    simp only [row, phase_per i x n, hp _ x n]
  · simp only [row, smul_smul, phase, conj_wave, wave_neg_mul, one_smul]
    obtain ⟨j, hj⟩ := Ev.exists_const (fun [Cur] => i.2)
    refine ((Voices.slice (hs (z, η ε i))).clm (.proj j)).congr ?_
    evt [hj]; rw [hj]; exact EventuallyEq.refl ..

/-- Good spatial row symbol; soft bounds on all jets, vanishing on scaled
frequencies outside the slot box. -/
structure Spatial (ε : ℋ ℝ) (b : ℋ (Phase → Polar → E)) : Prop where
  per : Ev (Repeats b)
  calm : Calm 0 b
  quiet : Ev (∀ l : Z 3, l ∉ Beam.box (size ε) → ∀ z, b (z, ε • lat l) = 0)

def trimPhase : Stage →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ (X 4) (X 4)).prod
    ((ContinuousLinearMap.pi (fun i : Fin 3 =>
      (.proj i.succ : X 4 →L[ℝ] ℝ))).comp (.snd ℝ (X 4) (X 4)))

variable [FiniteDimensional ℝ E]
variable {s : Studio} {p : ℝ} {ε : ℋ ℝ} {m : Mode} {b : ℋ (Phase → Polar → E)}

lemma Spatial.principal (hb : Spatial ε b) (he : WaveLen ε p) (hm : m ≠ .sup) (i : Polar) :
    Principal s ε p m (castRow (row ε b) ∘ₗ listen (size ε) ∘ₗ emit i)
      (fun z => b (z.1, z.2.tail) i) where
  slow :=
    ⟨hb.per.mono fun h _ _ _ => congrFun (h ..) i, fun z _ =>
      ((hb.calm (trimPhase z)).comp (f := trimPhase) (x := z) (fixed_fits trimPhase z)).clm (.proj i)⟩
  reads := hb.quiet.mono fun h => read_row h _
  cost hf := by
    have hv := row_voice hb.per hb.calm ε (M := size ε)
    have hh := sPrice_listen he.exponent (size_bd he) hm (hf.clm (single i))
    have hc := hh.castRow he.exponent (size_bd he) hm hv (.inl rfl)
    rw [add_zero] at hc
    exact hc

variable {e : ℝ} {r : Screen s ε p m e Column}
  {f : ℋ (s.Fields Audio)} {q : ℋ (Stage → Column → Audio)}

lemma Spatial.leads (hb : Spatial ε b) (hm : m ≠ .sup) (hf : Leads r f q) :
    Leads r (fun t i j => castRow (row ε b) (listen (size ε) (f t i j)))
      (fun z a => ∑ i, q z a i • b (z.1, z.2.tail) i) := by
  refine (Leads.sum fun i => (hf.apply i).read (hb.principal r.wl hm i)).congr ?_ (Ev.all rfl)
  evt []
  funext t i j x
  have he : ∑ l, emit l (fun y => f t i j y l) = f t i j := by
    funext y k
    simp [emit, single, Finset.sum_apply, Pi.single_apply]
  simp only [LinearMap.comp_apply]
  rw [← Finset.sum_apply, ← map_sum, ← map_sum, he]

/-- Action on leaders by listening (analysis) then casting, for a synthesis row
given by a good spatial symbol up to a voiced ε error. -/
lemma Spatial.leads_approx (hb : Spatial ε b) (hm : m ≠ .sup) (hf : Leads r f q)
    (d : ℋ (Slot (size ε) → X 4 → E)) (hd : Voiced N (d - row ε b) (-p)) :
    Leads r (fun t i j => castRow d (listen _ (f t i j)))
      (fun z a => ∑ i, q z a i • b (z.1, z.2.tail) i) := by
  have hh := sPrice_listen r.wl.exponent (size_bd r.wl) hm hf.price
  have hc := hh.castRow r.wl.exponent (size_bd r.wl) hm hd (.inl rfl)
  refine (hb.leads hm hf).approx ?_
  rw [sub_eq_add_neg e]
  apply hc.congr
  evt []
  funext t i j x
  simp only [castRow_run, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

end

/-! ### Actual playback -/

section
variable [Trial] (j : Chunk) (g : Met) (ε : ℝ)

def runInk (w : List D) (i : Slot (size ε)) (z : X 4) : CX :=
  (-I)^w.length • (spool j g ε).stamp ε w i z

/-- Tiled signed stamp. -/
def part (w : List D) (i : Slot (size ε)) : Stereo :=
  tile (runInk j g ε w i)

lemma part_nil : part j g ε [] = departure j g ε := by
  funext
  simp [part, departure, tile, runInk, Spool.stamp, stamp]

/-- Principal symbol of `part`. -/
def topRow (w : List D) (p : Phase) (i : Polar) : Mat 4 :=
  P₀ (deck j g) w (torCell p.1, p.2) i

/-- After listen, march the state and cast. Thus `half` consists of `jump` and a multiple
of this applied to `forward`. -/
def post (f : X 4 → Audio) :=
  castRow (departure j g ε) (travel j g ε f)

variable (f : Stereo)

/-- Forcing in the state equation. -/
def recording := listen (size ε) (forward j g ε f)

/-- Evolved state. -/
def playing := travel j g ε (forward j g ε f)

lemma half_eq :
    half j g ε f =
      jump j g ε f + (ii ε)⁻¹ • castRow (departure j g ε) (playing j g ε f) :=
  rfl

def disc : Drum := kit (spool j g ε)

lemma disc_per : Repeats (disc j g ε) := by
  intro v x k
  simp [disc, kit, torCell_per x k]

end

variable [Run]

/-- Parameters for estimating our half-wave solution at one cylinder and shell
of exponent `p`. -/
structure Bill (p : ℝ) (ε : ℋ ℝ) (g : ℋ Met) : Prop where
  wl : WaveLen ε p
  climate : Climate g

namespace Bill
variable {p : ℝ} {ε : ℋ ℝ} {g : ℋ Met} (h : Bill p ε g) (j : Chunk)
include h

lemma play : Play width (deck j g) := Parametrix.play h.climate j
lemma press : Press (size ε) ε (ε^2) width (deck j g) (spool j g ε) :=
  Parametrix.press h.wl h.climate j

lemma guide : Guide (size ε) ε (ε^2) (disc j g ε) (disc j g ε) :=
  (h.press j).guide

lemma powered : Powered N p (rotor j g ε) := by
  let A : ℋ Drum := disc j g ε
  have he : N.g.Dom (-I / ↑ε) (N.val ^ p) := by dominance only [h.wl.mag]
  have hp : N.g.Dom (1 : ℋ ℝ) (N.val ^ p) := by dominance only [h.wl.exponent]
  change Powered _ _ (gen ε A.h A.r)
  refine powered_spatial h.wl.exponent (size_bd h.wl) (row_voice ?_ ?_ ε)
  · evt []
    intro v x k
    funext
    simp [raw, A, Drum.h, Drum.r, disc_per j g ε v x k]
  · intro z
    have ha : Air z 1 A := (h.guide j).ideal.2 z
    apply Sym.pi; intro k; apply Sym.pi; intro l
    apply Sym.add
    · by_cases hk : k = l
      · simp only [ite_eq_left hk]
        simpa only [mul_one] using! (Sym.const he).smul (ha.fst.clm Complex.ofRealCLM)
      · simp only [ite_eq_right hk]
        exact Sym.zero
    · exact (((ha.snd.clm (.proj k)).clm (.proj l)).clm Complex.ofRealCLM).mono hp

lemma top_spatial (w : List D) :
    Spatial ε (fun z i => promote (topRow j g w z i)) := by
  have hp := (h.play j).P0 w
  refine ⟨?_, fun z => ?_, ?_⟩
  · evt []
    intro v x k
    simp [topRow, torCell_per x k]
  · have hb := cell_air (z := z) (Ev.all room_lt) (by
      evt [hp.quiet] with hx
      exact fun p ht => (hx p (fun hn => ht.not_ge hn.1.large.norm_le)).val)
      (hp.sym _)
    exact (breeze_zero _ _).mpr (Sym.pi fun i => (hb.clm (.proj i)).clm promote)
  · evt [hp.quiet, h.wl.pos, size_big h.wl, width_good.pos] with hx he hs hw
    intro l hl z
    have hn : width < len (ε • lat l) := by
      refine lt_of_lt_of_le ?_ (norm_le_len _)
      rw [norm_smul, norm_lat, Real.norm_of_nonneg he.le]
      rw [box_iff, not_le] at hl
      exact (lt_of_lt_of_le (by linarith only [hw]) hs).trans (mul_lt_mul_of_pos_left hl he)
    simp only [topRow, (hx (torCell z, ε • lat l) (fun h => hn.not_ge h.2.2)).val,
      Pi.zero_apply, map_zero]
    rfl

/-- All parts muted where the indicated margin mask isn't 1. -/
lemma mute (n : ℕ) (hn : 0 < n) :
    Ev (∀ x, margin n x ≠ 1 → ∀ w i, part j g ε w i x = 0) := by
  evt [(h.play j).reel_support ε, zone_spec n] with hs hz
  intro x hm w i
  have hb : torCell x ∉ tsupport (zone 0) :=
    fun hb => hm ((hz.2.2.2 _ hn _ hb).self_of_nhds)
  have hv : (spool j g ε).stamp ε w i (torCell x) = 0 :=
    stamp_quiet (isClosed_tsupport _) (fun _ ht => (hs _ ht).1) ε _ w i hb
  change runInk j g ε w i (torCell x) = _
  rw [runInk, hv, smul_zero]

lemma part_error (w : List D) :
    Voiced N (part j g ε w -
      row ε (fun z i => promote (topRow j g w z i))) (-p) := by
  let U := h.top_spatial j w
  have hp := (row_voice U.per U.calm ε (M := size ε)).per
  refine voiced_of h.wl.mag.1 ?_ ?_
  · evt [hp]
    intro i x k
    simp only [part, Pi.sub_apply, tile_per _ x k, hp i x k]
  · intro i z
    have hv := ((h.press j).plane (z := torCell z) w i).1
    refine Air.repl (sym_tile (x := z) ?_ hv) ?_
    · evt [(h.press j).room, ((h.play j).P0 w).quiet] with hr hq
      intro z hz
      by_contra hn
      have hnl : ¬Large z := fun hz => hn (hz.norm_le.trans_lt room_lt)
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
      rw [plane_eq]
      filter_upwards [compact_large.isClosed.isOpen_compl.mem_nhds hnl] with x hn
      simp [signal, hr.silence ε hn w i, listenF, notes, playF,
        (hq (x, η ε i) (fun he => hn he.1.large)).val]
    · evt []
      funext x
      rw [plane_eq]
      have hp : conj (phase i x) * phase i x = 1 := by simp [phase, conj_wave, wave_neg_mul]
      simp only [Pi.sub_apply, part, row, topRow, tile, LinearMap.coe_mk, AddHom.coe_mk,
        signal, ph, per_cell (phase_per i), map_mul, map_pow, Complex.conj_I, smul_sub, smul_smul,
        hp, one_smul, runInk]
      rw [mul_comm]
      rfl

lemma part_voice (w : List D) : Voiced N (part j g ε w) 0 := by
  let U := h.top_spatial j w
  have V := row_voice U.per U.calm ε (M := size ε)
  refine ⟨Ev.all (fun _ => tile_per _), fun i z => ?_⟩
  have hm : N.g.Dom (N.val ^ (-p)) (N.val ^ (0 : ℝ)) := by
    dominance only [h.wl.exponent]
  refine Air.repl ((((h.part_error j w).sym i z).mono hm).add (V.sym i z)) ?_
  evt []
  funext
  simp [smul_sub]

lemma dep_voice : Voiced N (departure j g ε) 0 := by
  simpa only [part_nil] using h.part_voice j []

lemma dep_high : High N p (departure j g ε) := by
  intro i hi z
  have hb : Ev (η ε i ∉ band (4*width)) := by
    refine Ev.not_iff.mpr fun hn => hi ?_
    have he : Ev ((4*width)⁻¹ ≤ |ε| * wt (k i)) := by
      evt [hn]
      apply hn.1.trans
      rw [η, len_smul]
      exact mul_le_mul_of_nonneg_left (len_le_br _) (abs_nonneg _)
    dominance only [he, h.wl.mag, width_good.bd, width_good.pos]
  have hx : Ev (departure j g ε i z = 0) := by
    evt [hb, (h.play j).reel_support ε] with hb hc
    have h₀ : spool j g ε (torCell z, η ε i) = 0 := by
      by_contra hn
      exact hb (hc _ (subset_tsupport _ hn)).2
    simp [departure, row, Spool.b, tile, h₀]
  dominance only [hx]

/-! ### Output estimates -/

variable {s : Studio} {m : Mode} {a b e : ℝ} {f : ℋ (s.Fields CX)}

lemma jump_cost (hf : PriceT N a b m e f) :
    PriceT N (max p a) (min p b) m e (fun t i k => jump j g ε (f t i k)) :=
  matrixOp_cost h.wl (jump_film h.climate j) hf

lemma forward_cost (hf : PriceT N a b m e f) :
    PriceT N (max p a) (min p b) m e (fun t i k => forward j g ε (f t i k)) :=
  matrixOp_cost h.wl (forward_film h.climate j) hf

lemma ear (hm : m ≠ .sup) {y : ℋ (s.Fields Audio)}
    (hy : PriceT N 0 p m e y) :
    SPrice N p m e (fun t i k => listen (size ε) (y t i k)) :=
  sPrice_listen h.wl.exponent (size_bd h.wl) hm hy

variable {v : ℋ (s.P → s.A → s.B → Track (size ε))}

omit h [Run] in
lemma launch_ok : Ev (|launch j| ≤ Real.pi) :=
  Ev.all ((launch_abs j).trans (by linarith [Real.pi_gt_three]))

lemma march_price (hm : m ≠ .sup) (hv : SPrice N p m e v) :
    SPrice N p m e (fun t i k => march (rotor j g ε) (launch j) (v t i k)) :=
  hv.march h.wl.exponent (size_bd h.wl) hm (h.powered j) (launch_ok j)

lemma cast_price (hm : m ≠ .sup) (hv : SPrice N p m e v) :
    PriceT N p p m e (fun t i k => castRow (departure j g ε) (v t i k)) := by
  simpa only [add_zero] using hv.castRow h.wl.exponent (size_bd h.wl) hm
    (h.dep_voice j) (.inr ⟨rfl, h.dep_high j⟩)

lemma post_cost (hm : m ≠ .sup) {y : ℋ (s.Fields Audio)} (hy : PriceT N 0 p m e y) :
    PriceT N p p m e (fun t i k => post j g ε (y t i k)) :=
  h.cast_price j hm (h.march_price j hm (h.ear hm hy))

lemma half_from
    (hj : PriceT N p p m (p+e) (fun t i k => jump j g ε (f t i k)))
    (hv : PriceT N p p m e (fun t i k => post j g ε (forward j g ε (f t i k)))) :
    PriceT N p p m (p+e) (fun t i k => half j g ε (f t i k)) :=
  hj.add (priceTwist hv (show N.Bd p ((ii ε)⁻¹) by dominance only [spiral_mag h.wl]))

/-- Main cost of the half-wave solution (before any ε² prefactor): extra `p`,
and band of both terms confined to this `p`. -/
lemma half_pay (hm : m ≠ .sup) (hf : PriceT N a b m e f) :
    PriceT N p p m (p+e) (fun t i k => half j g ε (f t i k)) := by
  refine h.half_from j
    ((h.jump_cost j hf).mono (le_max_left ..) (min_le_left ..)
      (le_add_of_nonneg_left h.wl.exponent))
    (h.post_cost j hm ?_)
  exact (h.forward_cost j hf).band_mono (h.wl.exponent.trans (le_max_left ..)) (min_le_left ..)

lemma half_slice (hf : PriceT N a b .slab e f) :
    PriceT N p p .slice (p+e) (fun t i k => half j g ε (f t i k)) := by
  refine h.half_from j ?_ (h.cast_price j (by decide) ?_)
  · rw [add_comm]
    exact trace_price ((h.jump_cost j hf).band_mono (le_max_left ..) (min_le_left ..)) h.wl.exponent
  · exact (h.ear (m := .slab) (by decide) ((h.forward_cost j hf).band_mono
      (h.wl.exponent.trans (le_max_left ..)) (min_le_left ..))).march_slice
        h.wl.exponent (size_bd h.wl) (h.powered j) (launch_ok j)

omit h in
private lemma free_cost {a' b' : ℝ} (hf : ∀ c, PriceT N a b .sup c f) :
    PriceT N a' b' m e f := by
  refine (hf 0).negl_refreq s.few s.few' ?_
  intro t i k x c
  exact ((PriceT.sup_iff.mp (hf c)).2 t x).mono_left
    (Ev.all ((le_rss (fun ij : s.A × s.B => f t ij.1 ij.2 x) (i, k)).trans (le_abs_self _)))

/-- Tiny cost if the input band misses this shell. -/
lemma half_outside (hf : PriceT N a b m e f) (hp : p ∉ Set.Icc a b)
    {a' b' e' : ℝ} {m' : Mode} :
    PriceT N a' b' m' e' (fun t i k => half j g ε (f t i k)) := by
  have hl : min p b < max p a := by simp only [Set.mem_Icc] at hp; grind
  refine free_cost (a := p) (b := p) fun c => ?_
  rw [show c = p + (c-2.5*p) + 1.5*p by ring]
  exact (h.half_from j (m := .slice)
    ((h.jump_cost j hf).void s.few s.few' hl)
    (h.post_cost j (by decide)
      ((h.forward_cost j hf).void s.few s.few' hl))).bern
    s.few s.few' h.wl.exponent

end Bill

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
