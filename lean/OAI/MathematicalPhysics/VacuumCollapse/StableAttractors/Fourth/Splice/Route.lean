module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Port
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Seal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFTorus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import Mathlib.LinearAlgebra.Matrix.ToLin -- internal
import Mathlib.Analysis.Real.Pi.Bounds

-- internal

/-!
# Routing through a window

For a bin, the entry leg is given. For the exit leg take all tiles with
admissible markers. Given lit ports (localized axial traces with good
principal matrices) on both legs with balanced common normalization,
there are transfer matrices joining them with the required norm bound
and support.

* Reading energy in tint coordinates: match the sharp window estimate
  with the norm dictated by the FIOs.
* `dst` is what we feed into the right inverse: relay through the window
  (keeping track of principal and spill pieces), color and cut off.
* Hit analysis (`dst_aim`) steers the right inverse via fullness and
  gives license to trim the resulting matrices to our required support.
* Sharp bound: `trim_bound` combines the three parts (synthesis, energy,
  inversion); trace identity mod negligible: `matches_relay`.
* Exported results (at end): `route`, goodness and positional properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false
noncomputable section

-- begin internal

section
open scoped Dominance Price

open Ep (K)
open Run
open Window (Data)
open Torus
open scoped ComplexConjugate Accelerate FastAdditive

set_option synthInstance.maxSize 512

open Blend

variable [Epoch] {R : Region} {k : Shape} {s : Stage R k}
variable {w : ℋ (ColorMap k)} {p q : ℋ (Port R k)} {i j : ℋ R.Tile}
open Filter Topology MeasureTheory

/-! ## Reading energy in tint coordinates -/

section Profile
omit [Epoch]
variable {ι : Type} [Fintype ι]
  {u v : X 3 → EuclideanSpace ℂ ι}

/-- Bar lengths in an energy histogram. -/
def bars (u : X 3 → EuclideanSpace ℂ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => n2t fun y => u y i

lemma bars_norm (hu : Continuous u) : ‖bars u‖ = n2t u := by
  rw [EuclideanSpace.norm_eq]
  change √(∑ i, ‖n2t (fun y => u y i)‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs, n2t, norm2_sq]
  rw [← integral_finsetSum]
  · simp only [norm2, EuclideanSpace.norm_sq_eq]
  · exact fun i _ => norm2_int_sq (memLp_μ ((EuclideanSpace.proj i).continuous.comp hu) _)

def excess (u v : X 3 → EuclideanSpace ℂ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => max 0 (bars u i - bars v i)

lemma excess_le (hu : Continuous u) (hv : Continuous v) :
    max 0 (n2t u - n2t v) ≤ ‖excess u v‖ := by
  rw [← bars_norm hu, ← bars_norm hv]
  refine max_le (norm_nonneg _) (sub_le_iff_le_add.mpr (le_trans ?_ (norm_add_le _ _)))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  refine pow_le_pow_left₀ (show 0 ≤ bars u i from n2t_nn _) ?_ _
  exact sub_le_iff_le_add.mp (le_max_right _ _)

end Profile

omit [Epoch] in
lemma excess_bd {ι : Type} [Fintype ι] {u v : ℋ (X 3 → EuclideanSpace ℂ ι)}
    (hu : Ev (Continuous u)) (hv : Ev (Continuous v)) {a : ℝ}
    (h : ∀ i, K.Bd a (max 0 (bars u i - bars v i))) :
    K.Bd a (max 0 (n2t u - n2t v)) := by
  have g : K.Bd a (excess u v) := e_bd h
  refine g.mono_left ?_
  evt [hu, hv]
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact excess_le hu hv

/-- Matrix of one color block. -/
def stroke (v : ColorMap k) (b : k.Pair) (i j : Slot k b) : ℂ :=
  v b (Pi.single j 1) i

omit [Epoch] in
lemma stroke_bd (hw : Balanced w) (b : k.Pair) (i : Slot k b) :
    K.Bd 0 (stroke w b i) := by
  refine .pi fun j => ?_
  have h := (hw b).1.clm_apply (K.const_bd (Pi.single j 1))
  exact (h.mono (zero_add _).le).mono_left (Ev.all (PiLp.norm_apply_le _ i))

omit [Epoch] in
lemma stroke_eq (v : ColorMap k) (b : k.Pair) (i : Slot k b) (x : Slot k b → ℂ) :
    v b x i = ∑ j, stroke v b i j * x j := by
  let A := ((EuclideanSpace.equiv _ ℂ).toContinuousLinearMap ∘L
    (v b).toContinuousLinearMap).toLinearMap
  exact congrFun (LinearMap.toMatrix'_mulVec A x).symm i

namespace Stage
variable (s)

lemma ink_bars [Cur] (v : ColorMap k) (d : Data k) (b : k.Pair) (i : Slot k b) :
    bars (s.ink v d) ⟨b, i⟩ =
      ‖s.weight b‖ * n2t (∑ j, stroke v b i j • d b j) := by
  rw [← n2t_smul]
  change n2t (fun y => stain b (s.ink v d y) i) = _
  apply congrArg n2t
  funext y
  rw [ink_proj, Pi.smul_apply, Finset.sum_apply]
  exact congrArg (fun z => s.weight b • z) (stroke_eq v b i (fun j => d b j y))

variable {d : ℋ (Data k)} {a : ℝ}

lemma ink_bars_bd (hw : Balanced w) (b : k.Pair) (i : Slot k b)
    (hd : ∀ j, K.RegT (d b j)) (hl : ∀ j, K.L2T (s.levelRate b + a) (d b j)) :
    K.Bd a (bars (s.ink w d) ⟨b, i⟩) := by
  simp only [ink_bars]
  have hb (j) : K.Bd 0 (stroke w b i j) :=
    (stroke_bd hw b i).mono_left (Ev.all (norm_le_pi_norm _ _))
  have hx := Scale.L2T.sum (fun j => (hl j).smul (hb j))
    (fun j => (hd j).csmul (hb j).modt)
  exact ((s.weight_mag b).bd.norm.mul hx.bd).mono (by linarith only)

/-- Decode: control L² of each component from L² of the tint. -/
lemma bleach (hw : Balanced w) (hd : ∀ b j, K.RegT (d b j))
    (hl : K.Bd a (n2t (s.ink w d))) (b : k.Pair) (j : Slot k b) :
    K.L2T (s.levelRate b + a) (d b j) := by
  let c : ℋ ℝ := ‖(s.weight b)⁻¹‖ * (‖(w b).symm.toContinuousLinearMap‖ * ‖stain b‖)
  have hc : K.Bd (s.levelRate b) c := by
    unfold c
    dominance only [s.weight_mag b, (hw b).2]
  refine (hc.mul hl).mono_left ?_
  evt [(s.weight_mag b).lo.ne_zero, reg_cont (s.ink_reg hw hd)] with g f
  rw [Real.norm_of_nonneg (n2t_nn _)]
  refine le_trans ?_ (le_abs_self _)
  unfold c
  refine norm2_le_mul (by positivity) (memLp_μ f _) fun y => ?_
  refine (norm_le_pi_norm (fun j : Slot k b => d b j y) j).trans ?_
  rw [← s.ink_rec w d b y g, norm_smul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact ((w b).symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((stain b).le_opNorm _) (norm_nonneg _))

/-- Enough charge for the energy estimate. -/
def Funded : Prop := Window.toll * (s.m + cost) ≤ s.bill

lemma funded (h : 10000 * Window.toll < surge) : s.Funded := by
  have hm : s.m + cost ≤ 10000 * (Ep.a + s.x) := by fees s
  unfold Funded bill
  price only [hm, h, Window.toll_pos, s.rates]

lemma read_energy (hf : s.Funded) (hw : Balanced w)
    (hd : s.scene.Ready d) (hl : K.Bd 0 (n2t (s.ink w d))) :
    s.scene.Energy s.levelRate d (s.win.pass s.C' d) (s.win.lead s.C' d) :=
  (s.scene.solved s.admits hd).energy _
    (fun _ _ h => by unfold Funded at hf; fees s [hf, s.duty_gap h])
    (fun b j => (s.bleach hw (fun b j => (hd b j).reg) hl b j).mono (add_zero _).le)

lemma relay_pass (hf : s.Funded) (hw : Balanced w)
    (hd : s.scene.Ready d) (hl : K.Bd 0 (n2t (s.ink w d))) (b : k.Pair) (j : Slot k b) :
    K.L2T (10 * surge * (Ep.a + s.x)) (s.win.pass s.C' d b j) := by
  apply ((s.read_energy hf hw hd hl).field b j).mono
  rw [mul_assoc]
  fees s [s.duty_le b]

lemma ink_relay (hw : Balanced w) (hd : s.scene.Ready d) (spill : Bool) :
    K.RegT (s.ink w (s.relay spill d)) :=
  s.ink_reg hw (s.relay_reg hd spill)

lemma relay_sharp (hf : s.Funded) (hw : Balanced w)
    (hd : s.scene.Ready d) (hl : K.Bd 0 (n2t (s.ink w d))) :
    K.Bd (-δ / 100000) (max 0 (n2t (s.ink w (s.relay false d)) - n2t (s.ink w d))) := by
  refine excess_bd (reg_cont (s.ink_relay hw hd false)) (reg_cont (s.ink_inlet hw hd)) ?_
  rintro ⟨b, i⟩
  have h := (s.read_energy hf hw hd hl).sharp _ s.ready.exit b _ (stroke_bd hw b i)
  simp only [ink_bars, ← mul_sub]
  have e (r x : ℝ) : max 0 (‖r‖ * x) = ‖r‖ * max 0 x := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]
  simp only [e]
  exact ((s.weight_mag b).bd.norm.mul h).mono (by fees s)

lemma relay_spill (hf : s.Funded) (hw : Balanced w)
    (hd : s.scene.Ready d) (hl : K.Bd 0 (n2t (s.ink w d))) :
    K.Bd (-δ / 100000) (n2t (s.ink w (s.relay true d))) := by
  have g (i : Main k) : K.Bd (-δ / 100000) (bars (s.ink w (s.relay true d)) i) := by
    refine s.ink_bars_bd hw i.1 i.2 (s.relay_reg hd true i.1) fun j => ?_
    exact ((s.read_energy hf hw hd hl).spill _ s.ready.exit i.1 j).mono (by fees s)
  have h : K.Bd (-δ / 100000) (bars (s.ink w (s.relay true d))) := e_bd g
  exact h.norm.congr ((reg_cont (s.ink_relay hw hd true)).mono fun hc => bars_norm hc)

end Stage

namespace Switch
open scoped EvRW VDom

local notation "P" => (Stage.fio s (Stage.exit s))
local notation "C" => (FIO.Setup.C P)

/-! ## Exit test fields -/

def capOf (s : Stage R k) [Cur] (_ : Fin 3) := √(s.bin.M)

lemma cap_mag (s : Stage R k) : K.Mag (s.m / 2) √(s.bin.M) :=
  FIO.Setup.mag_sqrt («P» := s.fio s.exit) s.exit_good'.good.M_mag s.exit_good'.good.M_pos

lemma resolution (s : Stage R k) : K.Res (capOf s) :=
  .of_mag (fun _ => s.exit_good'.good.M_pos.mono fun h => Real.sqrt_pos.mpr h)
    (fun _ => s.m / 2) (fun _ => cap_mag s)

/-- A fixed compact cutoff. -/
def shade (y : X 3) : ℂ := fog {0} 1 y

omit [Epoch] in
lemma shade_one {y : X 3} (h : ‖y‖ ≤ 1) : shade y = 1 := by
  unfold shade
  rw [fog_eq_one one_pos (Set.mem_singleton _) (by simpa using h), Complex.ofReal_one]

omit [Epoch] in
lemma shade_ball {y : X 3} (h : shade y ≠ 0) : ‖y‖ ≤ 2 := by
  simp only [shade, ne_eq, Complex.ofReal_eq_zero] at h
  obtain ⟨z, hz, d⟩ := near_of_fog_ne one_pos h
  cases Set.mem_singleton_iff.mp hz
  simpa using d.le

omit [Epoch] in
lemma shade_le (y : X 3) : ‖shade y‖ ≤ 1 := by
  rw [shade, Complex.norm_real, Real.norm_of_nonneg (fog_nonneg one_pos _ _)]
  exact fog_le_one one_pos _ _

lemma shade_sym (s : Stage R k) (y : ℋ (X 3)) :
    K.g.Sym ⊤ shade y (capOf s) (K.val ^ (0 : ℝ)) := by
  simp only [Real.rpow_zero]
  refine (((fog_sym K.g (Ev.all one_pos) {0} y).clm Complex.ofRealCLM)).cost ?_
  intro i
  unfold capOf
  vdom [cap_mag s, s.rates]

/-- Candidate field for the exit inversion. -/
def dst (s : Stage R k) [Cur] (w : ColorMap k) (spill : Bool) :
    Data k →ₗ[ℂ] (X 3 → Tint k) where
  toFun d y := shade y • s.ink w (s.relay spill d) y
  map_add' d e := funext fun y => by simp [smul_add]
  map_smul' c d := funext fun y => by simp [smul_comm c]

lemma dst_ball [Cur] (s : Stage R k) {v : ColorMap k} {spill : Bool} {d : Data k} {y : X 3}
    (h : dst s v spill d y ≠ 0) : ‖y‖ ≤ 2 :=
  shade_ball fun e => h (by simp [dst, e])

omit [Epoch] in
lemma cube_three {y : X 3} (hy : ‖y‖ ≤ 3) : y ∈ cube 3 :=
  ball_subset_cube _ (Metric.mem_ball.mpr (by simpa using hy.trans_lt Real.pi_gt_three))

variable {d : ℋ (Data k)}

lemma dst_ok (hw : Balanced w) (hd : s.scene.Ready d) (spill : Bool) :
    K.FieldOK (dst s w spill d) := by
  intro y
  have hm (i) : K.Modt (capOf s i) := (cap_mag s).bd.modt
  have e := Scale.JetMod.of_sym (shade_sym s y) hm (by dominance only)
  exact e.bilinear ((s.ink_relay hw hd spill).fieldOK y)
    (ContinuousLinearMap.lsmul ℝ ℂ)

lemma dst_field (hw : Balanced w) (hd : s.scene.Ready d) (spill : Bool) :
    (P).Field (dst s w spill d) := by
  have e := dst_ok hw hd spill
  refine ⟨fun h => ?_, fun y => (e y).uc, fun a y => (e y).modt a⟩
  exact (K.const_bd (2 : ℝ)).mono_left (h.mono fun n => (dst_ball s n).trans (le_abs_self _))

lemma dst_norm (hw : Balanced w) (hd : s.scene.Ready d) (spill : Bool) :
    Ev (FIO.Ltwo (dst s w spill d) ≤ n2t (s.ink w (s.relay spill d))) := by
  evt [reg_cont (s.ink_relay hw hd spill)] with hc
  rw [ltwo_eq]
  · refine norm2_mono (memLp_μ hc _) fun y => ?_
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (shade_le y))
  · intro y hy
    by_contra h
    exact hy (cube_three ((dst_ball s h).trans (by norm_num)))

section Single
variable (hw : Balanced w) (h : Port.Lit s w s.entry p) (hi : Ev (i ∈ s.entry.tiles))
  (spill : Bool) (f : Fiber k)
include hw h hi

local notation "feed" => (p.data i f)
local notation "echo" => (s.relay spill feed)

lemma ink_loc {y : ℋ (X 3)} (hy : Ev (y ∈ cube 3)) (n : ¬ K.Negl (s.ink w echo y)) :
    K.Bd (-0.35 * δ) (y - X.tail (s.entry.spot i).x) ∧ Ev (‖y‖ ≤ 1) := by
  contrapose! n
  refine s.ink_negl hw fun b j => ?_
  by_contra hx
  obtain ⟨e, r⟩ := h.relay_limited hi spill f b j hy hx
  exact n e r

lemma dst_close {y : ℋ (X 3)} (hy : Ev (y ∈ cube 3)) :
    K.Negl (dst s w spill feed y - s.ink w echo y) := by
  change K.Negl (shade y • s.ink w echo y - s.ink w echo y)
  by_cases n : K.Negl (s.ink w echo y)
  · dominance only [n, Ev.all (shade_le y)]
  · evrw [(ink_loc hw h hi spill f hy n).2.mono fun h => shade_one h]
    simp only [one_smul, sub_self]
    exact fun _ => .zero

lemma dst_position {z : ℋ FIO.Phase} (hz : (P).Hit (dst s w spill feed) z) :
    K.Bd (-0.35 * δ) (z.1 - X.tail (s.entry.spot i).x) := by
  obtain ⟨z', cz, hz⟩ := hz
  change K.Hit (capOf s) (dst s w spill feed) z'.1 (s.bin.M • z'.2) at hz
  obtain ⟨y, near, n⟩ := hz.val (resolution s)
  have hy : Ev (y ∈ cube 3) := by
    have h : Ev (dst s w spill feed y ≠ 0) := Ev.not_iff.mpr fun hz =>
      n (fun _ => Scale.Bd.zero.congr (hz.mono fun e => e.symm))
    exact h.mono fun e => cube_three ((dst_ball s e).trans (by norm_num))
  have r : ¬ K.Negl (s.ink w echo y) := by
    vdom [dst_close hw h hi spill f hy, n]
  have e := (ink_loc hw h hi spill f hy r).1
  have d : K.Bd (-R.mesh) (z'.1 - z.1) := cz.fst.bd
  have a := (Scale.xNear_const √(s.bin.M)).mp near
  have a : K.Bd (-(s.m / 2)) (z'.1 - y) := by dominance only [a, cap_mag s]
  vdom [e, d, a, s.rates]

/-- Any hit resulting from a single input fiber is aimed correctly. -/
lemma dst_aim {z : ℋ FIO.Phase} (hz : (P).Hit (dst s w spill feed) z) :
    s.Aim spill i z := by
  have l := dst_position hw h hi spill f hz
  obtain ⟨z', cz, hz⟩ := hz
  let ξ : ℋ (X 3) := s.bin.M • z'.2
  have r := s.relay_reg (h.ready hi f) spill
  have t := (raw_reg r).fieldOK
  have a : K.Hit (capOf s) (s.ink w echo) z'.1 ξ :=
    Scale.Hit.of_smul (a := shade) hz (resolution s) 0 fun y _ => shade_sym s y
  have a : K.Hit (capOf s) (raw echo) z'.1 ξ :=
    Scale.Hit.of_map (a := s.applyTint w) a (resolution s) t.tame (s.applyTint_bd hw).modt
  obtain ⟨j, a⟩ := (Scale.hit_euclidean_iff (resolution s) t.tame).mp a
  change K.Hit _ (echo j.1 j.2) z'.1 ξ at a
  obtain ⟨k, hk, near⟩ := a.spec (resolution s) (r j.1 j.2)
  have n := (Scale.fNear_const √(s.bin.M)).mp near
  apply (h.relay_cone hi spill f j.1 j.2 k hk).aim hi l
  have d : K.Bd (-R.mesh) (z'.2 - z.2) := cz.snd.bd
  have b := s.valid.freq.bd.smul d
  simp only [smul_sub] at b
  change K.Bd _ (ξ - _) at b
  vdom [b, n, cap_mag s, s.rates]

end Single

variable {v : ℋ (Line R k)} {z : ℋ FIO.Phase}

lemma mix_hit (hw : Balanced w) (h : Port.Lit s w s.entry p)
    (hv : Moderate s.entry v) (spill : Bool)
    (hz : (P).Hit (dst s w spill (mix s.entry v p.data)) z) :
    ∃ i : ℋ R.Tile, Ev (i ∈ s.entry.tiles) ∧ s.Aim spill i z := by
  obtain ⟨z', cz, hz⟩ := hz
  simp only [mix_map] at hz
  simp only [mix_heap, Finset.sum_fn] at hz
  have ok (j : ℋ (R.Tile × Fiber k)) (hj : Ev (j ∈ heap s.entry k)) :
      K.FieldOK (v j.1 j.2 • dst s w spill (p.data j.1 j.2)) := by
    have hi := heap_mem_ev hj
    obtain ⟨f, hf⟩ := Ev.exists_const j.2
    evrw [hf]
    intro y
    have c := (Scale.RegT.const (d := 3) (hv.coeff hi f)).fieldOK y
    exact c.bilinear (dst_ok hw (h.ready hi f) spill y) (ContinuousLinearMap.lsmul ℝ ℂ)

  obtain ⟨j, hj, r⟩ := Scale.Hit.of_sum
    (s := heap s.entry k)
    (w := fun j : R.Tile × Fiber k => v j.1 j.2 • dst s w spill (p.data j.1 j.2))
    hz (resolution s) (heap_card s.entry_good') (fun j hj => (ok j hj).tame)
  have hi := heap_mem_ev hj
  obtain ⟨f, hf⟩ := Ev.exists_const j.2
  evrw [hf] at r
  obtain ⟨b, hb⟩ := hv.coeff hi f
  exact ⟨j.1, hi, dst_aim hw h hi spill f ⟨z', cz,
    Scale.Hit.of_smul (a := fun _ => v j.1 f) r (resolution s) b (fun _ _ => .const hb.dom)⟩⟩

/-! ## Transfer columns -/

variable {A : ℋ (Drops R k)}

structure Plan (s : Stage R k) (w : ℋ (ColorMap k)) (p q : ℋ (Port R k))
    (A : ℋ (Drops R k)) : Prop where
  funded : s.Funded
  bal : Balanced w
  left : Port.Lit s w s.entry p
  right : Port.Lit s w s.exit q
  ticketSeal : Seal s w s.exit q A

section
variable (s) [Cur]

/-- Invert the exit synthesis on the output. -/
def out (w : ColorMap k) (q : Port R k) (A : Drops R k) (spill : Bool) :
    Data k →ₗ[ℂ] Line R k :=
  (C).solve A q.back ∘ₗ dst s w spill

def allows (spill : Bool) (i j : R.Tile) : Prop :=
  ∃ z, s.bin.Exit s.c.S spill i j z

open Classical in
/-- Two matrices (principal and spill) of transfer coefficients. -/
def trim (w : ColorMap k) (p q : Port R k) (A : Drops R k) : Stage.Cols R k :=
  fun spill i f j =>
    if allows s spill i j then out s w q A spill (p.data i f) j else 0

variable {s}

lemma clipped {w : ColorMap k} {p q : Port R k} {A : Drops R k}
    {i j : R.Tile} {f : Fiber k} {spill : Bool}
    (hj : trim s w p q A spill i f j ≠ 0) :
    allows s spill i j ∧ j ∈ s.exit.tiles := by
  classical
  by_cases a : allows s spill i j
  · refine ⟨a, ?_⟩
    by_contra hn
    apply hj
    rw [trim, ite_eq_left a]
    exact (C).solve_zero A q.back (dst s w spill (p.data i f)) j hn
  · exact (hj (by rw [trim, ite_eq_right a])).elim

end

namespace Plan

variable (h : Plan s w p q A)
include h

local notation "cols" => (trim s w p q A)

/-- Exit inversion applies under the steering condition on hits:
this gives fullness for the target, since the exit tiles were
chosen maximally. -/
lemma inv {d : ℋ (Data k)} (hd : s.scene.Ready d) (spill : Bool)
    (ha : ∀ z : ℋ FIO.Phase, (P).Hit (dst s w spill d) z →
      ∃ i : ℋ R.Tile, Ev (i ∈ s.entry.tiles) ∧ s.Aim spill i z) :
    (P).Solution A (dst s w spill d) (out s w q A spill d) s.outMax ((δ / 2000) / 8) := by
  apply h.ticketSeal.principal.solve s.exit_good'.good s.outMax_nn s.outMax_bd h.right.out_back
    (dst_field h.bal hd spill)
  intro z hz
  obtain ⟨i, hi, a⟩ := ha z hz
  refine ⟨a.lift hi, fun j hj => ?_⟩
  evt [s.mem_exit, hi, a.exit hi hj] with mem hi e
  obtain ⟨r, hr⟩ := e
  exact (mem j).mpr ⟨r, i, hi, spill, hr⟩

lemma inv_mix (hv : Moderate s.entry v) (spill : Bool) :
    (P).Solution A (dst s w spill (mix s.entry v p.data))
      (out s w q A spill (mix s.entry v p.data)) s.outMax ((δ / 2000) / 8) :=
  h.inv (mix_ready s.entry_good' h.left hv) spill (fun _ => mix_hit h.bal h.left hv spill)

lemma inv_one (hi : Ev (i ∈ s.entry.tiles)) (f : Fiber k) (spill : Bool) :
    (P).Solution A (dst s w spill (p.data i f))
      (out s w q A spill (p.data i f)) s.outMax ((δ / 2000) / 8) :=
  h.inv (h.left.ready hi f) spill fun _ hz => ⟨i, hi, dst_aim h.bal h.left hi spill f hz⟩

/-- The trim is negligible even without restricting j to the exit tiles. -/
lemma trim_one (hi : Ev (i ∈ s.entry.tiles)) (f : Fiber k) (spill : Bool) (j : ℋ R.Tile) :
    K.Negl (cols spill i f j - out s w q A spill (p.data i f) j) := by
  classical
  by_cases a : Ev (allows s spill i j)
  · refine Scale.Negl.zero.congr ?_
    evt [a]
    rw [trim, ite_eq_left a, sub_self]
  · have n : K.Negl (out s w q A spill (p.data i f) j) := by
      by_contra hn
      obtain ⟨z, hz, hj⟩ := (h.inv_one hi f spill).relation hn
      exact a ((dst_aim h.bal h.left hi spill f hz).exit hi hj)
    refine n.neg.congr ?_
    evt [Ev.not_iff.mpr a] with ha
    rw [trim, ite_eq_right ha, zero_sub]

omit h in
lemma diff_mix [Cur] (v : Line R k) (spill : Bool) (j : R.Tile) :
    (mix s.entry v (cols spill) - out s w q A spill (mix s.entry v p.data)) j =
      mix s.entry v (fun i f => cols spill i f j - out s w q A spill (p.data i f) j) := by
  rw [mix_map, Pi.sub_apply, mix_apply, mix_apply]
  simp only [mix, smul_sub, Finset.sum_sub_distrib]

lemma trim_size (hv : Moderate s.entry v) (spill : Bool) :
    K.Negl (size s.exit.tiles (mix s.entry v (cols spill)) -
      size s.exit.tiles (out s w q A spill (mix s.entry v p.data))) := by
  have n : K.Negl (size s.exit.tiles
      (mix s.entry v (cols spill) - out s w q A spill (mix s.entry v p.data))) := by
    apply size_negl s.exit_good'
    intro j _
    simp only [diff_mix]
    exact mix_negl s.entry_good' hv (fun i hi f => h.trim_one hi f spill j)
  exact fun a => (n a).mono_left (Ev.all ((size_sub _ _ _).trans (le_abs_self _)))

/-! ## Sharp bound -/

def base (s : Stage R k) [Cur] (spill : Bool) := if spill then 0 else s.inRate

lemma window_bound (hv : Ev (size s.entry.tiles v = 1)) (spill : Bool) :
    Ev (FIO.Ltwo (dst s w spill (mix s.entry v p.data)) ≤
      base s spill + K.val ^ (-δ / 200000)) := by
  have r := mix_ready s.entry_good' h.left (moderate_unit hv)
  have l := entry_low h.bal h.left hv
  have e := dst_norm h.bal r spill
  cases spill
  · change Ev (_ ≤ s.inRate + _)
    vdom [s.relay_sharp h.funded h.bal r l, entry_sharp h.bal h.left hv, e, s.rates]
  · change Ev (_ ≤ (0 : ℝ) + _)
    vdom [s.relay_spill h.funded h.bal r l, e, s.rates]

omit h in
lemma rate_split (s : Stage R k) [Cur] (spill : Bool) :
    Transfer.rate R k s.bin.s s.bin.t spill =
      s.outRate * base s spill + K.val ^ (-2 * spillGain) := by
  rw [Transfer.rate, base, mul_comm s.outRate, ← s.rate_product]
  split
  · rw [zero_mul]
  · rfl

omit h in
lemma base_bd (s : Stage R k) (spill : Bool) : K.Bd 0 (base s spill) := by
  cases spill
  · exact s.rates_bd.1
  · exact K.const_bd (0 : ℝ)

omit h in
lemma gap (s : Stage R k) : 0 < spillGain ∧ 500000 * spillGain < δ := by
  have := s.ladder
  price only

omit h in
lemma rate_slack (s : Stage R k) (spill : Bool) :
    Ev ((s.outMax + K.val ^ (-((δ / 2000) / 8))) * (base s spill + K.val ^ (-δ / 200000)) +
        K.val ^ (-δ) + K.val ^ (-δ) ≤ Transfer.rate R k s.bin.s s.bin.t spill) := by
  let a : ℋ ℝ := K.val ^ (-δ / 500) + K.val ^ (-((δ / 2000) / 8))
  let b : ℋ ℝ := K.val ^ (-δ / 200000)
  have h : K.Bd (-δ / 200000)
      (s.outRate * b + a * (base s spill + b) + K.val ^ (-δ) + K.val ^ (-δ)) := by
    have ha : K.Bd (-δ / 200000) a := by
      unfold a
      dominance only [s.ready.pos]
    have hb : K.Bd (-δ / 200000) b := (K.pow_mag _).bd
    have hx : K.Bd 0 (base s spill + b) := (base_bd s spill).add (hb.mono (by fees s))
    have hc := (K.pow_mag (-δ)).bd.mono (show -δ ≤ -δ / 200000 by fees s)
    exact ((((s.rates_bd.2.mul hb).mono (zero_add _).le).add
      ((ha.mul hx).mono (add_zero _).le)).add hc).add hc
  evt [h (-2 * spillGain) (by price only [gap s])] with e
  rw [rate_split, Stage.outMax, add_assoc s.outRate, add_mul, mul_add,
    add_assoc (s.outRate * _), add_assoc (s.outRate * _), add_assoc (s.outRate * _)]
  exact add_le_add le_rfl ((le_abs_self _).trans e)

lemma trim_bound (hv : Ev (size s.entry.tiles v = 1)) (spill : Bool) :
    Ev (size s.exit.tiles (mix s.entry v (cols spill)) ≤ Transfer.rate R k s.bin.s s.bin.t spill) := by
  have n := h.trim_size (moderate_unit hv) spill (-δ - 1) (-δ) (by linarith only)
  evt [n, (h.inv_mix (moderate_unit hv) spill).bound δ,
    h.window_bound hv spill, s.outMax_nn, rate_slack s spill] with n u b p r
  refine le_trans ?_ r
  refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans n)).trans (add_le_add (u.trans ?_) le_rfl)
  exact add_le_add
    (mul_le_mul_of_nonneg_left b (add_nonneg p (Real.rpow_nonneg K.pos.le _))) le_rfl

omit h in
lemma rate_bd (s : Stage R k) (spill : Bool) :
    K.Bd 0 (Transfer.rate R k s.bin.s s.bin.t spill) := by
  simp only [rate_split]
  dominance only [s.rates_bd.2, base_bd s spill, gap s]

lemma bound : Ev ((s.transfer cols 0).Bound s.c.d s.bin.s s.bin.t s.bin.tiles) := by
  have e : Ev (∀ spill v, size s.entry.tiles v = 1 →
      size s.exit.tiles (mix s.entry v (cols spill)) ≤ Transfer.rate R k s.bin.s s.bin.t spill) :=
    Ev.forall_finite.mpr fun spill => Ev.forall_dep.mpr fun _ =>
      Ev.imp_iff.mpr fun hv => h.trim_bound hv spill
  evt [e]
  exact ⟨fun _ _ _ _ _ hj => (clipped hj).2,
    fun spill => size_scale s.entry s.exit.tiles (cols spill) _ (e spill),
    fun _ _ _ _ hj => (hj rfl).elim⟩

lemma col_size (hi : Ev (i ∈ s.entry.tiles)) (f : Fiber k) (spill : Bool) :
    K.Bd 0 (size s.exit.tiles (cols spill i f)) := by
  have hv := hi.mono fun e => size_needle s.entry.tiles e f
  have t := h.trim_bound hv spill
  refine (rate_bd s spill).mono_left ?_
  evt [hi, t]
  rw [mix_needle _ _ hi] at t
  rw [Real.norm_of_nonneg (size_nonneg _ _)]
  exact t.trans (le_abs_self _)

lemma col_low (hi : Ev (i ∈ s.entry.tiles)) (f : Fiber k) (spill : ℋ Bool) (j : ℋ R.Tile) :
    K.Bd 0 (cols spill i f j) := by
  obtain ⟨b, hb⟩ := Ev.exists_const spill
  evrw [hb]
  refine (h.col_size hi f b).mono_left ?_
  evt []
  by_cases hz : cols b i f j = 0
  · rw [hz, norm_zero]
    exact norm_nonneg _
  · exact (vec_le _ _ (clipped hz).2).trans (le_abs_self _)

lemma pass (hi : Ev (i ∈ s.entry.tiles)) (f : Fiber k) (b : k.Pair) (m : Slot k b) :
    K.L2T (10 * surge * (Ep.a + s.x)) (s.win.pass s.C' (p.data i f) b m) := by
  have l := entry_low h.bal h.left (hi.mono fun e => size_needle s.entry.tiles e f)
  evrw [hi.mono fun e => mix_needle s.entry p.data e f] at l
  exact s.relay_pass h.funded h.bal (h.left.ready hi f) l b m

/-! ## Bridge trace -/

lemma matches_relay (hi : Ev (i ∈ s.entry.tiles)) (f : Fiber k) (spill : Bool)
    (b : k.Pair) (m : Slot k b) :
    K.VanishT (s.relay spill (p.data i f) b m - mix s.exit (cols spill i f) q.data b m) := by
  let d₀ : ℋ (Data k) := p.data i f
  let d₁ : ℋ (Data k) := s.relay spill d₀
  let line : ℋ (Line R k) := out s w q A spill d₀
  let d₂ : ℋ (Data k) := mix s.exit line q.data
  have inv := h.inv_one hi f spill
  have hv : Moderate s.exit line := inv.mod

  -- Match d₁ (true relay) and d₂ (reconstruction) in tint coordinates.
  have n : K.Negl (n2t (s.ink w (d₁ - d₂))) := by
    simp only [map_sub]
    refine n2t_negl (fun y hy => ?_)
    have u := dst_close h.bal h.left hi spill f hy
    have v : K.Negl ((C).synth A line y - dst s w spill d₀ y) := inv.error [] y
    have e := h.ticketSeal.synth_agrees s.exit_good' hv hy
    exact fun a => ((u a).sub_flip.sub_tri (v a).sub_flip).sub_tri (e a)

  -- Decode.
  have n : K.VanishT (d₁ b m - d₂ b m) := by
    have r (b) (m) : K.RegT ((d₁ - d₂) b m) :=
      (s.relay_reg (h.left.ready hi f) spill b m).sub (mix_ready s.exit_good' h.right hv b m).reg
    apply (r b m).vanish_iff_l2.mpr
    intro a
    exact (s.bleach h.bal r (n (a - s.levelRate b)) b m).mono (add_sub_cancel ..).le

  -- Include trim.
  intro y
  have e : K.Negl (mix s.exit (cols spill i f) q.data b m y - d₂ b m y) := by
    simp only [d₂, mix_data]
    simp only [mix_apply]
    simp only [mix_heap, ← Finset.sum_sub_distrib, ← sub_smul]
    refine Scale.Negl.dhsum (heap_card s.exit_good') fun j hj => ?_
    have hj := heap_mem_ev hj
    obtain ⟨g, hg⟩ := Ev.exists_const j.2
    evrw [hg]
    have l : K.Negl (cols spill i f j.1 g - line j.1 g) := fun a =>
      (h.trim_one hi f spill j.1 a).mono_left
        (Ev.all (PiLp.norm_apply_le (cols spill i f j.1 - line j.1) g))
    obtain ⟨c, hc⟩ := (h.right.ready hj g b m).reg.val y
    exact fun a => ((l (a - c)).smul hc).mono (sub_add_cancel ..).le
  exact fun a => (n y a).sub_tri (e a).sub_flip

set_option backward.isDefEq.respectTransparency.types false in
lemma trace_bridge (hi : Ev (i ∈ s.bin.tiles)) (f : Fiber k) (b : k.Pair) (m : Slot k b) :
    K.VanishT (s.full (p.data i f) b m - s.recompose q cols i f b m) := by
  intro y
  change K.Negl ((s.full (p.data i f) b m -
    (∑ spill, mix s.exit (cols spill i f) q.data) b m) y)
  simp only [Stage.relay_sum, Fintype.sum_bool, Pi.add_apply, Pi.sub_apply, add_sub_add_comm]
  exact (h.matches_relay hi f true b m y).add (h.matches_relay hi f false b m y)

lemma bridge : s.Bridge p q cols :=
  ⟨h.bound, Ev.all (fun _ _ _ _ _ hj => (clipped hj).1),
   h.col_low, h.pass, h.trace_bridge⟩

end Plan
end Switch

end

-- end internal

public section

open Ep (K)
open Run

/-- The window routing theorem. -/
theorem route : Usually (∀ (R : Region) (k : Shape) (s : Stage R k), s.Route) := /-impl-/ by
  have hf : Usually (10000 * Window.toll < surge) := (Early.const _ _).lt_big
  apply hf.mono
  intro _ ht R k s w hw p q hp hq
  obtain ⟨A, a⟩ := Seal.exists_seal hw s.exit_good' hq
  exact ⟨_, Switch.Plan.bridge ⟨s.funded ht, hw, hp, hq, a⟩⟩

variable [Epoch] {R : Region} {k : Shape}

namespace Stage
variable (s : Stage R k)

theorem entry_good : Leg.Good s s.entry := /-impl-/
  s.entry_good'

theorem exit_good : Leg.Good s s.exit := /-impl-/
  s.exit_good'

theorem sends : Ev (∀ j ∈ s.exit.tiles, s.Sends j (s.exit.spot j)) := /-impl-/
  s.sends'

end Stage

variable {s : Stage R k} {L : ℋ (Leg R)} {i : ℋ R.Tile}

-- `Good` not needed; convenient for field notation

theorem Leg.Good.stable (_h : Leg.Good s L) (i : ℋ R.Tile) :
    PosStable K δ (Leg.Pos L i) := /-impl-/
  Leg.stable i

theorem Leg.Good.near_of_pos (h : Leg.Good s L) (hi : Ev (i ∈ L.tiles)) {y : ℋ (X 3)}
    (hp : Leg.Pos L i y) (hy : Ev (y ∈ Torus.cube 3)) :
    K.Bd (-0.35*δ) (y - X.tail (L.spot i).x) := /-impl-/
  h.near_of_pos' hi hp hy

theorem Port.Lit.pos {w : ℋ (ColorMap k)} {p : ℋ (Port R k)}
    (h : Port.Lit s w L p) (hi : Ev (i ∈ L.tiles))
    (f : Fiber k) (b : k.Pair) (j : Slot k b) :
    s.scene.Loc (Leg.Pos L i) (p.data i f b j) := /-impl-/
  h.pos' hi f b j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
