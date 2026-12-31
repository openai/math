module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp.DampSign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPDOAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWavePath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Passing gates

This file finishes the renewal results in the interfaces
`Wave` and `Glyph`; see He in the manuscript.
We enter with

* the geometric and operator-level renewal proofs (`Renewal`;
  signed, with abstract inputs `Trip`, `Season`, `Passes`, `Glyph`);
* WP and energy arguments (`Escape`) to establish those inputs.

Here:

* Masks satisfy exactly the input (`Passes`, see `pass_frames`)
  and output (`Glyph`, see `fence_frames`) specifications.
* The simulation dictionary (`Parcel`): physical wave steps are
  signed steps between frames. We derive physical chain estimates.
  Arbitrary matching sign frames work, since changing frames is
  itself an admissible mask.
* `nearAPI`: robustness (He4 method), if one can test finite inputs
  on a single slab and control the change in reference energy
  (the hypothesis `NearWave` in `Glyph`).
* `Ferry.season`: summary of how one-period estimates imply the
  full input specification for the renewal theorem.
* `Solo.transfer`: simulation and transfer for one sign.
* `Kit`: all the propagation requirements for the actual "heavy"
  waves (including axis concentrations and detuning). Via the frame
  reduction (`motor`, `valve`), level-one bootstrap (`wp`), and energy
  squeeze (`screen`). We get complete simulations (`cold`, `warm`).
* Final results: `extraAPI` and `renewalAPI`. All four modes of the
  renewal argument -- wave, micro, single, robust -- are routed
  through the same geometric and renewal kernels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

open Set Filter Micro Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Z" => PS 3
local notation "Mat " I:arg => Matrix I I ℂ

variable {b : Budget}

theorem penLaw [QuantAPI] : PenLaw where
  quant {B I _ _ b k m F} τ h hk := by
    have h : UnitGrade b k m (oriented τ F) := UnitGrade.sdiag fun i => (h i).turn_comp _
    have h := h.of_le hk
    unfold pen
    apply quant_requant h.exterior
    exact h.jet

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.He.Proof.penLaw

theorem glyphAPI [QuantAPI] [PenLaw] : GlyphAPI where
  grade hf := hf.unitGrade
  ink_stamp τ ha hk := by
    unfold stamp
    refine (PenLaw.quant τ (fun i => ?_) hk).lite
    simp only [Complex.coe_smul]
    simpa only [add_zero] using! (ha i).smul (.constant 1)
  ink_band {B I _ _ _} b τ l h := by
    have a : Symb b 1 0 0 (fun z : Z => bandSym l h z.2 • (1 : Mat I)) :=
      (((Damp.symb_hp b l).mul ((SymOn.const 1).sub (Damp.symb_hp b _))).smul
        (SymOn.const _)).cong_order (by simp)
    simp only [Ink, oriented, bandSym_turn, Complex.coe_smul]
    simp only [band]
    refine Quant.bdiag (A := fun _ => diagOp (fun i => bandSym l h (freq i.1)))
      fun _ => ?_
    have t := Quant.freqMul (g := 2) (f := fun ξ => bandSym l h ξ • (1 : Mat I))
      (proxySym_classic a)
    simp only [Damp.mmulOp_scalar] at t
    exact t.lite

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.He.Proof.glyphAPI

/-! ## Masks -/

local notation "Op3 " I:arg => FOp 3 I I
local notation "gain" => (94/100 : ℝ)

variable {B I : Type} {μ j : ℝ}

lemma designs [ParaPDOAPI] (st : Stencil 3) (hμ : 1 < μ) :
    ∀ᶠ len in atTop, Design st len μ :=
  (eventually_gt_atTop 0).and ((st.highSymbol_len hμ).mono fun _ h n x ξ => h n (x, ξ))

/-- Pass respects block-diagonal amplification. -/
lemma pass_diag {H : Hy (Op3 I)} (h : Pass b μ H) :
    Pass b μ (bdiag fun _ : B => H) := by
  rcases h with ⟨st, l, n, h, hk, e⟩ | ⟨h, k, hk, e⟩
  · exact .inl ⟨st, l, n, h, hk, e.mono fun f => congrArg (fun x => bdiag (fun _ => x)) f⟩
  · exact .inr ⟨h, k, hk, e.mono fun f => ⟨f.1, congrArg (fun x => bdiag (fun _ => x)) f.2⟩⟩

lemma pass_block {H : Hy (Oper B I)} (h : Pass b μ H) :
    ∃ A : Hy (Op3 I), Pass b μ A ∧ Ev (bdiag (fun _ => A) = H) := by
  rcases h with ⟨st, l, n, h, hk, e⟩ | ⟨h, k, hk, e⟩
  · exact ⟨_, .hp h hk, e.mono fun f => f.symm⟩
  · exact ⟨_, .fhp h hk (e.mono And.left), e.mono fun f => f.2.symm⟩

lemma fhp_hot {K : ℝ} (hk : 0 < K) (s : ℝ) :
    Bd (vsob (s+1)) (vsob s) (FHP (I := I) K) (K ^ (-1 : ℝ)) := by
  unfold FHP Damp.high
  rw [show componentOp _ = diagOp (fun i : Λ 3 × I => Damp.hp K (freq i.1)) from rfl]
  refine bd_diagOp (by positivity) (fun i => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (hp_bounds ..).1]
  rcases le_total (brk (freq i.1)) K with h|h
  · rw [hp_low _ h, mul_zero]
    exact mul_nonneg (by positivity) ((vsob _).nonneg _)
  · refine (mul_le_of_le_one_right ((vsob s).nonneg _) (hp_bounds ..).2).trans ?_
    have t := Real.rpow_le_rpow_of_nonpos hk h (show (-1 : ℝ) ≤ 0 by rarith)
    apply le_trans _ (mul_le_mul_of_nonneg_right t ((vsob _).nonneg _))
    exact le_of_eq (by
      simpa only [add_left_comm (-1:ℝ) s, neg_add_cancel, add_zero] using!
        Real.rpow_add (brk_pos (freq i.1)) (-1) (s+1))

lemma pass_high [ParaAPI] {H : Hy (Op3 I)} (h : Pass b μ H) :
    ∃ K : Hy ℝ, Headroom (.core b) K ∧ Hot b H K := by
  rcases h with ⟨st, l, n, h, hk, e⟩ | ⟨h, k, hk, e⟩
  · have p : Ev (0 < dyad n) := .of_forall (dyad_pos _)
    refine ⟨_, core_room p hk, fun s => ?_⟩
    obtain ⟨C, -, t⟩ := st.bd_sub_avgSmooth (show s ≤ s + 1 by rarith)
    rw [show s - (s+1) = -1 by rarith] at t
    refine (RBd.congr ?_ (e.mono Eq.symm))
    exact ⟨_, .of_forall (t _ _ h.1), (by ugrow [hk, p])⟩
  · have p := e.mono And.left
    exact ⟨_, core_room p hk, fun s =>
      (RBd.congr ⟨_, p.mono (fun t => fhp_hot t s), (by ugrow [hk, p])⟩
        (e.mono fun q => q.2.symm))⟩

/-- Turning to canonical coordinates. -/
def leaf (τ : B → Bool) (a : Z → ℂ) (i : B) (z : Z) : ℂ :=
  a (turn (τ i) z)

section
variable [Fintype I] [DecidableEq I]

lemma leaf_ink [Fintype B] {a : Hy (Z → ℂ)} {A : Hy (Oper B I)}
    (ha : Quant b 0 gain (sdiag fun _ z => a z • 1) A) (τ : B → Bool) :
    Ink b τ 0 gain (leaf τ a) A := by
  simpa only [Ink, oriented, leaf, turn_turn]

variable [QuantAPI] {χ : V 3 → ℝ} {S : Set Sky}

lemma pass_quant [ParaPDOAPI] {H : Hy (Op3 I)} (h : Pass b μ H) :
    ∃ a : Hy (Z → ℂ), Quant b 0 gain (fun z => a z • 1) H ∧
      Ev (∀ z, ‖a z‖ ≤ μ) := by
  rcases h with ⟨st, l, n, h, hk, e⟩ | ⟨h, k, hk, e⟩
  · refine ⟨st.highSymbol n l, ?_, .of_forall (fun z => h.2 n z.1 z.2)⟩
    have q := quant_qt
      (((st.highSymbol_symb n l b).smul (SymOn.const (1 : Mat I))).cong_order (zero_add _)) 0
    simp only [st.highSymbol_exact_mat] at q
    exact (q.lite.gain _).congrOp (e.mono Eq.symm)
  · refine ⟨(fun z => Damp.hp k z.2), ?_, .of_forall ?_⟩
    · simp only [Complex.coe_smul]
      exact (Damp.quant_FHP b k _).lite.congrOp (e.mono fun g => g.2.symm)
    · intro i z
      rw [Complex.norm_real, Real.norm_of_nonneg (hp_bounds ..).1]
      exact (hp_bounds ..).2.trans h

lemma fence_quant (h : Fence S χ) (b : Budget) :
    Quant b 0 gain (fun z => (χ z.1 : ℂ) • (1 : Mat I)) (wall χ) := by
  simp only [Complex.coe_smul]
  exact (Damp.quant_space h.smooth h.per b _).lite

section
variable [Fintype B]

omit [QuantAPI] in
lemma fence_glyph {A : Hy (Oper B I)} (h : Fence S χ)
    (ha : Quant b 0 gain (sdiag fun _ z => (χ z.1 : ℂ) • 1) A) (τ : B → Bool) :
    Glyph b τ S A := by
  refine ⟨_, leaf_ink (a := fun z => χ z.1) ha τ, fun i z hz => ?_⟩
  change Ev (‖(χ z.1 : ℂ)‖ ≤ 1 ∧ ((χ z.1 : ℂ) ≠ 0 → sky z ∈ S))
  filter_upwards [nz_high hz] with n hn
  rw [Complex.norm_real, Real.norm_of_nonneg (h.nonneg _), Complex.ofReal_ne_zero]
  exact ⟨h.le _, h.mem hn⟩

lemma fence_wall (h : Fence S χ) (b : Budget) (τ : B → Bool) :
    Glyph (I := I) b τ S (wall χ) :=
  fence_glyph h (Quant.bdiag (A := fun _ => wall χ) fun _ => fence_quant h b) τ

lemma passes [ParaPDOAPI] [ParaAPI] {H : Hy (Oper B I)} (h : Pass b μ H) (τ : B → Bool) :
    Passes b τ μ H := by
  obtain ⟨A, hA, e⟩ := pass_block h
  obtain ⟨a, q, t⟩ := pass_quant hA
  have i := leaf_ink ((Quant.bdiag (A := fun _ => A) fun _ => q).congrOp e) τ
  exact ⟨⟨_, i, fun _ _ _ => t.mono fun g => g _⟩, pass_high h⟩

end

variable [SignFrameAPI]
variable {u u' : Hy (WC 3 I)} {F F' : Hy (SignFrame 3 I)}

lemma fence_frames (h : Fence S χ)
    (hF : GoodFrame b j u F) (hF' : GoodFrame b j u' F') (he : Ev (u.a = u'.a)) :
    Glyph b id S (F'.D ∘ₗ wall χ ∘ₗ F.E) :=
  fence_glyph h (hF.mask hF' he (fence_quant h b)) _

lemma fence_mic (h : Fence S χ) (hF : GoodFrame b j u F) :
    MicMask b j u S (wall χ) :=
  ⟨_, hF, fence_frames h hF hF (.of_forall rfl)⟩

end

section
variable {X Y Z' W : Type} {A : Hy (Op X Y)} {U : Hy (Op Y Z')} {C : Hy (Op Z' W)}
    {x : Wt X} {y : Wt Y} {z : Wt Z'} {w : Wt W} {c : Hy ℝ}

lemma joint (hc : OBd b z w C 1) (hu : OBd b y z U c) (ha : OBd b x y A 1) :
    OBd b x w (C ∘ₗ U ∘ₗ A) c := by
  simpa only [one_mul, mul_one] using hc.comp (hu.comp ha)

end

lemma Hot.wave {A : Hy (Op3 I)} {k : Hy ℝ} (ha : Hot b A k) (s : ℝ) :
    OBd b (waveWt (s+1)) (waveWt s) (bdiag fun _ => A) (k ^ (-97/100 : ℝ)) := by
  have ht := ha (s-1)
  rw [show s-1+1 = s+1-1 by rarith] at ht
  have g := (joint (.of_ball (.of_forall (bd_wave_binj_false _))) (ha s)
    (.of_ball (.of_forall (bd_wave_bpr_false _)))).add
    (joint (.of_ball (.of_forall (bd_wave_binj_true _))) ht
      (.of_ball (.of_forall (bd_wave_bpr_true _))))
  exact g.congr (.of_forall (LinearMap.ext fun x => joinWave_bpr (bdiag (fun _ => A) x)))

local notation "WeOp " I:arg => Oper Bool I
local notation "WeSeq " I:arg => Signed Bool I

/-- The key HP-mask estimate. Use the physical high-pass bound with
adjacent Sobolev levels and frame bounds to infer an analogous
estimate on signed arrays. For the symbol bound on its amplitude,
use the conjugation formula for scalar masks. -/
lemma pass_frames [Fintype I] [DecidableEq I] [QuantAPI] [SignFrameAPI]
    [ParaPDOAPI] [ParaAPI] {H : Hy (WeOp I)}
    {u : Hy (WC 3 I)} {F : Hy (SignFrame 3 I)} (h : Pass b μ H) (hF : GoodFrame b j u F) :
    Passes b id μ (F.D ∘ₗ H ∘ₗ F.E) := by
  obtain ⟨A, hA, e⟩ := pass_block h
  obtain ⟨a, q, t⟩ := pass_quant hA
  have i := leaf_ink (hF.mask hF (.of_forall rfl) q) id
  obtain ⟨_, hr, g⟩ := pass_high hA
  refine ⟨⟨_, i.congrOp ?_, fun _ _ _ => t.mono fun g => g _⟩, _, hr, fun s => ?_⟩
  · exact e.mono fun t => congrArg (fun a => F.D ∘ₗ a ∘ₗ F.E) t
  · have t := (g.wave (s+j)).congr e
    rw [add_right_comm] at t
    exact joint (hF.bdD s) t (hF.bdE _)

/-! ## Waves as signed simulations -/

local notation "Frame " I:arg => SignFrame 3 I
local notation "Shape " X:arg => (ℝ → Z → X)
local notation "Fields " ι:arg => (ℝ → WC 3 ι)

/-- Frames and a signed operator. -/
structure Parcel (I : Type) where
  src : Frame I
  dst : Frame I
  U : WeOp I

def panel (G : Frame I) (A : WeOp I) (F : Frame I) :=
  G.D ∘ₗ A ∘ₗ F.E

namespace Parcel

variable (R : Parcel I)

def key (H : WeOp I) := panel R.src H R.src

def gate (G : Frame I) (M : WeOp I) := panel G M R.dst

def word (G : Frame I) (M H : WeOp I) :=
  step R.U (R.key H) (R.gate G M)

end Parcel

/-- A signed simulation of the physical operator A, at level j
and in valid frames. It will let us prove bounds for A (including
chains or powers interleaved with masks) by working with U. -/
structure ParcelOK [Fintype I] [DecidableEq I]
    (b : Budget) (P j : ℝ) (v : Hy (Fields I))
    (A : Hy (WeOp I)) (R : Hy (Parcel I)) : Prop where
  src : GoodFrame b j (v 0) R.src
  dst : GoodFrame b j (v P) R.dst
  sim : Sim 1 R.src.E R.dst.E R.U A

lemma panel_sim {F G : Hy (Frame I)} {A : Hy (WeOp I)}
    (h : OrdOp b 0 (panel G A F)) :
    Sim 1 F.E G.E (panel G A F) A :=
  Sim.mk (level_zero h).maps (fun _ _ => .of_forall (G.E_D _))

variable [Fintype I] [DecidableEq I]
variable {T : Set ℝ} {P : ℝ} {p : Shape ℝ} {l : Shape (Mat I)}
variable {ε r : ℝ} {S : Set Sky}

section
variable {u : Hy (WC 3 I)} {F : Hy (Frame I)} [SignFrameAPI]

lemma baseD (h : GoodFrame b j u F) :
    OBd b (waveWt j) 1 F.D 1 := by
  simpa only [zero_add, vsob_zero] using h.bdD 0

lemma baseE (h : GoodFrame b j u F) :
    OBd b 1 (waveWt j) F.E 1 := by
  simpa only [zero_add, vsob_zero] using h.bdE 0

end

namespace ParcelOK
variable {v : Hy (Fields I)} {A : Hy (WeOp I)} {R : Hy (Parcel I)}
variable {G : Hy (Frame I)} {M H : Hy (WeOp I)}
variable (h : ParcelOK b P j v A R)
include h

variable [QuantAPI]

lemma word_sim (hi : Passes b id μ (R.key H)) (ho : Glyph b id S (R.gate G M)) :
    Sim 1 R.src.E G.E (R.word G M H) (step A H M) :=
  (panel_sim ho.ord).comp (h.sim.comp (panel_sim hi.entry.ord))

lemma gate (hm : MicMask b j (v 0) S M) (he : Ev (Match P v v)) :
    Glyph b id S (R.gate R.src M) :=
  hm.transfer h.dst he h.src (.of_forall rfl)

variable [SignFrameAPI] [ParaAPI] [ParaPDOAPI]

lemma key (hi : Pass b μ H) :
    Passes b id μ (R.key H) :=
  pass_frames hi h.src

/-- Transfer a power estimate for masked iterations from the
simulation to physical variables. Shift s on output. -/
lemma growth (hi : Pass b μ H)
    (hm : MicMask b j (v 0) S M) (he : Ev (Match P v v))
    {s : ℝ}
    (hg : ∀ H' M' : Hy (WeOp I), Passes b id μ H' → Glyph b id S M' →
      Growth b P r 1 (vsob s) (step R.U H' M')) :
    Growth b P r (waveWt j) (waveWt (j+s)) (step A H M) := by
  rw [add_comm]
  exact (h.word_sim (h.key hi) (h.gate hm he)).growth (.of_forall R.src.E_D)
    (baseD h.src) (h.src.bdE s) (hg _ _ (h.key hi) (h.gate hm he))

end ParcelOK

section
open scoped FilterAll
variable [QuantAPI] [SignFrameAPI] [ParaAPI] [ParaPDOAPI] [GlyphAPI] [PenLaw]

lemma ParcelOK.cold {v : Hy (Fields I)} {A H M : Hy (WeOp I)} {R : Hy (Parcel I)}
    (h : ParcelOK b P j v A R) (hu : Trip P p l (.core b) id R.U)
    (hp : Play T P p l) (hs : IsClosed S) (hc : Frost P p l S (r-ε))
    (hi : Pass b (factor P ε) H) (hm : MicMask b j (v 0) S M) (he : Ev (Match P v v)) :
    Growth b P r (waveWt j) (waveWt j) (step A H M) := by
  apply (add_zero j) ▸ h.growth (s := 0) hi hm he
  intro _ _ hi ho
  obtain ⟨_, hr, hf⟩ := hi.high
  rw [vsob_zero]
  exact hc.cold hp hs hu hi.entry ho hr hf.front

variable {m : Mode} {n : Hy ℕ} {H : Hy (WeOp I)}
    {v : Hy (ℕ → Fields I)} {A : Hy (ℕ → WeOp I)} {χ : V 3 → ℝ}

/-- Transfer a chain estimate from the cold regime for simulations:
one signed trip per period. The estimate is in the right budget,
since we only use crude frame bounds at the two endpoints. -/
lemma parcel_chain (hp : Play T P p l) (hs : IsClosed S) (hc : Frost P p l S (r-ε))
    (hi : Pass m.b (factor P ε) H) (hf : Fence S χ) (he : Ev (Matches P n v))
    (ht : 1 ≲[m.b] m.tol)
    (run : Ev (0 < n) → ∃ R : Hy (ℕ → Parcel I), ∀ i : Hy ℕ, Ev (i < n) →
      ParcelOK m.b P j (v i) (A i) (R i) ∧ Trip P p l m id (R i).U) :
    OBd m.b (waveWt j) (waveWt j) (chain (fun i => step (A i) H (wall χ)) 0 n)
      (Real.exp (r * (n * P))) := by
  have t : Ev (0 < n) ∨ Ev (n = 0) := ev_or.mp (.of_forall (by intro; omega))
  rcases t with hn|hn
  case inr =>
    refine .of_ball ?_
    filter_upwards [hn] with _ hn
    rw [hn, chain_self, Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero]
    exact Bd.id
  obtain ⟨R, run⟩ := run hn
  -- Last seam uses the frame decoding from the final period.
  let F : Hy (ℕ → Frame I) := fun i => if i < n then (R i).src else (R (n-1)).dst
  let W : Hy (ℕ → WeOp I) := fun i => (R i).word (F (i+1)) (wall χ) H
  have seam (i : Hy ℕ) (h : Ev (i < n)) : Ev (F i = (R i).src) :=
    h.mono fun hi => ite_eq_left hi
  have key (i : Hy ℕ) (h : Ev (i < n)) := (run i h).1.key hi
  have gate (i : Hy ℕ) (h : Ev (i < n)) :
      Glyph m.b id S ((R i).gate (F (i+1)) (wall χ)) := by
    have d := (run i h).1.dst
    by_cases e : Ev (i + 1 < n)
    · refine (fence_frames hf d (run _ e).1.src (filter_all _ => (¡he) i ¡e)).congr ?_
      exact (seam _ e).mono fun he => congrArg (fun g => (R i).gate g _) he.symm
    · refine (fence_frames hf d d (.of_forall rfl)).congr ?_
      filter_upwards [h, ev_not.mpr e] with _ h e
      simp only [F, ite_eq_right e, show n - 1 = i by omega]
      rfl
  have sim : Sim 1 (F 0).E (F n).E (chain W 0 n)
      (chain (fun i => step (A i) H (wall χ)) 0 n) := by
    refine Sim.chained (E := fun i => (F i).E) fun i h => ?_
    have t := (run i h).1.word_sim (key i h) (gate i h)
    unfold Sim at *
    filter_upwards [t, seam i h] with _ t e
    rw [e]
    exact t
  have d := (baseD (run _ hn).1.src).congr
    ((seam _ hn).mono fun he => congrArg SignFrame.D he.symm)
  have f : Ev (n-1 < n) := hn.mono (by intros; omega)
  have u : Ev (F n = (R (n-1)).dst) := .of_forall (ite_eq_right (lt_irrefl n))
  simp only [exp_eq]
  apply sim.cost (.of_forall (F 0).E_D) d
    ((baseE (run _ f).1.dst).congr (u.mono fun e => congrArg SignFrame.E e.symm))
  refine hc.cards (m := m) (τ := id) hp hs (fun i h =>
    (run i h).2.card hp (factor_pos ..) (key i h).entry (gate i h)) fun i h => ?_
  obtain ⟨_, hr, t⟩ := (key i h).high
  exact ⟨_, ⟨hr.pos, hr.high, hr.margin.trans ht⟩,
    t.front.post (run i h).2 (gate i h)⟩

end

/-! ## Rough propagation via transport tests -/

section

variable {w : Fields I} {A : Hy (WeOp I)} {x : Hy (WeSeq I)}
variable {u : Hy (WC 3 I)} {F G : Hy (Frame I)}

omit [Fintype I] [DecidableEq I] in
lemma bare_proj (hx : Bare x) (i : Hy (Finset (Λ 3 × Bool × I))) :
    Bare (projOp i x) :=
  ⟨hx.bound.proj _, hx.tiny.proj _⟩

lemma near_bare (h : NearWave P w A) (hx : Bare x) :
    Bare (A x) := by
  refine ⟨h.bd.ap_one hx.bound, ?_⟩
  obtain ⟨ε, hε, hp⟩ := Budget.base.exists_eps
  have e : Ev (∃ i : Finset (Λ 3 × Bool × I),
      Ball (waveWt 1) (A (projOp i x) - A x) ε) := by
    filter_upwards [hx.bound.fits, h.bd.maps, hp] with _ hx m hp
    exact ((hx.tendsto_proj.map m) ε hp).exists
  obtain ⟨i, e⟩ := ev_exists.mp e
  obtain ⟨_, _, -, -, t⟩ := h.test
  have small : RBall Budget.base.Little (waveWt 0) (A (projOp i x) - A x) 1 :=
    ⟨_, e.mono (fun g => g.wmono (waveWt_mono zero_le_one)), by ugrow [hε]⟩
  have b := (t _ (.of_forall (FinSupp.proj_finset ..)) (bare_proj hx i)).1
  simpa using b.tiny.sub small

variable [QuantAPI] [SignFrameAPI]

lemma encode_bare (h : GoodFrame .base 1 u F) (hx : Bare x) :
    Neutral .rough (F.D x) := by
  have d := h.bdD (-1)
  rw [neg_add_cancel] at d
  have g := (baseD h).ap_one hx.bound
  refine ⟨g.fits, ?_, fun _ => g⟩
  have wk : WeakSeq .base 0 (F.D x) :=
    QuantTestAPI.weakSeq_of_lower (by simpa only [vsob_zero]) (r := -1)
      (by simpa only [one_mul] using d.ap_right hx.tiny)
  exact wk.tiny (by rarith)

lemma decode_bare (h : GoodFrame .base 1 u F) (hx : Neutral .rough x) :
    Bare (F.E x) := by
  have d := h.bdE (-1)
  rw [neg_add_cancel] at d
  refine ⟨(baseE h).ap_one (hx.bound trivial), ?_⟩
  have wk : WeakSeq .base 0 x :=
    QuantTestAPI.weakSeq_of_lower
      (by rw [vsob_zero]; exact hx.bound trivial) hx.thin
  simpa only [one_mul] using d.ap_right (wk.tiny (by rarith))

lemma bare_seam (h : GoodFrame .base 1 u F) (g : GoodFrame .base 1 u G)
    (hx : Bare x) {J : Z → Mat I} (hj : Probe .base id (fun _ => J) (meter J)) :
    Leak .base (reading J (G.D x)) (reading J (F.D x)) := by
  have t := encode_bare h hx
  simpa only [LinearMap.comp_apply, SignFrame.E_D] using!
    hj.mask_le hj (ink_seam h g (.of_forall rfl)) t.fits t.thin
      (fun _ _ _ => .of_forall (by simp))

/-- The `NearWave` energy test extends to all bare (bounded,
weak-null) inputs and all choices of good frames. -/
lemma near_leak (h : NearWave P w A)
    (f : GoodFrame .base 1 (w 0) F) (g : GoodFrame .base 1 (w P) G)
    (hx : Bare x) {J : Shape (Mat I)} (hj : Transported P w J)
    (j₀ : Probe .base id (fun _ => J 0) (meter (J 0)))
    (j₁ : Probe .base id (fun _ => J P) (meter (J P))) :
    Leak .base (reading (J P) (G.D (A x))) (reading (J 0) (F.D x)) := by
  refine Leak.dense (ι := Finset (Λ 3 × Bool × I)) atTop
    (fun i => reading (J P) (G.D (A (projOp i x))))
    (fun i => reading (J 0) (F.D (projOp i x))) ?_ ?_
  · filter_upwards [hx.bound.fits, h.bd.maps, (baseD f).maps, (baseD g).maps,
      j₀.bd.maps, j₁.bd.maps] with _ x a f g k l
    exact ⟨tendsto_inspect l ((g.comp a).ap x) (x.tendsto_proj.map (g.comp a)),
      tendsto_inspect k (f.ap x) (x.tendsto_proj.map f)⟩
  obtain ⟨_, _, d, e, t⟩ := h.test
  intro i
  have y := bare_proj hx i
  obtain ⟨z, s⟩ := t _ (.of_forall (FinSupp.proj_finset ..)) y
  refine (bare_seam e g z j₁).trans
    ((Leak.of_sub ?_).trans (bare_seam f d y j₀))
  exact Budget.strict_base.mpr (s J hj)

end

section
variable {w : Fields I} {M : Z → Mat I} {f : Z → ℝ}

lemma paint_eq (p : Shape ℝ) (l : Shape (Mat I)) (P s : ℝ) (z : Z) :
    rayCong p l P (paint f M) s z =
      f (ray p s z P) • rayCong p l P M s z := by
  simp only [rayCong, paint, mul_smul_comm, smul_mul_assoc]

lemma transported_paint (hp : Play T P (ham w) (rate w 1))
    (ha : Target M) (hf : Tag f) :
    Transported P w (rayCong (ham w) (rate w 1) P (paint f M)) where
  path := ⟨_, hp.sub, hp.ham.isOpen, hp.ham.path_cong hp.path hp.stop (ha.paint hf)⟩
  herm h _ hz := by
    rw [paint_eq, Matrix.conjTranspose_smul, (hp.bright ha (hp.sub h) hz).herm, star_trivial]
  zero h _ hz := hp.ham.cong_eqn hp.path hp.stop (ha.paint hf) (hp.sub h) hz

lemma squeeze_paint (hp : Play T P p l) (ha : Target M) (hf : Tag f)
    {t : ℝ} (ht : 1 < t) :
    let J := rayCong p l P (paint f M)
    Squeeze P p l M f t (J 0) (J P) := by
  dsimp only
  rw [rayCong_self]
  constructor
  · intro z hz v
    rw [paint_eq, initial, bill, quad_smul, quad_smul, quad_smul, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ((hp.bright ha hp.start hz).nonneg _) ht.le)
      (hf.nonneg (hp.nz hz))
  · intro z hz v
    rw [paint, quad_smul]
    exact mul_nonneg (hf.nonneg hz) ((ha.bright hz).nonneg _)
  · intro z hz e v
    rw [paint, e, one_smul]

variable [QuantAPI] [GlyphAPI] [PenLaw] [SignFrameAPI]

/-- A near-wave period is automatically an admissible trip (rough
mode: we only need it to carry energy for bare states). Here the
squeezed test can simply be the exactly transported one. -/
lemma near_panel {A : Hy (WeOp I)} {F G : Hy (Frame I)}
    (hp : Play T P (ham w) (rate w 1)) (h : NearWave P w A)
    (f : GoodFrame .base 1 (w 0) F) (g : GoodFrame .base 1 (w P) G) :
    Trip P (ham w) (rate w 1) .rough id (panel G A F) := by
  refine ⟨joint (baseD g) h.bd (baseE f),
    fun hx => (encode_bare g (near_bare h (decode_bare f hx)) :), ?_⟩
  intro _ ha _ ht _ hd
  have hj := transported_paint hp ha ht
  have q := hp.ham.path_cong hp.path hp.stop (ha.paint ht)
  have j₀ := read_fixed .base id (q.slice hp.start)
  have j₁ := read_fixed .base id (q.slice hp.stop)
  refine ⟨_, _, .of_forall (squeeze_paint hp ha ht hd), j₀, j₁, fun x hx => ?_⟩
  simpa only [SignFrame.D_E] using! near_leak h f g (decode_bare f hx) hj j₀ j₁

end

lemma fence_grow {S' : Set Sky} {χ : V 3 → ℝ} (h : Fence S χ) (hs : S ⊆ S') :
    Fence S' χ :=
  { h with mem := fun hz e => hs (h.mem hz e) }

theorem nearAPI [QuantAPI] [SignStaticAPI] [ParaAPI] [ParaPDOAPI] [GlyphAPI] [PenLaw] :
    NearAPI where
  cold_chain {I _ _ P _ _ w _} hP hw hs hc := by
    obtain ⟨T, a⟩ := area hP hw
    have hp := a.play 1
    obtain ⟨_, hv, he, hc⟩ := hp.frost hc
    refine ⟨_, isOpen_interior, he, ?_⟩
    intro n U _ _ h hf hi
    refine parcel_chain (m := .rough) (v := fun _ => w) hp hv.isClosed hc hi
      (fence_grow hf interior_subset) (.of_forall (fun _ _ => hs)) (.refl _) (fun hn => ?_)
    obtain ⟨F, G, f, g, -⟩ := (h 0 hn).test
    refine ⟨fun i => ⟨F, G, panel G (U i) F⟩, fun i hi => ?_⟩
    have t := near_panel hp (h _ hi) f g
    exact ⟨⟨f, g, Sim.mk t.bd.maps (fun _ _ => .of_forall (G.E_D _))⟩, t⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.He.Proof.nearAPI

/-! ## The propagation input to renewal -/

section
variable [Fintype B] {τ : B → Bool}
variable {q : Hy (Shape ℝ)} {a : Hy (Shape (Mat I))} {G : Hy (ℝ → Oper B I)}
variable [QuantAPI] [EgAPI] [PenLaw]

lemma Ferry.season (hf : Ferry b P (-2) G)
    (h : Motor b P τ q a G) (hc : Ev (EntryContinuousOn (Icc 0 P) G))
    (hq : Tracks P q)
    (hs : ∀ s : ℝ, Screen b P p (tilt p l s) q (tilt q a s) 0)
    {l' : Shape (Mat I)} {D d : Hy ℝ}
    (hd : Ev (D ≠ 0) → Ev (1 ≤ d) → Screen b P p l' q a (d ^ (4/5 : ℝ))) :
    Season P p l l' D d q b τ (boat (-2) G P) where
  two := hf.two le_rfl
  core _ hb := (hf.mono hb).trip (h.mono hb) (by norm_num)
    (by simpa only [tilt_zero] using! (hs 0).mono hb) Pays.zero
  plus s hs' := hf.trip_shift h (by rarith [hs'.1]) (hs s) Pays.zero
  push _ hb _ hv := (hf.mono hb).push (h.mono hb) hc (by norm_num) hq hv
  full _ hb hn he := (hf.mono hb).trip (h.mono hb) (by norm_num)
    ((hd hn he).mono hb) (.full _ he)

end

omit [DecidableEq I] in
lemma high_play (hP : 1 ≤ P) (hT : Icc 0 P ⊆ T)
    (hp : Hamilton T 100000 p) (hl : HPath T 100000 0 l) :
    Play T P p l :=
  ⟨hP, hT, hp.of_le (by decide) (by decide), hl.of_le (by decide)⟩

omit [Fintype I] [DecidableEq I] in
lemma growth_weaken {w u v : Wt I} {A : Hy (Op I I)}
    (hg : Growth b P r w u A) (hv : v ≤ u) :
    Growth b P r w v A :=
  let ⟨_, c, g⟩ := hg
  ⟨_, c, g.mono fun h n => (h n).wmono le_rfl hv⟩

/-! ## Single-sign renewal -/

namespace Solo

/-- Shift by j and amplify over the singleton index. -/
def up (j : ℝ) : FOp 3 I (Unit × I) :=
  binj () ∘ₗ rung j

def down (j : ℝ) : FOp 3 (Unit × I) I :=
  rung (-j) ∘ₗ bpr ()

def raiseOne (j : ℝ) (A : Op3 I) : Oper Unit I :=
  liftSob j (bdiag fun _ => A)

section
omit [Fintype I] [DecidableEq I]

lemma du (j : ℝ) (x : FSeq 3 I) : down j (up j x) = x := by
  simp only [down, up, LinearMap.comp_apply, bpr_binj_self, neg_rung]

lemma ud (j : ℝ) (x : Signed Unit I) : up j (down j x) = x :=
  bpr_ext fun () => by
    simp only [down, up, LinearMap.comp_apply, bpr_binj_self, rung_neg]

lemma raise_eq (j : ℝ) (A : Op3 I) :
    raiseOne j A = up j ∘ₗ A ∘ₗ down j :=
  LinearMap.ext fun x => bpr_ext fun () =>
    (bpr_binj_self () (rung j (A (down j x)))).symm

lemma raise_sim (j : ℝ) {A : Hy (Op3 I)}
    (h : OrdOp b 0 (raiseOne j A)) :
    Sim 1 (down j) (down j) (raiseOne j A) A :=
  Sim.mk (level_zero h).maps (fun _ _ => .of_forall (by intro; rw [raise_eq]; exact du ..))

lemma up_bd (j s : ℝ) :
    OBd b (vsob (s+j)) (vsob s) (up (I := I) j) 1 :=
  join (.of_ball (.of_forall (bd_binj (sob s) ()))) (rung_up ..)

lemma down_bd (j s : ℝ) :
    OBd b (vsob s) (vsob (s+j)) (down (I := I) j) 1 :=
  join (rung_down ..) (.of_ball (.of_forall (bd_bpr (sob s) ())))

end

variable [QuantAPI] [PenLaw] [EgAPI] [ParaAPI] [ParaPDOAPI]

/-- One-sign transfer. Reindex as a unit outer block; after shifting
by j the operator is already in signed form (constant frame between
these two spaces). Here the propagation argument uses unperturbed
transport on every shifted level. -/
lemma transfer (hp : Play T P p l)
    {σ : Bool} {G : Hy (ℝ → Op3 I)} (h : OneSign P p l σ j G)
    {H : Hy (Op3 I)} (hi : Pass .base μ H)
    {χ : V 3 → ℝ} (hm : Fence S χ) (s : ℝ)
    (hg : ∀ {U H' M : Hy (Oper Unit I)},
      Season P p l l 0 1 p .base (fun _ => σ) U →
      Passes .base (fun _ => σ) μ H' → Glyph .base (fun _ => σ) S M →
      Growth .base P r 1 (vsob s) (step U H' M)) :
    Growth .base P r (vsob j) (vsob (j+s)) (wall χ ∘ₗ signPeriod P j G ∘ₗ H) := by
  let N : Hy (ℝ → Oper Unit I) := fun t => raiseOne j (G t)
  have n : Motor .base P (fun _ => σ) p l N :=
    fun t ht => MultiGen.diag (H := fun _ => liftSob j (G t)) (fun _ => h.symbol ht)
  have v : Valve .base P (fun s => vsob (s+j)) vsob G N
      (fun _ => up j) 0 (fun _ => down j) :=
    { frame := .of_forall ⟨.const _, .const _, fun _ _ => du j, fun _ _ => ud j⟩
      left := .of_forall (fun _ => du _)
      gen := .of_forall (by intro; funext; simp [N, raise_eq, inFrame, frameGen]; rfl)
      um := fun _ _ e => vsob_mono (by rarith [e])
      vm := vsob_mono
      d := fun _ => up_bd _
      dd := fun _ _ => .zero
      e := fun _ => down_bd _
      speed := fun s => n.ord.maps .. }
  have f : Ferry .base P (-2) N :=
    ⟨hp.pos.le, fun t _ => (v.wp t).mp (h.wp _)⟩
  have e := v.sim f (by norm_num)
  rw [zero_add] at e
  have m : Glyph .base (fun _ => σ) S (raiseOne j (wall (I := I) χ)) :=
    (fence_wall hm _ _).liftSob j
  have i : Passes .base (fun _ => σ) μ (raiseOne j H) := by
    obtain ⟨a, _, hr, g⟩ := passes (pass_diag (B := Unit) hi) (fun _ => σ)
    exact ⟨a.lift j, _, hr, g.lift j⟩
  have grow := hg (f.season n (v.cont h.cont) (.of_forall ⟨_, hp.route⟩)
    (fun t => (hp.tilt t).screen_exact _) (fun he => (ev_not.mp he (.of_forall rfl)).elim)) i m
  have u := up_bd (I := I) (b := .base) j 0
  rw [zero_add, vsob_zero] at u
  rw [add_comm]
  exact ((raise_sim j m.ord).comp (e.comp (raise_sim j i.entry.ord))).growth
    (.of_forall (du j)) u (down_bd ..) grow

end Solo

/-! ## Heavy waves -/

/-- Full data for the heavy-wave propagation estimates, including
frame regularity inputs and (for large budgets) level-one WP. -/
structure Kit (b : Budget) (T : Set ℝ) (P : ℝ)
    (w : Fields I) (v : Hy (Fields I)) (d : Damp) (k : Hy ℝ)
    (c : Hy (WaveChoice 3)) : Prop extends Prepared b P w v d k c where
  ref : Area T P w
  law : Law P w d k

variable {w : Fields I} {v : Hy (Fields I)} {d : Damp} {k : Hy ℝ} {c : Hy (WaveChoice 3)}

/- Hamiltonian regularity for the actual wave. -/

omit [DecidableEq I] in
lemma wave_tracks (hp : 1 ≤ P) (hv : Ev (Regular P v)) :
    Tracks P (ham v) :=
  hv.mono fun reg =>
    (area hp reg).imp fun _ hw =>
      ⟨hp, hw.sub, hw.hamilton.of_le (by decide) (by decide)⟩

section
variable [SignChoice]
variable (d : Damp) (k : ℝ) (c : WaveChoice 3) (v : Fields I)

def boxFrame (j t : ℝ) : Frame I :=
  jetBoostFrame 3 j (timeJet v t) (timeJet (d.m0 k) t) (timeJet (d.m1 k) t)

def spin (j t : ℝ) : WeOp I :=
  (boxFrame d k v j t).signed (generator c d k v t)

/-- Package to send the wave through renewal. Diagonalize at level j
and base the signed propagator at (relative) level R; it then works
on all higher levels as well. -/
def ferryBox (P R j : ℝ) : Parcel I where
  src := boxFrame d k v j 0
  dst := boxFrame d k v j P
  U := boat R (spin d k c v j) P

end

namespace Kit

variable (h : Kit b T P w v d k c)
include h

section
omit [DecidableEq I]

lemma pos : 0 < P :=
  zero_lt_one.trans_le h.ref.period

lemma tracks : Tracks P (ham v) :=
  wave_tracks h.ref.period h.medium.reg

lemma escape : ∃ g : Hy (Shape ℝ), Minorant b P w v g :=
  h.medium.drift.elim (fun close => minorant_close close b) id

variable [SignRegionAPI]

lemma jets : WaveJetOn b 3 (Icc 0 P) (timeJet v) := by
  have reg := h.medium.reg
  unfold Regular at reg
  obtain ⟨_, r⟩ := ev_exists.mp reg
  exact h.medium.limited.waveJetOn r.right r.left
    (.of_forall isPreconnected_Icc) _ (by decide)

lemma cont [WaveGenAPI] : Ev (EntryContinuousOn (Icc 0 P) (generator c d k v)) := by
  have reg := h.medium.reg
  unfold Regular at reg
  obtain ⟨_, r⟩ := ev_exists.mp reg
  obtain ⟨_, _, p⟩ := h.medium.limited.pathC1 r.right r.left 50000 (by norm_num) (by decide)
  exact p.mono fun p => (p.waveReg le_rfl).wave_cont ⟨_, h.pos, h.law.1⟩ _ _

end

variable [SignStaticAPI]

lemma screen (j : ℝ) :
    Screen b P (ham w) (rate w j) (ham v) (speed v j d k) 0 :=
  screen_speed h.ref h.medium.reg h.escape j h.law

variable [SignChoice] [SignAPI] {t : Hy ℝ}

lemma regular (j : ℝ) :
    Ev (FrameRegular (Icc 0 P) (boxFrame d k v j)) :=
  h.jets.boost_regular (h.law.1.extra0 h.pos) (h.law.1.extra1 h.pos) j

lemma model (ht : Ev (t ∈ Icc 0 P)) (j : ℝ) :
    BoostModel b 3 j (v t) (Ground.dt v t) (d.m0 k t) (d.m1 k t) (boxFrame d k v j t) :=
  (h.jets.ok ht).boost ((h.law.1.extra0 h.pos).ok ht) ((h.law.1.extra1 h.pos).ok ht) j

lemma frame (ht : Ev (t ∈ Icc 0 P)) (j : ℝ) :
    GoodFrame b j (v t) (boxFrame d k v j t) :=
  (h.model ht j).toGoodFrame

lemma source (j : ℝ) :
    GoodFrame b j (v 0) (boxFrame d k v j 0) :=
  h.frame (.of_forall ⟨le_rfl, h.pos.le⟩) _

variable [QuantAPI]

lemma motor (j : ℝ) :
    Motor b P id (ham v) (speed v j d k) (spin d k c v j) := by
  intro t ht
  have hp [UIdx] : (v t).p = fun i z => pol (id i) * ham v t (turn (id i) z) :=
    funext fun _ => funext fun _ => WC.p_pol ..
  have hl [UIdx] : (v t).boostedRate (Ground.dt v t) (d.m0 k t) (d.m1 k t) j =
      fun i z => speed v j d k t (turn (id i) z) :=
    funext fun _ => funext fun _ => Damp.boostedRate ..
  have bd := h.model ht j
  have ku := h.law.1.kickU_quant (b := b) (I := I) (k := @k) (t := @t) h.pos
  have kv := h.law.1.kickV_quant (b := b) (I := I) (k := @k) (t := @t) h.pos
  rw [← funext @hp, ← funext @hl]
  simp only [spin, generator, Damp.gen_boost]
  rcases h.allowed with ⟨_, _, a, b, e⟩ | ⟨cl, e⟩
  · refine ((bd.paraGen a b ku kv).multi le_rfl).congr ?_
    filter_upwards [e] with _ he
    rw [he.2]
    rfl
  · refine ((bd.trueGen ?_ ku kv).multi le_rfl).congr ?_
    · intro r
      obtain ⟨n, hn⟩ := exists_nat_gt (max (r+100) 100)
      obtain ⟨f, g⟩ := cl n
      refine f.torAt ht ?_ _ ((le_max_left ..).trans hn.le)
        (by exact_mod_cast (le_max_right ..).trans hn.le)
      exact (ht.and g).mono fun ⟨t, _, s, r⟩ => r.per (s t)
    · filter_upwards [e] with _ he
      rw [he]
      rfl

lemma valve (j : ℝ) :
    Valve b P (fun s => waveWt (s+j)) vsob
      (generator c d k v) (spin d k c v j)
      (fun t => (boxFrame d k v j t).D) (fun t => (boxFrame d k v j t).Ddot)
      (fun t => (boxFrame d k v j t).E) where
  frame := (h.regular j).mono FrameRegular.isFrame
  left := .of_forall fun _ => SignFrame.E_D _
  gen := .of_forall rfl
  um _ _ e := waveWt_mono (by rarith [e])
  vm := vsob_mono
  d ht := (h.frame ht j).bdD
  dd ht := (h.frame ht j).bdDdot
  e ht := (h.frame ht j).bdE
  speed _ := (h.motor j).ord.maps ..

variable [WaveGenAPI]

lemma spin_cont (j : ℝ) :
    Ev (EntryContinuousOn (Icc 0 P) (spin d k c v j)) :=
  (h.valve j).cont h.cont

variable [EgAPI] [PenLaw]

/-- High-level WP price. In the large budget case the skew bound for
the generator would be too expensive after exponentiating. So we
bootstrap from the available price at level one by the energy
squeeze. -/
lemma wp (hj : b = .base ∨ 1 ≤ j) :
    UWPOn b (fixedQ (waveWt j)) (Icc 0 P) (wave c d k v) := by
  refine (zero_add j) ▸ (h.valve j).wp 0 |>.mpr ?_
  by_cases hb : b = .base
  · subst b
    exact (h.motor j).skew.uwpOn (h.spin_cont j) (.of_forall h.pos.le)
      (.const _) _
  · exact (h.motor j).upgrade (h.spin_cont j) (h.screen j)
      (sub_nonpos.mpr (hj.resolve_left hb)) (((h.valve j).wp _).mp
        (by simpa only [sub_add_cancel] using! credit_iff.mp (h.base.resolve_left hb)))

variable {R : ℝ}

lemma ferry (hj : b = .base ∨ 1 ≤ R+j) :
    Ferry b P R (spin d k c v j) :=
  ⟨h.pos.le, fun s hs => ((h.valve j).wp s).mp
    (h.wp (hj.imp_right (fun g => by rarith [hs, g])))⟩

lemma parcel (hj : b = .base ∨ 1 ≤ R+j) (hr : R ≤ 0) :
    ParcelOK b P j v (period P j (wave c d k v)) (ferryBox d k c v P R j) :=
  ⟨h.source j, h.frame (.of_forall ⟨h.pos.le, le_rfl⟩) _,
   by simpa only [zero_add] using! (h.valve j).sim (h.ferry hj) hr⟩

lemma cold (hj : b = .base ∨ 2 ≤ j) :
    let X : Hy (Parcel I) := ferryBox d k c v P (-1) j
    ParcelOK b P j v (period P j (wave c d k v)) X ∧
      Trip P (ham w) (rate w j) (.core b) id X.U := by
  have g : b = .base ∨ 1 ≤ -1+j := hj.imp_right fun g => by rarith [g]
  exact ⟨h.parcel g (by norm_num),
    (h.ferry g).trip (h.motor j) (by norm_num) (h.screen j) Pays.zero⟩

lemma warm (hj : b = .base ∨ 4 ≤ j) (D : Hy ℝ) :
    let X : Hy (Parcel I) := ferryBox d k c v P (-2) j
    ParcelOK b P j v (period P j (wave c d k v)) X ∧
      Season P (ham w) (rate w j) (d.full w j) D k (ham v) b id X.U := by
  have g : b = .base ∨ 1 ≤ -2+j := hj.imp_right fun g => by rarith [g]
  refine ⟨h.parcel g (by norm_num),
    (h.ferry g).season (h.motor j) (h.spin_cont j) h.tracks ?_
      (fun _ hk => screen_full h.ref h.medium.reg h.escape j h.law.1 hk)⟩
  intro s
  have e [UIdx] : tilt (ham v) (speed v j d k) s = speed v (j+s) d k := by
    funext t z
    simp only [speed, ← tilt_rate_add, tilt, sobShift]
    abel
  rw [tilt_rate_add, funext @e]
  exact h.screen _

end Kit

/-! ## Conclusion -/

lemma wave_renew [QuantAPI] [EgAPI] [GlyphAPI] [PenLaw] [LateAPI]
    [SignStaticAPI] [SignChoice] [SignAPI] [ParaAPI] [ParaPDOAPI] [WaveGenAPI] {E : Set Sky}
    (hp : 1 ≤ P) (hw : Regular P w) (hr : -2 ≤ r)
    (hε : ε ∈ Icc 0 0.1) (hd : Law P w d k)
    (hc : Renew P w j E (r - ε) d k v) :
    ∃ S : Set Sky, IsOpen S ∧ E ⊆ S ∧
      ∀ {b : Budget} {c : Hy (WaveChoice 3)} {M H : Hy (WeOp I)},
      (b = .base ∨ 4 ≤ j) → Prepared b P w v d k c → Ev (Match P v v) →
      MicMask b j (v 0) S M → Pass b (Real.exp (ε * P)) H →
      Growth b P r (waveWt j) (waveWt (j - 0.009))
        (step (period P j (wave c d k v)) H M) := by
  obtain ⟨T, a⟩ := area hp hw
  by_cases reg : Ev (Regular P v)
  case neg =>
    exact ⟨_, isOpen_univ, subset_univ _, fun _ ha => (reg ha.medium.reg).elim⟩
  obtain ⟨_, Y, _, L, D, _, ch, al, hb⟩ := hc
  have boost : Boost P (ham w) (d.full w j) D k L Y :=
    hb.imp_right fun h => ⟨⟨_, a.full hd.1 j⟩, h⟩
  obtain ⟨_, ho, he, hg⟩ := renew (a.play j) a.hamilton ch al boost (wave_tracks hp reg) hε.2 hr
  refine ⟨_, ho, he, fun hj ha hm m h => ?_⟩
  obtain ⟨x, y⟩ := (Kit.mk ha a hd).warm hj D
  rw [sub_eq_add_neg]
  exact x.growth h m hm (fun _ _ => hg y)

theorem extraAPI [QuantAPI] [EgAPI] [GlyphAPI] [PenLaw] [LateAPI]
    [SignStaticAPI] [SignChoice] [SignAPI] [ParaAPI] [ParaPDOAPI] [WaveGenAPI] : ExtraAPI where
  cold hP hw hc := by
    obtain ⟨_, a⟩ := area hP hw
    obtain ⟨_, v, e, h⟩ := (a.play _).frost hc
    refine ⟨_, isOpen_interior, e, fun hj hd ha hm m i => ?_⟩
    obtain ⟨x, y⟩ := (Kit.mk ha a hd).cold hj
    obtain ⟨_, f, g⟩ := m
    exact x.cold y (a.play _) v.isClosed h i ⟨_, f, g.subset interior_subset⟩ hm
  renew := wave_renew
  cold_sign hP ht hp hl hc := by
    have p := high_play hP ht hp hl
    obtain ⟨_, v, e, h⟩ := p.frost hc
    refine ⟨_, isOpen_interior, e, fun {_ j _ _ _} g m i => ?_⟩
    refine growth_weaken (Solo.transfer p g i (fence_grow m interior_subset) 0
      (fun u h' m' => ?_)) (by rw [add_zero])
    obtain ⟨_, hr, hf⟩ := h'.high
    rw [vsob_zero]
    exact h.cold p v.isClosed (u.core _ le_rfl) h'.entry m' hr hf.front
  renew_sign hP ht hp hl hr hε := by
    intro _ _ _ _ _ ch al
    have p := high_play hP ht hp hl
    obtain ⟨_, v, e, h⟩ := renew p hp ch al (l' := _) (d := 1)
      (.inl (.of_forall rfl)) (.of_forall ⟨_, p.route⟩) hε.2 hr
    exact ⟨_, v, e, fun g m i =>
      growth_weaken (Solo.transfer p g i m (-0.009) h) (vsob_mono (by linarith only))⟩
  renew009 hP hw hr hε hd hc := by
    obtain ⟨_, a⟩ := area hP hw
    obtain ⟨_, v, e, h⟩ := wave_renew hP hw hr hε hd hc
    exact ⟨_, v, e, fun hj ha hm m =>
      h hj ha hm (fence_mic m ((Kit.mk ha a hd).source _))⟩

theorem renewalAPI [QuantAPI] [EgAPI] [GlyphAPI] [PenLaw] [LateAPI]
    [SignStaticAPI] [SignChoice] [SignAPI] [ParaAPI] [ParaPDOAPI] [WaveGenAPI] : RenewalAPI where
  captured hP ht hp hl := (high_play hP ht hp hl).captured
  cold_of_captured hp hw h :=
    let ⟨_, a⟩ := area hp hw
    (a.play _).captured h
  stationary := stationary
  persist := persist
  design st := designs st
  credit hp hw hd ha hj := by
    classical
    obtain ⟨_, a⟩ := area hp hw
    exact credit_iff.mpr ((Kit.mk ha a hd).wp hj)
  cold_chain {_ _ _ P j _ _ _ _} hP hw hc := by
    obtain ⟨_, a⟩ := area hP hw
    obtain ⟨_, v, e, h⟩ := (a.play j).frost hc
    refine ⟨_, isOpen_interior, e, ?_⟩
    intro b d k c n w _ _ hj hd ha he hm hi
    exact parcel_chain (m := .core b) (a.play _) v.isClosed h hi
      (fence_grow hm interior_subset) he (.refl _) (fun _ =>
        ⟨(fun i => ferryBox d k c (w i) P (-1) j),
          fun i hi => (Kit.mk (ha i hi) a hd).cold hj⟩)
  renew hP hw hr hε hd hc := by
    obtain ⟨_, v, e, h⟩ := extraAPI.renew009 hP hw hr hε hd hc
    exact ⟨_, v, e, fun hj ha he hm hi =>
      growth_weaken (h hj ha he hm hi) (waveWt_mono (by linarith only))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.He.Proof.extraAPI SmoothBranching.He.Proof.renewalAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof
