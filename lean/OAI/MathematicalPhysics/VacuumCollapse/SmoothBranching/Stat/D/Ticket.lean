module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Fekete

/-!
# Open prices for a launch

We prove `MaskKit`:

* left-quantized synthesis with a free output port;
* bounding iteration with a multiplier kit, for a family and for
  the insertion of a wired line;
* verifying the input estimates with adapted parameters. The
  initial-data operator depends on the whole launch parameter;
  a sampling argument leverages its frequency-variable smoothness
  to control batches. For metric inputs we use the multiscale
  decomposition to pay spatial vertex factors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

/-!
## Playing a symbol with the output port left open

For left-quantized synthesis we introduce `raw`, operating in physical
space, with hard-truncated input ports and no output truncation.
Then `play = rehang ∘ raw` exactly, without any regularity assumptions,
where `rehang` is spatial port truncation. We prove bundle and cost
bounds for each stage.

This enables manifesting the vertex structure in V.D's treatment of
perturbed iteration and insertion. In particular pointwise factors of
the symbol can be pulled right out of raw synthesis.
-/

section
open Matrix
abbrev BoxField (I : Type) := V 4 → I → ℂ
abbrev BoxSym (I J : Type) := ℝ → MSym 3 I J

variable {I J : Type}

def pipeList (K : ℝ) (I : Type) [Fintype I] : Finset (Λ 3 × I) :=
  freqBall 3 K ×ˢ Finset.univ

def rehang (K : ℝ) : BoxField I →ₗ[ℂ] BoxField I where
  toFun f y := realize (hard K) (fun x => f (tx (y 0) x)) (sp y)
  map_add' f g := funext fun y => congrFun (map_add (realize (hard K))
    (fun x => f (tx (y 0) x)) (fun x => g (tx (y 0) x))) _
  map_smul' r f := funext fun y => congrFun (map_smul (realize (hard K)) r
    (fun x => f (tx (y 0) x))) _

theorem rehang_tx (K : ℝ) (f : BoxField I) (t : ℝ) (x : V 3) :
    rehang K f (tx t x) = realize (hard K) (fun x => f (tx t x)) x := by
  simp [rehang]

attribute [irreducible] rehang

/-- A field with one spatial output port. -/
def keepMode (f : BoxField I) (k : Λ 3 × I) (y : V 4) : I → ℂ :=
  vsynth (sliceHat f (y 0) k • unit k) (sp y)

variable [Fintype I]

def raw (K : ℝ) (f : BoxField I) : BoxSym I J →ₗ[ℂ] BoxField J where
  toFun a y := ∑ k ∈ pipeList K I, a (y 0) (sp y, freq k.1) *ᵥ keepMode f k y
  map_add' _ _ := funext fun y => by simp [add_mulVec, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun y => by simp [smul_mulVec, Finset.smul_sum]

theorem raw_sum (K : ℝ) (f : BoxField I) (a : BoxSym I J) :
    raw K f a = ∑ k ∈ pipeList K I, fun y =>
      a (y 0) (sp y, freq k.1) *ᵥ keepMode f k y := by
  funext y
  rw [Finset.sum_apply]
  rfl

attribute [irreducible] raw
private theorem single_mode (a : MSym 3 I J) (k : Λ 3) (i : I) :
    vanalyze (fun x => a (x, freq k) *ᵥ vsynth (unit (k, i)) x) =
      qt 0 a (unit (k, i)) := by
  classical
  have hu (x) (b : I) : vsynth (unit (k, i)) x b = if b = i then osc k x else 0 := by
    rw [vsynth_apply]
    by_cases h : b = i
    · subst i
      rw [show pr b (unit (k, b)) = unit k from funext fun _ => by simp [pr_apply, unit_apply]]
      simp [synth_unit]
    · rw [show pr b (unit (k, i)) = 0 from funext fun _ => by simp [pr_apply, h]]
      simp [h]
  have hv (x) (j : J) : (a (x, freq k) *ᵥ vsynth (unit (k, i)) x) j =
      osc k x * a (x, freq k) j i := by simp [mulVec, dotProduct, hu, mul_comm]
  funext ⟨l, j⟩
  change _ = mat (qt 0 a) (l, j) (k, i)
  simp only [vanalyze_apply, hv, mat_qt, qtCenter_zero]
  exact analyze_osc_mul _ (fun x => a (x, freq k) j i) _

set_option backward.isDefEq.respectTransparency.types false in
theorem analysis_raw (K : ℝ) (f : BoxField I) (a : BoxSym I J) (t : ℝ) :
    vanalyze (fun x => raw K f a (tx t x)) =
      qt 0 (a t) (hard K (sliceHat f t)) := by
  classical
  have h : (fun x => raw K f a (tx t x)) = ∑ k ∈ pipeList K I, sliceHat f t k •
      fun x => a t (x, freq k.1) *ᵥ vsynth (unit k) x := by
    funext x
    simp [raw_sum, Finset.sum_apply, keepMode, mulVec_smul]
  have h' : hard K (sliceHat f t) = ∑ k ∈ pipeList K I, sliceHat f t k • unit k := by
    funext k
    rw [hard_eq, projOp_apply, Finset.sum_apply]
    simp [unit_apply, pipeList, mem_freqBall, portBox]
  rw [h, h', map_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨k, i⟩ _ => ?_
  rw [map_smul, map_smul, single_mode]

theorem rehang_raw (K : ℝ) (f : BoxField I) (a : BoxSym I J) :
    rehang K (raw K f a) = play K a f := by
  funext y
  rw [← tx_sp y, rehang_tx, play_tx, realize_apply, analysis_raw,
      act_apply, op_eq, hard_eq, hard_eq]
  rfl

variable [Freq] [PacketAPI] [HardAPI]

theorem low_cut {f : Hy (BoxField I)} (hf : Low N f) {S : Hy (Set (Λ 3 × I))}
    (hS : Ev (S ⊆ portBox capFreq)) :
    Low N (fun y => vsynth (projOp S (sliceHat f (y 0))) (sp y)) := by
  classical
  obtain ⟨A, hA, hn⟩ := hf.speed Freq.high.scale
  refine HardAPI.low_vsynth (v := fun t => projOp S (sliceHat f t)) Freq.high.scale hA
    ?_ ?_ (fun k => ?_) ?_
  · filter_upwards [hf.reg.per] with _ hp t
    refine congrArg (projOp S) (congrArg vanalyze ?_)
    funext x
    rw [show tx (t + 1) x = tx t x + grid (Pi.single 0 1) by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [grid]]
    exact hp _ _
  · filter_upwards [hS] with _ hs t k hk
    rw [projOp_apply, ite_eq_right (fun h => hk (hs h))]
  · by_cases hk : Ev (k ∈ S)
    · refine (hn.sliceHat Freq.tame.nz k).congr ?_
      filter_upwards [hk] with _ hk
      ext
      rw [projOp_apply, ite_eq_left hk]
    · refine Nice.zero.congr ?_
      filter_upwards [ev_not.mpr hk] with _ hk
      ext
      rw [projOp_apply, ite_eq_right hk]
  · intro k t h
    obtain ⟨i, hi⟩ := ev_eq_const_finite k.2
    refine (hf.slice t).spect ⟨.proj i, fun h' => h (?_)⟩
    refine fun hn => h' (hn.trans ?_)
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hi] with _ hi
    rw [← hi, projOp_apply]
    split
    · exact le_rfl
    · simp

theorem low_keepMode {f : Hy (BoxField I)} (hf : Low N f) {k : Hy (Λ 3 × I)}
    (hk : Ev (k ∈ portBox capFreq)) :
    Low N (keepMode f k) := by
  classical
  refine (low_cut hf (hk.mono fun h => Set.singleton_subset_iff.mpr h)).congr (.of_forall ?_)
  intro
  funext y
  rw [keepMode, show projOp {k} (sliceHat f (y 0)) = sliceHat f (y 0) k • unit k from ?_]
  funext l
  rw [projOp_apply, Pi.smul_apply, unit_apply]
  by_cases h : l = k <;> simp [h]

theorem low_rehang {f : Hy (BoxField I)} (hf : Low N f) : Low N (rehang capFreq f) :=
  (low_cut hf (S := portBox capFreq) (.of_forall id)).congr (.of_forall (by
    intro; funext y
    rw [← tx_sp y, tx_zero, sp_tx, rehang_tx, realize_apply, hard_eq]; rfl))

omit [HardAPI] in
theorem fuzz_rehang {f : Hy (BoxField I)} (hf : Low N f) : rehang capFreq f ≋ f := by
  intro y
  rw [show @y = fun [UIdx] => tx (y 0) (sp y) from funext fun _ => (tx_sp y).symm]
  simp only [rehang_tx]
  exact ((hf.slice (y 0)).safe Freq.high.scale).fuzz_hard (sp y)

omit [PacketAPI] [HardAPI] in
theorem pipeList_card : (pipeList capFreq I).card ≲[poly] 1 := by
  simp only [pipeList, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  conv_rhs => enter [i]; rw [← one_mul (1:ℝ)]
  refine .mul ?_ (poly.of_bound (.const _))
  refine .trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (capFreq_pos.mono fun h => card_freqBall_le h.le)) ?_
  simpa only [one_pow] using (capFreq_tame.1.add .rfl).pow 3

theorem Wave.Narrow.low_raw [Fintype J]
    {c : Hy Chart} {A : Hy ℝ} {a : Hy (BoxSym I J)}
    (ha : Narrow c N (knee N) A a) (hA : Tame A)
    {f : Hy (BoxField I)} (hf : Low N f) :
    Low N (D.raw capFreq f a) := by
  simp only [raw_sum]
  refine Low.hsum pipeList_card fun k hk => ?_
  simp only [pipeList, Finset.mem_product, mem_freqBall] at hk
  have hb : ‖tx 0 (freq k.1)‖ ≲ capFreq := by
    simp only [norm_tx, norm_zero, sup_of_le_right (norm_nonneg _)]
    exact .of_le (.of_forall (norm_nonneg _)) (hk.mono fun h => h.1)
  have hl := ((ha.joint hA).reg.low_x knee_high.scale hb).mono knee_dist.bound
  simp only [asJoint, sp_tx] at hl
  have hg := low_keepMode hf (k := k) (hk.mono fun h => h.1)
  exact hl.bilinear ((LinearMap.toContinuousLinearMap.toLinearMap).comp
    (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap hg

variable {X : Hy Type} {τ : Tariff subpow X} {f : Family (X → BoxField I)} {B : Hy ℝ}

theorem rehang_bill (hf : τ.Bill True N f B) :
    τ.Bill True N (fun i => rehang capFreq (f i)) B :=
  hf.fuzz (fun i => (low_rehang (hf.bundle i).low).reg)
    fun i => (fuzz_rehang (hf.bundle i).low).symm

namespace Wave.Narrow

variable [Fintype J] [SymbolAPI]
    {c : Hy Chart} {A : Hy ℝ} {a : Hy (BoxSym I J)}
    (ha : Narrow c N (knee N) A a) (hA : Tame A)
    (hf : τ.Bill True N f B)
include ha hA hf

theorem play_bill :
    τ.Bill True N (fun i => play capFreq a (f i)) (A * B) := by
  refine ⟨hf.scale, hA.mul hf.tame, fun i => ?_, fun t => ?_⟩
  · have hp := ha.play_packet hA (hf.bundle i).low
    exact ⟨hp.low, fun _ _ => hp⟩
  · simp only [play_tx]
    exact (hf.cost t).by_op (ha.op_bd hA t 0) hA.nz

theorem raw_bill :
    τ.Bill True N (fun i => D.raw capFreq (f i) a) (A * B) := by
  have hl (i : Family X) := ha.low_raw hA (hf.bundle i).low
  refine (ha.play_bill hA hf).fuzz (fun i => (hl i).reg) fun i => ?_
  simpa only [rehang_raw] using fuzz_rehang (hl i)

end Wave.Narrow

end

/-! ## Generated symbols and multiplier fees -/

open Troupe EAlg

variable [Freq]

section

def pin [UIdx] (m : Wave.Mark) (w : Tensor) : ComplexField →ₗ[ℝ] ComplexField :=
  LinearMap.pi fun y => hpds N⁻¹ m.1 w y m.2 • LinearMap.proj y

theorem raw_drawL [UIdx] (K : ℝ) (f : ComplexField)
    (m : Wave.Mark) (w : Tensor) (a : Verse) :
    raw K f (Wave.drawL N m w a) = pin m w (raw K f a) := by
  rw [raw_sum, raw_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  funext y
  simp only [Wave.drawL_apply, tx_sp, Matrix.smul_mulVec]
  rfl

theorem raw_draw [UIdx] (K : ℝ) (f : ComplexField)
    (m : Wave.Mark) (h : Tensor → Verse) (w : Tensor) :
    raw K f (Wave.draw N m h w) = pin m w (raw K f (h w)) :=
  raw_drawL ..

theorem draw_zero [UIdx] (m : Wave.Mark) (h : Tensor → Verse) :
    Wave.draw N m h 0 = 0 := by
  change Wave.drawL N m 0 (h 0) = _
  rw [map_zero]
  rfl

variable {T X Y J C : Hy Type}
variable {c : Hy Chart} {R A B : Hy ℝ}

/-- A family of pin multipliers available at cost R. -/
structure ClipKit (τ : Tariff subpow (T × X)) (R : Hy ℝ) (w : Family (T → Tensor)) :
    Prop where
  tame : Tame R
  small : R ≲ₛ 1
  reg (k : ℕ) : Ev (∀ t, TPer (w t) ∧ ContDiff ℝ k (w t))
  clip {f : Family (T × X → ComplexField)} {B : Hy ℝ} (m : Wave.Mark) :
    τ.Bill True N f B →
    τ.Bill True N (fun i => pin m (w i.1) (f i)) (R * B)

/-- An inserted family of pin multipliers available at cable cost D. -/
structure PlugKit [∀ [UIdx], Fintype C] (τ : Tariff subpow (T × X)) (σ : Tariff subpow (T × Y))
    (p : Family (Wire X J Y C)) (D : Hy ℝ) (r : Family (T → J → Tensor)) : Prop where
  tame : Tame D
  reg (k : ℕ) : Ev (∀ t j, TPer (r t j) ∧ ContDiff ℝ k (r t j))
  plug {f : Family (T × X → ComplexField)} {B : Hy ℝ} (m : Wave.Mark) :
    τ.Bill True N f B →
    σ.Bill True N (fun i => p.run (fun x j => pin m (r i.1 j) (f (i.1, x))) i.2) (D * B)

variable {w : Family (T → Tensor)} {τ : Tariff subpow (T × X)}
variable {f : Family (T × X → ComplexField)}

theorem ClipKit.clip' (hw : ClipKit τ R w) (m : Wave.Mark)
    (hf : τ.Bill True N f B) :
    τ.Bill True N (fun i => pin m (w i.1) (f i)) B :=
  (hw.clip m hf).trans (by simpa only [one_mul] using hw.small.mul (.rfl (x := B))) hf.tame

variable [PacketAPI] [HardAPI] [SymbolAPI]
variable {u : Hy (Tensor → Verse)}
variable (hA : Tame A) (hw : ClipKit τ R w) (hf : τ.Bill True N f B)
include hA hw hf

theorem cost_raw (hu : Wave.Made c N A (@u)) :
    τ.Bill True N (fun i => raw capFreq (f i) (u (w i.1))) (A * B) := by
  induction hu with
  | start _ h => exact h.via_knee.raw_bill hA hf
  | draw m _ ih =>
    simp only [raw_draw]
    exact hw.clip' m ih
  | add _ _ ih jh =>
    simp only [Pi.add_apply, map_add]
    exact ih.add jh

theorem jump_raw (hu : Wave.Made c N A (@u)) :
    τ.Bill True N (fun i => raw capFreq (f i) (u (w i.1) - u 0)) (R * (A * B)) := by
  induction hu with
  | start _ _ =>
    simp only [sub_self, map_zero]
    exact .zero hf.scale (hw.tame.mul (hA.mul hf.tame))
  | draw m h _ =>
    simp only [draw_zero, sub_zero, raw_draw]
    exact hw.clip m (cost_raw hA hw hf h)
  | add _ _ ih jh =>
    simp only [Pi.add_apply, add_sub_add_comm, map_add]
    exact ih.add jh

theorem played (hu : Wave.Generated c N A (@u)) :
    τ.Bill True N (fun i => play capFreq (u (w i.1)) (f i)) (A * B) := by
  obtain ⟨v, k, hv, he⟩ := hu
  refine (rehang_bill (cost_raw hA hw hf hv)).congr ?_
  filter_upwards [he, hw.reg k] with _ he hw
  funext i
  rw [rehang_raw, he _ (hw _).1 (hw _).2]

theorem played_jump (hu : Wave.Generated c N A (@u)) :
    τ.Bill True N (fun i => play capFreq (u (w i.1) - u 0) (f i)) (R * (A * B)) := by
  obtain ⟨v, k, hv, he⟩ := hu
  refine (rehang_bill (jump_raw hA hw hf hv)).congr ?_
  filter_upwards [he, hw.reg k] with _ he hw
  funext i
  rw [rehang_raw, he _ (hw _).1 (hw _).2, he 0 (.const _) contDiff_const]

variable [∀ [UIdx], Fintype C]
  {r : Family (T → J → Tensor)} {σ : Tariff subpow (T × Y)}
  {p : Family (Wire X J Y C)} {D : Hy ℝ}
variable (hw' : ClipKit σ R w) (hr : PlugKit τ σ p D r)
include hw' hr

theorem inserted_raw (hu : Wave.Made c N A (@u)) :
    σ.Bill True N (fun i => p.run (fun x j => raw capFreq (f (i.1, x))
      (linDiff u (w i.1) (r i.1 j))) i.2) (D * (A * B)) := by
  induction hu with
  | start _ _ =>
    simp only [linDiff_const, map_zero, Wire.run, Finset.sum_const_zero]
    exact .zero hf.scale (hr.tame.mul (hA.mul hf.tame))
  | draw m h ih =>
    refine ((hr.plug m (cost_raw hA hw hf h)).add (hw'.clip' m ih)).congr ?_
    obtain ⟨k, hk⟩ := h.poly
    filter_upwards [hk] with _ hk
    funext i
    simp only [Pi.add_apply, Wire.run, map_sum, Wave.diff_draw hk, map_add, raw_drawL,
      Finset.sum_add_distrib]
  | add _ _ ih jh =>
    refine (ih.add jh).congr (.of_forall ?_)
    intro; funext i
    simp only [Pi.add_apply, Wire.run, ← Finset.sum_add_distrib, ← map_add, ← linDiff_add]
    rfl

theorem played_insert (hu : Wave.Generated c N A (@u)) :
    σ.Bill True N (fun i => p.run (fun x j => play capFreq
      (linDiff u (w i.1) (r i.1 j)) (f (i.1, x))) i.2) (D * (A * B)) := by
  obtain ⟨v, k, hv, he⟩ := hu
  refine (rehang_bill (inserted_raw hA hw hf hw' hr hv)).congr ?_
  filter_upwards [he, hw.reg k, hr.reg k] with _ he hw hr
  funext i
  simp only [Wire.run, map_sum, rehang_raw]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [he.diff (hw _).1 (hw _).2 (hr _ _).1 (hr _ _).2]

end

/-! ## Billing the Picard iteration -/

namespace Venue

variable [Wave.Data] {T : Hy Type}

/-- Input costs at one launch. -/
structure Ticket (v : Family Venue) (δ : ℝ) (u : Family (T → Seed)) (j : Hy ℤ)
    (τ : Tariff subpow (T × NoiseSlot)) : Prop where
  base : Active v δ 0
  active (t : Family T) : Active v δ (u t)
  cost : τ.FieldCost (fun i => (v.s j).beginWith (u i.1) (unit i.2)) 1
  jump : τ.FieldCost (fun i => (v.s j).beginWith (u i.1) (unit i.2) -
    (v.s j).beginWith 0 (unit i.2)) (radius N δ)
  kit : ClipKit τ (radius N δ) (fun t => v.read j (u t))

omit [Wave.Data] in
theorem fee_gain (δ : ℝ) : radius N δ ≲ₛ gain δ := by
  unfold gain
  ugrow [Freq.large]

omit [Wave.Data] in
theorem diff_read [UIdx] (v : Venue) (j : ℤ) (a : Tensor → Verse) (u r : Seed) :
    linDiff (a ∘ v.read j) u r = linDiff a (v.read j u) (v.read j r) := by
  refine congrArg (Curve.coeff 1) (funext fun x => ?_)
  simp [read]

variable [Later] [Wave.API] {v : Family Venue} {δ : ℝ} {u : Family (T → Seed)} {j : Hy ℤ}

section

variable [PacketAPI] [HardAPI] [SymbolAPI] {Y : Hy Type}
  {σ : Tariff subpow (T × Y)}
  (hv : Valid v)
  (hm : ClipKit σ (radius N δ) (fun t => v.read j (u t)))
  {f : Family (T × Y → ComplexField)} {A : Hy ℝ} (hf : σ.Bill True N f A)
include hv hm hf

theorem extra_cost :
    σ.Bill True N (fun i => play capFreq ((v.s j).extra (u i.1)) (f i)) (gain δ * A) := by
  have h := played_jump Freq.tame hm hf (hv.law j).generateF
  refine (h.trans ?_ ((gain_tame δ).mul hf.tame)).congr (.of_forall ?_)
  · unfold gain; ugrow []
  · intro; funext i
    change _ = play _ ((v.f j).F _ - (v.f j).F (v.read j 0)) _
    rw [read_zero]

theorem extra_cost' (hd : 0 < δ) :
    σ.Bill True N (fun i => play capFreq ((v.s j).extra (u i.1)) (f i)) A :=
  (extra_cost hv hm hf).trans (by ugrow [gain_small hd]) hf.tame

theorem sing_cost (k : PartRole) :
    σ.Bill True N (fun i => play capFreq ((v.s j).sing k (u i.1)) (f i)) A := by
  simp only [sing_eq, Function.comp_apply]
  simpa only [one_mul] using played .one hm hf (hv.generated j k)

end

variable [Wave.CenterAPI] [Duhamel] [DuhamelAPI]

theorem solve_cost {X : Hy Type} [Testable X] {σ : Tariff subpow X}
    (hv : Valid v) (j : Hy ℤ)
    {a : Family (X → Prelude)} {f : Family (X → ComplexField)} {A : Hy ℝ}
    (ha : σ.FieldCost a A) (hr : ∀ i : Family X, TReg (a i))
    (hf : σ.Bill True N f A) :
    σ.Bill True N (fun i =>
      Duhamel.solve (v.s j).box ((v.s j).G 0) (a i, f i)) A := by
  obtain ⟨_, h⟩ := hv.evolution j
  refine ⟨hf.scale, hf.tame, fun i => ?_, h.solve_cost hr (fun i => (hf.bundle i).low)
    hf.tame ha hf.cost⟩
  have hp := (h.solution (hr i) (hf.bundle i).low).packet
  exact ⟨hp.low, fun _ _ => hp⟩

namespace Ticket

variable [PacketAPI] [HardAPI] [SymbolAPI] [∀ [UIdx], Nonempty T]
  {τ : Tariff subpow (T × NoiseSlot)} (h : Ticket v δ u j τ)
include h

theorem sound (n : ℕ) :
    τ.Bill True N (fun i => (v.s j).sound n (u i.1) (unit i.2)) 1 := by
  induction n with
  | zero =>
    simp only [Score.sound_zero]
    exact .zero Freq.high.scale .one
  | succ n ih =>
    simp only [Score.sound_succ]
    exact solve_cost h.base.toValid j h.cost
      (fun i => ((h.active i.1).hits j (vol_unit _)).packed.reg)
      (extra_cost' h.base.toValid h.kit ih h.base.pos)

theorem sound_jump (n : ℕ) :
    τ.Bill True N (fun i => (v.s j).sound n (u i.1) (unit i.2) -
      (v.s j).sound n 0 (unit i.2)) (gain δ) := by
  cases n with
  | zero =>
    simp only [Score.sound_zero, sub_self]
    exact .zero Freq.high.scale (gain_tame δ)
  | succ n =>
    have hf := extra_cost h.base.toValid h.kit (h.sound n)
    simp only [mul_one] at hf
    refine (solve_cost h.base.toValid j (h.jump.trans (fee_gain δ)) (fun i =>
      ((h.active i.1).hits j (vol_unit _)).packed.reg.sub
      (h.base.hits j (vol_unit _)).packed.reg) hf).congr (.of_forall ?_)
    intro; funext i
    rw [Score.sound_succ, Score.sound_succ, ← map_sub,
      show (v.s j).extra 0 = 0 from sub_self _, map_zero,
      LinearMap.zero_apply, Prod.mk_sub_mk, sub_zero]
    rfl

theorem emit (k : PartRole) :
    τ.Bill True N (fun i => (v.stage δ).emit k (u i.1) j i.2) 1 := by
  simp only [emit_eq, Score.music_apply]
  exact sing_cost h.base.toValid h.kit (h.sound (depth δ)) k

theorem emit_jump (k : PartRole) :
    τ.Bill True N (fun i => (v.stage δ).emit k (u i.1) j i.2 -
      (v.stage δ).emit k 0 j i.2) (gain δ) := by
  have hx := played_jump .one h.kit (h.sound (depth δ)) (h.base.generated j k)
  have hy := (h.base.sing j k).play_bill .one (h.sound_jump (depth δ))
  simp only [one_mul, mul_one] at hx hy
  refine ((hx.trans (fee_gain δ) (gain_tame δ)).add hy).congr (.of_forall ?_)
  intro; funext i
  rw [Pi.add_apply, emit_eq, emit_eq, Score.music_apply, Score.music_apply,
    map_sub (play ..), LinearMap.sub_apply, map_sub, sing_eq, Function.comp_apply,
    Function.comp_apply, read_zero, sub_add_sub_cancel]
  rfl

variable {J Y C : Hy Type} [∀ [UIdx], Fintype C] [∀ [UIdx], Nonempty Y]
  {p : Family (Wire NoiseSlot J Y C)} {r : Family (T → J → Tensor)}
  {σ : Tariff subpow (T × Y)} {D : Hy ℝ}
  (hm : ClipKit σ (radius N δ) (fun t => v.read j (u t)))
  (hr : PlugKit τ σ p D (fun t l => v.read j (r t l, 0)))
include hm hr

theorem inserted_sound (n : ℕ) :
    σ.Bill True N (fun i => p.run (fun s l =>
      linDiff (fun b => (v.s j).sound n b (unit s)) (u i.1) (r i.1 l, 0)) i.2) (D * N) := by
  have ht := hr.tame.mul Freq.tame
  induction n with
  | zero =>
    simp only [Score.sound_zero, linDiff_const, Wire.run, Finset.sum_const_zero]
    exact .zero Freq.high.scale ht
  | succ n ih =>
    have hx := played_insert Freq.tame h.kit (h.sound n) hm hr (h.base.law j).generateF
    simp only [mul_one] at hx
    have hy := extra_cost' h.base.toValid hm ih h.base.pos
    refine (solve_cost h.base.toValid j (.zero ht.nz) (fun _ => .zero) (hx.add hy)).congr ?_
    obtain ⟨m, he⟩ := h.base.alg j
    filter_upwards [he] with _ he
    funext i
    simp only [Pi.zero_apply, Pi.add_apply, Wire.run, he.diff_sound,
      ← map_sum (Duhamel.solve ..)]
    congr 1
    ext1
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum, Finset.sum_add_distrib, map_sum]
      rw [show (v.s j).gen = (v.f j).F ∘ v.read j from rfl]
      simp only [diff_read]
      rfl

theorem inserted_emit (k : PartRole) :
    σ.Bill True N (fun i => p.run (fun s l =>
      linDiff (fun b => (v.stage δ).emit k b j s) (u i.1) (r i.1 l, 0)) i.2) (D * N) := by
  have hx := played_insert .one h.kit (h.sound (depth δ)) hm hr (h.base.generated j k)
  simp only [mul_one] at hx
  have hy := sing_cost h.base.toValid hm (h.inserted_sound hm hr (depth δ)) k
  refine ((hx.trans ?_ hy.tame).add hy).congr ?_
  · ugrow [Freq.large]
  obtain ⟨m, he⟩ := h.base.alg j
  filter_upwards [he] with _ he
  funext i
  simp only [Pi.add_apply, Wire.run, emit_eq, he.diff_music, Finset.sum_add_distrib, map_sum,
    sing_eq, diff_read]
  rfl

end Ticket

end Venue

namespace Venue

def foldMix [UIdx] (v : Venue) : (ℤ → ComplexField) →ₗ[ℝ] Tensor :=
  (noiseWeight N / N) • (twiceReal ∘ₗ (chorus v.c).restrictScalars ℝ)

theorem foldMix_eq [Wave.Data] [Duhamel] [UIdx] (v : Venue) (δ : ℝ)
    (k : PartRole) (u : Seed) (s : NoiseSlot) :
    (v.cast δ).field k u s = v.foldMix (fun j => (v.stage δ).emit k u j s) :=
  v.field_eq ..

theorem fold_bill [Later] [BridgeAPI] [PacketAPI]
    {I : Hy Type} [Testable I] {τ : Tariff subpow I}
    {v : Family Venue} (hc : Chart.Valid v.c) (hr : τ.IsReal) {A B : Hy ℝ}
    (f : Family (ℤ → I → ComplexField)) (hf : ∀ j : Hy ℤ, τ.Bill True N (f j) A)
    (hB : noiseWeight N / N * A ≐ₛ B) {g : Family (I → Tensor)}
    (he : Ev (∀ i, g i = v.foldMix (fun j => f j i))) :
    τ.RBill True N g B := by
  let z : Family (I → ComplexField) :=
    (noiseWeight N / N) • (fun i => chorus v.c (fun j => f j i))
  have hz : τ.CBill True N z B :=
    ((chorus_bill hc hf).rsmul .rfl tame_factor).adjust hB
  have eq : Ev (∀ i, g i = twiceReal (z i)) := he.mono fun h i =>
    (h i).trans (map_smul twiceReal _ (chorus v.c (fun j => f j i))).symm
  refine ⟨hz.scale, hz.tame, fun i => ((hz.bundle i).map twiceRe.toContinuousLinearMap).congr
    (eq.mono fun h => (h i).symm), ?_⟩
  refine (hz.add (hz.star hr)).cost.congr ?_
  filter_upwards [eq] with _ h
  funext i x k
  rw [h, twiceReal_apply, twiceRe_apply]
  change z i x k + star (z i x k) = _
  simp [Complex.add_conj]

variable [Wave.Data] [Duhamel]

theorem diff_fold [UIdx] (v : Venue) (δ : ℝ) {n : ℕ} (he : (v.stage δ).Exact v.P n)
    (k : PartRole) (s : NoiseSlot) (u r : Seed) :
    linDiff (fun b => (v.cast δ).field k b s) u r =
      v.foldMix (fun j => linDiff (fun b => (v.stage δ).emit k b j s) u r) := by
  have hp : LinePoly n (fun b j => (v.stage δ).emit k b j s) :=
    .pi fun j => ((he.poly_emit k).map (LinearMap.proj j)).map (LinearMap.proj s)
  simp only [foldMix_eq]
  rw [hp.diff_map]
  refine congrArg _ (funext fun j => (hp.diff_map (LinearMap.proj j) u r).symm)

variable [Later] [Wave.API] [Wave.CenterAPI] [DuhamelAPI] [BridgeAPI]
  [PacketAPI] [HardAPI] [SymbolAPI]
variable {T : Hy Type} [∀ [UIdx], Nonempty T]
  {v : Family Venue} {δ : ℝ} {u : Family (T → Seed)}
  {τ : Tariff subpow (T × NoiseSlot)}
  (h : ∀ j : Hy ℤ, Ticket v δ u j τ)
include h

theorem cost_cast (hr : τ.IsReal) (k : PartRole) :
    τ.RBill True N (fun i => (v.cast δ).field k (u i.1) i.2) (noiseWeight N / N) :=
  fold_bill (h 0).base.valid hr (fun j i => (v.stage δ).emit k (u i.1) j i.2)
    (fun j => (h j).emit k) (by ugrow [])
    (.of_forall fun [_] i => v.foldMix_eq ..)

theorem jump_cast (hr : τ.IsReal) (k : PartRole) :
    τ.RBill True N (fun i => (v.cast δ).field k (u i.1) i.2 - (v.cast δ).field k 0 i.2)
      (noiseWeight N / N * N ^ (-δ)) := by
  refine fold_bill (h 0).base.valid hr
    (fun j i => (v.stage δ).emit k (u i.1) j i.2 - (v.stage δ).emit k 0 j i.2)
    (fun j => (h j).emit_jump k) ?_ (.of_forall ?_)
  · unfold gain radius
    fgrow [Freq.huge.pos]
  · intro _ i
    rw [foldMix_eq, foldMix_eq, ← map_sub]
    rfl

theorem inserted_cast {J Y C : Hy Type} [∀ [UIdx], Fintype C] [∀ [UIdx], Nonempty Y]
    {p : Family (Wire NoiseSlot J Y C)} {r : Family (T → J → Tensor)}
    {σ : Tariff subpow (T × Y)} {A L : Hy ℝ} (hr : σ.IsReal)
    (hm : ∀ j : Hy ℤ, ClipKit σ (radius N δ) (fun t => v.read j (u t)))
    (hp : ∀ j : Hy ℤ, PlugKit τ σ p (A * L) (fun t l => v.read j (r t l, 0)))
    (k : PartRole) :
    σ.RBill True N (fun i => p.run (fun s l =>
      linDiff (fun b => (v.cast δ).field k b s) (u i.1) (r i.1 l, 0)) i.2)
      (noiseWeight N * A * L) := by
  refine fold_bill (h 0).base.valid hr (fun j i => p.run (fun s l =>
    linDiff (fun b => (v.stage δ).emit k b j s) (u i.1) (r i.1 l, 0)) i.2)
    (fun j => (h j).inserted_emit (hm j) (hp j) k) ?_ ?_
  · ugrow [Freq.huge.pos]
  obtain ⟨n, he⟩ := (h 0).base.exact δ
  filter_upwards [he] with _ he i
  simp only [Wire.run, v.diff_fold δ he, ← map_sum]
  refine congrArg _ (funext fun _ => Finset.sum_apply ..)

end Venue

end

section

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Troupe
local notation "N" => Freq.N

section
variable [Freq]

/-! ## Sampling launch data -/

open Set Metric

theorem LightCost.finite {I : Hy Type} [∀ [UIdx], Nonempty I] [∀ [UIdx], Fintype I]
    {f : Family (I → Launch)} {A : Hy ℝ} (hc : ↑(Fintype.card I) ≲ₛ 1)
    (hf : ∀ i : Family I, LightCost subpow (f i) A) :
    LightCost subpow (∑ i, f i) A := by
  intro k
  obtain ⟨r, hr, _, h⟩ := Gas.phaseGauge_valid.evValid.uniform_const
    (fun _ => True) f A (fun i _ => hf i k)
  refine ⟨∑ _ : I, r, ?_, ?_⟩
  · exact h.mono fun h => Gas.phaseGauge_valid.sum (fun i _ => h i trivial)
  · simpa using hc.mul hr

variable {c : Hy Chart} {A : Hy ℝ}

/-- Negligibility of the compact part of `start` suffices. -/
private theorem launch_dust {F : Hy Launch} {j : Hy ℤ} (hc : Chart.Valid c)
    (h : LightCost subpow F A)
    (he : ∀ z : Hy (PS 3), Ev (z ∈ closedBall 0 2) →
      Tiny ‖(start c j F z : ℂ)‖) :
    strike c N j F ≋ 0 := by
  intro z
  simp only [Pi.zero_apply, dist_zero_right, strike_apply]
  suffices ∀ z : Hy (PS 3), Tiny ‖start c j F z‖ from this _
  intro z
  by_cases hv : Ev (start c j F z = 0)
  · exact Tiny.zero.of_eq (hv.mono fun e => (norm_eq_zero.mpr e).symm)
  have hz := (h.supp_start hc ((ev_not.mpr hv).mono fun h => subset_tsupport _ h)).2
  let y : Hy (PS 3) := (Cyl.wrap z.1, z.2)
  have hy : Ev (y ∈ closedBall 0 2) := by
    filter_upwards [hz] with _ hz
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le ((Cyl.norm_wrap _).trans (by norm_num))
      (((norm_le_rad _).trans hz.2).trans (by norm_num))
  refine (he y hy).of_eq (.of_forall ?_)
  intro
  rw [Complex.norm_real]
  obtain ⟨k, hk⟩ := Cyl.exists_wrap_grid z.1
  change ‖start _ _ _ (Cyl.wrap z.1, z.2)‖ = _
  rw [← hk]
  exact congrArg _ (per_start c j F z.2 z.1 k)

variable {T : Hy Type} [∀ [UIdx], Nonempty T]

theorem sample_launch [Later] [PacketAPI] [HardAPI]
    (hc : Chart.Valid c) {tag : Family (Op NoiseSlot Note)}
    (ht : OBd subpow 1 1 tag 1) (j : Hy ℤ) (f : Family (T → Launch))
    (hf : ∀ t : Family T, LightCost subpow (f t) 1) :
    ∃ (I : Hy Type) (_ : ∀ [UIdx], Nonempty I) (_ : ∀ [UIdx], Fintype I)
      (a : Family (I → T)) (w : Family (T → I → ℝ)),
      ↑(Fintype.card I) ≲ₛ 1 ∧ (∀ (t : Family T) (i : Family I), w t i ≲ₛ 1) ∧
      ∀ t : Family T,
        DustOp (opening c tag (strike c N j (f t - ∑ i, w t i • f (a i)))) := by
  obtain ⟨I, hne, hfi, a, w, hI, hw, hs⟩ := sample_compact
    (isCompact_closedBall (0 : PS 3) 2)
    (f := fun t z => (start c j (f t) z : ℂ))
    (fun t z => ((hf t).jet_start hc sharp_le j z).map Complex.ofRealCLM)
  have hw' (t : Family T) (i : Family I) : w t i ≲ₛ 1 :=
    (Budget.Bound.of_abs_le (hw.mono fun h => (h t i).trans (le_abs_self _))).trans (.const 2)
  refine ⟨I, hne, hfi, a, w, hI, hw', fun t => ?_⟩
  have h : LightCost subpow (f t - ∑ i, w t i • f (a i)) 1 :=
    (hf t).sub (.finite hI (fun i => ((hf (a i)).smul (hw' t i)).trans (by ugrow [])))
  refine opening_dust c ht (h.compact_strike hc Freq.huge.pos j) .one
    (launch_dust hc h (fun z hz => ?_))
  refine (hs t z hz).of_eq (.of_forall ?_)
  intro; simp [Finset.sum_apply]

/-- The two proper orientations as tariffs on bare waves. -/
abbrev properFee (T : Hy Type) (s : Bool) : Tariff subpow (T × NoiseSlot) :=
  masked subpow (mask s) (!s)

section
variable [MaskTheory]

omit [∀ [UIdx], Nonempty T] in
theorem cost_static {X : Hy Type} {g : Family (Op NoiseSlot X)}
    (h : OBd subpow 1 1 g A) (hA : Ev (A ≠ 0)) (s : Bool) :
    (properFee T s).Cost (fun i => g (unit i.2)) A := by
  have hx := (MaskOBd.vec h).swap
  refine masked.cost_of_open hA ?_
  cases s
  · exact hx.const
  · exact hx.flip.const

namespace Venue

variable [Later] [PacketAPI] [HardAPI] [SymbolAPI]

theorem cost_launch (hc : Chart.Valid c) {tag : Family (Op NoiseSlot Note)}
    (ht : OBd subpow 1 1 tag 1) (j : Hy ℤ)
    {f : Family (T → Launch)} (hf : ∀ t : Family T, LightCost subpow (f t) A)
    (hA : Tame A) (hA' : A ≲ₛ 1) (s : Bool) :
    (properFee T s).Cost
      (fun i => opening c tag (strike c N j (f i.1)) (unit i.2)) A := by
  obtain ⟨I, hne, hfi, a, w, hI, hw, he⟩ :=
    sample_launch hc ht j f (fun t => (hf t).trans hA')
  have hs : (properFee T s).Cost
      (∑ i, fun k => w k.1 i • opening c tag (strike c N j (f (a i))) (unit k.2)) A := by
    refine .hsum₁ hA.nz hI fun i _ => ?_
    have hb := opening_bd hc ht ((hf (a i)).compact_strike hc Freq.huge.pos j) hA
    exact (cost_static hb hA.nz s).param_rsmul₁ le_rfl (fun t => w t i) (fun t => hw t i)
  refine hs.of_dust hA fun i => ?_
  have hd := (he i.1).ap_one ((vol_unit i.2).mono subpow_le_poly)
  simpa only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.sum_apply] using hd

theorem ticket_of_clip [Wave.Data] {v : Family Venue}
    (hv : Valid v) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    {u : Family (T → Seed)} (hu : Batch δ u) {j : Hy ℤ} {s : Bool}
    (hm : ClipKit (properFee T s) (radius N δ) (fun t => v.read j (u t))) :
    Ticket v δ u j (properFee T s) := by
  have hb : Active v δ 0 := ⟨hv, hd, hd', .zero⟩
  have ha (t : Family T) : Active v δ (u t) := ⟨hv, hd, hd', hu.small t⟩
  refine ⟨hb, ha, ?_, ?_, hm⟩
  · simp only [Tariff.FieldCost, analyze_begin, first_eq]
    exact cost_launch hv.valid (hv.tag_bd j) j
      (f := fun t => v.d.launch + (u t).2)
      (fun t => (ha t).launch.mono sharp_le) .one .rfl s
  · simp only [Tariff.FieldCost, map_sub, analyze_begin, first_eq]
    refine (cost_launch hv.valid (hv.tag_bd j) j (f := fun t => (u t).2)
      (fun t => (hu.small t).launch) hm.tame hm.small s).congr (.of_forall ?_)
    intro; funext i
    have e : strike v.c N j (u i.1).2 = (v.s j).page (u i.1) - (v.s j).page 0 := by
      change _ = strike _ _ _ (_ + (u i.1).2) - strike _ _ _ (_ + 0)
      rw [add_zero, map_add, add_sub_cancel_left]
    rw [e, map_sub, LinearMap.sub_apply]

end Venue
end

/-! ## Metric inputs and vertices -/

open EAlg

def touch [UIdx] (m : Wave.Mark) (w : Tensor) : ComplexField :=
  injectVec ℂ ∘ hpds N⁻¹ m.1 w

def carry (m : Wave.Mark) : Ten ℂ →ₗ[ℂ] Ten ℂ →ₗ[ℂ] Ten ℂ :=
  LinearMap.mk₂ ℂ (fun x y => y m.2 • x)
    (fun _ _ _ => smul_add ..)
    (fun _ _ _ => smul_comm ..)
    (fun x y z => add_smul (y m.2) (z m.2) x)
    (fun r x y => smul_assoc r (y m.2) x)

variable [Later] [BridgeAPI] [PacketAPI] [SliceFeeAPI]
  {J : Hy Type} [∀ [UIdx], Nonempty J] {β : Family (Mask J)} {y : Bool}
  {r : Family (T → J → Tensor)} {q : Hy ℝ}

theorem touch_bill (hc : Chart.Valid c) (j : Hy ℤ)
    (hr : MBill β y False q r A) (hl : q ≲ₛ N) (m : Wave.Mark) :
    (masked subpow β y).Bill False q
      (fun i => touch m (Wave.enter c j (r i.1 i.2))) A := by
  have hb : (masked subpow β y).Bill False q
      (fun i => injectVec ℂ ∘ Wave.enter c j (r i.1 i.2)) A :=
    (hr.cbill.chart_pull hc Wave.enter_width j).congr
      (.of_forall (fun [_] => funext fun i => c.pull_map _ _ _ _ (injectVec ℂ)))
  have hg := (hb.pds m.1).rsmul .rfl ((Freq.tame.inv).pow m.1.length)
  have hsmall : N⁻¹ * q ≲ₛ 1 := by ugrow [hl, Freq.huge.pos]
  have hd : N⁻¹ ^ m.1.length * q ^ m.1.length ≲ₛ 1 := by
    simpa only [mul_pow, one_pow] using hsmall.pow m.1.length
  refine (hg.trans (by ugrow [hd]) hr.tame).congr ?_
  conv => enter [1, i]; rw [funext_iff]
  apply ev_forall'.mpr
  intro i
  filter_upwards [(hb.bundle i).low.reg.cd m.1.length] with _ h
  funext x
  simp only [Pi.smul_apply, touch, Function.comp_apply, ← hpds_eq _ _ (h.contDiffAt (x := x))]
  exact hpds_map ..

variable [ExchangeAPI] [MaskTheory]
  {X : Hy Type} [∀ [UIdx], Nonempty X] {α : Family (Mask X)} {x : Bool}

theorem plugKit (hc : Chart.Valid c) (j : Hy ℤ)
    (hr : MBill β y False q r A) (hl : q ≺ₛ N)
    {Y C : Hy Type} [∀ [UIdx], Nonempty Y] [∀ [UIdx], Nonempty C] [∀ [UIdx], Fintype C]
    {γ : Family (Mask Y)} {z : Bool} {p : Family (Wire X J Y C)} {L : Hy ℝ}
    (hs : Splice N q N p α x β y γ z L) :
    PlugKit (masked subpow α x) (masked subpow γ z) p (A * L)
      (fun t i => Wave.enter c j (r t i)) where
  tame := hr.tame.mul hs.tame
  reg k := by
    refine ev_forall'.mpr fun t => ev_forall'.mpr fun i => ?_
    have h := ((hr.bundle t i).chart_pull hr.scale hc Wave.enter_width j).low.reg
    exact h.per.and (h.cd k)
  plug m hf := by
    have h := hf.wire (touch_bill hc j hr hl.bound m) hs
      (.left Freq.high.scale hl) (carry m)
    exact h.adjust (by ugrow [])

omit [Later] [BridgeAPI] [PacketAPI] [SliceFeeAPI] [ExchangeAPI] [MaskTheory] in
theorem bern_pair (hq : Scale q) (hl : q ≺ₛ N) :
    bern (min N q) ≲ₛ bern q ∧ bern (min q N) ≲ₛ bern q := by
  have he : Ev (q ≤ N) := by fgrow [hl, hq.pos, Freq.huge.pos]
  exact ⟨.of_ev_eq (he.mono fun h => congrArg _ (min_eq_right h)),
    .of_ev_eq (he.mono fun h => congrArg _ (min_eq_left h))⟩

theorem clip_slot (hc : Chart.Valid c) (j : Hy ℤ)
    {w : Family (T → Tensor)} {R : Hy ℝ}
    (hR : Tame R) (hq : Scale q) (hl : q ≺ₛ N)
    (hw : ∀ t : Family T, CLow q (w t) ∧ CSlice subpow (w t) (R * q ^ (-1 - sExp)))
    {f : Family (T × X → ComplexField)}
    (hf : (masked subpow α x).Bill True N f A) (m : Wave.Mark) :
    (masked subpow α x).Bill True N
      (fun i => pin m (Wave.enter c j (w i.1)) (f i)) (R * A) := by
  have hD : Tame (R * q ^ (-1 - sExp)) := hR.mul (hq.tame.rpow_posBase hq.pos _)
  have hr : MBill (mask true) true False q (fun t (_ : Unit) => w t) (R * q ^ (-1 - sExp)) :=
    .unit hq hD (fun t => ⟨hq, hD, (hw t).1.bundle, (hw t).2⟩)
  have hp : CanPay subpow N q N (!x) (!true) x (bern q) := by
    cases x
    · exact .inr (.inl ⟨rfl, Bool.false_ne_true, (bern_pair hq hl).2⟩)
    · exact .inl ⟨rfl, Bool.false_ne_true, (bern_pair hq hl).1⟩
  have hs := plugKit hc j hr hl (.unit
    (.of_forall (Wire.rightUnit_oriented α _ x true)) hp (hq.tame.rpow_posBase hq.pos _))
  have hc := hs.plug m hf
  simp only [Wire.rightUnit_run] at hc
  refine hc.trans ?_ (hR.mul hf.tame)
  unfold bern sExp; fgrow [hq.pos, hq.lower]

omit [Later] [BridgeAPI] [PacketAPI] [SliceFeeAPI] [ExchangeAPI] [MaskTheory] in
theorem pin_sum [UIdx] (m : Wave.Mark) (w : ℕ → Tensor) (s : Finset ℕ) (f : ComplexField) :
    pin m (∑ i ∈ s, w i) f = ∑ i ∈ s, pin m (w i) f := by
  have ha (u v : Tensor) : pin m (u + v) f = pin m u f + pin m v f := by
    funext z
    change hpds N⁻¹ m.1 (u + v) z m.2 • f z = _
    rw [hpds_add, Pi.add_apply, add_smul]
    rfl
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact add_left_cancel (by rw [← ha 0 0, add_zero, add_zero])
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ha, ih]

namespace Venue

variable [Wave.Data] {v : Family Venue} {δ : ℝ} {u : Family (T → Seed)}
  (hv : Valid v) (hd : 0 < δ) (hd' : δ < 1) (hu : Batch δ u)
include hv hd hd' hu

theorem clipKit (j : Hy ℤ) :
    ClipKit (masked subpow α x) (radius N δ) (fun t => v.read j (u t)) where
  tame := radius_tame δ
  small := (fee_gain δ).trans (gain_small hd).bound
  reg k := ev_forall'.mpr fun t => by
    have h : Active v δ (u t) := ⟨hv, hd, hd', hu.small t⟩
    exact (h.fine j).per.and ((h.fine j).nice.cd knee_high.scale.tame.nz k)
  clip {f B} m hf := by
    obtain ⟨p, he, hp⟩ := hu.parts
    let s : Hy (Finset ℕ) := (blocks N).filter (fun i => dyFreq i ≤ knee N)
    have hcard : ↑s.card ≲ₛ 1 :=
      .trans (.of_le (.of_forall (Nat.cast_nonneg _))
        (.of_forall (Nat.cast_le.mpr (Finset.card_filter_le ..)))) blocks_card
    refine (Tariff.Bill.hsum (t := masked subpow α x)
      (f := fun i k => pin m (Wave.enter v.c j ((p k.1).1 i)) (f k))
      hf.scale ((radius_tame δ).mul hf.tame) hcard ?_).congr ?_
    · intro i hi
      simp only [s, Finset.mem_filter] at hi
      have hi' := hi.mono fun h => h.1
      have hq : Scale (dyFreq i) := block_scale hi'
      have hl : dyFreq i ≺ₛ N := by ugrow [hi.mono (fun h => h.2), hq.pos, knee_dist]
      exact clip_slot hv.valid j (w := fun t => (p t).1 i)
        (radius_tame δ) hq hl (fun t => hp t i hi') hf m
    · filter_upwards [he] with _ he
      funext i
      rw [read, he, Parts.w, Parts.through_apply, map_sum, pin_sum, Finset.sum_apply]

variable [Wave.API] [Wave.CenterAPI] [HardAPI] [SymbolAPI] [Duhamel] [DuhamelAPI]

theorem prices : OpenEst δ (v.cast δ) u := by
  have ht (s : Bool) (j : Hy ℤ) : Ticket v δ u j (properFee T s) :=
    ticket_of_clip hv hd hd' hu (clipKit hv hd hd' hu j)
  refine ⟨fun k s => cost_cast (ht s) masked.isReal k,
    fun k s => jump_cast (ht s) masked.isReal k, ?_⟩
  intro k J Y C _ _ _ _ _ _ hJ hY hC q A r β γ s y z p ho hsep hr hq
  have hl : q ≺ₛ N := by ugrow [hq, knee_dist]
  refine inserted_cast (p := p) (r := r) (ht s) masked.isReal
    (clipKit hv hd hd' hu) (fun j => plugKit hv.valid j hr hl ⟨hC, ho, ?_, ?_⟩) k
  · rw [Bool.not_not]
    obtain ⟨h1, h2⟩ := bern_pair hr.scale hl
    by_cases he : s = z
    · exact .inr (.inr ⟨he.symm, fun e => (hsep.resolve_left (· he)) (e.symm.trans he),
        by simp [insertionFactor, bern, he]; exact .rfl⟩)
    simp only [insertionFactor, ite_eq_right he]
    by_cases he' : s = !y
    · exact .inl ⟨he', fun e => he (he'.trans e), h1⟩
    · have bin : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
      exact .inr (.inl ⟨bin _ _ _ he' he, Ne.symm he, h2⟩)
  · by_cases he : s = z
    · simp only [insertionFactor, ite_eq_left he]
      exact Freq.tame.rpow_posBase Freq.huge.pos _
    · simp only [insertionFactor, ite_eq_right he]
      exact hr.scale.tame.rpow_posBase hr.scale.pos _

end Venue
end

theorem Venue.makeMaskKit [Wave.Data] [Duhamel] [Wave.API] [Wave.CenterAPI] [PacketAPI]
    [HardAPI] [SymbolAPI] [SliceFeeAPI] [BridgeAPI] [MaskTheory] [ExchangeAPI] [DuhamelAPI] :
    MaskKit :=
  ⟨fun h a b c => prices h a b c⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Venue.makeMaskKit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
