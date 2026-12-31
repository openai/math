module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Coupling.SpeedGapsAndNonresonantEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert


open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Coupling

open Analysis.AsymptoticField Packet Compact Frozen
open scoped FastCol FastPack

variable [Scale]

section

/-! ## A coupling calculation -/

omit [Scale] in
lemma of_active {r : FrequencyGraph} {l} (h : r.Active l) : Wave l :=
  ⟨h.isK, h.plate_zero⟩

variable [Data]

/-- Setup: a target and active inputs subject to the charge conditions. -/
structure Play where
  r : FrequencyGraph
  p : Skt
  b : Skt
  t : 𝓡
  i : r.Idx
  n : ℤ
  σ : ℚ
  S : ℝ
  M : ℝ
  hp : ActiveField r .wide p
  hb : ActiveField r .wide b
  charged : Charged p b t i n σ S M

namespace Play

variable (d : Play)

def src : Source :=
  ⟨d.p, d.b, ⟨d.hp.field, d.hp.kpart⟩, ⟨d.hb.field, d.hb.kpart⟩⟩

lemma ht : d.t ∈ timeTile.dom := d.charged.time

@[scoped trop_rule]
lemma S0 : Trop.Trigger d.S (0 ≤ d.S) := d.charged.s_nonneg

@[scoped trop_rule]
lemma M0 : Trop.Trigger d.M (0 ≤ d.M) := d.charged.m_nonneg

lemma cost0 : 0 ≤ cost d.S d.M := by
  unfold cost
  trop

abbrev Index := ↥(d.r.neighbors d.i)

lemma sum_edges (f : d.r.Idx → 𝓒) :
    ∑ j ∈ d.r.neighbors d.i, f j = ∑ e : d.Index, f e := by
  rw [← Finset.sum_attach, Finset.attach_eq_univ]

def I := d.r.atLabel d.i d.n d.σ

lemma waveI : Wave d.I := of_active (d.r.active_at ..)

variable (e : d.Index)

def J := d.r.atLabel e d.n d.σ
def L := d.r.ctrl d.i e

lemma adj : d.r.Adj d.i e := FrequencyGraph.mem_neighbors.mp e.property

lemma add : d.J e + d.L e = d.I := by
  rw [L, ← d.r.at_sub_at _ _ d.n d.σ, J, add_sub_cancel]
  rfl

lemma triad : Triad d.I (d.J e) (d.L e) (factor d.i e) := edge (d.adj e) _ _

def wing : Request := ⟨d.src, d.J e, of_active (d.r.active_at ..)⟩
def ctrl : Request := ⟨d.src, d.L e, of_active (d.adj e).active_ctrl⟩

/-- Source with the pressure product input specific to this edge. -/
def mixed : Request where
  p := mix d.p d.i d.n d.σ e
  b := 0
  sharp_p := ⟨macro_mix d.hp.field .., kp_mix ..⟩
  sharp_b := sharp_zero
  l := d.I
  wave := d.waveI

lemma chargeJ : Charge d.p d.b d.t (d.J e) d.S := d.charged.wing e (d.adj e)
lemma chargeL : Charge d.p d.b d.t (d.L e) d.M := d.charged.ctrl e (d.adj e)

lemma budgetWing : Budget (d.wing e) d.t d.S :=
  ⟨d.ht, (d.chargeJ e).pres, (d.chargeJ e).grat⟩

lemma budgetCtrl : Budget (d.ctrl e) d.t d.M :=
  ⟨d.ht, (d.chargeL e).pres, (d.chargeL e).grat⟩

lemma mixed_eq (z) :
    (d.mixed e).p d.I (d.t, z) = d.p (d.J e) (d.t, z) * d.p (d.L e) (d.t, z) := by
  simp only [mixed, I, mix_apply, TrigonometricField.mul_apply, J, L]

lemma budgetMixed : Budget (d.mixed e) d.t (d.S * d.M) where
  ht := d.ht
  pres z := by
    change ‖(d.mixed e).p d.I (d.t, z)‖ ≤ _
    rw [d.mixed_eq e]
    trop [(d.chargeJ e).pres z, (d.chargeL e).pres z]
  grat z := by
    change ‖K‖ * ‖(0 : 𝓒)‖ ≤ _
    trop

/-! ## The stencil for this coupling

`blend` combines responses to three requests (one edge); `spread`
adds the contributions over neighbors of the output. Polymorphic
so we can pass through integrals.
-/

variable (z : 𝓡)

section

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace 𝓒 V]
  [NormedAddCommGroup W] [NormedSpace 𝓒 W]

def blend (f : Request → V) : V :=
  cOfReal (γ d.I (d.J e) (d.L e)) • f (d.mixed e) +
  cOfReal (γ (d.J e) d.I (d.L e)) • (d.p (d.L e) (d.t, z) • f (d.wing e)) +
  cOfReal (γ (d.L e) d.I (d.J e)) • (d.p (d.J e) (d.t, z) • f (d.ctrl e))

def spread (f : Request → V) : V := ∑ e, d.blend e z f

lemma map_blend (T : V →L[𝓒] W) (f) :
    T (d.blend e z f) = d.blend e z (fun r => T (f r)) := by
  simp only [blend, map_add, map_smul]

lemma map_spread (T : V →L[𝓒] W) (f) :
    T (d.spread z f) = d.spread z (fun r => T (f r)) := by
  simp only [spread, map_sum, map_blend]

lemma spread_add (f g : Request → V) :
    d.spread z f + d.spread z g = d.spread z (fun r => f r + g r) := by
  rw [spread, spread, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  simp only [blend, smul_add]
  abel

end

lemma blend_eq (f : Request → 𝓒) :
    d.blend e z f =
      γ d.I (d.J e) (d.L e) • f (d.mixed e) +
      γ (d.J e) d.I (d.L e) • (f (d.wing e) * d.p (d.L e) (d.t, z)) +
      γ (d.L e) d.I (d.J e) • (f (d.ctrl e) * d.p (d.J e) (d.t, z)) := by
  rw [mul_comm (f _), mul_comm (f (d.ctrl e))]
  simp only [Algebra.smul_def]
  rfl

lemma spread_bound (f : Request → 𝓒) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ r a, Budget r d.t a → ‖f r‖ ≤ R * a) :
    ‖d.spread z f‖ ≤ R * (‖K‖ / ‖D‖) ^ 2 * d.S * d.M := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop) fun e _ => ?_
  rw [blend_eq]
  trop [hR, h _ _ (d.budgetWing e), h _ _ (d.budgetCtrl e),
    h _ _ (d.budgetMixed e), (d.chargeJ e).pres z, (d.chargeL e).pres z]

end Play

end

/-! ## Quadratic expressions split by the interacting pair -/

section

variable {E : Type} [NormedCommRing E]

omit [Scale] in
def pair (f g : Pack Label E) (j k : Label) : Pack Label E :=
  Pack.single (j + k) (f j * g k)

omit [Scale] in
lemma pair_apply (f g : Pack Label E) {i j k} (h : j + k = i) :
    pair f g j k i = f j * g k := by simp [pair, h]

namespace Play
variable [Data] (d : Play) {f g : Pack Label E}

def Supported (f : Pack Label E) := ∀ l, ¬d.r.Active l → f l = 0

lemma supported_iff : d.Supported f ↔ f.part d.r.Active = f := part_iff.symm

variable [IsUltrametricDist E] [CompleteSpace E]

lemma split_mul (hf : d.Supported f) (hg : d.Supported g) :
    (f * g) d.I = ∑ e, (f (d.J e) * g (d.L e) + f (d.L e) * g (d.J e)) := by
  have slots : Function.Injective (Sum.elim d.J d.L) := by
    refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
    · exact fun _ _ h => Subtype.ext (d.r.at_injective _ _ h)
    · exact fun _ _ h => Subtype.ext (d.r.ctrl_injective _ h)
    · intro _ _ h
      have := congrArg Label.charge h
      simp [J, L] at this
  have IJ (e) : d.I - d.J e = d.L e := by rw [← d.add e, add_sub_cancel_left]
  have IL (e) : d.I - d.L e = d.J e := by rw [← d.add e, add_sub_cancel_right]
  rw [Pack.mul_apply, ← slots.tsum_eq]
  · rw [tsum_fintype, Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [Sum.elim_inl, Sum.elim_inr, IJ, IL]
  intro l hl
  have a : d.r.Active l := by_contra fun h => left_ne_zero_of_mul hl (hf _ h)
  have b : d.r.Active (d.I - l) := by_contra fun h => right_ne_zero_of_mul hl (hg _ h)
  obtain ⟨j, hj, h⟩ := d.r.collision a b d.i d.n d.σ (add_sub_cancel ..)
  let e : d.Index := ⟨j, FrequencyGraph.mem_neighbors.mpr hj⟩
  change l = d.J e ∨ d.I - l = d.J e at h
  rcases h with h | h
  · exact ⟨.inl e, h.symm⟩
  · exact ⟨.inr e, by rw [Sum.elim_inr, ← IJ, ← h, sub_sub_cancel]⟩

lemma split_part_mul (hf : d.Supported f) (hg : d.Supported g) :
    (f * g).part (· = d.I) =
      ∑ e, (pair f g (d.J e) (d.L e) + pair f g (d.L e) (d.J e)) := by
  have ha (e) : d.L e + d.J e = d.I := (add_comm ..).trans (d.add e)
  refine Pack.ext fun l => ?_
  rw [Pack.sum_apply]
  by_cases h : l = d.I
  · subst l
    rw [Pack.part_pos (· = d.I) _ rfl, d.split_mul hf hg]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Pack.add_apply, pair_apply _ _ (d.add e), pair_apply _ _ (ha e)]
  · simp [pair, d.add, ha, h]

end Play

end

lemma pair_compact {f g : Qpkt} (hf : CompactSym .wide f)
    (hg : CompactSym .wide g) (j k) : CompactSym .wide (pair f g j k) := by
  rw [pair, ← Pack.single_mul_single]
  exact (CompactSym.single (hf j)).mul (CompactSym.single (hg k))

lemma pair_left (f : Qpkt) {g : Qpkt} (hg : Left g) (j k) : Left (pair f g j k) := by
  intro i x hx hz hz'
  by_cases h : i = j + k
  · rw [pair_apply _ _ h.symm, TrigonometricField.mul_apply, hg k x hx hz hz', mul_zero]
  · simp [pair, h]

section

variable [Data]

namespace Play
variable (d : Play)

section
variable [Sizes]

lemma supported_load (s) : d.Supported (d.src.load s) := by
  intro l h
  refine TrigonometricField.ext fun x hx => ?_
  have hp : d.src.p l = 0 := d.hp.off _ h
  have hb : SAt d.src.p x.1.1.1 l 0 := by intro z; simp [hp]
  exact norm_le_zero_iff.mp (d.src.load_at hx.1.1.1 hb s x.1.1.2 x.1.2 hx.1.2 x.2 hx.2)

lemma supported_u (s) : d.Supported (d.src.u s) := by
  rw [supported_iff, Source.u, ← vel_part, d.supported_iff.mp (d.supported_load s)]

lemma supported_n [GratingSpectrum] [KPop] [GrateGood] (s) : d.Supported (d.src.n s) := by
  have hg : d.Supported (d.src.gr s) := by
    cases s
    · exact d.hb.off
    · exact fun _ _ => rfl
  have hf : d.Supported (frost (d.src.gr s)) :=
    fun l h => GrateGood.frost_zero _ _ (hg l h)
  rw [supported_iff, Source.n_eq, Pack.part_add, d.supported_iff.mp hf,
    ← den_part, d.supported_iff.mp (d.supported_load s)]

end

/-- Velocity cross term. -/
def kinetic (s) (e) := pair (d.src.u s) (d.src.u s) (d.J e) (d.L e)

lemma split_kick [Sizes] (s) :
    (kick (d.src.load s) (d.src.load s)).part (· = d.I) = ∑ e, d.kinetic s e := by
  rw [kick, ← Source.u, Pack.part_smul,
    d.split_part_mul (d.supported_u s) (d.supported_u s), Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [kinetic, pair, pair, add_comm (d.L e), mul_comm _ (d.src.u s (d.J e)),
    ← two_smul 𝓒, inv_smul_smul₀ (by norm_num)]

end Play

variable [KPop] [GratingSpectrum]

/-- Transported mixed density flux. -/
def flux (s) (r r' : Request) :=
  vel (pair (r.n s) (r'.u s) r.l r'.l)

/-- Quadratic (unscreened) density response. -/
def Source.second (x : Source) (s) :=
  beats s (x.lv s) (x.gr s) (x.lv s)

lemma Source.second_eq (x : Source) (s) :
    x.second s = den s (kick (x.load s) (x.load s)) + vel (x.n s * x.u s) := by
  rw [second, beats, n, u, load]

namespace Play
variable (d : Play)

/-- Density interaction across this edge. -/
def piece (s) (e) :=
  den s (d.kinetic s e) +
  flux s (d.wing e) (d.ctrl e) +
  flux s (d.ctrl e) (d.wing e)

lemma split_second [Sizes] [GrateGood] (s) :
    d.src.second s d.I = ∑ e, d.piece s e d.I := by
  rw [← Pack.part_pos (· = d.I) (d.src.second s) rfl, ← Pack.sum_apply]
  congr 2
  simp only [Source.second_eq, Pack.part_add, ← den_part, ← vel_part, d.split_kick,
    d.split_part_mul (d.supported_n s) (d.supported_u s), map_sum,
    ← Finset.sum_add_distrib]
  simp only [ContinuousLinearMap.map_add, ← add_assoc, piece, flux, wing, ctrl]

end Play

end

/-! ## Pointwise approximation

For `piece_close` we treat the three addends of `piece` separately.
In each case (`kinetic_den`, `flux_close`), replacing two velocity
multipliers costs a ready-to-integrate error via `compensate`.
-/

abbrev Close (M : ℝ) (x y : 𝓒) : Prop := ‖x - y‖ ≤ M

namespace Close

variable {M : ℝ} {x y x' y' : 𝓒}

lemma add (h : Close M x y) (h' : Close M x' y') :
    Close M (x + x') (y + y') := by
  rw [Close, add_sub_add_comm]
  exact um_add h h'

lemma sum {ι : Type} {s : Finset ι} {f g : ι → 𝓒}
    (hM : 0 ≤ M) (h : ∀ i ∈ s, Close M (f i) (g i)) :
    Close M (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Close, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM h

end Close

lemma allowance_flip (p i j k a b) :
    allowance p i k j b a = allowance p i j k a b := by
  unfold allowance triadError lightest
  rw [min_comm (w p k), mul_right_comm _ b]

/-- The probe is at fixed level and speed. -/
structure Probe where
  y : 𝓡
  q : 𝓡
  hy : y ∈ yBand.dom
  hq : q ∈ qBand.dom

section

variable [Data]

namespace Play

def fiber (d : Play) (p : Probe) : Frozen.Fiber :=
  ⟨d.t, p.y, p.q, d.ht, p.hy, p.hq⟩

abbrev gap (d : Play) (e : d.Index) (p : Probe) :=
  allowance p.q d.I (d.J e) (d.L e) d.S d.M

variable [Sizes] [Moves]

variable (d : Play) (e : d.Index) (p : Probe) (s : Bank)

private lemma kinetic_raw {z} (hz : CentralZ z) :
    Close (d.gap e p / nCost p.q d.I)
      (d.kinetic s e d.I ((d.fiber p).pt z))
      (γ d.I (d.J e) (d.L e) • (d.mixed e).p d.I (d.t, z)) := by
  rw [kinetic, pair_apply _ _ (d.add e), TrigonometricField.mul_apply, mixed_eq]
  have sp := (d.triad e).spaced
  exact energy_error sp d.M0 ((d.chargeJ e).pres z)
    (((d.budgetCtrl e).u (d.fiber p) s).core hz)
    ((d.budgetWing e).u_approx (d.fiber p) s hz sp.ij)
    ((d.budgetCtrl e).u_approx (d.fiber p) s hz sp.ik)

private lemma kinetic_ready :
    Ready (d.fiber p) d.I
      (d.kinetic s e - cOfReal (γ d.I (d.J e) (d.L e)) • (d.mixed e).load s)
      (d.gap e p / nCost p.q d.I) := by
  have hu := (d.src.compact_load s).vel
  have h := ((d.mixed e).compact_load s)
  refine ⟨(pair_compact hu hu _ _).sub (h.smul _), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (pair_left _ (d.src.left_load s).vel _ _).add
      (((d.mixed e).left_load s).smul _).neg
  -- Replace mixed input pressure by its level response.
  intro z hz
  rw [Pack.sub_apply, Pack.smul_apply, TrigonometricField.sub_apply,
    TrigonometricField.smul_apply, algebraMap_smul]
  refine um_trans' (d.kinetic_raw e p s hz) ?_
  rw [← smul_sub]
  have sub : ‖(d.mixed e).load s d.I ((d.fiber p).pt z) - (d.mixed e).p d.I (d.t, z)‖ ≤
      Real.exp (10 * Ex.b - Ex.e) * (d.S * d.M) :=
    (d.budgetMixed e).load_sub (d.fiber p) s z
  have ml : lightest p.q d.I (d.J e) (d.L e) ≤ w p.q d.I := min_le_left _ _
  trop [ml, sub]

variable [KPop] [KPopBounds] [GratingSpectrum]

lemma kinetic_den {z} (hz : CentralZ z) :
    Close (d.gap e p)
      (den s (d.kinetic s e) d.I ((d.fiber p).pt z))
      (γ d.I (d.J e) (d.L e) • (d.mixed e).n s d.I ((d.fiber p).pt z)) := by
  have hg : (d.mixed e).gr s = 0 := by cases s <;> rfl
  rw [Source.n_eq, hg, map_zero, add_zero]
  have h := (d.kinetic_ready e p s).den d.waveI s hz
  simp only [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
    Pack.sub_apply, Pack.smul_apply, TrigonometricField.sub_apply, TrigonometricField.smul_apply] at h
  rw [algebraMap_smul] at h
  exact h.trans_eq (mul_div_cancel₀ _ (by trop))

variable [GrateGood]

private lemma flux_close {r r' : Request} {a b : ℝ} (F : Frozen.Fiber)
    (hr : Budget r F.t a) (hr' : Budget r' F.t b) (s)
    {i} (hi : Wave i) (h : Spaced i r.l r'.l) (hs : r.l + r'.l = i)
    {z} (hz : CentralZ z) :
    Close (allowance F.q i r.l r'.l a b)
      (flux s r r' i (F.pt z))
      (γ r.l i r'.l • (r.n s r.l (F.pt z) * r'.p r'.l (F.t, z))) := by
  have u := hr'.u F s
  have hpair : Ready F i (pair (r.n s) (r'.u s) r.l r'.l)
      ((nCost F.q r.l * a) * (uCost F.q r'.l * b)) := by
    refine ⟨pair_compact (r.compact_n s) u.compact _ _, pair_left _ u.left _ _, fun hz => ?_⟩
    rw [pair_apply _ _ hs, TrigonometricField.mul_apply, norm_mul]
    exact mul_le_mul (hr.n F s hz) (u.core hz) (norm_nonneg _) (by trop [hr.nonneg])
  have hv := hpair.approx hi h.ij.symm hz
  rw [pair_apply _ _ hs, TrigonometricField.mul_apply] at hv
  have sp : Spaced r.l i r'.l := ⟨h.ij.symm, h.jk, h.ik⟩
  refine (compensate sp hr'.nonneg (hr.n F s hz) (hr'.u_approx F s hz h.jk) hv).trans ?_
  have swap : lightest F.q r.l i r'.l = lightest F.q i r.l r'.l := min_left_comm ..
  trop [swap, hr.nonneg, hr'.nonneg]

/-- Three-center approximation to the density. -/
lemma piece_close {z} (hz : CentralZ z) :
    Close (d.gap e p)
      (d.piece s e d.I ((d.fiber p).pt z))
      (d.blend e z (fun r => r.n s r.l ((d.fiber p).pt z))) := by
  simp only [piece, Pack.add_apply, TrigonometricField.add_apply, blend_eq]
  refine Close.add (Close.add (d.kinetic_den e p s hz) ?_) ?_
  · exact flux_close (d.fiber p) (d.budgetWing e) (d.budgetCtrl e) s
      d.waveI (d.triad e).spaced (d.add e) hz
  · rw [gap, ← allowance_flip]
    exact flux_close (d.fiber p) (d.budgetCtrl e) (d.budgetWing e) s
      d.waveI (d.triad e).spaced.flip ((add_comm ..).trans (d.add e)) hz

end Play

end

/-!
## Kinetic energy at a primary resonance

Input to the spin estimate. From level zero to `y` even the *change*
in error must be small (additional factor `exp(-e)`). Obtain this
by comparing both to core-bank energy, which is independent of level.
-/

/-- Error residual per edge. -/
def residual (i j k : Label) (x : Coord) (f g : Qpkt) : 𝓒 :=
  vel f j x * vel g k x - γ i j k • (f j x * g k x)

lemma residual_sub (i j k) (x) (f f' : Qpkt) :
    residual i j k x f f - residual i j k x f' f' =
      residual i j k x (f - f') f + residual i j k x f' (f - f') := by
  simp only [residual, ContinuousLinearMap.map_sub, Pack.sub_apply, TrigonometricField.sub_apply,
    sub_mul, mul_sub, smul_sub]
  abel

lemma residual_bound {F : Frozen.Fiber} {i j k : Label} {z} (hz : CentralZ z)
    (hr : w F.q i = 1)
    (hj : Wave j) (hk : Wave k) (sp : Spaced i j k)
    {f g : Qpkt} {a b} (hf : Ready F j f a) (hg : Ready F k g b) :
    ‖residual i j k (F.pt z) f g‖ ≤ triadError a b := by
  exact (energy_error sp hg.nonneg (hf.core hz) ((hg.vel hk).core hz)
    (hf.approx hj sp.ij hz) (hg.approx hk sp.ik hz)).trans (by trop [hf.nonneg, hg.nonneg, hr])

variable [Data]

lemma Budget.elastic [Moves] [Sizes] (F : Frozen.Fiber) {r a} (h : Budget r F.t a) :
    Ready F r.l (r.load .spin - r.load .core) (Real.exp (10 * Ex.b - Ex.e) * a) := by
  refine ⟨(r.compact_load .spin).sub (r.compact_load .core), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (r.left_load .spin).add (r.left_load .core).neg
  intro z _
  rw [Pack.sub_apply, TrigonometricField.sub_apply, r.load_core F]
  exact h.load_sub F .spin z

def Probe.floor (p : Probe) : Probe :=
  ⟨0, p.q, zero_mem_yBand, p.hq⟩

namespace Play
variable (d : Play)

def remEnergy (p : Probe) (z : 𝓡) (s : Bank) : 𝓒 :=
  ∑ e, residual d.I (d.J e) (d.L e) ((d.fiber p).pt z)
    (d.src.load s) (d.src.load s)

variable (p : Probe) {z : 𝓡}

lemma velocity_floor (f : Skt) (l : Label) :
    vel (liftQ (liftY f)) l ((d.fiber p).pt z) =
    vel (liftQ (liftY f)) l ((d.fiber p.floor).pt z) := by
  have slice (p : Probe) (u) :
      liftQ (liftY (dz f)) l (Frame.setZ ((d.fiber p).pt z) u) = dz f l (d.t, u) := by
    have hu := (d.fiber p).dom u
    rw [Fiber.setZ, liftQ_apply _ _ hu, liftY_apply _ _ hu.1]
    rfl
  simp only [vel_eq, ← vert_liftQ.dz, ← vert_liftY.dz, Pack.neg_apply, TrigonometricField.neg_apply,
    fret_formula _ _ _ ((d.fiber _).dom z), Frost.scan, slice]
  rfl

lemma rem_core : d.remEnergy p z .core = d.remEnergy p.floor z .core := by
  unfold remEnergy
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [residual, Source.load_core]
  simp only [Source.load, Source.lv]
  rw [d.velocity_floor p _ (d.J e), d.velocity_floor p _ (d.L e)]
  rfl

variable [Sizes]

lemma rem_bound [Moves] (hz : CentralZ z) (hr : w p.q d.I = 1) :
    ‖d.remEnergy p z .spin‖ ≤ cost d.S d.M := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d.cost0 fun e _ => ?_
  have sp := (d.triad e).spaced
  exact (residual_bound hz hr (d.wing e).wave (d.ctrl e).wave sp
    ((d.budgetWing e).load (d.fiber p) .spin)
    ((d.budgetCtrl e).load (d.fiber p) .spin)).trans (by unfold cost; trop)

lemma rem_close [Moves] (hz : CentralZ z) (hr : w p.q d.I = 1) :
    Close (Real.exp (-Ex.e) * cost d.S d.M) (d.remEnergy p z .spin) (d.remEnergy p z .core) := by
  refine Close.sum (mul_nonneg (Real.exp_pos _).le d.cost0) (fun e _ => ?_)
  rw [Close, residual_sub]
  have sp := (d.triad e).spaced
  refine um_add ?_ ?_
  · exact (residual_bound hz hr (d.wing e).wave (d.ctrl e).wave sp
      ((d.budgetWing e).elastic (d.fiber p))
      ((d.budgetCtrl e).load (d.fiber p) .spin)).trans (by unfold cost; trop)
  · exact (residual_bound hz hr (d.wing e).wave (d.ctrl e).wave sp
      ((d.budgetWing e).load (d.fiber p) .core)
      ((d.budgetCtrl e).elastic (d.fiber p))).trans (by unfold cost; trop)

variable [KPop] [GratingSpectrum] [Formula]

lemma split_energy :
    energy d.p d.p d.I = ∑ e, d.kinetic .spin e d.I := by
  have he : energy d.p d.p = kick (d.src.load .spin) (d.src.load .spin) := by
    rw [Formula.energy_eq, Source.load, Source.lv, src]
  rw [← Pack.part_pos (· = d.I) (energy d.p d.p) rfl, he, d.split_kick, Pack.sum_apply]

lemma rem_spin :
    energyError d.p d.i d.n d.σ d.t z p.y p.q = d.remEnergy p z .spin := by
  unfold energyError remEnergy
  dsimp only
  rw [← I, d.split_energy, TrigonometricField.sum_apply, d.sum_edges, ← Finset.sum_sub_distrib]
  have level_eq (l) : d.src.load .spin l ((d.fiber p).pt z) = level d.p l ((d.t, z), p.y) := by
    rw [Source.load, liftQ_apply _ _ ((d.fiber p).dom z), Source.lv]
    rfl
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [residual, kinetic, pair_apply _ _ (d.add e),
    TrigonometricField.mul_apply, Source.u, level_eq]
  rfl

theorem energy_close [Moves] (hz : CentralZ z) (hr : w p.q d.I = 1) :
    ‖energyError d.p d.i d.n d.σ d.t z p.y p.q‖ ≤ cost d.S d.M ∧
    Close (Real.exp (-Ex.e) * cost d.S d.M)
      (energyError d.p d.i d.n d.σ d.t z p.y p.q)
      (energyError d.p d.i d.n d.σ d.t z p.floor.y p.floor.q) := by
  rw [rem_spin, rem_spin]
  refine ⟨d.rem_bound p hz hr, um_trans' (d.rem_close p hz hr) ?_⟩
  rw [rem_core d p]
  exact d.rem_close p.floor hz hr

end Play

end HarmonicTransfer.Coupling

end

end OAI.MathematicalPhysics.NavierStokes
