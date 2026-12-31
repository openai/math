module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Res.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPISign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastLeakCapsInterpolation

/-!
# Two-family bandwidth resolvents

Here we build:

* The `Still` filter (`makeLens`): constant thresholds, conormal
  lane, no transport, trivial metric on the row.
* The `Moving` filters (`makeResolver`) on the wave bundle: moving thresholds,
  full regularity, flexible metric to allow for transport.

Each fits the general sum-of-squares `Kit`: both use the same bracket argument
for the structure coefficients of normalized generators (`Warp`).
For Still the desired bandwidth output is now direct; we also get
uniformity in the thresholds by overspill.

For Moving we have to compare moving width with binary width (the
`Cells.Axes` definitions) at frozen thresholds. For this we:

* get global bandwidth at a very high width from moving width (`Puff.huge`);
* use locality and amplitude improvement letter by letter, near a halo,
  to get sharp bandwidth (`Puff.sharp`);
* also see that on a narrower band near a halo each moving letter
  saves a power on amplitudes (`Moving.kills`).

For both, having this connection with binary widths lets us use the
rejection property on narrow inputs (`Applied.reject`), as well as the
regularization property (`Applied.reg`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Res

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Plateau.Tac

open RM Micro Ultra Years
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section Bracket

theorem prod_deriv (s t : ESU → ℝ) (X Y : ESU → V 4)
    (ht : Cm ESU 1 t) (hy : Cm ESU 1 Y) (p : ESU) :
    vfDer (fun q => s q • X q) (fun q => t q • Y q) p =
      s p • t p • vfDer X Y p + s p • vfDer X t p • Y p := by
  simp only [vfDer, Ederiv, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frD_smul _ ht.cmAt hy.cmAt]
  module

theorem prod_bracket (s t : ESU → ℝ) (X Y : ESU → V 4)
    (hs : Cm ESU 1 s) (ht : Cm ESU 1 t)
    (hx : Cm ESU 1 X) (hy : Cm ESU 1 Y) (p : ESU) :
    vfBracket (fun q => s q • X q) (fun q => t q • Y q) p =
      s p • t p • vfBracket X Y p +
        s p • vfDer X t p • Y p - t p • vfDer Y s p • X p := by
  have g (c : ℝ) (v : V 4) : space (c • v) = c • space v := rfl
  have k (c : ℝ) (v : V 3) : vecT 0 (c • v) = c • vecT 0 v := by
    funext i
    cases i using Fin.cases
    · simp
    · rename_i i; fin_cases i <;> rfl
  unfold vfBracket
  rw [prod_deriv _ _ _ _ ht hy, prod_deriv _ _ _ _ hs hx, g, g, smul_cross3, cross3_smul, k, k]
  module

theorem dir_time (X : ESU → V 4) (f : ℝ → ℝ)
    (hf : Cm ESU 1 (fun p => f p.1)) (p : ESU) :
    vfDer X (fun p => f p.1) p = X p 0 * deriv f p.1 := by
  rcases p with ⟨t, x⟩
  rw [vfDer, Fin.sum_univ_succ, Ederiv_time hf.cmAt]
  simp only [Ederiv_space hf.cmAt, Qderiv, frD_const, mul_zero, Finset.sum_const_zero, add_zero,
    smul_eq_mul]

end Bracket

abbrev Key (d : Lane) := ZIdx ⊕ RegKey d

local instance : (d : Lane) → Fintype (RegKey d)
  | .F => inferInstanceAs (Fintype (Fin 4))
  | .T => inferInstanceAs (Fintype Omega)

def rootV (d : Lane) : Key d → ESU → V 4 := Sum.elim Z (regV d)

variable {d : Lane} {I : Type}

def pickAxis {α : Type} (l p : α) : Key d → α :=
  Sum.elim (fun _ => l) (fun _ => p)

def root (d : Lane) [Period] (i : Key d) : COp I I :=
  momOp (rootV d i)

theorem mix_eq [Period] (l p : ℝ) (i : Key d) :
    mixFamily (I := I) d l p i = (pickAxis l p i)⁻¹ • root d i := by
  rw [← Complex.coe_smul, Complex.ofReal_inv]
  cases i <;> rfl

variable [Request] [Design] [Scene]

section
variable [RoughAPI] [ZAPI]

theorem root_coeff (i : Key d) : Coeff faint 1 (rootV d i) := by
  cases i with
  | inl i => exact ZAPI.coeff i
  | inr i =>
    cases d
    · exact Coeff.const_std _
    · exact coeff_omegaV i

omit [Request] [Design] [Scene] in
theorem root_tangent (i : Key .T) : IsTangent (rootV .T i) := by
  cases i with
  | inl i => exact ZAPI.tangent i
  | inr i => exact isTangent_omegaV i

theorem ordinary_span (i j : Key d) :
    ∃ c : Hy (RegKey d → ESU → ℝ), (∀ k, Coeff faint 1 (c k)) ∧
      Ev (∀ p, vfBracket (rootV d i) (rootV d j) p = ∑ k, c k p • regV d k p) := by
  have h := (root_coeff i).bracket (root_coeff j)
  simp only [one_mul] at h
  cases d with
  | T =>
    refine h.omega_split ?_
    filter_upwards [(root_coeff i).cm 1, (root_coeff j).cm 1] with _ a b
    exact (root_tangent i).bracket (root_tangent j) a b
  | F =>
    refine ⟨_, fun k => h.apply k, .of_forall ?_⟩
    intro _ p
    funext j
    simp [regV, RegKey, Finset.sum_apply, Pi.single_apply]

end

/-- Variable thresholds and normalized rows. -/
structure Warp (d : Lane) where
  l : Hy (ℝ → ℝ)
  p : Hy (ℝ → ℝ)
  δ : Hy ℝ
  axes (t : Hy ℝ) : LargeAxes (l t) (p t)
  coeff (i : Key d) : OnTime δ (fun t => (pickAxis l p i t)⁻¹)
  log (i : Key d) : OnTime 1 (fun t =>
    pickAxis l p i t * deriv (fun s => (pickAxis l p i s)⁻¹) t)
  sm : δ ≺[faint] 1
  lo : 1 ≲[coarse] δ

namespace Warp

variable (w : Warp d)

def axis [UIdx] (i : Key d) : ℝ → ℝ := pickAxis w.l w.p i
def freq [UIdx] (i : Key d) : ESU → ℝ := fun p => (w.axis i p.1)⁻¹
def v [UIdx] (i : Key d) (p : ESU) : V 4 := w.freq i p • rootV d i p

theorem cheap (i : Key d) : Coeff faint w.δ (w.freq i) := w.coeff i

theorem nz (i : Key d) : Ev (∀ t, w.axis i t ≠ 0) := by
  refine ev_forall.mpr fun t => ?_
  cases i
  · exact (w.axes t).l_ne
  · exact (w.axes t).p_ne

variable [RoughAPI] [ZAPI]

theorem vc (i : Key d) : Coeff faint w.δ (w.v i) := by
  simpa only [mul_one] using! (w.cheap i).smul (root_coeff i)

/-- Spanned at cost δ. -/
def Span (F : Hy (ESU → V 4)) : Prop :=
  ∃ a : Hy (Key d → ESU → ℝ), (∀ k, Coeff faint w.δ (a k)) ∧
    Ev (∀ p, F p = ∑ k, a k p • w.v k p)

theorem ordinary (i j n : Key d)
    (h : ∀ [UIdx] p, w.freq i p * w.freq j p = w.freq n p * (w.p p.1)⁻¹) :
    w.Span (fun p => w.freq i p • w.freq j p • vfBracket (rootV d i) (rootV d j) p) := by
  obtain ⟨c, hc, e⟩ := ordinary_span i j
  refine ⟨Sum.elim (fun _ => 0) (fun k p => w.freq n p * c k p), ?_, ?_⟩
  · rintro (_|k)
    · exact Coeff.zero
    · simpa only [mul_one] using! (w.cheap n).mul (hc k)
  filter_upwards [e] with _ e p
  rw [smul_smul, h, e]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, zero_add, Finset.smul_sum, v, rootV, freq, axis, pickAxis]
  exact Finset.sum_congr rfl fun k _ => by module

theorem scaled (i j : Key d) :
    w.Span (fun p => w.freq i p • w.freq j p • vfBracket (rootV d i) (rootV d j) p) := by
  match i, j with
  | i, .inr _ => exact w.ordinary _ _ i (fun _ => rfl)
  | .inr _, .inl j => exact w.ordinary _ _ (.inl j) (fun _ => mul_comm ..)
  | .inl i, .inl j =>
    obtain ⟨c, e, hc⟩ := ZAPI.bracket i j
    refine ⟨Sum.elim (fun k p => w.freq (.inl i) p * c k p) (fun _ => 0), ?_, .of_forall ?_⟩
    · rintro (k|_)
      · simpa only [mul_one] using! (w.cheap (.inl i)).mul (hc k)
      · exact Coeff.zero
    · intro _ p
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero, add_zero, v, rootV, e, Finset.smul_sum, freq, axis, pickAxis]
      exact Finset.sum_congr rfl fun k _ => by module

def drift [UIdx] (i j : Key d) (p : ESU) : ℝ :=
  w.freq i p * (rootV d i p 0 * (w.axis j p.1 * deriv (fun t => (w.axis j t)⁻¹) p.1))

theorem drift_c (i j : Key d) : Coeff faint w.δ (w.drift i j) := by
  simpa only [mul_one] using! (w.cheap i).mul (((root_coeff i).apply 0).mul (w.log j))

omit [RoughAPI] [ZAPI] in
theorem drift_term (i j : Key d) :
    Ev (∀ p, w.drift i j p • w.v j p =
      w.freq i p • vfDer (rootV d i) (w.freq j) p • rootV d j p) := by
  filter_upwards [(w.cheap j).cm 1, w.nz j] with _ g h p
  unfold drift v
  unfold freq
  rw [dir_time _ (fun t => (w.axis j t)⁻¹) g, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, mul_assoc _ _ ((w.axis j p.1)⁻¹), mul_comm (w.axis j p.1),
    mul_assoc _ (w.axis j p.1), mul_inv_cancel₀ (h _), mul_one]

theorem bracket (i j : Key d) : w.Span (vfBracket (w.v i) (w.v j)) := by
  classical
  obtain ⟨a, ha, e⟩ := w.scaled i j
  refine ⟨fun k p => a k p + (if j = k then w.drift i j p else 0) -
      (if i = k then w.drift j i p else 0), fun k => ?_, ?_⟩
  · refine (Coeff.add (ha k) ?_).sub ?_
    · by_cases h : j = k
      · simpa only [ite_eq_left h] using w.drift_c i j
      · simp only [ite_eq_right h]; exact Coeff.zero
    · by_cases h : i = k
      · simpa only [ite_eq_left h] using w.drift_c j i
      · simp only [ite_eq_right h]; exact Coeff.zero
  · filter_upwards [e, (w.cheap i).cm 1, (w.cheap j).cm 1,
      (root_coeff i).cm 1, (root_coeff j).cm 1, w.drift_term i j, w.drift_term j i]
      with _ e hs ht hx hy r g p
    simp only [sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, r, g, ← e]
    exact prod_bracket _ _ _ _ hs ht hx hy p

end Warp

def Warp.kit [RoughAPI] [ZAPI] {ι : Type} [Fintype ι] (w : Warp d)
    (e : ι ≃ Key d)
    {G : Hy (ι → ι → COp I I)} (hg : Good G)
    (J : Hy (ι → COp I I)) (hj : ∀ i, Ev (momOp (w.v (e i)) = J i)) : Kit ι I where
  J := J
  G := G
  v i := w.v (e i)
  δ := w.δ
  mom := hj
  coeff i := w.vc (e i)
  bracket i j := by
    obtain ⟨a, ha, g⟩ := w.bracket (e i) (e j)
    refine ⟨fun k => a (e k), fun k => ha _, ?_⟩
    filter_upwards [g] with _ g p
    rw [g]
    exact (e.sum_comp (fun k => a k p • w.v k p)).symm
  good := hg
  small := w.sm
  enough := w.lo

section Widths

variable {l p l' p' δ : Hy ℝ}

theorem gap (a : Axes l p) (b : Axes l' p')
    (hl : l' ≺[faint] l) (hp : p' ≺[faint] p) (hd : δ ≺[faint] 1) :
    ∃ ε : Hy ℝ, ε ≺[faint] 1 ∧ ε ≐[coarse] 1 ∧ δ ≲[faint] ε ∧
      ∀ i : Key d, (pickAxis l p i)⁻¹ * pickAxis l' p' i ≲[faint] ε := by
  refine ⟨|δ|+|l⁻¹ * l'|+|p⁻¹ * p'|, ?_, ?_, by price [], ?_⟩
  · price [hl, hp, hd]
  · price [widen, a.l_hi, b.l_lo, hl, hp, hd]
  · rintro (_|_) <;> simp only [pickAxis, Sum.elim_inl, Sum.elim_inr] <;> price []

theorem root_bound [BandAPI] [Fintype I]
    {x : Hy (CField I)} (h : Band d l p x) (i : Key d)
    {a : Hy ℝ} (ha : a ≐[coarse] 1) (hb : OBall faint 1 x a) :
    OBall faint 1 (root d i x) (pickAxis l p i * a) := by
  have g := h.mix hb ha.2 [i]
  simp only [List.map_cons, List.map_nil, wordsOp_cons, wordsOp_nil, MatOp.mul_one, mix_eq] at g
  have e : Ev (pickAxis l p i ≠ 0) := by
    cases i
    · exact h.axes.l_ne
    · exact h.axes.p_ne
  refine (g.rsmul (.refl (pickAxis l p i))).congr ?_
  filter_upwards [e] with _ e
  rw [MatOp.smul_ap, smul_inv_smul₀ e]

end Widths

namespace Still

abbrev K := Key .T

open Classical in
def metric (i j : K) : COp I I := if i = j then 1 else 0

variable [Fintype I] [RoughAPI] [GalaxyAPI]

theorem goodMetric : Good (metric (I := I)) where
  smooth i j := by
    by_cases e : i = j
    · simpa only [metric, ite_eq_left e] using Smooth.one
    · simpa only [metric, ite_eq_right e] using Smooth.zero
  deep i j := by
    by_cases e : i = j
    · simpa only [metric, ite_eq_left e] using Deep.one
    · simpa only [metric, ite_eq_right e] using Deep.zero
  adj i j := by
    apply Ev.of_forall
    by_cases e : i = j
    · simp [metric, e]
    · simp [metric, e, Ne.symm e]
  positive := by
    classical
    refine ⟨1, ⟨.rfl, .rfl⟩, .of_forall one_pos, .of_forall ?_⟩
    intro _ x hx
    rw [one_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [metric, ite_eq_left rfl, MatOp.one_ap, (hx i).pair_self, Complex.ofReal_re]
    · intro j _ e
      simp [metric, Ne.symm e]
    · simp

variable {l p : Hy ℝ}

def warp (a : LargeAxes l p) : Warp .T where
  l _ := l
  p _ := p
  δ := |l⁻¹| + |p⁻¹|
  axes _ := a
  coeff i := by
    cases i <;> simp only [pickAxis, Sum.elim_inl, Sum.elim_inr] <;> exact Coeff.const (by price [])
  log i := by
    cases i <;>
      simp only [OnTime, pickAxis, Sum.elim_inl, Sum.elim_inr, deriv_const, mul_zero] <;> exact Coeff.zero
  sm := by price [a.l_big, a.p_big]
  lo := by price [a.l_big, a.l_hi]

variable [ZAPI]

def kit (a : LargeAxes l p) : Kit K I :=
  (warp a).kit (.refl _) goodMetric (mixFamily .T l p) (by
    intro i
    apply Ev.of_forall
    intro _
    rw [mix_eq, root, ← momOp_smul]
    cases i <;> rfl)

variable (a : LargeAxes l p) {Q : Hy (COp I I)}

omit [Fintype I] [RoughAPI] [ZAPI] [GalaxyAPI] in
theorem conorm {x : Hy (CField I)} {c : Hy ℝ}
    (h : Width faint c (regFamily .T p) x) (ax : Axes l p) :
    Conorm x := by
  exact fun n => (Width.word (D := omegaOp) h ax.p_ne n).fits

theorem smooths (h : Applied (kit a) 1 Q) {x : Hy (CField I)}
    (hb : OBall coarse 1 x 1) : Bw l p (x - Q x) := by
  obtain ⟨c, hc, hb⟩ := boost hb
  have reg := h.reg hb
  have ord := reg.reindex Sum.inr
  exact ⟨a.toAxes, conorm ord a.toAxes, c, hc.1, reg.reindex Sum.inl, ord⟩

theorem kills [BandAPI] (h : Applied (kit a) 1 Q)
    {x : Hy (CField I)} {l' p' : Hy ℝ} (hx : Bw l' p' x)
    (hl : l' ≺[faint] l) (hp : p' ≺[faint] p) : Moot (Q x) := by
  let k := kit (I := I) a
  obtain ⟨ε, sm, size, _, le⟩ := gap (d := .T) a.toAxes hx.axes hl hp k.small
  have t (i : K) : Ev (IsTangent (k.v i)) :=
    .of_forall ((root_tangent i).smul _)
  refine h.reject (show Pocket k .T (Bw l' p') ε from
    ⟨fun h => h.dom, fun i => ((k.coeff i).ready_momOp (t i)).congr (k.mom i),
      fun i j _ hy => hy.rough ((k.good.smooth i j).tt le_rfl) .rfl, ?_, ?_, sm, size⟩)
    hx hx.oball
  · intro i y hy
    refine (hy.mom ((k.coeff i).mono k.small.bound) (fun _ => t i)).congr ?_
    filter_upwards [k.mom i] with _ e
    rw [e]
  · intro i y b hy h hb
    have g := (root_bound hy i h hb).rsmul (.refl (pickAxis l p i)⁻¹)
    change OBall _ _ (mixFamily .T l p i y) _
    simp only [mix_eq, MatOp.smul_ap]
    exact g.trans (by simp only [← mul_assoc]; exact (le i).mul .rfl)

/-! ### Uniformity

We need one internal family for all thresholds. The condition of large
axes plays well with overspill because both largeness and polynomial
boundedness can be expressed as *unions* of internal conditions.
-/

def L [UIdx] (l p : ℝ) : COp I I :=
  quad (mixFamily .T l p) metric

def raw [UIdx] (n : ℕ) (l p : ℝ) : COp I I :=
  high n (Gal.inverse (1 + L l p))

variable (I)

def Test (n : Hy ℕ) : Prop :=
  ∀ l p : Hy ℝ, 1 ≺[faint] l → l ≲[coarse] 1 → 1 ≺[faint] p → p ≲[coarse] 1 →
    Receipt (I := I) (mixFamily .T l p) (L l p) 1 (raw n l p) n

omit [Fintype I] [RoughAPI] [GalaxyAPI] [ZAPI] in
theorem test_plateau : Plateau (Test I) := by
  unfold Test
  plateau [ResPlateau.faint_bound, ResPlateau.coarse_unbound, plateau_receipt]

def length : Hy ℕ := Classical.epsilon (α := Hy ℕ) (fun n : Hy ℕ => Ultra.Near Filter.atTop n ∧ Test I n)

variable {I}

open Classical in
def filterOp [UIdx] (l p : ℝ) : COp I I :=
  if Firm (raw (I := I) (length I) l p) then raw (length I) l p else 0

omit [Fintype I] [RoughAPI] [GalaxyAPI] [ZAPI] in
theorem filter_firm [UIdx] (l p : ℝ) : Firm (filterOp (I := I) l p) := by
  unfold filterOp
  split
  · assumption
  · exact ⟨MatOp.dag_zero, MMaps.zero, by simp⟩

variable [Sparse] [SymbolAPI] [RadialAPI] [BaseAPI]

theorem length_test : Ultra.Near Filter.atTop (length I) ∧ Test I (length I) := by
  refine Classical.epsilon_spec ((test_plateau I).overspill
    (Filter.Frequently.of_forall fun n l p hl hl' hp hp' => ?_))
  have a : LargeAxes l p := ⟨⟨hl.bound, hl', hp.bound, hp'⟩, hl, hp⟩
  exact (kit a).receipt (.one Full.testDom) (fun _ => .of_forall (by simp)) (fun _ _ => .of_forall (by simp)) n

theorem large :
    ∃ Q : Hy (COp I I), Applied (kit a) 1 Q ∧ Ev (Q = filterOp l p) := by
  obtain ⟨b, t⟩ := length_test (I := I)
  have h := applied (k := kit a) (t l p a.l_big a.l_hi a.p_big a.p_hi) b
  refine ⟨_, h, ?_⟩
  filter_upwards [h.firm] with _ f
  rw [filterOp, ite_eq_left f]

end Still

@[instance_reducible] def makeLens : Lens where
  lens l p := Still.filterOp l p

theorem makeLensAPI [Sparse] [SymbolAPI] [RadialAPI] [BaseAPI] [RoughAPI] [GalaxyAPI]
    [BandAPI] [ZAPI] : @LensAPI _ _ _ makeLens := by
  let := makeLens
  refine ⟨.of_forall (fun l p => (Still.filter_firm l p).bd),
    .of_forall (fun l p => (Still.filter_firm l p).adj), ?_, ?_, ?_⟩
  · intro I _ l p a
    obtain ⟨_, h, e⟩ := Still.large (I := I) a
    exact h.deep.congr e
  · intro I _ l p a x hb
    obtain ⟨_, h, e⟩ := Still.large (I := I) a
    refine (Still.smooths a h hb).congr ?_
    filter_upwards [e] with _ e
    rw [e]
    rfl
  · intro I _ l p a x _ _ hx hl hp
    obtain ⟨_, h, e⟩ := Still.large (I := I) a
    refine (Still.kills a h hx hl hp).congr ?_
    filter_upwards [e] with _ e
    rw [e]
    rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Leak.Res.makeLens SmoothBranching.ADS.Leak.Res.makeLensAPI

namespace Warp

def ceiling [UIdx] : ℝ := m ^ (-3 : ℝ)

theorem ceiling_lo : 1 ≲[faint] ceiling := by unfold ceiling; price []
private theorem huge : Huge 0 m⁻¹ := by
  intro t ht
  obtain ⟨r, e⟩ := std_zero_iff.mp ht
  price [e]

theorem ceiling_hi : ceiling ≲[coarse] 1 := by unfold ceiling; price [huge.same_poly]
theorem toll_small : toll ≺[faint] 1 := by unfold toll N; price [zed_pos, alpha_pos, huge.one_strict]
theorem toll_lo : 1 ≲[coarse] toll := by unfold toll N; price [huge.same_poly]

abbrev K := Key .F

variable [Fintype I] [RoughAPI]
variable (w : Warp .F)
variable {x y : Hy (CField I)} {A B : Hy ℝ}

/-- Wind-dependent normalized row. -/
def row [UIdx] (i : K) : COp I I := momOp (w.v i)

/-- Global width in the moving thresholds, with a given amplitude. -/
structure Puff (A : Hy ℝ) (x : Hy (CField I)) : Prop where
  full : Full x
  width : Width faint A w.row x

variable {w}

theorem Puff.smul {c : Hy ℝ} (h : w.Puff A x) (size : c * A ≲[faint] B) : w.Puff B (c • x) := by
  simp only [← Complex.coe_smul]
  refine ⟨h.full.smul _, (h.width.smul (show ‖(c:ℂ)‖ ≲[faint] c from ?_)).trans size⟩
  simp only [Complex.norm_real, Real.norm_eq_abs]
  price []

variable (w) [ZAPI]

theorem row_ready (i : K) : Ready Full Full (w.row (I := I) i) :=
  (w.vc i).smooth_momOp.ready

variable {w}

theorem Puff.next (h : w.Puff A x) (i : K) : w.Puff A (w.row i x) :=
  ⟨(w.row_ready i).ap h.full, h.width.next_letter w.row_ready h.full i⟩

theorem Puff.op {T : Hy (COp I I)} (h : w.Puff A x) (t : Smooth faint B 0 T) :
    w.Puff (B * A) (T x) := by
  refine ⟨t.ready.ap h.full, fun l => ?_⟩
  induction l using List.reverseRecOn generalizing x T with
  | nil => simpa using t.shift.l2.ap h.width.ball
  | append_singleton l i ih =>
    have f := t.comm_momOp ((w.vc i).mono w.sm.bound)
    simp only [one_mul] at f
    refine ((ih h f).add (ih (h.next i) t)).congr ?_
    filter_upwards [(w.row_ready i).mul_ap t.ready h.full, t.ready.mul_ap (w.row_ready i) h.full,
      wordsOp_append_ap Full.testDom w.row_ready l [i] (t.ready.ap h.full)] with _ a b c
    rw [← map_add, MatOp.sub_ap, ← row, a, b, sub_add_cancel, c]
    simp

variable [SymbolAPI]

omit [ZAPI] in
theorem replace_letter {a : Hy (ℝ → ℝ)} {v u : Hy (ESU → V 4)}
    (ha : OnTime A a) (hv : Coeff faint 1 v) (e : Ev (∀ p, u p = a p.1 • v p)) (hx : Full x) :
    ∃ T : Hy (COp I I), Smooth faint A 0 T ∧
      Ev (momOp u x = clockMul a (momOp v x) + T x) := by
  have g := substitute (I := I) (fun _ : Unit => ha) (fun _ => hv)
    (w := u) (by simpa only [Fintype.sum_unique])
  simp only [mul_one, Fintype.sum_unique] at g
  refine ⟨_, g, ?_⟩
  filter_upwards [ha.ofReal.smooth_scalarOp.ready.mul_ap hv.smooth_momOp.ready hx] with _ f
  rw [MatOp.sub_ap, pick, f, clockMul, add_sub_cancel]

variable (w)

def factor [UIdx] (i : K) (t : ℝ) : ℝ := (w.axis i t)⁻¹

theorem replace (i : K) (hx : Full x) :
    ∃ T : Hy (COp I I), Smooth faint w.δ 0 T ∧
      Ev (w.row i x = clockMul (w.factor i) (root .F i x) + T x) :=
  replace_letter (w.coeff i) (root_coeff i) (.of_forall fun _ => rfl) hx

structure Drift : Prop where
  forward (i : K) : Drifting (w.axis i)
  backward (i : K) : Drifting (w.factor i)

variable {w}

/-- Global cost of the unscaled rows. -/
theorem Puff.crude (h : w.Puff A x) (hw : w.Drift) (i : K) :
    w.Puff (ceiling * A) (root .F i x) := by
  have a := (hw.forward i).coeff
  obtain ⟨T, t, e⟩ := replace_letter a ((w.vc i).mono w.sm.bound) (u := rootV .F i) (by
    filter_upwards [w.nz i] with _ n p
    rw [v, freq, smul_inv_smul₀ (n _)]) h.full
  have q := ((h.next i).op a.ofReal.smooth_scalarOp).width.add (h.op t).width
  exact ⟨(root_coeff i).smooth_momOp.ready.ap h.full, q.congr (e.mono fun e => e.symm)⟩

omit [SymbolAPI] in
theorem stable_band (P : Hy (CField I) → Prop) {l p : Hy ℝ}
    (a : Axes l p) (hA : A ≲[coarse] 1)
    (full : ∀ y : Hy (CField I), P y → Full y)
    (amp : ∀ y : Hy (CField I), P y → OBall faint 1 y A)
    (stable : ∀ y : Hy (CField I), P y → ∀ i : K, P ((pickAxis l p i)⁻¹ • root .F i y))
    (h : P x) : FullBw l p x := by
  suffices u : Width faint A (mixFamily .F l p) x from
    ⟨a, full x h, A, hA, u.reindex Sum.inl, u.reindex Sum.inr⟩
  have r (i : K) : Ready Full Full (mixFamily (I := I) .F l p i) := by
    simp only [mix_eq]
    exact (root_coeff i).smooth_momOp.ready.rsmul _
  intro s
  induction s using List.reverseRecOn generalizing x with
  | nil => simpa using amp x h
  | append_singleton s i ih =>
    refine (ih (stable _ h i)).congr ?_
    filter_upwards [wordsOp_append_ap Full.testDom r s [i] (full x h)] with _ e
    rw [e]
    simp [mix_eq, MatOp.smul_ap]

theorem Puff.huge (h : w.Puff A x) (hw : w.Drift) (ha : A ≲[coarse] 1) :
    FullBw ceiling ceiling x :=
  stable_band (w.Puff A) ⟨ceiling_lo, ceiling_hi, ceiling_lo, ceiling_hi⟩ ha
    (fun _ g => g.full) (fun _ g => g.width.ball)
    (fun _ g i => (g.crude hw i).smul (by
      cases i <;> simp only [pickAxis, Sum.elim_inl, Sum.elim_inr] <;> price [])) h

variable {i : HPane}

omit [Fintype I] [RoughAPI] [SymbolAPI] [ZAPI] in
theorem negligible (h : Moot x) (a : 1 ≲[coarse] A) : OBall faint 1 x A := by
  obtain ⟨b, f, le⟩ := h
  refine ⟨b, f, ?_⟩
  rcases le with e | e <;> price [e, a, widen]

omit [SymbolAPI] [ZAPI] in
theorem lift_drop [Pace] [RatioAPI] {f : Hy (ℝ → ℝ)} (t : Drifting f)
    (hb : OBall coarse 1 x 1) (h : Around x i) (a : 1 ≲[coarse] A) :
    OBall faint 1 (clockMul f x) A ↔ OBall faint 1 (f (mark i) • x) A := by
  constructor <;> intro g
  · have q := (t.rim_neg i).ofReal.smooth_scalarOp.shift.l2.ap g
    simp only [one_mul] at q
    simpa only [clockMul, Complex.coe_smul, sub_sub_cancel] using
      q.sub (negligible (RatioAPI.rim_off t hb h) a)
  · have q := (t.rim_pos i).ofReal.smooth_scalarOp.shift.l2.ap g
    simp only [one_mul, ← Complex.coe_smul, map_smul] at q
    simpa only [clockMul, Complex.coe_smul, sub_add_cancel] using
      (negligible (RatioAPI.rim_on t hb h) a).add q

variable [GalaxyAPI] [BaseAPI] [BrightSky] [BandAPI]
variable {l p : Hy ℝ}

omit [SymbolAPI] [ZAPI] in
theorem next_band (h : FullBw l p x) (g : Around x i) {v : Hy (ESU → V 4)}
    (t : Coeff faint 1 v) : FullBw l p (momOp v x) ∧ Around (momOp v x) i := by
  refine ⟨h.rough t.rough_momOp .rfl, g.op_high (a := .F) (r := 1) (s := 2)
    (deep_mom t) ?_ ?_ (by norm_num) (by norm_num)⟩
  · simpa only [Lane.wt_zero] using
      (t.smooth_momOp.shift.omb (t := 0) (s := 1) (by norm_num)).mono widen
  obtain ⟨A, a, b⟩ := boost h.oball
  have q := (h.sob b a.2 2).mono widen
  norm_num at q
  exact q.trans (by price [a, h.axes.p_hi])

variable [Pace] [RatioAPI]

/-- Interchange the moving and frozen row for amplitude bounds. -/
theorem freeze (hw : w.Drift) (j : K) (h : FullBw l p x) (g : Around x i)
    (hb : OBall faint 1 x B) (a : 1 ≲[coarse] A) (floor : w.δ * B ≲[faint] A) :
    OBall faint 1 (w.row j x) A ↔
      OBall faint 1 ((pickAxis (w.l (mark i)) (w.p (mark i)) j)⁻¹ • root .F j x) A := by
  have eq : ∀ [UIdx], (pickAxis (w.l (mark i)) (w.p (mark i)) j)⁻¹ = w.factor j (mark i) := by
    cases j <;> exact rfl
  simp only [eq, root]
  obtain ⟨band, around⟩ := next_band h g (root_coeff j)
  rw [← lift_drop (hw.backward j) band.oball around a]
  obtain ⟨_, t, e⟩ := w.replace j h.full
  have z := (t.shift.l2.ap hb).trans floor
  exact ⟨fun q => (q.sub z).congr (e.mono fun u => sub_eq_of_eq_add u),
    fun q => (q.add z).congr (e.mono fun u => u.symm)⟩

/-- Frozen bandwidth from moving width. Global costs would only give
a very wide band; here we localize and interpolate at each letter. -/
theorem Puff.sharp (hx : w.Puff A x) (hw : w.Drift) (a : A ≐[coarse] 1) (g : Around x i) :
    FullBw (w.l (mark i)) (w.p (mark i)) x := by
  have ax := (w.axes (mark i)).toAxes
  refine stable_band (fun y => w.Puff A y ∧ Around y i) ax a.1 (fun _ h => h.1.full)
    (fun _ h => h.1.width.ball) ?_ ⟨hx, g⟩
  rintro y ⟨h, k⟩ j
  have cheap : (pickAxis (w.l (mark i)) (w.p (mark i)) j)⁻¹ ≲[faint] 1 := by
    cases j <;> simp only [pickAxis, Sum.elim_inl, Sum.elim_inr] <;> price [ax.l_lo, ax.p_lo]
  have big := h.huge hw a.1
  have fine := (freeze hw j big k h.width.ball a.2 (by price [w.sm])).mp (h.width.letter j)
  have crude := (h.crude hw j).smul (cheap.mul_left .rfl)
  refine ⟨⟨crude.full, crude.width.restore Full.testDom w.row_ready
    (fun _ => .of_forall (dag_momOp _)) crude.full (by price [ceiling_hi, a]) fine a.2⟩, ?_⟩
  exact (next_band big k (root_coeff j)).2.smul_real (cheap.mono widen)

end Warp

namespace Moving

variable [Pace] [Span] [GoodSpan] [RatioAPI]
variable (s : SeasonSlot) (a : Slide)

def warp : Warp .F where
  l := axle s a
  p := wheel s a
  δ := toll
  axes := RatioAPI.axes s a
  coeff i := by
    cases i
    · exact RatioAPI.axle_coeff s a
    · exact RatioAPI.wheel_coeff s a
  log i := by
    cases i
    · exact RatioAPI.axle_log s a
    · exact RatioAPI.wheel_log s a
  sm := Warp.toll_small
  lo := Warp.toll_lo

theorem drift : (warp s a).Drift where
  forward i := by
    cases i
    · exact RatioAPI.axle_flow s a
    · exact RatioAPI.wheel_flow s a
  backward i := by
    cases i
    · exact RatioAPI.axle_inv s a
    · exact RatioAPI.wheel_inv s a

def index : RayRow ≃ Key .F := RayRow.index

theorem axle_row [UIdx] (i : RayRow) : J s a i = (warp s a).row (index i) := by
  unfold J Warp.row index
  congr 1
  funext p
  rw [RayRow.v]
  cases RayRow.index i <;> rfl

variable [RoughAPI] [ZAPI]
variable {G : Hy (RayRow → RayRow → COp WaveIx WaveIx)} (g : Good G)

def kit : Kit RayRow WaveIx :=
  (warp s a).kit index g (J s a) (fun i => .of_forall (axle_row s a i).symm)

variable [SymbolAPI] [GalaxyAPI] [BaseAPI] [BrightSky] [BandAPI]
variable {Q : Hy (COp WaveIx WaveIx)} {x : Hy Wave} {i : HPane}

theorem smooths (h : Applied (kit s a g) senseOp Q)
    (hx : Full x) (hb : OBall coarse 1 x 1) (hi : Around x i) : Fine s a i (x - Q x) := by
  obtain ⟨A, hA, hb'⟩ := boost hb
  have r := (h.reg hb').reindex index.symm
  change Width _ _ (fun j => J s a (index.symm j)) _ at r
  simp only [axle_row, Equiv.apply_symm_apply] at r
  refine Warp.Puff.sharp ⟨h.full hx, r⟩ (drift s a) hA (hi.sub (hi.op h.deep ?_ hb))
  simpa using (h.ob 0).mono widen

theorem kills (h : Applied (kit s a g) senseOp Q) {a' : Slide} (lt : a' < a)
    (hx : Fine s a' i x) (hi : Around x i) : Moot (Q x) := by
  let k := kit s a g
  let w := warp s a
  obtain ⟨ε, sm, size, δ, le⟩ := gap (d := .F) (w.axes (mark i)).toAxes hx.axes
    (RatioAPI.axle_lt s lt _) (RatioAPI.wheel_lt s lt _) w.sm
  refine h.reject (show Pocket k .F (fun y => Fine s a' i y ∧ Around y i) ε from
    ⟨fun h => h.1.full, k.readyJ, ?_, ?_, ?_, sm, size⟩) ⟨hx, hi⟩ hx.oball
  · rintro j n _ ⟨b, f⟩
    exact ⟨b.rough₁ (g.smooth ..).rough,
      f.op (g.deep j n) ((g.smooth ..).shift.l2.mono widen) b.oball⟩
  · rintro j y ⟨b, f⟩
    change Fine _ _ _ (J s a j y) ∧ Around (J s a j y) _
    simp only [axle_row]
    exact Warp.next_band b f ((w.vc _).mono w.sm.bound)
  · rintro j y A ⟨b, f⟩ aB hb
    change OBall _ _ (J s a j y) _
    simp only [axle_row]
    refine (Warp.freeze (drift s a) _ b f hb (by price [size, aB]) (δ.mul .rfl)).mpr ?_
    refine ((root_bound b (index j) aB hb).rsmul .rfl).trans ?_
    simp only [← mul_assoc]
    exact (le _).mul .rfl

theorem filtered (h : Applied (kit s a g) senseOp Q) : Filtered s a Q where
  adj := h.firm.mono fun t => t.adj
  qpos hx := by
    filter_upwards [h.firm, hx] with _ t x
    exact t.positive _ x
  ob := h.ob
  deep := h.deep
  comm_S := h.comm
  smooths := smooths s a g h
  kills := kills s a g h

end Moving

open Moving

theorem makeResolver [Sparse] [GalaxyAPI] [SymbolAPI] [RadialAPI] [JointAPI]
    [BaseAPI] [RoughAPI] [BrightSky] [Pace] [RatioAPI] [ZAPI] [BandAPI] :
    ResolverAPI where
  run s a _ g comm := by
    let k := kit s a g
    refine ⟨k.R, k.spec, ?_⟩
    have p : Plateau (fun n : Hy ℕ => Receipt k.J k.L senseOp (high n k.R) n) :=
      by plateau [plateau_receipt]
    have h (i) : Ev (senseOp ⊚ k.J i = k.J i ⊚ senseOp) := by
      let T := senseDiag fun s => s.val
      filter_upwards [(k.coeff i).mom_comm_matrix (.const_std T), k.mom i] with _ c e
      have z : vfDer (k.v i) (fun _ => T) = 0 := by funext p; simp [vfDer, Ederiv, frD_const]
      rw [z, map_zero, smul_zero, e] at c
      rw [senseOp_matrixOp]
      exact (sub_eq_zero.mp c).symm
    obtain ⟨b, t, g'⟩ := ResPlateau.overspill_segment p
      (k.receipt (principal_senseOp faint).smooth.ready h comm)
    exact ⟨b, t, fun n hn le => filtered s a g (applied (g' n le) hn)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Res.makeResolver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Res
