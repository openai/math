module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignPolarity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Homogeneous symbols to symbol estimates

`UnitGrade` is homogeneity of class k, with uniform estimates on
the unit cosphere. Thus also symbol estimates through k
(`UnitGrade.jet`, etc). `HTends.unitGrade`, `HPath.unitGrade` provide
`UnitGrade` by compactness.

Also: arithmetic for exterior and clean symbols (for `requant`),
and `sdiag` and matrix lemmas for `SymOn`, `HighBd`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastC
sb_fix_matrix

section
open SmoothBranching.Extensions

variable {n k : ℕ} {b : Budget} {m : ℝ}
variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

def UnitGrade (b : Budget) (k : ℕ) (m : ℝ) (a : Hy (PS n → E)) : Prop :=
  Ev (HClass k m a) ∧
    ∀ z : Hy (PS n), Ev (rad z.2 = 1) → JetAt b k 1 a z

variable {a : Hy (PS n → E)}

/-! ## Japanese bracket vs frequency radius -/

lemma brk_sq_rad (ξ : V n) : brk ξ ^ 2 = 1 + rad ξ ^ 2 := by
  rw [brk_sq, rad_sq, dotProduct]
  simp only [sq]

lemma rad_le_brk (ξ : V n) : rad ξ ≤ brk ξ :=
  (sq_le_sq₀ (rad_nonneg _) (brk_nonneg _)).mp <| by
    rw [brk_sq_rad]; exact le_add_of_nonneg_left zero_le_one

lemma brk_le_one_add_rad (ξ : V n) : brk ξ ≤ 1 + rad ξ :=
  (sq_le_sq₀ (brk_nonneg _) (add_nonneg zero_le_one (rad_nonneg _))).mp <| by
    rw [brk_sq_rad, add_sq, one_pow, mul_one]
    exact add_le_add_left (le_add_of_nonneg_right (mul_nonneg (by norm_num) (rad_nonneg _))) _

variable {ξ : Hy (V n)}

lemma rad_high (h : 1 ≺[b] brk ξ) : 1 ≺[b] rad ξ := by
  intro h'
  have l : Ev (brk ξ ≤ 1 + rad ξ) := .of_forall (brk_le_one_add_rad _)
  exact h (by ugrow [h', l, brk_ev ξ])

lemma rad_gt_high (h : 1 ≺[b] brk ξ) (r : ℝ) : Ev (r < rad ξ) := by
  have l : Ev (0 ≤ rad ξ) := .of_forall (rad_nonneg _)
  ugrow [rad_high h, l]

lemma freqExterior_high {z : Hy (PS n)} (hz : 1 ≺[b] brk z.2) :
    Ev (z ∈ freqExterior n) :=
  rad_gt_high hz 1

lemma freq_ne_high (h : 1 ≺[b] brk ξ) : Ev (ξ ≠ 0) :=
  (rad_gt_high h 0).mono fun h => rad_eq_zero.not.mp h.ne'

lemma rad_brk_same (h : 1 ≲[b] rad ξ) : rad ξ ≐[b] brk ξ := by
  constructor
  · exact .of_le (.of_forall (rad_nonneg _)) (.of_forall (rad_le_brk _))
  · have l : Ev (brk ξ ≤ 1 + rad ξ) := .of_forall (brk_le_one_add_rad _)
    ugrow [l, h, brk_ev ξ]

lemma rad_brk_pow (h : 1 ≲[b] rad ξ) (m : ℝ) :
    rad ξ ^ m ≐[b] brk ξ ^ m := by
  have hn : Ev (0 ≤ rad ξ) := .of_forall (rad_nonneg _)
  exact rpow_same (rad_brk_same h) (by ugrow [h, hn]) (brk_ev _) m

/-! ## Scale to unit -/

namespace UnitGrade

lemma order (ha : UnitGrade b k m a) {l} (h : m = l) : UnitGrade b k l a := h ▸ ha

lemma of_le (ha : UnitGrade b k m a) {k'} (h : k' ≤ k) :
    UnitGrade b k' m a :=
  ⟨ha.1.mono fun g => g.of_le h, fun _ hz => (ha.2 _ hz).of_le (.of_forall h)⟩

lemma mono_budget (ha : UnitGrade b k m a) {b'} (h : b ≤ b') :
    UnitGrade b' k m a :=
  ⟨ha.1, fun _ hz => (ha.2 _ hz).mono_budget h⟩

lemma test (ha : UnitGrade b k m a) {w : Hy (F → PS n)} {u : Hy F}
    (hu : Ev ((w u).2 ≠ 0))
    (hx : JetAt b k 1 (fun v => (w v).1 - (w u).1) u)
    (hξ : JetAt b k (rad (w u).2) (fun v => (w v).2 - (w u).2) u) :
    JetAt b k (rad (w u).2 ^ m) (fun v => a (w v)) u := by
  let r : Hy ℝ := rad (w u).2
  have hr : Ev (0 < r) :=
    hu.mono fun h => (rad_nonneg _).lt_of_ne' (rad_eq_zero.not.mpr h)
  let g : Hy (F → PS n) := fun v => dilPhase r⁻¹ (w v)
  have gu : Ev (rad (g u).2 = 1) := hr.mono fun h => by
    change rad (r⁻¹ • (w u).2) = _
    rw [rad_smul, abs_of_pos (inv_pos_of_pos h)]
    exact inv_mul_cancel₀ h.ne'
  have gj : JetAt b k 1 (fun v => g v - g u) u := by
    simp only [g, dilPhase, Prod.mk_sub_mk, ← smul_sub]
    exact hx.prodMk ((hξ.const_smul (.refl (x := r⁻¹))).mono (by ugrow [hr]))
  have hj := ((ha.2 _ gu).comp_centered gj (.const k)).const_smul
    (show r ^ m ≲[b] r ^ m from .rfl)
  simp only [mul_one] at hj
  apply hj.congr
  filter_upwards [ha.1, gj.cd, gu, hr] with i h hd he hr
  have hc : ContinuousAt g u := by
    simpa only [sub_add_cancel] using hd.continuousAt.add_const (g u)
  refine (hc.snd.eventually_ne (rad_eq_zero.not.mp (ne_zero_of_eq_one he))).mono ?_
  intro v hv
  simpa only [g, ← dilPhase_mul, mul_inv_cancel₀ hr.ne', dilPhase_one] using h.dil hv hr

lemma val (ha : UnitGrade b k m a) {z : Hy (PS n)} (hz : Ev (z.2 ≠ 0)) :
    ‖a z‖ ≲[b] rad z.2 ^ m :=
  (ha.test (w := fun _ : ℝ => z) (u := 0) hz
    (by simp only [sub_self]; exact .zero)
    (by simp only [sub_self]; exact .zero)).val

lemma phase (ha : UnitGrade b k m a) :
    SymOn b False (fun z => 1 ≲[b] rad z.2) 1 0 m k a := by
  refine .of_nat False.elim fun z hz => ?_
  have i : JetAt b k 1 (fun v : PS n => v) 0 := .id (.const _)
  refine (ha.test ?_ ?_ ?_).mono ?_
  all_goals simp only [symZoom_zero]
  · exact (show Ev (rad z.2 ≠ 0) by ugrow [hz]).mono fun h => rad_eq_zero.not.mp h
  · simpa only [symZoom, zoom, neg_zero, Real.rpow_zero, one_smul,
      add_sub_cancel_left] using i.fst
  · simpa only [symZoom, zoom, Real.rpow_one, add_sub_cancel_left, mul_one]
      using i.snd.const_smul (rad_brk_same hz).2
  · exact (rad_brk_pow hz _).1

lemma jet (ha : UnitGrade b k m a) : HighJet b 1 0 m k a :=
  ha.phase.restrict id fun _ h => by ugrow [rad_high h]

end UnitGrade

lemma freq_ne_exterior {ξ : V n} (h : 1 < rad ξ) : ξ ≠ 0 :=
  rad_eq_zero.not.mp (zero_lt_one.trans h).ne'

lemma isOpen_freqExterior : IsOpen (freqExterior n) :=
  isOpen_lt continuous_const (continuous_rad.comp continuous_snd)

lemma UnitGrade.exterior (ha : UnitGrade b k m a) : ExteriorSym b m a where
  cont := ha.1.mono fun h _ hz => (h.cd (freq_ne_exterior hz)).continuousAt.continuousWithinAt
  per := ha.1.mono fun h ξ hξ x => h.deck (z := (x, ξ)) (freq_ne_exterior hξ)
  bd _ hz := (ha.val (hz.mono fun h => freq_ne_exterior h)).trans
    (rad_brk_pow (.of_le (.of_forall zero_le_one) (hz.mono fun h => le_of_lt h)) _).1

/-! ## From qualitative regularity -/

lemma jetAt_of_tendsCAt {f : Hy (E → F)} {f₀ : E → F} {x : Hy E} {x₀ : E}
    (h : TendsCAt k uf @f f₀ x₀) (hx : Near (𝓝 x₀) x) :
    JetAt b k 1 f x := by
  let R := jnorm k f₀ x₀ + 1
  have hn := tendsto_id.prodMk hx.tendsto
  have hj : Ev (∀ i ∈ Iic k, ‖iteratedFDeriv ℝ i f x‖ ≤ R) :=
    (finite_Iic k).eventually_all.mpr fun i hi =>
      ((h.tendsto_jet i (Nat.cast_le.mpr hi)).norm.comp hn).eventually
        (ge_mem_nhds ((jnorm_le_iff.mp le_rfl i hi).trans_lt (lt_add_one _)))
  apply JetAt.of_bound (.const R)
  exact (hn.eventually (h.eventually_contDiffAt le_rfl (by simp))).and
    (hj.mono fun g => jnorm_le_iff.mpr g)

lemma exists_near_deckPhase_unit {z : Hy (PS n)} (hz : Ev (rad z.2 = 1)) :
    ∃ (i : Hy (Λ n)) (y : PS n), rad y.2 = 1 ∧ Near (𝓝 y) (deckPhase i z) := by
  obtain ⟨i, hi⟩ := ev_exists.mp (.of_forall (exists_norm_add_grid_le z.1))
  let v : Hy (PS n) := deckPhase i z
  have hv : Ev (v ∈ Metric.closedBall 0 1) := by
    filter_upwards [hi, hz] with j hi hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (hi.trans (by norm_num)) ((norm_le_rad _).trans hz.le)

  obtain ⟨y, _, hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds
    (ultra.map @v) (le_principal_iff.mpr hv)
  exact ⟨i, y, (isClosed_eq (continuous_rad.comp continuous_snd)
    continuous_const).mem_of_tendsto (show Tendsto @v uf (𝓝 y) from hy) hz, hy⟩

lemma HTends.unitGrade {a₀ : PS n → E} (ha : HTends uf k m @a a₀) :
    UnitGrade Budget.base k m a := by
  refine ⟨ha.eventually, fun z hz => ?_⟩
  obtain ⟨i, y, hy, he⟩ := exists_near_deckPhase_unit hz
  have hn := rad_eq_zero.not.mp (ne_zero_of_eq_one hy)
  have de (z : PS n) (i : Λ n) : deckPhase i z = (grid i, 0) + z :=
    Prod.ext (add_comm _ _) (zero_add _).symm
  simp only [de] at he
  refine ((jetAt_of_tendsCAt (ha.tends hn) he).comp_add_left _).congr ?_
  filter_upwards [hz, ha.eventually] with j hz g
  exact (continuousAt_snd.eventually_ne (rad_eq_zero.not.mp (ne_zero_of_eq_one hz))).mono
    fun x hx => (g.deck hx i).symm.trans (congrArg a (de x i))

lemma HClass.unitGrade {f : PS n → E} (hf : HClass k m f) :
    UnitGrade Budget.base k m f :=
  hf.fixed.unitGrade

lemma HPath.htends {T : Set ℝ} {f : ℝ → PS n → E} (hf : HPath T k m f)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀))
    (ht₀ : t₀ ∈ T) (he : ∀ᶠ i in l, t i ∈ T) :
    HTends l k m (fun i => f (t i)) (f t₀) :=
  ⟨hf.slice ht₀, he.mono fun _ h => hf.slice h, fun hz =>
    ((tendsCAt_const ht).prodMk contDiffAt_id.tendsCAt).andThen
      (hf.cd ht₀ hz).tendsCAt⟩

lemma HPath.unitGrade {T : Set ℝ} {f : ℝ → PS n → E} (hf : HPath T k m f)
    (hT : IsCompact T) {t : Hy ℝ} (ht : Ev (t ∈ T)) :
    UnitGrade Budget.base k m (f t) := by
  obtain ⟨t₀, ht₀, hn⟩ := hT.ultrafilter_le_nhds (ultra.map @t) (le_principal_iff.mpr ht)
  exact (hf.htends (show Tendsto @t uf _ from hn) ht₀ ht).unitGrade

/-! ## UnitGrade arithmetic -/

namespace UnitGrade

lemma of_hClass {f : PS n → E} (hf : HClass k m f) :
    UnitGrade b k m f :=
  hf.unitGrade.mono_budget b.base_le

protected lemma zero : UnitGrade (n := n) b k m (fun _ => (0 : E)) :=
  of_hClass .zero

protected lemma const (x : E) : UnitGrade (n := n) b k 0 (fun _ => x) :=
  of_hClass (.const x)

protected lemma freqRad (m : ℝ) : UnitGrade (n := n) b k m (freqRad m) :=
  of_hClass (.freqRad m)

variable {c : Hy (PS n → E)} {l : ℝ}

lemma map (ha : UnitGrade b k m a) (L : E →L[ℝ] F) :
    UnitGrade b k m (fun z => L (a z)) :=
  ⟨ha.1.mono fun h => h.map L, fun _ hz => (ha.2 _ hz).map L⟩

protected lemma add (ha : UnitGrade b k m a) (hc : UnitGrade b k m c) :
    UnitGrade b k m (fun z => a z + c z) :=
  ⟨(ha.1.and hc.1).mono fun h => h.1.add h.2, fun _ hz => (ha.2 _ hz).add (hc.2 _ hz)⟩

protected lemma sub (ha : UnitGrade b k m a) (hc : UnitGrade b k m c) :
    UnitGrade b k m (fun z => a z - c z) :=
  ⟨(ha.1.and hc.1).mono fun h => h.1.sub h.2, fun _ hz => (ha.2 _ hz).sub (hc.2 _ hz)⟩

protected lemma neg (ha : UnitGrade b k m a) : UnitGrade b k m (fun z => -a z) :=
  ha.map (-.id ℝ E)

lemma bilinear {f : Hy (PS n → F)}
    (ha : UnitGrade b k m a) (hf : UnitGrade b k l f) (L : E →L[ℝ] F →L[ℝ] G) :
    UnitGrade b k (m+l) (fun z => L (a z) (f z)) :=
  ⟨(ha.1.and hf.1).mono fun h => h.1.bilinear h.2 L, fun _ hz => by
    simpa only [mul_one] using (ha.2 _ hz).bilinear L (hf.2 _ hz) (.const _)⟩

protected lemma sum {ι : Type*} {s : Finset ι} {f : Hy (ι → PS n → E)}
    (hf : ∀ i ∈ s, UnitGrade b k m (f i)) :
    UnitGrade b k m (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
  [IsBoundedSMul R E] [IsScalarTower ℝ R E]

protected lemma smul {r : Hy (PS n → R)}
    (hr : UnitGrade b k m r) (ha : UnitGrade b k l a) :
    UnitGrade b k (m+l) (fun z => r z • a z) :=
  hr.bilinear ha (ContinuousLinearMap.lsmul ..)

lemma const_smul (ha : UnitGrade b k m a) (r : R) :
    UnitGrade b k m (fun z => r • a z) :=
  ha.map (ContinuousLinearMap.lsmul ℝ R r)

end

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {f : Hy (MSym n J K)} {g : Hy (MSym n I J)}

lemma mmul (hf : UnitGrade b k m f) (hg : UnitGrade b k l g) :
    UnitGrade b k (m+l) (fun z => f z * g z) :=
  hf.bilinear hg cmatMulL

protected lemma conjTranspose (hf : UnitGrade b k m f) :
    UnitGrade b k m (fun z => (f z)ᴴ) :=
  hf.map cmatStarL

end

protected lemma px (ha : UnitGrade b (k+1) m a) (i : Fin n) :
    UnitGrade b k m (px i a) :=
  ⟨ha.1.mono fun h => h.px i, fun _ hz =>
    (ha.2 _ hz).fderiv.map (ContinuousLinearMap.apply ℝ E _)⟩

protected lemma pξ (ha : UnitGrade b (k+1) m a) (i : Fin n) :
    UnitGrade b k (m - 1) (pξ i a) :=
  ⟨ha.1.mono fun h => h.pξ i, fun _ hz =>
    (ha.2 _ hz).fderiv.map (ContinuousLinearMap.apply ℝ E _)⟩

end UnitGrade

end

/-! ## Exterior and clean symbols -/

section

variable {n : ℕ} {b : Budget} {m l : ℝ}
variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {a c : Hy (PS n → E)}

namespace ExteriorSym

lemma mono_budget (ha : ExteriorSym b m a) {b'} (h : b ≤ b') :
    ExteriorSym b' m a :=
  ⟨ha.cont, ha.per, fun _ hz => (ha.bd _ hz).mono h⟩

lemma mono_order (ha : ExteriorSym b m a) (h : m ≤ l) :
    ExteriorSym b l a :=
  ⟨ha.cont, ha.per, fun _ hz => (ha.bd _ hz).trans (brk_pow_mono _ h)⟩

lemma highBd (ha : ExteriorSym b m a) : HighBd b m a :=
  fun _ hz => ha.bd _ (freqExterior_high hz)

lemma congr_exterior (ha : ExteriorSym b m a)
    (h : Ev (EqOn c a (freqExterior n))) :
    ExteriorSym b m c where
  cont := (ha.cont.and h).mono fun g => g.1.congr g.2
  per := (ha.per.and h).mono fun g _ hx _ _ =>
    (g.2 hx).trans ((g.1 _ hx _ _).trans (g.2 hx).symm)
  bd _ hz := (Budget.Bound.of_ev_eq ((hz.and h).mono fun g =>
    congrArg _ (g.2 g.1))).trans (ha.bd _ hz)

protected lemma zero : ExteriorSym (n := n) b m (fun _ => (0 : E)) where
  cont := .of_forall continuousOn_const
  per := .of_forall fun _ _ _ _ => rfl
  bd _ _ := by simp only [norm_zero]; exact .zero

lemma const_bound {x : Hy E} (hx : ‖x‖ ≲[b] 1) :
    ExteriorSym (n := n) b 0 (fun _ => x) where
  cont := .of_forall continuousOn_const
  per := .of_forall fun _ _ _ _ => rfl
  bd _ _ := by simpa only [Real.rpow_zero] using hx

protected lemma const (x : E) :
    ExteriorSym (n := n) b 0 (fun _ => x) :=
  const_bound (.const _)

protected lemma add (ha : ExteriorSym b m a) (hc : ExteriorSym b m c) :
    ExteriorSym b m (fun z => a z + c z) where
  cont := (ha.cont.and hc.cont).mono fun h => h.1.add h.2
  per := (ha.per.and hc.per).mono fun h _ hx _ _ =>
    congrArg₂ (· + ·) (h.1 _ hx _ _) (h.2 _ hx _ _)
  bd _ hz := (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le _ _))).trans ((ha.bd _ hz).add (hc.bd _ hz))

protected lemma neg (ha : ExteriorSym b m a) :
    ExteriorSym b m (fun z => -a z) where
  cont := ha.cont.mono fun h => h.neg
  per := ha.per.mono fun h _ hx _ _ => congrArg Neg.neg (h _ hx _ _)
  bd _ hz := by simpa only [norm_neg] using ha.bd _ hz

protected lemma sub (ha : ExteriorSym b m a) (hc : ExteriorSym b m c) :
    ExteriorSym b m (fun z => a z - c z) := by
  simpa only [sub_eq_add_neg] using ha.add hc.neg

protected lemma sum {ι : Type*} {s : Finset ι} {f : Hy (ι → PS n → E)}
    (hf : ∀ i ∈ s, ExteriorSym b m (f i)) :
    ExteriorSym b m (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

lemma freq_neg (ha : ExteriorSym b m a) :
    ExteriorSym b m (fun z => a (z.1, -z.2)) := by
  have mp : MapsTo (fun z : PS n => (z.1, -z.2)) (freqExterior n) (freqExterior n) := by
    intro z hz
    change 1 < rad (-z.2)
    rwa [rad_neg]
  refine ⟨ha.cont.mono fun h =>
      h.comp (continuousOn_fst.prodMk continuousOn_snd.neg) mp,
    ha.per.mono fun h ξ hξ => h (-ξ) (by rwa [rad_neg]), fun _ hz => ?_⟩
  simpa only [brk_neg] using ha.bd _ (hz.mono fun g => mp g)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma map (ha : ExteriorSym b m a) (L : E →L[ℝ] F) :
    ExteriorSym b m (fun z => L (a z)) where
  cont := ha.cont.mono fun h => L.continuous.comp_continuousOn h
  per := ha.per.mono fun h _ hx _ _ => congrArg L (h _ hx _ _)
  bd _ hz := (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (L.le_opNorm _))).trans (by ugrow [ha.bd _ hz])

lemma bilinear {f : Hy (PS n → F)}
    (ha : ExteriorSym b m a) (hf : ExteriorSym b l f) (L : E →L[ℝ] F →L[ℝ] G) :
    ExteriorSym b (m+l) (fun z => L (a z) (f z)) where
  cont := (ha.cont.and hf.cont).mono fun h =>
    (L.continuous.comp_continuousOn h.1).clm_apply h.2
  per := (ha.per.and hf.per).mono fun h _ hx _ _ =>
    congrArg₂ (fun x y => L x y) (h.1 _ hx _ _) (h.2 _ hx _ _)
  bd _ hz := by
    simp only [Real.rpow_add (brk_pos _)]
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (L.le_opNorm₂ _ _))).trans (by ugrow [ha.bd _ hz, hf.bd _ hz])

section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
  [IsBoundedSMul R E] [IsScalarTower ℝ R E]

protected lemma smul {r : Hy (PS n → R)}
    (hr : ExteriorSym b m r) (ha : ExteriorSym b l a) :
    ExteriorSym b (m+l) (fun z => r z • a z) :=
  hr.bilinear ha (ContinuousLinearMap.lsmul ..)

lemma const_smul (ha : ExteriorSym b m a) (r : R) :
    ExteriorSym b m (fun z => r • a z) :=
  ha.map (ContinuousLinearMap.lsmul ℝ R r)

end

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {f : Hy (MSym n J K)} {g : Hy (MSym n I J)}

lemma mmul (hf : ExteriorSym b m f) (hg : ExteriorSym b l g) :
    ExteriorSym b (m+l) (fun z => f z * g z) :=
  hf.bilinear hg cmatMulL

protected lemma conjTranspose (hf : ExteriorSym b m f) :
    ExteriorSym b m (fun z => (f z)ᴴ) :=
  hf.map cmatStarL

end

end ExteriorSym

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma SymOn.exterior {ρ δ} {k : ℕ∞} (ha : RawSym b ρ δ m k a) :
    ExteriorSym b m a :=
  ⟨ha.continuous.mono fun h => h.continuousOn, ha.per.mono fun h _ _ => h _,
    fun _ _ => ha.val _⟩

lemma UnitGrade.clean {k : ℕ} (ha : UnitGrade b k m a) (hk : 1000 ≤ k) :
    CleanSym b m a :=
  ⟨ha.exterior, ha.jet.of_le (by exact_mod_cast hk)⟩

lemma SymOn.clean (ha : RawSym b 1 0 m 1000 a) : CleanSym b m a :=
  ⟨ha.exterior, ha.high⟩

namespace CleanSym

lemma mono_budget (ha : CleanSym b m a) {b'} (h : b ≤ b') :
    CleanSym b' m a :=
  ⟨ha.ext.mono_budget h, ha.jet.high_mono_budget h⟩

lemma mono_order (ha : CleanSym b m a) (h : m ≤ l) :
    CleanSym b l a :=
  ⟨ha.ext.mono_order h, ha.jet.mono_order h⟩

lemma order (ha : CleanSym b m a) (h : m = l) : CleanSym b l a := h ▸ ha

lemma congr_exterior (ha : CleanSym b m a)
    (h : Ev (EqOn c a (freqExterior n))) :
    CleanSym b m c :=
  ⟨ha.ext.congr_exterior h, ha.jet.congr_high fun _ hz =>
    (h.and (freqExterior_high hz)).mono fun g => (g.1 g.2).symm⟩

lemma congr (ha : CleanSym b m a) (h : Ev (a = c)) : CleanSym b m c :=
  ha.congr_exterior (h.mono fun g _ _ => congrFun g.symm _)

lemma freq_neg (ha : CleanSym b m a) :
    CleanSym b m (fun z => a (z.1, -z.2)) :=
  ⟨ha.ext.freq_neg, ha.jet.freq_neg_high⟩

lemma map (ha : CleanSym b m a) (L : E →L[ℝ] F) :
    CleanSym b m (fun z => L (a z)) :=
  ⟨ha.ext.map L, ha.jet.map L⟩

lemma bilinear {f : Hy (PS n → F)}
    (ha : CleanSym b m a) (hf : CleanSym b l f) (L : E →L[ℝ] F →L[ℝ] G) :
    CleanSym b (m+l) (fun z => L (a z) (f z)) :=
  ⟨ha.ext.bilinear hf.ext L, ha.jet.bilinear L hf.jet⟩

protected lemma zero : CleanSym (n := n) b m (fun _ => (0 : E)) :=
  ⟨.zero, .zero⟩

lemma const_bound {x : Hy E} (hx : ‖x‖ ≲[b] 1) :
    CleanSym (n := n) b 0 (fun _ => x) :=
  ⟨.const_bound hx, .const_bound hx⟩

protected lemma const (x : E) : CleanSym (n := n) b 0 (fun _ => x) :=
  const_bound (.const _)

protected lemma freqRad (m : ℝ) : CleanSym (n := n) b m (freqRad m) :=
  (UnitGrade.freqRad m).clean le_rfl

protected lemma add (ha : CleanSym b m a) (hc : CleanSym b m c) :
    CleanSym b m (fun z => a z + c z) :=
  ⟨ha.ext.add hc.ext, ha.jet.add hc.jet⟩

protected lemma neg (ha : CleanSym b m a) : CleanSym b m (fun z => -a z) :=
  ⟨ha.ext.neg, ha.jet.neg⟩

protected lemma sub (ha : CleanSym b m a) (hc : CleanSym b m c) :
    CleanSym b m (fun z => a z - c z) :=
  ⟨ha.ext.sub hc.ext, ha.jet.sub hc.jet⟩

protected lemma sum {ι : Type*} {s : Finset ι} {f : Hy (ι → PS n → E)}
    (hf : ∀ i ∈ s, CleanSym b m (f i)) :
    CleanSym b m (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
  [IsBoundedSMul R E] [IsScalarTower ℝ R E]

protected lemma smul {r : Hy (PS n → R)}
    (hr : CleanSym b m r) (ha : CleanSym b l a) :
    CleanSym b (m+l) (fun z => r z • a z) :=
  hr.bilinear ha (ContinuousLinearMap.lsmul ..)

lemma const_smul (ha : CleanSym b m a) (r : R) :
    CleanSym b m (fun z => r • a z) :=
  ha.map (ContinuousLinearMap.lsmul ℝ R r)

end

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {f : Hy (MSym n J K)} {g : Hy (MSym n I J)}

lemma mmul (hf : CleanSym b m f) (hg : CleanSym b l g) :
    CleanSym b (m+l) (fun z => f z * g z) :=
  hf.bilinear hg cmatMulL

protected lemma conjTranspose (hf : CleanSym b m f) :
    CleanSym b m (fun z => (f z)ᴴ) :=
  hf.map cmatStarL

end

end CleanSym

/-! ## Blocks -/

variable {I J P Q : Type} [Fintype I] [Fintype J] [Fintype P] [Fintype Q]

def mdiagL : (P → Matrix J I ℂ) →L[ℝ] Matrix (P × J) (P × I) ℂ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨mdiag, mdiag_add⟩, fun r x => by
      change mdiag (r • x) = r • mdiag x
      refine mbent_ext fun q p => ?_
      change _ = r • mbent (mdiag x) q p
      by_cases h : q = p
      · subst q; rw [mbent_mdiag, mbent_mdiag]; rfl
      · rw [mbent_mdiag_ne _ h, mbent_mdiag_ne _ h, smul_zero]⟩

section

variable {ι : Type} [Fintype ι] {W : ι → Type}
variable [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {f : Hy (PS n → ∀ i, W i)}
variable {k : ℕ}

protected lemma ExteriorSym.pi (hf : ∀ i, ExteriorSym b m (fun z => f z i)) :
    ExteriorSym b m f := by
  classical
  simpa only [ContinuousLinearMap.single_apply, Finset.univ_sum_single] using
    ExteriorSym.sum (s := Finset.univ) (fun i _ => (hf i).map (.single ℝ W i))

protected lemma UnitGrade.pi (hf : ∀ i, UnitGrade b k m (fun z => f z i)) :
    UnitGrade b k m f := by
  classical
  simpa only [ContinuousLinearMap.single_apply, Finset.univ_sum_single] using
    UnitGrade.sum (s := Finset.univ) (fun i _ => (hf i).map (.single ℝ W i))

protected lemma CleanSym.pi (hf : ∀ i, CleanSym b m (fun z => f z i)) :
    CleanSym b m f :=
  ⟨.pi fun i => (hf i).ext, .pi fun i => (hf i).jet⟩

end

variable {e : Hy (MSym n (P × I) (Q × J))}
variable {f : Hy (Q → P → MSym n I J)} {g : Hy (P → MSym n I J)}

namespace SymOn

variable {R : Prop} {D : Hy (PS n) → Prop} {ρ δ : ℝ} {k : ℕ∞}

protected lemma sentry (h : SymOn b R D ρ δ m k e) (q p) :
    SymOn b R D ρ δ m k (sentry e q p) :=
  .matrix fun j i => h.entry (q, j) (p, i)

protected lemma sblock (h : ∀ q p, SymOn b R D ρ δ m k (f q p)) :
    SymOn b R D ρ δ m k (sblock f) :=
  .matrix fun j i => (h j.1 i.1).entry j.2 i.2

protected lemma sdiag (h : ∀ p, SymOn b R D ρ δ m k (g p)) :
    SymOn b R D ρ δ m k (sdiag g) := by
  have h' : SymOn b R D ρ δ m k (fun z p => g p z) := .pi h
  exact h'.map mdiagL

end SymOn

namespace HighBd

protected lemma sentry (h : HighBd b m e) (q p) :
    HighBd b m (sentry e q p) :=
  .matrix fun j i => h.entry (q, j) (p, i)

protected lemma sblock (h : ∀ q p, HighBd b m (f q p)) :
    HighBd b m (sblock f) :=
  .matrix fun j i => (h j.1 i.1).entry j.2 i.2

protected lemma sdiag (h : ∀ p, HighBd b m (g p)) :
    HighBd b m (sdiag g) := by
  have h' : HighBd b m (fun z p => g p z) := .pi h
  exact h'.map mdiagL

end HighBd

namespace ExteriorSym

protected lemma sdiag (h : ∀ p, ExteriorSym b m (g p)) :
    ExteriorSym b m (sdiag g) := by
  have h' : ExteriorSym b m (fun z p => g p z) := .pi h
  exact h'.map mdiagL

end ExteriorSym

namespace CleanSym

protected lemma sdiag (h : ∀ p, CleanSym b m (g p)) :
    CleanSym b m (sdiag g) :=
  ⟨.sdiag fun p => (h p).ext, .sdiag fun p => (h p).jet⟩

end CleanSym

namespace UnitGrade

variable {k : ℕ}

protected lemma sdiag (h : ∀ p, UnitGrade b k m (g p)) :
    UnitGrade b k m (sdiag g) := by
  have h' : UnitGrade b k m (fun z p => g p z) := .pi h
  exact h'.map mdiagL

end UnitGrade

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
