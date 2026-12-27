module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Window

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Plateaus and mass-one bumps

Compactly supported controlled seams in prescribed intervals and colors.
All heights in raw (first-end thickness) units.

* `p.color F g` restricts a seam to one color.
* `Seam.plateau a b c d` uses the scalar `trPlateau` on the whole group.
* `Seam.colPlateau F g a b c d` restricts it to one color.
* `Seam.bump x r` is normalized to μ mass one, with support in a radius r interval
  around x. `Seam.colBump F g x r` similarly on one color.
-/

open MeasureTheory Set _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Seam

open scoped Classical
private def gate (F : Level) (g : F.G) (p : Seam) (h : GQ) : ℝ → ℝ :=
  if F.res h = g then p.signal h else 0

private lemma gate_decay {p : Seam} {a : ℝ} (hp : p.HasDecay a) (F : Level) (g : F.G) :
    P1.HasDecay a (gate F g p) ∧
    ∀ k, P1.decayNorm a k (gate F g p) ≤ p.decayNorm a k := by
  refine P1.hasDecay_and_norm_le _ (fun k => p.decayNorm_nonneg ..) (fun h => ?_) ?_
  · unfold gate
    split
    · exact hp.decay.smooth _
    · exact contDiff_const
  intro k l hl h x
  unfold gate
  split
  · exact hp.decay.le_norm hl h x
  · simpa using p.decayNorm_nonneg a k

variable (p : Seam) (F : Level) (g : F.G)

private lemma color_level {p : Seam} {K : Level} (hp : p.AtLevel K) (h : F ≤ K) :
    Function.FactorsThrough (fun z => if F.res z.g = g then p z else 0) K.resTime := by
  intro x y he
  have hxy : F.res x.g = F.res y.g := congrArg TimeType.g (show F.resTime x = F.resTime y by
    rw [← Level.restrTime_resTime h, ← Level.restrTime_resTime h y, he])
  dsimp only
  rw [hp he, hxy]

/-- Restrict the seam to a given color. -/
def color : Seam :=
  ofRaw (fun z => if F.res z.g = g then p z else 0)
    (by
      obtain ⟨K,hK⟩ := p.level
      exact ⟨K ⊔ F, color_level F g (hK.mono le_sup_left) le_sup_right⟩)
    (by
      obtain ⟨a,ha,h⟩ := p.smooth
      refine ⟨a,ha,?_⟩
      convert (gate_decay h F g).1 using 1
      ext
      dsimp [gate]
      split <;> simp [Profile.signal, Profile.bal])

@[simp] lemma color_apply (z : TimeAxis) :
    p.color F g z = if F.res z.g = g then p z else 0 := by rfl

variable {p F g}

lemma color_atLevel {K : Level} (hp : p.AtLevel K) (h : F ≤ K) :
    (p.color F g).AtLevel K := color_level F g hp h

lemma color_decay {a : ℝ} (hp : p.HasDecay a) (F : Level) (g : F.G) :
    (p.color F g).HasDecay a ∧ ∀ k, (p.color F g).decayNorm a k ≤ p.decayNorm a k := by
  have he : (p.color F g).signal = gate F g p := by
    ext
    simp only [Profile.signal, Profile.bal, color_apply, gate]
    split <;> simp [Profile.signal, Profile.bal]
  simp only [Profile.HasDecay, Profile.decayNorm, he]
  exact gate_decay hp F g

lemma color_nonneg (hp : 0 ≤ p) (F : Level) (g : F.G) : 0 ≤ p.color F g := by
  intro z
  change 0 ≤ if F.res z.g = g then p z else 0
  split
  · exact hp z
  · exact le_rfl

lemma color_support {z} (h : p.color F g z ≠ 0) : F.res z.g = g ∧ p z ≠ 0 := by
  simpa using h

lemma compact_color (hp : p.Compact) (F : Level) (g : F.G) : (p.color F g).Compact := by
  obtain ⟨L,h⟩ := hp
  exact ⟨L, fun z hz => h z (color_support hz).2⟩

lemma mu_color (hp : p.AtLevel F) (g : F.G) :
    (p.color F g).mu = (∫ t, p.down F ⟨t,g⟩) / F.degree := by
  let q := p.color F g
  have hq : q.AtLevel F := color_atLevel hp le_rfl
  have he (s : F.Time) :
      q.down F s = if s.g = g then p.down F s else 0 := by
    have := congrArg TimeType.g (F.resTime_liftTime s)
    change F.res _ = s.g at this
    simp [Profile.down, q, this]
  let := Fintype.ofFinite F.G
  rw [hq.mu_eq, TimeType.integral_eq_sum (q.integrable_down F), smul_eq_mul,
    ← Nat.card_eq_fintype_card, Level.card_G]
  rw [Finset.sum_eq_single g]
  · simp [he, div_eq_inv_mul]
  · intro x _ hx
    simp [he,hx]
  · simp


section Ctrl
variable {I : Type} {u : I → ℝ} {p : I → Seam}

lemma Short.color (hp : Short u p) (F : Level) (g : I → F.G) :
    Short u (fun i => (p i).color F (g i)) :=
  hp.of_support (by simp +contextual)

lemma CtrlDecay.color {a : ℝ} (hp : CtrlDecay u p a) (F : Level) (g : I → F.G) :
    CtrlDecay u (fun i => (p i).color F (g i)) a where
  decay i := (color_decay (hp.decay i) _ _).1
  norm k := expLin_norm_of_le (hp.norm k) (fun i => (color_decay (hp.decay i) _ _).2 k)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Controlled.seam_color (hp : Controlled u p) (F : Level) (g : I → F.G) :
    Controlled u (fun i => (p i).color F (g i)) := by
  obtain ⟨⟨K,hK⟩,a,ha,h⟩ := hp
  exact ⟨⟨K ⊔ F, fun i => color_atLevel ((hK i).mono le_sup_left) le_sup_right⟩,
    a, ha, h.color F g⟩

end Ctrl

/-! ## Plateaus -/

variable (a b c d : ℝ)

private lemma plateau_supp {a b c d x : ℝ} (h : trPlateau a b c d x ≠ 0) :
    |x| ≤ max |a| |d| := by
  obtain ⟨h,h'⟩ := trPlateau.support_subset h
  exact abs_le.mpr
    ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans h.le),
      h'.le.trans ((le_abs_self _).trans (le_max_right ..))⟩

/-- Plateau of height 1 between b and c (a < b ≤ c < d), in raw units. -/
def plateau : Seam :=
  ofCompact (fun z => trPlateau a b c d z.t)
    ⟨Classical.ofNonempty, fun _ _ h => congrArg (trPlateau a b c d) (by simpa using congrArg TimeType.t h)⟩
    (fun _ => trPlateau.contDiff ..)
    ⟨_, fun _ h => plateau_supp h⟩

@[simp] lemma plateau_apply (z : TimeAxis) : plateau a b c d z = trPlateau a b c d z.t := by rfl

@[simp] lemma plateau_atLevel (F : Level) : (plateau a b c d).AtLevel F :=
  fun _ _ h => congrArg (trPlateau a b c d) (by simpa using congrArg TimeType.t h)

@[simp] lemma plateau_compact : (plateau a b c d).Compact :=
  ⟨_, fun _ h => plateau_supp h⟩

lemma plateau_nonneg : 0 ≤ plateau a b c d := fun _ => trPlateau.nonneg ..

lemma plateau_le_one (z : TimeAxis) : plateau a b c d z ≤ 1 := trPlateau.le_one ..

private lemma plateau_integrable : Integrable (trPlateau a b c d) :=
  (trPlateau.continuous ..).integrable_of_hasCompactSupport trPlateau.hasCompactSupport

lemma plateau_mu : (plateau a b c d).mu = ∫ t, trPlateau a b c d t :=
  Profile.integral_comp_of_mp TimeType.measurePreserving_t
    (plateau_integrable a b c d).aestronglyMeasurable

variable {a b c d}

lemma plateau_support {z} (h : plateau a b c d z ≠ 0) : z.t ∈ Ioo a d :=
  trPlateau.support_subset h

lemma plateau_one (hab : a < b) (hcd : c < d) {z : TimeAxis} (hz : z.t ∈ Icc b c) :
    plateau a b c d z = 1 := trPlateau.one hab hcd hz

lemma plateau_mu_le (had : a ≤ d) (b c : ℝ) :
    (plateau a b c d).mu ≤ d-a := by
  rw [plateau_mu, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a d)]
  · refine (setIntegral_mono_on (g := fun _ => 1) (plateau_integrable ..).integrableOn
      (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc
      (fun _ _ => trPlateau.le_one ..)).trans ?_
    rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr had),
      smul_eq_mul, mul_one]
  · intro x hx
    exact trPlateau.zero (fun h => hx (Ioo_subset_Icc_self h))

lemma le_plateau_mu (hab : a < b) (hcd : c < d) :
    c-b ≤ (plateau a b c d).mu := by
  rw [plateau_mu]
  refine le_trans ?_ (setIntegral_le_integral (s := Icc b c) (plateau_integrable ..)
    (.of_forall (fun _ => trPlateau.nonneg ..)))
  rw [setIntegral_congr_fun (g := fun _ => 1) measurableSet_Icc
    (fun _ hx => trPlateau.one hab hcd hx), setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul, mul_one]
  exact le_max_left ..

section colPlateau

@[expose] def colPlateau (F : Level) (g : F.G) (a b c d : ℝ) : Seam :=
  (plateau a b c d).color F g

variable (F g a b c d)

@[simp] lemma colPlateau_apply (z : TimeAxis) :
    colPlateau F g a b c d z = if F.res z.g = g then trPlateau a b c d z.t else 0 := by rfl

@[simp] lemma colPlateau_atLevel : (colPlateau F g a b c d).AtLevel F :=
  color_atLevel (plateau_atLevel ..) le_rfl

@[simp] lemma colPlateau_compact : (colPlateau F g a b c d).Compact :=
  compact_color (plateau_compact ..) F g

lemma colPlateau_nonneg : 0 ≤ colPlateau F g a b c d :=
  color_nonneg (plateau_nonneg a b c d) F g

lemma colPlateau_mu :
    (colPlateau F g a b c d).mu = (plateau a b c d).mu / F.degree := by
  rw [colPlateau, mu_color (plateau_atLevel ..), plateau_mu]
  simp [Profile.down]

variable {F g a b c d}

lemma colPlateau_support {z} (h : colPlateau F g a b c d z ≠ 0) :
    z.t ∈ Ioo a d ∧ F.res z.g = g :=
  ⟨plateau_support (color_support h).2, (color_support h).1⟩

end colPlateau

section ctrlPlateau

variable {I : Type} {u a b c d : I → ℝ}

lemma Short.plateau (ha : Lin u a) (hd : Lin u d) (b c : I → ℝ) :
    Short u (fun i => plateau (a i) (b i) (c i) (d i)) :=
  ⟨_, ha.abs.max hd.abs, fun _ _ h => plateau_supp h⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpLin.stepCost {r : I → ℝ} (hr : ExpLin u r) (k : ℕ) :
    ExpLin u (fun i => P1.stepCost k (r i)) :=
  (((ExpLin.const u 1).max hr.abs).pow k).mul (ExpLin.const ..)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpLin.plateauCost {r s : I → ℝ} (hr : ExpLin u r) (hs : ExpLin u s) (k : ℕ) :
    ExpLin u (fun i => P1.plateauCost k (r i) (s i)) :=
  ((ExpLin.const u (2 ^ k)).mul (hr.stepCost k)).mul (hs.stepCost k)

lemma controlled_plateau (ha : Lin u a) (hd : Lin u d)
    (hl : ExpLin u (fun i => (b i-a i)⁻¹)) (hr : ExpLin u (fun i => (d i-c i)⁻¹)) :
    Controlled u (fun i => plateau (a i) (b i) (c i) (d i)) := by
  let t : ℝ := -(1/2)
  let p i := plateau (a i) (b i) (c i) (d i)
  refine (Short.plateau ha hd b c).controlled (a := t)
    ⟨Classical.ofNonempty, fun _ => plateau_atLevel ..⟩ ?_
  have h (i) :
      P1.HasDecay (t + 1/2) (p i).rawFibers ∧ ∀ k,
      P1.decayNorm (t + 1/2) k (p i).rawFibers ≤
        P1.plateauCost k (b i-a i)⁻¹ (d i-c i)⁻¹ := by
    rw [show t + 1/2 = 0 from neg_add_cancel _]
    exact P1.decay_trPlateau ..
  exact {
    decay i := .of_raw (h i).1
    norm k := expLin_norm_of_le ((ExpLin.const u (3 ^ k)).mul (hl.plateauCost hr k))
      (fun i => (Profile.decayNorm_le_raw (h i).1 k).trans
        (mul_le_mul_of_nonneg_left ((h i).2 k) (by positivity)))
  }

lemma controlled_colPlateau (F : Level) (g : I → F.G) (ha : Lin u a) (hd : Lin u d)
    (hl : ExpLin u (fun i => (b i-a i)⁻¹)) (hr : ExpLin u (fun i => (d i-c i)⁻¹)) :
    Controlled u (fun i => colPlateau F (g i) (a i) (b i) (c i) (d i)) :=
  (controlled_plateau ha hd hl hr).seam_color F g

lemma Short.colPlateau (F : Level) (g : I → F.G) (ha : Lin u a) (hd : Lin u d) (b c : I → ℝ) :
    Short u (fun i => colPlateau F (g i) (a i) (b i) (c i) (d i)) :=
  (Short.plateau ha hd b c).color F g

end ctrlPlateau

/-! ## Normalized bumps -/

section bump
variable (x r : ℝ)

@[expose] def bump : Seam :=
  let p := plateau (x-r) (x-r/2) (x+r/2) (x+r)
  p.mu⁻¹ • p

@[expose] def colBump (F : Level) (g : F.G) (x r : ℝ) : Seam :=
  (F.degree : ℝ) • (bump x r).color F g

lemma bump_nonneg : 0 ≤ bump x r :=
  smul_nonneg (inv_nonneg.mpr (Profile.mu_nonneg (plateau_nonneg _ _ _ _)))
    (plateau_nonneg _ _ _ _)

@[simp] lemma bump_atLevel (F : Level) : (bump x r).AtLevel F :=
  (plateau_atLevel _ _ _ _ F).smul _

@[simp] lemma bump_compact : (bump x r).Compact :=
  (plateau_compact ..).smul _

lemma bump_support {x r : ℝ} {z} (h : bump x r z ≠ 0) : z.t ∈ Ioo (x-r) (x+r) :=
  plateau_support (right_ne_zero_of_mul h)

private lemma bump_plateau_lb {r : ℝ} (hr : 0 < r) :
    r ≤ (plateau (x-r) (x-r/2) (x+r/2) (x+r)).mu := by
  simpa only [show x+r/2 - (x-r/2) = r by ring] using
    le_plateau_mu (by linarith : x-r < x-r/2) (by linarith : x+r/2 < x+r)

lemma bump_mu {r : ℝ} (hr : 0 < r) : (bump x r).mu = 1 := by
  simp [bump, (hr.trans_le (bump_plateau_lb x hr)).ne']

lemma bump_le {r : ℝ} (hr : 0 < r) (z) : bump x r z ≤ r⁻¹ := by
  simp only [bump, toProfile_smul, Profile.smul_apply]
  exact (mul_le_of_le_one_right
    (inv_nonneg.mpr (hr.le.trans (bump_plateau_lb x hr))) (plateau_le_one ..)).trans
    (inv_anti₀ hr (bump_plateau_lb x hr))

variable (F g)

lemma colBump_nonneg : 0 ≤ colBump F g x r :=
  smul_nonneg (Nat.cast_nonneg _) (color_nonneg (bump_nonneg x r) F g)

@[simp] lemma colBump_atLevel : (colBump F g x r).AtLevel F :=
  (color_atLevel (g := g) (bump_atLevel x r F) le_rfl).smul _

@[simp] lemma colBump_compact : (colBump F g x r).Compact :=
  (compact_color (bump_compact x r) F g).smul _

lemma colBump_mu {r : ℝ} (hr : 0 < r) : (colBump F g x r).mu = 1 := by
  rw [colBump, toProfile_smul, Profile.mu_smul, mu_color (bump_atLevel ..),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr F.degree_pos.ne')]
  simp only [Profile.down, bump, toProfile_smul, Profile.smul_apply, plateau_apply,
    Level.liftTime]
  rw [integral_const_mul, ← plateau_mu]
  exact inv_mul_cancel₀ (hr.trans_le (bump_plateau_lb x hr)).ne'

variable {x r F g}

lemma colBump_support {z} (h : colBump F g x r z ≠ 0) :
    z.t ∈ Ioo (x-r) (x+r) ∧ F.res z.g = g :=
  ⟨bump_support (color_support (right_ne_zero_of_mul h)).2,
    (color_support (right_ne_zero_of_mul h)).1⟩

end bump

variable {I : Type} {u x r : I → ℝ}

lemma Short.bump (hx : Lin u x) (hr : Lin u r) :
    Short u (fun i => bump (x i) (r i)) :=
  (Short.plateau (hx.sub hr) (hx.add hr) _ _).smul _

lemma Short.colBump (F : Level) (g : I → F.G) (hx : Lin u x) (hr : Lin u r) :
    Short u (fun i => colBump F (g i) (x i) (r i)) :=
  ((Short.bump hx hr).color F g).smul _

lemma controlled_bump (hx : Lin u x) (hr : Lin u r) (hp : ∀ i, 0 < r i)
    (hi : ExpLin u (fun i => (r i)⁻¹)) :
    Controlled u (fun i => bump (x i) (r i)) := by
  unfold bump
  refine (controlled_plateau (hx.sub hr) (hx.add hr) ?_ ?_).seam_smul ?_
  · refine ((ExpLin.const u 2).mul hi).congr (fun i => ?_)
    rw [show x i - r i / 2 - (x i - r i) = r i / 2 by ring, inv_div, div_eq_mul_inv]
  · refine ((ExpLin.const u 2).mul hi).congr (fun i => ?_)
    rw [show x i + r i - (x i + r i / 2) = r i / 2 by ring, inv_div, div_eq_mul_inv]
  · refine hi.of_le' (fun i => ?_)
    have h := bump_plateau_lb (x i) (hp i)
    rw [abs_of_nonneg (inv_nonneg.mpr ((hp i).le.trans h))]
    exact inv_anti₀ (hp i) h

lemma controlled_colBump (F : Level) (g : I → F.G)
    (hx : Lin u x) (hr : Lin u r) (hp : ∀ i, 0 < r i)
    (hi : ExpLin u (fun i => (r i)⁻¹)) :
    Controlled u (fun i => colBump F (g i) (x i) (r i)) :=
  ((controlled_bump hx hr hp hi).seam_color F g).seam_smul (ExpLin.const u _)

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
