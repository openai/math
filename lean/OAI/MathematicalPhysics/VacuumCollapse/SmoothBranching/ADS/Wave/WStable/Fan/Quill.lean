module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Dye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntDispatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APILogMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAFCut

/-!
# The local interaction, support and off-diagonal estimates

Decomposition into weight, wide mixing and narrow mixing.
When localizing to the narrow sector note carefully that the
diagonal subtraction at *all* angles remains here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

/-!
## The polar measure and the wide cut

The mixer folds to a nonnegative singular density.
The wide portion turns on around a chosen power-law scale.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory] [DispatchTheory]

def flood : MeasureZ K := boxZ 0 K.pi

def foldD (θ : K) := mixCut θ / K.sin θ

def farD (t : ℝ) : K → K := wideCut (mon t)

def nearD (t : ℝ) (θ : K) := foldD θ - farD t θ

variable {θ : K} {t : ℝ}

theorem flood_set : flood.set = Set.Icc 0 K.pi := by
  rw [flood,boxZ_set_k,Set.uIcc_of_le K.pi_pos.le]

instance : flood.Finite := by unfold flood; infer_instance
instance : flood.Pos :=
  pos_of_mass_nonneg (by rw [flood,boxZ_mass_k,sub_zero]; exact K.pi_pos.le)

theorem fold_nonneg (h : θ ∈ flood.set) : 0 ≤ foldD θ :=
  let h := flood_set ▸ h
  div_nonneg (K.smoothTransition.nonneg _) (K.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)

private def dial (t : ℝ) (θ : K) : K := K.sin (θ/2) / K.cos (θ/2) / mon t

private theorem far_eq (t θ) : farD t θ = foldD θ * (1 - iris (dial t θ)) := rfl
private theorem near_eq (t θ) : nearD t θ = foldD θ * iris (dial t θ) := by
  rw [nearD,far_eq,mul_one_sub,sub_sub_cancel]

theorem far_nonneg (t) (h : θ ∈ flood.set) : 0 ≤ farD t θ := by
  rw [far_eq]
  exact mul_nonneg (fold_nonneg h) (sub_nonneg.mpr (K.smoothTransition.le_one _))

theorem near_nonneg (t) (h : θ ∈ flood.set) : 0 ≤ nearD t θ := by
  rw [near_eq]
  exact mul_nonneg (fold_nonneg h) (K.smoothTransition.nonneg _)

theorem far_le (t) (h : θ ∈ flood.set) : farD t θ ≤ foldD θ :=
  sub_nonneg.mp (near_nonneg t h)

theorem far_lifts (t) : Lifts (farD t) :=
  (DispatchTheory.wideLaws (mon_pos t)).lifts_wideCut

theorem gate (h : θ ∈ flood.set) (n : foldD θ ≠ 0) : Gate θ := by
  rw [flood_set] at h
  refine ⟨h.1,h.2,?_⟩
  have c : 0 ≤ K.cos (θ/2) := by
    rw [← K.sin_pi_div_two_sub]
    exact K.sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (by gcongr; exact h.2))
      (by karith [h.1,h.2])
  have m : 0 < 1/2 + K.cos θ := by
    by_contra! ne
    apply n
    rw [foldD,mixCut,K.smoothTransition.zero_of_nonpos ne,zero_div]
  rw [← mul_div_cancel₀ θ (show (2:K) ≠ 0 by norm_num)] at m
  have e := K.cos_two_mul (θ/2)
  apply le_of_sq_le_sq _ c
  rw [e] at m
  karith [m,K.sin_sq_add_cos_sq (θ/2)]

theorem Gate.le (h : Gate θ) : θ ≤ 4 * K.sin θ := by
  have q : |θ/2| ≤ K.pi/2 := by rw [abs_of_nonneg (by karith [h.lo])]; gcongr; exact h.hi
  have d := K.abs_le_two_abs_sin q
  rw [abs_of_nonneg h.sin,abs_of_nonneg (by karith [h.lo])] at d
  have e := K.sin_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by karith] at e
  rw [e]
  karith [d, mul_le_mul_of_nonneg_left h.cos h.sin]

theorem fold_bound (h : θ ∈ flood.set) : θ * foldD θ ≤ 4 := by
  by_cases n : foldD θ = 0
  · rw [n,mul_zero]; norm_num
  have g := gate h n
  have sin : K.sin θ ≠ 0 := fun e => n (by rw [foldD,e,div_zero])
  refine (mul_le_mul_of_nonneg_right g.le (fold_nonneg h)).trans ?_
  rw [mul_assoc,foldD,mul_div_cancel₀ _ sin]
  exact mul_le_of_le_one_right (by norm_num) (K.smoothTransition.le_one _)

theorem fold_rate (h : θ ∈ flood.set) : Price 0 (θ * foldD θ) :=
  (Price.ofNat 4).of_le (mul_nonneg (flood_set ▸ h).1 (fold_nonneg h)) (fold_bound h)

theorem far_rate (t) (h : θ ∈ flood.set) : Price 0 (θ * farD t θ) :=
  (fold_rate h).of_le (mul_nonneg (flood_set ▸ h).1 (far_nonneg t h))
    (mul_le_mul_of_nonneg_left (far_le t h) (flood_set ▸ h).1)

theorem near_rate (t) (h : θ ∈ flood.set) : Price 0 (θ * nearD t θ) := by
  rw [nearD,mul_sub]
  exact (fold_rate h).sub (far_rate t h)

theorem far_gate (h : θ ∈ flood.set) (n : farD t θ ≠ 0) : Gate θ := by
  rw [far_eq] at n
  exact gate h (left_ne_zero_of_mul n)

theorem near_gate (h : θ ∈ flood.set) (n : nearD t θ ≠ 0) : Gate θ := by
  rw [near_eq] at n
  exact gate h (left_ne_zero_of_mul n)

theorem far_low (h : θ ∈ flood.set) (n : farD t θ ≠ 0) : Low t θ := by
  have g := far_gate h n
  by_contra ne
  obtain ⟨r,l,d⟩ := not_low_iff.mp ne
  have c : Price r (K.sin (θ/2)) := Price.sin_of (by zprice [d])
  have e : (dial t θ)^2 ≤ 1 := by
    unfold dial
    zprice +sign [g.floor,c,l]
  exact n (by
    rw [far_eq,iris,K.smoothTransition.one_of_one_le (by karith [e]),sub_self,mul_zero])

theorem near_price (h : θ ∈ flood.set) (n : nearD t θ ≠ 0) : Price t θ := by
  have g := near_gate h n
  apply g.from_sin
  have e : (dial t θ)^2 ≤ 2 := by
    by_contra! c
    exact n (by rw [near_eq,iris,K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr c.le),mul_zero])
  have d := (Price.ofNat 2).of_le (sq_nonneg _) e
  unfold dial at d
  zprice [d,g.floor]

theorem far_price (t) (h : θ ∈ flood.set) : Price (-t) (farD t θ) := by
  by_cases n : farD t θ = 0
  · rw [n]; exact Price.zero
  zprice [far_low h n,far_rate t h]

theorem price_flood
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → A} (lf : LiftsOn f flood.set) (h : ∀ θ ∈ flood.set, Price t (θ • f θ)) :
    Price t (integralZ flood f) :=
  price_logMeasure le_rfl K.pi_pos.le (by rwa [← boxZ_set_k]) (by rwa [← boxZ_set_k])

/-- Angular integral at wide scales. -/
def wash {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (t : ℝ) (f : K → A) : A :=
  ∫ᶻ θ, farD t θ • f θ ∂flood

theorem cost_wash
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {p : ℝ} {f : K → A} (lf : Lifts f)
    (h : ∀ θ ∈ flood.set, farD t θ ≠ 0 → Price p (f θ)) :
    Price p (wash t f) := by
  apply price_flood (((far_lifts t).smul lf).mono (Set.subset_univ _))
  intro θ hθ
  rw [smul_smul]
  by_cases n : farD t θ = 0
  · rw [n,mul_zero,zero_smul]; exact Price.zero
  simpa only [zero_add] using (far_rate t hθ).smul (h θ hθ n)

/-! ## Positive wide response

A logarithmic range where the interaction remains constructive
more than pays for a smaller inconclusive transition range.
-/

private theorem log_int {u v : ℝ} (h : v ≤ u) (c : K) :
    (∫ᶻ θ in mon u..mon v, c/θ) = c * (K.real (u-v) * K.logSize) := by
  have nz : ∀ θ ∈ Set.uIcc (mon u) (mon v), θ ≠ 0 := by
    rw [Set.uIcc_of_le (mon_strictAnti.antitone h)]
    exact fun θ hθ => ((mon_pos u).trans_le hθ.1).ne'
  simp only [div_eq_mul_inv, integralZ_const_mul]
  rw [integralZ_eq_sub (LiftsOn.id.log nz) (LiftsOn.id.inv nz) (fun θ hθ => by
    simpa only [one_div] using hasDifZ_log (nz θ (Set.uIoo_subset_uIcc_self hθ)) 1),
    K.log_mon,K.log_mon,map_sub]
  karith

private theorem log_le {u v : ℝ} (h : v ≤ u) {f : K → K} (lf : Lifts f) {c}
    (le : ∀ θ, mon u ≤ θ → θ ≤ mon v → c ≤ θ * f θ) :
    c * (K.real (u-v) * K.logSize) ≤ integralZ (boxZ (mon u) (mon v)) f := by
  have hv := mon_strictAnti.antitone h
  let μ := boxZ (mon u) (mon v)
  have : μ.Pos := pos_of_mass_nonneg (by rw [boxZ_mass_k]; exact sub_nonneg.mpr hv)
  have set : μ.set = Set.Icc (mon u) (mon v) :=
    (boxZ_set_k ..).trans (Set.uIcc_of_le hv)
  have pos : ∀ θ ∈ μ.set, 0 < θ := fun θ hθ => (mon_pos _).trans_le (set ▸ hθ).1
  rw [← log_int h]
  exact integralZ_mono
    (((LiftsOn.const c).div LiftsOn.id (fun θ e => (pos θ e).ne')).integrableZ)
    (lf.integrableZ μ) (fun θ e =>
      (div_le_iff₀' (pos θ e)).mpr (le θ (set ▸ e).1 (set ▸ e).2))

private theorem log_pile {a b c : ℝ} (ba : b < a) (cb : c < b) (pos : 0 < c)
    (gain : 8*(b-c) < a-b)
    {f : K → K} (lf : Lifts f) {d : K} (pd : Low 0 d) (hd : 0 < d)
    (outer : ∀ θ ∈ flood.set, θ ≤ mon a ∨ mon c ≤ θ → 0 ≤ f θ)
    (mid : ∀ θ ∈ flood.set, mon a ≤ θ → θ ≤ mon b → d/2 ≤ θ * f θ)
    (loss : ∀ θ ∈ flood.set, -4*d ≤ θ * f θ) :
    Low 0 (integralZ flood f) ∧ 0 < integralZ flood f := by
  have hc : mon c ≤ K.pi := by zprice +sign [pos,K.pi_pos]
  have hb := mon_strictAnti.antitone cb.le
  have ha := mon_strictAnti.antitone ba.le
  have mid' := log_le ba.le lf (fun θ l h => mid _ (flood_set.symm ▸
    ⟨(mon_pos _).le.trans l,h.trans (hb.trans hc)⟩) l h)
  have loss' := log_le cb.le lf (fun θ l h => loss _ (flood_set.symm ▸
    ⟨(mon_pos _).le.trans l,h.trans hc⟩))
  have ends (x y : K) (p : 0 ≤ x) (l : x ≤ y) (h : y ≤ K.pi) (ok : y ≤ mon a ∨ mon c ≤ x) :
      0 ≤ integralZ (boxZ x y) f := by
    have : (boxZ x y).Pos := pos_of_mass_nonneg (by rw [boxZ_mass_k]; exact sub_nonneg.mpr l)
    apply integralZ_nonneg (lf.integrableZ _)
    rw [boxZ_set_k,Set.uIcc_of_le l]
    rintro θ ⟨u,v⟩
    exact outer _ (flood_set.symm ▸ ⟨p.trans u,v.trans h⟩) (ok.imp (v.trans ·) (·.trans u))
  have lo := ends 0 _ le_rfl (mon_pos a).le (ha.trans (hb.trans hc)) (.inl le_rfl)
  have hi := ends _ _ (mon_pos _).le hc le_rfl (.inr le_rfl)
  let r := (a-b) - 8*(b-c)
  have le : (d/2) * (K.real r * K.logSize) ≤ integralZ flood f := by
    have h := add_le_add (add_le_add (add_le_add lo mid') loss') hi
    simp only [zero_add, add_zero, boxZ_add_k (lf.mono (Set.subset_univ _))] at h
    dsimp [r]
    rw [map_sub, map_mul,map_ofNat]
    refine le_trans (le_of_eq ?_) h
    karith
  have pr : 0 < r := sub_pos.mpr gain
  have hr : 0 < K.real r := by simpa using K.real_strictMono pr
  have l := mul_pos (half_pos hd) (mul_pos hr K.logSize_pos)
  exact ⟨by zprice +sign [pd,ExactPrice.real pr.ne', ExactPrice.logSize,l,le],l.trans_le le⟩

private theorem middle (h : θ ∈ flood.set) (small : High 0 θ) (low : ¬ Price t θ) :
    1 ≤ θ * farD t θ := by
  have e : nearD t θ = 0 := by by_contra n; exact low (near_price h n)
  have cut : mixCut θ = 1 := by
    apply K.smoothTransition.one_of_one_le
    have d := K.abs_one_sub_cos_le θ
    have r : |1 - θ.cos| ≤ 1/2 := d.trans (by zprice +sign [small])
    karith [(abs_le.mp r).2]
  rw [← sub_eq_zero.mp e, foldD,cut,← mul_div_assoc,mul_one]
  rw [flood_set] at h
  have ht : |θ| ≤ K.pi/2 := by zprice +sign [small,K.pi_pos]
  have n := K.sin_nonneg_of_nonneg_of_le_pi h.1 h.2
  have sp : 0 < θ.sin := by
    refine n.lt_of_ne' ?_
    intro hz
    apply low
    exact Price.of_sin ht (by rw [hz]; exact Price.zero)
  rw [le_div_iff₀ sp, one_mul]
  simpa [abs_of_nonneg h.1,abs_of_nonneg n] using K.abs_sin_le_abs θ

/-- Coherence below scale p, extinction above scale p, gives
a definite positive contribution on wide scales up to t (>p). -/
theorem positive_wash {p : ℝ} (hp : 0 < p) (ht : p < t)
    {g : K → K} (lg : Lifts g) {d : K} (pd : Low 0 d) (hd : 0 < d)
    (loss : ∀ θ, Gate θ → -d ≤ g θ)
    (coherent : ∀ θ, Gate θ → High p θ → d/2 ≤ g θ)
    (extinct : ∀ θ, Gate θ → g θ ≠ 0 → Price p θ) :
    Low 0 (wash t g) ∧ 0 < wash t g := by
  obtain ⟨e,pe,le⟩ := exists_between (show 0 < min p ((t-p)/32) from
    lt_min hp (div_pos (sub_pos.mpr ht) (by norm_num)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp le
  let a := p + 24*e
  let b := p + e
  let c := p - e
  have ba : b < a := by unfold b a; karith [pe,h₂]
  have bp : p < b := by unfold b; karith [pe,h₂]
  have at' : a < t := by unfold a; karith [pe,h₂]
  have cp : c < p := by unfold c; karith [pe,h₂]
  apply log_pile ba (cp.trans bp) (sub_pos.mpr h₁) (by unfold a b c; karith [pe,h₂])
    ((far_lifts t).mul lg) pd hd
  · intro θ h w
    by_cases n : farD t θ = 0
    · rw [n,zero_mul]
    apply mul_nonneg (far_nonneg t h)
    have ht' := (flood_set ▸ h).1
    have G := far_gate h n
    rcases w with r | r
    · exact (half_pos hd).le.trans (coherent _ G (by zprice +sign [r,bp.trans ba,ht']))
    · by_contra! neg
      zprice +sign [extinct _ G (ne_of_lt neg),cp,r]
  · intro θ h l u
    have hi : High p θ := by zprice +sign [u,bp,(flood_set ▸ h).1]
    have no : ¬ Price t θ := by zprice +sign [l,at']
    have m := middle h (hi.mono hp.le) no
    have n : farD t θ ≠ 0 := fun z => by rw [z,mul_zero] at m; exact not_le_of_gt zero_lt_one m
    rw [← mul_assoc, ← one_mul (d/2)]
    exact mul_le_mul m (coherent _ (far_gate h n) hi) (half_pos hd).le (zero_le_one.trans m)
  · intro θ h
    rw [← mul_assoc, neg_mul, ← mul_neg]
    by_cases n : farD t θ = 0
    · rw [n,mul_zero,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr hd.le)
    have p := (flood_set ▸ h).1
    have l := (mul_le_mul_of_nonneg_left (far_le t h) p).trans (fold_bound h)
    exact (mul_le_mul_of_nonpos_right l (neg_nonpos.mpr hd.le)).trans
      (mul_le_mul_of_nonneg_left (loss _ (far_gate h n)) (mul_nonneg p (far_nonneg t h)))

end

/-!
## Wide polar sectors

Averaging the mixer on wide scales gains powers for particles on two
different rulings. Two estimates:
* a TT* bound from the latitude restriction;
* a Schur bound capturing also angular delocalization, especially
  effective in the widest sector.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

open Pack.Mixer Pack.Mixer.Sweep

variable {s t : ℝ} {i j : Side} {x y u v : Rad} {z w : Sp} {Z W : Zond}
variable {q : ℝ} {C D : Zond} {a : Twin} {θ ψ φ : K}
variable [DispatchTheory] {b : Twin}

/-- Wide-scale mean along one meridian. -/
def sheet (t : ℝ) (a : Twin) (φ : K) : Twin :=
  fun z => wash t (fun θ => mix a θ φ z)

def surge (t : ℝ) (a : Twin) : Twin := wide_mix (mon t) a

def current (t : ℝ) (x y u v : Rad) : KC :=
  kip2 (pair u v) (surge t (feather x y))

def tint (x y u v : Rad) (θ φ : K) : KC :=
  kip2 (pair u v) (mix (feather x y) θ φ)

def hue (x y u v : Rad) (θ : K) : KC :=
  kip2 (pair u v) (mixAvg (feather x y) θ)

private theorem washed {f : K → Twin} (lf : LiftPacket f flood.set)
    (bf : ∀ θ, Band q (f θ)) (t) :
    let g := fun z => wash t (fun θ => f θ z)
    SoftZ g ∧ ∀ {b : Twin}, SoftZ b → kip2 b g = wash t (fun θ => kip2 b (f θ)) := by
  have bu : ∀ θ ∈ flood.set, Band q (farD t θ • f θ) :=
    fun θ _ => (bf θ).const_smul (farD t θ)
  have lu : LiftPacket (fun θ => farD t θ • f θ) flood.set :=
    (LiftsOn.id.fst.post (far_lifts t)).smul lf
  refine ⟨(band_integral bu lu).softZ,fun {b} hb => (kip_integral hb bu lu).trans ?_⟩
  exact integralZ_congr (fun _ _ => kip2_real_right ..)

theorem mix_family (ha : SoftZ a) (φ) {r : Set K} :
    LiftPacket (fun θ => mix a θ φ) r :=
  (compressed false).lifts (lift_const ha) .id (.const φ)

theorem avg_family (ha : SoftZ a) {r : Set K} : LiftPacket (mixAvg a) r :=
  lifts_mixAvg (lift_const ha) .id

theorem sheet_soft (ha : SoftZ a) (t φ) : SoftZ (sheet t a φ) :=
  let ⟨_,h⟩ := ha
  (washed (mix_family h.softZ φ) (fun θ => rot_band false h θ φ) t).1

theorem kip_sheet (ha : SoftZ a) (hb : SoftZ b) (t φ) :
    kip2 b (sheet t a φ) = wash t (fun θ => kip2 b (mix a θ φ)) :=
  let ⟨_,h⟩ := ha
  (washed (mix_family h.softZ φ) (fun θ => rot_band false h θ φ) t).2 hb

theorem surge_soft (ha : SoftZ a) (t) : SoftZ (surge t a) :=
  let ⟨_,h⟩ := ha
  (washed (avg_family h.softZ) (band_mixAvg h) t).1

theorem kip_surge (ha : SoftZ a) (hb : SoftZ b) (t) :
    kip2 b (surge t a) = wash t (fun θ => kip2 b (mixAvg a θ)) :=
  let ⟨_,h⟩ := ha
  (washed (avg_family h.softZ) (band_mixAvg h) t).2 hb

theorem Bill.swirled (ha : Bill q a) (θ) : Bill q (mixAvg a θ) := by
  rw [mixAvg_eq]
  exact ⟨avg_soft _ ha.soft θ,avg_price_norm _ ha.soft ha.price θ⟩

theorem Bill.surged (ha : Bill q a) (t) : Bill q (surge t a) := by
  obtain ⟨_,h⟩ := surge_soft ha.soft t
  refine ⟨h.softZ,h.price_knorm2_iff.mpr ?_⟩
  intro b hb pb
  rw [kip_surge ha.soft hb.softZ]
  apply cost_wash (lift_pairing hb.softZ (avg_family ha.soft))
  intro θ _ _
  rw [← zero_add q]
  exact Bill.kip ⟨hb.softZ,pb⟩ (ha.swirled θ)

theorem price_surge_sheets (ha : SoftZ a) (hb : SoftZ b)
    (h : ∀ φ, Price q (kip2 b (sheet t a φ))) : Price q (kip2 b (surge t a)) := by
  rw [kip_surge ha hb]
  simp_rw [mixAvg_eq, avg_pairing _ ha hb, wash, ← integralZ_smul]
  have l {r : Set (K × K)} : LiftsOn (fun z : K × K =>
      farD t z.1 • kip2 b (rot false z.1 z.2 a)) r :=
    (LiftsOn.id.fst.post (far_lifts t)).smul (lift_pairing hb
      ((compressed false).lifts (lift_const ha) (.fst .id) (.snd .id)))
  rw [integralZ_swap_finite l]
  refine price_circleZ ?_ (fun φ _ => ?_)
  · exact .integralZ_finite ((LiftsOn.id.snd.pair LiftsOn.id.fst).post l)
  · specialize h φ
    rw [kip_sheet ha hb] at h
    exact h

theorem current_eq (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (t) :
    current t x y u v = wash t (hue x y u v) :=
  kip_surge (feather_soft hx hy) (soft_pair hu hv) t

theorem hue_lifts (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) :
    Lifts (hue x y u v) :=
  lift_pairing (soft_pair hu hv) (avg_family (feather_soft hx hy))

theorem hue_eq (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (θ) :
    hue x y u v θ = integralZ circleZ (tint x y u v θ) := by
  rw [hue,mixAvg_eq]
  exact avg_pairing _ (feather_soft hx hy) (soft_pair hu hv) θ

theorem tint_lifts (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (θ) :
    Lifts (tint x y u v θ) :=
  lift_pairing (soft_pair hu hv) (rot_liftsφ false (feather_soft hx hy) θ)

theorem hue_cost (hx : Bird s i x) (hy : Bird t j y)
    (px : Bill 0 x) (py : Bill 0 y) (pu : Bill 0 u) (pv : Bill 0 v)
    (θ) : Price 0 (hue x y u v θ) := by
  rw [← zero_add (0:ℝ)]
  exact (pu.paired pv).kip ((bill_feather hx hy px py).swirled θ)

theorem film_overlap (ha : SoftZ a) (hb : SoftZ b) (n : kip2 a b ≠ 0) :
    ∃ C D, film a C D ≠ 0 ∧ film b C D ≠ 0 :=
  let ⟨T,d⟩ := eye_overlap ha hb n
  ⟨(turn T).1,(turn T).2,d⟩

theorem hue_shine (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (g : Gate θ)
    (ne : hue x y u v θ ≠ 0) :
    ∃ C D φ, eye u C ≠ 0 ∧ eye v D ≠ 0 ∧ Shine x y θ φ C D := by
  rw [hue_eq hx hy hu hv] at ne
  obtain ⟨φ,-,k⟩ := someIntegral ne
  obtain ⟨C,D,n,m⟩ := film_overlap (soft_pair hu hv)
    (rot_soft false (feather_soft hx hy) θ φ) k
  obtain ⟨n,l⟩ := eye_pair_support hu hv n
  exact ⟨_,_,_,n,l,shine hx hy g m⟩

private theorem thread {f : K → KC} (lf : Lifts f) (pf : ∀ θ, Price q (f θ))
    (d : ∀ {θ ψ}, Gate θ → Gate ψ → f θ ≠ 0 → f ψ ≠ 0 → Price p⋆ (θ-ψ)) (t) :
    Price (p⋆ + (-t + q)) (wash t f) := by
  apply diameter (((far_lifts t).smul lf).restrict _)
    (fun θ h => (far_price t h).smul (pf θ))
  intro θ h ψ g n m
  rw [smul_ne_zero_iff] at n m
  exact d (far_gate h n.1) (far_gate g m.1) n.2 m.2

section Cross

variable (hx : Brood i x) (hy : Brood j y) (apart : i ≠ j)
  (px : Bill 0 x) (py : Bill 0 y)
include hx hy apart px py

/-- TT* estimate. Overlaps at each latitude only span
price p in the mixing parameter. -/
theorem bill_sheet (t φ) : Bill ((p⋆-t)/2) (sheet t (feather x y) φ) := by
  let a := feather x y
  let b := sheet t a φ
  let r θ := mix a θ φ
  have pa : Bill 0 a := bill_feather hx.toBird hy.toBird px py
  have hb : SoftZ b := sheet_soft pa.soft _ _
  have pr (θ) : Bill 0 (r θ) := pa.swung θ φ
  suffices h : Price (p⋆-t) (kip2 b b) by
    rw [hb.integrableZ.kip2_self] at h
    exact (⟨hb,by zprice [h]⟩ : Bill ((p⋆-t)/2) b)
  rw [kip_sheet pa.soft hb]
  apply cost_wash (lift_pairing hb (mix_family pa.soft φ))
  intro θ h n
  change Price _ (kip2 (sheet t a φ) (r θ))
  rw [← kip2_conj_symm,kip_sheet pa.soft (pr θ).soft]
  apply Price.conj
  rw [show p⋆-t = p⋆+(-t+(0+0)) by ring]
  apply thread (lift_pairing (pr θ).soft (mix_family pa.soft φ))
    (fun ψ => (pr θ).kip (pr ψ))
  have hit {ψ} (g : Gate ψ) (m : kip2 (r θ) (r ψ) ≠ 0) : Price p⋆ (θ-ψ) :=
    let ⟨_,_,v,w⟩ := film_overlap (pr θ).soft (pr ψ).soft m
    (shine hx.soft hy.soft (far_gate h n) v).lat hx hy apart (shine hx.soft hy.soft g w)
  intro _ _ f g v w
  exact (hit f v).sub_symm.sub_trans (hit g w)

theorem tt_current (pu : Bill 0 u) (pv : Bill 0 v) (t) :
    Price ((p⋆-t)/2) (current t x y u v) := by
  have b := pu.paired pv
  rw [← zero_add ((p⋆-t)/2)]
  exact price_surge_sheets (feather_soft hx.soft hy.soft) b.soft
    (fun φ => b.kip (bill_sheet hx hy apart px py t φ))

end Cross

def test (C D : Zond) (e : HH) : Twin := fun z => seed (turn (C,D)) z • e

theorem lab (a C D e) : kip2 (test C D e) a = kip e (film a C D) := by
  unfold test
  rw [← kip2_conj_symm,seed_lab,kip_conj_symm]; rfl

theorem test_soft (C D e) : SoftZ (test C D e) := (soft_seed _).smul_const e

theorem lab_full (n : film a C D ≠ 0) :
    ∃ e : HH, Price 0 e ∧ kip2 (test C D e) a ≠ 0 ∧
      kip2 (test C D e) a = (knorm (film a C D) : KC) := by
  have h := knorm_pos.mpr n
  refine ⟨(knorm (film a C D))⁻¹ • film a C D,?_,?_⟩
  · rw [← price_knorm_iff,← complex_act,knorm_smul,KC.abs_ofK,
      abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
    exact Price.one
  · rw [lab,kip_real_left,kip_self,← knorm_sq,KC.smul_def,
      ← KC.ofK_mul,pow_two,inv_mul_cancel_left₀ h.ne']
    simp [h.ne']

section Span

variable (hx : Brood i x) (hy : Brood j y) (apart : i ≠ j)
  (px : Bill 0 x) (py : Bill 0 y)
include hx hy apart px py

/-- The coherent kernel: pointwise size and support. -/
private theorem trace (n : film (sheet t (feather x y) φ) C D ≠ 0) :
    Price (3*p⋆-t) (film (sheet t (feather x y) φ) C D) ∧
      ∃ θ, Low t θ ∧ Shine x y θ φ C D := by
  obtain ⟨e,pe,k,eq⟩ := lab_full n
  have f := feather_soft hx.soft hy.soft
  have d := test_soft C D e
  rw [kip_sheet f d] at k eq
  have hit {θ} (g : Gate θ) (l : kip2 (test C D e) (mix (feather x y) θ φ) ≠ 0) :
      Shine x y θ φ C D :=
    shine hx.soft hy.soft g (fun z => l (by rw [lab,z,kip_zero_right]))
  constructor
  · have h := thread (lift_pairing d (mix_family f φ))
      (fun θ => by rw [lab]; exact pe.kip (mix_small hx hy px py θ φ C D))
      (fun g h v w => (hit g v).lat hx hy apart (hit h w)) t
    rw [eq] at h
    rw [← price_knorm_iff]
    zprice [h]
  · obtain ⟨θ,h,l⟩ := someIntegral k
    rw [smul_ne_zero_iff] at l
    exact ⟨θ,far_low h l.1,hit (far_gate h l.1) l.2⟩

end Span

def slide (a : Twin) (z : Zond × Zond) := film a z.1 z.2

theorem slide_soft (ha : SoftZ a) : SoftZ (slide a) :=
  let ⟨_,h⟩ := soft_eye ha
  (orth_turn.band_comp h).softZ

theorem moyal_slide (ha : SoftZ a) (hb : SoftZ b) (h : Price q (kip2 (slide a) (slide b))) :
    Price q (kip2 a b) := by
  rw [moyal ha hb]
  have e : kip2 (slide a) (slide b) = kip2 (eye a) (eye b) :=
    orth_turn.integralZ_comp
      ((soft_eye ha).bilinear (soft_eye hb) kipLinear).integrableZ
  rw [← e]
  zprice [h,ExactPrice.fourierScale Duo]

private theorem card_zond : Nat.card (Cart.Index Zond) = 8 := by
  have hc : Nat.card (Cart.Index Sp) = 4 := by
    change Nat.card (Sigma (fun _ : Fin 4 => Unit)) = _
    simp [Nat.card_eq_fintype_card]
  change Nat.card (Cart.Index Sp ⊕ Cart.Index Sp) = _
  rw [Nat.card_sum,hc]

theorem schur_current (hx : Brood i x) (hy : Brood j y) (apart : i ≠ j)
    (px : Bill 0 x) (py : Bill 0 y) (pu : Bill 0 u) (pv : Bill 0 v) (ht : 0 ≤ t) :
    Price (3*p⋆-9*t) (current t x y u v) := by
  have a := feather_soft hx.soft hy.soft
  have b := soft_pair pu.soft pv.soft
  apply price_surge_sheets a b
  intro φ
  have c := sheet_soft a t φ
  let g z := knorm (slide (sheet t (feather x y) φ) z)
  have ig : IntegrableZ g volumeZ := int_knorm (slide_soft c).integrableZ
  have bits {C D} (n : g (C,D) ≠ 0) :
      Price (3*p⋆-t) (g (C,D)) ∧ ∃ θ, Low t θ ∧ Shine x y θ φ C D := by
    rw [show g (C,D) = knorm (film (sheet t (feather x y) φ) C D) from rfl] at n ⊢
    rw [price_knorm_iff]
    exact trace hx hy apart px py (fun e => n (knorm_eq_zero.mpr e))
  have size (C D) : Price (3*p⋆-t) (g (C,D)) := by
    by_cases n : g (C,D) = 0
    · rw [n]; exact Price.zero
    exact (bits n).1
  apply moyal_slide b c
  rw [show 3*p⋆-9*t = (3*p⋆-t) + (Nat.card (Cart.Index Zond) : ℝ) * -t by
    rw [card_zond]; push_cast; ring]
  apply schur pu.eye_cost.int_sq (by simpa using pu.eye_cost.price_sq)
    pv.eye_cost.int_sq (by simpa using pv.eye_cost.price_sq)
    ig (fun _ => knorm_nonneg _)
  · exact fun C => price_diameter (int_slice ig C) (size C) (fun _ _ n m =>
      let ⟨_,l,r⟩ := (bits n).2
      let ⟨_,_,s⟩ := (bits m).2
      r.width₂ hx hy apart s ht l)
  · intro D
    refine price_diameter (f := fun C => g (C,D)) (int_slice (int_swap ig) D)
      (fun C => size C D) (fun _ _ n m =>
        let ⟨_,l,r⟩ := (bits n).2
        let ⟨_,_,s⟩ := (bits m).2
        r.width₁ hx hy apart s ht l)
  · exact ((slide_soft b).bilinear (slide_soft c) kipLinear).integrableZ
  · intro z w
    rw [knorm_kc,mul_comm]
    refine (kip_abs_le ..).trans_eq ?_
    rw [slide,film_pair pu.soft pv.soft,knorm_comb]

end

/-!
## Mismatch estimate

When a wide cut excludes the scales compatible with an incoming
plane pair, the contribution gains powers by a bracket constraint
and an angular average.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

open Pack.Mixer Pack.Mixer.Sweep

variable {s t : ℝ} {i j : Side} {x y u v : Rad} {z w : Sp} {Z W : Zond}
variable {q : ℝ} {C D : Zond} {a : Twin} {θ ψ φ : K}
variable [DispatchTheory] {b : Twin}

theorem adj_surge (ha : SoftZ a) (hb : SoftZ b) (t) :
    kip2 (surge t a) b = kip2 a (surge t b) :=
  (DispatchTheory.wideLaws (mon_pos t)).adj_mix ha hb

theorem helic_surge (h : twinHelic a) (ha : SoftZ a) (t) : twinHelic (surge t a) := by
  intro α β z w i j
  simp only [surge,wide_mix,integralZ_apply,Pi.smul_apply,h.avg ha.lifts _ α β]
  simp only [← mul_smul_comm, integralZ_const_mul_c]

theorem dual_restore (ha : SoftZ a) (h : twinHelic a) (hb : SoftZ b) :
    kip2 a b = kip2 a (restore b) := by
  let r α (u : Duo) := (phase α u.1,phase (-α) u.2)
  have o (α) : KOrth (r α) := by
    intro u v
    simp only [r,pairZ_prod,kOrth_phase _ _ _]
  have l : Lifts (fun u : K × Duo => r u.1 u.2) := by
    exact .pair (free_spC.lifts LiftsOn.id.fst.phase LiftsOn.id.snd.fst)
      (free_spC.lifts LiftsOn.id.fst.neg.phase LiftsOn.id.snd.snd)
  refine (mean_orth circleZ_mass r o l (f := fun z => kip (a z) (b z))
    (ha.bilinear hb kipLinear).integrableZ).2.trans (integralZ_congr (fun z _ => ?_))
  have e (i j) (α) : -(winding i * α + winding j * -α) =
    (winding j - winding i) * α := by ring
  simp only [r,kip_pi,kip_kc,h _ _,restore,integralZ_sum,map_mul,KC.conj_phase,
    e, ← integralZ_const_mul_c]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    integralZ_congr (fun α _ => ?_)))
  rw [mul_comm (KC.phase _),mul_assoc]

theorem adj_dyed (a b) : kip2 (dyed a) b = kip2 a (dyed b) := by
  simp only [kip2,dyed,kip_real_left,kip_real_right]

theorem restore_soft (ha : SoftZ a) : SoftZ (restore a) := by
  obtain ⟨p,h⟩ := ha
  have le := le_max_left p 0
  exact (DispatchTheory.restoreLaws.band (le_max_right ..) (h.mono le le)).softZ

theorem focus_band (Z W e) : Band 0 (focusTwin Z W (dyed (test Z W e))) := by
  let c := (Z.1,W.1)
  let d := (Z.2,W.2)
  let δ := pairZ d (c - (1/2 : K) • c)
  have eq : focusTwin Z W (dyed (test Z W e)) = fun z =>
      (dye (c+z) : KC) • KC.phase δ • kVac z • e := by
    rw [dyed_coe]
    funext z
    rw [focusTwin,smul_comm]
    congr 1
    have m : -pairZ Z.2 z.1 - pairZ W.2 z.2 = - pairZ d z := by
      rw [pairZ_prod,neg_add,sub_eq_add_neg]
    rw [m]
    change KC.phase _ • ((KC.phase (pairZ d (c + z - (1/2 : K) • c)) *
      kVac (c+z-c)) • e) = _
    rw [add_sub_cancel_left,mul_smul,smul_smul,← KC.phase_add,add_sub_right_comm,
      pairZ_add_right,add_comm _ (pairZ d z), neg_add_cancel_left]
  rw [eq]
  exact band_glass ((dye_lifts.afterAll (.add (.const c) .id)).ofK)
    ((band_kVac.smul_const e).const_smul (KC.phase δ))
    (fun z _ => (dye_hol.comp (.add (.const c) .id) (fun _ _ => trivial)).linear
      (Algebra.linearMap K KC))

/-- Coherent support of the adjoint large mixer is bracket-restricted. -/
theorem bracket (ha : SoftZ a) (h : twinHelic a)
    (pz : Price (-p⋆) Z) (pw : Price (-p⋆) W)
    (n : film (dyed (surge t a)) Z W ≠ 0) :
    Price (-max t p⋆) (twX Z W) := by
  obtain ⟨e,-,k,-⟩ := lab_full n
  have b := dyed_soft (test_soft Z W e)
  rw [← kip2_conj_symm,adj_dyed,dual_restore (surge_soft ha t) (helic_surge h ha t) b,
    adj_surge ha (restore_soft b)] at k
  rw [← add_zero p⋆]
  apply DispatchTheory.large_bracket le_rfl (by linarith [p_bounds.1])
    (mon_pos t) (ExactPrice.mon t).low pz pw (focus_band Z W e)
  intro z
  apply k
  change surge _ _ = 0 at z
  rw [z,kip2_zero_right,map_zero]

/-! ## Capping the dye -/

private theorem soft_switch (ha : SoftZ a) {f : Duo → K}
    (lf : Lifts f) (hf : Hol f Set.univ) :
    SoftZ (fun z => (K.smoothTransition (f z) : KC) • a z) := by
  obtain ⟨p,h⟩ := ha
  obtain ⟨q,d⟩ := (hf.mono (Set.subset_univ (disc _ 0))).exists_price (sub_one_lt (-p))
  let r := max p (max (-p) (-p-q))
  have le : p ≤ r := le_max_left ..
  refine (band_glass lf.smoothTransition.ofK (h.mono le le) ?_).softZ
  intro z n
  apply Hol.linear _ (Algebra.linearMap K KC)
  apply (hol_smoothTransition (f z)).comp (hf.mono (Set.subset_univ _))
  intro y hy
  have e : y ∈ disc (-p) z := High.mono hy (le_max_of_le_right (le_max_left ..))
  refine ((hf.mono (Set.subset_univ _)).high_sub_disc (fun u hu => d u ?_)
    e mem_disc_self hy).mono ?_
  · rw [sub_zero]
    exact (h.support z n).landed (High.price hu)
  · have : -p-q ≤ r := le_max_of_le_right (le_max_right ..)
    linarith

private def stopd (q : ℝ) (z : Duo) : K :=
  K.smoothTransition (2 - dye z * mon (-q))

private def capped (q : ℝ) (a : Twin) : Twin :=
  fun z => (stopd q z : KC) • dyed a z

private theorem capped_bill (ha : Bill 0 a) (q) : Bill q (capped q a) := by
  rw [show Bill q (capped q a) = Bill (q+0) (capped q a) by rw [add_zero]]
  apply ha.via
  · exact soft_switch (dyed_soft ha.soft)
      (.sub (.const _) (dye_lifts.mul (.const _))) (.sub (.const _) (dye_hol.mul (.const _)))
  intro z p hp
  rw [capped,complex_act,dyed,smul_smul]
  apply Price.smul _ hp
  by_cases n : stopd q z = 0
  · rw [n,zero_mul]; exact Price.zero
  have le : dye z * mon (-q) ≤ 2 := by
    by_contra! g
    exact n (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr g.le))
  have s : Price 0 (stopd q z) :=
    Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)
  zprice +sign [dye_nonneg z,le,s]

private theorem capped_film
    (h : ∀ z w, Price 0 (z-Z.1) → Price 0 (w-W.1) → High q (dye (z,w))) :
    film (capped q a) Z W = film (dyed a) Z W := by
  apply eye_eq
  rintro ⟨z,w⟩ d
  have l : dye (z,w) * mon (-q) ≤ 1 := by zprice +sign [h z w d.fst d.snd]
  rw [capped,complex_act,stopd,K.smoothTransition.one_of_one_le (by karith [l]),one_smul]

/-! ## The overlap integral -/

theorem Bill.sliding (ha : Bill q a) : Bill q (slide a) := by
  refine Bill.of_sq (slide_soft ha.soft) ?_
  exact (orth_turn.integralZ_comp ha.eye_cost.int_sq).symm ▸ ha.eye_cost.price_sq

private def patch (x y : Rad) (t : ℝ) : Set (Zond × Zond) :=
  {z | eye x z.1 ≠ 0 ∧ eye y z.2 ≠ 0 ∧ Price (-max t p⋆) (twX z.1 z.2)}

private theorem thin_patch {r}
    (hx : Bird s i x) (hy : Brood j y) (px : Bill 0 x) (py : Bill 0 y)
    (hi : HighFly r (mate j) x) (t) :
    Saving (fun z => knorm (slide (pair x y) z)^2) (p⋆+r-max t p⋆) (patch x y t) := by
  rw [← zero_add (p⋆+r-max t p⋆)]
  apply ((px.paired py).sliding.saving Set.univ).step (fun a z => (z.1,orbit a z.2))
  · intro a v w; rw [pairZ_prod,pairZ_prod v w,orth_orbit _ _ _]
  · exact .pair LiftsOn.id.snd.fst (.pair
      (lifts_azimuth LiftsOn.id.fst LiftsOn.id.snd.snd.fst)
      (lifts_azimuth LiftsOn.id.fst LiftsOn.id.snd.snd.snd))
  · intro _ _; simp only [slide,film_pair hx.soft hy.soft,knorm_comb,hy.norm_orbit]
  · exact fun _ _ _ => trivial
  · rintro z a ha b hb ⟨n,v,k⟩ ⟨-,w,l⟩
    apply turn_half ha hb
    apply (hy.home w).angle (hx.nest n).price (hi n) (le_max_right ..) l (hy.home v) k
    simp only [orbit,← spin_mul,← KS3.az_add,sub_add_cancel]

private theorem mismatch_patch {r}
    (hx : Bird s i x) (hy : Brood j y) (px : Bill 0 x) (py : Bill 0 y)
    (hi : HighFly r (mate j) x)
    (hu : helic u) (hv : helic v) (pu : Bill 0 u) (pv : Bill 0 v)
    (hue : ∀ Z W, (Z,W) ∈ patch x y t → ∀ z w, Price 0 (z-Z.1) → Price 0 (w-W.1) →
      Price q (dye (z,w))) :
    Price ((p⋆+r-max t p⋆)/2 + q) (current t x y u v) := by
  let g := surge t (pair u v)
  let f z := kip (slide (dyed g) z) (slide (pair x y) z)
  have pg : Bill 0 g := (pu.paired pv).surged t
  have a := dyed_soft pg.soft
  have b := soft_pair hx.soft hy.soft
  have sub (z) (n : f z ≠ 0) : z ∈ patch x y t := by
    unfold f slide at n
    have ng : film (dyed g) z.1 z.2 ≠ 0 := fun e => n (by rw [e,kip_zero_left])
    have nx : film (pair x y) z.1 z.2 ≠ 0 := fun e => n (by rw [e,kip_zero_right])
    obtain ⟨ny,nz⟩ := eye_pair_support hx.soft hy.soft nx
    exact ⟨ny,nz,bracket (pu.paired pv).soft (twinHelic_pair hu hv)
      (hx.nest ny).price (hy.home nz).price ng⟩
  unfold current feather
  rw [← adj_surge (pu.paired pv).soft (dyed_soft b)]
  rw [← adj_dyed]
  apply moyal_slide a b
  change Price _ (integralZ volumeZ f)
  by_contra no
  obtain ⟨c,lt,low⟩ := not_price_iff.mp no
  obtain ⟨d,l,h⟩ := exists_between (sub_lt_iff_lt_add'.mpr lt)
  have cap := (capped_bill pg d).sliding
  have cheap : Price (((p⋆+r-max t p⋆)+2*d)/2) (integralZ volumeZ f) := by
    apply (thin_patch hx hy px py hi t).CS (f := f) cap.int_sq cap.price_sq
      ((slide_soft a).bilinear (slide_soft b) kipLinear).integrableZ sub
    intro z
    by_cases n : f z = 0
    · rw [n,knorm_zero]
      exact mul_nonneg (knorm_nonneg _) (knorm_nonneg _)
    have e : slide (capped d g) z = slide (dyed g) z :=
      capped_film (fun _ _ u v => (hue _ _ (sub z n) _ _ u v).high h)
    unfold f
    rw [e,knorm_kc,mul_comm]
    exact kip_abs_le ..
  zprice [low,cheap,l]

theorem mismatch {r}
    (hx : Bird s i x) (hy : Brood j y) (px : Bill 0 x) (py : Bill 0 y)
    (hi : HighFly r (mate j) x)
    (hu : helic u) (hv : helic v) (pu : Bill 0 u) (pv : Bill 0 v) (t) :
    Price ((p⋆+r-max t p⋆)/2) (current t x y u v) := by
  have l : -p⋆ ≤ 0 := by linarith [p_bounds.1]
  rw [← add_zero ((p⋆+r-max t p⋆)/2)]
  apply mismatch_patch hx hy px py hi hu hv pu pv
  rintro Z W ⟨n,m,-⟩ z w d e
  exact dye_price ⟨(hx.nest n).price.fst.landed (d.mono l),
    (hy.home m).price.fst.landed (e.mono l)⟩

theorem same_current
    (hx : Brood i x) (hy : Brood i y) (px : Bill 0 x) (py : Bill 0 y)
    (hu : helic u) (hv : helic v) (pu : Bill 0 u) (pv : Bill 0 v)
    (le : t ≤ p⋆) :
    Price (2.5*p⋆) (current t x y u v) := by
  rw [show 2.5*p⋆ = (p⋆+p⋆-max t p⋆)/2 + 2*p⋆ by rw [max_eq_right le]; ring]
  apply mismatch_patch hx.toBird hy px py (hx.clear (mate_ne i).symm) hu hv pu pv
  rintro Z W ⟨n,m,b⟩ z w d e
  rw [max_eq_right le] at b
  have f := hx.home n
  have g := hy.home m
  have dt := f.small_det g le_rfl b
  unfold dye detSq
  have j := g.price.fst.landed (e.mono (by linarith [p_bounds.1]))
  have ds := dt.landed (free_spdet.price_sub f.price.fst j d e (by simp) (by simp))
  rw [← KC.sq_abs]
  dsimp only
  zprice [plank_price,ds]

end

/-!
## The weight multiplier

Besides polar mixing the flat interaction has a logarithmic
determinant weight. Here are its coherent mapping properties.
The trick is the same plane-cut used elsewhere in the wave analysis:
even at moderate cutoff we have *exact* equality against a contraction
on the second side, with quality depending on the width in that slot,
not that of the slot we are tracking.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

open Pack.Mixer Pack.Mixer.Sweep

variable {s t : ℝ} {i j : Side} {x y u v : Rad} {z w : Sp} {Z W : Zond}
variable {q : ℝ} {C D : Zond} {a : Twin} {θ ψ φ : K}
variable [DispatchTheory] {b : Twin}
variable [AFTheory] [AFCutTheory] {L : K}

def frost (L : K) (z : Duo) : K := plank^2 * afWeight L z

def frostCut (q : ℝ) (L : K) (z : Duo) : K :=
  plank^2 * afWeightCut (mon (p⋆-q)) L z

def prism (W : Duo → K) (x y u v : Rad) : KC :=
  kip2 (pair u v) (weightOp W (pair x y))

def lineSum (W : Duo → K) (y v : Rad) (z : Sp) : KC :=
  ∫ᶻ w, W (z,w) • kip (v w) (y w)

variable {d : Duo → K}

theorem prism_twin (d x y u v) :
    prism d x y u v = ∫ᶻ z, d z • kip (pair u v z) (pair x y z) := by
  simp only [prism,kip2,weightOp,kip_real_right]

theorem prism_line (ld : Lifts d) (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) :
    prism d x y u v = kip2 u (fun z => lineSum d y v z • x z) := by
  rw [prism_twin,volumeZ_prod]
  · apply integralZ_congr; intro z _
    dsimp only
    rw [kip_smul_right,mul_comm,lineSum,← integralZ_const_mul_c]
    exact integralZ_congr (fun w _ => (congrArg (d (z,w) • ·)
      (kip_comb (u z) (v w) (x z) (y w))).trans (mul_smul_comm ..).symm)
  · exact ((soft_pair hu hv).bilinear (soft_pair hx hy)
      kipLinear).integrableZ.smul_left (ld.restrict _)

theorem prism_price (ld : Lifts d) (px : Bill 0 x) (py : Bill 0 y)
    (pu : Bill 0 u) (pv : Bill 0 v)
    (h : ∀ z, pair x y z ≠ 0 → Price q (d z)) :
    Price q (prism d x y u v) := by
  have a := px.paired py
  have b := pu.paired pv
  have c := a.int.smul_left (ld.restrict _)
  rw [← zero_add q,← zero_add (0+q)]
  refine b.int.price_kip2 c b.price (price_knorm2_of_pointwise a.int c ?_ a.price)
  intro z r k
  by_cases n : pair x y z = 0
  · rw [n,smul_zero]; exact Price.zero
  rw [add_comm]
  exact (h z n).smul k

theorem frost_lifts (L) : Lifts (frost L) :=
  .mul (.const _) ((LiftsOn.pair (.const L) .id).post lifts_afWeight)

private theorem cut_aux {f : K → K → Duo → K}
    (lf : LiftsOn (fun p : K × K × Duo => f p.1 p.2.1 p.2.2) {p | 0 < p.1})
    {T} (h : 0 < T) (L) : Lifts (f T L) :=
  lf.comp (.pair (.const T) (.pair (.const L) .id)) (fun _ _ => h)

theorem cut_lifts (q L) : Lifts (frostCut q L) :=
  .mul (.const _) (cut_aux lifts_afWeightCut (mon_pos _) L)

theorem frost_eq (L z) : frost L z =
    dye z * (K.log (2*K.sqrt (detSq z)) + L - K.real Bessel.eulerJ - 1) :=
  (mul_assoc ..).symm

theorem frost_price (hl : Price 0 L) {z} (pz : Price (-p⋆) z) :
    Price 0 (frost L z) := by
  rw [frost_eq]; zprice [Price.log (2*K.sqrt (detSq z)),hl,dye_price pz]

theorem frost_prism (hl : Price 0 L)
    (hx : Bird s i x) (hy : Bird t j y)
    (px : Bill 0 x) (py : Bill 0 y) (pu : Bill 0 u) (pv : Bill 0 v) :
    Price 0 (prism (frost L) x y u v) :=
  prism_price (frost_lifts _) px py pu pv (fun _ ne => frost_price hl (hx.pair_price hy ne))

theorem prism_sub (d f x y u v) :
    prism d x y u v - prism f x y u v = prism (fun z => d z - f z) x y u v := by
  simp only [prism_twin,sub_smul,integralZ_sub]

theorem precision (px : Bill 0 x) (py : Bill 0 y) (pu : Bill 0 u) (pv : Bill 0 v) (q L) :
    Price (2*p⋆+2*q) (prism (frostCut q L) x y u v - prism (frost L) x y u v) := by
  rw [prism_sub]
  apply prism_price ((cut_lifts ..).sub (frost_lifts _)) px py pu pv
  intro z _
  rw [frostCut,frost,← mul_sub]
  have h := price_afWeightCut (mon_pos (p⋆-q)) (ExactPrice.mon _).low L z
  rw [Pi.sub_apply] at h
  zprice [plank_price,h]

theorem line_lifts (ld : Lifts d) (hy : SoftZ y) (hv : SoftZ v) : Lifts (lineSum d y v) := by
  have k := (hv.bilinear hy kipLinear).integrableZ
  refine .integralZ ((ld.restrict _).smul (k.lifts.afterAll LiftsOn.id.snd)) ?_
  obtain ⟨s,a,b,c⟩ := k.support
  exact ⟨s,a,b,fun _ _ _ h n => c _ h (right_ne_zero_of_smul n)⟩

private theorem cut_swap (q L z w) : frostCut q L (z,w) = frostCut q L (w,z) := by
  unfold frostCut afWeightCut
  rw [← detSq_swap (z,w)]
  rw [Prod.swap_prod_mk]

theorem cut_hol (hy : Bird s j y) (hv : SoftZ v) (q L z) :
    Hol (lineSum (frostCut q L) y v) (disc q z) := by
  apply hol_integralZ
  · intro w _
    by_cases n : y w = 0
    · simp only [n,kip_zero_right,smul_zero]
      exact .const _
    simp_rw [fun u => cut_swap q L u w]
    have h := hol_afWeightCut (hy.dwell n).cost.price (mon_pos (p⋆-q))
      (q := -(p⋆-q)) (by zprice []) L z
    rw [show p⋆ + -(p⋆-q) = q by ring] at h
    exact .smul (.mul (.const _) h) (.const _)
  · exact fun u _ => (hv.bilinear hy.soft kipLinear).integrableZ.smul_left
      ((cut_lifts q L).afterAll (.pair (.const u) .id))

theorem density_band (hy : Bird t j y) (hv : Bird t j v) :
    PhaseBand p⋆ t (fun z => kip (v z) (y z)) where
  lifts := (hv.soft.bilinear hy.soft kipLinear).lifts
  support z n := (hy.dwell (fun e => n (by rw [e,kip_zero_right]))).cost.price
  hol z := ((hv.demod z).bilinear (hy.demod z) kipLinear).congr (by
    intro u _
    change kip (_ • _) (_ • _) = _
    rw [kip_smul_left,kip_smul_right,← mul_assoc, KC.conj_phase, ← KC.phase_add,
      neg_add_cancel,KC.phase_zero,one_mul])

theorem melt (hy : Bird t j y) (hv : Bird t j v) (pz : Low (-p⋆) z)
    (h : t < q) (L) :
    lineSum (frostCut q L) y v z = lineSum (frost L) y v z := by
  simp only [lineSum,frostCut,frost,mul_smul,integralZ_smul]
  rw [slice_afWeightCut (density_band hy hv) pz (mon_pos (p⋆-q)) (by zprice [h])]

/-- Coherent overlap up to width t. -/
def Brush (t : ℝ) (x u : Rad) : Prop :=
  ∃ Z W, eye x Z ≠ 0 ∧ eye u W ≠ 0 ∧ Price (-t) (Z-W)

theorem brush_glass (hx : SoftZ x) (hu : SoftZ u)
    {d : Sp → KC} (good : ClearGlass t x d)
    (n : kip2 u (fun z => d z • x z) ≠ 0) : Brush t x u :=
  let ⟨_,m,k⟩ := eye_overlap hu (good.soft hx) n
  let ⟨_,r,h⟩ := good.recoil hx k
  ⟨_,_,r,m,h⟩

theorem frost_hit (hx : Bird s i x) (hy : Bird t j y)
    (hu : SoftZ u) (hv : Bird t j v)
    (n : prism (frost L) x y u v ≠ 0) : Brush t x u := by
  rw [prism_line (frost_lifts _) hx.soft hy.soft hu hv.soft] at n
  refine brush_glass hx.soft hu
    ⟨hy.lower,line_lifts (frost_lifts _) hy.soft hv.soft,?_⟩ n
  intro r h z z' m d
  refine (cut_hol hy hv.soft r L z').congr (fun w e => melt hy hv ?_ h L)
  have c : Price 0 (w-z) :=
    ((High.price e).mono (hy.lower.trans h.le)).sub_trans d
  zprice [c,(hx.dwell m).cost,p_bounds.1]

theorem frost_side (hy : Bird t i y) (hv : Bird s j v)
    (n : prism (frost L) x y u v ≠ 0) : i = j := by
  rw [prism_twin] at n
  obtain ⟨z,-,m⟩ := someIntegral n
  have k := right_ne_zero_of_smul m
  have k₁ : pair x y z ≠ 0 := fun e => k (by rw [e,kip_zero_right])
  have k₂ : pair u v z ≠ 0 := fun e => k (by rw [e,kip_zero_left])
  exact (hy.dwell (pair_ne_zero k₁).2).sep (hv.dwell (pair_ne_zero k₂).2)

theorem frost_dry (hy : Bird s j y)
    (px : Bill 0 x) (py : Bill 0 y) (pu : Bill 0 u) (pv : Bill 0 v)
    (lo : 0 ≤ q) (h : ¬ Brush q x u) (L) :
    Price (2*p⋆+2*q) (prism (frost L) x y u v) := by
  have e : prism (frostCut q L) x y u v = 0 := by
    rw [prism_line (cut_lifts ..) px.soft py.soft pu.soft pv.soft]
    by_contra n
    refine h (brush_glass px.soft pu.soft ⟨lo,line_lifts (cut_lifts ..) py.soft pv.soft,?_⟩ n)
    exact fun _ gt _ z _ _ => (cut_hol hy pv.soft q L z).mono (fun _ d => High.mono d gt.le)
  simpa only [neg_sub,e,sub_zero] using (precision px py pu pv q L).neg

end

/-!
## The three pieces together
-/

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

open Pack.Mixer Pack.Mixer.Sweep

variable {s t : ℝ} {i j : Side} {x y u v : Rad} {z w : Sp} {Z W : Zond}
variable {q : ℝ} {C D : Zond} {a : Twin} {θ ψ φ : K}
variable [DispatchTheory] {b : Twin}
variable [AFTheory] [AFCutTheory] {L : K}

def quill (L : K) (x y u v : Rad) : KC :=
  plank^2 • afO L x y u v

def haven (t : ℝ) (L : K) (x y u v : Rad) : KC :=
  quill L x y u v - current t x y u v

def pit (g : K → KC) (θ : K) : KC :=
  foldD θ • (g θ - g 0)

def pen (t : ℝ) (g : K → KC) (θ : K) : KC :=
  nearD t θ • g θ - foldD θ • g 0

/-! ## Expansion -/

theorem hue_zero (x y u v) : hue x y u v 0 = kip2 (pair u v) (feather x y) := by
  rw [hue,mixAvg_eq,avg_zero]

theorem avg_dyed (a θ) : mixAvg (dyed a) θ = dyed (mixAvg a θ) := by
  funext z
  simp only [mixAvg_circle,mix_dyed]
  unfold dyed
  rw [mixAvg_circle,integralZ_smul]

private theorem fm_dyed (a) : mixFM (dyed a) = dyed (mixFM a) := by
  funext z
  rw [mixFM]
  simp only [avg_dyed]
  simp only [dyed,mixFM,← integralZ_smul,← smul_sub]
  exact integralZ_congr (fun _ _ => smul_comm ..)

private theorem liquid (ha : SoftZ a) :
    SoftZ (mixFM a) ∧ ∀ {b : Twin}, SoftZ b →
    let d := pit (fun θ => kip2 b (mixAvg a θ))
    LiftsOn d flood.set ∧ kip2 b (mixFM a) = integralZ flood d := by
  obtain ⟨p,h⟩ := ha
  let f θ := foldD θ • (mixAvg a θ - a)
  have l : LiftPacket f flood.set := by
    have t := lifts_mixFM_integrand (fun (_:K) (_ : _ ∈ Set.univ) => h) (lift_const h.softZ)
    exact t.comp (.pair (.const 0) .id) (fun u c => ⟨trivial, (boxZ_set_k ..) ▸ c⟩)
  have g : ∀ θ ∈ flood.set, Band p (f θ) :=
    fun θ _ => ((band_mixAvg h θ).sub h).const_smul (foldD θ)
  refine ⟨(band_integral g l).softZ, fun {b} hb => ?_⟩
  dsimp only
  have e : pit (fun θ => kip2 b (mixAvg a θ)) = fun θ => kip2 b (f θ) := by
    funext θ
    rw [pit, mixAvg_eq a 0, avg_zero]
    unfold f
    rw [kip2_real_right, kip2_sub_right]
  rw [e]
  exact ⟨lift_pairing hb l,kip_integral hb g l⟩

private theorem scaled (hu : SoftZ u) (hv : SoftZ v) {c : K}
    (e : c • a = b) (lb : Lifts b) :
    c • kip2 u (contract a v) = kip2 (pair u v) b := by
  rw [← kip2_contract lb hu hv,← e,← kip2_real_right,
    ← complex_act,← contract_smul_left,complex_act]

section

variable (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v)
include hx hy hu hv

theorem pit_lifts : LiftsOn (pit (hue x y u v)) flood.set :=
  ((liquid (feather_soft hx hy)).2 (soft_pair hu hv)).1

theorem quill_eq (L) :
    quill L x y u v =
    prism (frost L) x y u v + integralZ flood (pit (hue x y u v)) := by
  let k := feather x y
  have e : plank^2 • afOrderOp L (pair x y) =
      weightOp (frost L) (pair x y) + mixFM k := by
    unfold k feather
    rw [fm_dyed]
    funext z
    simp only [Pi.smul_apply,Pi.add_apply,weightOp,frost,dyed,dye,afOrderOp,smul_add,smul_smul]
  have lk := liquid (feather_soft hx hy)
  have eq : kip2 (pair u v) (mixFM k) = integralZ flood (pit (hue x y u v)) :=
    (lk.2 (soft_pair hu hv)).2
  rw [quill,afO,afOrder,prism,← eq,← kip2_add_right]
  exact scaled hu hv e (((frost_lifts L).smul (soft_pair hx hy).lifts).add lk.1.lifts)

omit hx hy hu hv in
private theorem wide_dyed (a t) : plank^2 • wide_op (mon t) a = surge t (dyed a) := by
  funext z
  rw [surge,Pi.smul_apply,wide_op,smul_smul]
  change dye z • _ = _
  rw [wide_mix,wide_mix,← integralZ_smul]
  apply integralZ_congr
  intro θ _
  dsimp only
  rw [avg_dyed,smul_comm]
  rfl

theorem current_box (t) :
    current t x y u v = plank^2 • wide_box (mon t) x y u v :=
  (scaled hu hv (wide_dyed _ _) (surge_soft (feather_soft hx hy) _).lifts).symm

end

theorem pen_eq (t g θ) : pen t g θ = pit g θ - farD t θ • g θ := by
  rw [pen,nearD,sub_smul,pit,smul_sub,sub_right_comm]

theorem pen_lifts (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (t) :
    LiftsOn (pen t (hue x y u v)) flood.set := by
  rw [funext (pen_eq _ _)]
  exact (pit_lifts hx hy hu hv).sub (((far_lifts t).smul (hue_lifts hx hy hu hv)).restrict _)

theorem haven_eq (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (t L) :
    haven t L x y u v =
    prism (frost L) x y u v + integralZ flood (pen t (hue x y u v)) := by
  rw [haven,quill_eq hx hy hu hv,current_eq hx hy hu hv,add_sub_assoc,
    funext (pen_eq _ _), integralZ_sub]; rfl

theorem quill_price (hL : Price 0 L) (hx : Bird s i x) (hy : Bird t j y)
    (px : Bill 0 x) (py : Bill 0 y) (pu : Bill 0 u) (pv : Bill 0 v) :
    Price 0 (quill L x y u v) := by
  rw [quill_eq px.soft py.soft pu.soft pv.soft]
  apply (frost_prism hL hx hy px py pu pv).add
  apply price_flood (pit_lifts px.soft py.soft pu.soft pv.soft)
  intro θ h
  rw [pit,smul_smul]
  have p := hue_cost hx hy px py pu pv
  simpa only [zero_add] using (fold_rate h).smul ((p θ).sub (p 0))

theorem haven_price (hL : Price 0 L) (hx : Bird s i x) (hy : Bird t j y)
    (px : Bill 0 x) (py : Bill 0 y) (pu : Bill 0 u) (pv : Bill 0 v) (q) :
    Price 0 (haven q L x y u v) := by
  rw [haven,current_eq px.soft py.soft pu.soft pv.soft]
  exact (quill_price hL hx hy px py pu pv).sub
    (cost_wash (hue_lifts px.soft py.soft pu.soft pv.soft)
      (fun θ _ _ => hue_cost hx hy px py pu pv θ))

/-! ## Support -/

theorem gate_zero : Gate 0 :=
  ⟨le_rfl,K.pi_pos.le,by rw [zero_div,K.cos_zero]; norm_num⟩

def Spark (x y u v : Rad) (θ : K) : Prop :=
  ∃ C D φ, eye u C ≠ 0 ∧ eye v D ≠ 0 ∧ Shine x y θ φ C D

theorem quill_hit (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v)
    (n : quill L x y u v ≠ 0) :
    prism (frost L) x y u v ≠ 0 ∨ ∃ θ, Spark x y u v θ := by
  rw [quill_eq hx hy hu hv] at n
  by_cases f : prism (frost L) x y u v = 0
  · right
    rw [f,zero_add] at n
    obtain ⟨θ,h,m⟩ := someIntegral n
    by_cases z : hue x y u v 0 = 0
    · rw [pit,z,sub_zero,smul_ne_zero_iff] at m
      exact ⟨_,hue_shine hx hy hu hv (gate h m.1) m.2⟩
    exact ⟨0,hue_shine hx hy hu hv gate_zero z⟩
  exact .inl f

theorem haven_spark (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v)
    (n : haven t L x y u v ≠ prism (frost L) x y u v) :
    ∃ θ, Spark x y u v θ ∧ Price t θ := by
  rw [haven_eq hx hy hu hv,Ne,add_eq_left] at n
  obtain ⟨θ,h,m⟩ := someIntegral n
  by_cases z : hue x y u v 0 = 0
  · rw [pen,z,smul_zero,sub_zero,smul_ne_zero_iff] at m
    exact ⟨_,hue_shine hx hy hu hv (near_gate h m.1) m.2,near_price h m.1⟩
  exact ⟨0,hue_shine hx hy hu hv gate_zero z,Price.zero⟩

theorem quill_side {k r}
    (hx : Bird s i x) (hy : Bird t j y) (hu : SoftZ u) (hv : Bird r k v)
    (n : quill L x y u v ≠ 0) : j = k := by
  rcases quill_hit hx.soft hy.soft hu hv.soft n with f | ⟨_,_,_,_,-,m,h⟩
  · exact frost_side hy hv f
  · exact h.side hx hy (hv.nest m)

theorem quill_eye (hx : Bird s i x) (hy : Bird s j y) (hu : SoftZ u) (hv : Bird s j v)
    (n : quill L x y u v ≠ 0) :
    ∃ C, eye u C ≠ 0 ∧ Price (-p⋆) C ∧ Price (-s) (defect i C) := by
  rcases quill_hit hx.soft hy.soft hu hv.soft n with f | ⟨_,_,_,_,k,m,h⟩
  · obtain ⟨Z,C,l,k,d⟩ := frost_hit hx hy hu hv f
    refine ⟨_,k,(hx.nest l).price.landed
      (d.sub_symm.mono (by karith [hx.upper,p_bounds.1])),
      (hx.offset l).landed ?_⟩
    rw [← (free_defect i).sub]
    exact (free_defect i).price d.sub_symm
  · exact ⟨_,k,h.price hx hy,h.propagate hx hy (hv.offset m)⟩

theorem haven_still (hx : Bird s i x) (hy : Brood j y) (hu : SoftZ u) (hv : Brood j v)
    (ht : p⋆ ≤ t) (n : haven t L x y u v ≠ 0) : Brush 0 x u := by
  by_cases f : prism (frost L) x y u v = 0
  · obtain ⟨_,⟨_,_,_,k,-,h⟩,p⟩ := haven_spark hx.soft hy.soft hu hv.soft (n.trans_eq f.symm)
    obtain ⟨_,l,d⟩ := h.direct hx hy.toBird (p.mono ht)
    exact ⟨_,_,l,k,by simpa using d.sub_symm⟩
  exact frost_hit hx hy.toBird hu hv.toBird f

/-! ## Savings at high radii

The scale for truncation depends on whether the two planes
are adjoint. The exact gain chosen here is immaterial.
-/

def Height (r : ℝ) : Prop := 0 < r ∧ r ≤ 0.95

def billow (r : ℝ) (i j : Side) : ℝ :=
  if i = mate j then p⋆ + r/2 else 2*p⋆ - 0.01

variable {r : ℝ}

theorem Height.billow (hr : Height r) (i j) : p⋆ < billow r i j := by
  unfold Fan.billow
  split <;> karith [hr.1,p_bounds.1]

theorem Brush.unflown (near : Brush s x u)
    (lo : 0 ≤ s) (hi : s ≤ 0.95) (hx : Brood i x) : ¬ Flown s i u :=
  let ⟨_,_,n,m,d⟩ := near
  fun f => m (f (((hx.home n).weaken lo hi).move d.sub_symm))

theorem Brush.symm (near : Brush s x u) : Brush s u x :=
  let ⟨_,_,n,m,d⟩ := near
  ⟨_,_,m,n,d.sub_symm⟩

section
variable (px : Bill 0 x) (py : Bill 0 y) (pu : Bill 0 u) (pv : Bill 0 v)
include px py pu pv

/-- Wide mixer against high normal excitations. -/
theorem wide_gain (hr : Height r)
    (hx : Bird s i x) (hy : Brood j y)
    (hi : i = mate j → HighFly r i x)
    (hu : helic u) (hv : helic v) :
    Price (r/500) (current (billow r i j) x y u v) := by
  by_cases e : i = mate j
  · have ne := hi e
    subst i
    exact (mismatch hx hy px py ne hu hv pu pv _).mono (by
      rw [max_eq_left (hr.billow _ _).le,billow,ite_eq_left rfl]; karith [hr.1])
  · exact (mismatch hx hy px py (hx.clear e) hu hv pu pv _).mono (by
      rw [max_eq_left (hr.billow _ _).le,billow,ite_eq_right e]; karith [hr.2])

/-- General trick: combine wide gain with movement at small angles,
using a frequency cutoff of choice to split the remaining angular weight. -/
private theorem floated {m : ℝ}
    (hy : Brood j y) (lo : 0 ≤ q)
    (wide : Price m (current t x y u v)) (loss : m ≤ 2*p⋆ + 2*q)
    (separate : ¬ Brush q x u)
    (no : ∀ θ, Spark x y u v θ → ¬Price t θ)
    (L) :
    Price m (quill L x y u v) := by
  have h : haven t L x y u v = prism (frost L) x y u v := by
    by_contra n
    obtain ⟨_,f,p⟩ := haven_spark px.soft py.soft pu.soft pv.soft n
    exact no _ f p
  exact wide.landed (show Price m (haven t L x y u v) by
    rw [h]
    exact (frost_dry hy.toBird px py pu pv lo separate L).mono loss)

/-- Exchange against a high normal excitation. -/
theorem exchange (hr : Height r)
    (hx : Bird s i x) (hy : Brood j y)
    (hi : HighFly r i x) (hu : Brood i u) (hv : helic v) (L) :
    Price (r/500) (quill L x y u v) := by
  have sep : ¬ Brush 0 x u :=
    fun n => n.symm.unflown le_rfl (by norm_num) hu (hi.flown hr.1)
  apply floated px py pu pv hy le_rfl
    (wide_gain px py pu pv hr hx hy (fun _ => hi) hu.rad.2 hv)
    (by karith [hr.2,p_bounds.1]) sep
  rintro θ ⟨_,_,_,k,-,h⟩ d
  obtain ⟨_,n,m⟩ := h.direct hx hy.toBird (d.mono (hr.billow _ _).le)
  exact sep ⟨_,_,n,k,by simpa using m.sub_symm⟩

private theorem floated_far {m : ℝ}
    (hx : Brood i x) (hy : Brood j y)
    (hu : helic u) (hv : helic v)
    (hr : Height r) (away : Flown r i u)
    (loss : m ≤ 2*p⋆ + 2*r) (same : m ≤ 2.5*p⋆)
    (diff : m ≤ r/2 ∨ m ≤ 3*p⋆ - 9*(p⋆-r))
    (L) :
    Price m (quill L x y u v) := by
  refine floated px py pu pv hy hr.1.le (t := p⋆-r) ?_ loss
    (fun n => n.unflown hr.1.le hr.2 hx away) ?_ L
  · by_cases e : i = j
    · subst i
      exact (same_current hx hy px py hu hv pu pv (by karith [hr.1])).mono same
    rcases diff with d|d
    · exact (tt_current hx hy e px py pu pv _).mono (by simpa using d)
    · exact (schur_current hx hy e px py pu pv (by karith [hr.2,p_bounds.1])).mono d
  · rintro θ ⟨_,_,_,k,-,h⟩ p
    exact k (away (h.nest hx hy hr.1.le hr.2 p))

/-- Savings for anti-linear terms. -/
theorem floated_high
    (hx : Brood i x) (hy : Brood j y)
    (hu : helic u) (hv : helic v)
    (hr : Height r) (hi : HighFly r i u) (L) :
    Price (r/500) (quill L x y u v) := by
  obtain ⟨lo,h⟩ := hr
  have lt := half_lt_self lo
  have p := p_bounds.1
  apply floated_far px py pu pv hx hy hu hv ⟨half_pos lo,lt.le.trans h⟩
    (hi.flown lt) _ _ (.inl _)
  all_goals karith [lo,h,p]

/-- Stronger savings beyond the outer threshold. -/
theorem floated_outer
    (hx : Brood i x) (hy : Brood j y)
    (hu : helic u) (hv : helic v)
    (away : Flown 0.91 i u) (L) :
    Price 2.06 (quill L x y u v) := by
  apply floated_far px py pu pv hx hy hu hv ⟨by norm_num,by norm_num⟩ away _ _ (.inr _)
  all_goals karith [p_bounds.1,p_bounds.2]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan
