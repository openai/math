module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs

/-!
# Spaces for correction — conventions for estimates

* `Moderate` weights, `Macro` coefficients.
* Frequency bands and atoms, also up to losses.
* Probes for selecting a dyad or atom.

See `Defs` and the Spaces notes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Rig.Spaces
open scoped Extensions.Matrix Ultra.Grow

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Weights

A dyadic temperateness condition with standard comparison order.
-/

structure Moderate [Zoom] (w : Hy (ℝ → ℝ)) : Prop where
  pos {k : Hy ℝ} : Ev (1 ≤ k) → Ev (0 < w k)
  order : ∃ s : ℝ, 0 ≤ s ∧
    ∀ ⦃k l : Hy ℝ⦄, Ev (1 ≤ k) → Ev (1 ≤ l) →
      w k ≲[subp] (k/l + l/k) ^ s * w l

namespace Moderate

variable [Zoom] {w v : Hy (ℝ → ℝ)}

lemma congr (hw : Moderate w)
    (hp : ∀ k : Hy ℝ, Ev (1 ≤ k) → Ev (0 < v k))
    (h : ∀ k : Hy ℝ, Ev (1 ≤ k) → v k ≐[subp] w k) :
    Moderate v := by
  obtain ⟨s, hs, hc⟩ := hw.order
  refine ⟨fun hk => hp _ hk, s, hs, ?_⟩
  intro k l hk hl
  exact (h k hk).1.trans ((hc hk hl).trans (.mul (.refl _) (h l hl).2))

lemma one : Moderate 1 :=
  ⟨fun _ => .of_forall one_pos, 0, le_rfl, fun _ _ _ _ => by
    simp only [Pi.one_apply, Real.rpow_zero, mul_one]
    exact .refl _⟩

lemma mul (hw : Moderate w) (hv : Moderate v) : Moderate (w * v) := by
  obtain ⟨s, hs, hc⟩ := hw.order
  obtain ⟨t, ht, hd⟩ := hv.order
  refine ⟨?_, s+t, add_nonneg hs ht, ?_⟩ <;> simp only [Pi.mul_apply]
  · intro k hk
    ugrow [hw.pos hk, hv.pos hk]
  · intro k l hk hl
    ugrow [hk, hl, hc hk hl, hd hk hl]

lemma inv (hw : Moderate w) : Moderate w⁻¹ := by
  obtain ⟨s, hs, hc⟩ := hw.order
  refine ⟨?_, s, hs, ?_⟩ <;> simp only [Pi.inv_apply]
  · intro k hk
    ugrow [hw.pos hk]
  · intro k l hk hl
    have e := hc hl hk
    simp only [add_comm] at e ⊢
    ugrow [hw.pos hk, hw.pos hl, e]

lemma div (hw : Moderate w) (hv : Moderate v) : Moderate (w / v) := by
  simpa only [div_eq_mul_inv] using hw.mul hv.inv

lemma id : Moderate (fun k => k) := by
  refine ⟨fun hk => hk.mono fun h => one_pos.trans_le h, 1, zero_le_one, ?_⟩
  intro k l hk hl
  ugrow [hk, hl]

lemma tau {δ : Hy ℝ} (hd : Ev (0 ≤ δ)) : Moderate (tau δ) := by
  constructor
  · intro k hk
    unfold Spaces.tau
    ugrow [hd, hk]
  · refine ⟨1, zero_le_one, ?_⟩
    intro k l hk hl
    unfold Spaces.tau
    ugrow [hd, hk, hl]

private lemma rpow_nn (hw : Moderate w) {t : ℝ} (ht : 0 ≤ t) :
    Moderate (fun k => w k ^ t) := by
  obtain ⟨s, hs, hc⟩ := hw.order
  refine ⟨fun hk => (hw.pos hk).mono fun h => Real.rpow_pos_of_pos h t, s*t, mul_nonneg hs ht, ?_⟩
  intro k l hk hl
  have hp : Ev (0 < k/l+l/k) := by ugrow [hk, hl]
  apply ((hc hk hl).rpow (Budget.subpow_powers ..) (.const t) (.of_forall ht)
    (by ugrow [hp, hw.pos hl])).trans
  refine subp.of_bound (.of_abs_le ?_)
  filter_upwards [hp, hw.pos hl] with i hp hw
  rw [Real.mul_rpow (Real.rpow_nonneg hp.le s) hw.le, Real.rpow_mul hp.le]

lemma rpow (hw : Moderate w) (t : ℝ) : Moderate (fun k => w k ^ t) := by
  rcases le_total 0 t with ht | ht
  · exact hw.rpow_nn ht
  refine (hw.rpow_nn (t := -t) (neg_nonneg.mpr ht)).inv.congr
    (fun _ hk => (hw.pos hk).mono fun h => Real.rpow_pos_of_pos h _) ?_
  intro k hk
  simp only [Pi.inv_apply]
  ugrow [hw.pos hk]

lemma tw {δ : Hy ℝ} (hd : Ev (0 ≤ δ)) (j : ℝ) : Moderate (tw δ j) :=
  (tau hd).rpow j

lemma wt {δ N : Hy ℝ} (hd : Ev (0 ≤ δ)) (hN : Ev (0 ≤ N)) (J m i : ℝ) :
    Moderate (wt δ N J m i) :=
  (tw hd (J+i)).mul (tw (δ := δ / N) (by ugrow [hd, hN]) m)

omit [Zoom] in
lemma powers0 (B : Budget) : B.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨n, e⟩ := std_zero_iff.mp hd
  have h : x ^ n ≲[B] 1 := by simpa only [one_pow] using hx.pow n
  exact Budget.Bound.trans (B.of_bound (.of_abs_le
    (show Ev (|x^d| ≤ |x^n|) from e.mono fun g => by rw [g]))) h

lemma same' (hw : Moderate w) {B : Budget} (hb : subp ≤ B) {k l : Hy ℝ}
    (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (h : k ≐[B] l) :
    w k ≐[B] w l := by
  obtain ⟨s, hs, hc⟩ := hw.order
  have aux {k l : Hy ℝ} (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (h : k ≐[B] l) :
      w k ≲[B] w l := by
    have e : k/l + l/k ≲[B] 1 := by ugrow [hk, hl, h]
    have p := e.rpow (powers0 B) (.const s) (.of_forall hs) (.of_forall zero_le_one)
    simp only [Real.one_rpow] at p
    ugrow [p, hc hk hl, hb]
  exact ⟨aux hk hl h, aux hl hk ⟨h.2, h.1⟩⟩

lemma same (hw : Moderate w) {k l : Hy ℝ}
    (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (h : k ≐[subp] l) :
    w k ≐[subp] w l :=
  hw.same' le_rfl hk hl h

end Moderate

/-! ### Using two weights -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Hy (V 4 → E)} {p q w : Hy (ℝ → ℝ)}
  {A B a b D : Hy ℝ} {U : Budget}

lemma yt_two {g : Hy Coeff}
    (hp : u ≲g[U, Yt g p] A) (hq : u ≲g[U, Yt g q] B)
    (ha : a * A ≲[U] D) (hb : b * B ≲[U] D)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[U] |a * p k| + |b * q k|) :
    u ≲g[U, Yt g w] D := by
  obtain ⟨he, hc, h⟩ := yt_iff.mp hp
  refine yt_iff.mpr ⟨he, hc, fun k m z hz => ?_⟩
  ugrow [h hz, hq.ytTest hz, ha, hb, hw k (hz.mono Atom.k1)]

lemma h_two {s s₁ s₂ : Hy ℝ}
    (hp : u ≲g[U, H s₁ p] A) (hq : u ≲g[U, H s₂ q] B)
    (ha : a * A ≲[U] D) (hb : b * B ≲[U] D)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) →
      k^s * w k ≲[U] |a * (k^s₁ * p k)| + |b * (k^s₂ * q k)|) :
    u ≲g[U, H s w] D := by
  refine h_iff.mpr ⟨(h_iff.mp hp).1, fun j =>
    yt_two (hp.hSpot j) (hq.hSpot j) ha hb ?_⟩
  intro k hk
  ugrow [hk, hw k hk]
end

/-! ## Coefficient hypotheses -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable [Zoom]

/-- Torus field at macroscopic regularity and cost. -/
structure MacField (f : Hy (V 4 → E)) : Prop where
  per : Ev (TPer f)
  jet (x : Hy (V 4)) : AllJetAt subp 1 f x

/-- Torus coefficient hypothesis for basic norm estimates.
Includes `a = 0` for ordinary Besov estimates. -/
structure Macro (a : Hy Coeff) : Prop extends MacField a where
  symm : Ev (∀ x, (a x).IsSymm)

/-- Torus **covariant** metric hypothesis for wave estimates. -/
structure GoodTor (g : Hy Coeff) : Prop extends MacField g where
  range : ∃ K : Hy (Set (Mat 4 4)), Std 2 K ∧
    Ev (IsCompact K ∧ (∀ G ∈ K, Sliced G) ∧ ∀ x, g x ∈ K)

/-- Norm metric hypothesis on cylinder. -/
structure GoodMetric (g : Hy Coeff) : Prop where
  bound (n : ℕ) : g ≲g[subp, cdGauge n] 1
  range : ∃ K : Hy (Set (Mat 4 4)), Std 2 K ∧
    Ev (IsCompact K ∧ (∀ G ∈ K, Sliced G) ∧ ∀ x, x ≠ 0 → g x ∈ K)

lemma MacField.zero : MacField (E := E) 0 :=
  ⟨.of_forall TPer.zero, fun _ => .zero⟩

lemma Macro.zero : Macro 0 :=
  ⟨.zero, .of_forall (fun _ => rfl)⟩

lemma MacField.cd {f : Hy (V 4 → E)} (h : MacField f) (n : ℕ) :
    Ev (ContDiff ℝ n f) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => (h.jet x n).cd

lemma GoodTor.sliced {g : Hy Coeff} (h : GoodTor g) : Ev (∀ x, Sliced (g x)) := by
  obtain ⟨_, _, hr⟩ := h.range
  exact hr.mono fun h x => h.2.1 _ (h.2.2 x)

lemma GoodMetric.sliced {g : Hy Coeff} (h : GoodMetric g) :
    Ev (∀ x, x ≠ 0 → Sliced (g x)) := by
  obtain ⟨_, _, hr⟩ := h.range
  exact hr.mono fun h x hx => h.2.1 _ (h.2.2 x hx)

end

/-! ## Band algebra -/

namespace Band

variable {C D k : ℝ} {u v : V 4 → E}

lemma continuous (h : Band C k u) : Continuous u := h.smooth.continuous

lemma mono (h : Band C k u) (hk : 0 ≤ k) (hC : 0 < C) (hD : C ≤ D) :
    Band D k u := by
  refine ⟨h.per, h.smooth, fun L n hn => ?_⟩
  obtain ⟨hl, hu⟩ := h.band L hn
  exact ⟨(div_le_div_of_nonneg_left hk hC hD).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hD hk)⟩

lemma clm (h : Band C k u) (L : E →L[ℝ] F) : Band C k (L ∘ u) :=
  ⟨h.per.map L, L.contDiff.comp h.smooth, fun ℓ => h.band (ℓ.comp L)⟩

lemma zero : Band C k (0 : V 4 → E) := by
  refine ⟨TPer.zero, contDiff_const, ?_⟩
  intro ℓ
  rw [map_zero, Function.support_zero]
  exact empty_subset _

lemma add (h : Band C k u) (g : Band C k v) : Band C k (u + v) := by
  refine ⟨h.per.add g.per, h.smooth.add g.smooth, ?_⟩
  intro ℓ
  rw [map_add]
  exact (Function.support_add ..).trans (union_subset (h.band ℓ) (g.band ℓ))

lemma smul (h : Band C k u) (a : ℝ) : Band C k (a • u) :=
  h.clm (a • ContinuousLinearMap.id ℝ E)

lemma neg (h : Band C k u) : Band C k (-u) := neg_one_smul ℝ u ▸ h.smul (-1)

lemma sub (h : Band C k u) (g : Band C k v) : Band C k (u - v) :=
  (sub_eq_add_neg u v).symm ▸ h.add g.neg

lemma sum {ι : Type*} {s : Finset ι} {u : ι → V 4 → E} (h : ∀ i ∈ s, Band C k (u i)) :
    Band C k (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Band

omit [NormedSpace ℝ E] in
lemma zero_of_torus_L2 {u : V 4 → E}
    (hp : TPer u) (hc : Continuous u) (h : L2 tvol u 0) : u = 0 := by
  have h' : Continuous (fun x => ‖u x‖ ^ 2) := hc.norm.pow 2
  have he : ∫ x, ‖u x‖ ^ 2 ∂tvol = 0 :=
    le_antisymm (by simpa using h.lintegral_sq) (integral_nonneg fun x => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (h'.continuousOn.integrableOn_compact isCompact_Icc)).mp he
  have hu : Icc (0 : V 4) 1 ⊆ closure (interior (Icc 0 1)) := by
    rw [← pi_univ_Icc, interior_pi_set finite_univ, closure_pi_set]
    simp only [Pi.zero_apply, Pi.one_apply, closure_interior_Icc zero_ne_one, subset_refl]
  have heq := Measure.eqOn_of_ae_eq hae h'.continuousOn continuousOn_const hu
  funext x
  let k : Λ 4 := fun i => ⌊x i⌋
  have hx : x - grid k ∈ Icc (0 : V 4) 1 :=
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  have hshift : u x = u (x - grid k) := by simpa using hp (x-grid k) k
  rw [hshift]
  simpa using heq hx

/-! ## Atoms up to subpower losses -/

section

variable [Zoom]

structure AtomBd (a : Hy Coeff) (C : ℝ) (k m : Hy ℝ) (z : Hy (V 4 → E)) (A : Hy ℝ) : Prop where
  m1 : Ev (1 ≤ m)
  mle : Ev (m ≤ k)
  band : Ev (Band C k z)
  size : z ≲g[subp, L2 tvol] A / √(k*m)
  waveSize : wave a z ≲g[subp, L2 tvol] A * √(k*m)

namespace AtomBd

variable {a : Hy Coeff} {C : ℝ} {k m A : Hy ℝ} {z : Hy (V 4 → E)}

lemma k1 (h : AtomBd a C k m z A) : Ev (1 ≤ k) :=
  (h.m1.and h.mle).mono fun e => e.1.trans e.2

lemma ofAtom (h : Ev (Atom a C k m z)) : AtomBd a C k m z 1 where
  m1 := h.mono Atom.m1
  mle := h.mono Atom.mle
  band := h.mono Atom.band
  size := by simp only [one_div]; exact .of_ball (h.mono Atom.size)
  waveSize := by simp only [one_mul]; exact .of_ball (h.mono Atom.waveSize)

omit [Zoom] in
private lemma normalize_aux {a : Coeff} {k m s d : ℝ} {z : V 4 → E}
    (hm : 1 ≤ m) (hk : m ≤ k) (hz : Band C k z)
    (h : L2 tvol z s) (g : L2 tvol (wave a z) d) :
    let c := max (s * √(k*m)) (d / √(k*m))
    Atom a C k m (c⁻¹ • z) ∧ z = c • (c⁻¹ • z) := by
  intro c
  have hp : 0 < √(k*m) := Real.sqrt_pos_of_pos
    (mul_pos (one_pos.trans_le (hm.trans hk)) (one_pos.trans_le hm))
  have hs : s ≤ c * (√(k*m))⁻¹ := by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hp).mpr (le_max_left ..)
  have hd : d ≤ c * √(k*m) := (div_le_iff₀ hp).mp (le_max_right ..)
  have hc : 0 ≤ c := le_max_of_le_left (mul_nonneg h.lnonneg hp.le)
  have aux (r : ℝ) (hr : 0 ≤ r) : |c⁻¹| * (c * r) ≤ r := by
    rcases hc.eq_or_lt with e | e
    · simpa [← e] using hr
    · rw [abs_of_pos (inv_pos.mpr e), inv_mul_cancel_left₀ e.ne']
  constructor
  · refine ⟨hm, hk, hz.smul _, (L_valid.smul _ (h.lmono hs)).lmono (aux _ (by positivity)), ?_⟩
    rw [wave_smul]
    exact (L_valid.smul _ (g.lmono hd)).lmono (aux _ hp.le)
  · by_cases e : c = 0
    · rw [e, zero_mul] at hs
      rw [e, zero_smul]
      exact zero_of_torus_L2 hz.per hz.continuous (h.lmono hs)
    · rw [smul_inv_smul₀ e]

lemma normalize (h : AtomBd a C k m z A) :
    ∃ (c : Hy ℝ) (u : Hy (V 4 → E)),
      c ≲[subp] A ∧ Ev (Atom a C k m u) ∧ Ev (z = c • u) := by
  obtain ⟨s, hs, bs⟩ := h.size
  obtain ⟨d, hd, bd⟩ := h.waveSize
  let c : Hy ℝ := max (s * √(k*m)) (d / √(k*m))
  refine ⟨c, c⁻¹ • z, ?_, ev_and.mp ?_⟩
  · have hc : Ev (c = s * √(k*m) ∨ c = d / √(k*m)) := .of_forall (max_choice _ _)
    ugrow [h.k1, h.m1, bs, bd, hc]
  · filter_upwards [h.m1, h.mle, h.band, hs, hd] with i hm hk hz hs hd
    exact normalize_aux hm hk hz hs hd

lemma trans {B : Hy ℝ} (h : AtomBd a C k m z A) (e : A ≲[subp] B) :
    AtomBd a C k m z B :=
  ⟨h.m1, h.mle, h.band, h.size.trans (by ugrow [e]), h.waveSize.trans (by ugrow [e])⟩

lemma clm (h : AtomBd a C k m z A) (L : E →L[ℝ] F) :
    AtomBd a C k m (L ∘ z) A := by
  have bd (f : Hy (V 4 → E)) (x : Hy (V 4)) : ‖L (f x)‖ ≲[subp] ‖f x‖ :=
    subp.of_at (subp.const ‖L‖) (.of_forall (by intro; rw [abs_norm, abs_norm]; exact L.le_opNorm _))
  exact ⟨h.m1, h.mle, h.band.mono fun e => e.clm L, h.size.ldom (bd z),
    (h.waveSize.ldom (g := L ∘ wave a z) (bd (wave a z))).congr
      (h.band.mono fun e => (wave_clm (e.smooth.of_le (by decide)) L).symm)⟩

lemma smul (h : AtomBd a C k m z A) (c : Hy ℝ) :
    AtomBd a C k m (c • z) (c*A) :=
  ⟨h.m1, h.mle, h.band.mono fun e => e.smul c,
    (L_ev.smul (.refl c) h.size).trans (by ugrow []),
    ((L_ev.smul (.refl c) h.waveSize).trans (by ugrow [])).congr
      (.of_forall (wave_smul _).symm)⟩

lemma add {y : Hy (V 4 → E)} (h : AtomBd a C k m z A) (g : AtomBd a C k m y A) :
    AtomBd a C k m (z+y) A :=
  ⟨h.m1, h.mle, (h.band.and g.band).mono fun e => e.1.add e.2, h.size.ladd g.size,
    (h.waveSize.ladd g.waveSize).congr ((h.band.and g.band).mono fun e =>
      (wave_add (e.1.smooth.of_le (by decide)) (e.2.smooth.of_le (by decide))).symm)⟩

end AtomBd
end

/-! ## Probes

Simple unbundled seminorms for selecting an atom or frequency. For an
unrestricted dyad selection we ask also for continuity (`Admits`).
-/

structure ProbeOn (p : (V 4 → E) → Prop) (N : (V 4 → E) → ℝ) : Prop where
  nonneg {u} : p u → 0 ≤ N u
  add {u v} : p u → p v → N (u+v) ≤ N u + N v
  smul {u} (c : ℝ) : p u → N (c • u) = |c| * N u

abbrev WeakProbe (N : (V 4 → E) → ℝ) :=
  ProbeOn (fun u => TPer u ∧ ContDiff ℝ ∞ u) N

structure Admits (N : (V 4 → E) → ℝ) : Prop
    extends ProbeOn (fun u => TPer u ∧ Continuous u) N where
  bound : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ⦃u : V 4 → E⦄, TPer u → Continuous u →
      ∀ ⦃r⦄, (∀ x, ‖u x‖ ≤ r) → N u ≤ K * r

namespace ProbeOn

variable {p q : (V 4 → E) → Prop} {N : (V 4 → E) → ℝ} (h : ProbeOn p N)
include h

lemma mono (hp : ∀ u, q u → p u) : ProbeOn q N :=
  ⟨fun hu => h.nonneg (hp _ hu), fun hu hv => h.add (hp _ hu) (hp _ hv),
   fun c hu => h.smul c (hp _ hu)⟩

lemma zero (hz : p 0) : N 0 = 0 := by
  simpa using h.smul 0 hz

lemma sum {ι : Type*} {s : Finset ι} {u : ι → V 4 → E}
    (hz : p 0) (ha : ∀ f g, p f → p g → p (f + g))
    (hu : ∀ i ∈ s, p (u i)) :
    N (∑ i ∈ s, u i) ≤ ∑ i ∈ s, N (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero hz]
  | @insert i s hi ih =>
    have hus := fun j (hj : j ∈ s) => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h.add (hu i (Finset.mem_insert_self ..)) (Finset.sum_induction _ _ ha hz hus)).trans
      (add_le_add le_rfl (ih hus))

omit h

lemma of_linear {T : (V 4 → E) → F}
    (ha : ∀ ⦃u v⦄, p u → p v → T (u+v) = T u + T v)
    (hs : ∀ ⦃u⦄ (c : ℝ), p u → T (c • u) = c • T u) :
    ProbeOn p (fun u => ‖T u‖) :=
  ⟨fun _ => norm_nonneg _, fun hu hv => by rw [ha hu hv]; exact norm_add_le ..,
    fun c hu => by rw [hs c hu, norm_smul, Real.norm_eq_abs]⟩

end ProbeOn

namespace Admits

lemma weak {N : (V 4 → E) → ℝ} (h : Admits N) : WeakProbe N :=
  h.toProbeOn.mono (fun _ e => ⟨e.1, e.2.continuous⟩)

lemma eval (x : V 4) : Admits (fun u : V 4 → E => ‖u x‖) :=
  ⟨.of_linear (fun _ _ _ _ => rfl) (fun _ _ _ => rfl), 1, zero_le_one,
    fun _ _ _ _ h => by rw [one_mul]; exact h x⟩

lemma integral {L : V 4 → E →L[ℝ] F} (h : Continuous L) :
    Admits (fun u => ‖∫ x, L x (u x) ∂tvol‖) := by
  have hi {u : V 4 → E} (hu : Continuous u) : Integrable (fun x => L x (u x)) tvol :=
    (h.clm_apply hu).continuousOn.integrableOn_compact isCompact_Icc
  constructor
  · apply ProbeOn.of_linear
    · intro u v hu hv
      simp only [Pi.add_apply, map_add]
      exact integral_add (hi hu.2) (hi hv.2)
    · intro u c hu
      simp only [Pi.smul_apply, map_smul, integral_smul]
  · refine ⟨∫ x, ‖L x‖ ∂tvol, integral_nonneg (fun _ => norm_nonneg _), ?_⟩
    intro u _ hu r hr
    have hL : Integrable (fun x => ‖L x‖) tvol :=
      h.norm.continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hL.mul_const _) (.of_forall fun x =>
      ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hr x) (norm_nonneg _)))

lemma test {z : V 4 → ℝ} (h : Continuous z) :
    Admits (fun u : V 4 → E => ‖test z u‖) := by
  simp only [test_def]
  exact integral (L := fun x => z x • ContinuousLinearMap.id ℝ E) (h.smul continuous_const)

end Admits

lemma ProbeOn.gauge {p : (V 4 → E) → Prop} {G : Gauge (V 4 → E)} (hg : G.Valid)
    (hm : ∀ u, p u → G.mem u) : ProbeOn p G.norm :=
  ⟨fun _ => hg.norm_nonneg _, fun hu hv => hg.norm_add_le (hm _ hu) (hm _ hv),
    fun c hu => hg.norm_smul c (hm _ hu)⟩

/-! ## Blocks -/

def Dyadic (k : ℝ) := ∃ i : ℕ, k = 2 ^ i

lemma Dyadic.one_le {k : ℝ} (hk : Dyadic k) : 1 ≤ k := by
  obtain ⟨i, rfl⟩ := hk
  exact one_le_pow₀ (by norm_num)

/-- Modest logarithmic loss (subpower up to polynomial multiples of the pulse
frequency). -/
def logFee (k : ℝ) := 1 + Real.log k

section

variable [FiniteDimensional ℝ E]

def low (k : ℝ) : (V 4 → E) →ₗ[ℝ] V 4 → E :=
  Physical.lift (lpLowC k)

def dyad (k : ℝ) : (V 4 → E) →ₗ[ℝ] V 4 → E :=
  Physical.lift (lpBandC k)

def psi (k : ℝ) : (V 4 → E) →ₗ[ℝ] V 4 → E :=
  Physical.lift (diagOp fun n => ↑(lpBandRoot k (freq n)))

end

lemma one_le_logFee {k : ℝ} (hk : 1 ≤ k) : 1 ≤ logFee k :=
  le_add_of_nonneg_right (Real.log_nonneg hk)

section

variable [Zoom] [Depth] [Early] [Slow] {k : Hy ℝ}

lemma logFee_tau (hk : Ev (1 ≤ k)) {ε : ℝ} (he : 0 < ε) :
    logFee k ≲[subp] tau r k ^ ε := by
  have h : Ev (Real.log k ≤ tau r k ^ ε / ε + Real.log r⁻¹) := by
    filter_upwards [hk, r_pos] with i hk hr
    have hpk : 0 < k := one_pos.trans_le hk
    have ht : 0 < tau r k := add_pos one_pos (mul_pos hr hpk)
    rw [← sub_le_iff_le_add, Real.log_inv, sub_neg_eq_add, ← Real.log_mul hpk.ne' hr.ne',
      mul_comm]
    exact (Real.log_le_log (mul_pos hr hpk) (le_add_of_nonneg_left zero_le_one)).trans
      (Real.log_le_rpow_div ht.le he)
  have hp : Ev (1 ≤ tau r k ^ ε) := by
    filter_upwards [hk, r_pos] with i hk hr using Real.one_le_rpow
      (le_add_of_nonneg_right (mul_nonneg hr.le (zero_le_one.trans hk))) he.le
  unfold logFee
  ugrow [h, hp, log_r_tick.2.2, he, show Ev (0 ≤ Real.log k) from hk.mono Real.log_nonneg]

lemma logFee_poly [Deep] (hk : Ev (1 ≤ k)) (hp : r*k ≲[poly] 1) :
    logFee k ≲[subp] 1 := by
  have hle : Ev (k ≤ r⁻¹ * r⁻¹) := by tempo [hk, hp]
  have h : Ev (Real.log k ≤ Real.log r⁻¹ + Real.log r⁻¹) := by
    filter_upwards [hle, hk, r_pos] with i hle hk hr
    rw [← Real.log_mul (inv_ne_zero hr.ne') (inv_ne_zero hr.ne')]
    exact Real.log_le_log (one_pos.trans_le hk) hle
  unfold logFee
  ugrow [h, log_r_tick.2.2, show Ev (0 ≤ Real.log k) from hk.mono Real.log_nonneg]

end

/-! ## Torus contract -/

structure BandKit (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop where
  dyad_band {k : ℝ} (hk : 1 ≤ k) (u : V 4 → E) : Band 3 k (dyad k u)
  psi_band {k : ℝ} (hk : 1 ≤ k) (u : V 4 → E) : Band 3 k (psi k u)
  psi_sq {k : ℝ} (hk : 1 ≤ k) (u : V 4 → E) : psi k (psi k u) = dyad k u
  band_shift {u : V 4 → E} {C k} (hu : Band C k u) (y : V 4) :
    Band C k (fun x => u (x + y))
  band_pds {u : V 4 → E} {C k} (hu : Band C k u) (l : List (Fin 4)) :
    Band C k (pds l u)

  yt_separated {w : ℝ → ℝ} (hw : ∀ k ≥ 1, 0 < w k)
    {a : Coeff} (ha : ContDiff ℝ 1 a) :
    (Yt (E := E) a w).Separated
  wave_cd {u : V 4 → E} {a : Coeff} {n : ℕ}
    (ha : ContDiff ℝ (n+1 : ℕ) a) (hu : ContDiff ℝ (n+2 : ℕ) u) :
    ContDiff ℝ n (wave a u)
  wave_per {u : V 4 → E} {a : Coeff} (ha : TPer a) (hu : TPer u) : TPer (wave a u)
  wave_ibp {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G)
    {a : Coeff} (ha : TPer a) (hs : ∀ x, (a x).IsSymm) (hc : ContDiff ℝ 1 a)
    {u : V 4 → E} {v : V 4 → F} (hp : TPer u) (hq : TPer v)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    (∫ x, L (wave a u x) (v x) ∂tvol) = ∫ x, L (u x) (wave a v x) ∂tvol

-- Local abbreviations (no captured variables).

local notation "Field(" E ")" => Hy (V 4 → E)
local notation "NormFn(" E ")" => Hy ((V 4 → E) → ℝ)
local notation "Wgt" => Hy (ℝ → ℝ)

structure PacketKit [Zoom]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop where
  /-- Bernstein. -/
  pd_l2 {k A : Hy ℝ} {u : Field(E)} {C : ℝ}
    (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hu : Ev (Band C k u))
    (h : u ≲g[subp, L2 tvol] A) (i : Fin 4) :
    pd i u ≲g[subp, L2 tvol] k * A
  sup {k A : Hy ℝ} {u : Field(E)} {C : ℝ}
    (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hu : Ev (Band C k u))
    (h : u ≲g[subp, L2 tvol] A) (x : Hy (V 4)) :
    ‖u x‖ ≲[subp] k^2 * A
  /-- Wave preserves energy under derivatives, at the packet scale. -/
  pdAtom {a : Hy Coeff} {k m A : Hy ℝ} {u : Field(E)} {C : ℝ}
    (ha : Macro a) (hC : 1 ≤ C) (hu : AtomBd a C k m u A) (i : Fin 4) :
    AtomBd a C k m (pd i u) (k * A)
  primitive {a : Hy Coeff} {k m A : Hy ℝ} {u : Field(E)} {C : ℝ}
    (ha : Macro a) (hC : 1 ≤ C) (hu : AtomBd a C k m u A) (hk : Ev (2*C ≤ k)) :
    ∃ v : Hy (Fin 4 → V 4 → E), Ev (k • u = ∑ i, pd i (v i)) ∧
      ∀ i : Fin 4, AtomBd a C k m (v i) A
  shiftAtom {a : Hy Coeff} {k m A : Hy ℝ} {u : Field(E)} {C : ℝ}
    (ha : Macro a) (hC : 1 ≤ C) (hu : AtomBd a C k m u A) (y : Hy (V 4)) :
    AtomBd a C k m (fun x => u (x+y)) ((1+k*‖y‖) * A)

  /-- Off-diagonal gain for two packets. Uses n-th derivatives only, and
  allows proving an estimate for them as a black box in physical space.
  `k` is the larger frequency. -/
  offdiag {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {k l A : Hy ℝ} {C : ℝ} {u : Field(E)} {v : Field(F)} {c : Field(E →L[ℝ] F →L[ℝ] G)}
    {B : Budget} (n d : ℕ)
    (hl : Ev (1 ≤ l)) (hk : Ev ((8*C)^2 * l ≤ k)) (hC : 1 ≤ C)
    (hu : Ev (Band C k u)) (hv : Ev (Band C l v))
    (hp : Ev (TPer c)) (hc : Ev (ContDiff ℝ n c))
    (h : ∀ (L : List (Fin 4)), L.length = n → ∀ y : Hy (V 4),
         ‖∫ x, pds L c x (u (x+y)) (v (x+y)) ∂tvol‖ ≲[B] (1+k*‖y‖)^d * A) :
    k^n * ‖∫ x, c x (u x) (v x) ∂tvol‖ ≲[B] A

structure HtKit [Zoom]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop where
  /-- Dyad selection with two cost bounds: absolute log-squared and arbitrarily
  small power of the distance to a given center. -/
  select_near {u : Field(E)} (hp : Ev (TPer u)) (hc : Ev (Continuous u))
    {N : NormFn(E)} (hn : Ev (Admits N)) {l : Hy ℝ} (hl : Ev (1 ≤ l))
    {ε : ℝ} (he : 0 < ε) :
    ∃ k : Hy ℝ, Ev (Dyadic k) ∧
      N u ≲[subp] logFee k ^ 2 * N (dyad k u) ∧
      N u ≲[subp] (k/l + l/k) ^ ε * N (dyad k u)
  /-- H by dyads. -/
  ht_iff {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] (hb : subp ≤ B)
    {u : Field(E)} {A : Hy ℝ} {w : Wgt} {s : ℝ} (hw : Moderate w) :
    GBound R (Ht s w) u A ↔ Ev (TPer u) ∧ Ev (Continuous u) ∧
      ∀ k : Hy ℝ, Ev (Dyadic k) → GBound R (L2 tvol) (dyad k u) (A / (k^s * w k))
  /-- Root dyad estimate. -/
  ht_psi {u : Field(E)} {k A : Hy ℝ} {w : Wgt} {s : ℝ}
    (h : u ≲g[subp, Ht s w] A) (hw : Moderate w) (hk : Ev (1 ≤ k)) :
    psi k u ≲g[subp, L2 tvol] A / (k^s * w k)
  /-- On a single packet H is weighted L². -/
  ht_band_iff {u : Field(E)} {k A : Hy ℝ} {C s : ℝ} {w : Wgt}
    (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hu : Ev (Band C k u)) (hw : Moderate w) :
    u ≲g[subp, Ht s w] A ↔ u ≲g[subp, L2 tvol] A / (k^s * w k)

structure GraphKit [Zoom]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop where
  /-- Broader frequency margin allowed in Y tests. -/
  test_wide {u : Field(E)} {a : Hy Coeff} {w : Wgt} {k m A : Hy ℝ}
    (h : u ≲g[subp, Yt a w] A) (ha : Macro a) (hw : Moderate w)
    {z : Field(ℝ)} {C : ℝ} (hC : 1 ≤ C) (hz : Ev (Atom a C k m z)) :
    w k * ‖test z u‖ ≲[subp] A
  /-- Synthesis of atom. -/
  atom_xt {a : Hy Coeff} (ha : Macro a) {z : Field(E)} {k m A : Hy ℝ}
    {C : ℝ} (hC : 1 ≤ C) (hz : AtomBd a C k m z A) :
    z ≲g[subp, Xt a 1] A
  /-- Packet X test criterion. -/
  packet {a : Hy Coeff} {u : Field(E)} {k A : Hy ℝ}
    (ha : Macro a) (hk : Ev (1 ≤ k)) {C : ℝ} (hC : 1 ≤ C) (hu : Ev (Band C k u))
    (h : u ≲g[subp, L2 tvol] A / √k)
    (ht : ∀ ⦃l m : Hy ℝ⦄ ⦃z : Field(ℝ)⦄, Ev (Atom a 4 l m z) → l ≐ k →
      ‖test z (wave a u)‖ ≲[subp] A) :
    u ≲g[subp, Xt a 1] A
  /-- On a single packet weighting X is multiplication by w(k). -/
  xt_band_iff {a : Hy Coeff} {u : Field(E)} {k A : Hy ℝ} {C : ℝ} {w : Wgt}
    (ha : Macro a) (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hu : Ev (Band C k u)) (hw : Moderate w) :
    u ≲g[subp, Xt a w] A ↔ u ≲g[subp, Xt a 1] A / w k
  /-- Projection X to packet. -/
  psi_xt {a : Hy Coeff} {u : Field(E)} {k A : Hy ℝ} {w : Wgt}
    (h : u ≲g[subp, Xt a w] A) (ha : Macro a) (hw : Moderate w) (hk : Ev (1 ≤ k)) :
    psi k u ≲g[subp, Xt a 1] A / w k
  /-- Decomposing a packet into atoms (select the contribution to one probe). -/
  packet_select {a : Hy Coeff} {u : Field(E)} {k A : Hy ℝ} {C : ℝ}
    (ha : Macro a) (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hu : Ev (Band C k u))
    (h : u ≲g[subp, Xt a 1] A) {N : NormFn(E)} (hn : Ev (WeakProbe N)) :
    ∃ (m : Hy ℝ) (z : Field(E)), Ev (Atom a (2*C) k m z) ∧
      N u ≲[subp] A * logFee k * N z

structure TorKit [Zoom] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop extends PacketKit E, HtKit E, GraphKit E

class TorAPI : Prop where
  bands {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : BandKit E
  tor [Zoom] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : TorKit E

export TorAPI (bands tor)

/-! ## Selection corollaries -/

variable [Zoom] [FiniteDimensional ℝ E] [TorAPI]
  {a : Hy Coeff} {u : Field(E)} {w : Wgt} {k A : Hy ℝ}

lemma dyad_xt (h : u ≲g[subp, Xt a w] A) (ha : Macro a) (hw : Moderate w)
    (hk : Ev (1 ≤ k)) :
    dyad k u ≲g[subp, Xt a 1] A / w k := by
  have t := tor.psi_xt (tor.psi_xt h ha hw hk) ha Moderate.one hk
  simp only [Pi.one_apply, div_one] at t
  exact t.congr (hk.mono fun e => bands.psi_sq e u)

lemma select_dyad (hp : Ev (TPer u)) (hc : Ev (Continuous u))
    {N : NormFn(E)} (hn : Ev (Admits N)) :
    ∃ k : Hy ℝ, Ev (Dyadic k) ∧ N u ≲[subp] logFee k ^ 2 * N (dyad k u) := by
  obtain ⟨k, hk, g, _⟩ := tor.select_near hp hc hn (l := 1) (.of_forall le_rfl) one_pos
  exact ⟨k, hk, g⟩

lemma select_atom (h : u ≲g[subp, Xt a w] A) (ha : Macro a) (hw : Moderate w)
    {N : NormFn(E)} (hn : Ev (Admits N)) :
    ∃ (k m : Hy ℝ) (z : Field(E)), Ev (Dyadic k) ∧ Ev (Atom a 6 k m z) ∧
      N u ≲[subp] A / w k * logFee k ^ 3 * N z := by
  obtain ⟨hp, hc, _⟩ := yt_iff.mp h.xtHt
  obtain ⟨k, hd, b⟩ := select_dyad hp hc hn
  have hk := hd.mono Dyadic.one_le
  obtain ⟨m, z, hz, g⟩ := tor.packet_select (C := 3) ha hk (by norm_num)
    (hk.mono fun e => bands.dyad_band e u) (dyad_xt h ha hw hk) (hn.mono Admits.weak)
  rw [show (2:ℝ)*3=6 by norm_num] at hz
  exact ⟨k, m, z, hd, hz, by ugrow [b, g]⟩

end Rig.Spaces
end

/-! ### Transport linear estimates through a change of budget -/

namespace Ultra.GBound

variable {E F : Hy (Type*)} {p : [UIdx] → Gauge E} {q : [UIdx] → Gauge F}
  {x : [UIdx] → E} {y : [UIdx] → F} {r s : Hy ℝ}
  {R : Hy ℝ → Hy ℝ → Prop} {a b : Budget} [hr : GRel R b]
include hr

/-- Cost can be pulled out as a single factor. -/
lemma spend (h : GBound R p x r) (a : Budget) :
    ∃ C : Hy ℝ, R C 1 ∧ x ≲g[a, p] C * r := by
  obtain ⟨t, h, ht⟩ := h
  obtain ⟨C, hc, hpos, g⟩ := GRel.uniform (R := R) (fun _ : Unit => True)
    (fun _ => t) (fun _ => r) (fun _ _ => ht)
  refine ⟨C, hc, t, h, a.of_bound (.of_abs_le ?_)⟩
  filter_upwards [hpos, g] with i hp g
  rw [abs_mul, abs_of_pos hp]
  exact g () trivial

/-- Transport `x → y` estimate. -/
lemma via (h : GBound R p x r) (ha : a ≤ b)
    (g : ∀ C : Hy ℝ, x ≲g[a, p] C * r → y ≲g[a, q] C * s) :
    GBound R q y s := by
  obtain ⟨C, hc, h'⟩ := h.spend a
  apply ((g C h').mono ha).trans_rel
  simpa only [one_mul] using GRel.mul_left hc (Budget.Bound.refl s)

/-- Common case. -/
lemma via_same (h : GBound R p x r) (ha : a ≤ b)
    (g : ∀ t : Hy ℝ, x ≲g[a, p] t → y ≲g[a, q] t) :
    GBound R q y r := h.via ha fun _ => g _

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
