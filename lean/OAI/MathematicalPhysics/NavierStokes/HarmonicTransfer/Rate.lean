module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
import OAI.Analysis.AsymptoticField.Representatives

/-!
# Directional symbol rates within a tile

`TrigonometricField.Rate` records a potentially improved derivative rate in one direction.
The condition `RateOK` on the rate profile allows interpolation in that
direction, to transfer value bounds to all (rescaled) derivative bounds.

The pointwise version `RateAt` is useful for more exotic directions.

Several descriptions of this condition are useful: an elementary
inequality for iterated derivatives (`RateAt`); a singleton test
in a cone jet; a ball-tested jet for a function of one variable.
We develop its algebra, translation between descriptions, and
interpolation on segments. This also yields a local Bernstein
inequality in the basic directions of the tile (`rateAt_point`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

section

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Suitability conditions on a symbolic derivative-rate profile. -/
structure Tile.RateOK (b : Tile X) (v : X) (ρ : X → ℝ) : Prop where
  pos : ∀ x ∈ b.dom, 0 < ρ x
  step : ∀ x ∈ b.dom, ∃ s : 𝓡, ‖s‖ = (ρ x)⁻¹ ∧
    ∀ t ∈ Icc (0 : 𝓡) 1, x + (t * s) • v ∈ b.dom ∧ ρ (x + (t * s) • v) ≤ ρ x
  stable : ∀ x ∈ b.dom, ∀ w ∈ b.cap, ∀ t : 𝓡, ‖t‖ < 1 → ρ (x + t • w) ≤ ρ x

variable {b : Tile X} {v : X}

theorem Tile.RateOK.of_cap (hv : v ∈ b.cap) : b.RateOK v (fun _ => 1) where
  pos _ _ := one_pos
  step x hx := by
    refine ⟨1, by simp, fun t ht => ⟨b.step hx hv ?_, le_rfl⟩⟩
    simpa using norm_mono ht.1 ht.2
  stable _ _ _ _ _ _ := le_rfl

namespace TrigonometricField

/-- Symbol estimate at one point. -/
def RateAt (v : X) (r : ℝ) (f : TrigonometricField b) (x : X) (A : ℝ) : Prop :=
  ∀ n, ‖pdn v n f x‖ ≤ A * r ^ n

/-- Repeated derivative bounds on the whole tile with a uniform prefactor. -/
def Rate (v : X) (ρ : X → ℝ) (f : TrigonometricField b) : Prop :=
  ∃ A, ∀ x ∈ b.dom, RateAt v (ρ x) f x A

theorem pdn_congr_of_eventuallyEq {a : Tile X} {x}
    {f : TrigonometricField a} {g : TrigonometricField b}
    (ha : x ∈ a.dom) (hb : x ∈ b.dom) (eq : f =ᶠ[𝓝 x] g) (v n) :
    pdn v n f x = pdn v n g x := by
  rw [pdn_apply _ _ _ ha, pdn_apply _ _ _ hb, cds_congr_nhds eq]

theorem RateAt.congr {a : Tile X} {x} {f : TrigonometricField a} {g : TrigonometricField b} {v r M}
    (ha : x ∈ a.dom) (hb : x ∈ b.dom) (eq : f =ᶠ[𝓝 x] g) (h : RateAt v r g x M) :
    RateAt v r f x M := by
  intro n
  rw [pdn_congr_of_eventuallyEq ha hb eq]
  exact h n

/-! ## Algebra -/

variable {r A B : ℝ} {f g : TrigonometricField b} {x : X}

theorem rateAt_step (hv : ‖f x‖ ≤ A)
    (hd : RateAt v r (pd v f) x (A * r)) : RateAt v r f x A := by
  rintro (_ | n)
  · simpa using hv
  · rw [pdn_succ, pow_succ', ← mul_assoc]
    exact hd n

namespace RateAt

variable {s : ℝ}

theorem val (hf : RateAt v r f x A) : ‖f x‖ ≤ A := by simpa using hf 0

theorem nonneg (hf : RateAt v r f x A) : 0 ≤ A := (norm_nonneg _).trans hf.val

theorem mono (hf : RateAt v r f x A) (hr : 0 ≤ r) (hrs : r ≤ s) (hAB : A ≤ B) :
    RateAt v s f x B := fun n =>
  (hf n).trans (mul_le_mul hAB (pow_le_pow_left₀ hr hrs n) (pow_nonneg hr _) (hf.nonneg.trans hAB))

theorem mono_amp (hf : RateAt v r f x A) (hr : 0 ≤ r) (hAB : A ≤ B) :
    RateAt v r f x B := hf.mono hr le_rfl hAB

theorem of_cap (hv : v ∈ b.cap) (f : TrigonometricField b) (x : X) :
    RateAt v 1 f x ‖f‖ := fun n => by
  rw [one_pow, mul_one]
  exact (norm_apply_le _ _).trans (pdn_bound hv n f)

theorem pdn (hf : RateAt v r f x A) (m : ℕ) :
    RateAt v r (pdn v m f) x (A * r ^ m) := by
  intro n
  rw [← pdn_add, Nat.add_comm]
  simpa only [pow_add, mul_assoc] using hf (m + n)

theorem pd (hf : RateAt v r f x A) : RateAt v r (pd v f) x (A * r) := by
  simpa only [pdn_one, pow_one] using hf.pdn 1

theorem add (hf : RateAt v r f x A) (hg : RateAt v r g x A) :
    RateAt v r (f + g) x A := by
  intro n
  rw [map_add, add_apply]
  exact um_add (hf n) (hg n)

private theorem eq_zero_of_neg (hf : RateAt v r f x A) (hr : r < 0) : A = 0 := by
  have h := (norm_nonneg _).trans (hf 1)
  rw [pow_one] at h
  exact hf.nonneg.eq_or_lt.elim Eq.symm fun h' => False.elim
    (not_lt.mpr h (mul_neg_of_pos_of_neg h' hr))

theorem add_max (hf : RateAt v r f x A) (hg : RateAt v r g x B) :
    RateAt v r (f + g) x (max A B) := by
  rcases lt_or_ge r 0 with hr | hr
  · have hab := (hf.eq_zero_of_neg hr).trans (hg.eq_zero_of_neg hr).symm
    subst B
    rw [max_self]
    exact hf.add hg
  · exact (hf.mono_amp hr (le_max_left ..)).add (hg.mono_amp hr (le_max_right ..))

theorem neg (hf : RateAt v r f x A) : RateAt v r (-f) x A := fun n => by simpa using hf n

theorem sub (hf : RateAt v r f x A) (hg : RateAt v r g x A) :
    RateAt v r (f - g) x A := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem zero : RateAt v r (0 : TrigonometricField b) x 0 := fun n => by simp

theorem of_pd_eq_zero (hr : 0 ≤ r) (h : TrigonometricField.pd v f = 0) : RateAt v r f x ‖f x‖ := by
  apply rateAt_step le_rfl
  rw [h]
  exact zero.mono_amp hr (mul_nonneg (norm_nonneg _) hr)

theorem const (hr : 0 ≤ r) (z : 𝓒) : RateAt v r (const (b := b) z) x ‖z‖ := by
  simpa only [const_apply] using (of_pd_eq_zero (x := x) hr (pd_const (b := b) v z))

theorem one (hr : 0 ≤ r) : RateAt v r (1 : TrigonometricField b) x 1 := by
  simpa only [norm_one] using! (const (b := b) (v := v) (x := x) hr 1)

theorem star (hf : RateAt v r f x A) : RateAt v r (star f) x A := by
  intro n
  rw [pdn_star, star_apply, norm_star]
  exact hf n

theorem mul (hf : RateAt v r f x A) (hg : RateAt v r g x B) :
    RateAt v r (f * g) x (A * B) := by
  intro n
  induction n generalizing f g A B with
  | zero =>
    simpa only [pdn_zero, mul_apply, pow_zero, mul_one] using
      (norm_mul_le (f x) (g x)).trans (mul_le_mul hf.val hg.val (norm_nonneg _) hf.nonneg)
  | succ n ih =>
    rw [pdn_succ, pd_mul, map_add, add_apply]
    apply um_add
    · exact (ih hf.pd hg).trans_eq (by rw [mul_right_comm A, mul_assoc, pow_succ'])
    · exact (ih hf hg.pd).trans_eq (by rw [pow_succ']; simp only [mul_assoc])

theorem smul (hf : RateAt v r f x A) (z : 𝓒) : RateAt v r (z • f) x (‖z‖ * A) := by
  intro n
  rw [map_smul, smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n) (norm_nonneg _)

theorem smul_dir (hf : RateAt v r f x A) (a : 𝓡) :
    RateAt (a • v) (‖a‖ * r) f x A := by
  intro n
  rw [pdn_smul_dir, smul_apply, norm_smul, norm_pow, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf n) (pow_nonneg (norm_nonneg _) _)

theorem pow (hf : RateAt v r f x A) (hr : 0 ≤ r) (n : ℕ) :
    RateAt v r (f ^ n) x (A ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (b := b) (v := v) (x := x) hr)
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

end RateAt

namespace Rate

variable {ρ τ : X → ℝ}

theorem mono (hf : Rate v ρ f) (hr : ∀ x ∈ b.dom, 0 ≤ ρ x)
    (ht : ∀ x ∈ b.dom, ρ x ≤ τ x) : Rate v τ f :=
  hf.imp fun _ h x hx => (h x hx).mono (hr x hx) (ht x hx) le_rfl

theorem neg (hf : Rate v ρ f) : Rate v ρ (-f) := hf.imp fun _ h x hx => (h x hx).neg

theorem zero : Rate v ρ (0 : TrigonometricField b) := ⟨0, fun _ _ => RateAt.zero⟩

theorem mul (hf : Rate v ρ f) (hg : Rate v ρ g) : Rate v ρ (f * g) := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  exact ⟨_, fun x hx => (hf x hx).mul (hg x hx)⟩

theorem add (hf : Rate v ρ f) (hg : Rate v ρ g) : Rate v ρ (f + g) := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  exact ⟨_, fun x hx => (hf x hx).add_max (hg x hx)⟩

theorem sub (hf : Rate v ρ f) (hg : Rate v ρ g) : Rate v ρ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem smul (hf : Rate v ρ f) (z : 𝓒) : Rate v ρ (z • f) := by
  obtain ⟨_, hf⟩ := hf
  exact ⟨_, fun x hx => (hf x hx).smul z⟩

theorem star (hf : Rate v ρ f) : Rate v ρ (star f) := hf.imp fun _ h x hx => (h x hx).star

theorem smul_dir (hf : Rate v ρ f) (a : 𝓡) :
    Rate (a • v) (fun x => ‖a‖ * ρ x) f :=
  hf.imp fun _ h x hx => (h x hx).smul_dir a

theorem of_cap (hv : v ∈ b.cap) (f : TrigonometricField b) : Rate v (fun _ => 1) f :=
  ⟨‖f‖, fun x _ => RateAt.of_cap hv f x⟩

theorem of_pd_eq_zero (hr : ∀ x ∈ b.dom, 0 ≤ ρ x) (h : pd v f = 0) : Rate v ρ f :=
  ⟨‖f‖, fun x hx =>
    (RateAt.of_pd_eq_zero (hr x hx) h).mono_amp (hr x hx) (norm_apply_le _ _)⟩

theorem const (hr : ∀ x ∈ b.dom, 0 ≤ ρ x) (z : 𝓒) : Rate v ρ (const (b := b) z) :=
  ⟨_, fun x hx => RateAt.const (hr x hx) z⟩

theorem one (hr : ∀ x ∈ b.dom, 0 ≤ ρ x) : Rate v ρ (1 : TrigonometricField b) :=
  ⟨1, fun x hx => RateAt.one (hr x hx)⟩

end Rate

/-- Lift a rate from a derivative, given a global positive lower bound. -/
theorem Rate.of_pd {r : X → ℝ} {a : ℝ} (ha : 0 < a) (lo : ∀ x ∈ b.dom, a ≤ r x)
    (h : Rate v r (TrigonometricField.pd v f)) : Rate v r f := by
  obtain ⟨m, h⟩ := h
  let A := max ‖f‖ (m / a)
  have hA : ‖f‖ ≤ A := le_max_left ..
  refine ⟨A, fun x hx => rateAt_step ((norm_apply_le ..).trans hA) ?_⟩
  apply (h x hx).mono_amp (ha.le.trans (lo x hx))
  exact ((div_le_iff₀ ha).mp (le_max_right ..)).trans
    (mul_le_mul_of_nonneg_left (lo x hx) ((norm_nonneg _).trans hA))

/-! ## Normalizing and slicing -/

variable {s : 𝓡}

theorem rateAt_one_iff_cjet (hx : x ∈ b.dom) :
    RateAt v 1 f x A ↔ JetBound {v} f x A := by
  constructor
  · intro h
    refine ⟨(f.jet hx).reg, fun vs hvs => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, vs = List.replicate n v :=
      ⟨_, (List.eq_replicate_iff.mpr ⟨rfl, hvs⟩)⟩
    simpa only [pdn_apply _ _ _ hx, one_pow, mul_one] using h n
  · intro h n
    rw [pdn_apply _ _ _ hx, one_pow, mul_one]
    exact h.bound _ (by simp)

theorem rateAt_iff_norm (hx : x ∈ b.dom) (hs : s ≠ 0) :
    RateAt v ‖s‖ f x A ↔ JetBound {s⁻¹ • v} f x A := by
  rw [← rateAt_one_iff_cjet hx]
  constructor
  · intro h
    simpa [hs] using h.smul_dir s⁻¹
  · intro h
    simpa [smul_inv_smul₀ hs] using h.smul_dir s

theorem rateAt_iff_singleton (hx : x ∈ b.dom) (hr : 0 < r) (hs : ‖s‖ = r⁻¹) :
    RateAt v r f x A ↔ JetBound {s • v} f x A := by
  have hn : s ≠ 0 := norm_pos_iff.mp (hs.symm ▸ inv_pos.mpr hr)
  simpa [hs] using (rateAt_iff_norm (f := f) (v := v) (A := A) hx (inv_ne_zero hn))

theorem rateAt_of_singletons (hx : x ∈ b.dom) (hr : 0 < r)
    (h : ∀ s : 𝓡, ‖s‖ = r⁻¹ → JetBound {s • v} f x A) :
    RateAt v r f x A := by
  have hs := norm_cpowN_log (inv_pos.mpr hr)
  exact (rateAt_iff_singleton hx hr hs).mpr (h _ hs)

variable {a : ℝ} in
theorem rateAt_of_jet {P : Set X} (hx : x ∈ b.dom) (hr : 0 < r)
    (hf : JetBound P f x a) (hP : ∀ s : 𝓡, ‖s‖ ≤ r⁻¹ → s • v ∈ P) :
    RateAt v r f x a := by
  exact rateAt_of_singletons hx hr fun s hs =>
    hf.mono_set (singleton_subset_iff.mpr (hP s hs.le))

/-- Also test mixed strings of scaled copies of `v`. -/
theorem RateAt.cjet (hf : RateAt v r f x A) (hx : x ∈ b.dom) (hr : 0 < r) :
    JetBound ((fun t : 𝓡 => t • v) '' {t | ‖t‖ ≤ r⁻¹}) f x A := by
  refine ⟨(f.jet hx).reg, fun vs hvs => ?_⟩
  rw [← pds_apply _ _ hx]
  suffices RateAt v r (pds vs f) x A from this.val
  induction vs with
  | nil => exact hf
  | cons w vs ih =>
    obtain ⟨⟨t, ht, rfl⟩, ht'⟩ := List.forall_mem_cons.mp hvs
    rw [pds, ContinuousLinearMap.comp_apply, pd_smul_dir, ← algebraMap_smul 𝓒]
    apply ((ih ht').pd.smul _).mono_amp hr.le
    rw [norm_algebraMap', mul_left_comm]
    apply mul_le_of_le_one_right hf.nonneg
    rw [← le_div_iff₀ hr, one_div]
    exact ht

theorem rateAt_iff_cjet_line (hr : 0 < r) (hx : x + s • v ∈ b.dom) :
    RateAt v r f (x + s • v) A ↔
      JetBound {v | ‖v‖ ≤ r⁻¹} (fun y => f (x + y • v)) s A := by
  have := b.model
  let L : 𝓡 →L[𝓡] X := .toSpanSingleton 𝓡 v
  constructor
  · intro h
    exact (h.cjet hx hr).comp_affine x L (fun t ht => ⟨t, ht, rfl⟩)
  · intro h
    refine rateAt_of_singletons hx hr fun t ht =>
      JetBound.of_affine x L rfl (f.jet hx).reg h ?_
    exact singleton_subset_iff.mpr ⟨t, ht.le, rfl⟩

theorem rateAt_left_iff_cjet {b : Tile (𝓡 × X)} {f : TrigonometricField b}
    (hr : 0 < r) (hx : (s, x) ∈ b.dom) :
    RateAt (1, 0) r f (s, x) A ↔
      JetBound {v | ‖v‖ ≤ r⁻¹} (fun y => f (y, x)) s A := by
  have h (y : 𝓡) : ((0, x) : 𝓡 × X) + y • ((1, 0) : 𝓡 × X) = (y, x) := by
    ext <;> simp
  simpa only [h] using (rateAt_iff_cjet_line (f := f) (A := A)
    (x := (0, x)) (v := (1, 0)) (s := s) hr (by rwa [h]))

theorem rateAt_right_iff_cjet {b : Tile (X × 𝓡)} {f : TrigonometricField b}
    (hr : 0 < r) (hx : (x, s) ∈ b.dom) :
    RateAt (0, 1) r f (x, s) A ↔
      JetBound {v | ‖v‖ ≤ r⁻¹} (fun y => f (x, y)) s A := by
  have h (y : 𝓡) : ((x, 0) : X × 𝓡) + y • ((0, 1) : X × 𝓡) = (x, y) := by
    ext <;> simp
  simpa only [h] using (rateAt_iff_cjet_line (f := f) (A := A)
    (x := (x, 0)) (v := (0, 1)) (s := s) hr (by rwa [h]))

theorem rateAt_single_iff_cjet {b : Tile 𝓡} {f : TrigonometricField b}
    (hr : 0 < r) (hx : s ∈ b.dom) :
    RateAt 1 r f s A ↔ JetBound {v | ‖v‖ ≤ r⁻¹} f s A := by
  simpa using (rateAt_iff_cjet_line (x := 0) (v := 1) (s := s) (f := f) (A := A)
    hr (by simpa using hx))

/-! ## Interpolation and regularity -/

/-- Promote a bound on values to a symbol bound.
Only an inward-pointing half interval is needed. -/
theorem promote_segment (hr : 0 < r) {s : 𝓡} (hs : ‖s‖ = r⁻¹)
    (h : ∀ t : 𝓡, 0 ≤ t → ‖t‖ < 1 →
      x + (t * s) • v ∈ b.dom ∧ RateAt v r f (x + (t * s) • v) B ∧
        ‖f (x + (t * s) • v)‖ ≤ A) :
    RateAt v r f x A := by
  have := b.model
  simp only [← smul_smul] at h
  have hn : ‖(0 : 𝓡)‖ < 1 := by simp
  have hx : x ∈ b.dom := by simpa using (h 0 le_rfl hn).1
  apply (rateAt_iff_singleton hx hr hs).mpr
  simpa using f.reg.interp_segment b.isOpen
    (fun t ht ht' => (h t ht ht').1)
    (fun t ht ht' => (rateAt_iff_singleton (h t ht ht').1 hr hs).mp (h t ht ht').2.1)
    (fun t ht ht' => (h t ht ht').2.2) 0 le_rfl hn

variable {ρ : X → ℝ}

namespace Rate

/-- Local promotion from a bound on values within the symbolic radius.
Only points of the tile are tested. -/
theorem promote (hf : Rate v ρ f) (ok : b.RateOK v ρ) (hx : x ∈ b.dom)
    (h : ∀ t : 𝓡, ‖t‖ < (ρ x)⁻¹ → x + t • v ∈ b.dom → ‖f (x + t • v)‖ ≤ A) :
    RateAt v (ρ x) f x A := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨s, hs, hsx⟩ := ok.step x hx
  refine promote_segment (B := B) (ok.pos x hx) hs ?_
  intro t ht ht1
  have hle : t ≤ 1 := le_of_not_gt fun h' =>
    ht1.not_ge (by simpa using norm_mono zero_le_one h'.le)
  obtain ⟨hy, hy'⟩ := hsx t ⟨ht, hle⟩
  refine ⟨hy, (hB _ hy).mono (ok.pos _ hy).le hy' le_rfl, h _ ?_ hy⟩
  rw [norm_mul, hs]
  exact mul_lt_of_lt_one_left (inv_pos.mpr (ok.pos x hx)) ht1

theorem rateAt (hf : Rate v ρ f) (ok : b.RateOK v ρ) (hx : x ∈ b.dom) :
    RateAt v (ρ x) f x ‖f‖ :=
  hf.promote ok hx fun _ _ _ => norm_apply_le _ _

end Rate

theorem rate_iff (ok : b.RateOK v ρ) :
    Rate v ρ f ↔ ∀ x ∈ b.dom, RateAt v (ρ x) f x ‖f‖ :=
  ⟨fun h _ hx => h.rateAt ok hx, fun h => ⟨_, h⟩⟩

theorem isClosed_rate (ok : b.RateOK v ρ) : IsClosed {f : TrigonometricField b | Rate v ρ f} := by
  simp_rw [rate_iff ok, RateAt, ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_le (((continuous_apply x).comp (pdn v n).continuous).norm)
      (continuous_norm.mul continuous_const)

variable {M : ℝ}

/-- Local Bernstein, at the cap scale in one direction. -/
theorem rateAt_point (hx : x ∈ b.dom)
    {r : 𝓡} (hr : r ≠ 0) (hv : r⁻¹ • v ∈ b.cap)
    (h : ∀ s : 𝓡, ‖s‖ < ‖r‖⁻¹ → x + s • v ∈ b.dom → ‖f (x + s • v)‖ ≤ M) :
    RateAt v ‖r‖ f x M := by
  have h0 := norm_pos_iff.mpr hr
  rw [rateAt_iff_norm hx hr, ← rateAt_one_iff_cjet hx]
  refine (Rate.of_cap hv f).promote (.of_cap hv) hx fun t ht => ?_
  rw [smul_smul]
  apply h
  rw [norm_mul, norm_inv]
  exact mul_lt_of_lt_one_left (inv_pos.mpr h0) (by simpa using ht)

theorem pd_point (hx : x ∈ b.dom)
    {r : 𝓡} (hr : r ≠ 0) (hv : r⁻¹ • v ∈ b.cap)
    (h : ∀ s : 𝓡, ‖s‖ < ‖r‖⁻¹ → x + s • v ∈ b.dom → ‖f (x + s • v)‖ ≤ M) :
    ‖pd v f x‖ ≤ ‖r‖ * M :=
  (rateAt_point hx hr hv h).pd.val.trans_eq (mul_comm ..)

/-! Rate regularity is stable under all derivatives: promote in the cap direction,
using stability of the rate in a cap step. -/

theorem Rate.rateAt_pdn_cap (hf : Rate v ρ f) (ok : b.RateOK v ρ) (hx : x ∈ b.dom)
    {w : X} (hw : w ∈ b.cap) (m : ℕ) :
    RateAt v (ρ x) (pdn w m f) x ‖f‖ := by
  intro n
  rw [pdn_comm]
  have h : RateAt w 1 (pdn v n f) x (‖f‖ * (ρ x) ^ n) := by
    apply (Rate.of_cap hw _).promote (.of_cap hw) hx
    intro t ht hy
    rw [inv_one] at ht
    exact ((hf.rateAt ok hy).mono (ok.pos _ hy).le (ok.stable x hx w hw t ht) le_rfl) n
  simpa only [one_pow, mul_one] using h m

theorem Rate.pdn (hf : Rate v ρ f) (ok : b.RateOK v ρ) (w : X) (m : ℕ) :
    Rate v ρ (pdn w m f) := by
  obtain ⟨a, ha, ha'⟩ := b.exists_cap w
  have hs : Rate v ρ (TrigonometricField.pdn (a • w) m f) :=
    ⟨_, fun _ hx => hf.rateAt_pdn_cap ok hx ha' m⟩
  have hs' := hs.smul (algebraMap 𝓡 𝓒 ((a ^ m)⁻¹))
  rwa [algebraMap_smul, pdn_smul_dir, inv_smul_smul₀ (pow_ne_zero _ ha)] at hs'

theorem Rate.pd (hf : Rate v ρ f) (ok : b.RateOK v ρ) (w : X) : Rate v ρ (pd w f) := by
  simpa only [pdn_one] using hf.pdn ok w 1

theorem Rate.pds (hf : Rate v ρ f) (ok : b.RateOK v ρ) (vs : List X) :
    Rate v ρ (pds vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact ih.pd ok v

/-!
## Reciprocals

A reciprocal is tame as long as the function is bounded below in norm by a positive constant and its
pointwise size dominates its (normalized) derivatives. We record two forms of this
criterion: for membership in the field algebra itself, and for
preserving a directional rate.
-/

theorem isUnit_of_jet (hr : 0 < r) (h : ∀ x ∈ b.dom, r ≤ ‖f x‖)
    (hj : ∀ x ∈ b.dom, JetBound b.cap f x ‖f x‖) : IsUnit f := by
  have hp (x) (hx : x ∈ b.dom) : 0 < ‖f x‖ := hr.trans_le (h _ hx)
  have hn (x) (hx : x ∈ b.dom) : f x ≠ 0 := norm_pos_iff.mp (hp _ hx)
  have hv : b.Fits (fun x => (f x)⁻¹) := by
    refine ⟨f.reg.inv hn, r⁻¹, fun x hx => ?_⟩
    exact ((hj _ hx).inv (hn _ hx) le_rfl).mono ((inv_le_inv₀ (hp _ hx) hr).mpr (h _ hx))
  refine isUnit_iff_exists_inv.mpr ⟨of _ hv, ext fun x hx => ?_⟩
  rw [mul_apply, of_apply _ _ hx, one_apply, mul_inv_cancel₀ (hn _ hx)]

theorem jet_of_pd (hx : x ∈ b.dom) (h : ‖f x‖ ≤ r) (hp : ∀ v ∈ b.cap, ‖pd v f‖ ≤ r) :
    JetBound b.cap f x r := by
  refine JetBound.of_dirDerivWithin (f.jet hx).reg h fun v hv => ?_
  refine (((pd v f).jet hx).mono (hp _ hv)).congr ?_
  filter_upwards [b.isOpen.mem_nhds hx] with y hy
  exact (pd_apply v f hy).symm

theorem isUnit_of_pd (hr : 0 < r) (h : ∀ x ∈ b.dom, r ≤ ‖f x‖)
    (hp : ∀ v ∈ b.cap, ‖pd v f‖ ≤ r) : IsUnit f :=
  isUnit_of_jet hr h fun x hx => jet_of_pd hx le_rfl fun v hv => (hp v hv).trans (h x hx)

theorem ne_zero_apply (hf : IsUnit f) (x : X) : f x ≠ 0 :=
  (hf.map (ev x)).ne_zero

theorem inverse_apply (hf : IsUnit f) (x : X) : Ring.inverse f x = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← mul_apply, Ring.mul_inverse_cancel _ hf, one_apply]

theorem norm_inverse_le (hf : IsUnit f) (hr : 0 < r) (h : ∀ x ∈ b.dom, r ≤ ‖f x‖) :
    ‖Ring.inverse f‖ ≤ r⁻¹ := by
  refine norm_le fun x hx => ?_
  rw [inverse_apply hf, norm_inv]
  exact (inv_le_inv₀ (hr.trans_le (h _ hx)) hr).mpr (h _ hx)

theorem pd_inverse (hf : IsUnit f) (v : X) :
    pd v (Ring.inverse f) = -(Ring.inverse f ^ 2 * pd v f) := by
  apply hf.mul_left_cancel
  rw [mul_neg, sq, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hf, one_mul]
  apply eq_neg_of_add_eq_zero_left
  rw [mul_comm _ (pd v f), add_comm, ← pd_mul, Ring.mul_inverse_cancel _ hf]
  exact pd_const v 1

theorem RateAt.inverse (h : RateAt v r f x ‖f x‖) (hf : IsUnit f) (hx : x ∈ b.dom)
    (hr : 0 < r) :
    RateAt v r (Ring.inverse f) x ‖Ring.inverse f x‖ := by
  rw [inverse_apply hf, norm_inv]
  refine rateAt_of_singletons hx hr fun a ha => ?_
  have j := (rateAt_iff_singleton hx hr ha).mp h
  exact (j.inv (ne_zero_apply hf _) le_rfl).congr (.of_forall (inverse_apply hf))

theorem Rate.inverse (h : Rate v ρ f) (ok : b.RateOK v ρ) (hf : IsUnit f)
    (hval : ∀ x ∈ b.dom, ∀ t : 𝓡, ‖t‖ < (ρ x)⁻¹ → x + t • v ∈ b.dom →
      ‖f (x + t • v)‖ ≤ ‖f x‖) :
    Rate v ρ (Ring.inverse f) :=
  (rate_iff ok).mpr fun x hx =>
    ((h.promote ok hx (hval x hx)).inverse hf hx (ok.pos _ hx)).mono_amp
      (ok.pos _ hx).le (norm_apply_le _ _)

/-! ## Carrying directional rates to new domains -/

/-- Constant rate carries through any operator commuting with the derivative. -/
theorem Rate.map_const {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {c : Tile Y} (hf : Rate v (fun _ => r) f) (L : TrigonometricField b →L[𝓒] TrigonometricField c)
    (w : Y) (h : ∀ g, TrigonometricField.pd w (L g) = L (TrigonometricField.pd v g)) :
    Rate w (fun _ => r) (L f) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨‖L‖ * A, fun y _ n => ?_⟩
  rw [pdn_map h, mul_assoc]
  exact (norm_apply_le _ _).trans ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_le fun x hx => hA x hx n) (norm_nonneg L)))

end TrigonometricField

end

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {a : Tile X} {b : Tile Y}

namespace TrigonometricField

theorem Rate.carry {f : TrigonometricField a} {v : X} {w : Y} {ρ : X → ℝ} {σ : Y → ℝ}
    (hf : Rate v ρ f) (L : TrigonometricField a → TrigonometricField b)
    (hd : ∀ g, TrigonometricField.pd w (L g) = L (TrigonometricField.pd v g))
    (he : ∀ y ∈ b.dom, ∃ x ∈ a.dom, σ y = ρ x ∧ ∀ g, L g y = g x) :
    Rate w σ (L f) := by
  obtain ⟨A, h⟩ := hf
  refine ⟨A, fun y hy n => ?_⟩
  obtain ⟨x, hx, hρ, he⟩ := he y hy
  rw [pdn_map hd, he, hρ]
  exact h x hx n

theorem Rate.fst {f : TrigonometricField a} {v} {ρ : X → ℝ} (hf : Rate v ρ f) :
    Rate (v, 0) (fun x => ρ x.1) (TrigonometricField.fst (b := b) f) :=
  hf.carry _ (fun _ => pd_fst _ _)
    (fun _ hp => ⟨_, hp.1, rfl, fun _ => fst_apply _ hp⟩)

theorem Rate.slice {f : TrigonometricField (a.prod b)} {v} {ρ : X → ℝ}
    (hf : Rate (v, 0) (fun x => ρ x.1) f) {y} (hy : y ∈ b.dom) :
    Rate v ρ (TrigonometricField.slice y f) :=
  hf.carry _ (fun g => pd_slice g _ _)
    (fun x hx => ⟨(x, y), ⟨hx, hy⟩, rfl, fun _ => TrigonometricField.slice_apply _ hy hx⟩)

end TrigonometricField

/-! ## Examples of interpolation-compatible profiles -/

namespace Tile.RateOK

theorem left {ρ : X → ℝ} {v : X} (h : a.RateOK v ρ) :
    (a.prod b).RateOK (v, 0) (fun x => ρ x.1) where
  pos _ hx := h.pos _ hx.1
  step x hx := by
    obtain ⟨s, hs, hg⟩ := h.step _ hx.1
    exact ⟨s, hs, fun t ht => ⟨⟨(hg t ht).1, by simpa using hx.2⟩, (hg t ht).2⟩⟩
  stable _ hx _ hw := h.stable _ hx.1 _ hw.1

theorem right {ρ : Y → ℝ} {v : Y} (h : b.RateOK v ρ) :
    (a.prod b).RateOK (0, v) (fun x => ρ x.2) where
  pos _ hx := h.pos _ hx.2
  step x hx := by
    obtain ⟨s, hs, hg⟩ := h.step _ hx.2
    exact ⟨s, hs, fun t ht => ⟨⟨by simpa using hx.1, (hg t ht).1⟩, (hg t ht).2⟩⟩
  stable _ hx _ hw := h.stable _ hx.2 _ hw.2

end Tile.RateOK

end

theorem Tile.rateOK_interval {b : Tile 𝓡} (ord : b.dom.OrdConnected)
    {x y} (hx : x ∈ b.dom) (hy : y ∈ b.dom) {r : ℝ} (hr : 0 < r)
    (hle : r⁻¹ ≤ ‖y - x‖) : b.RateOK 1 (fun _ => r) := by
  refine ⟨fun _ _ => hr, fun t ht => ?_, fun _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨d, dn, hd⟩ := col_inward ord hx hy (inv_pos.mpr hr) hle ht
  exact ⟨d, dn, fun a ha => ⟨by simpa using hd a ha, le_rfl⟩⟩

namespace Time

theorem rateOK {r : ℝ} (hr : ‖emissionTimescale‖⁻¹ ≤ r) : timeTile.RateOK 1 (fun _ => r) := by
  have ht : 0 < ‖emissionTimescale‖ := norm_pos_iff.mpr (cpowN_pos _).ne'
  have hp := (inv_pos.mpr ht).trans_le hr
  refine Tile.rateOK_interval ordConnected zero_mem
    (abs_le_mem (abs_of_pos (cpowN_pos _)).le) hp ?_
  rwa [sub_zero, inv_le_comm₀ hp ht]

theorem le_sig : ‖emissionTimescale‖⁻¹ ≤ ‖sig‖ := by
  rw [sig, emissionTimescale, norm_cpowN, norm_cpowN, ← Real.exp_neg, Real.exp_le_exp]
  norm_num [Ex.sig, Ex.g, Ex.T]

end HarmonicTransfer.Time

end

end OAI.MathematicalPhysics.NavierStokes
