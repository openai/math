module

public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.L2
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# L² boundedness of kernels

`OpBound μ ν K A` bounds K as an operator L²(ν) → L²(μ) by A. We prove the
usual Schur and TT* tests and some rules for manipulating bounded kernels.
Also a notion of volume bound suited to these applications.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
open Set

namespace NearlyInternalMeasure
open scoped FastCol

variable [Scale] {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [Model Z Z₀]

/-- Apply the integral kernel K (second variable integrated). -/
def CMeasure.op (ν : CMeasure Y) (K : X × Y → 𝓒) (f : Y → 𝓒) (x : X) : 𝓒 :=
  ν.intC (fun y => K (x, y) * f y)

/-- L² bound for an NI kernel (first variable output, second input). -/
structure OpBound (μ : CMeasure X) (ν : CMeasure Y) (K : X × Y → 𝓒) (A : ℝ) : Prop where
  ni : NearlyInternalOn K (μ.base ×ˢ ν.base)
  nonneg : 0 ≤ A
  bound {f} (hf : NearlyInternalOn f ν.base) : μ.l2 (ν.op K f) ≤ A * ν.l2 f

section

variable {μ : CMeasure X} {ν : CMeasure Y} {K : X × Y → 𝓒} {A : ℝ}

theorem NearlyInternalOn.op {s : Set X} {f : Y → 𝓒}
    (hn : NearlyInternalOn K (s ×ˢ ν.base)) (hf : NearlyInternalOn f ν.base) :
    NearlyInternalOn (ν.op K f) s := NearlyInternalOn.intC (hn.mul hf.liftRight)

theorem CMeasure.op_swap {f g}
    (hn : NearlyInternalOn K (μ.base ×ˢ ν.base))
      (hf : NearlyInternalOn f ν.base) (hg : NearlyInternalOn g μ.base) :
    μ.intC (fun x => ν.op K f x * g x) =
      ν.intC (fun y => μ.op (fun p => K (p.2, p.1)) g y * f y) := by
  simp_rw [op, ← CMeasure.intC_mul_const]
  rw [μ.intC_swap ν ((hn.mul hf.liftRight).mul hg.liftLeft)]
  simp_rw [mul_right_comm _ (f _)]

namespace OpBound

/-! ## Duality & transpose -/

theorem test (h : OpBound μ ν K A) {f g}
    (hf : NearlyInternalOn f ν.base) (hg : NearlyInternalOn g μ.base) :
    ‖μ.intC (fun x => ν.op K f x * g x)‖ ≤ A * ν.l2 f * μ.l2 g :=
  (μ.norm_intC_mul_le (NearlyInternalOn.op h.ni hf) hg).trans
    (mul_le_mul_of_nonneg_right (h.bound hf) (μ.l2_nonneg _))

theorem of_test (hn : NearlyInternalOn K (μ.base ×ˢ ν.base)) (ha : 0 ≤ A)
    (h : ∀ {f g}, NearlyInternalOn f ν.base → NearlyInternalOn g μ.base →
      ‖μ.intC (fun x => ν.op K f x * g x)‖ ≤ A * ν.l2 f * μ.l2 g) :
    OpBound μ ν K A :=
  ⟨hn, ha, fun hf => μ.l2_dual (NearlyInternalOn.op hn hf)
    (mul_nonneg ha (ν.l2_nonneg _)) (fun _ hg => h hf hg)⟩

theorem flip (h : OpBound μ ν K A) : OpBound ν μ (fun p => K (p.2, p.1)) A := by
  apply of_test h.ni.swapPair h.nonneg
  intro f g hf hg
  rw [← CMeasure.op_swap h.ni hg hf, mul_right_comm A]
  exact h.test hg hf

/-! ## Schur's test -/

theorem schur (hn : NearlyInternalOn K (μ.base ×ˢ ν.base)) (ha : 0 ≤ A)
    (hr : ∀ x ∈ μ.base, ‖ν.intR (fun y => cabs (K (x, y)))‖ ≤ A)
    (hcol : ∀ y ∈ ν.base, ‖μ.intR (fun x => cabs (K (x, y)))‖ ≤ A) :
    OpBound μ ν K A := by
  refine ⟨hn, ha, fun {f} hf => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg ha (ν.l2_nonneg _))
  rw [mul_pow, ← CMeasure.norm_energy, ← CMeasure.norm_energy]
  let H (p : X × Y) := cabs (K p) * cabs (f p.2) ^ 2
  have nh : NearlyInternalOn H (μ.base ×ˢ ν.base) :=
    (NearlyInternalOn.cabs hn).mul ((NearlyInternalOn.cabs hf.liftRight).pow _)
  have pos (p) : 0 ≤ H p := mul_nonneg (cabs_nonneg _) (sq_nonneg _)
  calc
    _ ≤ A * ‖μ.intR (fun x => ν.intR (fun y => H (x, y)))‖ := by
      apply μ.norm_intR_le ((NearlyInternalOn.cabs (NearlyInternalOn.op hn hf)).pow _)
        (NearlyInternalOn.intR nh) _ ha
      · intro x hx
        rw [norm_pow, norm_cabs]
        have cs := ν.norm_intC_sq_le ((hn.holdLeft hx).mul hf)
          (NearlyInternalOn.cabs (hn.holdLeft hx))
          (nh.holdLeft hx) (fun _ _ => cabs_nonneg _) (fun _ _ => pos _) (fun y _ => by
            simp only [H, norm_mul, norm_pow, norm_cabs, mul_pow]
            rw [sq, mul_assoc])
        exact cs.trans (mul_le_mul_of_nonneg_right (hr _ hx) (norm_nonneg _))
      · exact fun x hx => ν.intR_nonneg (nh.holdLeft hx) (fun _ _ => pos _)
    _ ≤ A * (A * ‖ν.energy f‖) := by
      apply mul_le_mul_of_nonneg_left _ ha
      rw [μ.intR_swap ν nh]
      apply ν.norm_intR_le (NearlyInternalOn.intR nh.swapPair)
        ((NearlyInternalOn.cabs hf).pow _) (fun _ _ => sq_nonneg _) ha
      intro y hy
      dsimp only [H]
      rw [μ.intR_mul_const, norm_mul]
      exact mul_le_mul_of_nonneg_right (hcol y hy) (norm_nonneg _)
    _ = _ := by rw [← mul_assoc, sq]

end OpBound

/-! ## Correlation argument -/

namespace CMeasure

variable (μ : CMeasure X) (ν : CMeasure Y)

/-- Correlation kernel for a TT* argument with the test function on X. -/
def corr (K : X × Y → 𝓒) (p : X × X) :=
  ν.intC fun y => star (K (p.1, y)) * K (p.2, y)

theorem star_corr (x x' : X) :
    star (ν.corr K (x, x')) = ν.corr K (x', x) := by
  simp only [corr, ← intC_star, star_mul, star_star]

variable {μ ν}

/-- TT* identity (written for the transpose). -/
theorem intC_corr {f g} (hn : NearlyInternalOn K (μ.base ×ˢ ν.base))
    (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base) :
    μ.intC (fun x => μ.op (ν.corr K) f x * star (g x)) =
      ν.intC (fun y =>
        star (μ.op (fun p => K (p.2, p.1)) g y) *
          μ.op (fun p => K (p.2, p.1)) f y) := by
  have e x (hx : x ∈ μ.base) :
      μ.op (ν.corr K) f x =
        ν.intC (fun y => star (K (x, y)) * μ.op (fun p => K (p.2, p.1)) f y) := by
    simp only [op, corr, ← intC_mul_const]
    rw [μ.intC_swap ν (((hn.holdLeft hx).star.liftRight.mul hn).mul hf.liftLeft)]
    simp_rw [mul_assoc, intC_const_mul]
  let run := μ.op (fun p => K (p.2, p.1)) f
  calc
    _ = μ.intC (fun x => ν.op (fun p => star (K p)) run x * star (g x)) :=
      μ.intC_congr fun x hx => by rw [e x hx]; rfl
    _ = _ := by
      rw [op_swap hn.star (NearlyInternalOn.op hn.swapPair hf) hg.star]
      simp only [op, ← intC_star, star_mul']

end CMeasure

theorem NearlyInternalOn.corr (hn : NearlyInternalOn K (μ.base ×ˢ ν.base)) :
    NearlyInternalOn (ν.corr K) (μ.base ×ˢ μ.base) := by
  apply ν.intC_niOn
  exact (hn.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨hp.1.1, hp.2⟩)).star.mul
    (hn.comp (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)
      (fun _ hp => ⟨hp.1.2, hp.2⟩))

namespace OpBound

theorem corr (h : OpBound μ ν K A) : OpBound μ μ (ν.corr K) (A ^ 2) := by
  apply of_test (NearlyInternalOn.corr h.ni) (sq_nonneg A)
  intro f g hf hg
  have m := ν.norm_intC_mul_le (NearlyInternalOn.op h.flip.ni hg.star).star
    (NearlyInternalOn.op h.flip.ni hf)
  rw [← CMeasure.intC_corr h.ni hf hg.star, CMeasure.l2_star] at m
  simp only [star_star] at m
  have b := h.flip.bound hg.star
  rw [CMeasure.l2_star] at b
  exact m.trans ((mul_le_mul b (h.flip.bound hf) (ν.l2_nonneg _)
    (mul_nonneg h.nonneg (μ.l2_nonneg _))).trans
      (by rw [mul_mul_mul_comm, sq, ← mul_assoc, mul_right_comm]))

/-- TT*: if the correlation operator has cost A², K has cost A. -/
theorem of_corr (hn : NearlyInternalOn K (μ.base ×ˢ ν.base))
    (ha : 0 ≤ A) (h : OpBound μ μ (ν.corr K) (A ^ 2)) :
    OpBound μ ν K A := by
  suffices h' : OpBound ν μ (fun p => K (p.2, p.1)) A from h'.flip
  refine ⟨hn.swapPair, ha, fun {f} hf => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg ha (μ.l2_nonneg _))
  rw [mul_pow, CMeasure.sq_l2, ← CMeasure.intC_corr hn hf hf]
  simpa only [CMeasure.l2_star, mul_assoc, ← sq] using h.test hf hf.star

/-- TT* with Schur's test (column bound by symmetry). -/
theorem of_corr_row (hn : NearlyInternalOn K (μ.base ×ˢ ν.base))
    (ha : 0 ≤ A)
    (h : ∀ x ∈ μ.base, ‖μ.intR (fun x' => cabs (ν.corr K (x, x')))‖ ≤ A ^ 2) :
    OpBound μ ν K A := by
  refine of_corr hn ha (schur (NearlyInternalOn.corr hn) (sq_nonneg _) h ?_)
  intro x hx
  refine (μ.norm_intR_le' (NearlyInternalOn.cabs ((NearlyInternalOn.corr hn).holdRight hx))
    (NearlyInternalOn.cabs ((NearlyInternalOn.corr hn).holdLeft hx))
      (fun _ _ => cabs_nonneg _) ?_).trans (h x hx)
  intro x' _
  rw [norm_cabs, norm_cabs, ← ν.star_corr x x', norm_star]

/-! ## Manipulating kernels -/

variable {B : ℝ} {ρ : CMeasure Z}

theorem mono (h : OpBound μ ν K A) (hab : A ≤ B) :
    OpBound μ ν K B :=
  ⟨h.ni, h.nonneg.trans hab, fun hf =>
    (h.bound hf).trans (mul_le_mul_of_nonneg_right hab (ν.l2_nonneg _))⟩

theorem congr (h : OpBound μ ν K A) {K'} (eq : EqOn K' K (μ.base ×ˢ ν.base)) :
    OpBound μ ν K' A := by
  refine ⟨h.ni.congr eq, h.nonneg, fun {f} hf => le_trans ?_ (h.bound hf)⟩
  exact (μ.l2_congr fun x hx => ν.intC_congr
    (fun y hy => congrArg (· * f y) (eq (show (x, y) ∈ _ from ⟨hx, hy⟩)))).le

theorem zero (μ : CMeasure X) (ν : CMeasure Y) : OpBound μ ν (fun _ => 0) 0 :=
  schur (.const _) le_rfl (fun _ _ => by simp) (fun _ _ => by simp)

theorem vanishes (ha : 0 ≤ A)
    (eq : ∀ x ∈ μ.base, ∀ y ∈ ν.base, K (x, y) = 0) :
    OpBound μ ν K A :=
  ((zero μ ν).mono ha).congr (fun _ hp => eq _ hp.1 _ hp.2)

theorem add (h : OpBound μ ν K A) {K'} (h' : OpBound μ ν K' A) :
    OpBound μ ν (fun p => K p + K' p) A := by
  refine ⟨h.ni.add h'.ni, h.nonneg, fun {f} hf => ?_⟩
  unfold CMeasure.op
  simp_rw [add_mul, CMeasure.intC_add]
  exact (μ.l2_add (NearlyInternalOn.op h.ni hf) (NearlyInternalOn.op h'.ni hf)).trans
    (max_le (h.bound hf) (h'.bound hf))

theorem const_mul (h : OpBound μ ν K A) (c) :
    OpBound μ ν (fun p => c * K p) (‖c‖ * A) := by
  refine ⟨.mul (.const _) h.ni, mul_nonneg (norm_nonneg _) h.nonneg, fun {f} hf => ?_⟩
  unfold CMeasure.op
  simp_rw [mul_assoc, CMeasure.intC_const_mul, CMeasure.l2_const_mul]
  exact mul_le_mul_of_nonneg_left (h.bound hf) (norm_nonneg _)

theorem multiply (h : OpBound μ ν K A) {w} (nw : NearlyInternalOn w μ.base)
    (bw : ∀ x ∈ μ.base, ‖w x‖ ≤ 1) :
    OpBound μ ν (fun p => w p.1 * K p) A := by
  refine ⟨nw.liftLeft.mul h.ni, h.nonneg, fun {f} nf => le_trans ?_ (h.bound nf)⟩
  unfold CMeasure.op
  simp only [mul_assoc, CMeasure.intC_const_mul]
  have n := NearlyInternalOn.op h.ni nf
  exact μ.l2_mono (nw.mul n) n (fun x hx => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bw x hx))

/-- Substitution in the output variable. -/
theorem pull (h : OpBound μ ν K A) {φ} (hp : IsCPull ρ μ φ B) :
    OpBound ρ ν (fun p => K (φ p.1, p.2)) (B * A) where
  ni := h.ni.comp (hp.ni.liftLeft.prod NearlyInternalOn.id.snd) (fun _ hp' => ⟨hp.maps hp'.1, hp'.2⟩)
  nonneg := mul_nonneg hp.nonneg h.nonneg
  bound hf := by
    rw [mul_assoc]
    exact (hp.cost (NearlyInternalOn.op h.ni hf)).trans
      (mul_le_mul_of_nonneg_left (h.bound hf) hp.nonneg)

theorem pull_right (h : OpBound μ ν K A) {φ} (hp : IsCPull ρ ν φ B) :
    OpBound μ ρ (fun p => K (p.1, φ p.2)) (B * A) :=
  (h.flip.pull hp).flip

/-- Adjoin an extra output variable with a bounded-L² weight. -/
theorem inflate (h : OpBound μ ν K A)
    {w} (hw : NearlyInternalOn w (μ.base ×ˢ ρ.base)) (hb : 0 ≤ B)
    (bound : ∀ x ∈ μ.base, ρ.l2 (fun z => w (x, z)) ≤ B) :
    OpBound (μ.prod ρ) ν (fun p => w p.1 * K (p.1.1, p.2)) (B * A) where
  ni := hw.liftLeft.mul (h.ni.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨hp.1.1, hp.2⟩))
  nonneg := mul_nonneg hb h.nonneg
  bound {f} hf := by
    have n := NearlyInternalOn.op h.ni hf
    unfold CMeasure.op
    simp_rw [mul_assoc, CMeasure.intC_const_mul]
    refine (μ.l2_from_fiber ρ (hw.mul n.liftLeft) n hb ?_).trans
      (mul_le_mul_of_nonneg_left (h.bound hf) hb)
    intro x hx
    simp_rw [mul_comm (w _), CMeasure.l2_const_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (bound x hx) (norm_nonneg _)

/-- Integrate out an extra output variable. -/
theorem deflate {L} (h : OpBound (μ.prod ρ) ν L A) :
    OpBound μ ν (fun p => ρ.intC (fun z => L ((p.1, z), p.2))) (√‖ρ.mass‖ * A) := by
  have n : NearlyInternalOn L ((μ.base ×ˢ ρ.base) ×ˢ ν.base) := h.ni
  refine ⟨ρ.intC_niOn (n.comp
    ((NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst.snd)
    (fun _ hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩)),
    mul_nonneg (Real.sqrt_nonneg _) h.nonneg, fun {f} hf => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ ((μ.l2_intC ρ (NearlyInternalOn.op n hf)).trans
    (mul_le_mul_of_nonneg_left (h.bound hf) (Real.sqrt_nonneg _)))
  apply le_of_eq
  apply μ.l2_congr
  intro x hx
  simp only [CMeasure.op, ← CMeasure.intC_mul_const]
  exact ν.intC_swap ρ ((n.comp
    (((NearlyInternalOn.const x).prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst)
    (fun _ hp => ⟨⟨hx, hp.2⟩, hp.1⟩)).mul hf.liftLeft)

end OpBound

/-- Apply a kernel on the right factor, carrying an extra passive parameter. -/
def CMeasure.act (ν : CMeasure Y) (K : X × Y → 𝓒) (f : Z × Y → 𝓒) (p : Z × X) : 𝓒 :=
  ν.op K (fun y => f (p.1, y)) p.2

variable {ρ : CMeasure Z}

theorem NearlyInternalOn.act {s : Set X} {t : Set Z} {f : Z × Y → 𝓒}
    (n : NearlyInternalOn K (s ×ˢ ν.base)) (hf : NearlyInternalOn f (t ×ˢ ν.base)) :
    NearlyInternalOn (ν.act K f) (t ×ˢ s) :=
  ν.intC_niOn ((n.comp (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨hp.1.2, hp.2⟩)).mul
      (hf.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
        (fun _ hp => ⟨hp.1.1, hp.2⟩)))

namespace OpBound

/-- L² bound with an extra passive variable. -/
theorem passive (h : OpBound μ ν K A) (ρ : CMeasure Z) {f}
    (hf : NearlyInternalOn f (ρ.base ×ˢ ν.base)) :
    (ρ.prod μ).l2 (ν.act K f) ≤ A * (ρ.prod ν).l2 f :=
  ρ.l2_prod_le_mul μ ν (NearlyInternalOn.act h.ni hf) hf h.nonneg
    (fun z hz => h.bound (f := fun y => f (z, y)) (hf.holdLeft hz))

theorem passive_right (h : OpBound μ ν K A)
    {f} (hf : NearlyInternalOn f (ν.base ×ˢ ρ.base)) :
    (μ.prod ρ).l2 (fun p => ν.op K (fun y => f (y, p.2)) p.1)
      ≤ A * (ν.prod ρ).l2 f := by
  rw [μ.l2_swap, ν.l2_swap _ hf]
  · exact h.passive ρ (f := fun p => f (p.2, p.1)) hf.swapPair
  · exact (NearlyInternalOn.act h.ni hf.swapPair).swapPair

end OpBound
end

/-!
## Bounds on volumes · a stand-in for measure

There is no literal measure for arbitrary sets. Instead we use "volume"
to mean a bound on the norm of the integral of any sup-bounded function
supported there (and nearly internal, as usual).
-/

namespace CMeasure

/-- Upper bound on the volume of S: L∞-to-integral cost for
functions supported in S (on μ.base). -/
structure Volume (μ : CMeasure X) (S : Set X) (a : ℝ) : Prop where
  nn : 0 ≤ a
  real {f} {b : ℝ} (ni : NearlyInternalOn f μ.base) (hb : 0 ≤ b)
      (bound : ∀ x ∈ μ.base, ‖f x‖ ≤ b)
      (supp : ∀ x ∈ μ.base, f x ≠ 0 → x ∈ S) :
    ‖μ.intR f‖ ≤ a * b

namespace Volume
variable {μ : CMeasure X} {ν : CMeasure Y} {a b : ℝ} {S : Set X}

theorem cabs' (v : μ.Volume S a) {f}
    (ni : NearlyInternalOn f μ.base) (hb : 0 ≤ b)
    (bound : ∀ x ∈ μ.base, ‖f x‖ ≤ b)
    (supp : ∀ x ∈ μ.base, f x ≠ 0 → x ∈ S) :
    ‖μ.intR (fun x => cabs (f x))‖ ≤ a * b :=
  v.real (NearlyInternalOn.cabs ni) hb (fun x hx => by rw [norm_cabs]; exact bound x hx)
    (fun x hx h => supp x hx (fun e => h (by rw [e, cabs_zero])))

theorem complex (v : μ.Volume S a) {f}
    (ni : NearlyInternalOn f μ.base) (hb : 0 ≤ b)
    (bound : ∀ x ∈ μ.base, ‖f x‖ ≤ b)
    (supp : ∀ x ∈ μ.base, f x ≠ 0 → x ∈ S) :
    ‖μ.intC f‖ ≤ a * b :=
  (μ.norm_intC_le_cabs ni).trans (v.cabs' ni hb bound supp)

/-- Interval volume is bounded by diameter. -/
theorem interval (I : CIvl) {S : Set 𝓡} (ha : 0 ≤ a)
    (diam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ a) : I.vol.Volume S a := by
  refine ⟨ha, fun {f b} ni hb bound supp => ?_⟩
  by_cases z : I.vol.intR f = 0
  · rw [z, norm_zero]; exact mul_nonneg ha hb
  obtain ⟨y, hy, ny⟩ := intR_witness z
  rw [I.intR_eq ni]
  apply norm_intervalIntegral_le_of_center (I.uIcc_eq ▸ ni) y
  rw [I.uIcc_eq]
  intro x hx
  by_cases nx : f x = 0
  · rw [nx, norm_zero, mul_zero]; exact mul_nonneg ha hb
  exact mul_le_mul (diam _ (supp x hx nx) _ (supp y hy ny)) (bound _ hx) (norm_nonneg _) ha

theorem supset (μ : CMeasure X) (S) : μ.Volume S ‖μ.mass‖ :=
  ⟨norm_nonneg _, fun ni hb bound _ => by
    rw [mul_comm]
    exact μ.norm_intR_le ni (.const _) (fun _ _ => zero_le_one) hb
      (fun x hx => by rw [norm_one, mul_one]; exact bound x hx)⟩

/-- Fiber bounds on volume. -/
theorem fiber {R : Set (X × Y)} (hb : 0 ≤ b)
    (fst : μ.Volume {x | ∃ y, (x, y) ∈ R} a)
    (snd : ∀ x, ν.Volume {y | (x, y) ∈ R} b) :
    (μ.prod ν).Volume R (a * b) := by
  refine ⟨mul_nonneg fst.nn hb, fun {f _} ni hc bound supp => ?_⟩
  rw [intR_prod, mul_assoc]
  refine fst.real (NearlyInternalOn.intR ni) (mul_nonneg hb hc)
    (fun x hx => (snd x).real (ni.holdLeft hx) hc
      (fun y hy => bound _ ⟨hx, hy⟩)
      (fun y hy => supp _ ⟨hx, hy⟩)) (fun x hx h => ?_)
  obtain ⟨y, hy, k⟩ := intR_witness h
  exact ⟨y, supp _ ⟨hx, hy⟩ k⟩

theorem pair {I J : CIvl} {R : Set (𝓡 × 𝓡)} (ha : 0 ≤ a)
    (diam : ∀ x ∈ R, ∀ y ∈ R, ‖x - y‖ ≤ a) :
    (I.vol.prod J.vol).Volume R (a ^ 2) := by
  rw [pow_two]
  apply fiber ha
  · apply interval I ha
    rintro x ⟨y, h⟩ x' ⟨y', h'⟩
    exact le_trans (norm_fst_le ((x, y) - (x', y'))) (diam _ h _ h')
  · intro x
    exact interval J ha (fun y h y' h' =>
      le_trans (norm_snd_le ((x, y) - (x, y'))) (diam _ h _ h'))

theorem ball (I : CIvl) (ha : 0 ≤ a) (c : 𝓡) :
    I.vol.Volume {x | ‖x - c‖ ≤ a} a := by
  exact interval I ha (fun _ hx _ hy => um_trans' hx hy)

/-- A bound on L², using support in the first variable. -/
theorem two_prod (v : μ.Volume S a) {f}
    (ni : NearlyInternalOn f (μ.base ×ˢ ν.base)) (hb : 0 ≤ b)
    (bound : ∀ x ∈ μ.base, ν.l2 (fun y => f (x, y)) ≤ b)
    (supp : ∀ x ∈ μ.base, ∀ y ∈ ν.base, f (x, y) ≠ 0 → x ∈ S) :
    (μ.prod ν).l2 f ≤ √a * b := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hb)
  rw [sq_l2_prod, mul_pow, Real.sq_sqrt v.nn]
  apply v.real (ν.energy_niOn ni) (sq_nonneg _)
  · intro x hx
    rw [norm_energy]
    exact pow_le_pow_left₀ (ν.l2_nonneg _) (bound x hx) _
  · intro x hx n
    obtain ⟨y, hy, k⟩ := intR_witness n
    exact supp _ hx _ hy fun e => k (by simp [e])

theorem two (v : μ.Volume S a) {f}
    (ni : NearlyInternalOn f μ.base) (hb : 0 ≤ b)
    (bound : ∀ x ∈ μ.base, ‖f x‖ ≤ b)
    (supp : ∀ x ∈ μ.base, f x ≠ 0 → x ∈ S) :
    μ.l2 f ≤ √a * b := by
  simpa only [l2_prod_left, mass_dirac, norm_one, Real.sqrt_one, mul_one] using
    v.two_prod (ν := dirac (0 : 𝓡)) ni.liftLeft hb (by simpa [l2_const])
      (fun x hx _ _ => supp x hx)

end Volume
end CMeasure

namespace OpBound
variable {μ : CMeasure X} {ν : CMeasure Y} {ρ : CMeasure Z} {A : ℝ}

/-- Bundle a family of kernels (parameter joins the output variables).
Cost: square root of parameter volume. -/
theorem gather {S v} (vol : ρ.Volume S v)
    {K} (ni : NearlyInternalOn K ((ρ.base ×ˢ μ.base) ×ˢ ν.base))
    (ha : 0 ≤ A)
    (opp : ∀ z ∈ ρ.base, OpBound μ ν (fun p => K ((z, p.1), p.2)) A)
    (supp : ∀ p ∈ (ρ.base ×ˢ μ.base) ×ˢ ν.base, K p ≠ 0 → p.1.1 ∈ S) :
    OpBound (ρ.prod μ) ν K (√v * A) := by
  refine ⟨ni, mul_nonneg (Real.sqrt_nonneg _) ha, fun {f} hf => ?_⟩
  rw [mul_assoc]
  refine vol.two_prod (NearlyInternalOn.op ni hf) (mul_nonneg ha (ν.l2_nonneg _))
    (fun z hz => (opp _ hz).bound hf) (fun z hz x hx n => ?_)
  obtain ⟨y, hy, h⟩ := CMeasure.intC_witness n
  exact supp _ ⟨⟨hz, hx⟩, hy⟩ (left_ne_zero_of_mul h)

/-- Integrate a family of kernels. -/
theorem average {K} (ni : NearlyInternalOn K ((ρ.base ×ˢ μ.base) ×ˢ ν.base))
    (ha : 0 ≤ A)
    (opp : ∀ z ∈ ρ.base, OpBound μ ν (fun p => K ((z, p.1), p.2)) A) :
    OpBound μ ν (fun p => ρ.intC (fun z => K ((z, p.1), p.2))) (‖ρ.mass‖ * A) :=
  (((gather (.supset ρ univ) ni ha opp
    (fun _ _ _ => trivial)).pull (IsCPull.swap ..)).deflate).mono (by
      rw [one_mul, ← mul_assoc, ← sq, Real.sq_sqrt (norm_nonneg _)])

end OpBound

end NearlyInternalMeasure

end

end OAI.Analysis.AsymptoticField
