module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Test.Increment


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {a b c d : Coords σ} {u v : ℝ}

structure Mark (F : Level) (p : Pole) : Prop where
  nn : 0 ≤ p
  anc : p.IsAnchor
  lvl : p.AtLevel F

namespace Test

/-! ## Induction

`Row` knows how to furnish partial subspaces X_v inside the kernel,
transported from a space S_v of coefficients by multiplying by M.
It carries the desired length identity on this sample.
The `Keeps` inequality tracks how well it approximates. Track it at
two widths: W (full width) and R = W−p.width.

M need not act at shift zero; use width v+W to assert that it sends
S_v exactly onto X_v.
-/

section
variable (A : Test F a) (w : World σ F)

private structure Row (p : Pole) (W : ℝ) where
  b : Coords σ
  M : Mat b a
  ok : Allowed σ F W M
  ind : Inj σ M
  S (v : ℝ) : Subobject (w.tape b v)
  X (v : ℝ) : Subobject (w.tape a v)
  sub v : X v ≤ A.ker w v
  maps v :
    (S v).push (w.through v (v+W) M) = (X v).push (w.widen a v (v+W))
  agree : size (S W ⊓ w.anchor b W p) = size (S (W-p.width))

private def Keeps {p W} (r : Row A w p W) (δ t v : ℝ) :=
  A.k (min t v) + cap F r.b * (v-t)⁺ ≤ size (r.S v) + cap F r.b * δ

private def State (p : Pole) (W δ t : ℝ) :=
  ∃ r : Row A w p W, Keeps A w r δ t W ∧ Keeps A w r δ t (W-p.width)

end

variable (A : Test F a) (w : World σ F) [w.Good]
variable {p : Pole} (hp : Mark F p)
variable {W δ t t' : ℝ} (hW : p.width ≤ W)
include hp hW

omit [w.Good] in
private lemma state_zero (δ) : State A w p W δ 0 := by
  have hw := (Pole.width_nonneg hp.nn).trans hW
  let r : Row A w p W := {
    b := noCoords σ
    M := 0
    ok := Allowed.zero
    ind := Inj.empty _
    S := fun _ ↦ ⊥
    X := fun _ ↦ ⊥
    sub := fun _ ↦ bot_le
    maps := fun _ ↦ by simp
    agree := by rw [bot_inf_eq, size_bot, size_bot]
  }
  have h (v) (hv : 0 ≤ v) : Keeps A w r δ 0 v := by
    simp [Keeps, r, min_eq_left hv, cap_no, k_zero]
  exact ⟨r, h W hw, h _ (sub_nonneg.mpr hW)⟩

omit hp hW [w.Good] in
private lemma size_range (c : Coords σ) (ht : 0 ≤ t) (v : ℝ) :
    size (imageSubobject (w.widen c (v-t) v)) = cap F c * (v-t)⁺ := by
  have := w.mono_widen c (sub_le_self v ht)
  rw [size_imageSubobject, rk_of_mono, World.len_tape]

omit hW in
private lemma agree_range (c : Coords σ) (ht : 0 ≤ t) (ht' : t ≤ W) :
    size (imageSubobject (w.widen c (W-t) W) ⊓ w.anchor c W p) =
      size (imageSubobject (w.widen c (W-p.width-t) (W-p.width))) := by
  have h₀ := sub_nonneg.mpr ht'
  have h₁ := sub_le_self W ht
  have := w.mono_widen c h₁
  rw [size_range _ c ht, ← push_pull, size_push_of_mono, w.pull_widen_anchor c h₀ h₁,
    w.size_anchor c h₀ hp.nn hp.anc hp.lvl, sub_right_comm]

omit hp hW in
private lemma step_arith (k : ℝ → ℝ)
    {v m n y : ℝ}
    (h : t ≤ t') (hd : t'-t ≤ δ) (cross : t' ≤ v ∨ v ≤ t)
    (hn : 0 ≤ n) (bound : k t' - k t ≤ (m+n)*(t'-t))
    (old : k (min t v) + m*(v-t)⁺ ≤ y + m*δ) :
    k (min t' v) + (m+n)*(v-t')⁺ ≤ y + n*(v-t')⁺ + (m+n)*δ := by
  obtain h₁|h₂ := cross
  · have h₂ := h.trans h₁
    rw [min_eq_left h₂, posPart_of_nonneg (sub_nonneg.mpr h₂)] at old
    rw [min_eq_left h₁, posPart_of_nonneg (sub_nonneg.mpr h₁)]
    linarith [mul_le_mul_of_nonneg_left hd hn]
  · have h₁ := h₂.trans h
    rw [min_eq_right h₂, posPart_of_nonpos (sub_nonpos.mpr h₂)] at old
    rw [min_eq_right h₁, posPart_of_nonpos (sub_nonpos.mpr h₁)]
    linarith [mul_nonneg hn ((sub_nonneg.mpr h).trans hd)]

private lemma state_step
    (h : t ≤ t') (hd : t'-t ≤ δ) (ht : 0 ≤ t') (ht' : t' ≤ W)
    (cross : t' ≤ W-p.width ∨ W-p.width ≤ t)
    (s : State A w p W δ t) :
    State A w p W δ t' := by
  have hw := (Pole.width_nonneg hp.nn).trans hW
  obtain ⟨r,hk,hr⟩ := s
  obtain ⟨c,N,hN,hz,hi,bound⟩ := A.increment h r.ind
  have hNW := hN.mono ht'
  have hsmall (v) : Allowed σ F (v-(v-t')) N := hN.mono (by simp)
  let r' : Row A w p W := {
    b := pair r.b c
    M := cols r.M N
    ok := r.ok.cols hNW
    ind := hi
    S v := (w.binTape _ _ _).subobj (r.S v) (imageSubobject (w.widen c (v-t') v))
    X v := r.X v ⊔ imageSubobject (w.through (v-t') v N)
    sub v := sup_le (r.sub v) (A.through_le w (hsmall v) hz)
    maps v := by
      have hab : W ≤ (v+W)-v := by simp
      have hw' : v ≤ v+W := by simpa
      rw [w.push_binTape (r.ok.mono hab) (hNW.mono hab), r.maps, push_sup]
      congr 1
      rw [← push_top, ← push_comp, w.widen_through (sub_le_self v ht) (hNW.mono hab),
        ← push_top, ← push_comp, w.through_widen (hsmall v) hw']
    agree := by
      rw [← w.binTape_anchor hw, inf_bin, size_bin, size_bin, r.agree, agree_range w hp c ht ht']
  }
  rw [cap_pair] at bound
  have g (v) (hc : t' ≤ v ∨ v ≤ t) (ok : Keeps A w r δ t v) : Keeps A w r' δ t' v := by
    dsimp only [Keeps, r']
    rw [size_bin, cap_pair, size_range w c ht]
    exact step_arith A.k h hd hc (cap_nonneg ..) bound ok
  exact ⟨r',g _ (.inl ht') hk, g _ cross hr⟩

omit hp hW in
private lemma march (P : ℝ → Prop) (hd : 0 < δ)
    {u v : ℝ} (huv : u ≤ v) (start : P u)
    (step : ∀ s t, u ≤ s → s ≤ t → t ≤ v → t-s ≤ δ → P s → P t) :
    P v := by
  have g (n : ℕ) : P (min (u + n*δ) v) := by
    induction n with
    | zero => simpa [huv] using start
    | succ n ih =>
      push_cast
      refine step _ _ (le_min (le_add_of_nonneg_right (by positivity)) huv)
        (min_le_min (by linarith) le_rfl) (min_le_right ..) ?_ ih
      rcases le_total (u + n*δ) v with h|h
      · rw [min_eq_left h]
        linarith [min_le_left (u + (n+1)*δ) v]
      · rw [min_eq_right h]
        linarith [min_le_right (u + (n+1)*δ) v]
  obtain ⟨n,hn⟩ := exists_nat_gt ((v-u)/δ)
  have : v ≤ u + n*δ := by linarith [(div_lt_iff₀ hd).mp hn]
  simpa only [min_eq_right this] using g n

private lemma state_end (hd : 0 < δ) : State A w p W δ W := by
  have h₀ := sub_nonneg.mpr hW
  have h₁ := sub_le_self W (Pole.width_nonneg hp.nn)
  refine march _ hd h₁ (march _ hd h₀ (state_zero A w hp hW _) ?_) ?_
  · intro s t hs h ht gap
    exact state_step A w hp hW h gap (hs.trans h) (ht.trans h₁) (.inl ht)
  · intro s t hs h ht gap
    exact state_step A w hp hW h gap ((h₀.trans hs).trans h) ht (.inr hs)

/-! ## Passing to limits -/

/-- Rank after cutting by an anchor equals literal rank at reduced width. -/
theorem size_inf_anchor :
    size (A.ker w W ⊓ w.anchor a W p) = size (A.ker w (W-p.width)) := by
  have hw := (Pole.width_nonneg hp.nn).trans hW
  let R := W-p.width
  let B := w.anchor a W p
  let S := {x : Subobject (w.tape a W) × Subobject (w.tape a R) |
    size (x.1 ⊓ B) = size x.2}
  have hc : IsClosed S :=
    isClosed_eq
      (continuous_size.comp (continuous_fst.inf continuous_const))
      (continuous_size.comp continuous_snd)
  change (A.ker w W,A.ker w R) ∈ S
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨d,hd,hε⟩ : ∃ d : ℝ, 0 < d ∧ cap F a * d < ε := by
    have := cap_nonneg F a
    refine ⟨ε / (cap F a+1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨r,hk,hr⟩ := state_end A w hp hW hd
  have hle (v) : v ≤ v+W := le_add_of_nonneg_right hw
  have ok (v) : Allowed σ F ((v+W)-v) r.M := r.ok.mono (by simp)
  have mono1 (v) := w.mono_through (ok v) r.ind
  have mono2 (v) := w.mono_widen a (hle v)
  have sz (v) : size (r.X v) = size (r.S v) := by
    rw [← size_push_of_mono (w.widen _ _ (v+W)), ← r.maps, size_push_of_mono]
  refine ⟨(r.X W, r.X R), ?_, ?_⟩
  · change size (r.X W ⊓ w.anchor a W p) = size (r.X R)
    unfold R
    rw [sz, ← r.agree, ← size_push_of_mono (w.widen _ _ (W+W)),
      ← w.pull_widen_anchor a hw (hle W), push_inf_pull,
      ← r.maps, ← push_inf_pull, w.pull_anchor hw (hle _) (ok _) r.ind, size_push_of_mono]
  · rw [Prod.dist_eq, max_lt_iff]
    have g (v) (hv : v ≤ W) (h : Keeps A w r d W v) :
        dist (A.ker w v) (r.X v) < ε := by
      unfold Keeps at h
      rw [min_eq_right hv, posPart_of_nonpos (sub_nonpos.mpr hv), mul_zero, add_zero] at h
      rw [dist_eq_size_sub (r.sub v), size_ker, sz]
      exact ((sub_le_iff_le_add'.mpr h).trans (mul_le_mul_of_nonneg_right
        (r.ind.cap_le F) hd.le)).trans_lt hε
    exact ⟨g W le_rfl hk, g R (sub_le_self W (Pole.width_nonneg hp.nn)) hr⟩

end BSD.P2.Primary.Test

end OAI.NumberTheory.BirchSwinnertonDyer
