module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

/-!
# Taylor estimates and division for arc plots

* `taylor`: order n+1 remainder estimate after truncation to degree n
* `pcoeff_one_of_linear`: identify linear term by remainder estimate
* `deflate`: subtract constant, then divide by the variable
* `pcoeff_one_bilinear`: Leibniz
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

/-- Divide out one factor at zero by coefficient extraction on a
shifted annulus. This internal operator uses values away from zero,
so is robust even at negligible parameter. -/
@[expose] def Scale.deflate (K : Scale) [Cur] {A : Type*} [AddCommGroup A] [SMul ℝ A]
    (f : ℝ → A) (t : ℝ) : A :=
  K.pcoeff .laur (fun s =>
    let p := t + if 0 ≤ t then s else -s
    p⁻¹ • (f p - f 0)) 0

theorem Scale.deflate_apply (K : Scale) [Cur] {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
    (f : ℝ → ∀ i, A i) (t : ℝ) (i : ι) :
    K.deflate f t i = K.deflate (fun s => f s i) t := by
  simp only [Scale.deflate, Scale.pcoeff_apply, Pi.smul_apply, Pi.sub_apply]

variable {K : Scale} {m : PlotKind} {a b : ℝ} {s t : ℋ ℝ} {j : ℤ}

namespace PowerBall

variable {A : ℋ (Type*)} [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]
variable {B : PowerBall K A} {f g : ℋ (ℝ → A)}

theorem pcoeff_approx_sum (hB : B.HandlesPCoeff)
    {ι : Type*} (S : Finset ι) (p : ι → ℤ) (hp : ∀ i ∈ S, m.adm (p i)) (c : ℋ (ι → A))
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t - ∑ i ∈ S, m.mono (p i) t • c i))
    (j : ℤ) :
    B.Bd b (K.pcoeff m f j - ∑ i ∈ S, if p i = j then c i else 0) := by
  apply (hB _ _ (fun t => f t - ∑ i ∈ S, m.mono (p i) t • c i) h j).congr
  evt [K.pcoeff_polynomial S p hp c] with h
  rw [Scale.pcoeff_sub, h]

theorem Plot.pcoeff_mono_smul (hf : B.Plot m f) (hB : B.HandlesPCoeff)
    (hj : m.adm j) (k : ℤ) :
    B.Negl (K.pcoeff m (fun t => m.mono j t • f t) k - K.pcoeff m f (k - j)) := by
  intro b
  obtain ⟨S, hS, c, hc⟩ := hf.approx b
  have h := pcoeff_approx_sum (f := fun t => m.mono j t • f t) hB S (fun i => j + i)
    (fun i hi => hj.add (hS i hi)) c (b := b) (by
      intro t ht
      apply ((hc t ht).smul_zero (ht.mono hj)).congr
      have he : Ev (∀ i ∈ S, m.mono (j + i) t = m.mono j t * m.mono i t) := by
        rw [Ev, Filter.eventually_all_finset]
        exact fun i hi => ht.mono_add hj (hS i hi)
      evt [he]
      rw [smul_sub, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [he i hi, smul_smul]) k
  have h' := pcoeff_approx_sum hB S id hS c hc (k - j)
  apply (h.sub h').congr
  evt []
  simp [eq_sub_iff_add_eq', sub_sub_sub_cancel_right]

private def shift (t s : ℝ) : ℝ := t + if 0 ≤ t then s else -s

private theorem shift_bd (ht : K.Bd 0 t) (hs : K.Bd 0 s) : K.Bd 0 (shift t s) :=
  ht.add (hs.mono_left (by evt []; split <;> simp))

private theorem shift_mag (ht : K.Bd 0 t) (hs : K.PlotDom .laur s) :
    K.Mag 0 (shift t s) := by
  refine ⟨shift_bd ht hs.bd, hs.mag.lo.mono_left ?_⟩
  evt [hs.pos] with h
  rw [Real.norm_of_nonneg h.le, Real.norm_eq_abs, shift]
  split
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

/-- To bound a deflation, it suffices to bound the ordinary difference
quotient at parameters of unit magnitude and show the bound is preserved
by taking a coefficient on the annulus. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.deflate_induction {P : (ℋ A) → Prop} (ht : K.Bd 0 t)
    (h : ∀ p : ℋ ℝ, K.Mag 0 p → P (p⁻¹ • (f p - f 0)))
    (hc : ∀ g : ℋ (ℝ → A), (∀ s : ℋ ℝ, K.PlotDom .laur s → P (g s)) →
      P (K.pcoeff .laur g 0)) :
    P (K.deflate f t) :=
  hc (fun s => (shift t s)⁻¹ • (f (shift t s) - f 0)) fun _ hs => h _ (shift_mag ht hs)

theorem deflate_bd (hB : B.HandlesPCoeff)
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → B.Bd b (f t)) (ht : K.Bd 0 t) :
    B.Bd b (K.deflate f t) := by
  apply Scale.deflate_induction (P := B.Bd b) ht _ fun g hg => hB .laur b g hg 0
  intro p h
  exact ((hf _ h.bd).sub (hf _ Scale.Bd.zero)).smul_zero (by simpa using h.inv.bd)

private theorem zero_mem (n : ℕ) : 0 ∈ PlotKind.arc.range n := by simp [PlotKind.range]

private theorem part_zero {U : Type*} [AddCommGroup U] [Module ℝ U] (n : ℕ) (c : ℤ → U) :
    PlotKind.arc.part n c 0 = c 0 := by
  rw [PlotKind.part, Finset.sum_eq_single_of_mem 0 (zero_mem n), PlotKind.mono_zero, one_smul]
  intro j _ hj
  rw [PlotKind.mono, zero_zpow _ hj, zero_smul]

namespace Plot

variable (hf : B.Plot .arc f) (hB : B.HandlesPCoeff)

include hf hB

theorem pcoeff_zero : B.Negl (K.pcoeff .arc f 0 - f 0) := by
  intro b
  obtain ⟨n, h⟩ := hf.series hB b
  simpa [part_zero] using (h n le_rfl 0 .zero).neg

/-- Taylor remainder estimate. -/
theorem taylor (hb : ∀ s : ℋ ℝ, K.Bd 0 s → B.Bd b (f s))
    (n : ℕ) (ht : K.Bd a t) (ha : a ≤ 0) :
    B.Bd (b + (n + 1 : ℝ) * a) (f t - PlotKind.arc.part n (K.pcoeff .arc f) t) := by
  let d := b + (n + 1 : ℝ) * a
  obtain ⟨N, h⟩ := hf.series hB d
  let k := max n N
  have hb' : B.Bd d (PlotKind.arc.part k (K.pcoeff .arc f) t -
      PlotKind.arc.part n (K.pcoeff .arc f) t) := by
    have hnk := PlotKind.arc.range_mono (show n ≤ k from le_max_left ..)
    simp only [PlotKind.part, ← Finset.sum_sdiff_eq_sub hnk]
    apply Bd.sum
    intro j hj
    simp only [Finset.mem_sdiff, PlotKind.range, ite_eq_left, Finset.mem_Icc] at hj
    lift j to ℕ using hj.1.1
    simp only [PlotKind.arc_mono]
    have hj' : (n : ℝ) + 1 ≤ j := by exact_mod_cast (show n + 1 ≤ j by omega)
    apply ((hB .arc b f hb j).smul (ht.pow j)).mono
    unfold d
    nlinarith only [hj', ha]
  simpa using (h k (le_max_right ..) t (ht.mono ha)).add hb'

theorem linear (hb : ∀ s : ℋ ℝ, K.Bd 0 s → B.Bd b (f s))
    (ht : K.Bd a t) (ha : a ≤ 0) :
    B.Bd (b + 2 * a) (f t - f 0 - t • K.pcoeff .arc f 1) := by
  have h := hf.taylor hB hb 1 ht ha
  norm_num at h
  apply (h.add (hf.pcoeff_zero hB _)).congr
  evt []
  have e : PlotKind.arc.range 1 = {0, 1} := by decide
  simp [PlotKind.part, e, PlotKind.mono]
  abel

/-- To identify first coefficient, it suffices to test at sufficiently small powers. -/
theorem pcoeff_one_of_linear {x : ℋ A} (a b : ℝ)
    (h : ∀ r : ℝ, r ≤ a → B.Bd (b + 2 * r)
      (f (K.val ^ r) - f 0 - K.val ^ r • x)) :
    B.Negl (K.pcoeff .arc f 1 - x) := by
  obtain ⟨d, hd⟩ := hf.bound
  intro c
  obtain ⟨r, hr⟩ := exists_lt (min (min a 0) (c - max b d))
  simp only [lt_min_iff] at hr
  have hm := K.pow_mag r
  have he := (h r hr.1.1.le).sub_max (hf.linear hB hd hm.bd hr.1.2.le)
  apply Bd.mono (Bd.of_smul hm.lo (he.congr ?_))
  · rw [max_add_add_right]
    linarith only [hr.2]
  · evt []
    rw [smul_sub]
    abel

theorem pcoeff_comp_mul (hs : K.Bd 0 s) (j : ℤ) :
    B.Negl (K.pcoeff .arc (fun t => f (s * t)) j - s ^ j • K.pcoeff .arc f j) := by
  by_cases hj : PlotKind.arc.adm j
  · intro b
    obtain ⟨N, h⟩ := hf.series hB b
    let n := max N j.natAbs
    have hj' : j ∈ PlotKind.arc.range n :=
      PlotKind.mem_range.mpr ⟨hj, le_max_right ..⟩
    have e := pcoeff_approx hB (f := fun t => f (s * t)) (s := PlotKind.arc.range n)
      (c := fun k => s ^ k • K.pcoeff .arc f k) (b := b)
      (fun _ h => (PlotKind.mem_range.mp h).1) (by
        intro t ht
        have hb : K.Bd 0 (t * s) := by simpa using ht.bd.mul hs
        apply (h n (le_max_left ..) _ hb).congr
        evt []
        simp only [PlotKind.part, PlotKind.mono, mul_zpow, smul_smul]
        rw [mul_comm t s]) j
    simpa only [ite_eq_left hj'] using e
  · apply Negl.zero.congr
    evt []
    simp [K.pcoeff_inadm .arc j _ hj]

theorem pcoeff_zero_laur : B.Negl (K.pcoeff .laur f 0 - f 0) := by
  intro b
  obtain ⟨n, h⟩ := hf.series hB b
  have e := pcoeff_approx_sum (f := f) hB (m := .laur) (PlotKind.arc.range n) (fun j => 2 * j)
    (fun _ _ => .inl rfl) (K.pcoeff .arc f) (b := b) (by
      intro t ht
      apply (h n le_rfl t ht.bd).congr
      evt [ht.pos] with ht
      have he : Real.sqrt t ^ (2 : ℤ) = t := by exact_mod_cast Real.sq_sqrt ht.le
      simp [PlotKind.part, PlotKind.mono, zpow_mul, he]) 0
  simpa [zero_mem] using e.add (hf.pcoeff_zero hB b)

-- Compare deflate f to any approximate solution g. Evaluate relative to t
-- but avoiding 0 (using shift); extract the constant term.

omit hf in
private theorem deflate_approx (hg : B.Plot .arc g)
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → B.Bd b (t • g t - (f t - f 0))) (ht : K.Bd 0 t) :
    B.Bd b (g t - K.deflate f t) := by
  have hg' : B.Plot .arc (fun s => g (shift t s)) := by
    let r : ℋ ℝ := if 0 ≤ t then 1 else -1
    have hr : K.Bd 0 r := (K.const_bd (1 : ℝ)).mono_left (by evt []; unfold r; split <;> simp)
    refine hg.comp ?_ (fun _ hs => shift_bd ht hs.bd)
    apply ((Scale.Plot.const_bd ht).add ((Scale.Plot.const_bd hr).mul (K.plot_id .arc))).congr
    intros
    evt []
    simp [shift, r]
  let Q : ℋ (ℝ → A) := fun s => (shift t s)⁻¹ • (f (shift t s) - f 0)
  have hb := hB .laur b (fun s => g (shift t s) - Q s) (by
    intro s hs
    have hm := shift_mag ht hs
    have hi : K.Bd 0 (shift t s)⁻¹ := by simpa using hm.inv.bd
    apply ((h _ hm.bd).smul_zero hi).congr
    evt [hm.lo.ne_zero] with hn
    rw [smul_sub, inv_smul_smul₀ hn]) 0
  change B.Bd b (g t - K.pcoeff .laur Q 0)
  simpa [Scale.pcoeff_sub, shift] using hb.sub (hg'.pcoeff_zero_laur hB b)

-- Get such solutions by polynomial approximation.

omit hB in
private theorem exists_deflator (b : ℝ) :
    ∃ g : ℋ (ℝ → A), B.Plot .arc g ∧
      ∀ t : ℋ ℝ, K.Bd 0 t → B.Bd b (t • g t - (f t - f 0)) := by
  obtain ⟨_, ha⟩ := hf.bound
  obtain ⟨n, c, hc, e⟩ := hf.approx_bd ha b
  let S := (PlotKind.arc.range n).erase 0
  refine ⟨fun t => ∑ j ∈ S, PlotKind.arc.mono (j - 1) t • c j, ?_, ?_⟩
  · apply sum (f := fun j t => PlotKind.arc.mono (j - 1) t • c j)
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    have := (PlotKind.mem_range.mp hmem).1.nonneg
    exact mono (.inr (by omega)) (hc j hmem).modt
  · intro t ht
    apply ((e 0 .zero).sub (e t ht)).congr
    evt []
    have he : t • (∑ j ∈ S, PlotKind.arc.mono (j - 1) t • c j) =
        ∑ j ∈ S, PlotKind.arc.mono j t • c j := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hp : t * t ^ (j - 1) = t ^ j := by
        have hn := (Finset.mem_erase.mp hj).1
        symm
        simpa using zpow_add' (a := t) (m := 1) (n := j - 1) (.inr (.inl (by omega)))
      rw [smul_smul, PlotKind.mono, PlotKind.mono, hp]
    rw [he, part_zero, PlotKind.part, ← Finset.add_sum_erase _ _ (zero_mem n),
      PlotKind.mono_zero, one_smul]
    unfold S
    abel

theorem deflate : B.Plot .arc (K.deflate f) := by
  apply of_approx
  intro b
  obtain ⟨g, hg, h⟩ := exists_deflator hf b
  exact ⟨g, hg, fun _ ht => by simpa using (deflate_approx hB hg h ht).neg⟩

theorem smul_deflate (ht : K.Bd 0 t) :
    B.Negl (t • K.deflate f t - (f t - f 0)) := by
  intro b
  obtain ⟨g, hg, h⟩ := exists_deflator hf b
  apply ((h t ht).sub ((deflate_approx hB hg h ht).smul_zero ht)).congr
  evt []
  rw [smul_sub]
  abel

omit hf in
theorem eq_deflate (hg : B.Plot .arc g)
    (h : ∀ s : ℋ ℝ, K.Bd 0 s → B.Negl (s • g s - (f s - f 0)))
    (ht : K.Bd 0 t) : B.Negl (g t - K.deflate f t) := by
  exact fun b => deflate_approx hB hg (fun s hs => h s hs b) ht

theorem deflate_zero : B.Negl (K.deflate f 0 - K.pcoeff .arc f 1) := by
  intro b
  have hd := hf.deflate hB
  have h := hB .arc b (fun t => t • K.deflate f t - (f t - f 0))
    (fun _ ht => hf.smul_deflate hB ht b) 1
  have h1 := hd.pcoeff_mono_smul hB (j := 1) (.inr (by decide)) 1 b
  apply ((h.sub h1).sub (hd.pcoeff_zero hB b)).congr
  evt []
  simp [Scale.pcoeff_sub, Scale.pcoeff_const, PlotKind.mono]

end Plot

end PowerBall

namespace Scale

variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
variable {F : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]
variable {G : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup G] [∀ [Cur], NormedSpace ℝ G]
variable {f g : ℋ (ℝ → E)}

theorem Plot.pcoeff_mono_smul (hf : K.Plot m f)
    (hj : m.adm j) (k : ℤ) :
    K.Negl (K.pcoeff m (fun t => m.mono j t • f t) k - K.pcoeff m f (k - j)) :=
  hf.ball.pcoeff_mono_smul (K.handles_ball _) hj k

theorem deflate_bd
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd b (f t)) (ht : K.Bd 0 t) :
    K.Bd b (K.deflate f t) :=
  PowerBall.deflate_bd (K.handles_ball _) hf ht

namespace Plot

variable (hf : K.Plot .arc f)

include hf

theorem pcoeff_zero : K.Negl (K.pcoeff .arc f 0 - f 0) :=
  hf.ball.pcoeff_zero (K.handles_ball _)

/-- Taylor remainder estimate. -/
theorem taylor (hb : ∀ s : ℋ ℝ, K.Bd 0 s → K.Bd b (f s))
    (n : ℕ) (ht : K.Bd a t) (ha : a ≤ 0) :
    K.Bd (b + (n + 1 : ℝ) * a) (f t - PlotKind.arc.part n (K.pcoeff .arc f) t) :=
  hf.ball.taylor (K.handles_ball _) hb n ht ha

theorem linear (hb : ∀ s : ℋ ℝ, K.Bd 0 s → K.Bd b (f s))
    (ht : K.Bd a t) (ha : a ≤ 0) :
    K.Bd (b + 2 * a) (f t - f 0 - t • K.pcoeff .arc f 1) :=
  hf.ball.linear (K.handles_ball _) hb ht ha

/-- To identify first coefficient, it suffices to test at sufficiently small powers. -/
theorem pcoeff_one_of_linear {x : ℋ E} (a b : ℝ)
    (h : ∀ r : ℝ, r ≤ a → K.Bd (b + 2 * r)
      (f (K.val ^ r) - f 0 - K.val ^ r • x)) :
    K.Negl (K.pcoeff .arc f 1 - x) :=
  hf.ball.pcoeff_one_of_linear (K.handles_ball _) a b h

theorem pcoeff_comp_mul (hs : K.Bd 0 s) (j : ℤ) :
    K.Negl (K.pcoeff .arc (fun t => f (s * t)) j - s ^ j • K.pcoeff .arc f j) :=
  hf.ball.pcoeff_comp_mul (K.handles_ball _) hs j

theorem pcoeff_zero_laur : K.Negl (K.pcoeff .laur f 0 - f 0) :=
  hf.ball.pcoeff_zero_laur (K.handles_ball _)

theorem deflate : K.Plot .arc (K.deflate f) :=
  (hf.ball.deflate (K.handles_ball _)).normed

theorem smul_deflate (ht : K.Bd 0 t) :
    K.Negl (t • K.deflate f t - (f t - f 0)) :=
  hf.ball.smul_deflate (K.handles_ball _) ht

omit hf in
theorem eq_deflate (hg : K.Plot .arc g)
    (h : ∀ s : ℋ ℝ, K.Bd 0 s → K.Negl (s • g s - (f s - f 0)))
    (ht : K.Bd 0 t) : K.Negl (g t - K.deflate f t) :=
  PowerBall.Plot.eq_deflate (K.handles_ball _) hg.ball h ht

theorem deflate_zero : K.Negl (K.deflate f 0 - K.pcoeff .arc f 1) :=
  hf.ball.deflate_zero (K.handles_ball _)

end Plot

namespace Plot

/-- Leibniz via the Taylor remainder criterion on a bilinear expansion. -/
theorem pcoeff_one_bilinear_map {g : ℋ (ℝ → F)} (hf : K.Plot .arc f) (hg : K.Plot .arc g)
    (L : ℋ (E →ₗ[ℝ] F →ₗ[ℝ] G)) {c : ℝ}
    (hL : ∀ {a b : ℝ} {x : ℋ E} {y : ℋ F},
      K.Bd a x → K.Bd b y → K.Bd (c + a + b) (L x y)) :
    K.Negl (K.pcoeff .arc (fun t => L (f t) (g t)) 1 -
      (L (K.pcoeff .arc f 1) (g 0) + L (f 0) (K.pcoeff .arc g 1))) := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨b, hb⟩ := hg.bound
  apply (hf.bilinear_map hg L (fun _ _ hx hy => hL hx hy)).pcoeff_one_of_linear 0 (c + a + b)
  intro r hr
  let t : ℋ ℝ := K.val ^ r
  have ht : K.Bd r t := (K.pow_mag r).bd
  have hd : K.PlotDom .arc t := ht.mono hr
  have hdiff : K.Bd r (t - 0) := by simpa
  have h₁ := hL (hf.linear ha ht hr) (hb 0 .zero)
  have h₂ := hL (ha 0 .zero) (hg.linear hb ht hr)
  have h₃ := hL (hf.lip ha hd .zero hdiff) (hg.lip hb hd .zero hdiff)
  apply (((h₁.mono (show _ ≤ c + a + b + 2 * r by linarith only)).add
    (h₂.mono (by linarith only))).add (h₃.mono (by linarith only))).congr
  evt []
  simp only [t, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_add]
  abel

/-- First-coefficient Leibniz rule. -/
theorem pcoeff_one_bilinear {g : ℋ (ℝ → F)} (hf : K.Plot .arc f) (hg : K.Plot .arc g)
    {L : ℋ (E →L[ℝ] F →L[ℝ] G)} (hL : K.Modt L) :
    K.Negl (K.pcoeff .arc (fun t => L (f t) (g t)) 1 -
      (L (K.pcoeff .arc f 1) (g 0) + L (f 0) (K.pcoeff .arc g 1))) := by
  obtain ⟨_, h⟩ := hL
  exact hf.pcoeff_one_bilinear_map hg L.toLinearMap₁₂ fun hx hy => (h.clm_apply hx).clm_apply hy

variable {R : ℋ (Type*)} [∀ [Cur], NormedRing R] [∀ [Cur], NormedAlgebra ℝ R]

theorem pcoeff_one_mul {f g : ℋ (ℝ → R)} (hf : K.Plot .arc f) (hg : K.Plot .arc g) :
    K.Negl (K.pcoeff .arc (fun t => f t * g t) 1 -
      (K.pcoeff .arc f 1 * g 0 + f 0 * K.pcoeff .arc g 1)) := by
  exact hf.pcoeff_one_bilinear_map hg (LinearMap.mul ℝ R) (c := 0) fun hx hy =>
    (hx.mul hy).mono (by rw [zero_add])

theorem pcoeff_one_smul [∀ [Cur], Module R E] [∀ [Cur], IsBoundedSMul R E]
    [∀ [Cur], IsScalarTower ℝ R E]
    {f : ℋ (ℝ → R)} (hf : K.Plot .arc f) (hg : K.Plot .arc g) :
    K.Negl (K.pcoeff .arc (fun t => f t • g t) 1 -
      (K.pcoeff .arc f 1 • g 0 + f 0 • K.pcoeff .arc g 1)) := by
  exact hf.pcoeff_one_bilinear_map hg (Algebra.lsmul ℝ ℝ E).toLinearMap (c := 0)
    fun hx hy => (hx.smul hy).mono (by rw [zero_add])

end Plot
end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
