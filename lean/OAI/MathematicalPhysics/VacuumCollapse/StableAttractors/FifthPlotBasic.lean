module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotNodes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum

/-!
# Plot interpolation, uniqueness, coefficients and basic operations

We work first with abstract power balls.

* `lip`, `bd_of_infinite`: use approximants + fixed-degree interpolation.
* `series`: `K.pcoeff` gives the coefficients of the convergent (in powers) expansion,
  provided the ball handles extraction (as on seminormed spaces).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

open scoped Est

namespace PowerBall

variable {K : Scale} {A : ℋ (Type*)} [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]
variable {B : PowerBall K A} {m : PlotKind} {n : ℕ} {a b : ℝ} {s t : ℋ ℝ} {j : ℤ}
variable {f g : ℋ (ℝ → A)} {c : ℋ (ℤ → A)}

/-- Polynomial approximation to given error through given degree. -/
@[expose] def Approx (B : PowerBall K A) (m : PlotKind) (b : ℝ) (n : ℕ) (f : ℋ (ℝ → A)) : Prop :=
  ∃ c : ℋ (ℤ → A), ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t - m.part n c t)

theorem approx_of_finset {S : Finset ℤ} (hS : S ⊆ m.range n)
    (hc : ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t - ∑ j ∈ S, m.mono j t • c j)) :
    B.Approx m b n f := by
  refine ⟨fun j => if j ∈ S then c j else 0, fun t ht => (hc t ht).congr ?_⟩
  evt []
  rw [PlotKind.part]
  congr 1
  symm
  calc
    _ = ∑ j ∈ S, m.mono j t • (if j ∈ S then c j else 0) :=
        (Finset.sum_subset hS (fun j _ hj => by simp [hj])).symm
    _ = _ := Finset.sum_congr rfl (fun j hj => by rw [ite_eq_left hj])

theorem plot_iff : B.Plot m f ↔
    (∃ b : ℝ, ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t)) ∧
    ∀ b : ℝ, ∃ n, B.Approx m b n f := by
  constructor
  · intro h
    refine ⟨h.bound, fun b => ?_⟩
    obtain ⟨S, hS, c, hc⟩ := h.approx b
    exact ⟨S.sup Int.natAbs, approx_of_finset (fun j hj => PlotKind.mem_range.mpr
      ⟨hS j hj, Finset.le_sup hj⟩) hc⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun b => ?_⟩
    obtain ⟨n, c, hc⟩ := h b
    exact ⟨_, fun j hj => (PlotKind.mem_range.mp hj).1, c, hc⟩

theorem part_bd (hc : ∀ j ∈ m.range n, B.Bd b (c j)) (ht : K.PlotDom m t) :
    B.Bd b (m.part n c t) := by
  exact Bd.sum _ fun j hj => (hc j hj).smul_zero (ht.mono (PlotKind.mem_range.mp hj).1)

/-- Fixed finite dual on an infinite set of parameters, in a given standard degree. -/
theorem interpolation_dual (n : ℕ) {S : Set ℝ} (hS : S.Infinite)
    (hD : ∀ t ∈ S, K.PlotDom m t) :
    ∃ (N : ℕ) (z : Fin N → ℝ) (w : ℤ → Fin N → ℝ), (∀ i, z i ∈ S) ∧
      ∀ k ∈ m.range n, ∀ j : ℤ, ∑ i, w j i * m.mono k (z i) = if k = j then 1 else 0 := by
  let N := (m.range n).card
  let z (i : Fin N) : ℝ := (hS.natEmbedding S i).val
  have hz (i : Fin N) : z i ∈ S := (hS.natEmbedding S i).property
  have hz' : Function.Injective z := fun _ _ h => Fin.ext
    ((hS.natEmbedding S).injective (Subtype.ext h))
  obtain ⟨w, hw⟩ := PlotKind.interpolation (m := m) (n := n) z hz' (by
    rintro rfl i
    exact (hD _ (hz i)).pos.exists.choose_spec) (Fintype.card_fin _)
  exact ⟨N, z, w, hz, hw⟩

theorem sum_dual_part {N : ℕ} {z : Fin N → ℝ} {w : ℤ → Fin N → ℝ}
    (hw : ∀ k ∈ m.range n, ∀ j : ℤ, ∑ i, w j i * m.mono k (z i) = if k = j then 1 else 0)
    {U : Type*} [AddCommGroup U] [Module ℝ U] (c : ℤ → U) (hj : j ∈ m.range n) :
    ∑ i, w j i • m.part n c (z i) = c j := by
  simp only [PlotKind.part, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem j hj]
  · rw [← Finset.sum_smul, hw j hj, ite_eq_left rfl, one_smul]
  · intro k hk h
    rw [← Finset.sum_smul, hw k hk, ite_eq_right h, zero_smul]

theorem coeff_bd_of_infinite {S : Set ℝ} (hS : S.Infinite)
    (hD : ∀ t ∈ S, K.PlotDom m t)
    (hc : ∀ t ∈ S, B.Bd b (m.part n c t)) :
    ∀ j ∈ m.range n, B.Bd b (c j) := by
  obtain ⟨N, z, w, hz, hw⟩ := interpolation_dual n hS hD
  intro j hj
  exact (Bd.sum Finset.univ fun i _ => (hc _ (hz i)).const_smul (w j i)).congr
    (by evt []; exact sum_dual_part hw c hj)

theorem coeff_bd (hc : ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (m.part n c t)) :
    ∀ j ∈ m.range n, B.Bd b (c j) := by
  let S := Set.Icc (0.8 : ℝ) 1.2
  have hD : ∀ x ∈ S, K.PlotDom m x :=
    fun x hx => .of_mem (by evt []; exact hx)
  exact coeff_bd_of_infinite Scale.plot_interval_infinite hD (fun t ht => hc t (hD _ ht))

namespace Approx

theorem mono (hf : B.Approx m b n f) {a : ℝ} (h : b ≤ a) : B.Approx m a n f := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun t ht => (hc t ht).mono h⟩

theorem pad (hf : B.Approx m b n f) {n' : ℕ} (h : n ≤ n') : B.Approx m b n' f := by
  obtain ⟨c, hc⟩ := hf
  exact approx_of_finset (m.range_mono h) hc

theorem congr (hf : B.Approx m b n f)
    (he : ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t - g t)) : B.Approx m b n g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun t ht => ((hc t ht).sub (he t ht)).congr (by evt []; abel)⟩

theorem add (hf : B.Approx m b n f) (hg : B.Approx m b n g) :
    B.Approx m b n (fun t => f t + g t) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun j => c j + d j, fun t ht => ((hc t ht).add (hd t ht)).congr ?_⟩
  evt []
  simp only [PlotKind.part, smul_add, Finset.sum_add_distrib]
  abel

theorem neg (hf : B.Approx m b n f) : B.Approx m b n (fun t => -f t) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun j => -c j, fun t ht => (hc t ht).neg.congr ?_⟩
  evt []
  simp only [PlotKind.part, smul_neg, Finset.sum_neg_distrib]
  abel

end Approx

theorem pcoeff_approx (hB : B.HandlesPCoeff) {s : Finset ℤ} (hs : ∀ j ∈ s, m.adm j)
    (hc : ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t - ∑ j ∈ s, m.mono j t • c j))
    (j : ℤ) : B.Bd b (K.pcoeff m f j - if j ∈ s then c j else 0) := by
  apply (hB m b (fun t => f t - ∑ j ∈ s, m.mono j t • c j) hc j).congr
  evt [K.pcoeff_polynomial' hs c] with h
  rw [Scale.pcoeff_sub, h j]

namespace Approx

theorem pcoeff (hf : B.Approx m b n f) (hB : B.HandlesPCoeff) (ht : K.PlotDom m t) :
    B.Bd b (f t - m.part n (K.pcoeff m f) t) := by
  obtain ⟨c, hc⟩ := hf
  have he : ∀ j ∈ m.range n, B.Bd b (K.pcoeff m f j - c j) := by
    intro j hj
    simpa only [ite_eq_left hj] using pcoeff_approx hB (fun _ h => (PlotKind.mem_range.mp h).1) hc j
  apply ((hc t ht).sub (part_bd he ht)).congr
  evt []
  simp only [PlotKind.part, smul_sub, Finset.sum_sub_distrib]
  abel

theorem tail (hf : B.Approx m b n f) (hB : B.HandlesPCoeff) (hj : j ∉ m.range n) :
    B.Bd b (K.pcoeff m f j) := by
  obtain ⟨c, hc⟩ := hf
  simpa only [ite_eq_right hj, sub_zero] using
    pcoeff_approx hB (fun _ h => (PlotKind.mem_range.mp h).1) hc j

end Approx

namespace Plot

theorem exists_approx (hf : B.Plot m f) (b : ℝ) : ∃ n, B.Approx m b n f := by
  exact (plot_iff.mp hf).2 b

theorem approx_bd (hf : B.Plot m f) (hb : ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t))
    (a : ℝ) :
    ∃ (n : ℕ) (c : ℋ (ℤ → A)), (∀ j ∈ m.range n, B.Bd b (c j)) ∧
      ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd a (f t - m.part n c t) := by
  obtain ⟨n, c, hc⟩ := hf.exists_approx (min a b)
  refine ⟨n, c, coeff_bd ?_, fun t ht => (hc t ht).mono (min_le_left ..)⟩
  intro t ht
  simpa using (hb t ht).sub ((hc t ht).mono (min_le_right ..))

theorem series (hf : B.Plot m f) (hB : B.HandlesPCoeff) (a : ℝ) :
    ∃ N, ∀ n ≥ N, ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd a (f t - m.part n (K.pcoeff m f) t) := by
  obtain ⟨N, h⟩ := hf.exists_approx a
  exact ⟨N, fun n hn _ => (h.pad hn).pcoeff hB⟩

theorem bd_of_pcoeff (hf : B.Plot m f) (hB : B.HandlesPCoeff)
    (h : ∀ j, B.Bd b (K.pcoeff m f j)) (ht : K.PlotDom m t) : B.Bd b (f t) := by
  obtain ⟨n, hn⟩ := hf.series hB b
  simpa using (hn n le_rfl t ht).add (part_bd (n := n) (fun j _ => h j) ht)

/-- A bound on an infinite set extends everywhere. -/
theorem bd_of_infinite (hf : B.Plot m f) {S : Set ℝ} (hS : S.Infinite)
    (hD : ∀ t ∈ S, K.PlotDom m t) (h : ∀ t ∈ S, B.Bd b (f t))
    (ht : K.PlotDom m t) : B.Bd b (f t) := by
  obtain ⟨n, c, hc⟩ := hf.exists_approx b
  have he : ∀ j ∈ m.range n, B.Bd b (c j) := by
    apply coeff_bd_of_infinite hS hD
    intro t ht
    simpa using (h t ht).sub (hc t (hD t ht))
  simpa using (hc t ht).add (part_bd he ht)

theorem lip (hf : B.Plot m f) (hb : ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t))
    (hs : K.PlotDom m s) (ht : K.PlotDom m t) (h : K.Bd a (s - t)) :
    B.Bd (b + a) (f s - f t) := by
  obtain ⟨n, c, hc, e⟩ := hf.approx_bd hb (b + a)
  have hdiff : B.Bd (b + a) (m.part n c s - m.part n c t) := by
    simp only [PlotKind.part, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [add_comm]
    exact Bd.sum _ fun j hj => (hc j hj).smul
      (hs.mono_lip ht (PlotKind.mem_range.mp hj).1 h)
  exact (((e s hs).sub (e t ht)).add hdiff).congr (by evt []; abel)

theorem modt (hf : B.Plot m f) (ht : K.PlotDom m t) : B.Modt (f t) := by
  obtain ⟨b, h⟩ := hf.bound
  exact ⟨b, h t ht⟩

theorem of_approx (h : ∀ b : ℝ, ∃ g : ℋ (ℝ → A), B.Plot m g ∧
    ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd b (f t - g t)) : B.Plot m f := by
  rw [plot_iff]
  constructor
  · obtain ⟨g, hg, e⟩ := h 0
    obtain ⟨b, hb⟩ := hg.bound
    exact ⟨max 0 b, fun t ht => by simpa using (e t ht).add_max (hb t ht)⟩
  · intro b
    obtain ⟨g, hg, e⟩ := h b
    obtain ⟨n, hg⟩ := hg.exists_approx b
    exact ⟨n, hg.congr fun t ht => by simpa using (e t ht).neg⟩

theorem congr_negl (hf : B.Plot m f)
    (he : ∀ t : ℋ ℝ, K.PlotDom m t → B.Negl (f t - g t)) : B.Plot m g := by
  exact of_approx fun b => ⟨f, hf, fun t ht => by simpa using ((he t ht) b).neg⟩

theorem congr (hf : B.Plot m f)
    (he : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (f t = g t)) : B.Plot m g := by
  exact hf.congr_negl fun t ht => Negl.zero.congr (by evt [he t ht] with h; rw [h, sub_self])

theorem mono (hj : m.adm j) {x : ℋ A} (hx : B.Modt x) :
    B.Plot m (fun t => m.mono j t • x) := by
  obtain ⟨b, hb⟩ := hx
  refine ⟨⟨b, fun _ ht => hb.smul_zero (ht.mono hj)⟩, fun a => ⟨{j}, by simpa, fun _ => x, ?_⟩⟩
  intros
  simp only [Finset.sum_singleton, sub_self]
  exact Bd.zero

theorem const {x : ℋ A} (hx : B.Modt x) : B.Plot m (fun _ => x) := by
  simpa only [PlotKind.mono_zero, one_smul] using mono m.adm_zero hx

@[est 1] theorem const_bd {x : ℋ A} (hx : B.Bd b x) : B.Plot m (fun _ => x) :=
  const hx.modt

@[est] theorem zero : B.Plot m (fun _ => (0 : A)) := by
  exact const Modt.zero

@[est] theorem neg (hf : B.Plot m f) : B.Plot m (fun t => -f t) := by
  obtain ⟨b, hb⟩ := hf.bound
  refine plot_iff.mpr ⟨⟨b, fun t ht => (hb t ht).neg⟩, fun a => ?_⟩
  obtain ⟨n, h⟩ := hf.exists_approx a
  exact ⟨n, h.neg⟩

@[est] theorem add (hf : B.Plot m f) (hg : B.Plot m g) : B.Plot m (fun t => f t + g t) := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨b, hb⟩ := hg.bound
  refine plot_iff.mpr ⟨⟨max a b, fun t ht => (ha t ht).add_max (hb t ht)⟩, fun e => ?_⟩
  obtain ⟨n, h⟩ := hf.exists_approx e
  obtain ⟨n', h'⟩ := hg.exists_approx e
  exact ⟨max n n', (h.pad (le_max_left ..)).add (h'.pad (le_max_right ..))⟩

@[est] theorem sub (hf : B.Plot m f) (hg : B.Plot m g) : B.Plot m (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[est] theorem sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → ℝ → A)}
    (h : ∀ i ∈ s, B.Plot m (f i)) : B.Plot m (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (m := m) (B := B))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem part (hc : ∀ j ∈ m.range n, B.Modt (c j)) : B.Plot m (m.part n c) := by
  exact sum (f := fun j t => m.mono j t • c j) _ fun j hj =>
    mono (PlotKind.mem_range.mp hj).1 (hc j hj)

end Plot

end PowerBall

namespace Scale

variable {K : Scale} {m : PlotKind} {n : ℕ} {a b : ℝ} {s t : ℋ ℝ} {j : ℤ}
variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
variable {f g : ℋ (ℝ → E)} {c : ℋ (ℤ → E)}

theorem pcoeff_bd (hf : ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd b (f t)) (j : ℋ ℤ) :
    K.Bd b (K.pcoeff m f j) := by
  apply Bd.hsum_zero K.plotNodes_card
  intro t ht
  simpa only [zero_add] using (K.plotWeight_bd m j t).smul (hf t (plotNodes_dom ht))

theorem handles_ball (K : Scale) (E : ℋ (Type*))
    [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E] :
    (K.ball E).HandlesPCoeff := by
  exact fun _ _ _ h j => pcoeff_bd h j

theorem pcoeff_sub_bd (hf : ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd b (f t - g t)) (j : ℋ ℤ) :
    K.Bd b (K.pcoeff m f j - K.pcoeff m g j) := by
  simp only [← pcoeff_sub]
  exact pcoeff_bd (f := fun t => f t - g t) hf _

theorem pcoeff_approx {s : Finset ℤ} (hs : ∀ j ∈ s, m.adm j)
    (hc : ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd b (f t - ∑ j ∈ s, m.mono j t • c j))
    (j : ℤ) : K.Bd b (K.pcoeff m f j - if j ∈ s then c j else 0) :=
  PowerBall.pcoeff_approx (K.handles_ball E) hs hc j

namespace Plot

theorem series (hf : K.Plot m f) (a : ℝ) :
    ∃ N, ∀ n ≥ N, ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd a (f t - m.part n (K.pcoeff m f) t) :=
  hf.ball.series (K.handles_ball _) a

theorem bd_of_pcoeff (hf : K.Plot m f)
    (h : ∀ j, K.Bd b (K.pcoeff m f j)) (ht : K.PlotDom m t) : K.Bd b (f t) :=
  hf.ball.bd_of_pcoeff (K.handles_ball _) h ht

/-- A bound on an infinite set extends everywhere. -/
theorem bd_of_infinite (hf : K.Plot m f) {S : Set ℝ} (hS : S.Infinite)
    (hD : ∀ t ∈ S, K.PlotDom m t) (h : ∀ t ∈ S, K.Bd b (f t))
    (ht : K.PlotDom m t) : K.Bd b (f t) :=
  hf.ball.bd_of_infinite hS hD h ht

theorem lip (hf : K.Plot m f) (hb : ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd b (f t))
    (hs : K.PlotDom m s) (ht : K.PlotDom m t) (h : K.Bd a (s - t)) :
    K.Bd (b + a) (f s - f t) :=
  hf.ball.lip hb hs ht h

theorem modt (hf : K.Plot m f) (ht : K.PlotDom m t) : K.Modt (f t) :=
  hf.ball.modt ht

theorem of_approx (h : ∀ b : ℝ, ∃ g : ℋ (ℝ → E), K.Plot m g ∧
    ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd b (f t - g t)) : K.Plot m f := by
  apply PowerBall.Plot.normed
  apply PowerBall.Plot.of_approx
  intro b
  obtain ⟨g, hg, h'⟩ := h b
  exact ⟨g, hg.ball, h'⟩

theorem congr_negl (hf : K.Plot m f)
    (he : ∀ t : ℋ ℝ, K.PlotDom m t → K.Negl (f t - g t)) : K.Plot m g :=
  (hf.ball.congr_negl he).normed

theorem congr (hf : K.Plot m f)
    (he : ∀ t : ℋ ℝ, K.PlotDom m t → Ev (f t = g t)) : K.Plot m g :=
  (hf.ball.congr he).normed

theorem mono (hj : m.adm j) {x : ℋ E} (hx : K.Modt x) :
    K.Plot m (fun t => m.mono j t • x) :=
  (PowerBall.Plot.mono (B := K.ball _) hj hx).normed

theorem const {x : ℋ E} (hx : K.Modt x) : K.Plot m (fun _ => x) :=
  (PowerBall.Plot.const (B := K.ball _) hx).normed

@[est 1] theorem const_bd {x : ℋ E} (hx : K.Bd b x) : K.Plot m (fun _ => x) :=
  const hx.modt

@[est] theorem zero : K.Plot m (fun _ => (0 : E)) :=
  PowerBall.Plot.zero.normed

@[est] theorem neg (hf : K.Plot m f) : K.Plot m (fun t => -f t) :=
  hf.ball.neg.normed

@[est] theorem add (hf : K.Plot m f) (hg : K.Plot m g) : K.Plot m (fun t => f t + g t) :=
  (hf.ball.add hg.ball).normed

@[est] theorem sub (hf : K.Plot m f) (hg : K.Plot m g) : K.Plot m (fun t => f t - g t) :=
  (hf.ball.sub hg.ball).normed

@[est] theorem sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → ℝ → E)}
    (h : ∀ i ∈ s, K.Plot m (f i)) : K.Plot m (fun t => ∑ i ∈ s, f i t) :=
  (PowerBall.Plot.sum s fun i hi => (h i hi).ball).normed

theorem part (hc : ∀ j ∈ m.range n, K.Modt (c j)) : K.Plot m (m.part n c) :=
  (PowerBall.Plot.part (B := K.ball _) hc).normed

end Plot

@[est] theorem plot_mono (K : Scale) (hj : m.adm j) : K.Plot m (fun t => m.mono j t) := by
  simpa using Plot.mono hj (K.const_bd (1 : ℝ)).modt

@[est] theorem plot_id (K : Scale) (m : PlotKind) : K.Plot m (fun t => t) := by
  cases m with
  | arc =>
    simpa [PlotKind.mono] using K.plot_mono (PlotKind.adm_natCast .arc 1)
  | laur =>
    refine (K.plot_mono (PlotKind.adm_natCast .laur 2)).congr fun t ht => ?_
    evt [ht.pos] with h
    rw [PlotKind.mono, zpow_natCast, Real.sq_sqrt h.le]

@[est low] theorem plot_const (K : Scale) (m : PlotKind) {U : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] (x : U) : K.Plot m (fun _ => x) := by
  exact Plot.const_bd (K.const_bd x)

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
