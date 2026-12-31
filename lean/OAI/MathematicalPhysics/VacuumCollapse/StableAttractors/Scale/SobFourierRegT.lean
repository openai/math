module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FirstHalfPacket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoostSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom

-- internal

/-!
# Regular families on the torus

Here regularity means periodicity, eventual smoothness to each fixed
finite order, and moderate derivatives (possibly different powers of K
at each order).

* Algebra via symbols at bigger scales.
* Fourier dictionary: identifying scalar regular fields with coefficient
  families moderate under all polynomial frequency weights (`modt_wt_fc`,
  `of_coeff`). This in particular covers reconstruction from coefficients
  after polynomially bounded multipliers. Negligibility also transfers both
  ways, and is stable under differentiation.
* For complex fields the significant spectrum predicts **sharp**
  derivative costs; see `sym_caps_iff` and `bd_pd_cap`. See also
  `Fourth.Rad.Spectrum` (torus spectral calculus, including slices).
* `BandT` specializes this picture to isotropic power annuli, including
  vector fields.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

namespace RegT
open scoped Dominance

open Torus

variable {K : Scale} {d : ℕ} {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f g : ℋ (X d → E)}

theorem contDiff (h : K.RegT f) (n : ℕ) : Ev (ContDiff ℝ n f) := /-impl-/
  Gauge.ev_global h.uc n le_top

theorem val (h : K.RegT f) (x : ℋ (X d)) : K.Modt (f x) := /-impl-/
  h.modt [] x

/-- Viewed at a bigger scale, every derivative is subpower: unit symbol! -/
lemma boost (hf : K.RegT f) {L : Scale} (hL : L.Bd 0 K.val) (x : ℋ (X d)) :
    L.g.Sym ⊤ f x (fun _ => 1) 1 := /-impl-/
  sym_bigger_iff.mpr ⟨hf.uc x, fun w => hf.modt w x⟩ L hL

lemma of_boost (hp : Ev (Per f))
    (h : ∀ L : Scale, L.Bd 0 K.val → ∀ x : ℋ (X d), L.g.Sym ⊤ f x (fun _ => 1) 1) :
    K.RegT f := /-impl-/ by
  have hm (x : ℋ (X d)) := sym_bigger_iff.mp fun L hL => h L hL x
  exact ⟨hp, fun x => (hm x).1, fun w x => (hm x).2 w⟩

/-- Uniform power bound through any fixed order. -/
theorem cBd (h : K.RegT f) (n : ℕ) : ∃ b : ℝ, Ev (CBd n f (K.val ^ b)) := /-impl-/ by
  let W := {w : List (Fin d) // w.length ≤ n}
  have : Finite W := List.finite_length_le _ _
  obtain ⟨b, hb⟩ := Modt.uniform (f := fun z : W × X d => pds z.1.1 f z.2) (Sat.const True)
    (fun z _ => let ⟨w, hw⟩ := Ev.exists_const (α := W) z.1
                (h.modt w.1 z.2).congr (by evt [hw]; rw [hw]))
  have H : Ev (∀ (w : W) x, ‖pds w.1 f x‖ ≤ K.val ^ b) :=
    Ev.forall_iff.mpr fun w => Ev.forall_iff.mpr fun x => hb (w, x) trivial
  refine ⟨b, ?_⟩
  evt [h.contDiff n, H] with hc H
  exact ⟨hc, fun w hw => H ⟨w, hw⟩⟩

theorem exists_bd_values (hf : K.RegT f) : ∃ b : ℝ, ∀ x : ℋ (X d), K.Bd b (f x) := /-impl-/ by
  obtain ⟨b, hb⟩ := hf.cBd 0
  exact ⟨b, fun x => Bd.of_le (by evt [hb]; exact hb.bound [] le_rfl x)⟩

lemma of_sym_caps (hp : Ev (Per f)) (a : Fin d → ℝ) (b : ℝ)
    (h : ∀ x : ℋ (X d), K.g.Sym ⊤ f x (fun i => K.val ^ a i) (K.val ^ b)) :
    K.RegT f := /-impl-/
  ⟨hp, fun x => (h x).uc, fun w x =>
    (h x).pds_modt (fun _ => by dominance only) (by dominance only) w le_top⟩

theorem of_sym (hp : Ev (Per f)) (a b : ℝ)
    (h : ∀ x : ℋ (X d), K.g.Sym ⊤ f x (fun _ => K.val ^ b) (K.val ^ a)) :
    K.RegT f := /-impl-/
  of_sym_caps hp (fun _ => b) a h

/-! ## Algebra -/

theorem congr (hf : K.RegT f) (he : Ev (f = g)) : K.RegT g := /-impl-/ by
  refine of_boost (by evt [he, hf.per] with e h; rwa [← e]) (fun _ h x =>
    (hf.boost h x).congr (by evt [he]; rw [he]))

theorem const {z : ℋ E} (h : K.Modt z) : K.RegT (fun _ : X d => z) := /-impl-/
  of_boost (.all (per_const _)) fun _ hL _ => .const (Bd.zero_iff.mp (h.boost hL))

theorem zero : K.RegT (fun _ : X d => (0 : E)) := /-impl-/
  const (by dominance only)

theorem add (hf : K.RegT f) (hg : K.RegT g) : K.RegT (fun x => f x + g x) := /-impl-/
  of_boost (by evt [hf.per, hg.per] with f g; exact f.add g)
    fun _ h x => (hf.boost h x).add (hg.boost h x)

theorem neg (hf : K.RegT f) : K.RegT (fun x => -f x) := /-impl-/
  of_boost (hf.per.mono fun h => h.neg) fun _ h x => (hf.boost h x).neg

theorem sub (hf : K.RegT f) (hg : K.RegT g) : K.RegT (fun x => f x - g x) := /-impl-/ by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pd (hf : K.RegT f) (i : Fin d) : K.RegT (pd i f) := /-impl-/
  of_boost (hf.per.mono fun h => h.pd i) fun _ h x => by
    simpa using ((hf.boost h x).pd (l := ⊤) i le_top)

theorem pds (hf : K.RegT f) (v : List (Fin d)) : K.RegT (pds v f) := /-impl-/ by
  induction v with
  | nil => exact hf
  | cons i v ih => exact ih.pd i

theorem translate (hf : K.RegT f) (y : ℋ (X d)) : K.RegT (fun x => f (x+y)) := /-impl-/
  of_boost (hf.per.mono fun h => h.translate y) fun _ h x =>
    (hf.boost h (x+y)).translate

theorem clm_modt (hf : K.RegT f) {L : ℋ (E →L[ℝ] F)} (h : K.Modt L) :
    K.RegT (fun x => L (f x)) := /-impl-/
  of_boost (hf.per.mono fun hp x k => congrArg L (hp x k)) fun _ hL x => by
    simpa using (hf.boost hL x).map (Bd.zero_iff.mp (h.boost hL))

theorem clm (hf : K.RegT f) (L : E →L[ℝ] F) : K.RegT (fun x => L (f x)) := /-impl-/
  hf.clm_modt (by dominance only)

theorem bilin_modt (hf : K.RegT f) {g : ℋ (X d → F)} (hg : K.RegT g)
    {L : ℋ (E →L[ℝ] F →L[ℝ] H)} (h : K.Modt L) :
    K.RegT (fun x => L (f x) (g x)) := /-impl-/ by
  apply of_boost
  · evt [hf.per, hg.per] with f g
    intro x k; dsimp only; rw [f, g]
  intro M hM x
  simpa using ((hf.boost hM x).map (Bd.zero_iff.mp (h.boost hM))).eval (hg.boost hM x)

theorem bilin (hf : K.RegT f) {g : ℋ (X d → F)} (hg : K.RegT g)
    (L : E →L[ℝ] F →L[ℝ] H) :
    K.RegT (fun x => L (f x) (g x)) := /-impl-/
  hf.bilin_modt hg (by dominance only)

/-- Arbitrary varying finite sums, with moderate cardinality. For fixed
index type use also the next lemma (no nonemptiness required). -/
theorem finsetSum' {ι : ℋ Type*} [∀ [Cur], Nonempty ι]
    {t : ℋ (Finset ι)} {f : ℋ (ι → X d → E)}
    (ht : K.Modt (Nat.cast (R := ℝ) t.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → K.RegT (f i)) :
    K.RegT (fun x => ∑ i ∈ t, f i x) := /-impl-/ by
  apply of_boost
  · have hp : Ev (∀ i ∈ t, Per (f i)) :=
      Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).per
    evt [hp]
    exact fun x k => Finset.sum_congr rfl (fun i hi => hp i hi x k)
  intro M hM x
  conv => arg 3; ext; ext; rw [sum_enumFin]
  apply Gauge.Sym.hsum_one
  · simpa using Bd.zero_iff.mp (ht.boost hM)
  · exact fun n hn => (h _ (hn.mono enumFin_mem)).boost hM x

theorem finsetSum {ι : Type*} {t : ℋ (Finset ι)} {f : ℋ (ι → X d → E)}
    (ht : K.Modt (Nat.cast (R := ℝ) t.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → K.RegT (f i)) :
    K.RegT (fun x => ∑ i ∈ t, f i x) := /-impl-/ by
  cases isEmpty_or_nonempty ι
  · exact zero.congr (by evt []; funext x; exact (Finset.sum_eq_zero (fun i => isEmptyElim i)).symm)
  · exact finsetSum' ht h

theorem pi_iff {ι : Type} [Fintype ι] {f : ℋ (X d → ι → E)} :
    K.RegT f ↔ ∀ i : ι, K.RegT (fun x => f x i) := /-impl-/ by
  refine ⟨fun hf i => hf.clm (ContinuousLinearMap.proj i), fun h => ?_⟩
  apply of_boost
  · have hp : Ev (∀ i, Per fun x => f x i) := Ev.forall_finite.mpr fun i => (h i).per
    evt [hp]; exact fun x k => funext fun i => hp i x k
  exact fun _ hM x => .pi fun i => (h i).boost hM x

theorem of_scalar [FiniteDimensional ℝ E]
    (h : ∀ L : E →L[ℝ] ℂ, K.RegT (fun x => L (f x))) : K.RegT f := /-impl-/ by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have H : K.RegT (fun x => e (f x)) :=
    pi_iff.mpr fun i =>
      (h (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))).clm
        Complex.reCLM
  exact (H.clm e.symm).congr (by evt []; funext x; exact e.symm_apply_apply _)

theorem bd_scalar_iff [FiniteDimensional ℝ E] {x : ℋ E} {a : ℝ} :
    K.Bd a x ↔ ∀ L : E →L[ℝ] ℂ, K.Bd a (L x) := /-impl-/ by
  simp only [bd_iff_dom]
  let := Axes.ofBasis (Module.finBasis ℝ E)
  exact ⟨fun h => h.clm, fun h => .of_coord fun i =>
    (h (Complex.ofRealCLM.comp (Axes.coord i))).clm Complex.reCLM⟩

/-! ## Regularity and Fourier coefficients -/

section Scalar
variable {f : ℋ (X d → ℂ)} {u : ℋ (D d)}

-- begin internal

private lemma wt1 (k : ℋ (Z d)) : Ev (1 ≤ wt k) := by evt []; exact one_le_wt k
private lemma wt0 (k : ℋ (Z d)) : Ev (0 < wt k) := by evt []; positivity

-- end internal

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.bd_wt_iff {k : ℋ (Z d)} {a : ℝ} :
    K.Bd a (wt k) ↔ 0 ≤ a ∧ K.Bd a (lat k) := /-impl-/ by
  change K.Bd a (br (lat k)) ↔ _
  rw [bd_iff_dom, Gauge.dom_br_iff, ← bd_iff_dom, ← bd_iff_dom]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h => by dominance only [h], fun ha => (K.const_bd _).mono ha⟩

theorem modt_wt_fc (h : K.RegT f) (s : ℝ) (k : ℋ (Z d)) :
    K.Modt (wt k ^ s * ‖fc f k‖) := /-impl-/ by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  obtain ⟨C, _, hb⟩ := norm_fc_le_cBd d n
  obtain ⟨a, ha⟩ := h.cBd n
  have H : Ev (‖fc f k‖ ≤ C * K.val ^ a * wt k ^ (-(n : ℝ))) := by
    evt [h.per, ha] with hp ha
    exact hb hp ha k
  dominance only [hn, H, wt0 k, wt1 k]

theorem modt_fc (h : K.RegT f) (k : ℋ (Z d)) : K.Modt (fc f k) := /-impl-/ by
  have := h.modt_wt_fc 0 k
  simp only [Real.rpow_zero, one_mul] at this
  dominance only [this]

/-- Negligibility at a frequency is preserved by polynomial weights,
even for a frequency larger than any power. -/
theorem negl_wt_fc (h : K.RegT f) (s : ℝ) {k : ℋ (Z d)}
    (hn : K.Negl (fc f k)) : K.Negl (wt k ^ s * ‖fc f k‖) := /-impl-/ by
  dominance only [hn, h.modt_wt_fc (2*s) k, wt0 k]

theorem modt_of_fc (h : K.RegT f) {k : ℋ (Z d)} (hn : ¬ K.Negl (fc f k)) :
    K.Modt (wt k) := /-impl-/ by
  dominance only [hn, h.modt_wt_fc 1 k, wt0 k]

-- begin internal

/-- Spend `d+1` powers of decay to sum. -/
private lemma sumDecay {A : Type} [SeminormedAddCommGroup A] {v : ℋ (Z d → A)} {R : ℋ ℝ}
    (h : ∀ k : ℋ (Z d), K.g.Dom (wt k ^ ((d : ℝ)+1) * ‖v k‖) R) :
    K.g.SumDom v R := by
  have ht : K.g.SumDom (fun k => wt k ^ (-((d : ℝ)+1))) 1 :=
    ⟨Ev.const_iff.mpr ((summable_wt (by linarith only)).norm), by dominance only⟩
  simpa using ht.scale R (g := v) (fun k => by dominance only [h k, wt0 k])

private lemma wtSum {s : ℝ} {R : ℋ ℝ}
    (h : ∀ k : ℋ (Z d), K.g.Dom (wt k ^ (s+((d : ℝ)+1)) * ‖u k‖) R) :
    K.g.SumDom (fun k => wt k ^ s * ‖u k‖) R := by
  apply sumDecay; intro k; dominance only [h k, wt0 k]

private lemma wtBound
    (h : ∀ (s : ℝ) (k : ℋ (Z d)), K.Modt (wt k ^ s * ‖u k‖)) (s : ℝ) :
    ∃ a : ℝ, ∀ k : ℋ (Z d), K.Bd a (wt k ^ s * ‖u k‖) := by
  obtain ⟨a, ha⟩ := Modt.uniform (f := fun k => wt k ^ s * ‖u k‖)
    (Sat.ev (fun _ => True)) (fun k _ => h s k)
  exact ⟨a, fun k => Bd.of_le (ha k (by simp))⟩

private lemma symSyn {n : ℕ} {R : ℋ ℝ}
    (h : ∀ k : ℋ (Z d), K.g.Dom (wt k ^ ((n : ℝ)+(d+1)) * ‖u k‖) R)
    (x : ℋ (X d)) :
    K.g.Sym n (syn u) x (fun _ => 1) R := by
  have hm := wtSum h
  simp only [Real.rpow_natCast] at hm
  refine .of_one_cost (.of_ev ?_) (fun w hw _ => hm.bound.mono_left ?_)
  · evt [hm.root] with hb; exact (cBd_syn hb).cAt _
  · evt [hm.root] with hb
    exact ((cBd_syn hb).bound w (by exact_mod_cast hw) x).trans (le_abs_self _)

-- end internal

theorem sumDom_fc (hf : K.RegT f) (s : ℝ) :
    ∃ a : ℝ, K.g.SumDom (fun k => wt k ^ s * ‖fc f k‖) (K.val ^ a) := /-impl-/ by
  obtain ⟨a, ha⟩ := wtBound hf.modt_wt_fc (s+(d+1))
  exact ⟨a, wtSum fun k => (ha k).dom⟩

theorem negl_sumDom_fc (hf : K.RegT f) (hn : ∀ k : ℋ (Z d), K.Negl (fc f k))
    (s a : ℝ) :
    K.g.SumDom (fun k => wt k ^ s * ‖fc f k‖) (K.val ^ a) := /-impl-/
  wtSum fun k => (hf.negl_wt_fc _ (hn k) a).dom

theorem syn_fc (h : K.RegT f) : Ev (Summable (fc f) ∧ syn (fc f) = f) := /-impl-/
  ev_syn_fc h.per h.uc

theorem of_coeff (hu : ∀ (s : ℝ) (k : ℋ (Z d)), K.Modt (wt k ^ s * ‖u k‖)) :
    K.RegT (syn u) ∧ Ev (Summable u ∧ fc (syn u) = u) := /-impl-/ by
  constructor
  · refine of_boost (.all (per_syn _)) fun _ h x => .of_fin fun n _ =>
      symSyn (fun k => Bd.zero_iff.mp ((hu _ k).boost h)) x
  · obtain ⟨_, ha⟩ := wtBound hu (d+1)
    evt [(sumDecay fun k => (ha k).dom).summable] with hs
    exact ⟨hs, fc_syn hs⟩

/-- Multipliers of polynomial growth in frequency and K. -/
theorem multiplier (hf : K.RegT f) (m : ℋ (D d)) (s : ℝ)
    (hm : ∀ k : ℋ (Z d), K.Modt (‖m k‖ / wt k ^ s)) :
    K.RegT (syn (m * fc f)) ∧
      Ev (Summable (m * fc f) ∧ fc (syn (m * fc f)) = m * fc f) := /-impl-/ by
  apply of_coeff
  intro t k
  simp only [Pi.mul_apply]
  dominance only [hm k, hf.modt_wt_fc (s+t) k, wt0 k]

/-! ## Estimates and negligibility -/

theorem bd_fc_of_values {a : ℝ} (h : ∀ x : ℋ (X d), K.Bd a (f x))
    (k : ℋ (Z d)) : K.Bd a (fc f k) := /-impl-/
  bd_iff_dom.mpr (dom_fc (fun x => (h x).dom) k)

/-- Dot-notation version for regular inputs (the regularity isn't needed). -/
theorem bd_fc {a : ℝ} (_hf : K.RegT f) (h : ∀ x : ℋ (X d), K.Bd a (f x))
    (k : ℋ (Z d)) : K.Bd a (fc f k) := /-impl-/
  bd_fc_of_values h k

theorem dom_pds_of_fc {R : ℋ ℝ} (hf : K.RegT f) (w : List (Fin d))
    (h : ∀ k : ℋ (Z d), K.g.Dom (wt k ^ ((w.length : ℝ)+(d+1)) * ‖fc f k‖) R)
    (x : ℋ (X d)) : K.g.Dom (StableAttractors.pds w f x) R := /-impl-/
  ((symSyn h x).bound_one _ le_rfl).congr (by evt [hf.syn_fc] with he; rw [he.2])

theorem bd_pds_of_fc {a : ℝ} (hf : K.RegT f) (w : List (Fin d))
    (h : ∀ k : ℋ (Z d), K.Bd a (wt k ^ ((w.length : ℝ)+(d+1)) * ‖fc f k‖))
    (x : ℋ (X d)) : K.Bd a (StableAttractors.pds w f x) := /-impl-/
  bd_iff_dom.mpr (hf.dom_pds_of_fc w (fun k => (h k).dom) x)

theorem negl_iff_fc (hf : K.RegT f) :
    (∀ x : ℋ (X d), K.Negl (f x)) ↔ (∀ k : ℋ (Z d), K.Negl (fc f k)) := /-impl-/ by
  constructor
  · exact fun h k a => hf.bd_fc (fun x => h x a) k
  · exact fun h x a => hf.bd_pds_of_fc [] (fun k => hf.negl_wt_fc _ (h k) a) x

/-- Affine maps pulling back characters to characters (up to phase)
give a pullback on regular fields. -/
lemma affine {e : ℕ} (hf : K.RegT f) (b : ℋ (X d))
    (L : X e →L[ℝ] X d) (freq : Z d → Z e)
    (hw : ∀ k y, wave (lat k) (L y) = wave (lat (freq k)) y) :
    K.RegT (fun y => f (b + L y)) := /-impl-/ by
  apply of_boost
  · evt [hf.syn_fc] with h
    rw [← h.2]
    intro x k
    apply tsum_congr
    intro l
    rw [map_add, ← add_assoc, wave_add, hw l (step k), wave_step, mul_one]
  · intro M h y
    refine (hf.boost h (b + L y)).comp (f := fun y => b + L y) (x := y) ?_
    exact .add (.const b) (.of_linear L fun _ _ => .const _)

theorem int_fc (hf : K.RegT f) : Ev (Integrable f (μ d)) := /-impl-/ by
  evt [hf.contDiff 0] with h; exact integrable_μ h.continuous

lemma negl_fc_sum {ι : ℋ Type*} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {f : ℋ (ι → X d → ℂ)} {k : ℋ (Z d)}
    (hs : K.Modt (Nat.cast (R := ℝ) s.card))
    (hf : ∀ i : ℋ ι, Ev (i ∈ s) → K.RegT (f i))
    (hn : ∀ i : ℋ ι, Ev (i ∈ s) → K.Negl (fc (f i) k)) :
    K.Negl (fc (∑ i ∈ s, f i) k) := /-impl-/ by
  apply (Negl.dhsum (f := fun i => fc (f i) k) hs hn).congr
  have hi : Ev (∀ i ∈ s, Integrable (f i) (μ d)) :=
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (hf i hi).int_fc
  evt [hi]
  simpa only [← Finset.sum_apply] using congrFun (fc_sum _ hi).symm k

/-- A non-negligible product frequency comes from two non-negligible frequencies. -/
theorem product_frequency (hf : K.RegT f) {g : ℋ (X d → ℂ)} (hg : K.RegT g)
    {k : ℋ (Z d)} (h : ¬ K.Negl (fc (fun x => f x * g x) k)) :
    ∃ l : ℋ (Z d), ¬ K.Negl (fc f l) ∧ ¬ K.Negl (fc g (k-l)) := /-impl-/ by
  by_contra! hn
  apply h
  intro a
  have hs : K.g.SumDom (fun l => fc f l * fc g (k-l)) (K.val ^ a) := by
    apply sumDecay
    intro l
    by_cases hl : K.Negl (fc f l)
    · dominance only [hf.negl_wt_fc ((d : ℝ)+1) hl, hg.modt_fc (k-l)]
    · dominance only [hf.modt_wt_fc ((d : ℝ)+1) l, hn l hl]
  apply (bd_iff_dom.mpr hs.dom).congr
  evt [hf.int_fc, hg.syn_fc] with hi hs
  have H := fc_mul_syn hi hs.1
  rw [hs.2] at H
  exact congrFun H.symm k

variable {k : ℋ (Z d)}

lemma negl_fc_pds (hf : K.RegT f) (h : K.Negl (fc f k)) (w : List (Fin d)) :
    K.Negl (fc (StableAttractors.pds w f) k) := /-impl-/ by
  intro a
  apply (hf.negl_wt_fc w.length h a).mono_left
  evt [hf.per, hf.contDiff w.length] with hp hc
  rw [fc_pds hp w hc, Real.rpow_natCast]
  exact (norm_dps_le ..).trans (le_abs_self _)

variable {g : ℋ (X d → ℂ)} {m : ℋ (D d)}

/-- A significant frequency at the output of a polynomially bounded
Fourier multiplier requires significant input (and multiplier value). -/
lemma multiplier_freq (hf : K.RegT f) (he : Ev (fc g = m * fc f))
    (hm : ∃ s : ℝ, ∀ k : ℋ (Z d), K.Modt (‖m k‖ / wt k ^ s))
    (hn : ¬ K.Negl (fc g k)) :
    ¬ K.Negl (fc f k) ∧ ¬ K.Negl (m k) := /-impl-/ by
  obtain ⟨s, hm⟩ := hm
  have e : Ev (fc g k = m k * fc f k) := he.mono fun h => congrFun h k
  constructor
  · intro h
    dominance only [hf.negl_wt_fc s h, hm k, e, hn, wt0 k]
  · dominance only [hf.modt_fc k, e, hn]

lemma multiplier_id (hf : K.RegT f) (hg : K.RegT g) (he : Ev (fc g = m * fc f))
    (hm : ∃ s : ℝ, ∀ k : ℋ (Z d), K.Modt (‖m k‖ / wt k ^ s))
    (h : ∀ k : ℋ (Z d), ¬ K.Negl (fc f k) → K.Negl (m k - 1))
    (x : ℋ (X d)) : K.Negl (g x - f x) := /-impl-/ by
  refine (hg.sub hf).negl_iff_fc.mpr (fun k => ?_) x
  have e : Ev (fc (fun x => g x - f x) k = fc g k - fc f k) := by
    evt [hg.int_fc, hf.int_fc] with hg hf
    exact congrFun (fc_sub hg hf) k
  by_cases hn : K.Negl (fc f k)
  · have hz : K.Negl (fc g k) := of_not_not fun hs => (hf.multiplier_freq he hm hs).1 hn
    exact (hz.sub hn).congr (e.mono Eq.symm)
  apply ((h k hn).mul_modt (hf.modt_fc k)).congr
  evt [he, e]
  rw [e, he, Pi.mul_apply, sub_mul, one_mul]

end Scalar

theorem negl_iff [FiniteDimensional ℝ E] (hf : K.RegT f) :
    (∀ x : ℋ (X d), K.Negl (f x)) ↔
      (∀ (L : E →L[ℝ] ℂ) (k : ℋ (Z d)), K.Negl (fc (fun x => L (f x)) k)) := /-impl-/ by
  constructor
  · intro h L
    exact (hf.clm L).negl_iff_fc.mp fun x a => bd_scalar_iff.mp (h x a) L
  · intro h x a
    exact bd_scalar_iff.mpr fun L => (hf.clm L).negl_iff_fc.mpr (h L) x a

lemma negl_fc_clm_pds (hf : K.RegT f) (L : E →L[ℝ] ℂ) {k : ℋ (Z d)}
    (h : K.Negl (fc (L ∘ f) k)) (w : List (Fin d)) :
    K.Negl (fc (L ∘ StableAttractors.pds w f) k) := /-impl-/ by
  apply ((hf.clm L).negl_fc_pds h w).congr
  evt [hf.contDiff w.length] with hr
  rw [show StableAttractors.pds w (fun x => L (f x)) = L ∘ StableAttractors.pds w f from funext fun _ =>
    pds_clm L w hr.contDiffAt]

theorem negl_pds [FiniteDimensional ℝ E] (hf : K.RegT f)
    (h : ∀ x : ℋ (X d), K.Negl (f x)) (w : List (Fin d)) (x : ℋ (X d)) :
    K.Negl (StableAttractors.pds w f x) := /-impl-/
  (hf.pds w).negl_iff.mpr (fun L k => hf.negl_fc_clm_pds L (hf.negl_iff.mp h L k) w) x

/-! ## Spectra and derivative costs -/

variable {f : ℋ (X d → ℂ)} {k : ℋ (Z d)} {a b : ℝ}

-- begin internal

private lemma norm_freq (hf : K.RegT f) (w : List (Fin d)) (k : ℋ (Z d)) :
    Ev (‖fc (StableAttractors.pds w f) k‖ = ‖fc f k‖ * |(w.map (lat k)).prod|) := by
  evt [hf.per, hf.contDiff w.length] with hp hc
  rw [fc_pds hp w hc, dps_apply, ← pdsSymbol_lat, pdsSymbol_eq]
  simp [mul_comm]

-- end internal

/-- Successive derivatives in one direction can be used to test
that component of any significant frequency. -/
lemma bd_lat_of_replicate {i : Fin d} (hf : K.RegT f) (h : ¬ K.Negl (fc f k))
    (hb : ∀ (n : ℕ) (x : ℋ (X d)), K.Bd (b + n*a) (StableAttractors.pds (List.replicate n i) f x)) :
    K.Bd a (lat k i) := /-impl-/ by
  by_contra hk
  obtain ⟨r, hr, lo⟩ := not_bd_iff.mp hk
  obtain ⟨c, hc⟩ := not_negl_iff.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-c) / (r-a))
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at hn
  have he := norm_freq hf (List.replicate n i) k
  simp only [List.map_replicate, List.prod_replicate] at he
  dominance only [hn, hc, lo, he, bd_fc_of_values (hb n) k]

/-- Bernstein from spectral caps, allowing arbitrary non-negligible costs.

First a rough symbol bound: weight by `wt^(d+1)` for Fourier inversion.
On each significant coefficient differentiation costs at most the cap.
Other coefficients can be neglected to any power even after weighting.
On the original coefficients the weighted sup is moderate by regularity.
So one *fixed* power loss suffices for **all** derivative orders. Now
interpolate against the actual value bound to recover lossless costs. -/
lemma sym_costs (hf : K.RegT f) (hb : ∀ x : ℋ (X d), K.Bd b (f x))
    (c : ℋ (X d)) (hc : ∀ i, ¬ K.Negl (c i))
    (hs : ∀ k : ℋ (Z d), ¬ K.Negl (fc f k) → ∀ i, K.g.Dom (lat k i) (c i))
    (x : ℋ (X d)) :
    K.g.Sym ⊤ f x c (K.val ^ b) := /-impl-/ by
  obtain ⟨m, hm⟩ := wtBound hf.modt_wt_fc (d+1)
  refine Gauge.renew_box (fun i => by dominance only [hc i])
    ⟨m-b, fun y _ => ⟨hf.uc y, fun w _ _ => ?_⟩⟩ (fun y _ => (hb y).dom)
  apply (hf.pds w).dom_pds_of_fc []
  intro k
  simp only [List.length_nil, Nat.cast_zero, zero_add]
  by_cases hn : K.Negl (fc f k)
  · have hw (w : List (Fin d)) : ¬ K.Negl (w.map c).prod := by
      induction w with
      | nil => simp only [List.map_nil, List.prod_nil]; dominance only
      | cons i _ ih => simp only [List.map_cons, List.prod_cons]; dominance only [ih, hc i]
    dominance only [hw w, (hf.pds w).negl_wt_fc (d+1) (hf.negl_fc_pds hn w)]
  have hw : K.g.Dom (w.map (lat k)).prod (w.map c).prod := Gauge.Dom.list_prod w fun i _ => hs k hn i
  dominance only [hw, hm k, norm_freq hf w k]

lemma sym_caps (hf : K.RegT f) (hb : ∀ x : ℋ (X d), K.Bd b (f x))
    (a : Fin d → ℝ)
    (ha : ∀ k : ℋ (Z d), ¬ K.Negl (fc f k) → ∀ i, K.Bd (a i) (lat k i))
    (x : ℋ (X d)) :
    K.g.Sym ⊤ f x (fun i => K.val ^ a i) (K.val ^ b) := /-impl-/
  hf.sym_costs hb _ (fun _ => by dominance only) (fun k h i => (ha k h i).dom) x

/-- Only need a cap in the direction of differentiation: leave other
directions effectively uncapped by giving them super-polynomial cost. -/
lemma bd_pd_cap (hf : K.RegT f) (hb : ∀ x : ℋ (X d), K.Bd b (f x))
    {i : Fin d}
    (ha : ∀ k : ℋ (Z d), ¬ K.Negl (fc f k) → K.Bd a (lat k i))
    (x : ℋ (X d)) :
    K.Bd (b+a) (StableAttractors.pd i f x) := /-impl-/ by
  obtain ⟨L, hL, -⟩ := K.exists_bigger (fun _ => True) (Sat.const _) (fun _ _ => trivial)
  have huge := bigger_iff.mp hL
  let c : ℋ (X d) := fun j => if j = i then K.val ^ a else L.val
  have hc (j) : ¬ K.Negl (c j) := by
    by_cases h : j = i
    · simp only [c, ite_eq_left h]; dominance only
    · simp only [c, ite_eq_right h]; exact fun hn => huge hn.modt
  have hs (k : ℋ (Z d)) (hk : ¬ K.Negl (fc f k)) (j : Fin d) : K.g.Dom (lat k j) (c j) := by
    by_cases h : j = i
    · subst j; simpa only [c, ↓reduceIte] using (ha k hk).dom
    · simp only [c, ite_eq_right h]
      have h : Ev (‖lat k j‖ ≤ wt k) := .all (abs_apply_le_wt k j)
      dominance only [huge, hf.modt_of_fc hk, h]
  simpa only [c, ↓reduceIte, bd_iff_dom, fun [Cur] => Real.rpow_add K.pos] using
    ((hf.sym_costs hb c hc hs x).pd (l := ⊤) i le_top).val

/-- Characterization of symbol bounds (with costs powers of K):
value bound plus spectrum in the cost box. -/
lemma sym_caps_iff (hp : Ev (Per f)) (a : Fin d → ℝ) (b : ℝ) :
    (∀ x : ℋ (X d), K.g.Sym ⊤ f x (fun i => K.val ^ a i) (K.val ^ b)) ↔
    K.RegT f ∧ (∀ x : ℋ (X d), K.Bd b (f x)) ∧
      ∀ k : ℋ (Z d), ¬ K.Negl (fc f k) → ∀ i, K.Bd (a i) (lat k i) := /-impl-/ by
  refine ⟨fun h => ?_, fun ⟨hf, hb, ha⟩ => hf.sym_caps hb a ha⟩
  have hf := of_sym_caps hp a b h
  refine ⟨hf, fun x => bd_iff_dom.mpr (h x).val, fun k hk i =>
    hf.bd_lat_of_replicate (b := b) hk fun n x => ?_⟩
  have hw := (h x).bound (List.replicate n i) le_top
  simp only [List.map_replicate, List.prod_replicate] at hw
  dominance only [hw]

end RegT

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
