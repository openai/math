module

public import OAI.Analysis.AsymptoticField.JetScale
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Global scaled symbols

`CSymbol σ f A` packages regularity of f with the estimate `A` for all
jets, with directions of size σ. Here, a few convenient operations
and consequences; also a way to extend symbols from partial balls by
Taylor series with cutoff, as used for local oscillatory integrals
(`II.A10.Fold`, towards Paper II §A10.4).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace AsymptoticField

variable [Scale]
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- A regular function with bounds A on all jets (directions of size σ). -/
structure CSymbol (σ : ℝ) (f : X → Y) (A : ℝ) : Prop where
  reg : Regular f
  jetNorm x : JetBound {v | ‖v‖ ≤ σ} f x A

namespace CSymbol
variable {σ τ A B : ℝ} {f g : X → Y}

theorem ni (h : CSymbol σ f A) : NearlyInternal f := h.reg.ni

theorem nn (h : CSymbol σ f A) : 0 ≤ A := (h.jetNorm 0).nonneg

theorem norm (h : CSymbol σ f A) (x) : ‖f x‖ ≤ A := (h.jetNorm x).norm

theorem mono (h : CSymbol σ f A) (w : A ≤ B) : CSymbol σ f B :=
  ⟨h.reg, fun x => (h.jetNorm x).mono w⟩

theorem shrink (h : CSymbol σ f A) (w : τ ≤ σ) : CSymbol τ f A :=
  ⟨h.reg, fun x => (h.jetNorm x).mono_set (fun _ hv => le_trans hv w)⟩

theorem cong (h : CSymbol σ f A) (w : ∀ x, f x = g x) : CSymbol σ g A :=
  (funext w) ▸ h

theorem const (y : Y) : CSymbol σ (fun _ : X => y) ‖y‖ :=
  ⟨.const _, fun _ => .const _⟩

section
variable {𝕜 : Type} [RCLike 𝕜]

theorem one : CSymbol σ (fun _ : X => (1 : Col 𝕜)) 1 := by
  simpa using const (X := X) (σ := σ) (1 : Col 𝕜)

theorem mul {f g : X → Col 𝕜} (h : CSymbol σ f A) (k : CSymbol σ g B) :
    CSymbol σ (fun x => f x * g x) (A * B) :=
  ⟨h.reg.mul k.reg, fun x => (h.jetNorm x).mul (k.jetNorm x)⟩

theorem times {f g : X → Col 𝕜} (h : CSymbol σ f A) (k : CSymbol σ g 1) :
    CSymbol σ (fun x => f x * g x) A := by simpa only [mul_one] using h.mul k

end

theorem star' {f : X → 𝓒} (h : CSymbol σ f A) :
    CSymbol σ (fun x => star (f x)) A :=
  ⟨h.reg.star, fun x => (h.jetNorm x).star⟩

theorem ofReal {f : X → 𝓡} (h : CSymbol σ f A) :
    CSymbol σ (fun x => algebraMap 𝓡 𝓒 (f x)) A :=
  ⟨h.reg.ofReal, fun x => (h.jetNorm x).ofReal⟩

section
variable [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z] [ModelVectorSpace X X₀]

theorem affine (h : CSymbol σ f A) (x : X) (L : Z →L[𝓡] X) (b : ∀ z, ‖L z‖ ≤ ‖z‖) :
    CSymbol σ (fun z => f (x + L z)) A :=
  ⟨h.reg.comp ((RegularOn.const x).add (RegularOn.id.clm L)) (mapsTo_univ ..),
    fun _ => (h.jetNorm _).comp_affine _ _ (fun z hz => (b z).trans hz)⟩

theorem linear (h : CSymbol σ f A) (L : Z →L[𝓡] X) (b : ∀ z, ‖L z‖ ≤ ‖z‖) :
    CSymbol σ (fun z => f (L z)) A := by simpa only [zero_add] using h.affine 0 L b

end

theorem cd' (h : CSymbol σ f A) (pos : 0 < σ) (v) :
    CSymbol σ (dirDerivWithin univ v f) (‖v‖ * (A / σ)) :=
  ⟨h.reg.cd uniqueDiffOn_univ v, fun x => (h.jetNorm x).map.dirDerivWithin_ball pos v⟩

variable [ModelVectorSpace Y Y₀]

theorem smul {g : X → 𝓡} (k : CSymbol σ g B) (h : CSymbol σ f A) :
    CSymbol σ (fun x => g x • f x) (B * A) :=
  ⟨k.reg.smul h.reg, fun x => (k.jetNorm x).smul (h.jetNorm x)⟩

theorem add (h : CSymbol σ f A) (k : CSymbol σ g B) :
    CSymbol σ (fun x => f x + g x) (max A B) :=
  ⟨h.reg.add k.reg, fun x => (h.jetNorm x).add (k.jetNorm x)⟩

theorem sub (h : CSymbol σ f A) (k : CSymbol σ g B) :
    CSymbol σ (fun x => f x - g x) (max A B) :=
  ⟨h.reg.sub k.reg, fun x => (h.jetNorm x).sub (k.jetNorm x)⟩

variable [ModelVectorSpace X X₀]

theorem improve (h : CSymbol σ f A) (k : ∀ x, ‖f x‖ ≤ B) :
    CSymbol σ f B :=
  ⟨h.reg, fun x => h.reg.interp isOpen_univ Subset.rfl
    JetThick.univ.step
    (fun y _ => h.jetNorm y) (fun y _ => k y) x trivial⟩

theorem lip (h : CSymbol σ f A) (pos : 0 < σ) (x y) :
    ‖f x - f y‖ ≤ ‖x - y‖ * (A / σ) :=
  h.reg.lip_of_cjet isOpen_univ (fun _ _ => trivial) pos
    (fun z _ => (h.jetNorm z).mono_set (fun _ hv => by simpa using hv))

theorem taylor_one (h : CSymbol σ f A) (pos : 0 < σ) (x v) :
    ‖f (x + v) - (f x + dirDerivWithin univ v f x)‖ ≤ A * (‖v‖ / σ) ^ 2 := by
  rw [← sub_sub]
  have z := h.reg.quadratic_one (x := x) (v := v) isOpen_univ
    (fun _ _ => trivial) (fun _ _ => ((h.cd' pos v).cd' pos v).norm _)
  exact z.trans (le_of_eq (by ring))

theorem taylor_two (h : CSymbol σ f A) (pos : 0 < σ) (x v) (t : 𝓡) :
    ‖f (x + t • v) - (f x + t • dirDerivWithin univ v f x +
      (t ^ 2 / 2) • dirDerivWithin univ v (dirDerivWithin univ v f) x)‖ ≤
        ‖t‖ ^ 3 * A * (‖v‖ / σ) ^ 3 := by
  have z := h.reg.taylor_le_open (x := x) (v := v) (t := t) isOpen_univ 3
    (fun _ _ => trivial) (fun s _ => (((h.cd' pos v).cd' pos v).cd' pos v).norm _)
  norm_num [Finset.sum_range_succ, Nat.factorial, List.replicate] at z
  exact z.trans (le_of_eq (by ring))

/-! ## Extension from partial balls

We consider an open set containing zero, and extend from points of a smaller
ball accessible by segments from zero. On the original set, the larger-scale
jet bound need only hold at points where a given marker doesn't vanish.
(The marker has its own symbol bounds and is nonzero at zero.)

To build the extension, compose with a radial map depending on (x,t), with
the intent of evaluating at a fixed t by Taylor series in the second variable
at zero. Clipping in x is built into that map. The Taylor coefficients have
symbol bounds in x directly from composition, and series limits with uniform
jet bounds are already available.
-/

omit [ModelVectorSpace Y Y₀] in
/-- If the marker is nonzero at x, the desired jet bound propagates from
marked points across a short segment from x (apply this to each endpoint).
Here "short" is encoded as length t along a test direction. -/
private theorem propagate {S P : Set X} (ho : IsOpen S) {a : X → 𝓒}
    (ha : RegularOn a S) (ja : ∀ y ∈ S, JetBound P a y B)
    (hf : RegularOn f S) (jf : ∀ y ∈ S, a y ≠ 0 → JetBound P f y A)
    {x v : X} (ne : a x ≠ 0) (hv : v ∈ P)
    {t : 𝓡} (ht : 0 ≤ t) (short : ‖t‖ < 1)
    (seg : ∀ s ∈ Icc 0 t, x + s • v ∈ S) :
    JetBound P f (x + t • v) A := by
  let y := x + t • v
  have hy : y ∈ S := seg _ (right_mem_Icc.mpr ht)
  refine ⟨hf.regAt (ho.mem_nhds hy), fun vs hvs => ?_⟩
  by_contra! lt
  -- Failure of the bound forces the marker locally zero.
  have ct := (hf.cds_univ ho vs).continuousOn.continuousAt (ho.mem_nhds hy)
  have vanish : a =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [ct.norm.eventually (lt_mem_nhds lt), ho.mem_nhds hy] with z l hz
    by_contra k
    exact l.not_ge ((jf z hz k).bound vs hvs)
  have flat : JetBound P a y 0 := (JetBound.zero le_rfl).congr vanish
  -- Return across that segment by Taylor's formula on the marker.
  have way s (hs : s ∈ uIcc 0 (-t)) : y + s • v ∈ S := by
    rw [uIcc_of_ge (by simpa)] at hs
    dsimp only [y]
    rw [add_assoc, ← add_smul]
    exact seg (t + s) ⟨neg_le_iff_add_nonneg'.mp hs.1, add_le_of_nonpos_right hs.2⟩
  have zero := ha.zero_taylor_open ho (by simpa using short) way
    (fun s hs n => (ja _ (way _ hs)).bound _ fun w m => (List.mem_replicate.mp m).2 ▸ hv)
    (fun _ => norm_le_zero_iff.mp (flat.bound _
      fun w m => (List.mem_replicate.mp m).2 ▸ hv))
  exact ne (by simpa [y] using zero)

variable [FiniteDimensional 𝓡 X]

attribute [local instance] ModelVectorSpace.complete

/-- Sum of a Taylor series in an auxiliary direction. x is a parameter. -/
private theorem evaluate {U : Set (X × 𝓡)} {F : X × 𝓡 → Y} (hr : 0 < σ)
    (ho : IsOpen U) (base : ∀ x, (x, 0) ∈ U)
    (hf : RegularOn F U)
    {t : 𝓡} (ht : 0 ≤ t) (short : ‖t‖ < 1)
    (j : ∀ x, ∀ p ∈ Icc 0 t, (∀ s ∈ Icc 0 p, (x, s) ∈ U) →
      JetBound ({v | ‖v‖ ≤ σ} ×ˢ {c | ‖c‖ ≤ 1}) F (x, p) A) :
    ∃ g, CSymbol σ g A ∧ ∀ x, (∀ s ∈ Icc 0 t, (x, s) ∈ U) → g x = F (x, t) := by
  let v : X × 𝓡 := (0, 1)
  let word n := List.replicate n v
  have dirs n : ∀ w ∈ word n, w ∈ ({d | ‖d‖ ≤ σ} ×ˢ {c | ‖c‖ ≤ 1}) := by
    intro w hw
    rw [(List.mem_replicate.mp hw).2]
    simpa [v] using hr.le

  have j₀ x := j x 0 (left_mem_Icc.mpr ht) (by simpa using base x)
  have pos := (j₀ 0).nonneg
  let T (n : ℕ) x := (t ^ n / n.factorial) • cds univ (word n) F (x, 0)
  have term n : CSymbol σ (T n) (‖t‖ ^ n * A) := by
    rw [show ‖t‖ ^ n = ‖t ^ n / n.factorial‖ by
      rw [norm_div, norm_pow, norm_natCast_col (Nat.factorial_ne_zero n), div_one]]
    exact (CSymbol.const _).smul
      ⟨(hf.cds_univ ho _).comp (RegularOn.id.prod (.const 0)) (fun _ _ => base _),
        fun x => ((j₀ x).cds _ (dirs n)).comp (f := fun u => (u, 0))
          ((PositiveOrderJetBound.id_box x hr.le).prod (.const 0 (by simp)))⟩
  let P n x := ∑ k ∈ Finset.range n, T k x
  let g x := ∑' n, T n x
  have lim : TendstoUniformlyOn P g atTop univ :=
    tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one (norm_nonneg _) short).mul_right A)
      (fun n x _ => (term n).norm x)
  have around : {w : X | ‖w‖ ≤ σ} ∈ 𝓝 0 :=
    (continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa)))
  obtain ⟨reg, jet, _⟩ := regularOn_limit_cjet isOpen_univ around JetThick.univ.step
    (fun n => RegularOn.sum fun k _ => (term k).reg)
    (fun n x _ => JetBound.sum pos fun k _ => ((term k).jetNorm x).mono
      (mul_le_of_le_one_left pos (pow_le_one₀ (norm_nonneg _) short.le))) lim
  refine ⟨g, ⟨reg, fun x => jet x trivial⟩, fun x k => ?_⟩
  have line (s : 𝓡) : (x, (0 : 𝓡)) + s • v = (x, s) := by simp [v]
  rw [← line]
  refine tendsto_nhds_unique (lim.tendsto_at (mem_univ x))
    (hf.tendsto_taylor_open ho (A := A) short (by simpa only [line, uIcc_of_le ht] using k) ?_)
  intro s hs n
  rw [line]
  rw [uIcc_of_le ht] at hs
  exact (j _ _ hs fun p hp => k p ⟨hp.1, hp.2.trans hs.2⟩).bound _ (dirs n)

/-- Extension of f into a global symbol of slightly smaller radius σ.
The input jet bound need only hold where a given marker a is nonzero.
The `clip` parameter lets us leave construction of a cutoff to the caller. -/
theorem extend {S : Set X} (ho : IsOpen S) (h0 : 0 ∈ S) {a : X → 𝓒}
    (pos : 0 < σ) (lt : σ < τ)
    {clip : X → X} (hc : CSymbol σ clip σ) (fix : ∀ x, ‖x‖ < σ → clip x = x)
    (ha : RegularOn a S) (ja : ∀ y ∈ S, JetBound {v | ‖v‖ ≤ τ} a y B) (ne : a 0 ≠ 0)
    (hf : RegularOn f S) (jf : ∀ y ∈ S, a y ≠ 0 → JetBound {v | ‖v‖ ≤ τ} f y A) :
    ∃ g, CSymbol σ g A ∧ (g =ᶠ[𝓝 0] f) ∧
      ∀ x, ‖x‖ < σ → (∀ t ∈ Icc (0 : 𝓡) 1, t • x ∈ S) → g x = f x := by
  have large := pos.trans lt
  let t := cpowN (Real.log (σ / τ))
  have ht : 0 < t := cpowN_pos _
  have e : ‖t‖ = σ / τ := norm_cpowN_log (div_pos pos large)
  have short : ‖t‖ < 1 := e.trans_lt ((div_lt_one large).mpr lt)
  let v x := t⁻¹ • clip x
  -- Rescale the direction up to the larger radius; still reproduces
  -- the desired clipped point after multiplying by t.
  have sv : CSymbol σ v τ := ((CSymbol.const t⁻¹).smul hc).mono (by
    rw [norm_inv, e, inv_div, div_mul_cancel₀ _ pos.ne'])
  let ray (p : X × 𝓡) := p.2 • v p.1
  let U := ray ⁻¹' S
  have reg : Regular ray :=
    RegularOn.id.snd.smul (sv.reg.comp RegularOn.id.fst (mapsTo_univ ..))
  have openU : IsOpen U := ho.preimage (continuousOn_univ.mp reg.continuousOn)
  have base x : (x, 0) ∈ U := by simpa [U, ray]
  have sample := hf.comp (reg.mono (subset_univ U)) (fun _ h => h)
  obtain ⟨g, jg, k⟩ := evaluate (A := A) pos openU base sample ht.le short
    (fun x p hp z => by
      have pn := (norm_mono hp.1 hp.2).trans_lt short
      have ph := propagate ho ha ja hf jf ne (sv.norm x) hp.1 pn
        (fun s hs => by rw [zero_add]; exact z s hs)
      rw [zero_add] at ph
      refine JetBound.comp (f := ray) ph ?_
      exact (((JetBound.comp_snd (JetBound.id pn.le (fun _ h => h)) (fun _ h => h.2)).smul
        (JetBound.comp_fst (sv.jetNorm _) (fun _ h => h.1))).mono (one_mul τ).le).map)
  have eq x (hx : ‖x‖ < σ) (seg : ∀ c ∈ Icc (0 : 𝓡) 1, c • x ∈ S) :
      g x = f x := by
    rw [k]
    · change f (t • t⁻¹ • clip x) = _
      rw [smul_inv_smul₀ ht.ne', fix x hx]
    · intro s hs
      change s • t⁻¹ • clip x ∈ S
      rw [fix x hx, smul_smul, ← div_eq_mul_inv]
      exact seg _ ⟨div_nonneg hs.1 ht.le, (div_le_one ht).mpr hs.2⟩
  refine ⟨g, jg, ?_, eq⟩
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  filter_upwards [Metric.ball_mem_nhds (0 : X) (lt_min hr pos)] with x hx
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx
  apply eq x hx.2
  intro c hc
  apply sub
  rw [Metric.mem_ball, dist_zero_right, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((norm_mono hc.1 hc.2).trans norm_one.le)).trans_lt hx.1

end CSymbol
end AsymptoticField

end

end OAI.Analysis
