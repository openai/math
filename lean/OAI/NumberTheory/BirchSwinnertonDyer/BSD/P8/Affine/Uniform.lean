module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import Mathlib.NumberTheory.NumberField.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightFactsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Northcott uniformity
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine

open BSD.Common Height NumberField
open Filter Function

variable {K : Type} [Field K] [NumberField K]

namespace Uniform

open Real

lemma bounded (v : InfinitePlace K) {x : K} {B : ℝ} (hx : logHeight₁ x ≤ B) :
    ‖v.embedding x‖ ≤ exp B := by
  rw [v.norm_embedding_eq]
  refine (le_exp_log _).trans (exp_le_exp.mpr (le_trans ?_ hx))
  rw [NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg ?_ (finsum_nonneg fun _ => posLog_nonneg)
  refine le_trans (b := v.mult * log⁺ (v x)) ?_
    (Finset.single_le_sum (f := fun w : InfinitePlace K => w.mult * log⁺ (w x))
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ v))
  exact (le_max_right ..).trans (le_mul_of_one_le_left posLog_nonneg
    (by exact_mod_cast v.mult_pos))

lemma labels (D : ℕ) (B : ℝ) :
    ∃ (Label : Type) (_ : Finite Label), ∀ (L : Type) [Field L] [NumberField L],
      Module.finrank ℚ L = D → Nonempty ({x : L // logHeight₁ x ≤ B} ↪ Label) := by
  let r := (exp (D * log 2 + B + B))⁻¹
  obtain ⟨s, _, hs, h⟩ := (isCompact_closedBall (0 : ℂ) (exp B)).finite_cover_balls
    (show 0 < r/2 by unfold r; positivity)
  refine ⟨s, hs.to_subtype, ?_⟩
  intro L _ _ hd
  let v : InfinitePlace L := Classical.ofNonempty
  have clos (x : {x : L // logHeight₁ x ≤ B}) :
      ∃ c : s, dist (v.embedding x) (c : ℂ) < r/2 := by
    have hx := bounded v x.prop
    obtain ⟨c, hc, he⟩ := Set.mem_iUnion₂.mp (h (by simpa [Metric.mem_closedBall] using hx))
    exact ⟨⟨c, hc⟩, he⟩
  choose c hc using clos
  refine ⟨⟨c, fun x y he => Subtype.ext ?_⟩⟩
  by_contra hn
  have hdlt : ‖v.embedding (x.val - y.val)‖ < r := by
    rw [map_sub, ← dist_eq_norm]
    simpa only [add_halves] using (dist_triangle_right (v.embedding x) (v.embedding y) (c x)).trans_lt
      (add_lt_add (hc x) (show dist (v.embedding y) (c x) < r/2 by rw [he]; exact hc y))
  have hsmall : logHeight₁ ((x.val - y.val)⁻¹) ≤ D * log 2 + B + B := by
    rw [logHeight₁_inv]
    apply (logHeight₁_sub_le ..).trans
    rw [totalWeight_eq_finrank, hd]
    exact add_le_add (by gcongr; exact x.prop) y.prop
  have hi := bounded v hsmall
  rw [map_inv₀, norm_inv] at hi
  exact hdlt.not_ge ((inv_le_comm₀ (exp_pos _) (by simpa [sub_eq_zero, v.embedding.injective.eq_iff])).mpr hi)

variable [Places K]
variable {I : Type} (L : I → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)]
variable [∀ i, Places (L i)] [∀ i, Algebra K (L i)]

-- Adapt Album.places to use shared labels for places over K.
variable (K) in
def album : Album K where
  V := Place K
  I := (i : I) × Place (L i)
  v w := w.2.below K
  F w := w.2.Completion
  embed w := (algebraMap (L w.1) _).comp (algebraMap K (L w.1))
  add_bound := by
    let c : Place K → ℝ
      | .finite _ => 0
      | .infinite _ => log 2
    have hc : c.HasFiniteSupport :=
      Place.eventually_cofinite_iff.mpr (Eventually.of_forall (fun _ => rfl))
    refine ⟨Finsupp.ofSupportFinite c hc, ?_⟩
    rintro ⟨i, w | w⟩ x y
    · change ‖x+y‖ ≤ exp 0 * _
      rw [exp_zero, one_mul]
      exact IsUltrametricDist.norm_add_le_max (S := w.Completion) x y
    · exact Album.norm_add_log_two ..
  const_bound a := by
    refine ⟨Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log_norm a), ?_⟩
    rintro ⟨i,w⟩
    rw [RingHom.comp_apply, ← w.completionMap_algebraMap rfl, w.norm_completionMap]
    exact Real.le_exp_log _

lemma mass {D : ℕ} (i : I) (hd : Module.finrank ℚ (L i) = D)
    (c : Place K →₀ ℝ) :
    (∑ᶠ w : Place (L i), w.localDegree * c (w.below K)) =
    ∑ᶠ v : Place K, v.localDegree * ((D : ℝ) / Module.finrank ℚ K) * c v := by
  have hc : ∀ᶠ v in cofinite, c v = 0 := c.hasFiniteSupport
  apply Biext.fibers (Place.below K)
  · exact ((Place.tendsto_below K (L i)).eventually hc).mono
      (fun w hw => by simp only [hw, mul_zero])
  · exact hc.mono (fun v hv => by simp only [hv, mul_zero])
  · intro v
    simp_rw [show ∀ w : {w : Place (L i) // w.below K = v}, (w.1.below K) = v from
      fun w => w.2, ← Finset.sum_mul]
    rw [← Nat.cast_sum, v.sum_localDegree (L i), ← hd,
      ← Module.finrank_mul_finrank ℚ K (L i), Nat.cast_mul, Nat.cast_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne')]

lemma killed (A : AV K) {D : ℕ} (hd : ∀ i, Module.finrank ℚ (L i) = D) :
    ∃ m : ℕ, 0 < m ∧ ∀ i (x : A.pts (L i)), IsOfFinAddOrder x → m • x = 0 := by
  obtain ⟨f, hf⟩ := A.exists_isPolarization
  obtain ⟨n, _, k, s, E, hs⟩ := hf.ample
  obtain ⟨c, hc⟩ := A.poincare.discrepancy_bound f hs.generated (album K L)
  change Place K →₀ ℝ at c
  let B := ∑ᶠ v : Place K, v.localDegree * ((D : ℝ) / Module.finrank ℚ K) * c v
  obtain ⟨Label, _, hlabel⟩ := labels D B
  refine ⟨(Nat.card (Fin k → Label)).factorial, Nat.factorial_pos _, fun i => ?_⟩
  obtain ⟨label⟩ := hlabel (L i) (hd i)
  let j := algebraMap K (L i)
  obtain ⟨coords, hinj, hbound⟩ := A.poincare.normalizedCoords j f n s hs B (by
    rw [show B = _ from (mass L i (hd i) c).symm]
    exact A.poincare.heightComparisonBound _ _ _ _ hs.generated _
      ((Place.tendsto_below K (L i)).eventually
        (show ∀ᶠ v in cofinite, c v = 0 from c.hasFiniteSupport))
      (fun w => hc ⟨i,w⟩))
  let T := AddCommGroup.torsion (A.pt j)
  have ht (x : T) (l) : logHeight₁ (coords x.val l) ≤ B := by
    let h : A.pt j →+ ℝ := .mk' (fun z => A.poincare.height j z (f.app j x.val))
      (fun _ _ => (A.poincare.heightFacts_impl j).add ..)
    have hx : h x.val = 0 := by
      have hx := congrArg h (addOrderOf_nsmul_eq_zero x.val)
      rw [map_nsmul, map_zero, nsmul_eq_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by
        exact_mod_cast (IsOfFinAddOrder.addOrderOf_pos x.prop).ne')
    have := hbound x.val l
    change _ ≤ B + n * h x.val at this
    simpa [hx] using this
  let u (x : T) (l) := label ⟨_, ht x l⟩
  have hu : Injective u :=
    fun _ _ e => Subtype.ext (hinj (funext fun l =>
      congrArg Subtype.val (label.injective (congrFun e l))))
  have := Finite.of_injective u hu
  intro x hx
  let x' : T := ⟨x, hx⟩
  exact congrArg Subtype.val (addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_natCard x').trans
      (Nat.dvd_factorial Nat.card_pos (Nat.card_le_card_of_injective u hu))))

end Uniform

/-- Uniform exponent kills torsion over all extensions of fixed degree. -/
public theorem killed (A : AV K) (D : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L], Module.finrank ℚ L = D →
      ∀ x : A.pts L, IsOfFinAddOrder x → m • x = 0 := by
  by_contra! h
  choose L _ _ _ hd x hx hne using (fun m : {m : ℕ // 0 < m} => h m m.prop)
  let := Places.canonical K
  let := fun m => Places.canonical (L m)
  obtain ⟨m, hm, e⟩ := Uniform.killed L A hd
  exact hne ⟨m, hm⟩ (e ⟨m, hm⟩ _ (hx _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
