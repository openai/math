module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Link
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Removing a local block

We split off, on the ideles, the factor on the product of the completions
over the residue characteristic of the coefficient field. The complementary
factor has open kernel (assuming unramified almost everywhere).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

open CFT

variable {ℓ : Primes}

section Table

def cell (w : Focus K ℓ) : (Table K ℓ)ˣ →* w.1.Completionˣ :=
  Units.map (Pi.evalRingHom _ w).toMonoidHom

lemma continuous_cell (w : Focus K ℓ) : Continuous (cell w) :=
  Units.continuous_map (continuous_apply w)

/-- Restriction of an idele to the local table. -/
def extract (ℓ : Primes) : Ide K →* (Table K ℓ)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun x w => ((x (.finite w.1)) : w.1.Completion)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

lemma cell_extract (w : Focus K ℓ) (x : Ide K) :
    cell w (extract ℓ x) = x (.finite w.1) := Units.ext rfl

lemma extract_principal (a : Kˣ) :
    extract ℓ (principal K a) = diagU ℓ a := Units.ext rfl

lemma continuous_extract (ℓ : Primes) : Continuous (extract (K := K) ℓ) := by
  have c : Continuous (Units.val ∘ extract (K := K) ℓ) :=
    continuous_pi (fun w =>
      Units.continuous_val.comp (RestrictedProduct.continuous_eval (Place.finite w.1)))
  refine Units.continuous_iff.mpr ⟨c, ?_⟩
  simp_rw [← map_inv]
  exact c.comp continuous_inv

lemma extract_away (v : Place K) (h : ∀ w : Focus K ℓ, Place.finite w.1 ≠ v)
    (x : v.Completionˣ) :
    extract ℓ (inject v x) = 1 := by
  apply Units.ext
  funext w
  change ↑(inject v x (.finite w.1)) = (1 : w.1.Completion)
  rw [inject_ne _ _ _ (h w)]
  rfl

lemma extract_other (v : FPlace K) (h : v.p ≠ ℓ) (x : v.Completionˣ) :
    extract ℓ (inject (.finite v) x) = 1 :=
  extract_away (.finite v) (fun w he => h ((Place.finite.inj he) ▸ (mem_focus _).mp w.2)) x

end Table

section Remove

variable {G : Type*} [CommGroup G]

/-- Inverse local character. -/
def localPart (ℓ : Primes) (A : Ide K →* G) : (Table K ℓ)ˣ →* G :=
  (∏ w : Focus K ℓ, A.comp ((inject (.finite w.1)).comp (cell w)))⁻¹

/-- Outer (complementary) character. -/
def outer (ℓ : Primes) (A : Ide K →* G) : Ide K →* G :=
  A * (localPart ℓ A).comp (extract ℓ)

variable (A : Ide K →* G)

lemma localPart_apply (x : (Table K ℓ)ˣ) :
    localPart ℓ A x = (∏ w : Focus K ℓ, A (inject (.finite w.1) (cell w x)))⁻¹ := by
  simp [localPart]

lemma outer_apply (x : Ide K) :
    outer ℓ A x = A x * localPart ℓ A (extract ℓ x) := rfl

lemma outer_principal (hp : TrivialOnPrincipal A) (a : Kˣ) :
    outer ℓ A (principal K a) = localPart ℓ A (diagU ℓ a) := by
  rw [outer_apply, hp a, one_mul, extract_principal]

lemma outer_other (v : FPlace K) (h : v.p ≠ ℓ) (x : v.Completionˣ) :
    outer ℓ A (inject (.finite v) x) = A (inject (.finite v) x) := by
  rw [outer_apply, extract_other _ h, map_one, mul_one]

lemma outer_here (v : FPlace K) (h : v.p = ℓ) (x : v.Completionˣ) :
    outer ℓ A (inject (.finite v) x) = 1 := by
  let w : Focus K ℓ := ⟨v, (mem_focus v).mpr h⟩
  rw [outer_apply, localPart_apply, Finset.prod_eq_single w]
  · rw [cell_extract]
    dsimp [w]
    rw [inject_same, mul_inv_cancel]
  · intro w' _ hw
    rw [cell_extract, inject_ne, map_one, map_one]
    exact fun he => hw (Subtype.ext (Place.finite.inj he))
  · simp

lemma calm_outer (v : FPlace K) (h : Calm A v) : Calm (outer ℓ A) v := by
  intro x hx
  by_cases hv : v.p = ℓ
  · exact outer_here _ _ hv x
  · exact (outer_other _ _ hv x).trans (h _ hx)

variable [TopologicalSpace G] [IsTopologicalGroup G] {A}

lemma continuous_localPart (h : Continuous A) : Continuous (localPart ℓ A) := by
  change Continuous (fun x => localPart ℓ A x)
  simp_rw [localPart_apply]
  exact (continuous_finsetProd _ (fun w _ =>
    h.comp ((continuous_inject _).comp (continuous_cell w)))).inv

lemma continuous_outer (h : Continuous A) : Continuous (outer ℓ A) :=
  h.mul ((continuous_localPart h).comp (continuous_extract _))

end Remove

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

section Finite

lemma close_norm_pow {m : ℕ} (hm : m ≠ 0) :
    ∀ᶠ x : F in 𝓝 1, ‖x^m - 1‖ = ‖(m : F)‖ * ‖x - 1‖ := by
  have c : Continuous (fun x : F => ∑ i ∈ Finset.range m, x^i) := by fun_prop
  have op : IsOpen (Metric.sphere (0 : F) ‖(m : F)‖) :=
    IsUltrametricDist.isOpen_sphere _
      (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hm))
  filter_upwards [(op.preimage c).mem_nhds (x := (1 : F)) (by simp)] with x hx
  rw [← geom_sum_mul, norm_mul]
  rw [Set.mem_preimage, Metric.mem_sphere, dist_zero_right] at hx
  rw [hx]

lemma close_pow_one {m : ℕ} (hm : m ≠ 0) :
    ∀ᶠ x : Fˣ in 𝓝 1, x^m = 1 → x = 1 := by
  filter_upwards [(Units.continuous_val.tendsto 1).eventually (close_norm_pow hm)]
    with x hx h
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one, sub_self, norm_zero] at hx
  exact Units.ext (sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left
    (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hm)))))

private lemma close_norm_pow_pow {p : ℕ} (hp : p ≠ 0) (h : ‖(p : F)‖ ≤ 1) :
    ∀ᶠ x : Fˣ in 𝓝 1, ∀ n : ℕ,
      dist (↑(x^(p^n)) : F) 1 = ‖(p : F)‖^n * dist (x : F) 1 := by
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp (close_norm_pow (F := F) hp)
  filter_upwards [(Units.continuous_val.tendsto 1) (Metric.ball_mem_nhds _ hr)]
    with x hx n
  change dist (x : F) 1 < r at hx
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : (↑(x^(p^n)) : F) ∈ Metric.ball 1 r := by
      rw [Metric.mem_ball, ih]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (norm_nonneg _) h)) hx
    rw [pow_succ, pow_mul, pow_succ', mul_assoc, ← ih]
    rw [Units.val_pow_eq_pow_val, dist_eq_norm, hh hb, dist_eq_norm]

private lemma cross {E : Type} [NontriviallyNormedField E] [LocalFld E]
    {p : ℕ} (hp : p ≠ 0) (he : ‖(p : E)‖ < 1) (hf : ‖(p : F)‖ = 1)
    {u : Eˣ →* Fˣ} (cu : Continuous u) :
    ∀ᶠ x in 𝓝 1, u x = 1 := by
  have t : Tendsto u (𝓝 1) (𝓝 1) := map_one u ▸ cu.tendsto 1
  filter_upwards [close_norm_pow_pow hp he.le, t.eventually (close_norm_pow_pow hp hf.le)]
    with x he' hf'
  have hxe : Tendsto (fun n : ℕ => x^(p^n)) atTop (𝓝 1) := by
    rw [Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff, tendsto_iff_dist_tendsto_zero]
    simp only [Function.comp_apply, Units.val_one, he']
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) he).mul_const (dist (x : E) 1)
  have hxf := tendsto_iff_dist_tendsto_zero.mp
    ((Units.continuous_val.tendsto _).comp (t.comp hxe))
  simp only [Function.comp_apply, map_pow, Units.val_one, hf', hf, one_pow, one_mul] at hxf
  exact Units.ext (dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hxf))

lemma outer_local_finite (ℓ : Primes) [NormedAlgebra ℚ_[ℓ] F]
    {A : Ide K →* Fˣ} (ca : Continuous A) (v : FPlace K) :
    ∀ᶠ x in 𝓝 1, outer ℓ A (inject (.finite v) x) = 1 := by
  by_cases hv : v.p = ℓ
  · exact Eventually.of_forall (outer_here _ _ hv)
  exact cross (E := v.Completion) (u := (outer ℓ A).comp (inject (.finite v))) v.p.property.ne_zero
    (by
      rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap']
      exact Padic.norm_p_lt_one)
    (by
      rw [← map_natCast (algebraMap ℚ_[ℓ] F), norm_algebraMap',
        Padic.norm_natCast_eq_one_iff, Nat.coprime_primes ℓ.property v.p.property]
      exact fun h => hv (Subtype.ext h.symm))
    ((continuous_outer ca).comp (continuous_inject _))

end Finite

section Infinite

private lemma arch {E : Type} [RCLike E] (u : Eˣ →* Fˣ) (cu : Continuous u) :
    (∀ᶠ x in 𝓝 1, u x = 1) ∧ (∀ x, u x ^ 2 = 1) := by
  have hu (x : Eˣ) (hx : 0 ≤ RCLike.re (x : E)) : u x = 1 := by
    let p (t : unitInterval) := (1 - (t : ℝ)) • (1 : E) + (t : ℝ) • (x : E)
    have hp (t : unitInterval) : p t ≠ 0 := by
      rcases t.property.2.eq_or_lt with e|e
      · simp [p, e]
      · have : 0 < RCLike.re (p t) := by
          simpa [p, RCLike.smul_re] using
            add_pos_of_pos_of_nonneg (sub_pos.mpr e) (mul_nonneg t.property.1 hx)
        exact fun h => this.ne' (by rw [h, map_zero])
    let q (t : unitInterval) := Units.mk0 (p t) (hp t)
    have cq : Continuous q := by
      apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      change Continuous p
      fun_prop
    have h1 : q 1 = x := Units.ext (by simp [q, p])
    have h0 : q 0 = 1 := Units.ext (by simp [q, p])
    apply Units.ext
    exact (isPreconnected_range (Units.continuous_val.comp (cu.comp cq))).subsingleton
      ⟨1, by simp [h1]⟩ ⟨0, by simp [h0]⟩
  constructor
  · have c : Continuous (fun x : Eˣ => RCLike.re (x : E)) :=
      RCLike.continuous_re.comp Units.continuous_val
    filter_upwards [(c.tendsto 1) (le_mem_nhds (a := 0) (by simp))] with x hx
    exact hu x hx
  · intro x
    rcases le_total 0 (RCLike.re (x : E)) with h|h
    · rw [hu x h, one_pow]
    · have e : x ^ 2 = (-x) ^ 2 := Units.ext (by simp)
      rw [← map_pow, e, map_pow, hu (-x), one_pow]
      simpa using h

lemma arch_inject {A : Ide K →* Fˣ} (ca : Continuous A) (v : IPlace K) :
    (∀ᶠ x in 𝓝 1, A (inject (.infinite v) x) = 1) ∧
    (∀ x, A (inject (.infinite v) x) ^ 2 = 1) := by
  let := v.rclike
  exact arch (E := v.Completion) (A.comp (inject (.infinite v)))
    (ca.comp (continuous_inject _))

end Infinite

lemma outer_open (ℓ : Primes) [NormedAlgebra ℚ_[ℓ] F]
    {A : Ide K →* Fˣ} (ca : Continuous A) (ha : ∀ᶠ v in cofinite, Calm A v) :
    ∀ᶠ x in 𝓝 1, outer ℓ A x = 1 := by
  let B (v : Place K) := {x | outer ℓ A (inject v x) = 1}
  have hb : RP.box B ∈ 𝓝 (1 : Ide K) := by
    apply RP.box_nhds U_open
    · rintro (v|v)
      · exact outer_local_finite ℓ ca v
      · exact (arch_inject (continuous_outer ca) v).1
    · apply Place.eventually_cofinite_iff.mpr
      filter_upwards [ha] with v hv x hx
      exact calm_outer A v hv x ((U_finite v _).mp hx)
  filter_upwards [hb] with x hx
  apply ((hasProd_inject x).map (outer ℓ A) (continuous_outer ca)).unique
  have h : outer ℓ A ∘ (fun v => inject v (x v)) = fun _ => 1 := funext hx
  rw [h]
  exact hasProd_one

lemma idele_square {A : Ide K →* Fˣ} (ca : Continuous A)
    (x : Ide K) (s : Finset (FPlace K))
    (hs : ∀ v ∉ s, A (inject (.finite v) (x (.finite v))) = 1) :
    A x ^ 2 = ∏ v ∈ s, A (inject (.finite v) (x (.finite v))) ^ 2 := by
  classical
  let f (v : Place K) := A (inject v (x v)) ^ 2
  have hf : ∀ v ∉ s.image Place.finite, f v = 1 := by
    rintro (v|v) h
    · dsimp [f]
      rw [hs v (fun hv => h (Finset.mem_image_of_mem _ hv)), one_pow]
    · exact (arch_inject ca v).2 _
  refine (((hasProd_inject x).map A ca).pow 2).unique ?_
  have e : ∏ v ∈ s.image Place.finite, f v = ∏ v ∈ s, f (.finite v) :=
    Finset.prod_image (fun _ _ _ _ => Place.finite.inj)
  change HasProd f (∏ v ∈ s, f (.finite v))
  rw [← e]
  exact hasProd_prod_of_ne_finset_one hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
