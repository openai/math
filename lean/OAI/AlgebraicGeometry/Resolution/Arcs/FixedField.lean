module

public import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
public import OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
public import OAI.Analysis.Nonarchimedean.Saturation.PBasis
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Trace.Basic
import OAI.Analysis.Nonarchimedean.Unramified.Trace

/-!
# Fixed fields of marked automorphisms

A finite group of marked automorphisms stable under Galois conjugation
determines a fixed field in the base. Embeddings over that fixed field are
exactly the restrictions of elements of the group.

For a finite separable extension whose conjugate embeddings are close to
the inclusion, a trace argument approximates high Frobenius powers uniformly
by elements of the smaller field. Closeness on that field then implies
closeness throughout the extension.

For a diagonally stable field with an orthonormal p-basis, the common fixed
field of countably many close embeddings is diagonally stable. This allows
an admissible basis to descend to the fixed field. Repeating the descent
gives a strictly descending chain as long as nontrivial embeddings exist.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory
open OAI.Analysis.Nonarchimedean Unramified

namespace MarkedEmbedding

section Galois

variable {Z : Type*} [NormedField Z] {C D M : Subfield Z}

/-- Fixed field and embedding description in subfield language. -/
private theorem of_finite_group (J : Subgroup (M ≃+* M)) [Finite J] :
    ∃ (C : Subfield Z) (_ : Fact (C ≤ M)),
      (∀ x : M, (x : Z) ∈ C ↔ ∀ g ∈ J, g x = x) ∧
      FiniteDimensional C M ∧ Algebra.IsSeparable C M ∧
      ∀ τ : M →ₐ[C] Z, ∃ g ∈ J, ∀ x, τ x = g x := by
  let F := FixedPoints.subfield J M
  let C := F.map M.subtype
  have hCM : Fact (C ≤ M) := ⟨by rintro _ ⟨x, -, rfl⟩; exact x.prop⟩
  have mem (x : M) : (x : Z) ∈ C ↔ x ∈ F := by
    constructor
    · rintro ⟨y, hy, e⟩
      exact (show y = x from Subtype.ext e) ▸ hy
    · exact fun h => ⟨_, h, rfl⟩
  have fixed (x : M) : (x : Z) ∈ C ↔ ∀ g ∈ J, g x = x :=
    (mem x).trans ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h _ g.prop⟩
  have bot : (⊥ : IntermediateField C M).toSubfield = F := by
    refine SetLike.ext (fun x => ?_)
    rw [← mem]
    exact ⟨by rintro ⟨c, rfl⟩; exact c.prop, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have gal : IsGalois C M := by
    apply isGalois_iff_isGalois_bot.mp
    change IsGalois (⊥ : IntermediateField C M).toSubfield M
    rw [bot]
    exact IsGalois.of_fixed_field M J
  have card : Module.finrank C M = Nat.card J := by
    let := Fintype.ofFinite J
    rw [← IntermediateField.finrank_bot', Nat.card_eq_fintype_card]
    change Module.finrank (⊥ : IntermediateField C M).toSubfield M = _
    rw [bot]
    exact FixedPoints.finrank_eq_card J M
  have fin : FiniteDimensional C M := .of_finrank_pos (by rw [card]; exact Nat.card_pos)
  refine ⟨C, hCM, fixed, fin, gal.to_isSeparable, fun τ => ?_⟩
  let f (j : J) : M →ₐ[C] Z := {
    M.subtype.comp j.val.toRingHom with
    commutes' x := congrArg Subtype.val ((fixed _).mp x.prop _ j.prop)
  }
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (RingEquiv.ext fun x =>
    Subtype.ext (DFunLike.congr_fun h x))
  obtain ⟨j, rfl⟩ := (hi.bijective_of_nat_card_le ((card_algHom_le_finrank ..).trans_eq card)).2 τ
  exact ⟨j.val, j.prop, fun _ => rfl⟩

open scoped Pointwise in
/-- For a Galois-stable finite group, descend the fixed field. -/
theorem IsGaloisStable.exists_fixed_field [IsAlgClosed Z] [Fact (D ≤ M)]
    [FiniteDimensional D M] [IsGalois D M]
    {H : Subgroup (M ≃+* M)} [Finite H] (h : IsGaloisStable D H) :
    ∃ (C : Subfield Z) (_ : Fact (C ≤ D)),
      FiniteDimensional C D ∧ Algebra.IsSeparable C D ∧
      (∀ x : D, (x : Z) ∈ C ↔ ∀ g ∈ H, g (algebraMap D M x) = algebraMap D M x) ∧
      ∀ τ : D →ₐ[C] Z, ∃ g ∈ H, ∀ x, τ x = g (algebraMap D M x) := by
  let i : Gal(M/D) →* (M ≃+* M) := ⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ => rfl⟩
  let J := H ⊔ i.range
  have split : (J : Set (M ≃+* M)) = (H : Set (M ≃+* M)) * (i.range : Set (M ≃+* M)) :=
    Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (Subgroup.le_normalizer_iff.mpr (by rintro _ ⟨γ, rfl⟩; exact h γ))
  have : Finite J := by
    change (J : Set (M ≃+* M)).Finite
    rw [split]
    exact (Set.toFinite _).mul (Set.finite_range _)
  have residue {g} (hg : g ∈ J) : ∃ f ∈ H, ∀ x, g (algebraMap D M x) = f (algebraMap D M x) := by
    obtain ⟨f, hf, _, ⟨γ, rfl⟩, rfl⟩ := split ▸ (show g ∈ (J : Set (M ≃+* M)) from hg)
    exact ⟨f, hf, fun x => congrArg f (γ.commutes x)⟩
  obtain ⟨C, hCM, fixed, fin, sep, emb⟩ := of_finite_group J
  have hCD : Fact (C ≤ D) := ⟨by
    intro x hx
    obtain ⟨y, e⟩ := (IsGalois.mem_bot_iff_fixed (F := D) _).mpr
      (fun γ => (fixed ⟨x, hCM.out hx⟩).mp hx (i γ) ((le_sup_right : i.range ≤ J) ⟨γ, rfl⟩))
    rw [← show (y : Z) = x from congrArg Subtype.val e]
    exact y.prop⟩
  refine ⟨C, hCD, FiniteDimensional.left C D M,
    .of_algHom C M (IsScalarTower.toAlgHom C D M), fun x => ?_, fun τ => ?_⟩
  · refine (fixed (algebraMap D M x)).trans ⟨fun e f hf => e f ((le_sup_left : H ≤ J) hf), ?_⟩
    intro e g hg
    obtain ⟨f, hf, eq⟩ := residue hg
    exact (eq x).trans (e f hf)
  · obtain ⟨u, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := M) τ
    obtain ⟨g, hg, e⟩ := emb u
    obtain ⟨f, hf, eq⟩ := residue hg
    exact ⟨f, hf, fun x => (e _).trans (congrArg Subtype.val (eq x))⟩

/-- For a finite separable extension of complete fields with all embeddings close to the inclusion,
closeness on the base field implies closeness on the extension.

To see this, approximate a sufficiently high Frobenius power by tracing with
a trace-one element; closeness of all conjugates gives the gain. -/
theorem ReflectsCloseness.of_embeddings [IsAlgClosed Z] [IsUltrametricDist Z]
    (p : ℕ) [Fact p.Prime] [CharP Z p]
    [h : Fact (C ≤ D)] [FiniteDimensional C D] [Algebra.IsSeparable C D]
    (iso : ∀ τ : D →+* Z, Isometry (τ.comp (algebraMap C D)) → Isometry τ)
    (hq : ∀ σ : D →ₐ[C] Z, IsClose σ.toRingHom) :
    ReflectsCloseness h.out := by
  intro τ hτ
  have nt := (iso τ hτ.isometry).norm_map_of_map_zero (map_zero τ)
  obtain ⟨d, hd, err⟩ := hτ
  obtain ⟨c, hc, e⟩ := IsClose.exists_uniform_bound hq
  obtain ⟨t, ht⟩ := Algebra.trace_surjective C D 1
  have hp : p.Prime := Fact.out
  have tend := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)).const_mul ‖t‖
  obtain ⟨n, hn⟩ := (tend.eventually_lt_const ((mul_zero _).trans_lt hd.1)).exists
  let q := p ^ n
  change ‖t‖ * c ^ q < d at hn
  have cont : Continuous (fun b : ℝ => b ^ q) := continuous_id.pow q
  obtain ⟨b, hb, hb₀, hbq⟩ := ((eventually_gt_nhds (show (0 : ℝ) < 1 from one_pos)).and
    ((cont.tendsto 1).eventually_const_lt (hd.2.trans_eq (one_pow q).symm))).exists_lt
  refine ⟨b, ⟨hb₀, hb⟩, fun x => ?_⟩
  let y := Algebra.trace C D (t * x ^ q)
  have e₁ : ‖(x : Z) ^ q - (y : Z)‖ ≤ d * ‖x‖ ^ q := by
    have tr : (∑ σ : D →ₐ[C] Z, σ t) = 1 := by rw [← trace_eq_sum_embeddings, ht, map_one]
    change ‖_ - algebraMap C Z (Algebra.trace C D _)‖ ≤ _
    rw [← one_mul ((x : Z) ^ q), ← tr, Finset.sum_mul, trace_eq_sum_embeddings,
      ← Finset.sum_sub_distrib]
    refine Ultrametric.sum (mul_nonneg hd.1.le (pow_nonneg (norm_nonneg _) _)) (fun σ _ => ?_)
    rw [map_mul, ← mul_sub, map_pow, norm_mul]
    have ht' : ‖σ t‖ = ‖t‖ := (hq σ).norm t
    rw [ht', norm_sub_rev]
    nth_rw 1 [← sub_pow_char_pow]
    rw [norm_pow]
    calc
      _ ≤ ‖t‖ * (c * ‖x‖) ^ q := by gcongr; exact e σ x
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; gcongr
  have ny := Ultrametric.norm_eq_of_le (x := (y : Z)) (y := (x : Z) ^ q) (by
    rw [norm_sub_rev, norm_pow]; exact e₁) hd.2
  rw [norm_pow] at ny
  apply le_of_pow_le_pow_left₀ (show q ≠ 0 from pow_ne_zero _ hp.ne_zero)
    (mul_nonneg hb₀.le (norm_nonneg _))
  rw [mul_pow, ← norm_pow]
  rw [sub_pow_char_pow, ← map_pow]
  refine le_trans (b := d * ‖x‖ ^ q) ?_
    (mul_le_mul_of_nonneg_right hbq.le (pow_nonneg (norm_nonneg _) _))
  refine Ultrametric.trans (y := τ (algebraMap C D y)) ?_
    (Ultrametric.trans (y := (y : Z)) ?_ ((norm_sub_rev ..).trans_le e₁))
  · rw [← map_sub, nt]
    exact e₁
  · exact (err y).trans_eq (congrArg (d * ·) ny)

end Galois

/-!
## Diagonal stability of the fixed field

For a subfield stable under diagonalization with an orthonormal p-basis, a close
embedding commutes with diagonalization up to eventual equality. Strict displacement
bounds the error by a factor less than one. Expansion in the p-basis improves each
bound to its p-th power. Countable intersection then forces the error to vanish.

Thus simultaneous fixed fields of countably many such embeddings are again stable
under diagonalization.
-/

open Ultraproduct Filter
open scoped Topology

local notation "U" => Filter.hyperfilter ℕ

variable {p : ℕ} [Fact p.Prime]
  {Z : Type*} [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
  {s : Saturation Z} {D : Subfield Z} {σ : D →+* Z}
  {ι : Type*} [Finite ι] {b : ι → D}

-- Contract the commutator error bound through a p-expansion.
private theorem error_sum
    (hb : IsOrthonormalPBasis p b) (hσ : IsClose σ)
    (a : (ι → Fin p) → D) (d : (ι → Fin p) → Z)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ e, ‖σ (a e) - d e‖ ≤ r * ‖a e‖) :
    ‖σ (pSum p b a) - pSum p (fun j => σ (b j)) d‖ ≤ r ^ p * ‖pSum p b a‖ := by
  rw [map_pSum, ← pSum_sub]
  refine norm_pSum_le (fun j => ((hσ.norm _).trans (hb.unit j)).le)
    (by positivity) fun e => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (h e) p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_norm_pSum hb.unit hb.bound a e) (by positivity)

private theorem error_bound
    (h : s.DiagonalStable D) (hb : IsOrthonormalPBasis p b)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : ∀ x, ‖σ x - (x : Z)‖ ≤ c * ‖x‖) (k : ℕ)
    (x : ℕ → D) {y z : (ℕ → ℕ) → Z}
    (hy : s.IsDiagonal (fun n => x n) y) (hz : s.IsDiagonal (fun n => σ (x n)) z) :
    ∀ᶠ i in s.filter, ∀ hi : y i ∈ D, ‖σ ⟨_, hi⟩ - z i‖ ≤ c ^ p ^ k * ‖y i‖ := by
  have hq : IsClose σ := ⟨_, hc, hσ⟩
  induction k generalizing x y z with
  | zero =>
    filter_upwards [(hz.sub hy).norm, hy.norm] with i hd hy' hi
    rw [pow_zero, pow_one]
    refine Ultrametric.trans (hσ ⟨_, hi⟩) ?_
    rw [norm_sub_rev]
    exact le_of_tendsto_of_tendsto hd (hy'.const_mul c) (Eventually.of_forall fun _ => hσ _)
  | succ k ih =>
    -- Diagonalize the coefficients and their images.
    let a n := hb.pBasis.coeff (x n)
    obtain ⟨r, hr⟩ := hy.bounded
    have ha e : EventuallyNormBounded U (fun n => (a n e : Z)) :=
      Saturation.DiagonalStable.bounded_of_pow (hr.mono fun n hn => (hb.coeff_bound _ _).trans hn)
    have ha' e : EventuallyNormBounded U (fun n => σ (a n e)) := by
      obtain ⟨u, hu⟩ := ha e
      exact ⟨u, hu.mono fun n hn => (hq.norm _).trans_le hn⟩
    choose v hv using fun e => s.exists_diagonal (ha e)
    choose w hw using fun e => s.exists_diagonal (ha' e)
    -- Get simultaneous expansions, use IH componentwise.
    have hy' := Saturation.IsDiagonal.pSum_const (fun j => (b j : Z)) (a := fun n e => a n e)
      (d := fun i e => v e i) hv
    have hz' := Saturation.IsDiagonal.pSum_const (fun j => σ (b j)) (a := fun n e => σ (a n e))
      (d := fun i e => w e i) hw
    have he (f : D →+* Z) (n) :
        f (x n) = pSum p (fun j => f (b j)) (fun e => f (a n e)) := by
      rw [← map_pSum, show pSum p b (a n) = x n from hb.pBasis.pSum_coeff _]
    filter_upwards [
      hy.eq hy' (Eventually.of_forall (he D.subtype)),
      hz.eq hz' (Eventually.of_forall (he σ)),
      eventually_all.mpr fun e =>
        h (hv e) (Eventually.of_forall fun n => (a n e).property),
      eventually_all.mpr fun e => ih (fun n => a n e) (hv e) (hw e)]
      with i hyi hzi hvi ih' hi
    let d e : D := ⟨_, hvi e⟩
    have hsum : D.subtype (pSum p b d) = y i := (map_pSum ..).trans hyi.symm
    change _ ≤ _ * ‖(⟨_, hi⟩ : D)‖
    rw [show (⟨_, hi⟩ : D) = _ from Subtype.ext hsum.symm, hzi, pow_succ p, pow_mul]
    exact error_sum hb hq d _ (pow_nonneg hc.1.le _) (fun e => ih' e _)

/-- Close embeddings commute with diagonalization up to eventual equality. -/
theorem IsClose.map_diagonal
    (h : s.DiagonalStable D) (hb : IsOrthonormalPBasis p b) (hσ : IsClose σ)
    (x : ℕ → D) {y z : (ℕ → ℕ) → Z}
    (hy : s.IsDiagonal (fun n => x n) y) (hz : s.IsDiagonal (fun n => σ (x n)) z) :
    ∀ᶠ i in s.filter, ∀ hi : y i ∈ D, σ ⟨_, hi⟩ = z i := by
  obtain ⟨c, hc, hσ⟩ := hσ
  filter_upwards [eventually_countable_forall.mpr fun k => error_bound h hb hc hσ k x hy hz]
    with i hi hi'
  have ht : Tendsto (fun k : ℕ => c ^ p ^ k * ‖y i‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).comp
        (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : 1 < p))).mul_const ‖y i‖
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto ht (Eventually.of_forall fun k => hi k hi')))

/-- The common fixed field of countably many close embeddings of a diagonally
stable field with an orthonormal p-basis is itself diagonally stable. -/
theorem diagonalStable_fixedField (h : s.DiagonalStable D) (hb : IsOrthonormalPBasis p b)
    {J : Type*} [Countable J] {f : J → D →+* Z} (hf : ∀ j, IsClose (f j))
    {C : Subfield Z} (hle : C ≤ D)
    (hC : ∀ x : D, (x : Z) ∈ C ↔ ∀ j, f j x = x) :
    s.DiagonalStable C := by
  refine Saturation.DiagonalStable.mk fun x y hy => ?_
  let a n := Subfield.inclusion hle (x n)
  have hy' (j) : s.IsDiagonal (fun n => f j (a n)) y := by
    exact (funext fun n => ((hC (a n)).mp (x n).property j).symm) ▸ hy
  filter_upwards [
    h hy (Eventually.of_forall fun n => (a n).property),
    eventually_countable_forall.mpr fun j => IsClose.map_diagonal h hb (hf j) a hy (hy' j)]
    with i hi hi' using (hC ⟨_, hi⟩).mpr fun j => hi' j hi

end MarkedEmbedding

/-!
## Descending chains of fixed fields

An admissible basis descends to the fixed field of a finite Galois-stable
subgroup of the marked automorphisms. A nontrivial marked embedding then
allows descent to a strictly smaller field.
-/

namespace DefectField

open OAI.LinearAlgebra MarkedEmbedding

universe u

variable {p n m : ℕ} {Z : Type u} [NormedField Z] {C D M : Subfield Z}

/-- A finite separable extension of a subfield that reflects closeness of embeddings. -/
def ReflectingExtension (C D : Subfield Z) : Prop :=
  ∃ h : Fact (C ≤ D), FiniteDimensional C D ∧ Algebra.IsSeparable C D ∧ ReflectsCloseness h.out

namespace ReflectingExtension

theorem refl (D : Subfield Z) : ReflectingExtension D D := by
  have : Fact (D ≤ D) := ⟨le_rfl⟩
  exact ⟨this, (IsLevel.refl D).finite,
    (IsLevel.refl D).galois.to_isSeparable, ReflectsCloseness.refl _⟩

theorem trans (h : ReflectingExtension C D) (h' : ReflectingExtension D M) : ReflectingExtension C M := by
  obtain ⟨l, _, _, q⟩ := h
  obtain ⟨l', _, _, q'⟩ := h'
  have : Fact (C ≤ M) := ⟨l.out.trans l'.out⟩
  exact ⟨this, .trans C D M, .trans C D M, q.trans q'⟩

end ReflectingExtension

variable [IsUltrametricDist Z] [IsAlgClosed Z]

private theorem exists_common_level [CompleteSpace D] {S : Set (D →+* Z)} (hs : S.Finite)
    (h : ∀ σ ∈ S, InLevel D σ) :
    ∃ (M : Subfield Z) (_ : Fact (D ≤ M)), IsLevel D M ∧ ∀ σ ∈ S, ∀ x, σ x ∈ M := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    have : Fact (D ≤ D) := ⟨le_rfl⟩
    exact ⟨D, this, IsLevel.refl _, by simp⟩
  | @insert σ S _ _ ih =>
    obtain ⟨M, _, hM, hm⟩ := ih (fun _ e => h _ (.inr e))
    obtain ⟨N, _, hN, hn⟩ := h σ (.inl rfl)
    obtain ⟨L, hl, hL, hm', hn'⟩ := hM.common hN
    refine ⟨L, hl, hL, ?_⟩
    rintro τ (rfl | e) x
    · exact hn' (hn x)
    · exact hm' (hm _ e x)

variable [Fact p.Prime] [CharP Z p] {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z}

/-- Realize any finite set of compatible marked embeddings in a finite Galois-stable
group whose restrictions all remain compatible. -/
theorem CompleteCoordinateBasis.exists_realizing_group (h : s.CompleteCoordinateBasis X D)
    (g : Unitriangular m D)
    {S : Set (D →+* Z)} (hs : S.Finite)
    (hc : ∀ σ ∈ S, MarkedEmbedding (s.coordinateRing X) σ ∧
      ‖Unitriangular.map σ g / Unitriangular.map D.subtype g‖ ≤ 1) :
    ∃ (M : Subfield Z) (_ : Fact (D ≤ M)) (H : Subgroup (M ≃+* M)),
      IsLevel D M ∧ Finite H ∧ IsGaloisStable D H ∧
        H ≤ automorphisms (s.coordinateRing X) M ∧
      (∀ f ∈ H, ‖Unitriangular.map
        (restrictAutomorphism D f) g / Unitriangular.map D.subtype g‖ ≤ 1) ∧
      S ⊆ restrictAutomorphism (M := M) D '' H := by
  have := h.sphericallyComplete
  obtain ⟨M, hle, hM, hm⟩ := exists_common_level hs (fun _ e => (hc _ e).1.level)
  obtain ⟨z, hz⟩ := h.exists_orthonormalPBasis
  have := hM.complete
  have := hM.finite
  have lift (σ : S) : ∃ f ∈ automorphisms (s.coordinateRing X) M, restrictAutomorphism D f =
      σ.val := by
    have hd := (hc _ σ.prop).1
    obtain ⟨f, q, e⟩ := hd.close.extend hle.out (hm _ σ.prop) hz.pBasis hz.bound
      (hM.isPBasis hz.pBasis) (hM.pMonomialBound hz.bound)
    exact ⟨f, ⟨q, fun x hx => Subtype.ext ((e ⟨x, h.coordinateRing_le hx⟩).trans (hd.fixed _ hx))⟩,
      RingHom.ext e⟩
  have := hs.to_subtype
  choose f hd e using lift
  obtain ⟨H, hle', fin, gal, le, gap⟩ :=
    automorphisms.exists_finite_galoisStable h.coordinateRing_le hM.isometry (hM.isPBasis h.pBasis)
    (s.mem_coordinateRing X) (Set.finite_range f) (Set.forall_mem_range.mpr hd) g
    (Set.forall_mem_range.mpr fun σ => by rw [e]; exact (hc _ σ.prop).2)
  exact ⟨M, hle, H, hM, fin, gal, le, gap,
    fun σ hs => ⟨_, hle' ⟨_, rfl⟩, e ⟨σ, hs⟩⟩⟩

variable [CompleteSpace Z]

/-- The basis descends to the fixed field. The embeddings over that field
are precisely the restrictions of the group elements. -/
theorem AdmissibleBasis.exists_fixed_field (h : s.AdmissibleBasis X D)
    [Fact (D ≤ M)] (hm : IsLevel D M)
    {H : Subgroup (M ≃+* M)} [Finite H] (hg : IsGaloisStable D H)
    (hd : H ≤ automorphisms (s.coordinateRing X) M) :
    ∃ (C : Subfield Z) (hc : Fact (C ≤ D)),
      FiniteDimensional C D ∧ Algebra.IsSeparable C D ∧ ReflectsCloseness hc.out ∧
      s.AdmissibleBasis X C ∧
      ∀ σ : D →+* Z, (∀ x : C, σ (algebraMap C D x) = x) ↔
        σ ∈ restrictAutomorphism (M := M) D '' H := by
  have := hm.finite
  have := hm.galois
  obtain ⟨C, hc, fin, sep, mem, emb⟩ := hg.exists_fixed_field
  have fixed (x : D) : (x : Z) ∈ C ↔ ∀ f : H, restrictAutomorphism D f.val x = x :=
    (mem x).trans ⟨fun a f => congrArg Subtype.val (a _ f.prop),
      fun a f hf => Subtype.ext (a ⟨f, hf⟩)⟩
  have markedEmbedding (f : H) := automorphisms.restrict (hd f.prop) hm
  obtain ⟨z, hz⟩ := h.exists_orthonormalPBasis
  have hC := h.of_finite_extension
    (diagonalStable_fixedField h.diagonalStable hz (fun f => (markedEmbedding f).close) hc.out fixed)
    (fun x hx => (fixed ⟨x, h.coordinateRing_le hx⟩).mpr fun f => (markedEmbedding f).fixed _ hx)
  have := hC.sphericallyComplete
  have factors (τ : D →ₐ[C] Z) : τ.toRingHom ∈ restrictAutomorphism (M := M) D '' H := by
    obtain ⟨f, hf, he⟩ := emb τ
    exact ⟨f, hf, (RingHom.ext he).symm⟩
  refine ⟨C, hc, fin, sep, .of_embeddings p (isometry_of_isometry_comp C) (fun τ => ?_),
    hC, fun σ => ⟨fun e => factors ⟨σ, e⟩, ?_⟩⟩
  · obtain ⟨f, hf, e⟩ := factors τ
    exact e ▸ (markedEmbedding ⟨f, hf⟩).close
  · rintro ⟨f, hf, rfl⟩ x
    exact (fixed _).mp x.prop ⟨f, hf⟩

/-- Given a nontrivial marked embedding, pass to a proper subfield with the same admissible basis. -/
theorem AdmissibleBasis.exists_strict_subfield (h : s.AdmissibleBasis X D)
    (hne : ¬ IsRigid (s.coordinateRing X) D) :
    ∃ C < D, s.AdmissibleBasis X C ∧ ReflectingExtension C D := by
  unfold IsRigid at hne
  push Not at hne
  obtain ⟨σ, hd, hn⟩ := hne
  obtain ⟨M, _, H, hm, _, hg, hH, -, he⟩ :=
    h.exists_realizing_group (1 : Unitriangular 0 D) (Set.finite_singleton σ) (by simpa using hd)
  obtain ⟨C, hc, fin, sep, q, hC, emb⟩ := h.exists_fixed_field hm hg hH
  refine ⟨C, lt_of_le_not_ge hc.out fun le => hn (RingHom.ext fun x => ?_), hC, hc, fin, sep, q⟩
  exact (emb σ).mpr (he rfl) ⟨x, le x.prop⟩

/-- If every admissible basis has a nonidentity marked embedding, repeated passage
to the fixed field gives a strictly descending chain of subfields. -/
theorem AdmissibleBasis.exists_descending_chain (h : s.AdmissibleBasis X D)
    (hn : ∀ C, s.AdmissibleBasis X C → ¬ IsRigid (s.coordinateRing X) C) :
    ∃ C : ℕ → Subfield Z, StrictAnti C ∧
      (∀ i, s.AdmissibleBasis X (C i)) ∧ ∀ i, ReflectingExtension (C i) D := by
  let S := {C // s.AdmissibleBasis X C ∧ ReflectingExtension C D}
  have step (x : S) : ∃ y : S, y < x := by
    obtain ⟨y, hy, yc, yq⟩ := x.prop.1.exists_strict_subfield (hn _ x.prop.1)
    exact ⟨⟨y, yc, yq.trans x.prop.2⟩, hy⟩
  choose f hf using step
  let xs : ℕ → S := Nat.rec ⟨D, h, .refl D⟩ (fun _ => f)
  exact ⟨fun i => (xs i).val, strictAnti_nat_of_succ_lt (fun i => hf (xs i)),
    fun i => (xs i).prop.1, fun i => (xs i).prop.2⟩

end DefectField

end OAI.AlgebraicGeometry.Resolution.Arcs
