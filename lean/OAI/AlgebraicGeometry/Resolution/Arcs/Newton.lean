module

public import OAI.AlgebraicGeometry.Resolution.Arcs.CartierFrame
public import OAI.Analysis.Nonarchimedean.BoundedSeries.Extension
public import OAI.Analysis.Nonarchimedean.BoundedSeries.Filtration
public import OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring
public import OAI.RingTheory.Frobenius.NormedLift
import OAI.RingTheory.Frobenius.PowerSeries

/-!
# Newton improvement for Cartier frames

Given a motion of the base field and an integral frame ratio, we construct a
commutative square of motions on the base field and the completed compositum.
In the lifted frame the constant p-basis elements are integral linear
combinations of the lifted vectors.

* `improvesFiltration` uses the Plücker equations and denominator-cleared
  Cartier relations to pass from one subring in a filtration to the next.
* `nonempty_formalSquare` supplies the coefficient transport and the lifted
  vectors used in this argument.
* `FormalSquare.dist_lt_one_and_mem` transfers strict displacement and
  membership in a Tate subring from the compositum to the base field.

The frame ratio criterion applies these results to the jet and tube
filtrations on bounded series.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Newton

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean BoundedSeries Reduction Plucker
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

/-! ## Integral forms and filtration steps -/

section IntegralForms

variable {D : Type*} [NormedField D] [IsUltrametricDist D]
variable {n : ℕ}

section Words

variable {R : Type*} [CommRing R]
variable (φ : D →+* R) (Y : Fin n → R)

/-- Values of integral forms in the letters `Y` over `φ`, in degree ≤ `d`. -/
def integralForms (d : ℕ) : AddSubgroup R where
  carrier := { x | ∃ f : Word n d → D, (∀ w, ‖f w‖ ≤ 1) ∧
    x = ∑ w, φ (f w) * word Y w }
  zero_mem' := ⟨fun _ => 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun w => f w + g w, fun w => Ultrametric.add (hf w) (hg w), by
      simp only [map_add, add_mul, Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun w => - f w, fun w => (norm_neg _).trans_le (hf w), by simp⟩

private lemma forms_word {d} (w : Word n d) {a} (ha : ‖a‖ ≤ 1) :
    φ a * word Y w ∈ integralForms φ Y d := by
  refine ⟨fun v => if v = w then a else 0, fun v => ?_, ?_⟩ <;> dsimp only
  · split <;> simp [ha]
  · rw [Finset.sum_eq_single w]
    · rw [ite_eq_left rfl]
    · intro v _ hv
      rw [ite_eq_right hv, map_zero, zero_mul]
    · simp

private lemma forms_const (d) {a} (ha : ‖a‖ ≤ 1) : φ a ∈ integralForms φ Y d := by
  simpa [word, letter] using forms_word φ Y (d := d) (fun _ => none) ha

private lemma forms_one (d) : (1 : R) ∈ integralForms φ Y d :=
  map_one φ ▸ forms_const φ Y d norm_one.le

private lemma forms_var (i) : Y i ∈ integralForms φ Y 1 := by
  simpa [word, letter] using forms_word φ Y (d := 1) (fun _ => some i) norm_one.le

variable {φ Y}

private lemma forms_mul {d e x y} (hx : x ∈ integralForms φ Y d) (hy : y ∈ integralForms φ Y e) :
    x * y ∈ integralForms φ Y (d + e) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  rw [Finset.sum_mul]
  apply sum_mem
  intro i _
  rw [Finset.mul_sum]
  apply sum_mem
  intro j _
  rw [mul_mul_mul_comm]
  have := forms_word φ Y (Fin.append i j) (norm_mul_le_of_left (hf i) (hg j))
  rw [map_mul, word, Fin.prod_univ_add] at this
  simpa only [word, Fin.append_left, Fin.append_right] using this

private lemma forms_mono {d e} (h : d ≤ e) : integralForms φ Y d ≤ integralForms φ Y e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  simpa only [mul_one] using forms_mul hx (forms_one φ Y j)

private lemma forms_pow {x} (hx : x ∈ integralForms φ Y 1) (k : ℕ) :
    x ^ k ∈ integralForms φ Y k := by
  induction k with
  | zero => rw [pow_zero]; exact forms_one ..
  | succ k ih => rw [pow_succ]; exact forms_mul ih hx

private lemma forms_prod {ι : Type*} {d} {x : ι → R} (hx : ∀ i, x i ∈ integralForms φ Y d) (s : Finset ι) :
    ∏ i ∈ s, x i ∈ integralForms φ Y (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact forms_one ..
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul,
      add_comm (_ * d)]
    exact forms_mul (hx i) ih

private lemma forms_lin {a : Fin n → D} (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∑ i, φ (a i) * Y i ∈ integralForms φ Y 1 :=
  sum_mem fun i _ => forms_mul (forms_const φ Y 0 (ha i)) (forms_var φ Y i)

private lemma forms_le (T : Subring R) (hφ : ∀ x, ‖x‖ ≤ 1 → φ x ∈ T) (hY : ∀ i, Y i ∈ T)
    {d x} (hx : x ∈ integralForms φ Y d) : x ∈ T := by
  obtain ⟨f, hf, rfl⟩ := hx
  have hl : ∀ i, letter Y i ∈ T
    | none => T.one_mem
    | some i => hY i
  exact sum_mem fun w _ => T.mul_mem (hφ _ (hf w)) (prod_mem fun i _ => hl _)

end Words

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- Move `x` down a step by a denominator-cleared Cartier relation. The
selected basis `b` is used as a tuple of *constants*: these series are
themselves assumed to be values of integral linear forms. -/
private lemma lift_cartier_relation
    {T S : Subring (BoundedSeries L)} (h : FiltrationStep T S)
    {k p d : ℕ} [Fact p.Prime] [CharP L p] (hd : k * p + p + 1 ≤ d)
    {φ : D →+* BoundedSeries L} {Y : Fin n → BoundedSeries L}
    (hT : ∀ x ∈ integralForms φ Y 1, x ∈ T)
    (hrel : ∀ x ∈ integralForms φ Y d, constantCoeff x = 0 → x ∈ S)
    (b : Fin k → L) (hb : ∀ i, C (b i) ∈ integralForms φ Y 1)
    {x} (hx : x ∈ integralForms φ Y 1)
    {J} (hJ : J ∈ integralForms φ Y 1) (hJ0 : ‖constantCoeff J‖ = 1)
    {R : (Fin k → Fin p) → BoundedSeries L} (hR : ∀ i, R i ∈ integralForms φ Y 1)
    (he : constantCoeff J ^ p * constantCoeff x =
      ∑ i, (∏ j, b j ^ (i j).val) * constantCoeff (R i) ^ p) :
    x ∈ S := by
  let f := ∑ i : Fin k → Fin p, (∏ j, C (b j) ^ (i j).val) * R i ^ p
  have he' : constantCoeff (J ^ p * x - f) = 0 := by
    simp [f, he]
  have hf : f ∈ integralForms φ Y d := by
    apply sum_mem
    intro i _
    refine forms_mono ?_ (forms_mul
      (forms_prod (fun j => forms_mono (i j).isLt.le (forms_pow (hb j) _)) _)
      (forms_pow (hR i) _))
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.le_succ _).trans hd
  have hf' : f ∈ S := sum_mem fun i _ =>
    S.mul_mem (prod_mem fun j _ => S.pow_mem (h.const (by simpa using h.norm (hT _ (hb j)))) _)
      (h.pow_mem p (hT _ (hR i)))
  refine h.mem_of_pow_mul_mem p (hT _ hJ) hJ0 (hT _ hx) ?_
  rw [← sub_add_cancel (J ^ p * x) f]
  refine S.add_mem (hrel _ (sub_mem ?_ hf) he') hf'
  exact forms_mono (by omega) (forms_mul (forms_pow hJ _) hx)

section Relations

open Function

variable {K L : Type u} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]
  {d r : ℕ} {ι : Type}
  {inclusion : K →+* L} {w : Coordinate n d r ι → K} {Y : Fin n → L}
  {φ : K →+* BoundedSeries L} {w' : Coordinate n d r ι → BoundedSeries L} {Y' : Fin n → BoundedSeries L}

/-- Value at `Y'` of a relation at `Y`: by Plücker coordinates, we can
rewrite it as a combination of the errors `φ (w i) - w' i`. -/
private lemma relation_mem (hf : SpansRelations w inclusion Y) (he : SatisfiesEquations w' Y')
    (hφ : ∀ x, constantCoeff (φ x) = inclusion x)
    (hY : constantCoeff ∘ Y' = Y)
    {T S : Subring (BoundedSeries L)}
    (hφT : ∀ x, ‖x‖ ≤ 1 → φ x ∈ T)
    (hYT : ∀ i, Y' i ∈ T)
    (herr : ∀ i, ∀ t ∈ T, (φ (w i) - w' i) * t ∈ S)
    (x) (hx : x ∈ integralForms φ Y' d) (hx0 : constantCoeff x = 0) : x ∈ S := by
  obtain ⟨f, hfn, rfl⟩ := hx
  have hf0 : ∑ a, inclusion (f a) * word Y a = 0 := by
    have hw (a : Word n d) : constantCoeff (word Y' a) = word Y a := by
      rw [← hY]
      exact map_word constantCoeff.toRingHom Y' a
    simpa only [map_sum, map_mul, hφ, hw] using hx0
  obtain ⟨s, hu, hm⟩ := hf
  let c j := (w (.inl s))⁻¹ * f (s j)
  have heq a : f a = ∑ j, c j * w (.inl (update s j a)) := by
    simp only [c, mul_assoc, ← Finset.mul_sum, ← hm f hf0 a]
    exact (inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)) _).symm
  simp_rw [heq, map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply sum_mem
  intro j _
  rw [← Finset.mul_sum, ← sub_zero (∑ _, _), ← he s j, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply sum_mem
  intro a _
  rw [← sub_mul, mul_left_comm]
  refine herr _ _ (T.mul_mem (hφT _ (by simpa [c, hu] using hfn (s j))) (prod_mem ?_))
  intro i _
  cases a i
  · exact T.one_mem
  · exact hYT _

end Relations
end IntegralForms

variable {p n : ℕ}
  {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  {s : DefectField p n Z} {ι : Type} {X : ι → Z} {D : Subfield Z}

local notation "L" => s.completedField D

/-- Suppose the lifted vectors satisfy the Plücker equations with errors of
norm at most `r` in the frame data, and their integral linear forms contain
the constant p-basis. If multiplication by these errors takes each filtration
step into the next, so do the lifted vectors and images of integral constants. -/
theorem improvesFiltration [Fact p.Prime] [CharP Z p] (P : CartierFrame s X D)
    {β : BoundedSeries D →+*₁ BoundedSeries L} (hβ : ∀ x, constantCoeff (β (C x)) = s.inclusion D x)
    {Y' : Fin P.size → BoundedSeries L} (hY : ∀ i, constantCoeff (Y' i) = P.vectors i)
    (hb : ∀ i, C (P.axis i) ∈ integralForms (β.comp C).toRingHom Y' 1)
    {w' : Coordinate P.size P.degree P.rank (Fin s.residueRank) → BoundedSeries D}
    (he : SatisfiesEquations (β ∘ w') Y')
    {A : Subring (BoundedSeries D)} {r : ℝ}
    (herr : ∀ i, C (P.data i) - w' i ∈ A)
    (hnorm : ∀ i, ‖C (P.data i) - w' i‖ ≤ r) :
    ImprovesFiltration A β Y' r := by
  intro T S h hsmall hβT hYT
  let φ := (β.comp C).toRingHom
  let V := Submodule.span D (Set.range P.vectors)
  let F := integralForms φ Y' 1
  have hlift y (hy : y ∈ V) (hn : ‖y‖ ≤ 1) : ∃ x ∈ F, constantCoeff x = y := by
    obtain ⟨c, hc, hc'⟩ := P.exists_integral_coordinates y hy hn
    refine ⟨_, forms_lin hc', ?_⟩
    simp [φ, hβ, hY, hc]
  have hT : ∀ x ∈ F, x ∈ T :=
    fun _ hx => forms_le T (φ := φ) hβT hYT hx
  have hs x (hx : x ∈ F) (hx0 : constantCoeff x ∈ V) : x ∈ S := by
    obtain ⟨j, l, hj, hj', hl, hl', hjl⟩ :=
      P.cartier _ hx0 ((constantCoeff.norm_le _).trans (h.norm (hT _ hx)))
    obtain ⟨J, hJ, rfl⟩ := hlift j hj hj'.le
    choose R hR hR0 using fun i => hlift _ (hl i) (hl' i)
    refine lift_cartier_relation h P.degree_ge hT ?_ P.axis hb hx hJ hj' hR (by simp only [hR0]; exact hjl)
    refine relation_mem P.spansRelations he hβ (funext hY) hβT hYT ?_
    intro i
    change ∀ t ∈ T, (β (C (P.data i)) - β (w' i)) * t ∈ S
    rw [← map_sub]
    exact hsmall _ (herr i) (hnorm i)
  constructor
  · intro x hx
    exact hs _ (forms_const _ _ _ hx) (by rw [hβ]; exact P.inclusion_mem_span x)
  · intro i
    exact hs _ (forms_var _ _ _) (by rw [hY]; exact P.vectors_mem_span i)

/-!
## Constructing the formal square

Given a based motion `τ` over the base field `D` and an integral frame
ratio `v` based at one, we can transport it to a based motion `χ` on
the compositum `L`, allowing a change of coefficients `β`:

    D --- τ ---> bounded series over D
    |                   | β
    v                   v
    L --- χ ---> bounded series over L

First invert the extension of `τ` to bounded series. A second change of
coefficients sends the lifted p-basis elements to constant series. In the
frame rotated back by `β(v)`, these constants are then values of integral
linear forms, as required by `improvesFiltration`.
-/

/-- The contractive inclusion of the base field in the completed compositum. -/
def compositumEmbedding (s : DefectField p n Z) (D : Subfield Z) : D →+*₁ s.completedField D :=
  ⟨s.inclusion D, fun _ => le_rfl⟩

/-- The coefficient transport `β` and the motion `χ` on the compositum close the
square. The lifted vectors satisfy the frame relation, and their integral linear
forms over the transported coefficients contain the constant p-basis elements. -/
structure FormalSquare (P : CartierFrame s X D) (τ : D →+*₁ BoundedSeries D)
    (v : Unitriangular P.size (BoundedSeries D)) where
  transport : BoundedSeries D →+*₁ BoundedSeries L
  motion : L →+*₁ BoundedSeries L
  vectors : Fin P.size → BoundedSeries L
  constantCoeff_transport : ∀ x, constantCoeff (transport (C x)) = s.inclusion D x
  transport_X : transport BoundedSeries.X = BoundedSeries.X
  constantCoeff_motion : ∀ x, constantCoeff (motion x) = x
  commute : ∀ x, transport (τ x) = motion (s.inclusion D x)
  constantCoeff_vectors : ∀ i, constantCoeff (vectors i) = P.vectors i
  norm_vectors_le_one : ‖vectors‖ ≤ 1
  frame : (Unitriangular.map transport.toRingHom v).actVec vectors = motion ∘ P.vectors
  basis : ∀ i, C (P.axis i) ∈ integralForms (transport.comp C).toRingHom vectors 1

section OverField
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem exists_inverse_extend (τ : K →+*₁ BoundedSeries K) (h : ∀ x, constantCoeff (τ x) = x) :
    ∃ g : BoundedSeries K →+*₁ BoundedSeries K,
      Function.LeftInverse g (extend τ) ∧ Function.RightInverse g (extend τ) ∧
      (∀ x, constantCoeff (g x) = constantCoeff x) ∧ g BoundedSeries.X = BoundedSeries.X ∧
      ∀ x, g (τ x) = C x := by
  obtain ⟨g, hl, hr⟩ := exists_inverse_of_based (extend τ) (by simpa) (extend_X τ)
  exact ⟨g, hl, hr,
    fun x => by simpa [h] using congrArg constantCoeff (hr x),
    by simpa using hl BoundedSeries.X, fun x => by simpa using hl (C x)⟩

private lemma straighten [Fact p.Prime] [CharP K p]
    {b : Fin n → K} (hb : IsOrthonormalPBasis p b) (z : Fin n → BoundedSeries K)
    (h0 : ∀ i, constantCoeff (z i) = b i) (hn : ∀ i, ‖z i‖ ≤ 1) :
    ∃ g : BoundedSeries K →+*₁ BoundedSeries K,
      (∀ x, constantCoeff (g x) = constantCoeff x) ∧
      g BoundedSeries.X = BoundedSeries.X ∧ ∀ i, g (z i) = C (b i) := by
  obtain ⟨τ, hτ0, hτ⟩ := hb.pBasis.exists_boundedSeries hb.bound (.id K) z h0 fun i =>
    (hn i).trans (hb.unit i).ge
  obtain ⟨g, -, -, h0, hX, h⟩ := exists_inverse_extend τ hτ0
  exact ⟨g, h0, hX, fun i => by rw [← hτ i, h]⟩

end OverField

/-- Postcomposition on finite vectors preserves integrality. -/
lemma norm_comp_le_one {R S κ : Type*} [NormedCommRing R] [NormedCommRing S] [Fintype κ]
    (φ : R →+*₁ S) {x : κ → R} (hx : ‖x‖ ≤ 1) : ‖φ ∘ x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (φ.norm_le _).trans ((norm_le_pi_norm x i).trans hx)

private lemma norm_vectors_le_one (P : CartierFrame s X D) : ‖P.vectors‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (P.orthonormal.norm_eq_one i).le

variable [Fact p.Prime] [CharP Z p]

/-- A motion based at the identity and an integral ratio based at one
admit a formal square whose lifted frame represents the constant p-basis. -/
theorem nonempty_formalSquare (P : CartierFrame s X D)
    (τ : D →+*₁ BoundedSeries D) (hτ : ∀ x, constantCoeff (τ x) = x)
    (v : Unitriangular P.size (BoundedSeries D))
    (hv0 : Unitriangular.map constantCoeff.toRingHom v = 1) (hv : ‖v‖ ≤ 1) :
    Nonempty (FormalSquare P τ v) := by
  obtain ⟨t, -, -, ht0, htX, ht⟩ := exists_inverse_extend τ hτ
  let ρ := (BoundedSeries.map (compositumEmbedding s D)).comp t
  have hρ0 r : constantCoeff (ρ r) = s.inclusion D (constantCoeff r) := by
    rw [ContractiveHom.comp_apply, constantCoeff_map, ht0]
    rfl
  let M := Unitriangular.map ρ.toRingHom v
  have hM : Unitriangular.map constantCoeff.toRingHom M = 1 := calc
    _ = Unitriangular.map (s.inclusion D) (Unitriangular.map constantCoeff.toRingHom v) :=
      Unitriangular.ext fun _ _ => hρ0 _
    _ = 1 := by rw [hv0, map_one]
  let y := M⁻¹.actVec (C ∘ P.vectors)
  have hy : ‖y‖ ≤ 1 := Unitriangular.norm_actVec_le_one
    ((Unitriangular.norm_inv _).trans_le ((Unitriangular.norm_map_le ..).trans hv))
    (norm_comp_le_one C (norm_vectors_le_one P))
  have hy0 : constantCoeff.toRingHom ∘ y = P.vectors := by
    rw [← Unitriangular.actVec_map, map_inv, hM, inv_one, Unitriangular.actVec_one]
    exact funext fun _ => constantCoeff_C _
  have hy0' i : constantCoeff (y i) = P.vectors i := congrFun hy0 i

  -- Lift each p-basis element as a linear combination in this frame.
  choose c hc hc' using fun i => P.exists_integral_coordinates _ (P.axis_mem_span i) (P.pBasis.unit i).le
  let z i := ∑ j, ρ (C (c i j)) * y j
  have hz0 i : constantCoeff (z i) = P.axis i := by simp [z, hρ0, hy0', hc]
  have hz i : ‖z i‖ ≤ 1 := Ultrametric.sum zero_le_one fun j _ =>
    norm_mul_le_of_left (((ρ.comp C).norm_le _).trans (hc' i j)) ((norm_le_pi_norm y j).trans hy)

  obtain ⟨g, hg0, hgX, hg⟩ := straighten P.pBasis z hz0 hz
  refine ⟨{
    transport := g.comp ρ
    motion := g.comp C
    vectors := g ∘ y
    constantCoeff_transport := by simp [hg0, hρ0]
    transport_X := by simp [ρ, htX, hgX]
    constantCoeff_motion := by simp [hg0]
    commute := ?_
    constantCoeff_vectors := by simp [hg0, hy0']
    norm_vectors_le_one := norm_comp_le_one g hy
    frame := ?_
    basis := ?_
  }⟩
  · intro x
    rw [ContractiveHom.comp_apply, ContractiveHom.comp_apply, ht, map_C]
    rfl
  · rw [Unitriangular.map_normNonincreasing_comp]
    change (Unitriangular.map g.toRingHom M).actVec (g.toRingHom ∘ y) = _
    rw [Unitriangular.actVec_map, ← Unitriangular.actVec_mul, mul_inv_cancel, Unitriangular.actVec_one]
    rfl
  · intro i
    rw [← hg i]
    simp only [z, map_sum, map_mul]
    exact forms_lin (hc' i)

namespace FormalSquare

variable {P : CartierFrame s X D} {τ : D →+*₁ BoundedSeries D} {v : Unitriangular P.size (BoundedSeries D)}

/-- The original motion has displacement below one and takes values in
`A` if the lifted motion and coefficient transport have the corresponding
bounds over `B` and the coefficient embedding reflects membership. -/
theorem dist_lt_one_and_mem (q : FormalSquare P τ v) (hτ : ∀ x, constantCoeff (τ x) = x)
    {A : Subring (BoundedSeries D)} {B : Subring (BoundedSeries L)}
    (hA : IsTateSubring p A) (hB : IsTateSubring p B)
    (href : ∀ x, BoundedSeries.map (compositumEmbedding s D) x ∈ B → x ∈ A)
    (hdβ : dist q.transport (BoundedSeries.map (compositumEmbedding s D)) < 1) (hβ : ∀ x ∈ A, q.transport x ∈ B)
    (hdχ : dist q.motion C < 1) (hχ : ∀ x, q.motion x ∈ B) (hs : PreservesScales (extend q.motion)) :
    dist τ C < 1 ∧ ∀ x, τ x ∈ A := by
  let i := BoundedSeries.map (compositumEmbedding s D)
  let f := extend q.motion
  have hi : Isometry i := MvBoundedSeries.isometry_map (compositumEmbedding s D).isometry
  have hfd : dist f (.id _) < 1 := by rwa [← extend_id, dist_extend]
  have he : q.transport.comp (extend τ) = f.comp i := by
    apply hom_ext_of_constantCoeff
    · simp [q.transport_X]
    · intro x
      simpa [f, i, show compositumEmbedding s D x = s.inclusion D x from rfl] using q.commute x
    · simp [q.transport_X, f, i]
  have hd : dist (extend τ) (.id _) < 1 := by
    rw [← ContractiveHom.dist_postcomp hi]
    apply (IsUltrametricDist.dist_triangle_max _ (q.transport.comp (extend τ)) _).trans_lt
    rw [max_lt_iff]
    constructor
    · rw [dist_comm]
      exact (ContractiveHom.dist_precomp_le ..).trans_lt hdβ
    · rw [he]
      exact (i.dist_precomp_le f (.id _)).trans_lt hfd
  refine ⟨by rwa [← dist_extend, extend_id], fun x => ?_⟩
  -- Pull back through the converse of two strict perturbations.
  obtain ⟨g, -, hgr, -, -, hgτ⟩ := exists_inverse_extend τ hτ
  have hgd : dist g (.id _) < 1 := by
    rw [dist_comm, ← show (extend τ).comp g = .id _ from ContractiveHom.ext hgr]
    exact (g.dist_precomp_le (extend τ) (.id _)).trans_lt hd
  have hg y (hy : y ∈ A) : g y ∈ A := by
    refine href _ (mem_of_map_mem_of_dist_lt_one hB.closed hfd
      (hB.preserved hs hfd (extend_X _) (by simpa only [f, extend_C])) _ ?_)
    change (f.comp i) _ ∈ B
    rw [← he, ContractiveHom.comp_apply, hgr]
    exact hβ y hy
  exact mem_of_map_mem_of_dist_lt_one hA.closed hgd hg _ (by rw [hgτ]; exact hA.const x)

end FormalSquare

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma constant_on_base (τ : D →+*₁ BoundedSeries K) (h : s.ground ≤ D) (x : s.ground) :
    ∃ c, τ (Subfield.inclusion h x) = C c := by
  let := s.perfect
  refine ⟨constantCoeff (τ (Subfield.inclusion h x)), toPowerSeries_injective ?_⟩
  rw [toPowerSeries_C]
  exact powerSeries_apply_of_perfect p (Subfield.inclusion h) (toPowerSeries.comp τ.toRingHom) x

lemma preservesScales (h : s.ground ≤ D) (β : BoundedSeries D →+*₁ BoundedSeries K) : PreservesScales β := by
  intro r hr
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) r hr
  exact ⟨Subfield.inclusion h x, hx, constant_on_base (β.comp C) h x⟩

end OAI.AlgebraicGeometry.Resolution.Arcs.Newton
