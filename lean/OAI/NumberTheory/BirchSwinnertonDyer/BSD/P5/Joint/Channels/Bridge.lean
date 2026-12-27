module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Equalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Mask
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-!
# Cutting by number fields

Algebra step: given a rational algebra realized faithfully as complex
matrices with rational traces, choose a maximal Palette — maximal
product of number fields optimally cutting the identity into embedding
channels. In any quotient of the complexification, any idempotent is
conjugate to a sum of such channels (`Palette.spans`).

We prove this Wedderburn-like fact directly, avoiding any
finite-dimensionality or semisimplicity hypothesis.

* Optimality over ℚ makes the Palette maximal reduced even after
  adjoining any commuting element then reducing (lift by étaleness;
  representation gives dimension bound + integrality).
* Thus in a channel corner, elements are scalar plus nilpotent,
  even after complexification. Indeed the condition is polynomial
  (using normalized trace for the scalar; bounded nil index), so
  check it on the rational form of the *centralizer*.
* Elementary elimination: pivot the idempotent or its complement,
  adding a channel to those already diagonal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Channels

open scoped TensorProduct

universe u v
variable {A : Type u} [Ring A] [Algebra ℚ A]
variable {D : Type v} [Ring D] [Algebra ℚ D] [Algebra ℂ D]

structure Palette (A : Type u) [Ring A] [Algebra ℚ A] where
  J : Type u
  [fin : Fintype J]
  K : J → Type u
  [field : ∀ j, Field (K j)]
  [nf : ∀ j, NumberField (K j)]
  paint : (∀ j, K j) →ₐ[ℚ] A

namespace Palette

attribute [instance] fin field nf

variable (P : Palette A)

abbrev R := ∀ j, P.K j

open scoped Classical in
/-- The action of a number field on a corner, with extra ℚ for the remainder. -/
def stripe (j : P.J) : P.K j × ℚ →ₐ[ℚ] P.R :=
  AlgHom.pi (fun i =>
    if h : i = j then h ▸ AlgHom.fst .. else (Algebra.ofId ..).comp (AlgHom.snd ..))

def edge (j : P.J) : P.R := P.stripe j (1, 0)

def corner (j : P.J) := P.paint.comp (P.stripe j)

abbrev Color := (j : P.J) × E (P.K j)

def channel (f : A →ₐ[ℚ] D) (c : P.Color) : D :=
  split (f.comp (P.corner c.1)) (projector c.2)

/-- Every idempotent is conjugate to a sum of Palette channels. -/
def Spans (f : A →ₐ[ℚ] D) : Prop :=
  ∀ b : D, IsIdempotentElem b →
    ∃ s : Finset P.Color, IsConj b (∑ c ∈ s, P.channel f c)

lemma channel_idem (f : A →ₐ[ℚ] D) (c : P.Color) :
    IsIdempotentElem (P.channel f c) :=
  (proj_idem _).map _

open scoped Classical in
lemma edge_eq (j : P.J) : P.edge j = Pi.single j 1 := by
  ext i
  obtain rfl | h := eq_or_ne i j
  · simp [edge, stripe]
  · simp [edge, stripe, h]

lemma edge_mul (x : P.R) (j : P.J) :
    P.edge j * x = P.stripe j (x j, 0) := by
  ext i
  obtain rfl | h := eq_or_ne i j
  · simp [edge, stripe]
  · simp [edge, stripe, h]

variable (f : A →ₐ[ℚ] D)

lemma channel_local (j : P.J) (i : E (P.K j)) (x : P.K j) :
    f (P.corner j (x, 0)) * P.channel f ⟨j, i⟩ = i x • P.channel f ⟨j, i⟩ ∧
    P.channel f ⟨j, i⟩ * f (P.corner j (x, 0)) = i x • P.channel f ⟨j, i⟩ := by
  rw [← AlgHom.comp_apply, ← split_rat, channel, ← map_mul, ← map_mul, ← map_smul]
  rw [mul_comm (projector _)]
  rw [and_self]
  congr 1
  apply Prod.ext
  · classical
    ext j : 1
    simp [projector, Pi.single_apply, mul_ite]
    split <;> simp_all
  · simp [projector]

lemma weight (x : P.R) (c : P.Color) :
    f (P.paint x) * P.channel f c = c.2 (x c.1) • P.channel f c ∧
    P.channel f c * f (P.paint x) = c.2 (x c.1) • P.channel f c := by
  rcases c with ⟨j, i⟩
  have h := P.channel_local f j i 1
  rw [map_one, one_smul] at h
  constructor
  · conv_lhs => rw [← h.1]
    rw [← mul_assoc, ← map_mul, corner, AlgHom.comp_apply, ← map_mul,
      mul_comm x, ← edge, edge_mul]
    exact (P.channel_local f j i (x j)).1
  · conv_lhs => rw [← h.2]
    rw [mul_assoc, ← map_mul, corner, AlgHom.comp_apply, ← map_mul,
      ← edge, edge_mul]
    exact (P.channel_local f j i (x j)).2

lemma sum_channel (j : P.J) :
    ∑ i : E (P.K j), P.channel f ⟨j, i⟩ = f (P.corner j (1, 0)) := by
  rw [← AlgHom.comp_apply, ringlet_resolve]
  simp only [map_one,one_smul]; rfl

lemma sum_edge : ∑ j, P.edge j = 1 := by
  classical
  ext
  simp [edge_eq]

lemma complete : CompleteOrthogonalIdempotents (P.channel f) where
  idem := P.channel_idem f
  ortho := by
    classical
    rintro ⟨j, i⟩ ⟨j', i'⟩ ne
    obtain rfl | hd := eq_or_ne j j'
    · have : i ≠ i' := fun e => ne (congrArg _ e)
      exact (ringlets _).ortho this
    · have h := (P.channel_local f j i 1).2
      rw [map_one, one_smul] at h
      rw [← h, mul_assoc, corner, AlgHom.comp_apply, (P.weight f ..).1, ← edge, edge_eq]
      simp [hd.symm]
  complete := by
    rw [Fintype.sum_sigma]
    simp_rw [P.sum_channel, corner, AlgHom.comp_apply]
    change ∑ j, f (P.paint (P.edge j)) = _
    rw [← map_sum, ← map_sum, sum_edge, map_one, map_one]

lemma map_split {D' : Type*} [Ring D'] [Algebra ℚ D'] [Algebra ℂ D']
    {K : Type*} [Field K] [NumberField K] (g : D →ₐ[ℂ] D')
    {k : K × ℚ →ₐ[ℚ] D} {k' : K × ℚ →ₐ[ℚ] D'} (hg : ∀ x, g (k x) = k' x) (w : Split K) :
    g (split k w) = split k' w := by
  induction w using split_induction with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, map_add, h, h']
  | gen => rw [map_smul, map_smul, map_smul, split_rat, split_rat, hg]

lemma map_channel {D' : Type*} [Ring D'] [Algebra ℚ D'] [Algebra ℂ D']
    (g : D →ₐ[ℂ] D') {f' : A →ₐ[ℚ] D'} (hg : ∀ x, g (f x) = f' x) (c : P.Color) :
    g (P.channel f c) = P.channel f' c :=
  map_split g (fun _ => hg _) _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {σ : A →ₐ[ℚ] Matrix ι ι ℂ} (h : MatrixData σ)

include h

lemma channel_pos (hp : Function.Injective P.paint) (c : P.Color) :
    0 < (P.channel σ c).rank := by
  classical
  have hn : σ (P.paint (P.edge c.1)) ≠ 0 := by
    rw [← map_zero σ, Ne, h.injective.eq_iff, ← map_zero P.paint, hp.eq_iff, edge_eq]
    intro he
    have := congrFun he c.1
    simp at this
  have hr : 0 < (σ (P.paint (P.edge c.1))).rank := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)]
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot,
      Ne, LinearMap.range_eq_bot, map_eq_zero_iff _ (Matrix.toLin ..).injective]
    exact hn
  rw [← Nat.cast_pos (α := ℝ), channel, matrix_weight _ (fun _ => h.trace_rat _)]
  exact div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr Module.finrank_pos)

lemma bound (hp : Function.Injective P.paint) :
    Module.finrank ℚ P.R ≤ Fintype.card ι := by
  have hr := congrArg Matrix.trace (P.complete σ).complete
  rw [Matrix.trace_sum, Matrix.trace_one] at hr
  have hs : ∑ c, (P.channel σ c).rank = Fintype.card ι := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_sum, ← hr]
    exact Finset.sum_congr rfl fun c _ => (Mask.trace_proj (P.channel_idem σ c)).symm
  have hc : Fintype.card P.Color = Module.finrank ℚ P.R := by
    simp [Color, Fintype.card_sigma, E, AlgHom.card, R, Module.finrank_pi_fintype]
  rw [← hs, ← hc]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun c _ => (P.channel_pos h hp c).succ_le)

omit h in
open Algebra in
lemma of_quotient {S : Type u} [CommRing S] [Algebra ℚ S] [FiniteDimensional ℚ S]
    (k : S →ₐ[ℚ] A) (hk : Function.Injective k) :
    ∃ P : Palette A, Function.Injective P.paint ∧
      Module.finrank ℚ (S ⧸ nilradical S) = Module.finrank ℚ P.R := by
  let B := S ⧸ nilradical S
  have : IsArtinianRing S := .of_finite ℚ _
  have : IsArtinianRing B := .of_finite ℚ _
  have : IsReduced B :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  suffices aux : ∀ (J : Type u) [Fintype J] (K : J → Type u) [∀ j, Field (K j)]
      [∀ j, NumberField (K j)] (_ : B ≃+* (∀ j, K j)),
      ∃ P : Palette A, Function.Injective P.paint ∧
        Module.finrank ℚ B = Module.finrank ℚ P.R by
    let e := (IsArtinianRing.equivPi B).toRingEquiv
    let := Fintype.ofFinite (MaximalSpectrum B)
    let (i : MaximalSpectrum B) := Ideal.Quotient.field i.asIdeal
    have (i : MaximalSpectrum B) : NumberField (B ⧸ i.asIdeal) :=
      NumberField.of_module_finite ℚ _
    exact aux _ (fun i : MaximalSpectrum B => B ⧸ i.asIdeal) e
  intro J _ K _ _ e
  let e' : B ≃ₐ[ℚ] (∀ j, K j) := { e with
    commutes' := e.toRingHom.toRatAlgHom.commutes }
  have (j : J) : FormallyEtale ℚ (K j) := FormallyEtale.of_isSeparable ..
  have : FormallyEtale ℚ (∀ j, K j) := (FormallyEtale.pi_iff _).mpr inferInstance
  let g := FormallySmooth.lift _ IsArtinianRing.isNilpotent_nilradical e'.symm.toAlgHom
  refine ⟨⟨_, _, k.comp g⟩, hk.comp (show Function.Injective g from ?_),
    e'.toLinearEquiv.finrank_eq⟩
  intro x y hxy
  apply e'.symm.injective
  have := congrArg (Ideal.Quotient.mk (nilradical S)) hxy
  unfold g at this
  rw [FormallySmooth.mk_lift, FormallySmooth.mk_lift] at this
  exact this

omit h in
def Maximal : Prop :=
  Function.Injective P.paint ∧ ∀ Q : Palette A, Function.Injective Q.paint →
    Module.finrank ℚ Q.R ≤ Module.finrank ℚ P.R

open scoped IsMulCommutative in
lemma exists_maximal : ∃ P : Palette A, Maximal P := by
  classical
  let pred n := ∃ P : Palette A, Function.Injective P.paint ∧ Module.finrank ℚ P.R = n
  let S := Algebra.adjoin ℚ ({0} : Set A)
  have : FiniteDimensional ℚ S := Module.Finite.iff_fg.mpr (h.integral 0).fg_adjoin_singleton
  obtain ⟨P, hp, -⟩ := of_quotient (S := S) S.val Subtype.val_injective
  obtain ⟨Q, hq, e⟩ := Nat.findGreatest_spec (P := pred) (P.bound h hp) ⟨P, hp, rfl⟩
  refine ⟨Q, hq, fun X hx => ?_⟩
  rw [e]
  exact Nat.le_findGreatest (X.bound h hx) ⟨X, hx, rfl⟩

omit h in
lemma in_comm (hm : P.Maximal) {S : Type u} [CommRing S] [Algebra ℚ S]
    [FiniteDimensional ℚ S] (k : S →ₐ[ℚ] A) (hk : Function.Injective k)
    (i : P.R →ₐ[ℚ] S) (hi : ∀ x, k (i x) = P.paint x)
    (x : S) : ∃ y, IsNilpotent (k x - P.paint y) := by
  obtain ⟨Q, hq, eq⟩ := of_quotient k hk
  let g := (Ideal.Quotient.mkₐ ℚ (nilradical S)).comp i
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro y hy
    obtain ⟨n, he⟩ := mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    apply IsNilpotent.eq_zero
    refine ⟨n, hm.1 ?_⟩
    change i y ^ n = 0 at he
    rw [map_zero, ← hi, map_pow, he, map_zero]
  have dim : Module.finrank ℚ (S ⧸ nilradical S) ≤ Module.finrank ℚ P.R :=
    eq.le.trans (hm.2 _ hq)
  change Function.Injective g.toLinearMap at inj
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((LinearMap.finrank_le_finrank_of_injective inj).antisymm dim)).mp inj
    (Ideal.Quotient.mk (nilradical S) x)
  refine ⟨y, ?_⟩
  rw [← hi, ← map_sub]
  apply IsNilpotent.map
  apply mem_nilradical.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, ← hy]
  exact sub_self _

open scoped IsMulCommutative in
lemma decomp (hm : P.Maximal) (x : A) (hx : ∀ y, Commute x (P.paint y)) :
    ∃ y, IsNilpotent (x - P.paint y) := by
  let S := Algebra.adjoin ℚ ({x}: Set A)
  have : FiniteDimensional ℚ S := Module.Finite.iff_fg.mpr (h.integral x).fg_adjoin_singleton
  let k := Algebra.TensorProduct.lift P.paint S.val (fun y z =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute z.2 (hx y).symm)
  let i := k.rangeRestrict.comp Algebra.TensorProduct.includeLeft
  let z : S := ⟨x, Algebra.self_mem_adjoin_singleton _ _⟩
  let w := k.rangeRestrict (1 ⊗ₜ[ℚ] z)
  have he : k.range.val w = x := by change k (1 ⊗ₜ[ℚ] z) = x; simp [k, z]
  have : IsMulCommutative k.range := by
    constructor; constructor
    intro a b
    obtain ⟨a, rfl⟩ := k.rangeRestrict_surjective a
    obtain ⟨b, rfl⟩ := k.rangeRestrict_surjective b
    rw [← map_mul, ← map_mul, mul_comm]
  have : FiniteDimensional ℚ k.range :=
    Module.Finite.of_surjective k.rangeRestrict.toLinearMap k.rangeRestrict_surjective
  rw [← he]
  exact P.in_comm hm k.range.val Subtype.val_injective i
    (fun y => by change k (y ⊗ₜ[ℚ] 1) = P.paint y; simp [k]) _

omit h

open Polynomial in
omit [Algebra ℚ D] in
private lemma on_line (x y : D) (n : ℕ)
    (zero : ∀ q : ℚ, (x + algebraMap ℚ ℂ q • y)^n = 0) (z : ℂ) :
    (x + z • y)^n = 0 := by
  have expand (k : ℕ) (l : D →ₗ[ℂ] ℂ) :
      ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = l ((x + t • y)^k) := by
    induction k generalizing l with
    | zero => exact ⟨C (l 1), by simp⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih (l.comp (LinearMap.mulRight ℂ x))
      obtain ⟨r, hr⟩ := ih (l.comp (LinearMap.mulRight ℂ y))
      refine ⟨p + X * r, fun t => ?_⟩
      rw [eval_add, eval_mul, eval_X, hp, hr, pow_succ, mul_add, mul_smul_comm, map_add, map_smul]
      rfl
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  obtain ⟨p, hp⟩ := expand n l
  have : p = 0 := by
    refine p.eq_zero_of_infinite_isRoot
      ((Set.infinite_range_of_injective (algebraMap ℚ ℂ).injective).mono ?_)
    rintro _ ⟨q, rfl⟩
    show p.eval _ = 0
    rw [hp, zero, map_zero]
  rw [← hp, this, eval_zero]

omit [Algebra ℚ D] in
private lemma on_complex {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : ℂ ⊗[ℚ] V →ₗ[ℂ] D) (n : ℕ) (zero : ∀ x, L (1 ⊗ₜ x)^n = 0) (w) :
    L w ^ n = 0 := by
  let good (a : D) := ∀ x, (a + L (1 ⊗ₜ x))^n = 0
  suffices ∀ a, good a → good (a + L w) by
    simpa using this 0 (fun x => by rw [zero_add, zero]) 0
  induction w with
  | add x y ih₁ ih₂ =>
    intro a ha
    rw [map_add, ← add_assoc]
    exact ih₂ _ (ih₁ _ ha)
  | tmul z y =>
    intro a ha x
    rw [add_right_comm, show z = z • (1:ℂ) by simp,
      ← TensorProduct.smul_tmul', map_smul]
    apply on_line
    intro q
    rw [add_assoc, ← L.map_smul, algebraMap_smul, ← map_add, ← TensorProduct.tmul_smul,
      ← TensorProduct.tmul_add]
    exact ha _

local notation "T" => ℂ ⊗[ℚ] A
local notation "ι₀" => (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] T)

omit [Algebra ℚ D] in
private lemma on_central (L : T →ₗ[ℂ] D) (n : ℕ)
    (zero : ∀ x, (∀ y, Commute x (P.paint y)) → L (ι₀ x)^n = 0)
    (b) (hb : ∀ y, Commute b (ι₀ (P.paint y))) :
    L b ^ n = 0 := by
  have : b ∈ Subalgebra.centralizer ℚ (ι₀ '' Set.range P.paint) := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact (hb y).symm
  rw [Subalgebra.centralizer_coe_image_includeRight_eq_center_tensorProduct] at this
  obtain ⟨w, hw⟩ := this
  let i := (Subalgebra.centralizer ℚ (Set.range P.paint)).val
  let g := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) i
  have he : g w = b := hw
  rw [← he]
  refine on_complex (L.comp g.toLinearMap) n (fun x => ?_) w
  change L (g (1 ⊗ₜ x)) ^ n = 0
  rw [show g (1 ⊗ₜ x) = ι₀ x from by simp [g, i]]
  exact zero _ fun y => (x.2 _ ⟨y, rfl⟩).symm

lemma commute_channel (c : P.Color) (x : D) (hx : ∀ y, Commute (f (P.paint y)) x) :
    Commute (P.channel f c) x := by
  exact ringlet_central _ _ (fun _ => hx _) _

include h

private lemma rational_cut (hm : P.Maximal) (c : P.Color) (x : A)
    (hx : ∀ y, Commute x (P.paint y)) :
    ∃ z : ℂ, (P.channel f c * f x - z • P.channel f c) ^ Fintype.card ι = 0 := by
  obtain ⟨y, hy⟩ := P.decomp h hm x hx
  have hh : (x - P.paint y)^Fintype.card ι = 0 := by
    apply h.injective
    have char := sub_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (hy.map σ)).eq_zero
    rw [map_pow, map_zero]
    simpa only [char, map_pow, Polynomial.aeval_X] using Matrix.aeval_self_charpoly (σ (x - P.paint y))
  refine ⟨c.2 (y c.1), ?_⟩
  have hc := P.commute_channel f c (f (x - P.paint y)) fun u =>
    ((hx _).symm.sub_right ((Commute.all u y).map _)).map _
  rw [← (P.weight f y c).2, ← mul_sub, ← map_sub, hc.mul_pow, ← map_pow, hh, map_zero, mul_zero]

private lemma tensor_cut (hm : P.Maximal) (c : P.Color) (b : T) :
    let e := P.channel ι₀ c
    ∃ z : ℂ, IsNilpotent (e * b * e - z • e) := by
  intro e
  let g := AlgHom.liftEquiv ℚ ℂ _ _ σ
  let t := (Matrix.traceLinearMap ι ℂ ℂ).comp g.toLinearMap
  have ne : t e ≠ 0 := by
    have he := P.map_channel ι₀ g (f' := σ) (fun x => by simp [g]) c
    change (g e).trace ≠ 0
    rw [he, Mask.trace_proj (P.channel_idem σ c)]
    exact_mod_cast (P.channel_pos h hm.1 c).ne'
  let m := LinearMap.mulLeft ℂ e
  let l := ((t e)⁻¹ • t).comp m
  let L := m - l.smulRight e
  let w := e * b * e
  have he : m w = w := by
    show e * (e * b * e) = _
    rw [← mul_assoc, ← mul_assoc, (P.channel_idem ι₀ c).eq]
  have hw (y) : Commute w (ι₀ (P.paint y)) := by
    unfold Commute SemiconjBy w e
    rw [mul_assoc, (P.weight ι₀ y c).2, ← mul_assoc (ι₀ _), ← mul_assoc (ι₀ _),
      (P.weight ι₀ y c).1, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  refine ⟨l w, Fintype.card ι, ?_⟩
  suffices L w ^ Fintype.card ι = 0 by simpa [L, he] using this
  refine P.on_central L _ (fun x hx => ?_) w hw
  obtain ⟨z, hz⟩ := P.rational_cut ι₀ h hm c x hx
  have ht : t (m (ι₀ x) - z • e) = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent (IsNilpotent.map ⟨_, hz⟩ g)).eq_zero
  have hz' : l (ι₀ x) = z := by
    change _⁻¹ * t _ = _
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at ht
    rw [ht, mul_comm z, inv_mul_cancel_left₀ ne]
  simpa only [L, LinearMap.sub_apply, LinearMap.smulRight_apply, hz']

lemma local_cut (hf : Function.Surjective (AlgHom.liftEquiv ℚ ℂ _ _ f))
    (hm : P.Maximal) (c : P.Color) (b : D) :
    let e := P.channel f c
    ∃ z : ℂ, IsNilpotent (e * b * e - z • e) := by
  let g := AlgHom.liftEquiv ℚ ℂ _ _ f
  obtain ⟨x, rfl⟩ := hf b
  obtain ⟨z, hz⟩ := P.tensor_cut h hm c x
  have he := P.map_channel ι₀ g (f' := f) (fun x => by simp [g]) c
  refine ⟨z, ?_⟩
  simpa [he] using hz.map g

omit h

/- Column operation toward diagonalization. -/
omit [Algebra ℚ D] in
private lemma peel {b e : D} (hb : IsIdempotentElem b) (he : IsIdempotentElem e)
    (cut : ∃ z : ℂ, IsNilpotent (e * b * e - z • e)) :
    ∃ u : Dˣ, (b * (u * e) = u * e ∨ b * (u * e) = 0) ∧
      (∀ x : D, e * x = 0 → u * x = x) := by
  obtain ⟨q, eig, nil⟩ : ∃ q : D, (b * q = q ∨ b * q = 0) ∧ IsNilpotent (e*q*e - e) := by
    obtain ⟨z, hz⟩ := cut
    obtain rfl | hne := eq_or_ne z 0
    · rw [zero_smul, sub_zero] at hz
      refine ⟨1-b, Or.inr hb.mul_one_sub_self, ?_⟩
      rw [mul_sub, mul_one, sub_mul, he.eq, sub_right_comm, sub_self, zero_sub]
      exact hz.neg
    · refine ⟨z⁻¹ • b, Or.inl (by rw [mul_smul_comm, hb.eq]), ?_⟩
      convert hz.smul (z⁻¹) using 1
      rw [smul_sub, mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ hne]
  let d := q*e - e
  have right : d * e = d := by unfold d; rw [sub_mul, mul_assoc, he.eq]
  have hd : IsNilpotent d := by
    have hl : e*d = e*q*e - e := by unfold d; rw [mul_sub, he.eq, mul_assoc]
    rw [← hl] at nil
    obtain ⟨n, hn⟩ := nil
    have h : SemiconjBy d (e*d) d := by unfold SemiconjBy; rw [← mul_assoc, right]
    exact ⟨n+1, by rw [pow_succ, ← (h.pow_right n).eq, hn, mul_zero]⟩
  obtain ⟨u, hu⟩ := hd.isUnit_one_add
  refine ⟨u, ?_, fun x hx => ?_⟩
  · rw [hu, add_mul, one_mul, right, show e+d = q*e from add_sub_cancel .., ← mul_assoc]
    rcases eig with h|h <;> simp [h]
  · rw [hu, add_mul, ← right, mul_assoc, hx, mul_zero, one_mul, add_zero]

include h in
theorem spans (hm : P.Maximal)
    (hf : Function.Surjective (AlgHom.liftEquiv ℚ ℂ _ _ f)) :
    P.Spans f := by
  classical
  intro b hb
  let e := P.channel f
  have diag (s : Finset P.Color) :
      ∃ q, IsConj b q ∧ IsIdempotentElem q ∧ ∀ i ∈ s, q * e i = e i ∨ q * e i = 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨_, IsConj.refl _, hb, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨q, conj, hq, he⟩ := ih
      obtain ⟨u, eigen, rest⟩ := peel hq (P.channel_idem f i) (P.local_cut f h hf hm i q)
      let q' := (↑(u⁻¹) : D) * (q * u)
      have E : u * q' = q * u := by simp [q']
      refine ⟨q', conj.trans (IsConj.symm ⟨u, E⟩), ?_, fun j hj => ?_⟩
      · unfold IsIdempotentElem
        rw [← Units.mul_right_inj u, ← mul_assoc, E, mul_assoc, E, ← mul_assoc, hq.eq]
      rw [← Units.mul_right_inj u, ← Units.mul_right_inj u (c := 0), ← mul_assoc, E, mul_assoc, mul_zero]
      obtain rfl | hj := Finset.mem_insert.mp hj
      · exact eigen
      · have : i ≠ j := by rintro rfl; contradiction
        rw [rest _ ((P.complete f).ortho this)]
        exact he j hj
  obtain ⟨q, conj, -, he⟩ := diag Finset.univ
  refine ⟨Finset.univ.filter (fun i => q * e i = e i), ?_⟩
  convert conj using 1
  rw [Finset.sum_filter]
  calc
    _ = ∑ i, q * e i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      split
      · exact Eq.symm ‹_›
      · exact ((he i hi).resolve_left ‹_›).symm
    _ = q := by rw [← Finset.mul_sum, (P.complete f).complete, mul_one]

end Palette
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Channels
