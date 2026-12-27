module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Low

/-!
# Ray: horizontal law on one annulus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}


open Filter Polynomial

namespace Pay

section
variable {F R S X : Type} [Field F] [CommRing R] [Algebra F R]
  [CommRing S] [Algebra F S] [AddCommGroup X] [Module F X]
  (σ : R →ₐ[F] S)

def slide : R ⊗[F] X →ₛₗ[σ.toRingHom] S ⊗[F] X where
  __ := σ.toLinearMap.rTensor X
  map_smul' r x := by
    change σ.toLinearMap.rTensor X (r • x) = σ r • σ.toLinearMap.rTensor X x
    induction x with
    | add a b ha hb => simp [smul_add,ha,hb]
    | tmul s x => simp [TensorProduct.smul_tmul']

lemma slide_tmul (r) (x : X) : slide σ (r ⊗ₜ[F] x) = σ r ⊗ₜ[F] x := by
  exact σ.toLinearMap.rTensor_tmul X x r

lemma slide_defect (f : X →ₗ[F] X) (a : R) (x) :
    (1 - σ a • f.baseChange S) (slide σ x) =
      slide σ ((1 - a • f.baseChange R) x) := by
  induction x with
  | add x y i j => rw [map_add,map_add,i,j,map_add,map_add]
  | tmul =>
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply,
      LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, map_sub,
      slide_tmul,slide_tmul,map_mul,LinearMap.baseChange_tmul,
      TensorProduct.smul_tmul',smul_eq_mul]

lemma slide_inTune {ι : Type} (d : Basis ι F X) :
    InTune (d.baseChange R) (d.baseChange S) (slide σ) := by
  intro i
  rw [Basis.baseChange_apply, Basis.baseChange_apply, slide_tmul,map_one]

end

variable {R : Keg p} [IsDomain R] [IsPrincipalIdealRing R] {q : R}
  [Module.Finite ℚ_[p] V]

omit [IsPrincipalIdealRing R] in
lemma punch_cut (hq : Prime q) {n : ℕ} (u : Punch R (q^n)) :
    Cut (q^n) u.map.toRingHom :=
  ⟨u.surj,pow_ne_zero n hq.ne_zero,u.ker⟩

lemma read_euler (hq : Prime q) {a : R} (h : aeval a (euler V) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Punch R (q^n),
      emultiplicity q (aeval a (euler V)) =
      length u.S (LinearMap.ker (1 - u.map a • (Cris.phi (base p) V).baseChange u.S)) := by
  rw [aeval_euler] at h ⊢
  filter_upwards [read_endomorphism _ h hq] with n hn
  intro u
  exact hn (punch_cut hq u) _ _
    (slide_inTune u.map.toAlgHom (Module.finBasis ℚ_[p] (Cris (base p) V)))
    (slide_defect u.map.toAlgHom _ _)

end Pay

variable {ι : Type} [Fintype ι]

lemma length_band_map {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (d : Basis ι R X) (f : X →ₗ[R] Y) (y : ι → Y)
    (h : ∀ i, f (d i) = y i) :
    length R (LinearMap.ker (band R y)) = length R (LinearMap.ker f) := by
  let e := LinearEquiv.ofBijective _ (band_bijective R d)
  refine LinearEquiv.length_eq (e.ofSubmodules _ _ ?_)
  have eq : LinearMap.ker (band R y) = (LinearMap.ker f).comap e.toLinearMap := by
    ext r
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker, ← map_band d f y h]
    rfl
  rw [eq]
  exact Submodule.map_comap_eq_of_surjective e.surjective _

namespace Coord
variable (c : Coord V)
  [IsModuleTopology ℚ_[p] V]
  (d : Basis ι ℚ_[p] (DR (base p) V))

section
variable {R S : Type}
  [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S] [CompleteSpace S]
  {a : R}

def verse (a : R) (i : ι) : (c.cube a 0).H1 :=
  c.exp a (1 ⊗ₜ d i)

omit [Fintype ι] in
lemma cubeMap_verse (σ : R →A[ℚ_[p]] S) {a'} (ha : σ a = a') (i) :
    (c.cubeMap σ.toAlgHom σ.cont ha (map_zero _)).h1 (c.verse d a i) = c.verse d a' i := by
  unfold verse
  rw [cubeMap_exp,map_one]

lemma verse_len [Module.Finite ℚ_[p] R]
    (h : Positive V) (ha : IsUnit a) :
    length R (LinearMap.ker (band R (c.verse d a))) =
      length R (LinearMap.ker (1 - a • (Cris.phi (base p) V).baseChange R)) := by
  refine (length_band_map (d.baseChange R) (c.exp a) _ ?_).trans
    (c.ker_exp h.fil a ha).some.length_eq
  intro i
  rw [Basis.baseChange_apply, verse]

end

variable [Module.Finite ℚ_[p] V] {n : ℕ} (L : Loop K n)

open Pay
variable {c d}

/-- Prime multiplicities of the invoice for exponential columns are the prime
multiplicities of the Euler polynomials. The three multiplicity readings are
made using the very same specialization to thickened coefficients. -/
lemma verse_assoc {R : Keg p} [IsDomain R] [IsPrincipalIdealRing R]
    (punch : ∀ (x : R) (_ : Prime x) (n : ℕ) (_ : n ≠ 0), Nonempty (Punch R (x^n)))
    (hc : c.Integral) (h : Positive V) {a a' : R}
    {I : Tracks} {lo : Candle I (c.cube a 0)}
    (r : lo.Tab (c.verse d a)) (ha : a*a'=1)
    (hn : aeval a (euler V) ≠ 0) (hn' : aeval a' (euler (V.tateDual p)) ≠ 0) :
    Associated (aeval a (euler V)) r.num ∧
      Associated (aeval a' (euler (V.tateDual p))) r.den := by
  have both (q : R) (hq : Prime q) :
      emultiplicity q (aeval a (euler V)) = emultiplicity q r.num ∧
      emultiplicity q (aeval a' (euler (V.tateDual p))) = emultiplicity q r.den := by
    obtain ⟨m,hm,e,f,g⟩ := (((eventually_gt_atTop 0).and
      ((r.read hq).and ((read_euler hq hn).and (read_euler hq hn'))))).exists
    obtain ⟨u⟩ := punch q hq m hm.ne'
    obtain ⟨Y,⟨i⟩⟩ := c.burn lo u.map rfl (map_zero _)
    have hm : u.map a * u.map a' = 1 := by rw [← map_mul,ha,map_one]
    have hu := IsUnit.of_mul_eq_one _ hm
    obtain ⟨en,ed⟩ := e (punch_cut hq u) i (c.verse d (u.map a))
      (c.cubeMap_verse d u.map rfl) (c.h0_positive h.fil _ hu)
    rw [en, ed, c.verse_len d h hu, c.edge_length hc h hm]
    exact ⟨f u, g u⟩
  exact ⟨associated_of_emultiplicities hn r.num_pays.ne (fun q hq => (both q hq).1),
    associated_of_emultiplicities hn' r.den_pays.ne (fun q hq => (both q hq).2)⟩

variable (d)

/-- Bottom-row unit for given exponential columns. -/
lemma low_unit {R : Keg p} [IsDomain R] [IsPrincipalIdealRing R]
    (punch : ∀ (x : R) (_ : Prime x) (n : ℕ) (_ : n ≠ 0), Nonempty (Punch R (x^n)))
    (hc : c.Integral) (h : Positive V) {a : R} (ha : IsUnit a)
    {I : Tracks} (lo : Candle I (c.cube a 0)) :
    ∃ u : Rˣ, ∀ {K : Base p} (τ : R →A[ℚ_[p]] K)
      {t : K} (ht : τ a = t) (_ : ClearAt V t)
      (Z : Candle I (c.cube t 0)), c.Burn τ ht (map_zero _) lo Z →
      ∀ x : Basis ι K (c.cube t 0).H1, (∀ k, c.verse d t k = x k) →
        Z.rawCost x * aeval t⁻¹ (euler (V.tateDual p)) =
        aeval t (euler V) * τ u := by
  classical
  let b : R := ↑(ha.unit⁻¹)
  have hb : a * b = 1 := ha.unit.mul_inv
  have ib {K : Base p} (τ : R →A[ℚ_[p]] K) {t : K} (ht : τ a = t) :
      τ b = t⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← ht, ← map_mul,hb,map_one])
  by_cases ok : Nonempty (lo.Tab (c.verse d a)) ∧
    aeval a (euler V) ≠ 0 ∧ aeval b (euler (V.tateDual p)) ≠ 0
  · obtain ⟨⟨r⟩,hn,hd⟩ := ok
    obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := verse_assoc punch hc h r hb hn hd
    refine ⟨f/g, ?_⟩
    rintro K τ t ht hc' Z ⟨i⟩ x hx
    have e := r.equal i (c.low_pure hc hc') x fun k => (c.cubeMap_verse ..).trans (hx k)
    change τ _ = _ * τ _ at e
    rw [← hf,← hg,map_mul,map_mul,← aeval_algHom_apply,← aeval_algHom_apply,
      ib τ ht, ht] at e
    refine mul_right_cancel₀ (g.isUnit.map τ).ne_zero ?_
    rw [mul_assoc,← e,mul_assoc, ← map_mul]
    rw [← Units.val_mul,div_mul_cancel]
  · refine ⟨1, ?_⟩
    rintro K τ t ht hc' Z ⟨i⟩ x hx
    exact False.elim (ok ⟨i.tab (c.low_pure hc hc') x
        (fun k => (c.cubeMap_verse ..).trans (hx k)),
      fun hn => hc'.regular.1 (by rw [← ht, aeval_algHom_apply,hn,map_zero]),
      fun hd => hc'.regular.2 (by rw [← ib τ ht, aeval_algHom_apply,hd,map_zero])⟩)

/-- Bottom-row price is the Euler difference plus an affine function. -/
lemma Shines.affine_low (h : c.Shines b) {I : Tracks}
    (lo : Candle I (c.cube (L.a : L.R) 0)) :
    ∃ m t : ℝ, ∀ (a : Pad K n) (ha : ClearAt V a.x) (Z : Candle I (c.cube a.x 0)),
      c.Burn (L.spec a) (L.spec_a a) (map_zero _) lo Z →
      Z.price p (h.low ha (d.baseChange K)) = deltaAt V a.x + (m * pitch p a.x + t) := by
  obtain ⟨u,hu⟩ := low_unit d L.punch h.integral h.pos L.a.isUnit lo
  obtain ⟨m,t,hm⟩ := L.affine u u.isUnit
  refine ⟨m,t,fun a ha Z hZ => ?_⟩
  have hp := c.low_pure h.integral ha
  let x := h.low ha (d.baseChange K)
  have e := congrArg (pitch p) (hu (L.spec a) (L.spec_a a) ha Z hZ x
    (fun k => by simp [x,verse,h.low_apply]))
  rw [pitch_mul _ (Z.rawCost_unit hp x).ne_zero ha.regular.2,
    pitch_mul _ ha.regular.1 (u.isUnit.map (L.spec a)).ne_zero,hm,
    Z.pitch_rawCost p hp] at e
  change Z.price p x = _
  unfold deltaAt
  linear_combination e

omit [Fintype ι] in
theorem Shines.affine (S : Screen K n b) (h : c.Shines b)
    {κ : Type} [Fintype κ]
    (x : Basis ι K (Font V K)) (y : Basis κ K (c.Vert b)) :
    ∃ m t : ℝ, ∀ (a : Pad K n) (ha : ClearAt V a.x),
      h.beam S.D ha x y = deltaAt V a.x + (m * pitch p a.x + t) := by
  obtain ⟨I,lo,hi,e⟩ := S.square c h.integral
  let d := Module.finBasis ℚ_[p] (DR (base p) V)
  obtain ⟨m,t,g⟩ := h.affine_low d S.L lo
  obtain ⟨m',t',g'⟩ := h.toBright.affine S.L hi y
  refine ⟨m-m', t-t'+weigh p (d.baseChange K) x, ?_⟩
  intro a ha
  obtain ⟨q⟩ := e a
  rw [← h.beam_change S.D ha (d.baseChange K) y x y, weigh_self, beam,
    q.charge (c.low_pure h.integral ha) (h.high_pure a.x),
    g a ha _ q.down, g' a _ q.up]
  ring

omit [Fintype ι] in
theorem Shines.line (D : ColumnDisc K b)
    (hs : ∀ n, ∃ S : Screen K n b, S.D = D)
    (h : c.Shines b) {κ : Type} [Fintype κ]
    (x : Basis ι K (Font V K)) (y : Basis κ K (c.Vert b)) :
    ∃ m t : ℝ, ∀ (a : K) (ha : ClearAt V a),
      h.beam D ha x y = deltaAt V a + (m * pitch p a + t) := by
  obtain ⟨u,v,hu,hv,e⟩ := two_tests p (eventually_clear (L := K) V)
  let m := (h.beam D hu x y - deltaAt V u) - (h.beam D hv x y - deltaAt V v)
  refine ⟨m, (h.beam D hu x y - deltaAt V u) - m * pitch p u, ?_⟩
  intro a ha
  obtain ⟨n,hn⟩ := exists_nat_gt (max |pitch p u| (max |pitch p v| |pitch p a|))
  obtain ⟨u',v',a'⟩ := (max_le_iff.trans (and_congr_right (fun _ => max_le_iff))).mp hn.le
  obtain ⟨S,hS⟩ := hs n
  obtain ⟨l,t,g⟩ := h.affine S x y
  rw [hS] at g
  have gu := g ⟨u,hu.ne,u'⟩ hu
  have gv := g ⟨v,hv.ne,v'⟩ hv
  have ga := g ⟨a,ha.ne,a'⟩ ha
  dsimp only at gu gv ga
  have hm : m = l := by
    unfold m
    rw [gu,gv]
    linear_combination l*e
  rw [hm,gu,ga]; ring

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
