module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.TowerAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Perfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq.Badge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.Normed.Ring.Ultra

/-! # The embedding signs and evaluation coordinates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette

open BSDSpec.P8.VII Common P6.Star.Two
open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K] {θ : 𝓞 K} (P : Palette K θ)

def center : Branch K where
  x := θ
  root := by
    rw [← quintic_map (algebraMap (𝓞 K) K)]
    exact (eval_map_apply ..).trans (by rw [P.root, map_zero])

lemma odd (h : Palette K θ) : Odd (Module.finrank ℚ K) := by rw [h.degree]; decide

section Wheel

local notation "Ω" => AlgebraicClosure ℚ
local notation "I" => K →ₐ[ℚ] Ω

private def ray : (I) ≃ Branch Ω :=
  Equiv.ofBijective (fun i => P.center.map i.toRingHom)
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      constructor
      · intro i j e
        apply AlgHom.ext_of_adjoin_eq_top P.gen
        rintro _ rfl
        exact congrArg Branch.x e
      · rw [Branch.card, AlgHom.card, P.degree]))

def cartwheel : Wheel J K where
  sign i := (Pi.evalAddMonoidHom _ (P.center.map i.toRingHom)).comp (J.descent.sign _)
  natural f i t := J.descent.sign_map _ _ t (P.center.map i.toRingHom)
  injective := by
    intro a b e
    apply J.descent.sign_injective
    ext θ
    obtain ⟨i,rfl⟩ := P.ray.surjective θ
    exact congrFun e i
  image s := by
    change (∃ t, ∀ i, J.descent.sign _ t (P.ray i) = s i) ↔ _
    rw [← P.ray.symm.sum_comp, ← J.descent.sign_image (algebraMap ℚ Ω)]
    refine exists_congr (fun t => ?_)
    rw [funext_iff, ← P.ray.forall_congr_right]
    simp
  odd := P.odd

include P

private lemma norm_formula (a : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) - θ) = (quintic ℤ).eval a := by
  classical
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  apply (algebraMap ℚ Ω).injective
  rw [Algebra.norm_eq_prod_embeddings, map_intCast]
  change _ = Int.castRingHom Ω _
  rw [← eval_map_apply, quintic_map,
    (IsAlgClosed.splits _).eval_eq_prod_roots, (quintic_monic _).leadingCoeff, one_mul]
  let g := fun x : Ω => (a : Ω) - x
  calc
    _ = ∏ x : ↥(quintic Ω).roots.toFinset, g x := by
      refine Fintype.prod_equiv (P.ray.trans (Branch.rootsEquiv Ω)) _ _ (fun i => ?_)
      change i ((a : K) - θ) = (a : Ω) - i θ
      rw [map_sub, map_intCast]
    _ = ∏ x ∈ (quintic Ω).roots.toFinset, g x := Finset.prod_attach ..
    _ = _ := by rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
      (nodup_roots (Healthy.separable Ω))]; rfl

lemma norm_first : Algebra.norm ℤ (-θ) = 1 := by
  simpa [quintic] using P.norm_formula 0

lemma norm_second : Algebra.norm ℤ (1+θ) = 1 := by
  have hn : Algebra.norm ℤ (-1 : 𝓞 K) = -1 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    simpa using (Algebra.norm_algebraMap (S := K) (-1 : ℚ)).trans P.odd.neg_one_pow
  have hz := P.norm_formula (-1)
  rw [Int.cast_neg, Int.cast_one, ← neg_add', ← neg_one_mul, map_mul, hn] at hz
  norm_num [quintic] at hz
  exact hz

end Wheel

section Evaluation

variable {F : Type} [Field F] [CharZero F]

local notation "i" => algebraMap F (AlgebraicClosure F)

omit [CharZero F] in
private lemma fixed (σ : GalAbs F) (u : F[X]) :
    (u.map i).map σ.toAlgHom.toRingHom = u.map i := by
  rw [map_map, show σ.toAlgHom.toRingHom.comp i = i from RingHom.ext σ.commutes]

private lemma spell (b : Branch F) (u : F[X]) :
    ∃ a, i a = delta (b.map i) (u.map i) := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  change σ.toAlgHom.toRingHom _ = _
  rw [← delta_map, fixed,
    show (b.map i).map σ.toAlgHom.toRingHom = b.map i from Branch.ext (σ.commutes _)]

variable [Algebra ℚ F] (j : K →ₐ[ℚ] F)

lemma eval_mum {u v : F[X]} (h : u ∣ quintic F - v^2) :
    ∃ a : F, P.cartwheel.eval j (J.α.rep _ u v) = sc a ∧
      i a = delta ((P.center.map j.toRingHom).map i) (u.map i) := by
  let b := (P.center.map j.toRingHom).map i
  obtain ⟨a,e⟩ := spell (P.center.map j.toRingHom) u
  have ha : a ≠ 0 := ne_zero_of_map (show i a ≠ 0 by rw [e]; exact delta_ne _ _)
  refine ⟨a, Wheel.eval_eq _ _ _ ha ?_, e⟩
  intro Q hQ
  rw [Abel.map_rep] at hQ
  obtain ⟨z,hz,sign⟩ := J.descent.evaluate _ b _ _ (dvd_quintic_map h i) Q hQ
  exact ⟨z, hz.trans e.symm, fun σ => sign _ (σ.commutes _) (fixed σ u) (fixed σ v)⟩

lemma eval_cpt (z : Cpt F) :
    P.cartwheel.eval j (J.α.app _ z) = sc (symbol (P.center.map j.toRingHom) z.x) := by
  have h : X - C z.x ∣ quintic F - C z.y ^ 2 := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_C, z.eqn, sub_self]
  obtain ⟨a,e,d⟩ := P.eval_mum j h
  rw [J.α.rep_linear _ z (eval_C)] at e
  rw [e]
  apply congrArg sc
  apply (i).injective
  rw [d, ← symbol_map]
  simp [delta]

lemma eval_good (z : Cpt F) (h : z.y ≠ 0) :
    P.cartwheel.eval j (J.α.app _ z) = sc (z.x - j θ) := by
  rw [eval_cpt, symbol, _root_.ite_eq_right]
  · rfl
  intro g
  exact pow_ne_zero 2 h (by rw [z.eqn, g, Branch.root])

end Evaluation

lemma eval_after (z : Classes J) (hz : z ∈ Classes.sel J) (p : Nat.Primes) :
    ∃ x : J.pts ℚ_[p],
      ∀ {F : Type} [Field F] [CharZero F] [Algebra ℚ F]
        (i : ℚ_[p] →ₐ[ℚ] F) (j : K →ₐ[ℚ] F),
      Sq.map j.toRingHom (P.cartwheel.read z) = P.cartwheel.eval j (J.mapPts i x) := by
  obtain ⟨x,h⟩ := ((Classes.mem_sel J _).mp hz) (.finite p)
  exact ⟨x, fun i j => (P.cartwheel.eval_local z _ x h i j).symm⟩

lemma eval_over [Places K] (z : Classes J) (hz : z ∈ Classes.sel J) (v : FPlace K) :
    Sq.map (algebraMap K v.Completion) (P.cartwheel.read z) ∈
      (P.cartwheel.eval (IsScalarTower.toAlgHom ℚ K v.Completion)).range := by
  obtain ⟨x,g⟩ := P.eval_after z hz v.p
  exact ⟨_, (g (IsScalarTower.toAlgHom ℚ ℚ_[v.p] _) _).symm⟩

/-! ## Local parity -/

section Local

open IsUltrametricDist

variable {L : Type} [NormedField L] [IsUltrametricDist L]

private lemma add_same {a b : L} (h : ‖a‖ < ‖b‖) : ‖a+b‖ = ‖b‖ := by
  refine ((norm_add_le_max a b).trans_eq (max_eq_right h.le)).eq_or_lt.resolve_right ?_
  exact fun e => h.ne (norm_eq_of_add_norm_lt_max (e.trans_le (le_max_right ..)))

private lemma add {a b : L} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a+b‖ ≤ 1 :=
  (norm_add_le_max ..).trans (max_le ha hb)

omit [IsUltrametricDist L] in
private lemma mul {a b : L} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) ha) hb

/-- Norm of a monic quartic with unit constant. -/
private lemma quartic {a b c d z : L} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ = 1) (hne : ‖z‖ ≠ 1) :
    ‖d + z*(c + z*(b + z*(a + z)))‖ = if ‖z‖ < 1 then 1 else ‖z‖^4 := by
  rcases hne.lt_or_gt with h|h
  · rw [_root_.ite_eq_left h, add_comm d, add_same, hd]
    rw [hd, norm_mul]
    have g := add hc (mul h.le (add hb (mul h.le (add ha h.le))))
    exact (mul_le_of_le_one_right (norm_nonneg _) g).trans_lt h
  · rw [_root_.ite_eq_right h.not_gt]
    have step (n : ℕ) {a b : L} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = ‖z‖ ^ n) :
        ‖a + z * b‖ = ‖z‖ ^ (n+1) := by
      rw [add_same, norm_mul, hb, pow_succ']
      rw [norm_mul, hb, ← pow_succ']
      exact ha.trans_lt (one_lt_pow₀ h (Nat.succ_ne_zero _))
    exact step 3 hd.le (step 2 hc (step 1 hb
      ((add_same (ha.trans_lt h)).trans (pow_one _).symm)))

private def halfVal (b : Branch L) (x y : L) : L :=
  let n := ‖symbol b x‖
  if n = 1 then 1 else if n < 1 then y else y / (x - b.x)^2

private lemma symbol_norm {b : Branch L} {x y : L} (hb : ‖b.x‖ ≤ 1)
    (hd : ‖(derivative (quintic L)).eval b.x‖ = 1)
    (eqn : y^2 = (quintic L).eval x) :
    ‖symbol b x‖ = ‖halfVal b x y‖^2 := by
  unfold halfVal
  by_cases u : ‖symbol b x‖ = 1
  · simp [u]
  dsimp only
  rw [_root_.ite_eq_right u]
  have hne : x ≠ b.x := fun e => u (by rw [e, symbol, _root_.ite_eq_left rfl, norm_inv, hd, inv_one])
  rw [symbol, _root_.ite_eq_right hne] at u ⊢
  let z := x - b.x
  let a := 5 * b.x
  let c := 10 * b.x * b.x + 1
  let e := 10 * b.x * b.x * b.x + 3 * b.x + 1
  let d := (derivative (quintic L)).eval b.x
  have hy : y^2 = z * (d + z * (e + z * (c + z * (a + z)))) := by
    rw [eqn]
    dsimp [z,a,c,e,d]
    have h := b.root
    rw [quintic_derivative]
    simp [quintic] at h ⊢
    linear_combination h
  have g : ‖10 * b.x * b.x‖ ≤ 1 := mul (mul (norm_natCast_le_one L 10) hb) hb
  have H := congrArg norm hy
  rw [norm_pow, norm_mul, quartic
    (show ‖a‖ ≤ 1 from mul (norm_natCast_le_one L 5) hb)
    (show ‖c‖ ≤ 1 from add g norm_one.le)
    (show ‖e‖ ≤ 1 from add (add (mul g hb)
      (mul (norm_natCast_le_one L 3) hb)) norm_one.le) hd u] at H
  rcases lt_or_ge ‖z‖ 1 with h|h
  · rw [_root_.ite_eq_left h, mul_one] at H
    rw [_root_.ite_eq_left h]; exact H.symm
  · rw [_root_.ite_eq_right h.not_gt] at H
    rw [_root_.ite_eq_right h.not_gt, norm_div, norm_pow, div_pow, ← pow_mul, H,
      mul_div_cancel_right₀ _ (pow_ne_zero 4 (one_pos.trans_le h).ne')]

private def halfProduct (b : Branch L) (u v : L[X]) : L :=
  (u.roots.map (fun x => halfVal b x (v.eval x))).prod

omit [IsUltrametricDist L] in
private lemma half_map [IsAlgClosed L] (σ : L →+* L) (h : ∀ x, ‖σ x‖ = ‖x‖)
    (b : Branch L) (u v : L[X]) :
    σ (halfProduct b u v) = halfProduct (b.map σ) (u.map σ) (v.map σ) := by
  have key (x y : L) :
      halfVal (b.map σ) (σ x) (σ y) = σ (halfVal b x y) := by
    unfold halfVal
    rw [symbol_map, h]
    dsimp only
    split_ifs <;> simp
  rw [halfProduct, halfProduct, map_multiset_prod, (IsAlgClosed.splits u).roots_map]
  simp [eval_map_apply, key]

private lemma half_norm {b : Branch L} (hb : ‖b.x‖ ≤ 1)
    (hd : ‖(derivative (quintic L)).eval b.x‖ = 1)
    {u v : L[X]} (h : u ∣ quintic L - v ^ 2) :
    ‖delta b u‖ = ‖halfProduct b u v‖ ^ 2 := by
  rw [delta, halfProduct]
  change normHom (_ : L) = normHom (_ : L) ^ 2
  rw [map_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map,
    ← Multiset.prod_map_pow]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl (fun x hx => symbol_norm hb hd ?_)
  exact dvd_quintic_eval h ((mem_roots (dvd_quintic_ne h)).mp hx)

end Local

open scoped LocalNorm in
private lemma eval_norm {F : Type} [NontriviallyNormedField F] [LocalFld F]
    [Algebra ℚ F] (j : K →ₐ[ℚ] F) (hb : ‖j θ‖ ≤ 1)
    (hd : ‖(derivative (quintic F)).eval (j θ)‖ = 1)
    (x : J.pts F) :
    ∃ a y : F, P.cartwheel.eval j x = sc a ∧ ‖a‖ = ‖y‖ ^ 2 := by
  let i := algebraMap F (AlgebraicClosure F)
  let b := (P.center.map j.toRingHom).map i
  have hb' : ‖b.x‖ ≤ 1 := (norm_algebraMap' (AlgebraicClosure F) (j θ)).trans_le hb
  have hd' : ‖(derivative (quintic _)).eval b.x‖ = 1 := by
    change ‖(derivative (quintic _)).eval (i (j θ))‖ = 1
    rw [← quintic_map i, derivative_map, eval_map_apply]
    exact (norm_algebraMap' ..).trans hd
  obtain ⟨d,rfl⟩ := (J.isJac.rep_canonical _).surjective x
  obtain ⟨a,h,e⟩ := P.eval_mum j d.dvd
  obtain ⟨y,hy⟩ : ∃ y, i y = halfProduct b (d.u.map i) (d.v.map i) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    change σ.toAlgHom.toRingHom _ = _
    rw [half_map σ.toAlgHom.toRingHom (GalAbs.norm_apply σ), fixed, fixed,
      show b.map σ.toAlgHom.toRingHom = b from Branch.ext (σ.commutes _)]
  refine ⟨a,y,h,?_⟩
  rw [← norm_algebraMap' (AlgebraicClosure F) a, ← norm_algebraMap' (AlgebraicClosure F) y, e, hy]
  exact half_norm hb' hd' (dvd_quintic_map d.dvd i)

/-- Global units from local parity and the prime-norm derivative. -/
lemma read_mem [Places K] (z : Classes J) (hz : z ∈ Classes.sel J) :
    P.cartwheel.read z ∈ Sq.badge K := by
  let d := (derivative (quintic _)).eval θ
  have dc : (d : K) = (derivative (quintic K)).eval (θ : K) := by
    rw [← quintic_map (algebraMap (𝓞 K) K), derivative_map]
    exact (eval_map_apply ..).symm
  have dn : Algebra.norm ℤ d = 2297 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, dc, P.norm_deriv]
    norm_num
  let I := Ideal.span {d}
  have n : I.absNorm = 2297 := by rw [Ideal.absNorm_span_singleton, dn]; rfl
  have h : Nat.Prime 2297 := by norm_num
  have hi : I.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (n.symm ▸ h.prime.irreducible)
  have hm := hi.isMaximal (by rw [Ne, ← Ideal.absNorm_eq_zero_iff, n]; decide)
  have odd (v : FPlace K) (g : (P.cartwheel.read z).OddAt v) : I = v.asIdeal := by
    apply hm.eq_of_le v.toPrime.isPrime.ne_top
    rw [Ideal.span_singleton_le_iff_mem]
    by_contra bad
    obtain ⟨x,hx⟩ := P.eval_over z hz v
    let j := IsScalarTower.toAlgHom ℚ K v.Completion
    have hd : ‖(derivative (quintic _)).eval (j θ)‖ = 1 := by
      rw [← quintic_map (algebraMap K v.Completion), derivative_map]
      change ‖Polynomial.eval (algebraMap K _ _) _‖ = 1
      rw [eval_map_apply, ← dc]
      exact (v.norm_algebraMap_int_le _).antisymm
        (not_lt.mp ((v.norm_algebraMap_int_lt _).not.mpr bad))
    obtain ⟨a,y,e,f⟩ := P.eval_norm j (v.norm_algebraMap_int_le _) hd x
    exact g.obstruct (hx.symm.trans e) f
  have := P.pid
  apply Sq.mem_badge (P.cartwheel.norm_read z)
  rintro _ v w rfl - g f
  constructor
  · rw [v.q_eq, ← odd v g, n]
    symm
    rw [← Nat.prime_dvd_prime_iff_eq v.p.prop h, ← v.natCast_mem, ← n, ← odd v g]
    exact I.absNorm_mem
  · exact FPlace.equivPrime.injective (IsDedekindDomain.HeightOneSpectrum.ext
      ((odd v g).symm.trans (odd w f)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette
