module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Kappa
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness


noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern

open BSDSpec.P8.VII Common

section Step

open PairPt Polynomial

variable {K : Type} [Field K] [CharZero K]

theorem chord (q r : Cpt K) (a b : K)
    (hx : q.x ≠ r.x) (hq : a * q.x + b = q.y) (hr : a * r.x + b = r.y) :
    ∃ p : PairPt K, rep p = onePt q + onePt r ∧
      p.s = q.x + r.x ∧ p.t = q.x * r.x ∧ p.a = a ∧ p.b = b := by
  have g : quad (q.x + r.x) (q.x * r.x) = (X - C q.x) * (X - C r.x) := by
    rw [quad, map_add, map_mul]; ring
  have hd : quad (q.x + r.x) (q.x * r.x) ∣ quintic K - lin a b ^ 2 := by
    rw [g]
    apply (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hx).isUnit).mul_dvd
    · exact dvd_iff_isRoot.mpr (by simp [IsRoot.def, lin, hq, q.eqn])
    · exact dvd_iff_isRoot.mpr (by simp [IsRoot.def, lin, hr, r.eqn])
  refine ⟨⟨_, _, _, _, hd⟩, ?_, rfl, rfl, rfl, rfl⟩
  change J.α.rep _ (quad (q.x + r.x) (q.x * r.x)) (lin a b) = _
  rw [g, J.α.rep_mul _ (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    J.α.rep_linear _ q (by simp [lin, hq]),
    J.α.rep_linear _ r (by simp [lin, hr])]
  rfl

theorem seed_linear (w : K[X]) (hw : w.eval 0 = 1) :
    J.α.rep (algebraMap ℚ K) X w = onePt (Cpt.seed K) := by
  simpa only [onePt, Cpt.seed_x, map_zero, sub_zero] using
    J.α.rep_linear (algebraMap ℚ K) (Cpt.seed K) (v := w) hw

variable (K)

def tangent : PairPt K where
  s := 0
  t := 0
  a := 1 / 2
  b := 1
  dvd := by
    refine ⟨X ^ 3 + X + C (3/4), ?_⟩
    refine Polynomial.funext fun x => ?_
    simp [quintic, lin, quad]
    ring

theorem tangent_rep : rep (tangent K) = onePt (Cpt.seed K) + onePt (Cpt.seed K) := by
  have : (tangent K).u = X * X := by simp [tangent, u, quad, sq]
  rw [rep, this, J.α.rep_mul _ (mul_ne_zero X_ne_zero X_ne_zero),
    seed_linear _ (by simp [tangent, v, lin])]

variable {K}

public theorem pair_seed (q : Cpt K) (h : q.x ≠ 0 ∨ q = Cpt.seed K) :
    ∃ p : PairPt K, rep p = onePt (Cpt.seed K) + onePt q := by
  rcases h with h | rfl
  · obtain ⟨p, hp, -⟩ := chord (Cpt.seed K) q ((q.y - 1) / q.x) 1 h.symm
      (by simp) (by rw [div_mul_cancel₀ _ h, sub_add_cancel])
    exact ⟨p, hp⟩
  · exact ⟨_, tangent_rep K⟩

def graph (c l : K) : K[X] := C c * X^2 + C l * X + 1

theorem contact (s t a b c l : K)
    (ha : l + c*s = a) (hb : 1 - c*t = b) :
    quad s t ∣ graph c l - lin a b := by
  subst a b
  refine ⟨C c, Polynomial.funext fun x => ?_⟩
  simp [quad, graph, lin]; ring

omit [CharZero K] in
theorem change_sq {u g v : K[X]} (h : u ∣ g - v) :
    (u ∣ quintic K - g^2) ↔ u ∣ quintic K - v^2 := by
  have d : u ∣ g^2 - v^2 := by rw [sq_sub_sq]; exact dvd_mul_of_dvd_right h _
  rw [show quintic K - v^2 = (quintic K - g^2) + (g^2 - v^2) by ring]
  exact (dvd_add_left d).symm

theorem advance (p : PairPt K) (c l S T : K)
    (ha : l + c*p.s = p.a) (hb : 1 - c*p.t = p.b)
    (hf : quintic K - graph c l ^ 2 = X * p.u * quad S T) :
    ∃ p' : PairPt K, rep p' = onePt (Cpt.seed K) + rep p ∧
      p'.s = S ∧ p'.t = T ∧ p'.a = -(l + c*S) ∧ p'.b = -(1 - c*T) := by
  have h : quad S T ∣ graph c l - lin (l + c*S) (1 - c*T) := contact _ _ _ _ _ _ (by rfl) (by rfl)
  let d : PairPt K := ⟨S, T, l + c*S, 1 - c*T,
    (change_sq h).mp (by rw [hf]; exact dvd_mul_left _ _)⟩
  refine ⟨flipPair d, ?_, rfl, rfl, rfl, rfl⟩
  have hp : p.u ∣ graph c l - p.v := contact _ _ _ _ _ _ ha hb
  have g := J.isJac.rep_graph (algebraMap ℚ K) (graph c l)
  have nz := mul_ne_zero X_ne_zero p.monic.ne_zero
  rw [hf, J.α.rep_mul _ (mul_ne_zero nz (quad_monic S T).ne_zero), J.α.rep_mul _ nz,
    seed_linear _ (by simp [graph]), J.α.rep_congr _ hp, J.α.rep_congr _ h] at g
  rw [rep_flip]
  exact (eq_neg_of_add_eq_zero_left g).symm

/-- The residual quadratic. S and T set the coefficients in
degrees 4,3; the two remaining ones work by automatic divisibility. -/
theorem residual (p : PairPt K) (c l S T : K) (ht : p.t ≠ 0)
    (ha : l + c*p.s = p.a) (hb : 1 - c*p.t = p.b)
    (hS : S = c^2 - p.s) (hT : T = 1 - 2*c*l - p.t - p.s*S) :
    quintic K - graph c l ^ 2 = X * p.u * quad S T ∧ 1 - 2*l = p.t * T := by
  let r := lin (1 - 2*c - l^2 + p.s*T + S*p.t) (1 - 2*l - p.t*T)
  have g : quintic K - graph c l ^ 2 - X * p.u * quad S T = X * r := by
    refine Polynomial.funext fun x => ?_
    simp [quintic, graph, u, quad, r, lin]
    linear_combination x^4 * hS - x^3 * hT
  have hd : p.u ∣ r := by
    have cp : IsCoprime X p.u := by
      rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, u, quad_coeff_zero]
      exact ht
    apply cp.symm.dvd_of_dvd_mul_left
    rw [← g]
    exact dvd_sub ((change_sq (contact _ _ _ _ _ _ ha hb)).mpr p.dvd)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hz : r = 0 := by
    by_contra h
    have := natDegree_le_of_dvd hd h
    rw [p.udeg] at this
    exact this.not_gt ((natDegree_lt_iff_degree_lt h).mpr (by norm_num; exact lin_degree _ _))
  rw [hz, mul_zero] at g
  refine ⟨sub_eq_zero.mp g, sub_eq_zero.mp ?_⟩
  simpa [r] using congrArg (fun p => p.coeff 0) hz

theorem stride (p : PairPt K) (c l : K) (ht : p.t ≠ 0) (hc : c*p.t = 1 - p.b)
    (hl : l = p.a - p.s*c) :
    ∃ p' : PairPt K, rep p' = onePt (Cpt.seed K) + rep p ∧
      p'.s = c^2 - p.s ∧
      p'.t = 1 - 2*c*l - p.t - p.s*p'.s ∧ 1 - 2*l = p.t * p'.t ∧
      p'.a = -(l + c*p'.s) ∧ p'.b = -(1 - c*p'.t) ∧
      fourth p' = l^2 - p'.s * p.t - 1 := by
  have ha : l + c*p.s = p.a := by rw [hl]; ring
  have hb : 1 - c*p.t = p.b := by rw [hc]; ring
  obtain ⟨hf, ht'⟩ := residual p _ _ _ _ ht ha hb rfl rfl
  obtain ⟨p', hp, hS, hT, hA, hB⟩ := advance p _ _ _ _ ha hb hf
  rw [← hS] at ht' hT hA hB
  rw [← hT] at ht' hB
  refine ⟨p', hp, hS, hT, ht', hA, hB, ?_⟩
  rw [fourth, hA, hT]
  linear_combination -p'.s^2 * hS

theorem start :
    ∃ p : PairPt K, rep p = (3:ℕ) • onePt (Cpt.seed K) ∧
      p.s = 9/64 ∧ p.t = 5/8 ∧ p.a = -(1/2 + 3/8 * (9/64)) ∧ p.b = -(1 - 3/8 * (5/8)) := by
  have : ∀ x : J.pts K, (3:ℕ) • x = x + (x + x) := fun x => by abel
  rw [this, ← tangent_rep K]
  refine advance (tangent K) _ _ _ _ (by simp [tangent]) (by simp [tangent])
    (Polynomial.funext fun x => ?_)
  simp [quintic, graph, tangent, u, quad]
  ring

end Step

section Arc

variable {k : Type} [Field k] [CharZero k]

open Polynomial in
theorem leaf :
    ∃ r : Cpt (PowerSeries k), r.x = PowerSeries.X ∧
       r.map PowerSeries.constantCoeff = (Cpt.seed k).flip := by
  let I : Ideal (PowerSeries k) := .span {PowerSeries.X}
  let f := X^2 - C ((quintic (PowerSeries k)).eval PowerSeries.X)
  have mem (a) : a ∈ I ↔ PowerSeries.constantCoeff a = 0 :=
    Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
  have hu : IsUnit (f.derivative.eval (-1)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    norm_num [f, map_ofNat]
  obtain ⟨y, hy, hy'⟩ := HenselianRing.is_henselian (I := I) f
    (monic_X_pow_sub_C _ (by decide)) (-1)
    (by simp [mem, f, quintic]) (hu.map _)
  simp only [mem, map_sub, map_neg, map_one, sub_eq_zero] at hy'
  refine ⟨⟨PowerSeries.X, y, ?_⟩, rfl, ?_⟩
  · simpa [f, IsRoot.def, sub_eq_zero] using hy
  · ext <;> simp [hy']

theorem withLeaf (k : Type) [Field k] [CharZero k] {T : Prop}
    (run : ∀ {R K : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R]
      [Field K] [CharZero K] (j : k →+* R) (i : R →+* K) (e : R →+* k)
      (r : Cpt R), (∀ x, e (j x) = x) → Function.Injective i →
      (∀ x, e x ≠ 0 → IsUnit x) →
      i r.x ≠ 0 → r.map e = (Cpt.seed k).flip → T) : T := by
  obtain ⟨r, hr, hr'⟩ := leaf (k := k)
  have : CharZero (PowerSeries k) := PowerSeries.constantCoeff.charZero
  have hi := IsFractionRing.injective (PowerSeries k) (FractionRing (PowerSeries k))
  refine run PowerSeries.C _ _ r (fun x => by simp) hi ?_
    (by rw [hr, Ne, map_eq_zero_iff _ hi]; exact PowerSeries.X_ne_zero) hr'
  exact fun x hx => PowerSeries.isUnit_iff_constantCoeff.mpr hx.isUnit

variable {R K : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] [Field K] [CharZero K]

def thin (x : J.pts R) (z : R) : Prop :=
  ∃ b : (J.pol.L.fiber x).Frame, b.coord (J.θ.app x) ∣ z

def sum (p q r : Cpt R) : J.pts R :=
  J.α.app _ p + J.α.app _ q + J.α.app _ r

omit [IsLocalRing R] in
theorem map_sum {S : Type} [CommRing S] [Algebra ℚ S] (i : R →+* S)
    (p q r : Cpt R) :
    J.toGS.map i (Subsingleton.elim _ _) (sum p q r) = sum (p.map i) (q.map i) (r.map i) := by
  simp only [sum, map_add, J.α.map_app]

omit [IsLocalRing R] in
theorem neg_sum (i : R →+* K) (hi : Function.Injective i) (p q r : Cpt R) :
    -sum p q r = sum p.flip q.flip r.flip := by
  apply J.toGS.map_injective_sep hi (b := algebraMap ℚ K) (Subsingleton.elim _ _)
  rw [map_neg, map_sum, map_sum]
  simp only [sum, Cpt.map_flip, J.isJac.app_flip, neg_add]

theorem narrow (p q r : Cpt R) (u : IsUnit (p.x - q.x)) (v : IsUnit (r.x - q.x))
    (z : R) (hz : r.x - p.x ∣ z) :
    thin (sum p q r) z := by
  obtain ⟨b⟩ : Nonempty (J.pol.L.fiber (sum p q r)).Frame := inferInstance
  refine ⟨b, dvd_trans ?_ hz⟩
  let I := Ideal.span {b.coord (J.θ.app (sum p q r))}
  let g := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton]
  change _ ∈ I
  by_cases h : I = ⊤
  · simp [h]
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hx : J.θ.app (sum (p.map g) (q.map g) (r.map g)) = 0 := by
    rw [← J.θ.naturality _ _ (map_sum g p q r)]
    rw [← b.coord_smul_val (J.θ.app _), LineMod.Trans.map_smul,
      (show g (b.coord (J.θ.app _)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self _)), zero_smul]
  have h' := J.transverse _ (p.map g) (q.map g) (r.map g)
    (by simpa using u.map g) (by simpa using v.map g) hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, sub_eq_zero]
  exact congrArg Cpt.x h'

def Glow (i : R →+* K) (e : R →+* k) (q : Cpt k) (p : PairPt K) (z : R) : Prop :=
  e z = 0 ∧ ∃ S T W D : R,
    i S = i z ^ 2 * p.s ∧ i T = i z ^ 2 * p.t ∧ i W = i z ^ 2 * fourth p ∧
    i D = i z ^ 3 * (p.s * fourth p - p.t ^ 2) ∧
    e S = 1 ∧ e T = q.x ∧ e W = q.x ^ 2 ∧ e D = 2 * q.y

omit [Algebra ℚ R] [IsLocalRing R] [CharZero k] in
theorem glow (i : R →+* K) (e : R →+* k) (q : Cpt k) (d : PairPt K)
    (s t a b z : R)
    (hs : d.s = i s) (ht : d.t = i t) (ha : d.a = i a) (hb : d.b = i b)
    (hz : z * (1-b) = t) (hnt : i t ≠ 0)
    (ez : e z = 0) (es : e s = q.x) (eb : e b = -1)
    (ea : e a * q.x + e b = q.y) :
    ∃ p : PairPt K, rep p = onePt (Cpt.seed K) + rep d ∧ Glow i e q p z := by
  have hz' := congrArg i hz
  rw [map_mul, map_sub, map_one] at hz'
  have nz : i z ≠ 0 := left_ne_zero_of_mul (hz'.symm ▸ hnt)
  let c := (i z)⁻¹
  let l := d.a - d.s*c
  have hc : i z * c = 1 := mul_inv_cancel₀ nz
  obtain ⟨p, hp, ps, pt, -, -, -, pw⟩ := stride d c l (ht.symm ▸ hnt)
    (by rw [ht, hb, ← hz', ← mul_assoc, mul_comm c, hc, one_mul]) rfl
  let L := z*a - s
  let S := 1 - z^2*s
  let T := z^2*(1-t) - 2*L - s*S
  let W := L^2 - S*t - z^2
  have hL : i L = i z * l := by
    simp only [L, map_sub, map_mul, l, ha, hs]
    linear_combination i s * hc
  have hS : i S = i z ^ 2 * p.s := by
    rw [ps, hs, mul_sub, ← mul_pow, hc]
    simp [S]
  have hT : i T = i z ^ 2 * p.t := by
    simp only [T, map_sub, map_mul, map_one, map_pow, map_ofNat, hL, hS, pt, ht, hs]
    linear_combination 2 * i z * l * hc
  have hW : i W = i z ^ 2 * fourth p := by
    simp only [W, map_sub, map_mul, map_pow, hL, hS, pw, ht]
    ring
  let T' := z*(1-t) - 2*a + z*s^2
  let W' := a*(L-s) - S*(1-b) - z
  have ht' : z*T' = T-s := by dsimp [T, T', L, S]; ring
  have hw' : z*W' = W-s^2 := by
    dsimp only [W, W', L]
    linear_combination -S * hz
  let D := S*W' - z*s^3 - T'*(T+s)
  have hD : z*D = S*W - T^2 := by
    have h : S = 1 - z^2*s := rfl
    dsimp only [D]
    linear_combination S * hw' - (T+s) * ht' - s^2 * h
  have et : e t = 0 := by rw [← hz, map_mul, ez, zero_mul]
  have eS : e S = 1 := by simp [S, ez]
  have eL : e L = -q.x := by simp [L, ez, es]
  have eT : e T = q.x := by simp [T, ez, es, eL, eS, map_ofNat]; ring
  refine ⟨p, hp, ez, S, T, W, D, hS, hT, hW, ?_, eS, eT, by simp [W, eL, ez, et], ?_⟩
  · apply mul_left_cancel₀ nz
    rw [← map_mul, hD, map_sub, map_mul, map_pow, hS, hW, hT]; ring
  · simp [D, W', T', eS, eL, eT, es, ez, eb, map_ofNat, ← ea]
    ring

theorem withArc (q : Cpt k) (hx : q.x ≠ 0) {T : Prop}
    (run : ∀ {R K : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R]
      [Field K] [CharZero K] (i : R →+* K) (e : R →+* k)
      (x : J.pts R) (p : PairPt K) (z : R),
      Function.Injective i → J.toGS.map i (Subsingleton.elim _ _) x = rep p →
      J.toGS.map e (Subsingleton.elim _ _) x = onePt q →
      thin x z → thin (-x) z → Glow i e q p z → T) : T := by
  refine withLeaf k ?_
  intro R K _ _ _ _ _ j i e r hj hi hu hn hr
  let q' := q.map j
  have hq : q'.map e = q := by ext <;> simp [q', hj]
  have eqx : e q'.x = q.x := hj _
  have erx : e r.x = 0 := congrArg Cpt.x hr
  have u : IsUnit q'.x := hu _ (eqx.symm ▸ hx)
  have v : IsUnit (q'.x - r.x) := hu _ (by simpa [eqx, erx])
  obtain ⟨a, ha⟩ : q'.x - r.x ∣ q'.y - r.y := v.dvd
  let b := r.y - a*r.x
  have hq' : a*q'.x + b = q'.y := by dsimp only [b]; linear_combination -ha
  have hr' : a*r.x + b = r.y := by dsimp only [b]; ring
  obtain ⟨d, hd, ds, dt, da, db⟩ := chord (q'.map i) (r.map i) (i a) (i b)
    (sub_ne_zero.mp (by simpa using (v.map i).ne_zero))
    (by simpa using congrArg i hq') (by simpa using congrArg i hr')
  have eb : e b = -1 := by
    simp only [b, map_sub, map_mul, erx, mul_zero, sub_zero]
    exact congrArg Cpt.y hr
  have ea : e a * q.x + e b = q.y := by
    rw [← eqx, ← map_mul, ← map_add, hq']; exact hj _
  have f : IsUnit (1-b) := hu _ (by rw [map_sub, map_one, eb]; norm_num)
  obtain ⟨n, hf⟩ : 1-b ∣ q'.x := f.dvd
  let z := r.x * n
  obtain ⟨p, hp, hg⟩ := glow i e q d (q'.x + r.x) (q'.x * r.x) a b z
    (by simpa using ds) (by simpa using dt) da db
    (by rw [hf]; dsimp only [z]; ring) (by rw [map_mul]; exact mul_ne_zero (u.map i).ne_zero hn)
    (by simp [z, erx]) (by simp [eqx, erx]) eb ea
  have u' : IsUnit ((Cpt.seed R).x - q'.x) := by simpa
  have v' : IsUnit (r.x - q'.x) := by simpa using v.neg
  have hz : r.x - (Cpt.seed R).x ∣ z := by simp [z]
  refine run i e (sum (Cpt.seed R) q' r) p z hi ?_ ?_ (narrow _ _ _ u' v' _ hz) ?_ hg
  · rw [map_sum, hp, hd, Cpt.map_seed, sum, add_assoc]; rfl
  · rw [map_sum, hr, hq, Cpt.map_seed, sum, J.isJac.app_flip]
    unfold onePt; abel
  · rw [neg_sum i hi]
    exact narrow (Cpt.seed R).flip q'.flip r.flip u' v' _ hz

end Arc

public theorem light {k : Type} [Field k] [CharZero k] (q : Cpt k) (hx : q.x ≠ 0) (hy : q.y ≠ 0)
    {T : Prop} (run :
      ∀ {R K : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] [Field K] [CharZero K]
        (i : R →+* K) (e : R →+* k) (x : J.pts R) (p : PairPt K) (z : R),
        let thin (u : J.pts R) := ∃ b : (J.pol.L.fiber u).Frame, b.coord (J.θ.app u) ∣ z
        Function.Injective i → J.toGS.map i (Subsingleton.elim _ _) x = rep p →
        thin x → thin (-x) → e z = 0 →
        ∀ s t r d : R,
          i s = i z ^ 2 * p.s → i t = i z ^ 2 * p.t → i r = i z ^ 2 * fourth p →
          i d = i z ^ 3 * (p.s * fourth p - p.t ^ 2) →
          e s = 1 → e t = q.x → e r = q.x ^ 2 → e d ≠ 0 → T) :
    T := by
  refine withArc q hx ?_
  intro R K _ _ _ _ _ i e x p z hi h _ t u g
  obtain ⟨ez, S, T', W, D, hS, hT, hW, hD, eS, eT, eW, eD⟩ := g
  exact run i e x p z hi h t u ez S T' W D hS hT hW hD eS eT eW
    (by rw [eD]; exact mul_ne_zero (by norm_num) hy)

public theorem sweep (T : ∀ {K : Type} [Field K] [CharZero K], J.pts K → Prop)
    (pairs : ∀ {K : Type} [Field K] [CharZero K] (p : PairPt K), T (rep p))
    (specialize : ∀ {R K k : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R]
      [Field K] [CharZero K] [Field k] [CharZero k]
      (i : R →+* K) (e : R →+* k), Function.Injective i →
      ∀ (x : J.pts R) (y : J.pts K) (z : J.pts k),
        J.toGS.map i (Subsingleton.elim _ _) x = y → J.toGS.map e (Subsingleton.elim _ _) x = z →
        ∀ (v : Fin 4 → R) (b : K), i ∘ v = b • κ y → e ∘ v = κ z → T y → T z)
    {K : Type} [Field K] [CharZero K] (x : J.pts K) : T x := by
  have single {k : Type} [Field k] [CharZero k] (q : Cpt k) (hx : q.x ≠ 0) :
      T (onePt q) := by
    refine withArc q hx ?_
    intro R F _ _ _ _ _ i e x p z hi h h' _ _ g
    obtain ⟨ez, S, U, W, D, hS, hU, hW, -, eS, eU, eW, -⟩ := g
    refine specialize i e hi x _ _ h h' ![z^2,S,U,W] (i z ^ 2) ?_ ?_ (pairs p)
    · rw [κ_rep]; funext m
      fin_cases m <;> simp [mainVec, hS, hU, hW]
    · rw [κ_onePt]; funext m
      fin_cases m <;> simp [rim, ez, eS, eU, eW]
  have edge (q : Cpt K) : T (onePt q) := by
    by_cases hx : q.x = 0
    · refine withLeaf K ?_
      intro R F _ _ _ _ _ j i e r _ hi _ hn hr
      obtain ⟨p, pn, hp⟩ : ∃ p : Cpt R, i p.x ≠ 0 ∧ p.map e = q := by
        have y : q.y ^ 2 = 1 := by simpa [hx, quintic] using q.eqn
        rcases sq_eq_one_iff.mp y with y|y
        · refine ⟨r.flip, hn, ?_⟩
          rw [Cpt.map_flip, hr]; ext <;> simp [hx, y]
        · refine ⟨r, hn, ?_⟩
          rw [hr]; ext <;> simp [hx, y]
      subst q
      refine specialize i e hi (J.α.app _ p) (onePt (p.map i)) _
        (J.α.map_app ..) (J.α.map_app ..) (rim p.x) 1 ?_ ?_ (single _ pn)
      · rw [one_smul, κ_onePt, ← rim_map, Cpt.map_x]
      · rw [κ_onePt, ← rim_map, Cpt.map_x]
    · exact single q hx
  rcases cases_J x with rfl | ⟨q, rfl⟩ | ⟨p, rfl⟩
  case inr.inl => exact edge q
  case inr.inr => exact pairs p
  refine withLeaf K ?_
  intro R F _ _ _ _ _ j i e r _ hi hu hn hr
  have ex : e r.x = 0 := congrArg Cpt.x hr
  have ey : e r.y = -1 := congrArg Cpt.y hr
  let a := (i r.y - 1) / i r.x
  obtain ⟨d, hd, ds, dt, da, -⟩ := chord (Cpt.seed F) (r.map i) a 1 hn.symm
    (by simp) (by simp [a, div_mul_cancel₀ _ hn])
  simp only [Cpt.seed_x, Cpt.map_x, zero_add, zero_mul] at ds dt
  obtain ⟨z, hz⟩ : r.y-1 ∣ r.x :=
    (hu _ (by rw [map_sub, ey, map_one]; norm_num)).dvd
  have ez : e z = 0 := by
    rw [hz, map_mul, map_sub, ey, map_one] at ex
    exact (mul_eq_zero.mp ex).resolve_left (by norm_num)
  have az : a * i z = 1 := by
    dsimp only [a]
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hn]
    simpa using congrArg i hz.symm
  refine specialize i e hi (J.α.app _ (Cpt.seed R) + J.α.app _ r) _ _ ?_ ?_
    ![z^2, z^2*r.x, 0, 1 - z^2*(r.x^3 + r.x + 1)] (i z ^ 2) ?_ ?_ (pairs d)
  · rw [map_add, J.α.map_app, J.α.map_app, Cpt.map_seed, hd]; rfl
  · rw [map_add, J.α.map_app, J.α.map_app, Cpt.map_seed, hr, J.isJac.app_flip,
      add_neg_cancel]
  · rw [κ_rep]; funext m
    fin_cases m <;> simp [mainVec, ds, dt, fourth, da]
    linear_combination -(1+a*i z) * az
  · rw [κ_zero]; funext m
    fin_cases m <;> simp [ori, ez]

open Interp136

def data (p : PairPt ℚ) : MyPt := ⟨p.s,p.t,p.a,p.b⟩

theorem data_step (p : PairPt ℚ) (ht : p.t ≠ 0) :
    ∃ p' : PairPt ℚ, rep p' = onePt (Cpt.seed ℚ) + rep p ∧
      data p' = step (data p) := by
  obtain ⟨p', h, hs, -, ht', ha, hb, -⟩ :=
    stride p _ _ ht (div_mul_cancel₀ _ ht) rfl
  refine ⟨p', h, ?_⟩
  rw [mul_comm p.t, ← div_eq_iff ht] at ht'
  simp only [data, step]
  rw [← sq, ← hs, ht', ha, hb, neg_sub]

theorem data_sample (n : ℕ) (hn : n ≤ 97) :
    ∃ p : PairPt ℚ, rep p = (n+3) • onePt (Cpt.seed ℚ) ∧ data p = sample n := by
  induction n with
  | zero =>
    obtain ⟨p, h, hs, ht, ha, hb⟩ := start (K := ℚ)
    refine ⟨p, h, ?_⟩
    norm_num [data, hs, ht, ha, hb, sample]
  | succ n ih =>
    obtain ⟨p, h, hd⟩ := ih (by omega)
    have := sample_t n hn
    rw [← hd] at this
    rw [show n.succ + 3 = (n+3)+1 from rfl, succ_nsmul', ← h, sample, ← hd]
    exact data_step p this

public theorem lantern_sample (n : ℕ) (hn : n ≤ 97) :
    κ ((n + 3) • onePt (Cpt.seed ℚ)) = k (sample n) := by
  obtain ⟨p, h, hd⟩ := data_sample n hn
  rw [← h, ← hd, κ_rep]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern
