import Mathlib.RingTheory.Support
import OAI.Geometry.ExoticSphere.FrickeCubic
import OAI.Geometry.ExoticSphere.LaurentRescaling

/-!
For matched handle traces, assume all polar coefficients vanish modulo a prime and the four constant
products remain algebraically independent there. Rescaling and polynomial rigidity force the polar
coefficients to vanish in the domain.
-/

/-! ## Polarization computations in the sweep ring -/

namespace OAI.Geometry.ExoticSphere.TraceRigidity

variable (R G : Type*) [CommRing R] [Group G]

structure PolarizedTrace where
  trace : G → R
  trace_one : trace 1 = 2
  cyclic x y : trace (x*y) = trace (y*x)
  polarized a b c : trace a*trace b*trace c - trace a*trace (b*c)-trace b*trace (c*a)-trace c*trace (a*b) + trace (a*b*c)+trace (a*c*b) = 0

end OAI.Geometry.ExoticSphere.TraceRigidity

namespace OAI.Geometry.ExoticSphere.TraceRigidity

noncomputable section

abbrev Handle := Fin 3

set_option backward.isDefEq.respectTransparency false in
inductive Coordinate | x | xInv | xSq | xInvSq | detX | detXInv
                 | y | yInv | ySq | yInvSq | detY | detYInv
                 | z | zInv | comm | commInv deriving DecidableEq, Fintype

abbrev TraceData (R : Type*) := Coordinate → R

abbrev Triple (R : Type*) := Handle → TraceData R

open Coordinate
namespace TraceData

variable {R S : Type*} [CommRing R] [CommRing S]

structure TraceIdentities (t : TraceData R) : Prop where
  detX_mul_inv : t detX * t detXInv = 1
  detY_mul_inv : t detY * t detYInv = 1
  traceX_inv : t detX * t xInv = t x
  traceY_inv : t detY * t yInv = t y
  traceXY_inv : (t detX * t detY) * t zInv = t z
  traceX_sq : t xSq = t x ^ 2 - 2 * t detX
  traceY_sq : t ySq = t y ^ 2 - 2 * t detY
  traceX_inv_sq : t xInvSq = t xInv ^ 2 - 2 * t detXInv
  traceY_inv_sq : t yInvSq = t yInv ^ 2 - 2 * t detYInv
  trace_comm_inv : t commInv = t comm
  trace_comm : t detX*t detY*t comm = t detY*(t x)^2 + t detX*(t y)^2 + (t z)^2 - t x*t y*t z - 2*t detX*t detY

lemma TraceIdentities.map {t : TraceData R} (e : TraceIdentities t) (f : R →+* S) :
    TraceIdentities (f ∘ t) := by
  constructor
  all_goals dsimp only [Function.comp_apply]; try simp only [←map_mul,←map_pow,show (1:S)=f 1 by rw [map_one],
    show (2:S)=f 2 by rw [map_ofNat],←map_mul,←map_add,←map_sub]
  all_goals first | rw [e.detX_mul_inv] | rw [e.detY_mul_inv] | rw [e.traceX_inv] | rw [e.traceY_inv] | rw [e.traceXY_inv] | rw [e.traceX_sq] | rw [e.traceY_sq] | rw [e.traceX_inv_sq] | rw [e.traceY_inv_sq] | rw [e.trace_comm_inv] | rw [e.trace_comm]

/-- Evaluate the abelianization grading on each letter. -/
def weight (a b : Rˣ) : Coordinate → Rˣ
 | x => a
 | xInv => a⁻¹
 | xSq | detX => a^2
 | xInvSq | detXInv => (a⁻¹)^2
 | y => b
 | yInv => b⁻¹
 | ySq | detY => b^2
 | yInvSq | detYInv => (b⁻¹)^2
 | z => a*b
 | zInv => (a*b)⁻¹
 | Coordinate.comm | commInv => 1

def weighted (t : TraceData R) (a b : Rˣ) : TraceData R := fun l => (weight a b l : R)*t l

lemma TraceIdentities.weight {t : TraceData R} (e : TraceIdentities t) (a b : Rˣ) :
    TraceIdentities (weighted t a b) := by
  set α := (a : R)
  set ᾳ := (↑(a⁻¹) : R)
  set β := (b : R)
  set ῃ := (↑(b⁻¹) : R)
  have ha : α * ᾳ = 1 := by simp [α,ᾳ]
  have hb : β * ῃ = 1 := by simp [β,ῃ]
  constructor
  all_goals simp only [weighted, TraceData.weight, Units.val_pow_eq_pow_val, Units.val_mul, mul_inv_rev,
    Units.val_one]
  · change α^2*t detX * (ᾳ^2*t detXInv) = _
    calc _ = (α*ᾳ)^2*(t detX*t detXInv) := by ring
         _ = _ := by rw [ha,e.detX_mul_inv]; simp
  · change β^2*t detY * (ῃ^2*t detYInv) = _
    calc _ = (β*ῃ)^2*(t detY*t detYInv) := by ring
         _ = _ := by rw [hb,e.detY_mul_inv]; simp
  · change α^2*t detX * (ᾳ*t xInv) = _
    calc _ = α*(α*ᾳ)*(t detX*t xInv) := by ring
         _ = _ := by rw [ha,e.traceX_inv,mul_one]
  · change β^2*t detY * (ῃ*t yInv) = _
    calc _ = β*(β*ῃ)*(t detY*t yInv) := by ring
         _ = _ := by rw [hb,e.traceY_inv,mul_one]
  · change α^2*t detX * (β^2*t detY) * (ῃ*ᾳ*t zInv) = _
    calc _ = (α*β)*(α*ᾳ)*(β*ῃ)*(t detX*t detY*t zInv) := by ring
         _ = _ := by rw [ha,hb,e.traceXY_inv,mul_one,mul_one]
  · rw [e.traceX_sq]; ring
  · rw [e.traceY_sq]; ring
  · rw [e.traceX_inv_sq]; ring
  · rw [e.traceY_inv_sq]; ring
  · rw [e.trace_comm_inv]
  · linear_combination α^2*β^2*e.trace_comm

end TraceData
namespace Triple
variable {R S : Type*} [CommRing R] [CommRing S]

structure Matched (g : Triple R) : Prop where
  firstX_firstComm : g 0 x * g 0 xInv = g 0 comm * g 0 commInv
  firstX_thirdY : g 0 x * g 0 xInv = g 2 y * g 2 yInv
  firstY_secondComm : g 0 y * g 0 yInv = g 1 comm * g 1 commInv
  secondX_thirdX : g 1 x * g 1 xInv = g 2 x * g 2 xInv
  secondY_thirdComm : g 1 y * g 1 yInv = g 2 comm * g 2 commInv

lemma Matched.map {g : Triple R} (e : Matched g) (f : R →+* S) : Matched (fun i => f ∘ g i) := by
  constructor <;> dsimp only [Function.comp_apply] <;> simp only [←map_mul]
  all_goals first | solve | rw [e.firstX_firstComm] | solve | rw [e.firstX_thirdY] | solve | rw [e.firstY_secondComm] | solve | rw [e.secondX_thirdX] | solve | rw [e.secondY_thirdComm]

lemma Matched.weight {g : Triple R} (e : Matched g) (a b : Handle → Rˣ) :
    Matched (fun i => TraceData.weighted (g i) (a i) (b i)) := by
  have hu (a : Rˣ) (x y : R) : ((a:R) * x) * ((↑(a⁻¹):R) * y) = x*y := by rw [mul_mul_mul_comm]; simp
  constructor
  all_goals simp only [TraceData.weighted, TraceData.weight, Units.val_one, one_mul, hu]
  all_goals first | exact e.firstX_firstComm | exact e.firstX_thirdY | exact e.firstY_secondComm | exact e.secondX_thirdX | exact e.secondY_thirdComm

end Triple
end

end OAI.Geometry.ExoticSphere.TraceRigidity

namespace OAI.Geometry.ExoticSphere.TraceRigidity

noncomputable section
open Polynomial _root_.Algebra
open scoped Polynomial
open Coordinate
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace IndependentPair
-- Use even powers only.
variable {K : Type*} [CommRing K] [NoZeroDivisors K] [Nontrivial K] [Algebra K F]

omit [Nontrivial K] in
lemma of_sq {u v : F} (h : IndependentPair K (u^2) (v^2)) : IndependentPair K u v := by
  rw [IndependentPair.iff] at h ⊢
  refine ⟨fun ht => h.1 (pow_two u ▸ ht.mul ht), fun hv => h.2 ?_⟩
  have e : IsAlgebraic (adjoin K ({u^2} : Set F)) u := by
    let E := adjoin K ({u^2} : Set F)
    let s : E := ⟨u^2, subset_adjoin (by simp)⟩
    refine ⟨X^2-C s, fun h => ?_, ?_⟩
    · have w := congrArg (fun t : Polynomial E => t.coeff 2) h; simp [coeff_X_pow] at w
    · change Polynomial.eval₂ (algebraMap E F) u _ = _
      simp only [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X]; exact sub_self _
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic
    (s := ({u} : Set F)) (by rintro x m; have hz : x = u := Set.mem_singleton_iff.mp m.1; subst x; exact e)
    (pow_two v ▸ hv.mul hv)

lemma adjoin_algebraic {u v w : F} (ind : IndependentPair K u v) (ew : IsAlgebraic K w) :
    IndependentPair (adjoin K ({w} : Set F)) u v := by
  let E := adjoin K ({w} : Set F)
  have : Algebra.IsAlgebraic K E := ⟨fun ⟨r, er⟩ => by

    have e : IsAlgebraic K r :=
      Algebra.adjoin_induction (fun y hy => Set.mem_singleton_iff.mp hy ▸ ew)
      (isAlgebraic_algebraMap (R := K) (A := F)) (fun _ _ _ _ h g => h.add g) (fun _ _ _ _ h g => h.mul g) er
    exact (isAlgebraic_algHom_iff E.val Subtype.val_injective).mp e
    ⟩
  exact AlgebraicIndependent.extendScalars _ ind

end IndependentPair
namespace Triple

def invariants (g : Triple F) : Fin 4 → F :=
  ![g 0 Coordinate.x*g 0 xInv, g 0 y*g 0 yInv, g 1 x*g 1 xInv, g 1 y*g 1 yInv]

lemma invariants_map {L : Type*} [Field L] (f : F →+* L) (g : Triple F) :
    invariants (fun i => f ∘ g i) = f ∘ invariants g := by
  funext j; fin_cases j <;> simp [invariants]

lemma invariants_weight (g : Triple F) (a b : Handle → Fˣ) :
    invariants (fun i => TraceData.weighted (g i) (a i) (b i)) = invariants g := by
  have hu (a : Fˣ) (x y : F) : ((a:F)*x) * ((↑(a⁻¹):F) * y) = x*y := by rw [mul_mul_mul_comm]; simp
  funext j; fin_cases j <;> exact hu ..

variable (k)

def Independent (g : Triple F) := AlgebraicIndependent k g.invariants

variable {k}

lemma Independent.map {G : Type*} [Field G] [Algebra k G] (f : F →ₐ[k] G) {g : Triple F}
    (e : g.Independent k) :
    Independent k (fun i => f ∘ g i) := by
  unfold Independent
  rw [show (fun i => ((f) ∘ g i)) = (fun i => f.toRingHom ∘ g i) from rfl, invariants_map]
  exact AlgebraicIndependent.map' (f := f) e f.injective

lemma Independent.weight {g : Triple F} (e : Independent k g) (a b : Handle → Fˣ) :
    Independent k (fun i => TraceData.weighted (g i) (a i) (b i)) := by
  unfold Independent; rw [invariants_weight]; exact e

end Triple
namespace TraceData

lemma TraceIdentities.normalize_determinants [IsAlgClosed F] {f : TraceData F[X]}
    (l : TraceIdentities f) :
    ∃ a b : Fˣ,
    let v := f.weighted (Units.map C.toMonoidHom a) (Units.map C.toMonoidHom b)
    v detX = 1 ∧ v detY = 1 := by
  have solve (P Q : F[X]) (h : P*Q = 1) :
      ∃ a : Fˣ, C (a : F) ^2 * P = 1 := by
    have hq : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Q, h⟩
    have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hq)
    let s : F := P.coeff 0
    have hn : s ≠ 0 := fun hh => hq.ne_zero (he.trans (by change C s = _; rw [hh, map_zero]))
    obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq s⁻¹ (n := 2) (by norm_num)
    have hr : r ≠ 0 := fun h => (by simp [h] at e; exact hn e.symm)
    refine ⟨Units.mk0 r hr, ?_⟩
    rw [Units.val_mk0, ←map_pow, e, he, ← map_mul]
    change C (s⁻¹*s) = _
    rw [inv_mul_cancel₀ hn, map_one]
  obtain ⟨a, ea⟩ := solve _ _ l.detX_mul_inv
  obtain ⟨b, eb⟩ := solve _ _ l.detY_mul_inv
  exact ⟨a, b, ea, eb⟩

lemma weight_const (a b : Fˣ) (i : Coordinate) :
    weight (Units.map C.toMonoidHom a) (Units.map C.toMonoidHom b) i =
      Units.map (C (R:=F)).toMonoidHom (weight a b i) := by cases i <;> simp [weight]

lemma natDegree_weighted (a b : Fˣ) (f : TraceData F[X]) (i) :
    ((TraceData.weighted f (Units.map C.toMonoidHom a) (Units.map C.toMonoidHom b)) i).natDegree =
      (f i).natDegree := by
  rw [weighted, weight_const]; exact natDegree_C_mul (weight a b i).ne_zero

lemma constant_weight (a b : Fˣ) (f : TraceData F[X]) :
    constantCoeff ∘ weighted f (Units.map C.toMonoidHom a) (Units.map C.toMonoidHom b) =
      weighted (constantCoeff ∘ f) a b := by
  funext i
  simp only [Function.comp_apply, weighted, map_mul, weight_const]
  rw [show (↑(Units.map C.toMonoidHom (weight a b i)) : F[X]) = C (↑(weight a b i) : F) from rfl]; simp

end TraceData

namespace Triple

private lemma independent_second {u : Fin 4 → F} (h : AlgebraicIndependent k u) :
    IndependentPair (adjoin k ({u 1} : Set F)) (u 2) (u 3) := by
  have m := AlgebraicIndependent.adjoin_of_disjoint h (s := ({1} : Set (Fin 4))) (t := {2, 3})
    (by rw [Set.disjoint_singleton_left]; decide)
  have e : adjoin k ({u 1} : Set F)=adjoin k (u '' {1}) := by rw [Set.image_singleton]
  apply (congrArg (fun A : Subalgebra k F => IndependentPair A (u 2) (u 3)) e).mpr
  let g : Fin 2 → (({2, 3} : Set (Fin 4)) : Type) := ![⟨2, by simp⟩, ⟨3, by simp⟩]
  have t := m.comp g (by decide : Function.Injective g)
  unfold IndependentPair
  convert t using 2
  ext i; fin_cases i <;> rfl

private lemma independent_first {u : Fin 4 → F} (h : AlgebraicIndependent k u) :
    IndependentPair k (u 0) (u 1) := by
  let g : Fin 2 → Fin 4 := ![0, 1]
  have m := h.comp g (by decide : Function.Injective g); unfold IndependentPair
  convert m using 2; ext i; fin_cases i <;> rfl

set_option maxRecDepth 8192 in
/-- The last part of the pole proof on the reduced polynomials, starting with determinant
already normalized. -/
private theorem constant_of_det_one {t : Triple F[X]} (h : ∀ i, TraceData.TraceIdentities (t i))
    (m : Matched t)
    (u : Independent k (fun i => constantCoeff ∘ t i)) (p1 : ∀ i, t i detX = 1)
    (q1 : ∀ i, t i detY = 1) (i l) : (t i l).natDegree = 0 := by
  let U := invariants (fun i => constantCoeff ∘ t i)
  have indep : AlgebraicIndependent k U := u
  have ix i : t i xInv = t i x := by simpa [p1,one_mul] using (h i).traceX_inv
  have iy i : t i yInv = t i y := by simpa [q1,one_mul] using (h i).traceY_inv
  have iz i : t i zInv = t i z := by simpa [p1,q1,one_mul] using (h i).traceXY_inv
  have id i : t i commInv = t i comm := (h i).trace_comm_inv
  have hov (j : Handle) (w : F[X]) (hv : t j comm = w) :
      (t j x)^2+(t j y)^2+(t j z)^2-t j x*t j y*t j z = w+2 := by
    have v := (h j).trace_comm
    rw [p1, q1, hv] at v
    linear_combination -v
  have sq0 := m.firstX_firstComm
  rw [id, ix, ←pow_two, ←pow_two] at sq0
  obtain ⟨e, he⟩ : ∃ e : k, t 0 comm = C (algebraMap k F e)*t 0 x := by
    have hdiff : (t 0 comm - t 0 x)*(t 0 comm + t 0 x)=0 := by linear_combination -sq0
    rcases mul_eq_zero.mp hdiff with h|h
    · exact ⟨1, by simpa using sub_eq_zero.mp h⟩
    exact ⟨-1, by simpa using eq_neg_of_add_eq_zero_left h⟩
  have e0 := hov 0 _ he
  have t0 := independent_first indep
  have t1 := independent_second indep
  change IndependentPair k ((t 0 x).coeff 0*(t 0 xInv).coeff 0)
    ((t 0 y).coeff 0*(t 0 yInv).coeff 0) at t0
  rw [ix, iy, ←pow_two, ←pow_two] at t0
  replace t0 := t0.of_sq
  have w0 : (t 0 x).natDegree+(t 0 y).natDegree+(t 0 z).natDegree = 0 := by
    apply fricke_constant_of_independent_pair k e 0 0 2 _ _ _ (ind := t0)
    simpa [Fricke, map_ofNat] using e0
  have wz (w : F[X]) (h : w.natDegree = 0) := eq_C_of_natDegree_eq_zero h
  have wy := wz (t 0 y) (by omega)
  have sq1 := m.firstY_secondComm
  rw [iy, id, ←pow_two, ←pow_two] at sq1
  have t_z : (t 1 comm).natDegree = 0 := by
    by_contra hh
    have m := congrArg natDegree sq1
    simp only [Polynomial.natDegree_pow, show (t 0 y).natDegree = 0 from by omega] at m
    omega
  have w1 := wz (t 1 comm) t_z
  have e1 := hov 1 _ w1
  let α : F := (t 1 comm).coeff 0
  have hs : α^2 = U 1 := by
    change (t 1 comm).coeff 0^2 = (t 0 y).coeff 0*(t 0 yInv).coeff 0
    simpa only [map_pow, constantCoeff_apply, iy, ←pow_two] using congrArg
      (⇑(constantCoeff : F[X] →+* F)) sq1.symm
  let E := adjoin k ({U 1} : Set F)
  have wA : IndependentPair E ((t 1 x).coeff 0^2) ((t 1 y).coeff 0^2) := by
    unfold E
    change IndependentPair _ ((t 1 x).coeff 0*(t 1 xInv).coeff 0)
      ((t 1 y).coeff 0*(t 1 yInv).coeff 0) at t1
    rw [ix, iy, ←pow_two, ←pow_two] at t1
    exact t1
  have eh : IsAlgebraic E α := by
    let s : E := ⟨U 1, subset_adjoin (by simp)⟩
    refine ⟨X^2-C s, fun h => ?_, ?_⟩
    · have w := congrArg (fun t : Polynomial E => t.coeff 2) h; simp [coeff_X_pow] at w
    · change Polynomial.eval₂ (algebraMap E F) α _ = _
      simp only [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X]; exact sub_eq_zero.mpr hs
  let E' := adjoin E ({α} : Set F)
  have wB : IndependentPair E' _ _ := IndependentPair.adjoin_algebraic (w := α) wA.of_sq eh
  have j1 : (t 1 x).natDegree+(t 1 y).natDegree+(t 1 z).natDegree = 0 := by
    let s : E' := ⟨α, subset_adjoin (by simp)⟩
    apply fricke_constant_of_independent_pair E' 0 0 0 (s+2) _ _ _ (ind := wB)
    have e' : algebraMap (↥E') F (s+2) = α+2 :=
      ((algebraMap (↥E') F).map_add s 2).trans (congrArg (fun w => α+w) (show algebraMap (↥E') F 2 = 2 from (map_ofNat (algebraMap (↥E') F) 2)))
    unfold Fricke
    erw [(algebraMap (↥E') F).map_zero, e', C.map_zero, C.map_add α, map_ofNat (C (R := F)) 2]
    simpa only [zero_mul, add_zero, zero_add] using e1
  have eqx := m.secondX_thirdX; rw [ix, ix, ←pow_two, ←pow_two] at eqx
  have eqy := m.firstX_thirdY; rw [ix, iy, ←pow_two, ←pow_two] at eqy
  have eqz := m.secondY_thirdComm; rw [iy, id, ←pow_two, ←pow_two] at eqz
  have tr {a b : F[X]} (h : a^2 = b^2) (e : a.natDegree = 0) : b.natDegree = 0 := by
    have h := congrArg natDegree h; rw [natDegree_pow, natDegree_pow, e] at h; omega
  have eX := tr eqx (by omega)
  have eY := tr eqy (by omega)
  have eD := tr eqz (by omega)
  have eZ : (t 2 z).natDegree = 0 := by
    by_contra hb
    have e := hov 2 _ rfl
    let Z : F[X] := t 2 z
    have H : Z^2 = t 2 comm + 2+t 2 x*t 2 y*Z - (t 2 x ^2+t 2 y^2) := by dsimp [Z]; linear_combination e
    rw [wz (t 2 comm) eD, wz (t 2 x) eX, wz (t 2 y) eY, show (2 : F[X]) =
        C 2 from by rw [map_ofNat], ←map_mul, ←map_add, ←map_pow C, ←map_pow C, ←map_add] at H
    have w (r s t : F) : (C r+C s*Z-C t).natDegree ≤ Z.natDegree :=
      (natDegree_sub_le ..).trans <| max_le ((natDegree_add_le ..).trans <| max_le (by simp) (natDegree_C_mul_le ..)) (by simp)
    have : (Z^2).natDegree ≤ Z.natDegree := H ▸ w ..
    change Z.natDegree ≠ 0 at hb; rw [natDegree_pow] at this; omega
  have tx (i : Handle) : (t i x).natDegree = 0 ∧ (t i y).natDegree = 0 ∧
      (t i z).natDegree = 0 ∧ (t i comm).natDegree = 0 := by
    fin_cases i
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change (t 0 x).natDegree = _; omega
      · change (t 0 y).natDegree = _; omega
      · change (t 0 z).natDegree = _; omega
      change (t 0 comm).natDegree = _
      rw [he, wz (t 0 x) (by omega), ←map_mul, natDegree_C]
    · change (t 1 x).natDegree = 0 ∧ (t 1 y).natDegree = 0 ∧ (t 1 z).natDegree = 0 ∧
        (t 1 comm).natDegree = 0
      exact ⟨by omega, by omega, by omega, t_z⟩
    exact ⟨eX, eY, eZ, eD⟩
  obtain ⟨j, f, g, v⟩ := tx i
  have ip := (h i).detX_mul_inv
  have iq := (h i).detY_mul_inv
  rw [p1, one_mul] at ip
  rw [q1, one_mul] at iq
  have zero_sq (u : F[X]) (e : u.natDegree = 0) : (u^2-2*1).natDegree = 0 := by
    rw [wz u e, show (2 : F[X]) =
        C 2 from by rw [map_ofNat], mul_one, ←map_pow, ←map_sub, natDegree_C]
  cases l <;> simp only [ix, iy, iz, id, j, f, g, v, (h i).traceX_sq, (h i).traceY_sq, (h i).traceX_inv_sq, (h i).traceY_inv_sq, p1, q1, ip, iq, zero_sq _ j, zero_sq _ f, natDegree_one]

theorem polynomial_constant {t : Triple F[X]} (h : ∀ i, TraceData.TraceIdentities (t i))
    (m : Matched t)
    (u : Independent k (fun i => constantCoeff ∘ t i)) (i l) : (t i l).natDegree = 0 := by
  let L := AlgebraicClosure F
  let e := IsScalarTower.toAlgHom k F L
  let y : Triple L[X] := fun i => mapRingHom e.toRingHom ∘ t i
  have hy (j) : TraceData.TraceIdentities (y j) := (h j).map ..
  have hm : Matched y := m.map ..
  have hup : Independent k (fun i => constantCoeff ∘ y i) := by
    convert u.map e using 1
    funext i l
    change constantCoeff (Polynomial.mapRingHom _ _) = _
    simp
  choose a b ha hb using fun i => (hy i).normalize_determinants
  let tA :=
    fun i => TraceData.weighted (y i) (Units.map Polynomial.C.toMonoidHom (a i))
      (Units.map Polynomial.C.toMonoidHom (b i))
  have eA (i) : TraceData.TraceIdentities (tA i) := (hy i).weight ..
  have hA : Matched tA :=
    hm.weight (fun i => Units.map C.toMonoidHom (a i)) (fun i => Units.map C.toMonoidHom (b i))
  have hT : Independent k (fun i => constantCoeff ∘ tA i) := by
    change Independent _ (fun i => constantCoeff ∘ TraceData.weighted _ _ _)
    simp only [TraceData.constant_weight]
    exact hup.weight ..
  have he : (tA i l).natDegree = 0 := constant_of_det_one eA hA hT ha hb i l
  rw [show tA i = TraceData.weighted (y i) _ _ from rfl, TraceData.natDegree_weighted] at he
  change ((t i l).map e.toRingHom).natDegree = 0 at he
  exact (natDegree_map_eq_of_injective e.toRingHom.injective _).symm.trans he

end Triple
end

end OAI.Geometry.ExoticSphere.TraceRigidity

/-! In matching the series it suffices to test powers n ≤ 0. -/

namespace OAI.Geometry.ExoticSphere

open Function HahnSeries
noncomputable section
namespace TraceRigidity
open Coordinate LaurentSeries
namespace Triple

variable {R S : Type*} {F : Type*} [CommRing S] [CommRing R] [Field F]

def ProductsAgreeThroughZero (a b c d : LaurentSeries R) := ∀ n ≤ 0, (a*b).coeff n = (c*d).coeff n

lemma ProductsAgreeThroughZero.map {a b c d : LaurentSeries R} (f : R →+* S)
    (e : ProductsAgreeThroughZero a b c d) :
    ProductsAgreeThroughZero (mapCoeffs f a) (mapCoeffs f b) (mapCoeffs f c) (mapCoeffs f d) :=
  fun n hn => by rw [←map_mul, ←map_mul,coeff_map,coeff_map,e n hn]

lemma ProductsAgreeThroughZero.pull {a b c d : LaurentSeries R} (f : R →+* S) (hf : Injective f)
    (e : ProductsAgreeThroughZero (mapCoeffs f a) (mapCoeffs f b) (mapCoeffs f c) (mapCoeffs f d)) :
    ProductsAgreeThroughZero a b c d := fun n hn => hf
      (by simpa only [← map_mul, coeff_map] using (e n hn))

lemma ProductsAgreeThroughZero.scale {a b c d : LaurentSeries F} (l : F) (h : l ≠ 0)
    (e : ProductsAgreeThroughZero a b c d) :
    ProductsAgreeThroughZero (LaurentSeries.scale l h a) (LaurentSeries.scale l h b)
      (LaurentSeries.scale l h c) (LaurentSeries.scale l h d) :=
  fun n hn => by rw [←map_mul, ←map_mul,scale_coeff,scale_coeff,e n hn]

lemma ProductsAgreeThroughZero.invert {a b c d : Polynomial F}
    (e : ProductsAgreeThroughZero (LaurentSeries.invert a) (LaurentSeries.invert b)
      (LaurentSeries.invert c) (LaurentSeries.invert d)) :
    a*b = c*d := by
  ext n
  simpa only [← map_mul, invert_coeff] using e (-(n : ℤ)) (by omega)

structure MatchedThroughZero (g : Triple (LaurentSeries R)) : Prop where
  firstX_firstComm : ProductsAgreeThroughZero (g 0 x) (g 0 xInv) (g 0 comm) (g 0 commInv)
  firstX_thirdY : ProductsAgreeThroughZero (g 0 x) (g 0 xInv) (g 2 y) (g 2 yInv)
  firstY_secondComm : ProductsAgreeThroughZero (g 0 y) (g 0 yInv) (g 1 comm) (g 1 commInv)
  secondX_thirdX : ProductsAgreeThroughZero (g 1 x) (g 1 xInv) (g 2 x) (g 2 xInv)
  secondY_thirdComm : ProductsAgreeThroughZero (g 1 y) (g 1 yInv) (g 2 comm) (g 2 commInv)

lemma MatchedThroughZero.pull {g : Triple (LaurentSeries R)} (f : R →+* S) (hf : Injective f)
    (e : MatchedThroughZero (fun i => mapCoeffs f ∘ g i)) : MatchedThroughZero g :=
  ⟨e.firstX_firstComm.pull f hf, e.firstX_thirdY.pull f hf, e.firstY_secondComm.pull f hf,
      e.secondX_thirdX.pull f hf, e.secondY_thirdComm.pull f hf⟩

lemma MatchedThroughZero.map {g : Triple (LaurentSeries R)} (e : MatchedThroughZero g)
    (f : R →+* S) :
    MatchedThroughZero (fun i => mapCoeffs f ∘ g i) :=
  ⟨e.firstX_firstComm.map f, e.firstX_thirdY.map f, e.firstY_secondComm.map f,
      e.secondX_thirdX.map f, e.secondY_thirdComm.map f⟩

lemma MatchedThroughZero.scale {g : Triple (LaurentSeries F)} (e : MatchedThroughZero g) (a : F)
    (n : a ≠ 0) :
    MatchedThroughZero (fun i => LaurentSeries.scale a n ∘ g i) :=
  ⟨e.firstX_firstComm.scale a n, e.firstX_thirdY.scale a n, e.firstY_secondComm.scale a n,
      e.secondX_thirdX.scale a n, e.secondY_thirdComm.scale a n⟩

lemma MatchedThroughZero.invert {g : Triple (Polynomial F)}
    (e : MatchedThroughZero fun i => LaurentSeries.invert ∘ g i) : Matched g :=
  ⟨e.firstX_firstComm.invert, e.firstX_thirdY.invert, e.firstY_secondComm.invert,
      e.secondX_thirdX.invert, e.secondY_thirdComm.invert⟩

lemma MatchedThroughZero.of_matched {g : Triple (LaurentSeries R)} (h : Matched g) :
    MatchedThroughZero g := by
  constructor
  all_goals intro n e
  all_goals first | solve | rw [h.firstX_firstComm] | solve | rw [h.firstX_thirdY] | solve | rw [h.firstY_secondComm] | solve | rw [h.secondX_thirdX] | solve | rw [h.secondY_thirdComm]

end Triple
end TraceRigidity

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Function HahnSeries IsLocalRing MvPolynomial Polynomial
open scoped Polynomial
namespace TraceRigidity
open Coordinate LaurentSeries
namespace TraceData
variable {R S : Type*} [CommRing R] [CommRing S]

lemma TraceIdentities.pull {t : TraceData R} (f : R →+* S) (e : Injective f)
    (h : TraceIdentities (f ∘ t)) :
    TraceIdentities t := by
  constructor
  all_goals apply e; try simp only [map_mul, map_add, map_pow, map_one, map_sub, map_ofNat]
  all_goals first | exact h.detX_mul_inv | exact h.detY_mul_inv | exact h.traceX_inv | exact h.traceY_inv | exact h.traceXY_inv | exact h.traceX_sq | exact h.traceY_sq | exact h.traceX_inv_sq | exact h.traceY_inv_sq | exact h.trace_comm_inv | exact h.trace_comm

end TraceData
namespace Triple
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Four evaluations of `values` over arbitrary ring. -/
def products (t : Triple R) : Fin 4 → R :=
  ![t 0 x * t 0 xInv, t 0 y * t 0 yInv, t 1 x * t 1 xInv, t 1 y*t 1 yInv]

lemma products_map (t : Triple R) (f : R →+* S) : products (fun i => f ∘ t i) = f ∘ products t := by
  ext i; fin_cases i <;> simp [products]

variable (k : Type*) {K : Type*} [Field K] [IsAlgClosed K] [Field k] (L : LocalSubring K)
  (ground : k →+* ↥L.toSubring)
  (t : Triple (LaurentSeries ↥L.toSubring))

abbrev constantTerms {S : Type*} [CommRing S] (t : Triple (LaurentSeries S)) : Triple S :=
  fun i l => (t i l).coeff 0

def IndependentMod {k A : Type*} [Field k] [CommRing A] (f : k →+* A)
    (m : Ideal A) (u : Triple A) :=
  ∀ P : MvPolynomial (Fin 4) k, P ≠ 0 → MvPolynomial.eval₂Hom f (products u) P ∉ m

lemma Independent.of_independentMod {Q F : Type*} [Field F] [CommRing Q] (I : Ideal Q)
    (ground : k →+* Q)
    (u : Triple Q) (g : Q →+* F) (m : IndependentMod ground I u)
    (e : ∀ x, g x = 0 → x ∈ I) :
    letI := (g.comp ground).toAlgebra
    Independent k (fun i => g ∘ u i) := by
  let := (g.comp ground).toAlgebra
  let T := products u
  change AlgebraicIndependent k (products (fun i => g ∘ u i))
  rw [products_map]
  apply algebraicIndependent_iff_injective_aeval.mpr
  let sl := MvPolynomial.eval₂Hom ground T
  let ef : MvPolynomial (Fin 4) k →ₐ[k] F := MvPolynomial.aeval (g ∘ T)
  have eql : ef.toRingHom = g.comp sl := by
    ext <;> simp [ef, sl]; rfl
  intro p q he
  by_contra h
  apply m (p-q) (sub_ne_zero.mpr h); apply e
  change ((g.comp sl) (p-q)) = 0
  rw [←eql]; exact (map_sub ef _ _).trans (sub_eq_zero.mpr he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 350000 in

theorem polar_coeff_zero_valuation (pole : ∀ i j n, n < 0 → (t i j).coeff n ∈
      maximalIdeal L.toSubring)
    (meets : MatchedThroughZero t) (ident : ∀ i, TraceData.TraceIdentities (t i))
    (point : IndependentMod ground (maximalIdeal _) (constantTerms t)) :
    ∀ i j n, n < 0 → (t i j).coeff n = 0 := by
  classical
  let A := L.toSubring

  obtain ⟨V, g⟩ := L.exists_le_valuationSubring
  let B := (V : Type _)
  let bar : A →+* B := Subring.inclusion g.1
  let r (i : Handle × Coordinate) : LaurentSeries K := LaurentSeries.mapCoeffs A.subtype (t i.1 i.2)
  have z i j : (r i).coeff j ∈ V := (g.1 ( (t i.1 i.2).coeff j).2)
  have u : Ideal.comap bar (maximalIdeal B) = maximalIdeal A :=
    ((local_hom_TFAE bar).out 1 5).mp g.2
  have p (i : Handle × Coordinate) j (h : j < 0) :
      (⟨(r i).coeff j, z i j⟩ : B) ∈ maximalIdeal B := by
    change (t i.1 i.2).coeff j ∈ Ideal.comap bar (maximalIdeal B)
    rw [u]; exact pole i.1 i.2 j h
  intro i j n hn
  by_contra w
  obtain ⟨a, ha, e, al, m, b, d, v⟩ := TraceRigidity.exists_rescaling_with_unit_pole V r z p
    (show ∃ i n, HasPolarTerm r i n from ⟨(i, j), n, hn, fun e => w (Subtype.ext e)⟩)
  let liftSeries (i l) := LaurentSeries.scale a ha (r (i, l))
  let inB : Triple (LaurentSeries B) :=
    fun i l => LaurentSeries.restrictCoeffs V.toSubring (liftSeries i l) (al _)
  let back := LaurentSeries.mapCoeffs V.toSubring.subtype
  have hcomp : (fun i => back ∘ inB i) = liftSeries :=
    funext (fun _ => funext (fun _ => LaurentSeries.map_restrictCoeffs ..))
  have keep : MatchedThroughZero inB := by
    apply MatchedThroughZero.pull V.toSubring.subtype Subtype.val_injective
    rw [hcomp]
    exact (meets.map A.subtype).scale a ha
  have held (i) : TraceData.TraceIdentities (inB i) := by
    apply TraceData.TraceIdentities.pull back (LaurentSeries.injective_mapCoeffs _
        Subtype.val_injective)
    rw [congrFun hcomp i]; exact (ident i).map ((LaurentSeries.scale a ha).comp (LaurentSeries.mapCoeffs A.subtype))
  let F := ResidueField B
  let eρ : B →+* F := residue B
  let f := (eρ.comp bar).comp ground
  let := f.toAlgebra
  let left (i l) : LaurentSeries F := LaurentSeries.mapCoeffs eρ (inB i l)
  have residueTip : constantTerms left = (fun i => (eρ.comp bar) ∘ constantTerms t i) := by
    funext i l
    change eρ (⟨a^(0 : ℤ)*((t i l).coeff 0).1, _⟩ : B) = eρ (bar ((t i l).coeff 0))
    apply congrArg eρ; apply Subtype.ext; change a^(0 : ℤ)*_ = _; simp; rfl
  have tail (i l) (n : ℤ) (h : n > 0) : (left i l).coeff n = 0 := by
    apply (residue_eq_zero_iff _).mpr
    apply (V.valuation_lt_one_iff _).mpr
    change V.valuation (a^n * (r (i, l)).coeff n) < 1
    rw [map_mul, show a^n = a^n.toNat by rw [show n = (n.toNat : ℤ) from by omega, zpow_natCast]; simp [max_eq_left h.le], map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by simp) ((V.valuation_le_one_iff _).mpr (z ..)))
      (pow_lt_one₀ (by simp) e (by omega))

  choose D hD using fun i l => LaurentSeries.exists_inverse_polynomial (left i l) (tail i l)
  have hd' : (fun i => LaurentSeries.invert ∘ D i) = left :=
    funext (fun i => funext (fun l => (hD i l).symm))
  have polyMeet : Matched D := by
    apply MatchedThroughZero.invert
    rw [hd']; exact keep.map eρ
  have polyLaw i : TraceData.TraceIdentities (D i) := by
    apply TraceData.TraceIdentities.pull LaurentSeries.invert LaurentSeries.invert_inj
    rw [congrFun hd' i]; exact (held i).map (LaurentSeries.mapCoeffs eρ)
  have td : (fun i => Polynomial.constantCoeff ∘ D i) = constantTerms left := by
    funext i l; change (D i l).coeff 0 = _; rw [← invert_coeff, ←hD]; rfl
  have pin' : Independent k (fun i => Polynomial.constantCoeff ∘ D i) := by
    rw [td, residueTip]
    exact Independent.of_independentMod k _ _ (constantTerms t) (eρ.comp bar) point (by intro x h; rw [←u, Ideal.mem_comap, ←residue_eq_zero_iff]; exact h)
  have ht := Triple.polynomial_constant polyLaw polyMeet pin' m.1 m.2
  let c := D m.1 m.2
  have high : (left m.1 m.2).coeff b = 1 := by
    have H : (inB m.1 m.2).coeff b = 1 := Subtype.ext v
    rw [show left _ _ = LaurentSeries.mapCoeffs _ _ from rfl, LaurentSeries.coeff_map, H, map_one]
  have hb : 0 < (-b).toNat := by omega
  have hc := eq_C_of_natDegree_eq_zero ht
  rw [hD, hc, show b=-(((-b).toNat : ℕ) : ℤ) from by omega, invert_coeff] at high

  rw [Polynomial.coeff_C, ite_eq_right hb.ne'] at high; exact zero_ne_one high

end Triple
end TraceRigidity

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Function HahnSeries IsLocalRing MvPolynomial
open scoped Polynomial
noncomputable section

namespace TraceRigidity
open Coordinate LaurentSeries
namespace Triple
variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] (f : A →+* B)
variable (t : Triple (LaurentSeries A)) (ground : k →+* A)

lemma eval_products_map (P : MvPolynomial (Fin 4) k) :
    MvPolynomial.eval₂Hom (f.comp ground)
      (products (constantTerms (fun i => (mapCoeffs f) ∘ t i))) P =
        f (MvPolynomial.eval₂Hom ground (products (constantTerms t)) P) := by
  rw [MvPolynomial.map_eval₂Hom]
  erw [products_map (t := (constantTerms t))]
  rfl

private theorem polar_coeff_zero_local [IsLocalRing A] [IsDomain A]
    (ht : ∀ i, TraceData.TraceIdentities (t i)) (hs : MatchedThroughZero t)
      (hp : IndependentMod ground (maximalIdeal A) (constantTerms t))
    (p : ∀ i l n, n < 0 → (t i l).coeff n ∈ maximalIdeal A) :
    ∀ i l n, n < 0 → (t i l).coeff n = 0 := by
  let K := AlgebraicClosure (FractionRing A)
  let α := (algebraMap (FractionRing A) K).comp (algebraMap A (FractionRing A))
  have inj :=
    ((algebraMap (FractionRing A) K).injective).comp (IsFractionRing.injective A (FractionRing A))
  let L : LocalSubring K := LocalSubring.range α
  let F : A →+* L.toSubring := α.rangeRestrict
  have eF : IsLocalHom F := IsLocalHom.of_surjective _ α.rangeRestrict_surjective
  have mF (x : A) : F x ∈ maximalIdeal L.toSubring ↔ x ∈ maximalIdeal A := by
    rw [← Ideal.mem_comap, maximalIdeal_comap]
  let r (i l) := (mapCoeffs F) (t i l)
  have four : IndependentMod (F.comp ground) (maximalIdeal L.toSubring) (constantTerms r) := by
    intro P h w
    rw [show r = (fun i => (mapCoeffs F) ∘ t i) from rfl, eval_products_map] at w
    exact hp P h ((mF _).mp w)
  intro i l n hn
  have col := polar_coeff_zero_valuation k L (F.comp ground) r
    (fun a b d i => (mF _).mpr (p a b d i)) (hs.map F)
    (fun i => (ht i).map _) four i l n hn
  exact inj ((by
    change α ((t i l).coeff n) = α 0
    rw [map_zero]; exact congrArg Subtype.val col) : _)

theorem polar_coeff_zero_of_prime [IsDomain A] (I : Ideal A) [I.IsPrime]
    (ht : ∀ i, TraceData.TraceIdentities (t i)) (hs : MatchedThroughZero t)
    (hp : IndependentMod ground I (constantTerms t)) (p : ∀ i l n, n < 0 → (t i l).coeff n ∈ I) :
    ∀ i l n, n < 0 → (t i l).coeff n = 0 := by
  let F := algebraMap A (Localization.AtPrime I)
  have g (x : A) : F x ∈ maximalIdeal (Localization.AtPrime I) ↔ x ∈ I := by
    -- Membership in pullback.
    change x ∈ Ideal.under A (maximalIdeal (Localization.AtPrime I)) ↔ _
    rw [IsLocalization.AtPrime.under_maximalIdeal _ I]
  intro i l n hn
  have e := polar_coeff_zero_local (fun i => mapCoeffs F ∘ t i) (F.comp ground)
    (fun i => (ht i).map _) (hs.map F) (by
      intro P h; rw [eval_products_map]; exact mt ((g _).mp) (hp P h))
    (fun i l n h => (g _).mpr (p i l n h)) i l n hn
  exact FaithfulSMul.algebraMap_injective A (Localization.AtPrime I)
    (e.trans ((map_zero F).symm))

end Triple
end TraceRigidity

end

end OAI.Geometry.ExoticSphere
