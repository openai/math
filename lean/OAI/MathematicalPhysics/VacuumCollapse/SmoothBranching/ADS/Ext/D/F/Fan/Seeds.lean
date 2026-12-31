module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Hard data for splitting

ADS `demit`, "Splitting with prescribed axial indices"; F §F1.

We use planar conservation data. For new configurations the
**weights** can be the same for all rays and columns, standard
rational. For the **velocities** we have to fit a very specific
geometry: on each ray, turn near a common meeting point not far
from the exit, yet avoid a reserved angular neighborhood on exit.
We vary a shape by overall translation.

Here we obtain the shape by perturbing from the four-point stencil
computing a third derivative, plus doubled legs. Having nonzero third
moment makes it easy to see that even squeezed into a tiny velocity
interval, any two translates will already give independent soft
responses (after resolution in a polarization basis).

These are calculations with null momenta in the flat Penrose chart
before chirp corrections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

noncomputable section

open ZoomCalc Filter
open scoped Matrix

section Seed

variable [Request] [Design]

/-- Common pattern, used even for making independent columns. -/
public structure Shape where
  u : Leg → ℝ
  wt : Leg → ℝ

namespace Shape

variable (p : Shape)

public structure Good (n : ℕ) : Prop extends
    Gen.Physical p.u p.wt {k | Small k n} where
  angle (i) : p.u i ∈ Set.Ioo 1 6
  weight (i) : |p.wt i| ∈ Set.Ioo 0.5 4
  cubic : (∑ i, p.wt i * p.u i ^ 3) ≠ 0
  rational : Gen.RatData p.wt

public theorem arity_large : 6 ≤ arity := by
  unfold arity
  eprice []

private theorem seed (m : ℕ) (e : Leg ≃ Fin 4 ⊕ Fin m × Bool) :
    ∃ u w : Leg → ℝ, Gen.Balance u w ∧ 3 ≤ (Finset.univ.image u).card ∧
      (∀ i, u i ∈ Set.Ioo 1 6) ∧ (∀ i, |w i| ∈ Set.Ioo 0.5 4) ∧
      (∑ i, w i * u i ^ 3) ≠ 0 := by
  let u : Leg → ℝ := fun i =>
    (e i).elim ![2,3,4,5] (fun _ => 3)
  let w : Leg → ℝ := fun i =>
    (e i).elim ![1,-3,3,-1] (fun p => if p.2 then 1 else -1)
  have hsum (f : ℝ → ℝ) :
      ∑ i, w i * f (u i) = f 2 + -3 * f 3 + 3 * f 4 + -1 * f 5 := by
    rw [← e.symm.sum_comp]
    simp [u, w, Fintype.sum_prod_type, Fin.sum_univ_four]
  refine ⟨u, w, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h := hsum fun _ => 1
    norm_num at h
    exact h
  · rw [hsum (fun x => x)]
    norm_num
  · rw [hsum (·^2)]
    norm_num
  · have sb (i : Fin 4) : (![2,3,4,5] : Fin 4 → ℝ) i ∈ Finset.univ.image u :=
      Finset.mem_image.mpr ⟨e.symm (.inl i), by simp, by simp [u]⟩
    have inc : {2,3,4} ⊆ Finset.univ.image u := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨sb 0, sb 1, sb 2⟩
    have h := Finset.card_le_card inc
    norm_num at h
    exact h
  · intro i
    unfold u
    cases e i with
    | inl j => fin_cases j <;> norm_num
    | inr => norm_num
  · intro i
    unfold w
    cases e i with
    | inl j => fin_cases j <;> norm_num
    | inr p => cases p with | mk _ b => cases b <;> norm_num
  · rw [hsum (·^3)]
    norm_num

public theorem finite_tests (n : ℕ) : Set.Finite {k | Small k n} := by
  refine (Set.Finite.pi' (fun _ : Leg => Set.finite_Icc (-(n:ℤ)) (n:ℤ))).subset ?_
  intro k hk i
  have h := hk i
  constructor <;> omega

open scoped Topology in
public theorem exists_good [Gen.Planar] (n : ℕ) : ∃ p, Good p n := by
  have hc : 6 ≤ Fintype.card Leg := by simpa using arity_large
  have he : Even (Fintype.card Leg) := by simp [arity]
  obtain ⟨m, hm⟩ := id he
  have hh : Fintype.card Leg = 4 + (m-2) * 2 := by omega
  obtain ⟨u, w, hb, hr, hu, hw, hg⟩ := seed (m-2)
    (Fintype.equivOfCardEq (by simpa using hh))
  have freq := Gen.Planar.physical_rat he hc hb hr (finite_tests n)
  have h : ∀ᶠ z in 𝓝 (u,w),
      (∀ i, z.1 i ∈ Set.Ioo 1 6) ∧ (∀ i, |z.2 i| ∈ Set.Ioo 0.5 4) ∧
        (∑ i, z.2 i * z.1 i ^ 3) ≠ 0 := by
    rw [eventually_and, eventually_and, eventually_all, eventually_all]
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · exact (((continuous_apply i).comp continuous_fst).tendsto _)
        (isOpen_Ioo.mem_nhds (hu i))
    · exact (((continuous_apply i).comp continuous_snd).abs.tendsto _)
        (isOpen_Ioo.mem_nhds (hw i))
    · exact (show ContinuousAt
          (fun z : (Leg → ℝ) × (Leg → ℝ) => ∑ i, z.2 i * z.1 i ^ 3) (u,w) by
        fun_prop).eventually_ne hg
  obtain ⟨⟨u',w'⟩, ⟨hp,_,hwt⟩, hu', hw', hg'⟩ := (freq.and_eventually h).exists
  exact ⟨⟨u',w'⟩, hp, hu', hw', hg', hwt⟩

public def third : ℝ := ∑ i, p.wt i * p.u i ^ 3
public def fourth : ℝ := ∑ i, p.wt i * p.u i ^ 4

variable {p} {n : ℕ}

private theorem shift (h : p.Good n) (t : ℝ) :
    Gen.Balance (fun i => p.u i + t) p.wt ∧
    (∑ i, p.wt i * (p.u i + t)^3) = p.third ∧
    (∑ i, p.wt i * (p.u i + t)^4) = p.fourth + (4*t)*p.third := by
  have add {f g : Leg → ℝ} {r : ℝ} (a b c : ℝ)
      (hf : (∑ i, f i) = r)
      (he : ∀ i, g i = f i + p.wt i * (a + b * p.u i + c * p.u i^2)) :
      (∑ i, g i) = r := by
    calc
      _ = ∑ i, (f i + p.wt i * a + p.wt i * p.u i * b + p.wt i * p.u i^2 * c) :=
        Finset.sum_congr rfl fun i _ => by rw [he]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hf, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, h.mass, h.first, h.second]
        ring
  refine ⟨⟨h.mass, ?_, ?_⟩, ?_, ?_⟩
  · exact add t 0 0 h.first (fun i => by ring)
  · exact add (t^2) (2*t) 0 h.second (fun i => by ring)
  · exact add (t^3) (3*t^2) (3*t) (show (∑ i, _) = p.third from rfl) (by intros; ring)
  · unfold fourth third
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact add (t^4) (4*t^3) (6*t^2) rfl (by intros; ring)

/-! ## Resolving the two poles

Ignore yaw first. In the soft factor we see sums weighted by
the energies, with kernels 1/x and 1/x², where x is the radial
velocity difference. For the two columns we evaluate on two
translated shapes, both squeezed by a small ε; x = q + ε v
where q ≠ 0 is fixed by the meeting geometry and v is velocity
on the translated shape. We scale and recombine rows so the
limits pick out the third and fourth moments.
-/

variable [Zoom] (p)

/-- First pole with zero yaw, q normalized to 1. -/
private def A (z : K) (t : ℝ) : K :=
  ∑ i, K.real (p.wt i) / (1 + z * K.real (p.u i + t))

/-- Second pole. -/
private def B (z : K) (t : ℝ) : K :=
  ∑ i, K.real (p.wt i) / (1 + z * K.real (p.u i + t))^2

private theorem discard {p : Shape} (h : p.Good n) (t : ℝ) {f g : Leg → K}
    (a b c : K)
    (he : ∀ i, f i = g i + K.real (p.wt i) * (a + b * K.real (p.u i + t)
      + c * K.real (p.u i + t)^2)) :
    (∑ i, f i) = ∑ i, g i := by
  have hb := (shift h t).1
  calc
    _ = ∑ i, (g i + K.real (p.wt i) * a + K.real (p.wt i * (p.u i + t)) * b +
        K.real (p.wt i * (p.u i + t)^2) * c) :=
      Finset.sum_congr rfl fun i _ => by
        rw [he, map_mul, map_mul, map_pow]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum,
        ← map_sum, hb.mass, hb.first, hb.second, map_zero]
      ring

private theorem pole_limits {p : Shape} (h : p.Good n) (t : ℝ)
    {z : K} (hz : z ≠ 0) (hz' : Shadows z 0) :
    Shadows ((-1 / z^3) * p.A z t) p.third ∧
    Shadows ((1 / z^4) * (p.B z t - 4 * p.A z t)) (p.fourth + 4*t*p.third) := by
  have D (i) : Shadows (1 + z * K.real (p.u i + t)) 1 := by
    simpa using Shadows.one.add (hz'.mul (.real (p.u i + t)))
  have ne (i) := (D i).ne_zero one_ne_zero
  obtain ⟨_, h3, h4⟩ := shift h t
  constructor
  · have hs (i) : Shadows (K.real (p.wt i * (p.u i + t)^3) / (1 + z * K.real (p.u i + t)))
        (p.wt i * (p.u i + t)^3) := by
      simpa only [div_one] using (Shadows.real (p.wt i * (p.u i + t)^3)).div (D i) one_ne_zero
    rw [← h3, A, Finset.mul_sum]
    refine Eq.mpr (congrArg (Shadows · _) (discard h t (-1/z^3) (1/z^2) (-1/z) ?_))
      (Shadows.sum (fun i _ => hs i))
    intro i
    rw [map_mul, map_pow]
    specialize ne i
    field_simp
    ring
  · have hs (i) : Shadows (K.real (p.wt i * (p.u i + t)^4) / (1 + z * K.real (p.u i + t))^2)
        (p.wt i * (p.u i + t)^4) := by
      simpa only [one_pow, div_one] using
        (Shadows.real (p.wt i * (p.u i + t)^4)).div ((D i).pow 2) (by simp)
    rw [← h4, A, B, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Eq.mpr (congrArg (Shadows · _) (discard h t (-3/z^4) (2/z^3) (-1/z^2) ?_))
      (Shadows.sum (fun i _ => hs i))
    intro i
    rw [map_mul, map_pow]
    specialize ne i
    field_simp
    ring

private theorem pole_det {p : Shape} (h : p.Good n) {t s : ℝ} (hne : s ≠ t)
    {z : K} (hz : ExactPrice 0 z) (hz' : Shadows z 0) :
    ExactPrice 0 (p.A z t * p.B z s - p.A z s * p.B z t) := by
  obtain ⟨ht,ht'⟩ := pole_limits h t hz.ne_zero hz'
  obtain ⟨hs,hs'⟩ := pole_limits h s hz.ne_zero hz'
  have d : Shadows (((-1 / z^3) * (1 / z^4)) * (p.A z t * p.B z s - p.A z s * p.B z t))
      (4 * (s - t) * p.third^2) := by
    convert (ht.mul hs').sub (hs.mul ht') using 1 <;> ring
  have g : p.third ≠ 0 := h.cubic
  have u := d.exactPrice (by simp [g, sub_eq_zero, hne])
  zprice [u, hz]

end Shape

end Seed

open SW.Rosen

variable [Zoom]

namespace Stage

public theorem flat_on (p : KV 4) :
    flat *ᵥ p = ![-p 3, p 1, p 2, -p 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, flat, metric, vec]

public theorem flat_mul : flat * flat = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, flat_on, flat_on, Matrix.one_mulVec]
  ext j
  fin_cases j <;> simp

public theorem flat_inv : flat⁻¹ = flat := Matrix.inv_eq_left_inv flat_mul

public theorem beam_eq (z x : K) : beam z x = ![1, -z, -x, (z^2+x^2)/2] := by
  simp [beam, SW.Rosen.mom, vec, omega, EE.half]
  ring

public theorem soft_dot (z x a b w : K) :
    Tree.dot flat (beam z x) (w • beam (z+a) (x+b)) = -w * (a^2+b^2)/2 := by
  simp [Tree.dot, flat_inv, flat_on, beam_eq, dotProduct, Fin.sum_univ_four]
  ring

public theorem soft_pol (z x a b w : K) (i : Fin 2) :
    let r := flat⁻¹ *ᵥ (w • beam (z+a) (x+b))
    (r ⬝ᵥ (Gen.pol 1 1 ![-z,-x] i *ᵥ r)) =
    w^2 * (if i = 0 then a^2-b^2 else 2*a*b) := by
  intro r
  let c := co 1 1 ![-z,-x]
  have dot (j) : c j ⬝ᵥ r = -w * ![a,b] j := by
    fin_cases j <;> simp [r, flat_inv, flat_on, beam_eq, c, co, vec, dotProduct,
      Fin.sum_univ_four] <;> ring
  have hit (j k) : (r ⬝ᵥ (Matrix.vecMulVec (c j) (c k) *ᵥ r)) =
      (-w * ![a,b] k) * (-w * ![a,b] j) := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm r, dot, dot]
    rw [op_smul_eq_mul, mul_comm]
  have sum : EE.sym (c 0) (c 1) =
      Matrix.vecMulVec (c 0) (c 1) + Matrix.vecMulVec (c 1) (c 0) := rfl
  change r ⬝ᵥ (SW.pols c i *ᵥ r) = _
  rw [SW.pols]
  split
  · rw [Matrix.sub_mulVec, dotProduct_sub, hit, hit]
    simp
    ring
  · rw [sum, Matrix.add_mulVec, dotProduct_add, hit, hit]
    simp
    ring

end Stage

namespace Shape

open Stage

variable [Request] [Design] (p : Shape)

/-- Two response kernels. -/
private def pole (i : Fin 2) (yaw x : K) : K :=
  if i = 0 then -2/(yaw^2+x^2) else (-2*x)/(yaw^2+x^2)

omit [Request] [Design] in
private theorem single (z x yaw y w : K) (ha : yaw ≠ 0) (hw : w ≠ 0) (i : Fin 2) :
    let r := Stage.flat⁻¹ *ᵥ (w • beam (z+yaw) (x+y))
    (r ⬝ᵥ (Gen.pol 1 1 ![-z,-x] i *ᵥ r)) /
        (2 * Tree.dot Stage.flat (beam z x) (w • beam (z+yaw) (x+y))) /
        (if i = 0 then yaw^2 else yaw) =
      w * ((if i = 0 then (yaw^2)⁻¹ else 0) + pole i yaw y) := by
  dsimp only
  have hd : yaw^2 + y^2 ≠ 0 := ne_of_gt (by positivity)
  rw [soft_pol, soft_dot, pole]
  split <;> field_simp <;> ring

omit [Request] [Design] in
private theorem residue {x y : K} (hx : ExactPrice 0 x) (hy : High 0 y) (i : Fin 2) :
    Price 0 (pole i y x) ∧ High 0 (pole i y x - pole i 0 x) := by
  have tr (a : K) (ha : Price 0 a) :
      Price 0 (a/(y^2+x^2)) ∧ High 0 (a/(y^2+x^2)-a/((0:K)^2+x^2)) := by
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
    have nx := hx.ne_zero
    rw [div_sub_div _ _ (by positivity) (by positivity),
      show a*x^2-(y^2+x^2)*a = -y^2*a by ring]
    zprice [hx,hy,ha]
  unfold pole
  split
  · exact tr _ (by zprice [])
  · exact tr _ (by zprice [hx])

/-- Realization of the shape near one meeting. -/
public structure Realized (p : Shape) {C : Cast} (S : Stage C) (t : S.Tx)
    (q : K) (s : ℝ) : Prop where
  wt (j) : S.weight j = K.real (p.wt j)
  vx (j) : S.vx t j - C.vx (S.onRay t) = q + S.ε*K.real (p.u j + s)
  q_exact : ExactPrice 0 q
  ε_exact : ExactPrice 0 S.ε
  tiny : Shadows (S.ε / q) 0

section

variable {p} {n : ℕ} {C : Cast} {S : Stage C} {t : S.Tx} {q : K} {s : ℝ}

public theorem Realized.cross (ht : Realized p S t q s) (i) :
    ExactPrice 0 (S.vx t i - C.vx (S.onRay t)) := by
  have g : Shadows (1 + (S.ε/q)*K.real (p.u i+s)) 1 := by
    simpa using Shadows.one.add (ht.tiny.mul (.real (p.u i+s)))
  rw [ht.vx i, show q+S.ε*K.real (p.u i+s) = q*(1+(S.ε/q)*K.real (p.u i+s)) by
    field_simp [ht.q_exact.ne_zero]]
  zprice [ht.q_exact, g.exactPrice one_ne_zero]

private theorem exact_column (h : p.Good n) (ht : Realized p S t q s)
    (hy : S.yaw (S.onRay t) ≠ 0) (i) :
    S.column t i = ∑ j, S.weight j * pole i (S.yaw (S.onRay t))
                          (S.vx t j - C.vx (S.onRay t)) := by
  let r := S.onRay t
  let k := if i = 0 then (S.yaw r^2)⁻¹ else 0
  have hw : ∑ j, S.weight j = 0 := by rw [funext ht.wt, ← map_sum, h.mass, map_zero]
  conv_rhs => rw [← zero_add (∑ _, _), ← zero_mul k, ← hw, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  dsimp only [column, Tree.softFactor]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have wn : S.weight j ≠ 0 := by rw [ht.wt]; exact (ExactPrice.real (h.nonzero j)).ne_zero
  have he : S.mom t j =
      S.weight j • beam (C.vz r + S.yaw r) (C.vx r + (S.vx t j-C.vx r)) := by
    rw [yaw, add_sub_cancel, add_sub_cancel]
    unfold Stage.mom Gen.momenta beam SW.Rosen.mom
    rw [one_smul]
    rfl
  rw [← mul_add, he]
  exact single _ _ _ _ _ hy wn i

private def limit (p : Shape) (q ε : K) (s : ℝ) (i : Fin 2) : K :=
  if i = 0 then (-2/q^2) * p.B (ε/q) s else (-2/q) * p.A (ε/q) s

private theorem limit_eq (ht : Realized p S t q s) (i) :
    limit p q S.ε s i = ∑ j, S.weight j * pole i 0 (S.vx t j - C.vx (S.onRay t)) := by
  have nq := ht.q_exact.ne_zero
  have e (j) : 1 + S.ε/q*K.real (p.u j+s) = (S.vx t j - C.vx (S.onRay t))/q := by
    rw [ht.vx]
    field_simp
  unfold limit A B pole
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
  split <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;>
    intro j _ <;> rw [ht.wt, e] <;>
    generalize S.vx t j-C.vx (S.onRay t) = x <;>
    by_cases h : x = 0
  · simp [h]
  · field_simp
  · simp [h]
  · field_simp

private theorem near (h : p.Good n) (ht : Realized p S t q s)
    (hy : High 0 (S.yaw (S.onRay t))) (ny : S.yaw (S.onRay t) ≠ 0) (i) :
    Price 0 (S.column t i) ∧ High 0 (S.column t i - limit p q S.ε s i) := by
  have wt (j) : Price 0 (S.weight j) := by rw [ht.wt]; zprice []
  rw [exact_column h ht ny, limit_eq ht, ← Finset.sum_sub_distrib]
  refine ⟨Price.sum (fun j _ => ?_), High.sum (fun j _ => ?_)⟩
  · zprice [wt j, (residue (ht.cross j) hy i).1]
  · rw [← mul_sub]
    zprice [wt j, (residue (ht.cross j) hy i).2]

omit [Request] [Design] in
private theorem det_close {a b c d a' b' c' d' : K} (ha : Price 0 a ∧ High 0 (a-a'))
    (hb : Price 0 b ∧ High 0 (b-b')) (hc : Price 0 c ∧ High 0 (c-c'))
    (hd : Price 0 d ∧ High 0 (d-d')) (h : ExactPrice 0 (a'*d' - b'*c')) :
    ExactPrice 0 (a*d-b*c) := by
  have pa : Price 0 a' := by rw [← sub_sub_cancel a a']; zprice [ha]
  have pb : Price 0 b' := by rw [← sub_sub_cancel b b']; zprice [hb]
  rw [show a*d-b*c = (a'*d'-b'*c') + ((a-a')*d+a'*(d-d')-((b-b')*c+b'*(c-c'))) by ring]
  zprice [h,ha,hb,hc,hd,pa,pb]

public theorem Realized.price (ht : Realized p S t q s) (h : p.Good n)
    (hy : High 0 (S.yaw (S.onRay t))) (ny : S.yaw (S.onRay t) ≠ 0) (i) :
    Price 0 (S.column t i) := (near h ht hy ny i).1

public theorem Realized.det {a : S.Pair} {s' : ℝ}
    (ht : Realized p S (a,0) q s) (hs : Realized p S (a,1) q s') (h : p.Good n)
    (hy : High 0 (S.yaw (S.onRay (a,0)))) (ny : S.yaw (S.onRay (a,0)) ≠ 0)
    (hne : s' ≠ s) :
    ExactPrice 0 (S.mix a).det := by
  rw [Matrix.det_fin_two]
  apply det_close (near h ht hy ny _) (near h hs hy ny _) (near h ht hy ny _) (near h hs hy ny _)
  have dm := pole_det h hne (by zprice [ht.q_exact,ht.ε_exact]) ht.tiny
  let z := S.ε/q
  have g : ExactPrice 0 (-((-2/q^2) * (-2/q)) * (p.A z s * p.B z s' - p.A z s' * p.B z s)) := by
    unfold z
    zprice [dm, ht.q_exact]
  convert g using 1
  simp [limit,z]
  ring

end

/-! ## Transport of the hard action

This uses conservation data squeezed, translated, and rotated by
a right angle (acting by `-1` on the polarizations).
-/

private def unitAction : ℝ :=
  Gen.row 1 1 1 (Gen.line p.u) p.wt Finset.univ 0

private def U (i : Leg) : K := K.real (p.u i)

private theorem row_real [Tree.Theory] :
    K.real p.unitAction =
      Gen.row 1 1 1 (Gen.line p.U) (fun i => K.real (p.wt i)) Finset.univ 0 := by
  unfold unitAction Gen.row
  have vec_ok {a c : ℝ} {b : Fin 2 → ℝ} {a' c' b'}
      (ha : K.real a = a') (hb : ∀ j, K.real (b j) = b' j)
      (hc : K.real c = c') (i) : K.real (vec a b c i) = vec a' b' c' i := by
    fin_cases i
    · exact ha
    · exact hb 0
    · exact hb 1
    · exact hc
  have line (i j) : K.real (Gen.line p.u i j) = Gen.line p.U i j := by
    fin_cases j
    · rfl
    · exact map_zero _
  apply Tree.Map.amp
  · constructor
    · ext i j
      rw [Matrix.map_apply]
      fin_cases i <;> simp [metric] <;> apply vec_ok <;> simp [Matrix.one_apply]
    · intro i _
      ext j
      simp only [Function.comp_apply, Gen.momenta, SW.Rosen.mom, Pi.smul_apply, smul_eq_mul, map_mul]
      congr 1
      apply vec_ok (map_one _) (line i)
      simp only [omega, Matrix.one_mulVec, dotProduct, EE.half, map_mul, map_inv₀,
        map_ofNat, map_sum, line]
  · intro i _
    have e (j l) : K.real (co 1 1 (Gen.line p.u i) j l) = co 1 1 (Gen.line p.U i) j l := by
      simp only [co, Matrix.one_mulVec, Matrix.transpose_one]
      apply vec_ok (map_zero _)
      · simp [Matrix.one_apply]
      · simp only [dotProduct, Matrix.one_apply, map_sum, map_mul, line,
          apply_ite K.real, map_one, map_zero]
    ext j l
    simp [Gen.basis, Gen.pol, SW.pols, Matrix.vecMulVec, e]

private theorem spin :
    Gen.spinMat (Finset.univ : Finset Leg) (-1 : KMat 2 2) = 1 := by
  ext k l
  simp only [Gen.spinMat, Finset.mem_univ, ↓reduceIte, Matrix.of_apply, Matrix.neg_apply,
    Matrix.one_apply]
  split
  next h =>
    subst l
    simp [arity, pow_mul]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

variable {p} {n : ℕ} {C : Cast} {S : Stage C} {t : S.Tx} {q : K} {s : ℝ}
private theorem action [Tree.Theory] [Gen.Frame] (ht : Realized p S t q s) :
    S.action t = S.ε ^ 2 * K.real p.unitAction := by
  let r := S.onRay t
  let d : KV 2 := ![0,-S.ε]
  let b : KV 2 := ![-S.vz r, -(C.vx r + q + S.ε*K.real s)]
  have d2 : Gen.stretch 1 d = S.ε ^ 2 := by simp [Gen.stretch, d, sq]
  have hd : Gen.Affine 1 1 1 d := ⟨one_mul _, by simp, by rw [d2]; exact pow_ne_zero _ ht.ε_exact.ne_zero⟩
  have turn : Gen.turn 1 1 d = -1 := by
    have := ht.ε_exact.ne_zero
    rw [Gen.turn, d2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Gen.rot, d, sq] <;> field_simp
  have tr (i) (_ : i ∈ Finset.univ) : S.trans t i = b + p.U i • d := by
    ext j
    fin_cases j <;> simp [Stage.trans, U, d, b, r]
    have h := ht.vx i
    rw [map_add] at h
    linear_combination -h
  rw [row_real, ← funext ht.wt, Stage.action, ((hd.frameFacts b).planar _ _ _ tr _).row_eq]
  rw [turn, spin, Matrix.one_mulVec, d2]
  rfl
end Shape

namespace Stage

variable [Request] [Design] {C : Cast} (S : Stage C)

public theorem mom_eq (t : S.Tx) (i) :
    S.mom t i = S.weight i • beam (S.vz (S.onRay t)) (S.vx t i) := by
  unfold mom Gen.momenta beam SW.Rosen.mom
  rw [one_smul]
  rfl

end Stage

namespace Shape

open Stage

variable [Request] [Design]

/-- Three moments turned into a momentum. -/
private def quad (z x ε t a b : K) : KV 4 :=
  ![t, -z*t, -x*t-ε*a, ((z^2+x^2)*t + 2*x*ε*a + ε^2*b)/2]

private theorem quad_sum (z x ε : K) (w u : Leg → K) :
    ∑ i, w i • beam z (x+ε*u i) =
      quad z x ε (∑ i, w i) (∑ i, w i * u i) (∑ i, w i * u i^2) := by
  ext j
  fin_cases j <;> simp only [Finset.sum_apply, beam_eq, Pi.smul_apply, quad, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  all_goals exact Finset.sum_congr rfl (by intros; simp <;> ring)

omit [Request] [Design] in
private theorem quad_square (z x ε t a b : K) :
    Tree.sq Stage.flat (quad z x ε t a b) = -(t*b-a^2) * ε^2 := by
  simp [Tree.sq, Tree.dot, flat_inv, flat_on, quad, dotProduct, Fin.sum_univ_four]
  ring

variable {p : Shape} {n : ℕ} {C : Cast} {S : Stage C} {t : S.Tx} {q : K} {s : ℝ}

private theorem chord (ht : Realized p S t q s) (k : Charge) :
    let r := S.onRay t
    let w := fun i => k i * p.wt i
    S.chord t k =
      quad (S.vz r) (C.vx r + q + S.ε*K.real s) S.ε
        (K.real (∑ i, w i)) (K.real (∑ i, w i * p.u i)) (K.real (∑ i, w i * p.u i ^ 2)) := by
  intro r w
  rw [map_sum, map_sum, map_sum]
  simp only [map_mul, map_pow]
  rw [← quad_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : S.vx t i = C.vx r + q + S.ε*K.real s + S.ε*K.real (p.u i) := by
    have h := ht.vx i
    rw [map_add] at h
    unfold r
    linear_combination h
  rw [mom_eq, ht.wt, e, ← Int.cast_smul_eq_zsmul K, smul_smul,
    show K.real (w i) = k i * K.real (p.wt i) by simp [w]]

omit [Zoom] in
public theorem Good.long {k} (h : p.Good n) (sm : Small k n) (nz : trim k ≠ 0) :
    (∑ i, k i * p.wt i) ≠ 0 := by
  intro e
  exact nz (funext fun i => sub_eq_zero.mpr (h.longitudinal k sm e i mark (by simp)))

private theorem conserve (ht : Realized p S t q s) (h : p.Good n) :
    ∑ i, S.mom t i = 0 := by
  have e := chord ht 1
  simp [Stage.chord, h.mass, h.first, h.second, quad] at e
  rw [e]
  ext i
  fin_cases i <;> simp

omit [Zoom] in
public theorem note_of_const {k : Charge} {i a} (h : ∀ j, j ≠ i → k j = a) :
    trim k = (k i - a) • note i := by
  have e (j) : k j = a + (k i-a) * (Pi.single i 1 : Charge) j := by
    by_cases hi : j=i
    · rw [hi, Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hi, h _ hi, mul_zero, add_zero]
  ext j
  simp only [note, trim, Pi.smul_apply, smul_eq_mul]
  nth_rw 1 [e j]
  nth_rw 1 [e mark]
  ring

private theorem square (ht : Realized p S t q s) (h : p.Good n)
    {k} (sm : Small k n) (hne : ∀ i (m : ℤ), trim k ≠ m • note i) :
    ExactPrice 0 (Tree.sq Stage.flat (S.chord t k)) := by
  rw [chord ht k, quad_square, ← map_mul, ← map_pow, ← map_sub]
  have d : Gen.disc p.u (fun i => k i * p.wt i) ≠ 0 := by
    intro e
    obtain ⟨i,a,h⟩ := h.transverse k sm e
    exact hne i _ (note_of_const h)
  change ExactPrice 0 (-K.real (Gen.disc p.u (fun i => k i * p.wt i)) * S.ε ^ 2)
  zprice [ht.ε_exact, ExactPrice.real d]

private theorem ray_cross (ht : Realized p S t q s) (h : p.Good n) (i)
    (hy : High 0 (S.yaw (S.onRay t))) :
    ExactPrice 0 (S.delta t i) := by
  set r := S.onRay t
  have e : S.mom t i = S.weight i • beam (C.vz r + S.yaw r) (C.vx r + (S.vx t i - C.vx r)) := by
    rw [yaw, add_sub_cancel, add_sub_cancel]
    exact S.mom_eq t i
  rw [Stage.delta, oldMom, e, soft_dot, ht.wt]
  unfold r at *
  zprice [hy, ht.cross i, ExactPrice.real (h.nonzero i)]

public theorem Realized.distinct (ht : Realized p S t q s) (h : p.Good n)
    {i j} (hne : i ≠ j) :
    ExactPrice 0 (S.vx t i - S.vx t j) := by
  rw [← sub_sub_sub_cancel_right (S.vx t i) (S.vx t j) (C.vx (S.onRay t)),
    ht.vx, ht.vx, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, add_sub_add_right_eq_sub]
  zprice [ht.ε_exact, ExactPrice.real (sub_ne_zero.mpr (h.distinct.ne hne))]

/-- Hard gaps and column rank, for layouts made with this common shape.
Quadratic tests allow any small charges away from single legs. -/
public theorem Good.certify [Forecast] [Tree.Theory] [Gen.Frame] {y : Slip}
    (h : p.Good (2 * tests y))
    (q : S.Pair → K) (s : S.Tx → ℝ) (apart : ∀ a, s (a,1) ≠ s (a,0))
    (realized : ∀ t, Realized p S t (q t.1) (s t)) (hw : ∀ i, S.weight i = K.real (p.wt i))
    (hy : ∀ r, High 0 (S.yaw r)) (ny : ∀ r, S.yaw r ≠ 0) :
    S.Gaps y ∧ S.Rank := by
  refine ⟨⟨fun t => conserve (realized t) h,
    fun t i => ray_cross (realized t) h i (hy _), ?_,
    fun t _ => square (realized t) h⟩, ?_⟩
  · intro k sm ne
    have e := ExactPrice.real (h.long sm ne)
    simpa [lineEnergy, hw] using e
  refine ⟨?_, ?_, fun t => (realized t).price h (hy _) (ny _),
    fun a => (realized _).det (realized _) h (hy _) (ny _) (apart a)⟩
  · intro t
    rw [action (realized t)]
    have hu : p.unitAction ≠ 0 := h.test 0
    zprice [(realized t).ε_exact, ExactPrice.real hu]
  · rw [show S.action = _ from funext fun t => action (realized t)]
    exact .const _

end Shape

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
