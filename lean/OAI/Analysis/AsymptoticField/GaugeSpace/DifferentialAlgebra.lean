module

public import OAI.LinearAlgebra.CrossProduct.Adjugate
public import OAI.Analysis.AsymptoticField.GaugeSpace.SingleLayerEquation

/-!
# Basic differential algebra and gauge estimates for a layer

Basic calculus in RD (including adjugates, Jacobi's formula and Piola),
with consequences of the time integration and averaging laws,
and additivity of the frozen variations. At the end: basic gauge estimates (matrices and vectors,
consequences of `Cell.Good`).
-/

open OAI.Combinatorics.Fin OAI.LinearAlgebra.CrossProduct

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace GaugeSpace

open Matrix

namespace DifferentialLayer

variable {A : Type} [CommRing A]

theorem der_mul (L : Der A) (x y : A) :
    L (x * y) = L x * y + x * L y := by
  rw [L.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]

section Adjugate

theorem ladj_entry (M X : Mat3 A) (i j : Fin 3) :
    ladj M X i j =
      (X (j + 1) (i + 1) * M (j + 2) (i + 2) + M (j + 1) (i + 1) * X (j + 2) (i + 2)) -
      (X (j + 1) (i + 2) * M (j + 2) (i + 1) + M (j + 1) (i + 2) * X (j + 2) (i + 1)) := by
  simp only [ladj, Matrix.sub_apply, adjugate_entry, Matrix.add_apply]
  ring

theorem ladj_add (M X Y : Mat3 A) : ladj M (X + Y) = ladj M X + ladj M Y := by
  ext
  simp only [ladj_entry, Matrix.add_apply]
  ring

theorem der_adjugate (L : Der A) (M : Mat3 A) :
    M.adjugate.map L = ladj M (M.map L) := by
  ext
  simp only [ladj_entry, map_apply, adjugate_entry, map_sub, der_mul]

theorem der_det (L : Der A) (M : Mat3 A) :
    L M.det = trace (M.adjugate * M.map L) := by
  simp only [det_fin_three, map_add, map_sub, der_mul, trace_fin_three, mul_apply,
    Fin.sum_univ_three, adjugate_entry, map_apply, Fin.reduceAdd]
  ring

end Adjugate

section

variable {X F : Type*} [FunLike F A A] [AddMonoidHomClass F A A] (f : F) (u v : X → A)

theorem post_zero : f ∘ (0 : X → A) = 0 :=
  funext fun _ => map_zero _

theorem post_add : f ∘ (u + v) = f ∘ u + f ∘ v :=
  funext fun i => map_add f (u i) (v i)

theorem post_sub : f ∘ (u - v) = f ∘ u - f ∘ v :=
  funext fun i => map_sub f (u i) (v i)

theorem matmap_add (M N : Mat3 A) :
    (M + N).map f = M.map f + N.map f :=
  Matrix.map_add _ (map_add f) _ _

end

section Calculus

variable (D : Vec (Der A))

theorem der_mulMat (L : Der A) (M N : Mat3 A) :
    (M * N).map L = M.map L * N + M * N.map L := by
  ext
  simp only [map_apply, mul_apply, map_sum, der_mul, Finset.sum_add_distrib,
    Matrix.add_apply]

theorem der_mulVec (L : Der A) (M : Mat3 A) (v : Vec A) :
    L ∘ (M *ᵥ v) = (M.map L) *ᵥ v + M *ᵥ (L ∘ v) := by
  funext i
  simp only [mulVec, dotProduct, Function.comp_apply, map_sum, der_mul,
    Finset.sum_add_distrib, Pi.add_apply, map_apply]

theorem grad_zero : grad D 0 = 0 := funext fun i => map_zero (D i)

theorem grad_add (f g) : grad D (f + g) = grad D f + grad D g :=
  funext fun i => map_add (D i) f g

theorem grad_sub (f g) : grad D (f - g) = grad D f - grad D g :=
  funext fun i => map_sub (D i) f g

theorem jacobian_apply (v i j) : jacobian D v i j = D j (v i) := rfl

theorem jacobian_zero : jacobian D 0 = 0 := Matrix.ext fun _ j => map_zero (D j)

theorem jacobian_add (u v) : jacobian D (u + v) = jacobian D u + jacobian D v :=
  Matrix.ext fun i j => map_add (D j) (u i) (v i)

theorem jacobian_sub (u v) : jacobian D (u - v) = jacobian D u - jacobian D v :=
  Matrix.ext fun i j => map_sub (D j) (u i) (v i)

theorem grad_dot (u v : Vec A) :
    grad D (u ⬝ᵥ v) = (jacobian D u)ᵀ *ᵥ v + (jacobian D v)ᵀ *ᵥ u := by
  funext i
  simp only [grad, dotProduct, map_sum, der_mul, Finset.sum_add_distrib, Pi.add_apply,
    mulVec, transpose_apply, jacobian_apply]
  simp only [mul_comm]

theorem jacobian_map {f : A → A} (hf : ∀ i, Function.Commute f (D i)) (Y : Vec A) :
    (jacobian D Y).map f = jacobian D (f ∘ Y) :=
  Matrix.ext fun i j => hf j (Y i)

theorem jacobian_mulVec_general (M : Mat3 A) (v : Vec A) :
    jacobian D (M *ᵥ v) =
      (∑ k, v k • jacobian D (fun i => M i k)) + M * jacobian D v := by
  ext i j
  simp only [jacobian_apply, mulVec, dotProduct, map_sum, der_mul, Finset.sum_add_distrib,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply]
  simp only [mul_comm]

theorem curl_apply (v i) :
    curl D v i = D (i + 1) (v (i + 2)) - D (i + 2) (v (i + 1)) := by
  cases i using cases_fin_three <;> rfl

theorem curl_zero : curl D 0 = 0 := by funext; simp [curl_apply]

theorem curl_add (u v) : curl D (u + v) = curl D u + curl D v := by
  funext
  simp only [curl_apply, Pi.add_apply, map_add]
  exact add_sub_add_comm ..

theorem curl_sub (u v) : curl D (u - v) = curl D u - curl D v := by
  funext
  simp only [curl_apply, Pi.sub_apply, map_sub]
  exact sub_sub_sub_comm ..

theorem curl_map {f : A → A} (hf : ∀ i, Function.Commute f (D i))
    (hs : ∀ x y, f (x - y) = f x - f y) (v : Vec A) :
    f ∘ curl D v = curl D (f ∘ v) := by
  funext i
  rw [Function.comp_apply, curl_apply, curl_apply, hs, hf _ _, hf (i + 2) _]
  rfl

theorem curl_eq_zero_iff (v : Vec A) :
    curl D v = 0 ↔ jacobian D v = (jacobian D v)ᵀ := by
  constructor
  · intro h
    have h' (i) : jacobian D v (i + 2) (i + 1) = jacobian D v (i + 1) (i + 2) :=
      sub_eq_zero.mp ((curl_apply D v i).symm.trans (congrFun h i))
    have := h' 0
    have := h' 1
    have := h' 2
    ext i j
    rw [transpose_apply]
    cases i using cases_fin_three <;> cases j using cases_fin_three <;>
      first | rfl | assumption | exact Eq.symm (by assumption)
  · intro h
    funext i
    exact (curl_apply D v i).trans (sub_eq_zero.mpr
      (congrArg (fun T : Mat3 A => T (i + 2) (i + 1)) h))

/-- Closed rows (as for a Jacobian). -/
def Rows (M : Mat3 A) : Prop :=
  ∀ i j k, D j (M i k) = D k (M i j)

theorem der_one_entry (L : Der A) (i j) : L ((1 : Mat3 A) i j) = 0 := by
  rw [one_apply]
  split <;> simp

theorem rows_one : Rows D 1 := fun _ _ _ => by rw [der_one_entry, der_one_entry]

variable {D}

theorem Rows.add {M N} (h : Rows D M) (g : Rows D N) : Rows D (M + N) := by
  intro i j k
  rw [Matrix.add_apply, Matrix.add_apply, map_add, map_add, h, g]

theorem jacobian_const_matrix {r : Mat3 A} (hr : ∀ i j k, D k (r i j) = 0) (v) :
    jacobian D (r *ᵥ v) = r * jacobian D v := by
  have e (k) : jacobian D (fun i => r i k) = 0 :=
    Matrix.ext fun i j => hr i k j
  simp only [jacobian_mulVec_general, e, smul_zero, Finset.sum_const_zero, zero_add]

theorem Rows.beta_eq {M} (h : Rows D M) (v : Vec A) :
    beta (M, jacobian D v) =
      jacobian D (Mᵀ *ᵥ v) - (jacobian D (Mᵀ *ᵥ v))ᵀ := by
  have he (k) : (jacobian D (fun i => Mᵀ i k))ᵀ = jacobian D (fun i => Mᵀ i k) :=
    Matrix.ext fun i j => h k i j
  simp only [jacobian_mulVec_general, transpose_add, transpose_sum, transpose_smul,
    he, transpose_mul, transpose_transpose, beta]
  rw [add_sub_add_left_eq_sub]

/-- Piola identity. -/
theorem Rows.piola {M} (h : Rows D M) (j) :
    ∑ i, D i (M.adjugate i j) = 0 := by
  simp only [Fin.sum_univ_three, adjugate_entry, Fin.reduceAdd, map_sub, der_mul]
  simp only [h _ 1 0, h _ 2 0, h _ 2 1]
  abel

theorem Rows.piola_trace {M} (h : Rows D M) (v : Vec A) :
    ∑ i, D i ((M.adjugate *ᵥ v) i) = trace (M.adjugate * jacobian D v) := by
  simp only [mulVec, dotProduct, map_sum, der_mul, trace, diag_apply, mul_apply, jacobian_apply,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h.piola, zero_mul, Finset.sum_const_zero, zero_add]

variable (hdd : ∀ i j, Function.Commute (D i) (D j))
include hdd

theorem curl_grad (a) : curl D (grad D a) = 0 :=
  funext fun _ => (curl_apply ..).trans (sub_eq_zero.mpr (hdd _ _ a))

theorem jacobian_rows (Y) : Rows D (jacobian D Y) :=
  fun i j k => hdd j k (Y i)

theorem beta_eq_jacobian (Y U) :
    beta (jacobian D Y, jacobian D U) =
      jacobian D ((jacobian D Y)ᵀ *ᵥ U) - (jacobian D ((jacobian D Y)ᵀ *ᵥ U))ᵀ :=
  (jacobian_rows hdd Y).beta_eq U

end Calculus

/-! ## Averaging and time laws -/

namespace Cell

variable (c : Cell A)

theorem osc_zero : c.osc 0 = 0 := by simp [osc]

theorem osc_add (x y) : c.osc (x + y) = c.osc x + c.osc y := by
  unfold osc; rw [map_add, add_sub_add_comm]

theorem osc_sub (x y) : c.osc (x - y) = c.osc x - c.osc y := by
  unfold osc; rw [map_sub, sub_sub_sub_comm]

def oscAdd : A →+ A where
  toFun := c.osc
  map_zero' := c.osc_zero
  map_add' := c.osc_add

theorem slow_zero : c.slow 0 := map_zero _

theorem osc_eq_zero (x) : c.osc x = 0 ↔ c.slow x :=
  sub_eq_zero.trans eq_comm

variable {c} {x y : A}

theorem slow.add (hx : c.slow x) (hy : c.slow y) : c.slow (x + y) :=
  (map_add _ _ _).trans (congrArg₂ _ hx hy)

theorem slow.sub (hx : c.slow x) (hy : c.slow y) : c.slow (x - y) :=
  (map_sub _ _ _).trans (congrArg₂ _ hx hy)

theorem slow.neg (hx : c.slow x) : c.slow (-x) :=
  (map_neg _ _).trans (congrArg _ hx)

theorem slow_sum {ι : Type*} {s : Finset ι} {f : ι → A} (hf : ∀ i ∈ s, c.slow (f i)) :
    c.slow (∑ i ∈ s, f i) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl hf)

def SlowM (c : Cell A) (M : Mat3 A) : Prop :=
  ∀ i j, c.slow (M i j)

theorem SlowM.transpose {M} (h : c.SlowM M) : c.SlowM Mᵀ :=
  fun i j => h j i

namespace Laws

variable (l : c.Laws)
include l

theorem slow_one : c.slow 1 := l.avg_one

theorem avg_avg (x) : c.avg (c.avg x) = c.avg x := by
  simpa only [l.avg_one, one_mul] using l.avg_mul_avg 1 x

theorem slow_avg (x) : c.slow (c.avg x) := l.avg_avg x

theorem avg_osc (x) : c.avg (c.osc x) = 0 := by
  rw [osc, map_sub, l.avg_avg, sub_self]

theorem avg_mul (x) (hy : c.slow y) : c.avg (x * y) = c.avg x * y := by
  simpa only [show c.avg y = y from hy] using l.avg_mul_avg x y

theorem avg_mul_left (hx : c.slow x) (y) : c.avg (x * y) = x * c.avg y := by
  rw [mul_comm, l.avg_mul _ hx, mul_comm]

theorem slow_mul (hx : c.slow x) (hy : c.slow y) : c.slow (x * y) :=
  (l.avg_mul x hy).trans (congrArg (· * y) hx)

theorem slow_d (i) (hx : c.slow x) : c.slow (c.d i x) :=
  (l.d_avg i _).symm.trans (congrArg _ hx)

theorem slow_dt (hx : c.slow x) : c.slow (c.dt x) :=
  (l.dt_avg _).symm.trans (congrArg _ hx)

theorem slow_prim (hx : c.slow x) : c.slow (c.prim x) :=
  (l.prim_avg _).symm.trans (congrArg _ hx)

theorem b_zero (i) (hx : c.slow x) : c.b i x = 0 :=
  (congrArg _ hx).symm.trans (l.b_avg i x)

theorem d_osc (i) : Function.Commute (c.d i) c.osc := by
  intro x; rw [osc, map_sub, l.d_avg i x]; rfl

theorem dt_osc : Function.Commute c.dt c.osc := by
  intro x; rw [osc, map_sub, l.dt_avg x]; rfl

theorem init_eq (x) : c.init x = x - c.prim (c.dt x) := by
  rw [l.prim_dt, sub_sub_cancel]

theorem init_prim (x) : c.init (c.prim x) = 0 := by
  rw [l.init_eq, l.dt_prim, sub_self]

theorem dt_init (x) : c.dt (c.init x) = 0 := by
  rw [l.init_eq, map_sub, l.dt_prim, sub_self]

theorem init_of_dt (hx : c.dt x = 0) : c.init x = x := by
  rw [l.init_eq, hx, map_zero, sub_zero]

theorem init_init (x) : c.init (c.init x) = c.init x :=
  l.init_of_dt (l.dt_init x)

theorem init_d (i) : Function.Commute c.init (c.d i) := by
  intro x
  rw [l.init_eq, l.dt_d i x, l.prim_d i _, l.init_eq, map_sub]

theorem init_avg : Function.Commute c.init c.avg := by
  intro x
  rw [l.init_eq, l.dt_avg x, l.prim_avg _, l.init_eq, map_sub]

theorem slow_init (hx : c.slow x) : c.slow (c.init x) :=
  (l.init_avg _).symm.trans (congrArg _ hx)

theorem ext_time (hi : c.init x = c.init y) (hd : c.dt x = c.dt y) : x = y := by
  rw [l.init_eq, l.init_eq, hd, sub_left_inj] at hi
  exact hi

theorem prim_mul (hx : c.dt x = 0) (y) : c.prim (x * y) = x * c.prim y := by
  apply l.ext_time
  · rw [l.init_prim, map_mul, l.init_prim, mul_zero]
  · rw [l.dt_prim, der_mul, hx, zero_mul, zero_add, l.dt_prim]

theorem frozen : c.frozen.Laws :=
  { l with
    dd := l.bb
    d_avg := fun i x => (l.b_avg i x).trans (l.avg_b i x).symm
    dt_d := l.dt_b
    prim_d := l.prim_b }

theorem rows_km (v) : Rows c.d (c.km v) :=
  (rows_one _).add (jacobian_rows l.dd _)

theorem dt_km (v) : (c.km v).map c.dt = jacobian c.d v := by
  have h₁ : (1 : Mat3 A).map c.dt = 0 := Matrix.ext (der_one_entry c.dt)
  have vh : c.dt ∘ c.h v = v := funext fun _ => l.dt_prim _
  rw [km, matmap_add, jacobian_map _ l.dt_d, vh, h₁, zero_add]

theorem dt_det (v) : c.dt (c.km v).det = c.detRate v := by
  rw [der_det, l.dt_km]
  rfl

theorem init_km (v) : (c.km v).map c.init = 1 := by
  have vh : c.init ∘ c.h v = 0 := funext fun _ => l.init_prim _
  rw [km, matmap_add, jacobian_map _ l.init_d, vh, jacobian_zero, add_zero]
  exact Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

theorem init_det (v) : c.init (c.km v).det = 1 :=
  (c.init.map_det _).trans ((congrArg det (l.init_km v)).trans det_one)

theorem det_eq (v) : (c.km v).det = 1 + c.prim (c.detRate v) := by
  rw [← l.dt_det, l.prim_dt, l.init_det, add_sub_cancel]

theorem parent_deform {Y} (hs : c.Slow Y) :
    c.parent (c.deform Y) = c.deform Y :=
  Prod.ext
    (Matrix.ext fun i j => l.slow_d j (hs i))
    (Matrix.ext fun i j => l.slow_d j (l.slow_dt (hs i)))

theorem avg_pair (hx : c.slow x) (y) : c.avg (x + c.osc y) = x :=
  (map_add ..).trans ((congrArg₂ (· + ·) hx (l.avg_osc y)).trans (add_zero x))

theorem avg_osc_split (hx : c.slow x) :
    x + c.osc y = 0 ↔ x = 0 ∧ c.osc y = 0 := by
  constructor
  · intro h
    have e := congrArg c.avg h
    rw [map_zero, l.avg_pair hx] at e
    rw [e, zero_add] at h
    exact ⟨e, h⟩
  · rintro ⟨e, h⟩
    rw [e, h, zero_add]

/-- The mean and oscillation pack both the scalar and vector equations into
a fixed residual space (no mean-zero subtype). This unpacks a zero. -/
theorem pack_zero_iff {mean} (hs : c.Slow mean) (cov rt a) :
    c.pack mean cov rt a = 0 ↔
    mean = 0 ∧ c.slow rt ∧ c.avg a = 0 ∧ grad c.d a = c.osc ∘ cov := by
  have hi (ha : c.avg a = 0) (i) :
      mean i + c.osc (cov i - c.d i a) = 0 ↔ mean i = 0 ∧ c.d i a = c.osc (cov i) := by
    rw [l.avg_osc_split (hs i), osc_sub, ← l.d_osc i a, sub_eq_zero]
    rw [show c.osc a = a by rw [osc, ha, sub_zero], eq_comm (a := c.osc (cov i))]
  have hl : c.osc rt + c.avg a = 0 ↔ c.avg a = 0 ∧ c.slow rt := by
    rw [add_comm, l.avg_osc_split (l.slow_avg a), osc_eq_zero]
  constructor
  · intro h
    obtain ⟨ha, hr⟩ := hl.mp (congrArg Prod.snd h)
    have e (i) := (hi ha i).mp (congrFun (congrArg Prod.fst h) i)
    exact ⟨funext fun i => (e i).1, hr, ha, funext fun i => (e i).2⟩
  · rintro ⟨hm, hr, ha, he⟩
    refine Prod.ext ?_ (hl.mpr ⟨ha, hr⟩)
    exact funext fun i => (hi ha i).mpr ⟨congrFun hm i, congrFun he i⟩

theorem slow_adj {M} (h : c.SlowM M) : c.SlowM M.adjugate := by
  intro i j
  rw [adjugate_entry]
  exact (l.slow_mul (h _ _) (h _ _)).sub (l.slow_mul (h _ _) (h _ _))

theorem slow_mulVec {M v} (hM : c.SlowM M) (hv : c.Slow v) : c.Slow (M *ᵥ v) :=
  fun i => slow_sum (s := Finset.univ) fun j _ => l.slow_mul (hM i j) (hv j)

theorem slow_jacobian {Y} (h : c.Slow Y) : c.SlowM (jacobian c.d Y) :=
  fun i j => l.slow_d j (h i)

theorem slow_velocity {Y} (h : c.Slow Y) : c.Slow (c.velocity Y) :=
  fun i => l.slow_dt (h i)

def slowRing : Subring A where
  carrier := {x | c.slow x}
  zero_mem' := c.slow_zero
  add_mem' := slow.add
  neg_mem' := slow.neg
  one_mem' := l.slow_one
  mul_mem' := l.slow_mul

end Laws
end Cell

/-! ## Additivity of the frozen variations -/

private theorem zero_of_double {G : Type} [AddCommGroup G] {x : G} (e : x + x = x) :
    x = 0 :=
  add_eq_left.mp e

section

variable (D : Vec (Der A)) (F S T : Mat3 A)

theorem div_stress_add : div D F (S + T) = div D F S + div D F T := by
  funext
  simp only [div, Pi.add_apply, Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem force_add : force D F (S + T) = force D F S + force D F T := by
  simp only [force, div_stress_add, mulVec_add]

theorem force_zero : force D F 0 = 0 :=
  zero_of_double (by rw [← force_add, add_zero])

end

theorem odot_smul (x : A) (v w : Vec A) : odot v (x • w) = x • odot v w := by
  simp only [odot, vecMulVec_smul, smul_vecMulVec, smul_add]

theorem odot_add (u v w : Vec A) : odot u (v + w) = odot u v + odot u w := by
  simp only [odot, vecMulVec_add, add_vecMulVec]
  exact add_add_add_comm ..

namespace Cell

variable (c : Cell A)

theorem h_add (v w) : c.h (v + w) = c.h v + c.h w :=
  post_add _ _ _

theorem h_zero : c.h 0 = 0 := post_zero _

theorem parent_add (F G) : c.parent (F + G) = c.parent F + c.parent G :=
  Prod.ext (matmap_add c.avg F.1 G.1) (matmap_add c.avg F.2 G.2)

theorem parent_zero : c.parent 0 = 0 := zero_of_double (by rw [← parent_add, add_zero])

theorem pack_add (v w r a v' w' r' a') :
    c.pack (v + v') (w + w') (r + r') (a + a') =
      c.pack v w r a + c.pack v' w' r' a' := by
  have eo (u u' : Vec A) : c.osc ∘ (u + u') = c.osc ∘ u + c.osc ∘ u' :=
    post_add c.oscAdd _ _
  rw [pack, pack, pack, Prod.mk_add_mk, grad_add, add_sub_add_comm, eo, osc_add, map_add]
  exact congrArg₂ Prod.mk (add_add_add_comm ..) (add_add_add_comm ..)

theorem linDetRate_add (v w w') :
    c.linDetRate v (w + w') = c.linDetRate v w + c.linDetRate v w' := by
  simp only [linDetRate, h_add, jacobian_add, ladj_add, add_mul, mul_add, trace_add]
  exact add_add_add_comm ..

theorem linGram_add (F X Y : Defo A) :
    linGram F (X + Y) = linGram F X + linGram F Y := by
  simp only [linGram, Prod.fst_add, transpose_add, add_mul, mul_add]
  exact add_add_add_comm ..

theorem linBeta_eq (F X : Defo A) :
    linBeta F X = (X.1ᵀ * F.2 + F.1ᵀ * X.2) - (X.2ᵀ * F.1 + F.2ᵀ * X.1) := by
  simp only [linBeta, beta, Prod.fst_add, Prod.snd_add, transpose_add, add_mul, mul_add]
  abel

theorem linBeta_add (F X Y : Defo A) :
    linBeta F (X + Y) = linBeta F X + linBeta F Y := by
  simp only [linBeta_eq, Prod.fst_add, Prod.snd_add, transpose_add, add_mul, mul_add]
  abel

theorem linGram_zero (F : Defo A) : linGram F 0 = 0 :=
  zero_of_double (by rw [← linGram_add, add_zero])

theorem linBeta_zero (F : Defo A) : linBeta F 0 = 0 :=
  zero_of_double (by rw [← linBeta_add, add_zero])

theorem fChild_add (F G v) : c.fChild (F + G) v = c.fChild F v + c.fChild G v := by
  simp only [fChild, parent_add, Prod.fst_add, Prod.snd_add, add_mul, Prod.mk_add_mk]
  exact congrArg (Prod.mk _) (add_add_add_comm ..)

theorem linChild_add (F v dF w dF' w') :
    c.linChild F v (dF + dF') (w + w') =
      c.linChild F v dF w + c.linChild F v dF' w' := by
  simp only [linChild, h_add, jacobian_add, mul_add, fChild_add]
  rw [← add_add_add_comm (c.fChild dF v) (c.fChild dF' v)]
  rw [add_add_add_comm _ (_ * jacobian c.b (c.h w'))]
  rfl

theorem linStress_add (F v dF dS w dF' dS' w') :
    c.linStress F v (dF + dF') (dS + dS') (w + w') =
      c.linStress F v dF dS w + c.linStress F v dF' dS' w' := by
  simp only [linStress, fSlip, mulVec_add, parent_add, Prod.fst_add, add_mulVec]
  rw [add_add_add_comm (_ *ᵥ v), odot_add, add_add_add_comm dS, matmap_add]

theorem linStress_zero (F v) : c.linStress F v 0 0 0 = 0 := by
  apply zero_of_double
  rw [← linStress_add, add_zero, add_zero, add_zero]

variable [Algebra ℚ A]

theorem fc_zero (v) : c.fc 0 0 v = 0 := by
  simp [fc, fcLin, fcQuad]

theorem linFc_add (G B v dG dB w dG' dB' w') :
    c.linFc G B v (dG + dG') (dB + dB') (w + w') =
      c.linFc G B v dG dB w + c.linFc G B v dG' dB' w' := by
  simp only [linFc, fc, fcLin, fcQuad, h_add, jacobian_add, transpose_add, mulVec_add,
    add_mulVec, smul_add]
  abel

theorem lin_add (F v dF dS dm dX dF' dS' dm' dX') :
    c.lin F v (dF + dF') (dS + dS') (dm + dm') (dX + dX') =
      c.lin F v dF dS dm dX + c.lin F v dF' dS' dm' dX' := by
  simp only [lin, parent_add, Prod.fst_add, Prod.snd_add, post_add, linGram_add, linBeta_add,
    linFc_add, force_add, linDetRate_add]
  rw [add_sub_add_comm, add_add_add_comm (_ - dm), pack_add]

theorem pivot_add (F v dX dX') :
    c.pivot F v (dX + dX') = c.pivot F v dX + c.pivot F v dX' := by
  unfold pivot
  rw [← lin_add, add_zero, add_zero, add_zero]

theorem lin_zero (F v) : c.lin F v 0 0 0 0 = 0 := by
  apply zero_of_double
  rw [← lin_add, add_zero, add_zero, add_zero, add_zero]

theorem pivot_sub (F v dX dX') :
    c.pivot F v (dX - dX') =
      c.pivot F v dX - c.pivot F v dX' := by
  rw [eq_sub_iff_add_eq, ← pivot_add]
  simp only [sub_add_cancel]

end Cell

namespace Cell

/-! ## Basic pull/push laws (without convergence) -/

variable [Algebra ℚ A]

variable (c : Cell A)

theorem tc_add (h n f g) : c.tc h n (f + g) = c.tc h n f + c.tc h n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [tc, map_add, ih, mul_add, Finset.sum_add_distrib, smul_add]

theorem pc_add (h n f g) : c.pc h n (f + g) = c.pc h n f + c.pc h n g := by
  induction n generalizing f g with
  | zero => exact map_add c.avg _ _
  | succ n ih =>
    simp only [pc, mul_add, ih, map_add, Finset.sum_add_distrib, smul_add, neg_add]

def pcAdd (h : Vec A) (n : ℕ) : A →+ A :=
  AddMonoidHom.mk' _ (c.pc_add h n)

theorem tc_zero (h n) : c.tc h n 0 = 0 :=
  map_zero (AddMonoidHom.mk' _ (c.tc_add h n))

theorem pc_zero (h n) : c.pc h n 0 = 0 := map_zero (c.pcAdd h n)

theorem tc_constant {f} (hf : ∀ i, c.d i f = 0) (h n) :
    c.tc h (n + 1) f = 0 := by simp [tc, hf, tc_zero]

variable [TopologicalSpace A]

theorem push_zero (h) : c.push h 0 = 0 := by simp [push, pc_zero]

theorem pull_of_tc {h f} (hf : ∀ n, c.tc h (n + 1) f = 0) :
    c.pull h f = f :=
  tsum_eq_single 0 (by
    rintro (_ | n) hn
    · exact (hn rfl).elim
    · exact hf n)

theorem pull_constant {f} (hf : ∀ i, c.d i f = 0) (h) :
    c.pull h f = f := c.pull_of_tc (c.tc_constant hf h)

theorem pull_zero (h) : c.pull h 0 = 0 := c.pull_constant (fun _ => map_zero _) h

theorem lift_zero (Y) : c.lift Y 0 = Y := by
  rw [lift, h_zero]
  exact funext fun _ => c.pull_of_tc (by simp [tc])

end Cell
end DifferentialLayer

/-! ## Basic gauge estimates -/

open DifferentialLayer

namespace Gauge

section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {g : Gauge A} {h : Gauge B} {p : ℝ}

theorem Cost.vec {f} (hf : g.Cost h f p) : g.vec.Cost h.vec (f ∘ ·) p :=
  fun _ _ hv i => hf (hv i)

theorem Cost.mat3 {f} (hf : g.Cost h f p) : g.mat3.Cost h.mat3 (·.map f) p :=
  fun _ _ hM i j => hf (hM i j)

theorem B.transpose {M} (hM : g.mat3.B M p) : g.mat3.B Mᵀ p :=
  fun i j => hM j i

theorem B.trace {M} (hM : g.mat3.B M p) : g.B M.trace p :=
  g.sum_bound fun i _ => hM i i

end

section

variable {A : Type} [AddCommGroup A] {g : Gauge A} (hg : g.Full)
include hg

theorem Full.vec : g.vec.Full := full_pi fun _ => hg
theorem Full.mat3 : g.mat3.Full := hg.vec.vec
theorem Full.defo : g.defo.Full := hg.mat3.prod hg.mat3
theorem Full.state : g.state.Full := hg.vec.prod hg

end

section

variable {A : Type} [AddCommGroup A] {g : Gauge A} (hg : g.Separated)
include hg

theorem Separated.vec : g.vec.Separated := separated_pi fun _ => hg
theorem Separated.mat3 : g.mat3.Separated := hg.vec.vec
theorem Separated.defo : g.defo.Separated := hg.mat3.prod hg.mat3
theorem Separated.state : g.state.Separated := hg.vec.prod hg

end

section

variable {A : Type} [AddCommGroup A] {g : Gauge A} (hg : g.Complete)
include hg

theorem Complete.vec : g.vec.Complete := complete_pi fun _ => hg
theorem Complete.mat3 : g.mat3.Complete := hg.vec.vec
theorem Complete.defo : g.defo.Complete := hg.mat3.prod hg.mat3
theorem Complete.state : g.state.Complete := hg.vec.prod hg

end

section

variable {A : Type} [CommRing A]

namespace Product

variable {g h k : Gauge A} (hp : Product g h k) {p q : ℝ}
include hp

theorem symm : Product h g k where
  mul := by
    intro x y p q hx hy
    rw [mul_comm, add_comm]
    exact hp.mul hy hx

theorem dot {u v} (hu : g.vec.B u p) (hv : h.vec.B v q) :
    k.B (u ⬝ᵥ v) (p + q) :=
  k.sum_bound fun i _ => hp.mul (hu i) (hv i)

theorem mulVec {M v} (hM : g.mat3.B M p) (hv : h.vec.B v q) :
    k.vec.B (M *ᵥ v) (p + q) :=
  fun i => hp.dot (hM i) hv

theorem mmul {M N} (hM : g.mat3.B M p) (hN : h.mat3.B N q) :
    k.mat3.B (M * N) (p + q) :=
  fun i j => hp.dot (hM i) (hN.transpose j)

theorem smul_vec {x v} (hx : g.B x p) (hv : h.vec.B v q) :
    k.vec.B (x • v) (p + q) :=
  fun i => hp.mul hx (hv i)

theorem smul_mat3 {x M} (hx : g.B x p) (hM : h.mat3.B M q) :
    k.mat3.B (x • M) (p + q) :=
  fun i j => hp.mul hx (hM i j)

theorem smul_defo {x F} (hx : g.B x p) (hF : h.defo.B F q) :
    k.defo.B (x • F) (p + q) :=
  ⟨hp.smul_mat3 hx hF.1, hp.smul_mat3 hx hF.2⟩

theorem smul_state {x z} (hx : g.B x p) (hz : h.state.B z q) :
    k.state.B (x • z) (p + q) :=
  ⟨hp.smul_vec hx hz.1, hp.mul hx hz.2⟩

theorem ladj {M X} (hM : g.mat3.B M p) (hX : h.mat3.B X q) :
    k.mat3.B (ladj M X) (p + q) := by
  intro i j
  rw [ladj_entry]
  rw [mul_comm (X _ _), mul_comm (X (j + 1) (i + 2))]
  apply B.sub <;> apply B.add <;> exact hp.mul (hM _ _) (hX _ _)

omit hp in
theorem adjugate {M} (hp : Product g g k) (hM : g.mat3.B M p) :
    k.mat3.B M.adjugate (p + p) := by
  intro i j
  rw [adjugate_entry]
  exact (hp.mul (hM _ _) (hM _ _)).sub (hp.mul (hM _ _) (hM _ _))

end Product

end

section

variable {A : Type} [AddCommGroup A] [SMul ℚ A]

namespace Stable

variable {g : Gauge A} (hg : g.Stable)
include hg

theorem vec : g.vec.Stable where
  smul q _ _ hx i := hg.smul q (hx i)

theorem mat3 : g.mat3.Stable := hg.vec.vec

end Stable

end

theorem stable_of_product {A : Type} [CommRing A] [Algebra ℚ A]
    {g h : Gauge A} (hp : Product g h h)
    (hr : ∀ q, g.B (algebraMap ℚ A q) 0) : h.Stable where
  smul q _ _ hx := by
    rw [Algebra.smul_def]
    exact (hp.mul (hr q) hx).mono (zero_add _).le

theorem B.matrix_one {A : Type} [AddCommGroup A] [One A] {g : Gauge A} {p}
    (h : g.B 1 p) : g.mat3.B 1 p := by
  intro i j
  rw [one_apply]
  split
  · exact h
  · exact g.zero

section

variable {A : Type} [CommRing A] {g h : Gauge A} {D : Vec (Der A)}
  {p : ℝ} (hD : ∀ i, g.Cost h (D i) p)
include hD

theorem cost_grad : g.Cost h.vec (grad D) p :=
  fun _ _ hx i => hD i hx

theorem cost_jacobian : g.vec.Cost h.mat3 (jacobian D) p :=
  fun _ _ hv i j => hD j (hv i)

end

end Gauge

namespace DifferentialLayer

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
variable {g : Gauge A}

namespace RingGauge

variable (hg : RingGauge g)
include hg

theorem stable : g.Stable := Gauge.stable_of_product hg.product hg.rat

theorem one : g.B 1 0 := by rw [← map_one (algebraMap ℚ A)]; exact hg.rat 1

end RingGauge

namespace Cell.Good

variable {c : Cell A} {p gap : ℝ} (h : c.Good g p gap)
include h

theorem mono {q} (hpq : p ≤ q) : c.Good g q gap :=
  { h with
    nn := h.nn.trans hpq
    bound_avg := h.bound_avg.mono hpq
    bound_prim := h.bound_prim.mono hpq
    bound_init := h.bound_init.mono hpq
    bound_d := fun i => (h.bound_d i).mono hpq }

theorem bound_b (i) : g.Cost g (c.b i) p := by
  intro x r hx
  have he : -gap ≤ p := (neg_nonpos.mpr h.pos.le).trans h.nn
  rw [← sub_sub_cancel (c.d i x) (c.b i x)]
  exact (h.bound_d i hx).sub ((h.small i).mono he hx)

theorem bound_osc : g.Cost g c.osc p :=
  fun _ _ hx => (hx.mono (le_add_of_nonneg_right h.nn)).sub (h.bound_avg hx)

theorem cont_avg : Continuous c.avg := h.equiv.continuous h.bound_avg

theorem cont_d (i) : Continuous (c.d i) :=
  h.equiv.continuous (h.bound_d i)

theorem cont_init : Continuous c.init := h.equiv.continuous h.bound_init

/-- Good frozen cell with arbitrary positive gap. -/
theorem frozen_good {gap'} (hpos : 0 < gap') : c.frozen.Good g p gap' :=
  { h with
    toLaws := h.toLaws.frozen
    pos := hpos
    bound_d := h.bound_b
    small := fun _ _ _ _ => g.refl }

end Cell.Good

end DifferentialLayer
end GaugeSpace

end

end OAI.Analysis.AsymptoticField
