module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Rotor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build.Plan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Pocket minor theorem

The real cleared Schur denominator supplies a Tempest test.
We also have a reference polynomial and associated monic
Touch test (template manufacturing via `Build.plan`).
These data are all finite polynomials; we now budget
the degrees and coefficient costs. Then certify:

* readiness by germ specialization and placing the reference
  seed: get quantitative invertibility via the Touch test
  and the two Tempest guarantees (dilation and stability);
* readability and validity by polynomial structure.

This finishes the interface of `Rotor`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Place Place.Voltage ZoomCalc MvPolynomial
namespace Build

variable {d : Dim} {k : Kind}

/-! ## Static fee bounds -/

structure Scenario [Zoom] where
  a : ℝ
  ha : 0 ≤ a
  g : Touch.GermVar → K
  hg (v) : Price (-((Rotor.order v : ℝ)+1)*a) (g v)
  ξ : K
  hx : Price (-2*a) ξ

def Cost (n : ℕ) (p : Input) :=
  ∀ [Zoom] (s : Scenario),
    Price (-(n : ℝ) * s.a) (Rotor.inst s.g s.ξ p)

lemma Cost.mono {p m n} (h : Cost m p) (he : m ≤ n) : Cost n p :=
  fun s => (h s).mono (mul_le_mul_of_nonneg_right
    (neg_le_neg (by exact_mod_cast he)) s.ha)

def Cheap (p : Input) := ∃ n, Cost n p

lemma Cheap.add {p q} (h : Cheap p) (j : Cheap q) : Cheap (p+q) := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, j⟩ := j
  refine ⟨max m n, fun s => ?_⟩
  rw [map_add]
  exact (h.mono (le_max_left ..) s).add (j.mono (le_max_right ..) s)

lemma Cheap.mul {p q} (h : Cheap p) (j : Cheap q) : Cheap (p*q) := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, j⟩ := j
  refine ⟨m+n, fun s => ?_⟩
  rw [map_mul, Nat.cast_add, neg_add, add_mul]
  exact (h s).mul (j s)

lemma cheap_c (p : Glass.Recipe) : Cheap (Polynomial.C p) := by
  induction p using induction_on with
  | C r =>
    refine ⟨0, fun _ => ?_⟩
    simp [Rotor.inst]
    exact Price.real r
  | add _ _ h j => rw [map_add]; exact h.add j
  | mul_X _ v h =>
    rw [map_mul]
    apply h.mul
    exact ⟨Rotor.order v + 1, fun s => by simpa [Rotor.inst] using s.hg v⟩

lemma cheap (p : Input) : Cheap p := by
  induction p using Polynomial.induction_on with
  | C => exact cheap_c _
  | add _ _ h j => exact h.add j
  | monomial _ _ h =>
    rw [pow_succ, ← mul_assoc]
    exact h.mul ⟨2, fun s => by simpa [Rotor.inst] using s.hx⟩

def pool (f : Double) (Q : Plan d k) : Set Input :=
  Set.range f.coeff ∪ ⋃ (i : d.Leg k) (n : Fin (top d + 1)),
    Set.range (fun u => Polynomial.C ((Q.curve i n).coeff u))

lemma pool_finite (f : Double) (Q : Plan d k) : (pool f Q).Finite := by
  refine f.finite_range_coeff.union (Set.finite_iUnion (fun i => Set.finite_iUnion fun n => ?_))
  let p := Q.curve i n
  refine ((p.support.finite_toSet.image (fun u => Polynomial.C (p.coeff u))).insert
    (Polynomial.C 0)).subset ?_
  rintro _ ⟨u, rfl⟩
  change Polynomial.C (p.coeff u) ∈ _
  by_cases h : p.coeff u = 0
  · rw [h]; exact Set.mem_insert ..
  · exact Set.mem_insert_of_mem _ ⟨u, mem_support_iff.mpr h, rfl⟩

lemma budget_exists (q : Probe d k) (f : Double) (Q : Plan d k) :
    ∃ n, q.totalDegree ≤ n ∧ f.natDegree ≤ n ∧ ∀ p ∈ pool f Q, Cost n p := by
  choose c hc using cheap
  obtain ⟨m, h⟩ := ((pool_finite f Q).image c).bddAbove
  exact ⟨max q.totalDegree (max f.natDegree m), le_max_left ..,
    le_max_of_le_right (le_max_left ..), fun p hp => Cost.mono (hc p)
      (le_max_of_le_right (le_max_of_le_right (h ⟨p, hp, rfl⟩)))⟩

/-! ## Test guarantees -/

variable [Chirp] {P : Glass.Pattern}

structure Cert {v : d.Voice k ℝ} {fuel : Fuel d k}
    (P : Glass.Pattern) (R : Rigs v) (D : Divisor fuel v)
    (r : Rotor d k) : Prop where
  delta : r.delta = cx D.val
  ordinal : r.ordinal = D.m
  probe : Correct fuel D.val r.probe
  ref_eq : r.ref = ref D (plan R P)
  test_eq : r.test.poly = r.ref.coeff (13*r.ordinal)
  cost (p) : p ∈ pool r.ref (plan R P) → Cost r.budget p

lemma cert_exists {v : d.Voice k ℝ} {fuel : Fuel d k}
    (P : Glass.Pattern) (R : Rigs v) (D : Divisor fuel v)
    (h : Rep fuel D.val) : ∃ r, Cert P R D r := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨m, a, b, c⟩ := budget_exists q (ref D (plan R P)) (plan R P)
  exact ⟨⟨cx D.val, D.m, test D (plan R P), q, _, m, a, b⟩,
    rfl, rfl, hq, rfl, rfl, c⟩

section
variable [Zoom] [Request] [Design] [Forecast]
variable {v : dims.Voice k ℝ} {fuel : Fuel dims k} {R : Rigs v} {D : Divisor fuel v}

omit [Chirp] in
lemma pay (b : Book) (hf : 0 < b.f)
    {n : ℕ} (hn : n ≤ c 17) : -b.i 5 ≤ -(n : ℝ)*b.i 4 := by
  eprice [hf, hn]

lemma Cert.prices {r : Rotor dims k} (h : Cert P R D r) (hv : v.Hum)
    (b : Book) (hf : 0 < b.f) (hr : r.budget ≤ c 17)
    {g : Touch.GermVar → K} {ξ : K}
    (hg : ∀ i, Price (-((Rotor.order i : ℝ)+1)*b.i 4) (g i))
    (hx : Price (-2*b.i 4) ξ) :
    (seed v (plan R P) g ξ).Witness b
        (fun n => Matrix.of (P.specialize g n)) ξ ∧
      ∀ j, Price (-(0.01*b.d)) ((r.ref.map (Rotor.inst g ξ)).coeff j) := by
  let s : Scenario := ⟨b.i 4, by eprice [hf], g, hg, ξ, hx⟩
  have hp (p) (hm : p ∈ pool r.ref (plan R P)) :
      Price (-b.i 5) (Rotor.inst g ξ p) :=
    (h.cost p hm s).mono (pay b hf hr)
  constructor
  · refine seed_witness P R g ξ b hv (by eprice [hf]) (hx.mono (by eprice [hf])) ?_
    intro i n hn u
    let p := Polynomial.C (((plan R P).curve i n).coeff u)
    have hm : p ∈ pool r.ref (plan R P) := Or.inr (Set.mem_iUnion.mpr ⟨i,
      Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, u, rfl⟩⟩)
    simpa [Rotor.inst, p] using hp p hm
  · intro j
    rw [Polynomial.coeff_map]
    exact (hp _ (Or.inl ⟨j, rfl⟩)).mono (by eprice [hf])

lemma Cert.guarantee {n} {rs : Fin n → Rotor dims k} {i : Fin n}
    (h : Cert P R D (rs i)) (hv : v.Hum) (hf : eval (refSample v) fuel ≠ 0) :
    Rotor.Guarantee P fuel rs i where
  eval g cash τ z s hh := by
    rw [h.delta, eval_cx, Correct.tempest h.probe rs i rfl g cash τ z s hh]
  low b g cash τ d L x hr hb hg hc hx ht hl hs := by
    let z := x (d, .cash)
    let y := seed v (plan R P) g (cash*z)
    have hz : Price (-b.i 4) z := hx.size _
    obtain ⟨hy, hp⟩ := h.prices hv b hb hr hg
      (show Price (-2*b.i 4) (cash*z) by
        rw [show -2*b.i 4 = -b.i 4 + -b.i 4 by ring]
        exact hc.mul hz)
    have ht' : Low (0.01*b.d)
        (((Rotor.tempest rs g cash).ref i z).coeff (13*(rs i).ordinal)) := by
      change Low _ (((rs i).ref.map _).coeff _)
      rw [Polynomial.coeff_map, ← h.test_eq]
      exact ht
    have he : ((Rotor.tempest rs g cash).ref i z).eval τ =
        (Rotor.tempest rs g cash).eval τ i z y.strike := by
      change (((rs i).ref.map _).eval τ) = _
      rw [h.ref_eq, ref_eval]
      apply Correct.tempest h.probe rs i rfl
      rw [fuel_seed]
      exact (map_ne_zero K.real).mpr hf
    have hl' := hl i z (hx.int _ rfl) hz hp _ ht'
    rw [he] at hl'
    refine (hs.bolt i x hx y hy _ hl').mono ?_
    rw [Rotor.loss]
    push_cast
    linarith only [show b.i 35 ≤ 0.8 * b.d by eprice [hb]]

end

lemma Cert.ready {v : d.Voice k ℝ} {fuel : Fuel d k} {R : Rigs v}
    {D : Divisor fuel v} {r : Rotor d k} (h : Cert P R D r)
    (hv : v.Hum) (hf : eval (refSample v) fuel ≠ 0) :
    r.Ready P fuel := by
  intro _ _ _ _ he
  subst d
  intro n rs i hi
  change rs i = r at hi
  subst r
  exact h.guarantee hv hf

end Build

/-! ## Readability -/

section
variable [Zoom] {α β : Type} [Reps α β]

lemma lift_eval {g : α → Touch.GermVar → K} (hg : ∀ v, Lifts (fun a => g a v))
    (p : Glass.Recipe) : Lifts (fun a => aeval (g a) p) := by
  induction p using induction_on with
  | C => simp only [aeval_C]; exact LiftsOn.const _
  | add _ _ h j => simp only [map_add]; exact h.add j
  | mul_X _ v h => simp only [map_mul, aeval_X]; exact h.mul (hg v)

lemma lift_inst {g : α → Touch.GermVar → K} (hg : ∀ v, Lifts (fun a => g a v))
    {x : α → K} (hx : Lifts x)
    (p : Build.Input) : Lifts (fun a => Rotor.inst (g a) (x a) p) := by
  induction p using Polynomial.induction_on with
  | C c => simpa [Rotor.inst] using lift_eval hg c
  | add _ _ h j => simp only [map_add]; exact h.add j
  | monomial _ _ h =>
    rw [pow_succ, ← mul_assoc]
    have e (a) (y : Build.Input) : Rotor.inst (g a) (x a) (y * Polynomial.X) =
        Rotor.inst (g a) (x a) y * x a := by simp [Rotor.inst]
    simp only [e]
    exact h.mul hx
end

/-! ## Result -/

public theorem theory [Chirp] : Theory where
  make P _ _ _ _ _ _ v hv hf plane := by
    obtain ⟨R⟩ := Build.rigs_exist hv
    obtain ⟨m, hm⟩ := Build.cleared hf plane
    refine ⟨m, ?_⟩
    intro I M Hi h H
    obtain ⟨D, he, hp, hk⟩ := hm M h H
    obtain ⟨r, hr⟩ := Build.cert_exists P R D hp
    exact ⟨r, hr.ready hv hf, hr.ordinal.trans he, by rw [hr.delta]; exact hk⟩
  valid rs _ _ h :=
    ⟨fun i _ => (Build.total_map _ _).trans ((rs i).degree.trans (h i)),
     fun i _ => Polynomial.natDegree_map_le.trans ((rs i).ref_degree.trans (h i))⟩
  readable := by
    intro _ _ _ k n rs α β _ g cash hg hc
    have h (p : Build.Input) :
        Lifts (fun a : α × K => Rotor.inst (g a.1) (cash a.1 * a.2) p) :=
      lift_inst (fun v => LiftsOn.id.fst.post (hg v))
        ((LiftsOn.id.fst.post hc).mul LiftsOn.id.snd) p
    constructor
    · intro i v
      simp only [Rotor.tempest, coeff_map]
      exact h _
    · intro i j
      simp only [Rotor.tempest, Polynomial.coeff_map]
      exact h _

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Minor.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor
