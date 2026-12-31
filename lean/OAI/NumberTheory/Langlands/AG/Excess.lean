module

public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw
public import OAI.NumberTheory.Langlands.AG.OpGlueSquare
import OAI.NumberTheory.Langlands.AG.Op.OverProj
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Excess identity for a blowup square

In coordinates with Poincaré duality on the base, the proof uses abstract
blowup-square descent for operational classes; cf. the proof of the analogous
wall-crossing defect formula. We don't need an excess formula for general squares,
nor orientation data on every map of a blowup square.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Limits

variable {S : Type 1} [Category.{1} S] [BM S] [Biv S] [HasPullbacks S]
  {X R C D : S} {j : D ⟶ R} {p : D ⟶ C} {f : R ⟶ X} {i : C ⟶ X}

lemma Op.ProjLaw.push_cap_pow [Good D] [Good C] {P : Op p}
    {ξ : A D} {m : ℕ} (h : P.ProjLaw ξ m) {k : ℕ} (hk : k < m) (x : CH C) :
    push p (A.cap (𝟙 _) (ξ ^ k) (P.eval x)) = if k + 1 = m then x else 0 := by
  simpa only [Nat.add_zero, Op.projGet, Op.projPut, LinearMap.comp_apply, pow_zero,
    map_one, Module.End.one_apply, Op.eval] using
    (h.basis (.id_horiz p)).pair (i := k) (j := 0) hk x

/-- The exceptional bundle, with Chern coefficients for the **normal**
(not the conormal). -/
structure Op.NormalBundle (P : Op p) (ξ : A D) (c : ℕ → A C) (m : ℕ) : Prop where
  proj : P.ProjLaw ξ m
  degree : ξ.HasDegree 1
  c_degree : ∀ a : ℕ, (c a).HasDegree a
  unit : c 0 = 1
  relation : ∑ a ∈ Finset.range (m + 1), A.pull p (c a) * ξ ^ (m - a) = 0

/-- Excess class on the exceptional divisor. -/
def A.excess (p : D ⟶ C) (ξ : A D) (c : ℕ → A C) (m : ℕ) : A D :=
  ∑ a ∈ Finset.range m, A.pull p (c a) * ξ ^ (m - a - 1)

variable {P : Op p} {ξ : A D} {c : ℕ → A C} {m : ℕ}

lemma Op.NormalBundle.excess_degree (h : P.NormalBundle ξ c m) :
    (A.excess p ξ c m).HasDegree (m - 1) := by
  rw [A.excess, ← mem_graded]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [mem_graded]
  convert ((h.c_degree a).pull p).mul (h.degree.pow (m - a - 1)) using 1
  omega

lemma Op.NormalBundle.self (h : P.NormalBundle ξ c m) :
    A.excess p ξ c m * -ξ = A.pull p (c m) := by
  rw [mul_neg, neg_eq_iff_add_eq_zero]
  refine Eq.trans ?_ h.relation
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, A.excess, Finset.sum_mul]
  refine congrArg (· + A.pull p (c m)) (Finset.sum_congr rfl fun a ha => ?_)
  rw [Finset.mem_range] at ha
  rw [mul_assoc, ← pow_succ]
  rw [Nat.sub_add_cancel (by omega)]

lemma Op.NormalBundle.push_excess [Good D] [Good C]
    (h : P.NormalBundle ξ c m) (pos : 0 < m) (z : CH C) :
    push p (A.cap (𝟙 _) (A.excess p ξ c m) (P.eval z)) = z := by
  simp only [A.excess, map_sum, LinearMap.sum_apply, map_mul, Module.End.mul_apply,
    A.cap_pull, Category.id_comp]
  have commute (a : A C) (d : CH D) :
      push p (A.cap p a d) = A.cap (𝟙 C) a (push p d) := by
    rw [A.cap_push h.proj.proper, Category.comp_id]
  simp only [commute]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr pos)]
  · rw [h.unit, map_one, Module.End.one_apply, h.proj.push_cap_pow (by omega),
      ite_eq_left (by omega)]
  · intro a ha ne
    rw [Finset.mem_range] at ha
    rw [h.proj.push_cap_pow (by omega), ite_eq_right (by omega), map_zero]

omit [HasPullbacks S] in
lemma Op.eval_push_base [Good R] [Good X] (I : Op i) (pf : BProper f)
    (s : IsPullback p j i f) (r : CH R) :
    I.eval (push f r) = push p ((I.base s).eval r) := by
  rw [base_eval]
  exact I.natural s _ pf (Category.comp_id _) (Category.comp_id _) s.w _

lemma Op.capOut_self (J : Op j) (δ : A D) (rj : BRep j)
    (mj : IsPullback (𝟙 D) (𝟙 D) j j) :
    (capOut δ j J).base mj = δ * J.base mj := by
  have e := J.thenAs_base (e := Category.id_comp j) δ rj (.id _)
    mj (.id_vert (𝟙 D)) (Category.id_comp _) mj
  rw [base_id] at e
  exact e

/-- Blowup excess, operational version. -/
theorem Op.NormalBundle.excess (h : P.NormalBundle ξ c m)
    (sq : IsPullback j p f i) (glue : OpGlueSquare j p f i) (ri : BRep i)
    (mj : IsPullback (𝟙 D) (𝟙 D) j j) (mi : IsPullback (𝟙 C) (𝟙 C) i i)
    {J : Op j} (dj : J.HasDegree 1) (norm : J.base mj = -ξ) :
    ∃ I : Op i, I.HasDegree m ∧ I.base sq.flip = capOut (A.excess p ξ c m) j J ∧
      I.base mi = c m := by
  refine glue.center sq ri mj mi ?_ (h.c_degree m) ?_
  · convert dj.capOut h.excess_degree using 1
    omega
  · rw [capOut_self _ _ (ri.base sq.flip), norm, h.self]
    rfl

/-- Identification of the class in the excess theorem via fundamental cycles. -/
theorem Op.NormalBundle.eval [Good X] [Good R] [Good C] [Good D]
    (h : P.NormalBundle ξ c m) (pos : 0 < m)
    (sq : IsPullback j p f i) (pf : BProper f)
    {I : Op i} {J : Op j} (base : I.base sq.flip = capOut (A.excess p ξ c m) j J)
    {x : CH X} {r : CH R} {z : CH C} (fr : push f r = x) (jr : J.eval r = P.eval z) :
    I.eval x = z := by
  rw [← fr, I.eval_push_base pf sq.flip, base]
  change push p ((J.thenAs (A.excess ..) _).eval r) = z
  rw [thenAs_eval _ _ _ (.id _), jr]
  exact h.push_excess pos z

variable {L T U : S} {s : U ⟶ T} {v : U ⟶ D} {u : T ⟶ C}

lemma Op.NormalBundle.base (h : P.NormalBundle ξ c m) (pb : IsPullback v s p u) :
    (P.base pb).NormalBundle (A.pull v ξ) (A.pull u ∘ c) m where
  proj := h.proj.base pb
  degree := h.degree.pull v
  c_degree a := (h.c_degree a).pull u
  unit := by rw [Function.comp_apply, h.unit, map_one]
  relation := by
    simpa only [map_sum, map_mul, map_pow, map_zero, Function.comp_apply,
      ← A.pull_comp, pb.w] using congrArg (A.pull v) h.relation

lemma A.pull_excess (pb : IsPullback v s p u) (ξ : A D) (c : ℕ → A C) (m : ℕ) :
    A.pull v (A.excess p ξ c m) = A.excess s (A.pull v ξ) (A.pull u ∘ c) m := by
  simp only [excess, map_sum, map_mul, map_pow, Function.comp_apply, ← pull_comp, pb.w]

lemma Op.NormalBundle.post_excess (h : P.NormalBundle ξ c m) (pos : 0 < m) :
    (capOut (A.excess p ξ c m) p P).post p (Category.comp_id p) = Op.unit C := by
  apply A.ext
  intro T _ u x
  obtain ⟨U, v, s, pb⟩ := obtain_pb p u
  have := h.proj.proper.rep pb
  rw [A.cap_apply, A.cap_apply, unit_act, post_act _ h.proj.proper (.id _) _ pb
    (Category.comp_id _) pb, capOut_act _ h.proj.proper.rep]
  simpa only [← A.pull_excess pb, A.cap_pull, Category.id_comp, base_eval] using
    (h.base pb).push_excess pos x

/-- Identification of the class in the excess theorem via orientations over
a common base. -/
theorem Op.NormalBundle.orient
    (h : P.NormalBundle ξ c m) (pos : 0 < m)
    (sq : IsPullback j p f i) (pf : BProper f) (ri : BRep i)
    {I : Op i} {J : Op j} (base : I.base sq.flip = capOut (A.excess p ξ c m) j J)
    {x : X ⟶ L} {r : R ⟶ L} {z : C ⟶ L} {d : D ⟶ L}
    (rx : BRep x) (ef : f ≫ x = r) (ei : i ≫ x = z)
    (ej : j ≫ r = d) (ep : p ≫ z = d)
    {orX : Op x} {orR : Op r} {orC : Op z}
    (fr : orR.post f ef = orX) (jr : orR.thenAs J ej = orC.thenAs P ep) :
    orX.thenAs I ei = orC := by
  have rr := ef ▸ pf.rep.comp rx
  have rz := ei ▸ ri.comp rx
  rw [← fr, post_thenAs _ _ pf rx ri sq.flip _ _ ej ep, base,
    thenAs_capOut rr (ri.base sq.flip), jr,
    ← thenAs_capOut rz h.proj.proper.rep,
    ← thenAs_post _ _ rz h.proj.proper (.id _) (Category.comp_id _) (Category.id_comp _)
      ep ep, h.post_excess pos, thenAs_unit _ rz]

end OAI.NumberTheory.Langlands.AG
