module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Classes

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Reduction

open BSDSpec.P8.VII Polynomial Coord Classical

variable {K k : Type} [Field K] [Field k]
variable {V : ValuationSubring K} (π : V →+* k)

attribute [-simp] Multiset.singleton_add

section

theorem inj : Function.Injective V.subtype := Subtype.val_injective

theorem inj_pt : Function.Injective (Cpt.map V.subtype) := Cpt.map_injective inj

theorem x_mem (p : Cpt V) : (p.map V.subtype).x ∈ V := p.x.property

theorem lift_pt {p : Cpt K} (hx : p.x ∈ V) :
    ∃ q : Cpt V, q.map V.subtype = p := by
  let x : V := ⟨_, hx⟩
  have e : p.y ^ 2 = V.subtype ((quintic V).eval x) := by
    rw [← eval_map_apply, quintic_map]; exact p.eqn
  have hy : p.y ∈ V := by
    rcases V.mem_or_inv_mem p.y with h | h
    · exact h
    · have hy₂ : p.y ^ 2 ∈ V := e.symm ▸ ((quintic V).eval x).property
      simpa [sq] using mul_mem hy₂ h
  exact ⟨⟨x, ⟨_, hy⟩, inj (by rw [map_pow]; exact e)⟩, rfl⟩

def atOne (p : Cpt K) : Multiset (Cpt k) :=
  if h : p.x ∈ V then {(lift_pt h).choose.map π} else 0

def reduce : Multiset (Cpt K) →+ Multiset (Cpt k) where
  toFun D := D.bind (atOne π)
  map_zero' := rfl
  map_add' _ _ := by simp

theorem reduce_single (p : Cpt V) :
    reduce π {p.map V.subtype} = {p.map π} := by
  have e := inj_pt (lift_pt (x_mem p)).choose_spec
  simp [reduce, atOne, e]

theorem reduce_zero {p : Cpt K} (h : p.x ∉ V) : reduce π {p} = 0 := by
  simp [reduce, atOne, h]

theorem reduce_map (D : Multiset (Cpt V)) :
    reduce π (D.map (Cpt.map V.subtype)) = D.map (Cpt.map π) := by
  induction D using div_induction with
  | zero => simp
  | add p D ih => simp [reduce_single, ih]

theorem lift_of_mem {D : Multiset (Cpt K)} {q : Cpt k} (h : q ∈ reduce π D) :
    ∃ p : Cpt V, p.map V.subtype ∈ D ∧ p.map π = q := by
  obtain ⟨p, hp, hq⟩ := Multiset.mem_bind.mp h
  unfold atOne at hq
  split at hq
  · rename_i h
    exact ⟨_, by rwa [(lift_pt h).choose_spec], (Multiset.mem_singleton.mp hq).symm⟩
  · simp at hq

theorem small_or_lift (D : Multiset (Cpt K)) :
    (reduce π D).card < D.card ∨ ∃ E : Multiset (Cpt V), E.map (Cpt.map V.subtype) = D := by
  induction D using div_induction with
  | zero => exact .inr ⟨0, rfl⟩
  | add p D ih =>
    by_cases h : p.x ∈ V
    · obtain ⟨p, rfl⟩ := lift_pt h
      rcases ih with h' | ⟨E, rfl⟩
      · exact .inl (by simpa [reduce_single])
      · exact .inr ⟨{p} + E, by simp⟩
    · left
      rw [map_add, reduce_zero π h, zero_add, Multiset.card_add, Multiset.card_singleton]
      rcases ih with h' | ⟨E, rfl⟩
      · omega
      · simp [reduce_map]

theorem reduce_mono {D E : Multiset (Cpt K)} (h : D ≤ E) : reduce π D ≤ reduce π E := by
  obtain ⟨_, rfl⟩ := exists_add_of_le h
  simp

end

variable [IsLocalHom π]

theorem small_inverse {x : K} (h : x ∉ V) :
    ∃ b : V, V.subtype b * x = 1 ∧ π b = 0 := by
  let b : V := ⟨_, (V.mem_or_inv_mem x).resolve_left h⟩
  have hx : x ≠ 0 := by rintro rfl; exact h (zero_mem V)
  have hb : V.subtype b * x = 1 := inv_mul_cancel₀ hx
  refine ⟨b, hb, ?_⟩
  by_contra hn
  obtain ⟨c, e⟩ := (isUnit_of_map_unit π b (isUnit_iff_ne_zero.mpr hn)).exists_right_inv
  have e' : V.subtype b * V.subtype c = 1 := by rw [← map_mul, e, map_one]
  have ex : x = V.subtype c := by
    linear_combination V.subtype c * hb - x * e'
  rw [ex] at h
  exact h c.property

/-- Normalize the vertical polynomial, choosing the scale so
that the specialization is exactly the reduced vertical polynomial. -/
theorem normalize_fiber (D : Multiset (Cpt K)) :
    ∃ (u : Polynomial V) (a : K), a ≠ 0 ∧
      u.map V.subtype = C a * fiberPoly D ∧ u.map π = fiberPoly (reduce π D) := by
  induction D using div_induction with
  | zero => exact ⟨1, 1, by simp⟩
  | add p D ih =>
    obtain ⟨u, a, ha, hu, hu'⟩ := ih
    rw [fiberPoly_add, fiberPoly_singleton, map_add, fiberPoly_add]
    by_cases h : p.x ∈ V
    · obtain ⟨p, rfl⟩ := lift_pt h
      refine ⟨(X - C p.x) * u, a, ha, ?_, by simp [hu', reduce_single]⟩
      simp [hu]; ring
    · obtain ⟨b, hb, hb'⟩ := small_inverse π h
      have bn : V.subtype b ≠ 0 := by intro he; simp [he] at hb
      refine ⟨(1 - C b * X) * u, -V.subtype b * a, mul_ne_zero (neg_ne_zero.mpr bn) ha, ?_,
        by simp [hu', hb', reduce_zero π h]⟩
      have hb'' : C (V.subtype b) * C p.x = 1 := by rw [← map_mul, hb, map_one]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_C, map_X,
        hu, map_mul, map_neg]
      linear_combination -C a * fiberPoly D * hb''

variable [IsAlgClosed K]

theorem roots_reduce {u : Polynomial V} (hu : u.map π ≠ 0) {D : Multiset (Cpt K)}
    (hx : D.map Cpt.x = (u.map V.subtype).roots) :
    (reduce π D).map Cpt.x = (u.map π).roots := by
  obtain ⟨w, a, ha, hw, hw'⟩ := normalize_fiber π D
  let c := (u.map V.subtype).leadingCoeff / a
  have hc : u.map V.subtype = C c * w.map V.subtype := by
    rw [hw, ← mul_assoc, ← map_mul, show c * a = _ from div_mul_cancel₀ _ ha]
    exact fiberPoly_eq hx
  have h : c ∈ V := by
    by_contra hn
    obtain ⟨b, hb, hb'⟩ := small_inverse π hn
    have ew : C b * u = w := by
      apply Polynomial.map_injective V.subtype inj
      rw [Polynomial.map_mul, map_C, hc, ← mul_assoc, ← map_mul, hb, map_one, one_mul]
    rw [← ew, Polynomial.map_mul, map_C, hb', map_zero, zero_mul] at hw'
    exact fiberPoly_ne _ hw'.symm
  have e : u = C ⟨c, h⟩ * w := by
    apply Polynomial.map_injective V.subtype inj
    rw [Polynomial.map_mul, map_C]; exact hc
  have e' : u.map π = C (π ⟨c, h⟩) * fiberPoly (reduce π D) :=
    (congrArg (Polynomial.map π) e).trans (by rw [Polynomial.map_mul, map_C, hw'])
  rw [e'] at hu ⊢
  rw [roots_mul hu, roots_C, zero_add, fiberPoly_roots]

theorem normalize_poly {u : K[X]} (hu : u ≠ 0) :
    ∃ (w : Polynomial V) (a : K), a ≠ 0 ∧ w.map V.subtype = C a * u ∧ w.map π ≠ 0 := by
  obtain ⟨D, hx⟩ := exists_over_x u.roots
  obtain ⟨w, a, ha, hw, hw'⟩ := normalize_fiber π D
  have hn := leadingCoeff_ne_zero.mpr hu
  refine ⟨w, a / u.leadingCoeff, div_ne_zero ha hn, ?_, by simp [hw']⟩
  conv_rhs => rhs; rw [fiberPoly_eq hx]
  rw [hw, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hn]

theorem normalize_coord {g : Coord K} (hg : g ≠ 0) :
    ∃ (G : Coord V) (c : K), c ≠ 0 ∧
      base V.subtype G = emb (C c) * g ∧ base π G ≠ 0 := by
  have want (u v : Polynomial V) {c : K} (hc : c ≠ 0)
      (hu : u.map V.subtype = C c * g.re) (hv : v.map V.subtype = C c * g.im)
      (hne : u.map π ≠ 0 ∨ v.map π ≠ 0) :
      ∃ (G : Coord V) (c : K), c ≠ 0 ∧
        base V.subtype G = emb (C c) * g ∧ base π G ≠ 0 := by
    refine ⟨⟨u, v⟩, c, hc, ?_, ?_⟩
    · ext : 1 <;> simp [hu, hv]
    · intro h
      exact hne.elim (fun ne => ne (congrArg QuadraticAlgebra.re h))
        (fun ne => ne (congrArg QuadraticAlgebra.im h))
  by_cases h : g.re = 0
  · obtain ⟨v, c, hc, hv, hv'⟩ := normalize_poly π (u := g.im)
      (fun e => hg (QuadraticAlgebra.ext h e))
    exact want 0 v hc (by simp [h]) hv (.inr hv')
  obtain ⟨u, a, ha, hu, hu'⟩ := normalize_poly π h
  by_cases h' : g.im = 0
  · exact want u 0 ha hu (by simp [h']) (.inl hu')
  obtain ⟨v, b, hb, hv, hv'⟩ := normalize_poly π h'
  rcases V.mem_or_inv_mem (a / b) with hle | hle
  · refine want u (C ⟨_, hle⟩ * v) ha hu ?_ (.inl hu')
    rw [Polynomial.map_mul, map_C, hv, ← mul_assoc, ← map_mul,
      show V.subtype ⟨_, hle⟩ * b = a from div_mul_cancel₀ _ hb]
  · rw [inv_div] at hle
    refine want (C ⟨_, hle⟩ * u) v hb ?_ hv (.inr hv')
    rw [Polynomial.map_mul, map_C, hu, ← mul_assoc, ← map_mul,
      show V.subtype ⟨_, hle⟩ * a = b from div_mul_cancel₀ _ ha]

section

variable {π} {g : Coord V}

omit [IsLocalHom π] [IsAlgClosed K] in
theorem gen_ne (h : base π g ≠ 0) : base V.subtype g ≠ 0 := by
  intro e
  rw [(map_eq_zero_iff _ (base_injective inj)).mp e, map_zero] at h
  exact h rfl

variable [Healthy K] [Healthy k]

omit [IsLocalHom π] in
/-- At a nonbranch point q, the count of generic zeros
specializing to q does not exceed the special order at q. -/
theorem count_le (hg : base π g ≠ 0) {q : Cpt k} (hq : q.y ≠ 0) :
    (reduce π (base V.subtype g).zeros).count q ≤ ord q (base π g) := by
  induction n : ord q (base π g) using Nat.strong_induction_on generalizing g with
  | h n₀ ih =>
    by_cases hz : q ∈ reduce π (base V.subtype g).zeros
    swap
    · rw [Multiset.count_eq_zero.mpr hz]
      exact Nat.zero_le _
    obtain ⟨p, hp, e⟩ := lift_of_mem π hz
    rw [mem_zeros (gen_ne hg), atPt_base, map_eq_zero_iff _ inj] at hp

    -- Divide by the vertical at p, after multiplying by y+y(p).
    let b := Y + emb (C p.y)
    obtain ⟨t, ht⟩ : vert p.x ∣ g * b := vert_dvd_mul p hp
    have ev : atPt q (base π b) ≠ 0 := by
      have eqy : π p.y = q.y := congrArg Cpt.y e
      simp [b, eqy, ← two_mul, Healthy.two_ne, hq]
    have bn : base π b ≠ 0 := fun h => ev (by rw [h, map_zero])
    have e₁ := congrArg (base π) ht
    rw [map_mul, map_mul, base_vert, show π p.x = q.x from congrArg Cpt.x e] at e₁
    have tn : base π t ≠ 0 :=
      (mul_ne_zero_iff.mp (e₁ ▸ mul_ne_zero hg bn)).2
    have o := congrArg (ord q) e₁
    have ob : ord q (base π b) = 0 :=
      Nat.eq_zero_of_not_pos (mt (ord_pos bn).mp ev)
    rw [ord_mul q hg bn, ob, add_zero, n, ord_mul q (vert_ne _) tn,
      ord_vert, _root_.ite_eq_right hq] at o
    have hle := ih (ord q (base π t)) (by omega) tn rfl

    have e₂ := congrArg (base V.subtype) ht
    rw [map_mul, map_mul, base_vert] at e₂
    have ed := congrArg zeros e₂
    rw [zeros_mul (gen_ne hg) (gen_ne bn), zeros_mul (vert_ne _) (gen_ne tn)] at ed
    have v : (vert (V.subtype p.x)).zeros =
        {p.map V.subtype} + {p.flip.map V.subtype} := by
      rw [Cpt.map_flip]; exact zeros_vert (p.map V.subtype)
    rw [v] at ed
    have er := congrArg (reduce π) ed
    simp only [map_add (reduce π), reduce_single] at er
    rw [Cpt.map_flip, e] at er
    have c := congrArg (Multiset.count q) er
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_add,
      Multiset.count_singleton, _root_.ite_eq_left rfl, Multiset.count_singleton,
      _root_.ite_eq_right (flip_ne hq).symm] at c
    omega

/-- Specialization of the affine zeros of a primitive function. -/
theorem reduce_zeros [IsAlgClosed k] (hg : base π g ≠ 0) :
    reduce π (base V.subtype g).zeros = (base π g).zeros := by
  let D := reduce π (base V.subtype g).zeros
  let E := (base π g).zeros
  have hx : D.map Cpt.x = E.map Cpt.x := by
    rw [show E.map Cpt.x = _ from zeros_x hg, base_norm]
    exact roots_reduce π (by rw [← base_norm]; exact norm_ne hg)
      (by rw [← base_norm]; exact zeros_x (gen_ne hg))
  have he : D + opp D = E + opp E := by
    rw [← zeros_fiber, ← zeros_fiber, fiberPoly_prod D, fiberPoly_prod E, hx]
  have hl (q : Cpt k) (h : q.y ≠ 0) : D.count q ≤ E.count q :=
    (count_le hg h).trans (count_zeros hg q).ge
  change D = E
  apply Multiset.ext.mpr
  intro q
  have c := congrArg (Multiset.count q) he
  rw [Multiset.count_add, Multiset.count_add, count_opp, count_opp] at c
  by_cases h : q.y = 0
  · have hf : q.flip = q := by ext <;> simp [h]
    rw [hf] at c
    omega
  · have := hl q h
    have := hl q.flip (by simpa)
    omega

end

open Classes

variable [Healthy K] [IsAlgClosed k] [Healthy k]

/-- Specialization of classes. -/
def specialize : Classes K →+ Classes k :=
  lift (cl.comp (reduce π)) (by
    intro g hg
    obtain ⟨G, c, hc, he, h⟩ := normalize_coord π hg
    have e : (base V.subtype G).zeros = g.zeros := by
      rw [he, zeros_mul (by simp [hc]) hg, zeros_const hc, zero_add]
    rw [AddMonoidHom.comp_apply, ← e, reduce_zeros h]
    exact cl_zeros h)

theorem specialize_cl (D : Multiset (Cpt K)) :
    specialize π (cl D) = cl (reduce π D) := rfl

theorem specialize_pt (p : Cpt V) :
    specialize π (pt (p.map V.subtype)) = pt (p.map π) := by
  rw [pt, specialize_cl, reduce_single, pt]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Reduction
