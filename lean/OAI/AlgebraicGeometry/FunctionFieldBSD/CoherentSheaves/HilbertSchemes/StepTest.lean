module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Step
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
public import Mathlib.RingTheory.Filtration

/-! # Testing formal smoothness with Artin steps

Local presentation, minimal generators of relation ideal. Probe each generator
by an Artin quotient killing the other generators but contracting it to a
socle element. A successful lifting produces a relative derivation singling out
the generator. Thus the generators are smooth coordinates.
-/

@[expose] public section
noncomputable section

open Function IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {B A k P R T : Type} [CommRing B] [CommRing A] [Field k]
  [CommRing P] [CommRing R] [CommRing T]

/-- Testing lifting along Artin steps with fixed reduction to k. -/
def Passes (f : R →+* T) (r : T →+* k) : Prop :=
  ∀ ⦃B A : Type⦄ [CommRing B] [CommRing A]
    [IsLocalRing B] [IsLocalRing A] [IsArtinianRing B] [IsArtinianRing A]
    (s : Step B A k) (a : T →+* A) (_ : s.r.comp a = r)
    (b : R →+* B) (_ : s.q.comp b = a.comp f),
    ∃ c : T →+* B, s.q.comp c = a ∧ c.comp f = b

section
variable [IsLocalRing B]

lemma Step.discrepancy (s : Step B A k) (f : R →+* P)
    (g h : P →+* B) (he : g.comp f = h.comp f) (hq : s.q.comp g = s.q.comp h)
    (r : P →+* k) (hr : s.ρ.comp g = r) :
    ∃ v : f.Tangent r, ∀ t x, x * s.ε = g t - h t → v t = s.ρ x := by
  subst r
  have e (t : P) : ∃ d, d * s.ε = g t - h t := by
    rw [← Ideal.mem_span_singleton', ← s.ker, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr (RingHom.congr_fun hq t)
  choose d hd using e
  have cmp (t : P) (x : B) (eq : x * s.ε = g t - h t) : s.ρ (d t) = s.ρ x := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, s.ρ_ker]
    intro u
    apply s.ne
    exact u.mul_right_eq_zero.mp (by rw [sub_mul, hd, eq, sub_self])
  refine ⟨.mk (fun t => s.ρ (d t)) ?_ ?_ ?_, cmp⟩
  · intro a b
    rw [← map_add]; apply cmp
    rw [add_mul, hd, hd, map_add, map_add]
    abel
  · intro a b
    have : s.ρ (g b) = s.ρ (h b) :=
      congrArg s.r (RingHom.congr_fun hq b)
    rw [RingHom.comp_apply, RingHom.comp_apply, this,
      ← map_mul, ← map_mul, ← map_add]; apply cmp
    rw [add_mul, mul_assoc, mul_assoc, hd, hd, map_mul, map_mul]
    ring
  · intro a
    rw [← map_zero s.ρ]
    apply cmp
    rw [zero_mul]
    exact (sub_eq_zero.mpr (RingHom.congr_fun he a)).symm

end

private lemma probe [IsLocalRing P] [IsNoetherianRing P]
    (r : P →+* k) (sr : Surjective r) {x : P} (hx : r x = 0) (ne : x ≠ 0) :
    ∃ (B A : Type) (_ : CommRing B) (_ : CommRing A)
      (_ : IsLocalRing B) (_ : IsLocalRing A)
      (_ : IsArtinianRing B) (_ : IsArtinianRing A)
      (s : Step B A k) (g : P →+* B), s.ρ.comp g = r ∧ g x = s.ε := by
  obtain ⟨n, hn, hn'⟩ : ∃ n, x ∈ maximalIdeal P ^ n ∧ x ∉ maximalIdeal P ^ (n+1) := by
    by_contra! h
    apply ne
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing
      (maximalIdeal P) (Ideal.IsPrime.ne_top inferInstance), Ideal.mem_iInf]
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact h n ih
  let I := maximalIdeal P ^ (n+1)
  have le : I ≤ RingHom.ker r := by
    rw [eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ sr)]
    exact Ideal.pow_le_self (by omega)
  let g := Ideal.Quotient.mk I
  let r' := Ideal.Quotient.lift I r (fun _ h => le h)
  let J := Ideal.span {g x}
  have le' : J ≤ RingHom.ker r' := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  let r'' := Ideal.Quotient.lift J r' (fun _ h => le' h)
  let q := Ideal.Quotient.mk J
  have := r'.domain_nontrivial
  have := r''.domain_nontrivial
  have := of_surjective' g Ideal.Quotient.mk_surjective
  have := of_surjective' q Ideal.Quotient.mk_surjective
  have : IsArtinianRing (P ⧸ I) := by
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal,
      ← map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective]
    exact ⟨n+1, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
  refine ⟨_, _, _, _, inferInstance, inferInstance, this, inferInstance,
    ⟨q, r'', Ideal.Quotient.mk_surjective, ?_, g x,
      Ideal.Quotient.eq_zero_iff_mem.not.mpr hn', ?_, Ideal.mk_ker⟩,
    g, rfl, rfl⟩
  · intro y
    obtain ⟨z,rfl⟩ := sr y
    exact ⟨q (g z), rfl⟩
  · intro y hy
    obtain ⟨z,rfl⟩ : ∃ z, g z = y := Ideal.Quotient.mk_surjective _
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [show I = _ from pow_succ' (maximalIdeal P) n]
    exact Ideal.mul_mem_mul (show z ∈ maximalIdeal P from fun u => hy (u.map g)) hn

lemma Passes.presentation [IsLocalRing P] [IsNoetherianRing P]
    {f : R →+* P} (ft : f.EssFiniteType) (sm : f.FormallySmooth)
    {p : P →+* T} (surj : Surjective p)
    {r : T →+* k} (sr : Surjective r) (h : Passes (p.comp f) r) :
    (p.comp f).FormallySmooth := by
  classical
  obtain ⟨S, gen, min⟩ := wellFounded_lt.has_min
    {S : Finset P | Ideal.span (S : Set P) = RingHom.ker p}
    (isNoetherian_def.mp inferInstance (RingHom.ker p))
  change Ideal.span (S : Set P) = RingHom.ker p at gen
  suffices c : f.FormalCoord (fun i : S => (i : P)) from
    c.formallySmooth_quotient surj (by simpa using gen.symm)
  let := f.toAlgebra
  let := (r.comp p).toAlgebra
  have : Algebra.EssFiniteType R P := ft
  have : IsLocalHom (algebraMap P k) := IsLocalHom.of_surjective _ (sr.comp surj)
  refine RingHom.FormalCoord.of_dual (K := k) (R := R) sm ?_
  intro i
  suffices ∃ v : f.Tangent (r.comp p), ∀ j : S, v j = if j = i then 1 else 0 by
    obtain ⟨v,hv⟩ := this
    obtain ⟨l,rfl⟩ := (RingHom.Tangent.cotangentEquiv R P k).surjective v
    exact ⟨l, hv⟩
  have zero (x : P) (hx : x ∈ S) : p x = 0 :=
    RingHom.mem_ker.mp (gen ▸ Ideal.subset_span hx)
  let I := Ideal.span (S.erase i : Set P)
  have le : I ≤ RingHom.ker p :=
    gen ▸ Ideal.span_mono (Finset.erase_subset _ _)
  have ni : (i : P) ∉ I := by
    intro mem
    refine min _ (le.antisymm ?_) (Finset.erase_ssubset i.property)
    rw [← gen]
    refine Ideal.span_le.mpr fun x hx => ?_
    rcases eq_or_ne x i with rfl|ne
    · exact mem
    · exact Ideal.subset_span (Finset.mem_erase.mpr ⟨ne,hx⟩)
  let w := Ideal.Quotient.mk I
  let r' := r.comp (Ideal.Quotient.lift I p (fun _ h => le h))
  have sr' : Surjective r' := by
    intro x
    obtain ⟨y,rfl⟩ := sr.comp surj x
    exact ⟨w y, rfl⟩
  have := r'.domain_nontrivial
  have := of_surjective' w Ideal.Quotient.mk_surjective
  obtain ⟨B,A,_,_,_,_,_,_,s,g',res,he⟩ := probe r' sr'
    (x := w i) (by change r (p i) = 0; rw [zero _ i.property, map_zero])
    (Ideal.Quotient.eq_zero_iff_mem.not.mpr ni)
  let g := g'.comp w
  have hr : s.ρ.comp g = r.comp p := by
    unfold g; rw [← RingHom.comp_assoc, res]; rfl
  change g i = s.ε at he
  have gz (x : P) (hx : x ∈ S) (ne : x ≠ i) : g x = 0 := by
    have : w x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Finset.mem_erase.mpr ⟨ne,hx⟩))
    simp [g, this]
  have le' : RingHom.ker p ≤ RingHom.ker (s.q.comp g) := by
    rw [← gen]
    refine Ideal.span_le.mpr fun x hx => RingHom.mem_ker.mpr ?_
    rw [RingHom.comp_apply]
    rcases eq_or_ne x i with rfl|ne
    · rw [he, s.q_eps]
    · rw [gz _ hx ne, map_zero]
  let a := p.liftOfSurjective surj ⟨_,le'⟩
  have e : a.comp p = s.q.comp g := p.liftOfSurjective_comp ..
  obtain ⟨c,eq,ef⟩ := h s a
    ((RingHom.cancel_right surj).mp (by rw [RingHom.comp_assoc, e]; exact hr))
    (g.comp f) (by rw [← RingHom.comp_assoc, ← e, RingHom.comp_assoc])
  obtain ⟨v,hv⟩ := s.discrepancy f g (c.comp p)
    ef.symm (by rw [← e, ← eq, RingHom.comp_assoc]) _ hr
  refine ⟨v, fun j => ?_⟩
  have val : (c.comp p) j = 0 := by rw [RingHom.comp_apply, zero _ j.property, map_zero]
  split
  · subst j
    rw [hv _ 1 (by rw [val, he, one_mul, sub_zero]), map_one]
  · next hne =>
    rw [hv _ 0 (by rw [val, gz _ j.property (fun e => hne (Subtype.ext e)), sub_zero, zero_mul]),
      map_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
