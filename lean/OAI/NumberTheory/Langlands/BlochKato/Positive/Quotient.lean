module

public import OAI.NumberTheory.Langlands.PositiveDeterminant

/-!
# Affine quotient by the unipotent radical

Background supplement for the factorization part of pos:determinant.
Explicit slice giving an affine quotient with (even) a regular section.

The proof uses successive regular coordinates for right translation.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Positive

open FRep LAG

variable {k : Type} [Field k]
variable {H : Type} [Group H] [Coord k H]

/-- The quotient is affine algebraic with precisely the quotient coordinates. -/
structure AffineQuotient (k : Type) [Field k]
    {H : Type} [Group H] [Coord k H]
    (U : Subgroup H) [U.Normal] [Coord k (H ⧸ U)] : Prop where
  affine : Affine k (H ⧸ U)
  group : RegularGroup k (H ⧸ U)
  coordinates : ∀ f : H ⧸ U → k,
    Regular k f ↔ Regular k (fun g : H => f g)

/-! ## Extending powers polynomially -/

section

open _root_.Polynomial

private lemma nat_all [CharZero k] {S : Set k} (hc : ZClosed k S)
    (h : ∀ n : ℕ, (n : k) ∈ S) (x : k) : x ∈ S := by
  apply hc
  intro f hf van
  change f ∈ Algebra.adjoin k {id} at hf
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨p, rfl⟩ := hf
  have z : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
    rintro _ ⟨n, rfl⟩
    show p.eval (n : k) = 0
    rw [← coe_aeval_eq_eval]
    exact (aeval_algHom_apply (Pi.evalAlgHom k (fun _ : k => k) n) id p).trans (van _ (h n))
  rw [z, map_zero, Pi.zero_apply]

omit [Coord k H] in
private lemma extend_pow [CharZero k] (Y : FRep k H)
    (a : H) (ha : Unipotent Y a) :
    ∃ f : k → Module.End k Y, Regular k f ∧ ∀ n : ℕ, f n = Y.ρ (a ^ n) := by
  let b := Module.finBasis k (Module.End k Y)
  choose p hp using fun i => ha.polynomial (b.coord i)
  have reg (p : Polynomial k) : Regular k (fun t => p.eval t) := by
    induction p using Polynomial.induction_on' with
    | add _ _ hf hg => simp only [eval_add]; exact hf.add hg
    | monomial n a =>
      simp only [eval_monomial]
      exact regular_const.mul (regular_id.pow n)
  refine ⟨fun t => ∑ i, (p i).eval t • b i, ?_, ?_⟩
  · apply regular_linear_iff.mpr
    intro L
    simp only [map_sum, map_smul, smul_eq_mul]
    exact regular_finset_sum fun i _ => (reg _).mul regular_const
  · intro n
    simp only [hp]
    exact b.sum_repr _

end

private lemma interpolate [CharZero k] [IsAlgClosed k]
    {G : Type} [Group G] (X : FRep k G) :
    ∀ a ∈ radical (tautological X), ∃ f : k → monodromy X,
      Regular k f ∧ ∀ n : ℕ, f n = a ^ n := by
  intro a ha
  let v := a.val
  obtain ⟨p, rp, ep⟩ := extend_pow (tautological X) a (unipotent_radical _ ha)
  obtain ⟨q, rq, eq⟩ := extend_pow (tautological X) a⁻¹
    (unipotent_radical _ ((radical _).inv_mem ha))
  have ep' (n : ℕ) : p n = (v ^ n).val := ep n
  have eq' (n : ℕ) : q n = (v ^ n)⁻¹.val := by rw [eq, inv_pow]; rfl
  let f : k → (Module.End k X)ˣ := fun t => ⟨p t, q t,
    nat_all (zClosed_eq (rp.mul rq) (regular_const (y := 1)))
      (fun n => show _ * _ = 1 by rw [ep', eq']; exact Units.val_inv (v ^ n)) t,
    nat_all (zClosed_eq (rq.mul rp) (regular_const (y := 1)))
      (fun n => show _ * _ = 1 by rw [ep', eq']; exact Units.inv_val (v ^ n)) t⟩
  have rf : Regular k f := regular_units_iff.mpr ⟨rp, rq⟩
  have ef (n : ℕ) : f n = v ^ n := Units.ext (ep n)
  have zc : ZClosed k (monodromy X : Set (Module.End k X)ˣ) := zClosed_zClosureGroup
  have mem (t : k) : f t ∈ monodromy X :=
    nat_all (zc.preimage rf) (fun n => by
      change f n ∈ monodromy X
      rw [ef]
      exact (monodromy X).pow_mem a.prop n) t
  exact ⟨fun t => ⟨f t, mem t⟩, rf.subtype_mk _, fun n => Subtype.ext (ef n)⟩

/-! ## Slicing coordinates -/

variable [RegularGroup k H]

/-- A regular function on H measuring displacement by N additively.
Look at a subquotient with nontrivial N-action but just a two-step
filtration with graded action trivial. -/
private lemma coordinate (Y : FRep k H) (hy : Y.Algebraic) (N : Subgroup H)
    (le : N ≤ radical Y) (X : FRep k H)
    (hX : X.IsSubquotient Y) (hne : ∃ a ∈ N, ∃ v, X.ρ a v ≠ v) :
    ∃ f : H → k, Regular k f ∧ (∀ x, ∀ a ∈ N, f (x * a) = f x + f a) ∧
      ∃ a ∈ N, f a = 1 := by
  induction X using ses_induction with
  | zero X h =>
    obtain ⟨_, _, _, hne⟩ := hne
    have := X.dim_eq_zero_iff.mp h
    exact (hne (Subsingleton.elim ..)).elim
  | step W X Q seq hW ih =>
    by_cases hq : ∃ a ∈ N, ∃ v, Q.ρ a v ≠ v
    · exact ih (seq.isSubquotient_right.trans hX) hq
    push Not at hq
    have hw (a) (ha : a ∈ N) : W.ρ a = 1 :=
      (mem_radical Y).mp (le ha) _ hW.semisimple (seq.isSubquotient_left.trans hX)
    obtain ⟨i, b, seq⟩ := seq
    obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr seq.injective)
    let P := i.toLinearMap ∘ₗ p
    -- The W-components of the conjugated readings.
    obtain ⟨a₀, ha₀, v, hv⟩ := hne
    obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one k (sub_ne_zero.mpr hv)
    let f := fun x => L (X.ρ x⁻¹ (P (X.ρ x v)))
    have rf : Regular k f := by
      let h := (hy.of_subquotient hX).regular
      have c := regular_const (k := k) (X := H) (y := (P : Module.End k X))
      exact ((h.comp regular_id.inv).mul (c.mul h)).linear (L ∘ₗ LinearMap.applyₗ v)
    -- In a difference, the change in input lands in W,
    -- and W is read exactly by P.
    have diff (x a : H) (ha : a ∈ N) : f (x * a) - f x = L (X.ρ a v - v) := by
      obtain ⟨w, e⟩ := (seq.exact (X.ρ a v - v)).mp (by
        rw [map_sub, b.comm, hq a ha, sub_self])
      have inv (z) : X.ρ a⁻¹ (X.ρ x⁻¹ (P z)) = X.ρ x⁻¹ (P z) := by
        change X.ρ a⁻¹ (X.ρ x⁻¹ (i (p z))) = X.ρ x⁻¹ (i (p z))
        rw [← i.comm, ← i.comm, hw _ (N.inv_mem ha), Module.End.one_apply]
      have proj (z) : P (i z) = i z := congrArg i (LinearMap.congr_fun hp z)
      unfold f
      rw [mul_inv_rev, map_mul, Module.End.mul_apply, inv,
        ← map_sub, ← map_sub, ← P.map_sub,
        map_mul, Module.End.mul_apply, ← (X.ρ x).map_sub, ← e, ← i.comm,
        proj, i.comm, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, Module.End.one_apply]
    have atOne (a : H) (ha : a ∈ N) := one_mul a ▸ diff 1 a ha
    refine ⟨fun x => f x - f 1, rf.sub regular_const, ?_, a₀, ha₀, (atOne a₀ ha₀).trans hL⟩
    intro x a ha
    beta_reduce
    rw [atOne a ha, ← diff x a ha]
    abel

private def HasSelector (k : Type) [Field k] {H : Type} [Group H] [Coord k H]
    (N : Subgroup H) : Prop :=
  ∃ r : H → H, Regular k r ∧ (∀ x, x⁻¹ * r x ∈ N) ∧
    ∀ x y, x⁻¹ * y ∈ N → r x = r y

/-- A regular selector on left cosets, by Noetherian induction. -/
private lemma selector [CharZero k] [Affine k H]
    (Y : FRep k H) (hy : Y.Algebraic) (inj : Function.Injective Y.ρ)
    (interp : ∀ a ∈ radical Y, ∃ u : k → H,
      Regular k u ∧ ∀ n : ℕ, u n = a ^ n) :
    HasSelector k (radical Y) := by
  refine zClosed_induction k
    (P := fun s => ∀ N : Subgroup H, s = N → N ≤ radical Y → HasSelector k N)
    ?_ (zClosed_radical Y hy) _ rfl le_rfl
  · intro s hs ih N he le
    subst s
    by_cases move : ∃ a ∈ N, ∃ v, Y.ρ a v ≠ v
    swap
    · refine ⟨id, regular_id, fun x => by simp, ?_⟩
      push Not at move
      intro x y h
      have eq : Y.ρ (x⁻¹ * y) = Y.ρ 1 := by rw [map_one]; exact LinearMap.ext (move _ h)
      exact (inv_mul_eq_one.mp (inj eq))

    obtain ⟨f, rf, add, a, ha, fa⟩ := coordinate Y hy N le Y (.refl Y) move
    have f1 : f 1 = 0 := by simpa using add 1 1 N.one_mem
    let M : Subgroup H := {
      carrier := (N : Set H) ∩ {x | f x = 0}
      one_mem' := ⟨N.one_mem, f1⟩
      mul_mem' := fun {x y} hx hy => ⟨N.mul_mem hx.1 hy.1,
        show f _ = 0 by rw [add x y hy.1, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun {x} hx => ⟨N.inv_mem hx.1, by
        have q := add x⁻¹ x hx.1
        rw [inv_mul_cancel, f1, hx.2, add_zero] at q
        exact q.symm⟩ }
    have strict : (M : Set H) ⊂ (N : Set H) :=
      ⟨fun _ h => h.1, fun h => one_ne_zero (fa.symm.trans (h ha).2)⟩
    obtain ⟨r, rr, into, const⟩ := ih M
      (hs.inter (zClosed_eq rf regular_const)) strict M rfl (fun _ h => le h.1)

    -- Move each x in its coset to the transversal f = 0;
    -- then any remaining ambiguity is eliminated by r.
    obtain ⟨u, ru, eu⟩ := interp a (le ha)
    have hu (t) : u t ∈ N := nat_all (hs.preimage ru)
      (fun n => show u n ∈ N by rw [eu]; exact N.pow_mem ha n) t
    have fu (t) : f (u t) = t := nat_all
      (zClosed_eq (rf.comp ru) regular_id) (fun n => by
        change f (u n) = _
        rw [eu]
        induction n with
        | zero => simp [f1]
        | succ n ih => rw [pow_succ, add _ _ ha, ih, fa, Nat.cast_succ]) t
    let p := fun x => x * u (-f x)
    have into' (x) : x⁻¹ * p x ∈ N := by simpa [p] using hu (-f x)
    have zero (x) : f (p x) = 0 := by
      rw [add x _ (hu (-f x)), fu, add_neg_cancel]
    have trans {x y z} (h : x⁻¹ * y ∈ N) (k : y⁻¹ * z ∈ N) : x⁻¹ * z ∈ N := by
      simpa [mul_assoc] using N.mul_mem h k
    refine ⟨r ∘ p, rr.comp (regular_id.mul (ru.comp rf.neg)),
      fun x => trans (into' x) (into _).1, ?_⟩
    intro x y h
    have h' : (p x)⁻¹ * p y ∈ N := trans
      (by simpa using N.inv_mem (into' x)) (trans h (into' y))
    have eq := add (p x) _ h'
    rw [mul_inv_cancel_left, zero, zero, zero_add] at eq
    exact const _ _ ⟨h', eq.symm⟩

/-! ## The affine quotient -/

private lemma affine_quotient [Affine k H] (U : Subgroup H) [U.Normal]
    (h : HasSelector k U) :
    ∃ _coord : Coord k (H ⧸ U), AffineQuotient k U := by
  obtain ⟨r, rr, into, const⟩ := h
  let p := QuotientGroup.mk' U
  choose l el using QuotientGroup.mk'_surjective U
  let s := r ∘ l
  have left : Function.LeftInverse p s :=
    fun x => (QuotientGroup.eq.mpr (into (l x))).symm.trans (el x)
  have sp (x) : s (p x) = r x :=
    const _ _ (QuotientGroup.eq.mp (el (p x)))
  let := Coord.induced k s left.injective
  have rs : Regular k s := regular_of_induced rfl
  have rp : Regular k p :=
    (regular_iff_of_induced (i := s) rfl).mpr (rr.congr (fun x => (sp x).symm))
  refine ⟨this, ?_, ?_, ?_⟩
  · have eq : Set.range s = {x | s (p x) = x} := by
      ext x
      exact ⟨by rintro ⟨x, rfl⟩; exact congrArg s (left x), fun hx => ⟨_, hx⟩⟩
    exact affine_of_induced s rfl (eq.symm ▸ zClosed_eq (rs.comp rp) regular_id)
  · refine { mul := ?_, inv := ?_ }
    · apply (rp.comp ((rs.comp regular_fst).mul (rs.comp regular_snd))).congr
      intro x
      change p (s x.1 * s x.2) = x.1 * x.2
      rw [map_mul, left, left]
    · apply (rp.comp rs.inv).congr
      intro x
      change p (s x)⁻¹ = x⁻¹
      rw [map_inv, left]
  · exact fun f => ⟨fun hf => hf.comp rp, fun hf =>
      (hf.comp rs).congr fun x => congrArg f (left x)⟩

section

variable [CharZero k] [IsAlgClosed k] {G : Type} [Group G]

/-- The monodromy group quotiented by its unipotent radical is
an affine algebraic group. -/
lemma monodromy_affine_quotient (X : FRep k G) :
    ∃ _coord : Coord k (monodromy X ⧸ radical (tautological X)),
      AffineQuotient k (radical (tautological X)) :=
  affine_quotient _ (selector (tautological X)
    ((algebraic_taut X).comp _ regular_subtype_val)
    (fun _ _ h => Subtype.ext (Units.ext h)) (interpolate X))

/-- Affine quotient version of the factorization conclusion. -/
lemma Determinant.factors_affine {X : FRep k G} (h : Determinant (tautological X)) :
    ∃ _coord : Coord k (monodromy X ⧸ radical (tautological X)),
      AffineQuotient k (radical (tautological X)) ∧
      ∀ f : monodromy X → k, Regular k f → (∀ g x, f (g * x * g⁻¹) = f x) →
        ∃ F' : monodromy X ⧸ radical (tautological X) → k, Regular k F' ∧
          ∀ g : monodromy X, f g = F' g := by
  obtain ⟨q, hq⟩ := monodromy_affine_quotient X
  refine ⟨q, hq, fun f hf hc => ?_⟩
  obtain ⟨F', e⟩ := h.factors hf hc
  exact ⟨F', (hq.coordinates _).mpr (hf.congr e), e⟩

end

end OAI.NumberTheory.Langlands.BlochKato.Positive
