module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Density.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Induce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Rigidity
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Characters

/-!
# L equality or density-one agreement detects the induced representation
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

open BSD BSD.Common Abelian Filter

section
open Polynomial
variable {K : Type} [Field K] [NumberField K] [Places K]

lemma fiber_iff (v : FPlace K) (p : Nat.Primes) :
    v.below ℚ = ratPlace p ↔ p.val ∣ q v.toPrime := by
  have e : q v.toPrime = v.q := v.q_eq.symm
  rw [e, v.q_eq_pow ℚ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    exact dvd_pow_self _ (v.inertiaDeg_pos ℚ).ne'
  · let r : Nat.Primes := v.below ℚ
    have : p.val ∣ r.val := p.prop.dvd_of_dvd_pow h
    exact Subtype.ext (Nat.prime_dvd_prime_iff_eq p.prop r.prop |>.mp this).symm

lemma eval_grouped (E : Euler (FPlace K)) (p : Nat.Primes) (s : ℂ) :
    (grouped (ofCovariant E) p).eval ((p.val : ℂ) ^ (-s)) =
      (E.induce ℚ).D (ratPlace p) (s-1) := by
  let e : {v : FPlace K // v.below ℚ = ratPlace p} ≃ {v : FinitePrime K // p.val ∣ q v} :=
    FPlace.equivPrime.subtypeEquiv (fiber_iff · p)
  rw [grouped, ← finprod_comp_equiv e, finprod_eq_prod_of_fintype, eval_prod,
      Euler.D_induce]
  refine Finset.prod_congr rfl ?_
  rintro ⟨v,h⟩ -
  change (expand ℂ (Nat.log p.val (q v.toPrime)) (ofCovariant E v.toPrime)).eval _ = _
  have f := inv_injective (factor_ofCovariant E v s)
  rw [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, ← f]
  have qv : q v.toPrime = p.val ^ (v.inertiaDeg ℚ) :=
    v.q_eq.symm.trans (by rw [v.q_eq_pow ℚ, h]; rfl)
  rw [qv, Nat.log_pow p.prop.one_lt, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      mul_comm _ (-s), Complex.cpow_mul_nat]
end

lemma tr_local {E E' : Euler Nat.Primes} (h : E.Good (-1/2)) (h' : E'.Good (-1/2))
    (p) (e : ∀ s, E.D p s = E'.D p s) : E.tr p 1 = E'.tr p 1 := by
  let F : Euler Nat.Primes := fun v => if v = p then E' v else E v
  have g : F.Good (-1/2) := by
    constructor
    · intro v; unfold F; split
      · exact h'.monic _
      · exact h.monic _
    · intro v; unfold F; split
      · exact h'.root_le _
      · exact h.root_le _
    · obtain ⟨a,ha⟩ := h.degree_bdd
      obtain ⟨b,hb⟩ := h'.degree_bdd
      refine ⟨max a b, fun v => ?_⟩
      unfold F
      split
      · exact (hb _).trans (le_max_right _ _)
      · exact (ha _).trans (le_max_left _ _)
  have eq (s) : E.L s = F.L s := by
    refine tprod_congr fun v => congrArg Inv.inv ?_
    unfold Euler.D F
    split
    · subst v; exact e s
    · rfl
  refine (Euler.tr_eq_of_L_eq h g (fun s _ => eq s) p 0).trans ?_
  simp [F, Euler.tr]

/-- Induced representations indexed by choices of auxiliary prime. -/
abbrev Family := (q : Nat.Primes) → [Algebra ℚ_[q] ℂ] → Rep.{0} ℂ (GalAbs ℚ)

def Match (U V : Family) : Prop :=
  ∀ᶠ q : Nat.Primes in cofinite, ∀ [Algebra ℚ_[q] ℂ], Nonempty ((U q).ρ ≃ᵣ (V q).ρ)

section
variable (A : AV ℚ) (E : Euler (FPlace ℚ)) (q : Nat.Primes) [Algebra ℚ_[q] ℂ]
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

structure Signal (ρ : Representation ℂ (GalAbs ℚ) X) : Prop where
  embed : ∃ f : ρ →ᵣ A.ρVC q, Injective f
  compatible (v) : q ≠ v.p → E v = frobPoly true ρ v

variable {A E q}
  {ρ : Representation ℂ (GalAbs ℚ) X} {σ : Representation ℂ (GalAbs ℚ) Y}

lemma Signal.finite (h : Signal A E q ρ) : FiniteDimensional ℂ X :=
  let ⟨f, hf⟩ := h.embed
  Module.Finite.of_injective f.toLinearMap hf

lemma Signal.follows (h : Signal A E q ρ) : A.Follows q ρ E where
  embed := h.embed
  euler := (eventually_cofinite_ne q).mono fun v hv => h.compatible v hv.symm

lemma Signal.ss (h : Signal A E q ρ) (ha : (A.ρVC q).IsSemisimpleRepresentation) :
    ρ.IsSemisimpleRepresentation :=
  let ⟨f,hf⟩ := h.embed
  ha.of_injective f hf

lemma Signal.change (h : Signal A E q σ) (e : ρ ≃ᵣ σ) : Signal A E q ρ := by
  have := h.finite
  have : FiniteDimensional ℂ X := Module.Finite.equiv e.symm.toLinearEquiv
  obtain ⟨f,hf⟩ := h.embed
  exact ⟨⟨f.comp e.toIntertwiningMap, hf.comp e.toLinearEquiv.injective⟩, fun v hv =>
    (h.compatible v hv).trans (frobPoly_equiv _ e.symm _)⟩

end

variable {K K' : Type} [Field K] [Field K'] [NumberField K] [NumberField K']

structure Scans (D : EulerProduct K) (U : Family) (E : Euler (FPlace ℚ)) : Prop where
  good : E.Good (-1/2)
  l (s : ℂ) : 3/2 < s.re → D.L s = E.L (s-1)
  grouped (p : Nat.Primes) (s : ℂ) : (grouped D p).eval ((p.val : ℂ)^(-s)) =
    E.D (ratPlace p) (s-1)
  detect : ∃ A : AV ℚ, ∀ᶠ q : Nat.Primes in cofinite,
    ∀ [Algebra ℚ_[q] ℂ], Signal A E q (U q).ρ

def Monitor (D : EulerProduct K) (U : Family) : Prop := ∃ E, Scans D U E

variable {U V : Family} {D : EulerProduct K} {D' : EulerProduct K'} {E E' : Euler (FPlace ℚ)}

theorem monitor [Places K] (F : Euler (FPlace K)) (good : F.Good (-1/2)) (A : AV ℚ)
    (h : ∀ᶠ q : Nat.Primes in cofinite, ∀ [Algebra ℚ_[q] ℂ], Signal A (F.induce ℚ) q (U q).ρ) :
    Monitor (ofCovariant F) U :=
  ⟨_, good.induce ℚ, fun s hs => (L_ofCovariant F s).trans
    (good.L_induce ℚ (by simp; linarith)).symm, eval_grouped F, A, h⟩

lemma Scans.match_of_tr (d : Scans D U E) (d' : Scans D' V E') {P : Nat.Primes → Prop}
    (h : AV.Sufficient P)
    (eq : ∀ p, P p → E.tr (ratPlace p) 1 = E'.tr (ratPlace p) 1) :
    Match U V := by
  obtain ⟨A,a⟩ := d.detect
  obtain ⟨B,b⟩ := d'.detect
  filter_upwards [a,b,GS.Rigidity.large_end A.toGS,GS.Rigidity.large_end B.toGS]
    with q aq bq asq bsq alg
  have := aq.finite
  have := bq.finite
  exact (aq.ss asq.1).equiv_of_character_eq (bq.ss bsq.1)
    (aq.follows.character_eq bq.follows h (Eventually.of_forall eq))

theorem Monitor.read (d : Monitor D U) (d' : Monitor D' V) (h : Coincide D D') : Match U V := by
  obtain ⟨E,d⟩ := d
  obtain ⟨E',d'⟩ := d'
  refine d.match_of_tr d' AV.sufficient_all (fun p _ =>
    Euler.tr_eq_of_L_eq d.good d'.good ?_ p 0)

  intro z hz
  have hs : 3/2 < (z+1).re := by simp; linarith
  simpa using (d.l _ hs).symm.trans ((h _ hs).trans (d'.l _ hs))

theorem Monitor.sync (d : Monitor D U) (d' : Monitor D' V) (h : Match U V) :
    Coincide D D' := by
  obtain ⟨E,d⟩ := d
  obtain ⟨E',d'⟩ := d'
  obtain ⟨A,a⟩ := d.detect
  obtain ⟨B,b⟩ := d'.detect
  have eq : E = E' := by
    funext v
    obtain ⟨q,ne,aq,bq,e⟩ := ((eventually_cofinite_ne v.p).and (a.and (b.and h))).exists
    let := padicComplex q
    exact (aq.compatible v ne).trans ((bq.change e.some).compatible v ne).symm
  exact fun s hs => by rw [d.l s hs, d'.l s hs, eq]

theorem Monitor.dense (d : Monitor D U) (d' : Monitor D' V) (h : DenseAgreement D D') :
    Coincide D D' := by
  apply d.sync d'
  obtain ⟨B,hzero,e⟩ := h
  obtain ⟨E,d⟩ := d
  obtain ⟨E',d'⟩ := d'
  refine d.match_of_tr d' (Density.sufficient hzero)
    (fun p hp => tr_local d.good d'.good p ?_)
  intro z
  have k := d'.grouped p (z+1)
  rw [← e p hp, d.grouped, add_sub_cancel_right] at k
  exact k

abbrev nullRep : Representation ℂ (GalAbs ℚ) Unit :=
  Representation.trivial ℂ _ _

def silent : Family := fun _ _ => Rep.of nullRep

def empty : Euler (FPlace ℚ) := fun _ => 1

lemma quiet_l (s) : (ofCovariant empty).L s = 1 := by
  have rr : Polynomial.reverse (1 : Polynomial ℂ) = 1 := by
    simpa using (Polynomial.reverse_C (1 : ℂ))
  simp [L_ofCovariant, Euler.L, Euler.D, empty, rr]

lemma silent_monitor (A : AV ℚ) : Monitor (ofCovariant empty) silent := by
  have good : empty.Good (-1/2) := by
    refine ⟨fun _ => Polynomial.monic_one, ?_, 0, ?_⟩ <;> simp [empty]
  apply monitor empty good A
  filter_upwards with q alg
  change Signal _ _ _ nullRep
  refine ⟨⟨0,fun _ _ _ => Subsingleton.elim _ _⟩, fun v _ => ?_⟩
  simp [Euler.induce, empty, frobPoly]

  intro
  rw [Subsingleton.elim (frobOp true nullRep v) 1, LinearMap.charpoly_one,
    finrank_zero_of_subsingleton, pow_zero]

theorem Monitor.silent_iff (d : Monitor D U) :
    (∀ s : ℂ, 3/2 < s.re → D.L s = 1) ↔
      ∀ᶠ q : Nat.Primes in cofinite, ∀ [Algebra ℚ_[q] ℂ], finrank ℂ (U q) = 0 := by
  obtain ⟨E,m⟩ := id d
  obtain ⟨A,a⟩ := m.detect
  constructor
  · intro h
    filter_upwards [d.read (silent_monitor A)
      (fun s hs => by rw [quiet_l, h s hs])] with q e alg
    exact e.some.toLinearEquiv.finrank_eq.trans (finrank_zero_of_subsingleton (M:=Unit))
  · intro h s hs
    rw [← quiet_l s]
    refine d.sync (silent_monitor A) ?_ s hs
    filter_upwards [a,h] with q g e alg
    have := g.finite
    have : Subsingleton (U q) := finrank_zero_iff.mp e
    change Nonempty (_ ≃ᵣ nullRep)
    exact ⟨.ofLinearEquiv (.ofSubsingleton _ _) (fun _ _ => Subsingleton.elim _ _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
