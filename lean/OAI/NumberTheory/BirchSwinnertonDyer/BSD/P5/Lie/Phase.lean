module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.FormalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Formal.Formal

/-!
# Joint realization of the phase-jet and formal scalar actions

The operator ring needn't be small (Type 0, like `Formal`) or commutative.
We factor the two actions jointly through a small commutative square-zero
thickening of the residue ring. The two maps from the algebraic numbers agree
already in this small coefficient ring. Everything involving evaluation on
schemes can thus be done over the small coefficient ring; operator identities
follow by applying the representation.

`FormalPhase` and `FormalPhase.Compatible` are the output interface;
`FormalPhase.realize` below proves existence from first-order defects. We use
an auxiliary trivial extension by a free module of formal tangents,
then a quotient to set second-order products to zero.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

local notation "Ω" => AlgebraicClosure ℚ

@[expose] public section

variable {J C : Type} [CommRing J] [CommRing C] [Algebra ℚ J] [Algebra ℚ C]

/-- Common coefficient ring for `Formal` and the phase jets `J`, square-zero over
the phase residue ring `C`. -/
structure FormalPhase (res : J →ₐ[ℚ] C) (α : Ω →ₐ[ℚ] J) where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra ℚ R]
  ofJet : J →ₐ[ℚ] R
  ofFormal : Formal →ₐ[ℚ] R
  proj : R →ₐ[ℚ] C
  proj_ofJet (x) : proj (ofJet x) = res x
  proj_ofFormal (x) : proj (ofFormal x) = res (α (Formal.res x))
  canon (x) : ofFormal (Formal.canon x) = ofJet (α x)
  square_zero {x y} : proj x = 0 → proj y = 0 → x * y = 0

attribute [instance] FormalPhase.ring FormalPhase.algebra

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The actions `f` and `jet` are represented jointly through `P`. -/
def FormalPhase.Compatible {res : J →ₐ[ℚ] C} {α : Ω →ₐ[ℚ] J}
    (P : FormalPhase res α) (f : Formal →ₙₐ[ℚ] A) (jet : J →ₙₐ[ℚ] A) : Prop :=
  ∃ rep : P.R →ₙₐ[ℚ] A, (∀ x, rep (P.ofFormal x) = f x) ∧ ∀ x, rep (P.ofJet x) = jet x

/-- Conditions on the interpolation lifts for a joint representation. -/
structure FormalPhase.FirstOrder (res : J →ₐ[ℚ] C) (α : Ω →ₐ[ℚ] J)
    (jet : J →ₙₐ[ℚ] A) (L : Ω → A) : Prop where
  unital (x) : jet 1 * L x = L x
  commute (x y) : Commute (L x) (jet y)
  mixed (x y) : res y = 0 → jet y * (L x - jet (α x)) = 0
  square (x y) : (L x - jet (α x)) * (L y - jet (α y)) = 0

end

namespace FormalPhase

variable {J C : Type} [CommRing J] [CommRing C] [Algebra ℚ J] [Algebra ℚ C]
  {A : Type*} [Ring A] [Algebra ℚ A]

/-- Auxiliary universal tangent extension. -/
private abbrev Ext (J I : Type) [CommRing J] := TrivSqZeroExt J (I →₀ J)

private theorem extend {I : Type} (f : J →ₙₐ[ℚ] A) (n : I → A)
    (hu : ∀ i, f 1 * n i = n i)
    (hc : ∀ i x, Commute (n i) (f x))
    (hs : ∀ i j, n i * n j = 0) :
    ∃ e : Ext J I →ₙₐ[ℚ] A,
      (∀ x, e (TrivSqZeroExt.inl x) = f x) ∧
      (∀ i, e (TrivSqZeroExt.inr (Finsupp.single i 1)) = n i) ∧
      (∀ x y : Ext J I, x.fst * y.fst = 0 →
        (∀ i, f x.fst * n i = 0) → (∀ i, f y.fst * n i = 0) → e x * e y = 0) := by
  let g : (I →₀ J) →+ A :=
    Finsupp.liftAddHom fun i => {
      toFun := fun x => f x * n i
      map_zero' := by rw [map_zero, zero_mul]
      map_add' := fun x y => by rw [map_add, add_mul]
    }
  have single i x : g (Finsupp.single i x) = f x * n i :=
    Finsupp.liftAddHom_apply_single _ i x
  have smul x m : g (x • m) = f x * g m := by
    induction m using Finsupp.induction with
    | zero => rw [smul_zero, map_zero, mul_zero]
    | single_add i y m _ _ ih =>
      rw [smul_add, Finsupp.smul_single, smul_eq_mul, map_add, map_add, single,
        single, map_mul, ih, mul_add, mul_assoc]
  have comm m y : Commute (g m) (f y) := by
    induction m using Finsupp.induction with
    | zero => rw [map_zero]; exact Commute.zero_left _
    | single_add _ _ _ _ _ ih =>
      rw [map_add, single]
      exact .add_left (.mul_left ((Commute.all _ _).map f) (hc ..)) ih
  have sq m k : g m * g k = 0 := by
    induction k using Finsupp.induction with
    | zero => rw [map_zero, mul_zero]
    | single_add j _ _ _ _ ih =>
      rw [map_add, mul_add, ih, add_zero, single, ← mul_assoc, (comm ..).eq, mul_assoc]
      have : g m * n j = 0 := by
        clear ih
        induction m using Finsupp.induction with
        | zero => rw [map_zero, zero_mul]
        | single_add _ _ _ _ _ hm =>
          rw [map_add, add_mul, hm, add_zero, single, mul_assoc, hs, mul_zero]
      rw [this, mul_zero]
  refine ⟨{
    toFun := fun x => f x.fst + g x.snd
    map_zero' := by rw [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, map_zero, map_zero, add_zero]
    map_add' := fun x y => by
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add, map_add, add_add_add_comm]
    map_smul' := fun r x => by
      rw [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, map_rat_smul, map_rat_smul,
        ← smul_add]; rfl
    map_mul' := fun x y => by
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, map_mul,
        map_add, smul, smul, add_mul, mul_add, mul_add, sq, (comm ..).eq, add_zero, add_assoc]
  }, fun x => ?_, fun i => ?_, ?_⟩
  · exact show f x + g 0 = f x by rw [map_zero, add_zero]
  · exact show f 0 + g (Finsupp.single i 1) = n i by rw [map_zero, zero_add, single, hu]

  · intro x y h hx hy
    have mixed z (hz : ∀ i, f z * n i = 0) m : f z * g m = 0 := by
      induction m using Finsupp.induction with
      | zero => rw [map_zero, mul_zero]
      | single_add _ _ _ _ _ ih =>
        rw [map_add, mul_add, ih, add_zero, single, ← mul_assoc, ← map_mul, mul_comm z,
          map_mul, mul_assoc, hz, mul_zero]
    change (f _ + g _) * (f _ + g _) = 0
    rw [add_mul, mul_add, mul_add, ← map_mul, h, map_zero, mixed _ hx, (comm ..).eq,
      mixed _ hy, sq, add_zero, add_zero]

private structure Rock (C : Type) [CommRing C] [Algebra ℚ C]
    (A : Type*) [Ring A] [Algebra ℚ A] where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℚ R]
  proj : R →ₐ[ℚ] C
  rep : R →ₙₐ[ℚ] A
  square {x y} : proj x = 0 → proj y = 0 → x * y = 0

attribute [local instance] Rock.ring Rock.alg

private theorem rock (res : J →ₐ[ℚ] C) (e : J →ₙₐ[ℚ] A)
    (h : ∀ x y, res x = 0 → res y = 0 → e x * e y = 0) :
    ∃ (P : Rock C A) (i : J →ₐ[ℚ] P.R), (∀ x, P.proj (i x) = res x) ∧ ∀ x, P.rep (i x) = e x := by
  let K : Ideal J := {
    carrier := { x | res x = 0 ∧ e x = 0 }
    zero_mem' := ⟨map_zero _, map_zero _⟩
    add_mem' := fun hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero],
      by rw [map_add, hx.2, hy.2, add_zero]⟩
    smul_mem' := fun _ _ hx => ⟨by rw [smul_eq_mul, map_mul, hx.1, mul_zero],
      by rw [smul_eq_mul, map_mul, hx.2, mul_zero]⟩ }
  let q := Ideal.Quotient.mkₐ ℚ K
  have sur : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  choose s hs using (fun x => sur x)
  have hs' x : e (s (q x)) = e x := by
    have hk : s (q x) - x ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp <|
      show q (s (q x) - x) = 0 by rw [map_sub, hs, sub_self]
    exact sub_eq_zero.mp ((map_sub e _ _).symm.trans hk.2)
  let proj := Ideal.Quotient.liftₐ K res (fun _ hx => hx.1)
  have hp x : proj (q x) = res x := rfl
  refine ⟨{
    R := _
    proj := proj
    rep := {
      toFun := fun x => e (s x)
      map_zero' := by rw [← map_zero q, hs', map_zero]
      map_add' := by
        rintro x y
        obtain ⟨a, rfl⟩ := sur x; obtain ⟨b, rfl⟩ := sur y
        rw [← map_add, hs', hs', hs', map_add]
      map_smul' := by
        intro r x
        obtain ⟨a, rfl⟩ := sur x
        rw [← map_smul, hs', hs', map_smul]; rfl
      map_mul' := by
        intro x y
        obtain ⟨a, rfl⟩ := sur x; obtain ⟨b, rfl⟩ := sur y
        rw [← map_mul, hs', hs', hs', map_mul] }
    square := ?_ }, q, hp, hs'⟩
  intro x y
  obtain ⟨a, rfl⟩ := sur x; obtain ⟨b, rfl⟩ := sur y
  rw [hp, hp, ← map_mul]
  intro ha hb
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (show a * b ∈ K from
    ⟨by rw [map_mul, ha, zero_mul], (map_mul e _ _).trans (h _ _ ha hb)⟩)

variable {res : J →ₐ[ℚ] C}

private theorem rock' {jet : J →ₙₐ[ℚ] A} {I : Type} {n : I → A}
    (hu : ∀ i, jet 1 * n i = n i)
    (hc : ∀ i x, Commute (n i) (jet x))
    (hs : ∀ i j, n i * n j = 0)
    (hm : ∀ i x, res x = 0 → jet x * n i = 0)
    (hz : ∀ x y, res x = 0 → res y = 0 → x * y = 0) :
    ∃ (P : Rock C A) (j : J →ₐ[ℚ] P.R) (δ : I → P.R),
      (∀ x, P.proj (j x) = res x) ∧ (∀ x, P.rep (j x) = jet x) ∧
      (∀ x, P.proj (δ x) = 0) ∧ ∀ x, P.rep (δ x) = n x := by
  obtain ⟨e, hj, hd, hp⟩ := extend jet n hu hc hs
  obtain ⟨P, i, ht, hr⟩ := rock (res.comp (TrivSqZeroExt.fstHom ℚ J (I →₀ J))) e
    (fun x y hx hy => hp x y (hz _ _ hx hy) (fun k => hm k _ hx) (fun k => hm k _ hy))
  refine ⟨P, i.comp (TrivSqZeroExt.inlAlgHom ℚ J (I →₀ J)),
    fun x => i (TrivSqZeroExt.inr (Finsupp.single x 1)), fun x => ht _,
    fun x => (hr _).trans (hj x), fun x => (ht _).trans (map_zero res),
    fun x => (hr _).trans (hd x)⟩

attribute [local instance_reducible] Formal in
private theorem formal {R : Type} [CommRing R] [Algebra ℚ R] (b : Ω →ₐ[ℚ] R) (δ : Ω → R)
    (hs : ∀ i j, δ i * δ j = 0) :
    ∃ f : Formal →ₐ[ℚ] R,
      (∀ x, f (Formal.canon x) = b x) ∧ ∀ x, f (Formal.lift x) = b x + δ x := by
  obtain ⟨e, h, h', _⟩ := extend (b : Ω →ₙₐ[ℚ] R) δ
    (fun i => show b 1 * δ i = _ by rw [map_one, one_mul]) (fun _ _ => .all ..) hs
  change Formal →ₙₐ[ℚ] R at e
  have he1 : e 1 = 1 := (h 1).trans (map_one b)
  refine ⟨{
    toFun := e
    map_zero' := map_zero e
    map_add' := map_add e
    map_one' := he1
    map_mul' := map_mul e
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, he1, Algebra.algebraMap_eq_smul_one]
  }, h, fun x => ?_⟩
  change e (Formal.lift x) = _
  rw [Formal.lift, map_add]
  exact congrArg₂ (· + ·) (h x) (h' x)

/-- The phase jet and interpolation actions at first order extend compatibly.
`hz` says that the phase jets themselves are first order. -/
public theorem realize {α : Ω →ₐ[ℚ] J} {jet : J →ₙₐ[ℚ] A} {L : Ω → A}
    (hz : ∀ x y, res x = 0 → res y = 0 → x * y = 0)
    (h : FirstOrder res α jet L) :
    ∃ (f : Formal →ₙₐ[ℚ] A) (P : FormalPhase res α),
      P.Compatible f jet ∧ (∀ x, f (Formal.canon x) = jet (α x)) ∧
      (∀ x, f (Formal.lift x) = L x) := by
  let n := fun x => L x - jet (α x)
  have hu x : jet 1 * n x = n x := by
    dsimp [n]
    rw [mul_sub, h.unital, ← map_mul, one_mul]
  have hc x y : Commute (n x) (jet y) :=
    (h.commute ..).sub_left ((Commute.all _ _).map jet)
  obtain ⟨P, j, δ, pj, rj, pd, rd⟩ := rock' hu hc h.square h.mixed hz
  obtain ⟨g, hg, hl⟩ := formal (j.comp α) δ (fun _ _ => P.square (pd _) (pd _))
  have pf x : P.proj (g x) = res (α (Formal.res x)) := by
    induction x using Formal.induction with
    | lift x => rw [hl, map_add, pd, add_zero, AlgHom.comp_apply, pj, Formal.res_lift]
    | add _ _ ih ih' => simp only [map_add, ih, ih']
    | mul _ _ ih ih' => simp only [map_mul, ih, ih']
    | smul _ _ ih => simp only [map_smul, ih]
  let F : FormalPhase res α := {
    R := P.R
    ofJet := j
    ofFormal := g
    proj := P.proj
    proj_ofJet := pj
    proj_ofFormal := pf
    canon := hg
    square_zero := P.square }
  refine ⟨P.rep.comp (g : Formal →ₙₐ[ℚ] P.R), F, ⟨P.rep, fun _ => rfl, rj⟩,
    fun x => ?_, fun x => ?_⟩
  · change P.rep (g _) = _
    rw [hg, AlgHom.comp_apply, rj]
  · change P.rep (g _) = _
    rw [hl, map_add, rd, AlgHom.comp_apply, rj]
    exact add_sub_cancel _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.FormalPhase
