import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.LinearIndependent
import OAI.RepresentationTheory.Algebraic.CoordinateRing

/-!
A countably generated algebra of complex coordinates admits character tests for ideals and for
vanishing on a localization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

namespace JetCharts
open OAI.RepresentationTheory.Algebraic Cardinal

private theorem closure_countable {A : Type} [Monoid A] {S : Set A} (hs : S.Countable) :
    (Submonoid.closure S : Set A).Countable := by
  have := hs.to_subtype
  apply (Set.countable_range (fun l : List S => (l.map Subtype.val).prod)).mono
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x,hx⟩], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul _ _ _ _ h k =>
    rcases h with ⟨l, rfl⟩
    rcases k with ⟨m, rfl⟩
    exact ⟨l ++ m, by simp⟩

def CountablyGenerated (A : Type) [CommRing A] [Algebra ℂ A] : Prop :=
  ∃ S : Set A, S.Countable ∧ Algebra.adjoin ℂ S = ⊤

theorem CountablyGenerated.rank {A : Type} [CommRing A] [Algebra ℂ A] (h : CountablyGenerated A) :
    Module.rank ℂ A ≤ ℵ₀ := by
  obtain ⟨S, hs, e⟩ := h
  have := (rank_span_le (R := ℂ) (Submonoid.closure S : Set A)).trans
    (mk_le_aleph0_iff.mpr (closure_countable hs).to_subtype)
  rw [← Algebra.adjoin_eq_span, e] at this
  rwa [← rank_top]

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

private theorem lifts_of_rank {K : Type} [Field K] [Algebra ℂ K] (h : Module.rank ℂ K ≤ ℵ₀) :
    Nonempty (K →ₐ[ℂ] ℂ) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have : Algebra.IsAlgebraic ℂ K := by
    constructor
    intro y
    by_contra ht
    have := (Transcendental.linearIndependent_sub_inv ht).cardinal_lift_le_rank
    simp only [lift_id] at this
    exact aleph0_lt_mk.not_ge (this.trans h)
  exact ⟨IsAlgClosed.lift⟩

theorem CountablyGenerated.exists_character_zero_on_ideal (h : CountablyGenerated A) (I : Ideal A)
    (hI : I ≠ ⊤) :
    ∃ χ : A →ₐ[ℂ] ℂ, ∀ a ∈ I, χ a = 0 := by
  obtain ⟨m, hm, hle⟩ := I.exists_le_maximal hI
  let := Ideal.Quotient.field m
  let q := Ideal.Quotient.mkₐ ℂ m
  have hr := q.toLinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ_surjective ℂ m)
  obtain ⟨f⟩ := lifts_of_rank (K := A ⧸ m) (hr.trans h.rank)
  exact ⟨f.comp q, fun a ha => by
    have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
    rw [AlgHom.comp_apply, hqa, map_zero]⟩

theorem CountablyGenerated.extend (h : CountablyGenerated A) (f : A →ₐ[ℂ] B) {S : Set B}
    (hs : S.Countable)
    (g : ∀ R : Subalgebra ℂ B, (∀ a, f a ∈ R) → (∀ b ∈ S, b ∈ R) → ∀ b, b ∈ R) :
    CountablyGenerated B := by
  obtain ⟨T, ht, e⟩ := h
  refine ⟨f '' T ∪ S, (ht.image f).union hs, top_unique ?_⟩
  let R := Algebra.adjoin ℂ (f '' T ∪ S)
  have ht' : (⊤ : Subalgebra ℂ A) ≤ R.comap f := by
    rw [← e]
    exact Algebra.adjoin_le (fun a ha => Algebra.subset_adjoin (Or.inl ⟨_, ha, rfl⟩))
  exact fun b _ =>
    g R (fun a => ht' (show a ∈ (⊤ : Subalgebra ℂ A) from trivial))
      (fun _ hb => Algebra.subset_adjoin (Or.inr hb)) b

theorem CountablyGenerated.loc (h : CountablyGenerated A) (M : Submonoid A) [Countable M] :
    CountablyGenerated (Localization M) := by
  let f := IsScalarTower.toAlgHom ℂ A (Localization M)
  have u (m : M) : IsUnit (f m) := IsLocalization.map_units _ m
  let v (m : M) := ((u m).unit⁻¹ : (Localization M)ˣ).val
  apply h.extend f (Set.countable_range v)
  intro R hR hv b
  obtain ⟨⟨a, m⟩, e⟩ := IsLocalization.surj M b
  change b * f m = f a at e
  have : b = f a * v m := by rw [← e,mul_assoc,(u m).mul_val_inv,mul_one]
  rw [this]
  exact R.mul_mem (hR _) (hv _ ⟨_, rfl⟩)

theorem CountablyGenerated.exists_nonvanishing_character (h : CountablyGenerated A) {S : Set A}
    (hs : S.Countable)
    (hne : 0 ∉ Submonoid.closure S) :
    ∃ χ : A →ₐ[ℂ] ℂ, ∀ f ∈ S, χ f ≠ 0 := by
  let M := Submonoid.closure S
  have : Countable M := (closure_countable hs).to_subtype
  let i := IsScalarTower.toAlgHom ℂ A (Localization M)
  have : Nontrivial (Localization M) := by
    apply nontrivial_of_ne (i 1) 0
    intro e
    obtain ⟨m, em⟩ := (IsLocalization.map_eq_zero_iff M (Localization M) 1).mp e
    rw [mul_one] at em
    exact hne (em ▸ m.property)
  obtain ⟨φ, _⟩ := (h.loc M).exists_character_zero_on_ideal ⊥ bot_ne_top
  refine ⟨φ.comp i, fun f hf => ?_⟩
  have : IsUnit (i f) := IsLocalization.map_units _ (⟨f, Submonoid.subset_closure hf⟩ : M)
  exact (this.map φ).ne_zero

variable {X : Type}

def IdealHasZero (Q : CoordinateRing X) : Prop :=
  ∀ I : Ideal Q, I ≠ ⊤ → ∃ x : X, ∀ f ∈ I, f.val x = 0

/-- Closed countable-coordinate space. -/
structure ClosedCoordinates (Q : CoordinateRing X) : Prop where
  countablyGenerated : CountablyGenerated Q
  character_eq_eval (χ : Q →ₐ[ℂ] ℂ) : ∃ x : X, ∀ f, χ f = f.val x

variable {Q : CoordinateRing X}

theorem ClosedCoordinates.idealHasZero (h : ClosedCoordinates Q) : IdealHasZero Q := by
  intro I hI
  obtain ⟨χ, hχ⟩ := h.countablyGenerated.exists_character_zero_on_ideal I hI
  obtain ⟨x, hx⟩ := h.character_eq_eval χ
  exact ⟨x, fun f hf => (hx f).symm.trans (hχ f hf)⟩

theorem IdealHasZero.unit (h : IdealHasZero Q)
    {f : Q} (hne : ∀ x, f.val x ≠ 0) : IsUnit f := by
  by_contra hf
  obtain ⟨x, hx⟩ := h (Ideal.span {f}) (fun e => hf (Ideal.span_singleton_eq_top.mp e))
  exact hne x (hx _ (Ideal.subset_span rfl))

theorem ClosedCoordinates.vanish (h : ClosedCoordinates Q) {D : Set Q} (hd : D.Countable) (f : Q)
    (hz : ∀ x : X, (∀ d ∈ D, d.val x ≠ 0) → f.val x = 0) :
    ∃ d ∈ Submonoid.closure D, d * f = 0 := by
  have bad : 0 ∈ Submonoid.closure (insert f D) := by
    by_contra hn
    obtain ⟨χ, hχ⟩ := h.countablyGenerated.exists_nonvanishing_character (hd.insert f) hn
    obtain ⟨x, hx⟩ := h.character_eq_eval χ
    simp only [hx] at hχ
    exact hχ f (.inl rfl) (hz x fun _ hd' => hχ _ (.inr hd'))
  have step g (hg : g ∈ Submonoid.closure (insert f D)) :
      ∃ d ∈ Submonoid.closure D,
        ∀ x, g.val x = 0 → d.val x = 0 ∨ f.val x = 0 := by
    induction hg using Submonoid.closure_induction with
    | mem g hg =>
      rcases hg with (rfl | hg)
      · exact ⟨1, one_mem _, fun _ h0 => .inr h0⟩
      · exact ⟨g, Submonoid.subset_closure hg, fun _ h0 => .inl h0⟩
    | one => exact ⟨1,one_mem _,fun _ h0 => .inl h0⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨d, hd', wd⟩ := iha
      obtain ⟨e, he, we⟩ := ihb
      refine ⟨d*e, mul_mem hd' he, fun x h0 => ?_⟩
      change a.val x * b.val x = 0 at h0
      change d.val x * e.val x = 0 ∨ _
      rw [mul_eq_zero] at h0 ⊢
      exact h0.elim (fun ha => (wd x ha).imp_left Or.inl) (fun hb => (we x hb).imp_left Or.inr)
  obtain ⟨d, hd', w⟩ := step _ bad
  refine ⟨d, hd', Subtype.ext (funext fun x => ?_)⟩
  exact mul_eq_zero.mpr (w x rfl)

def evaluate (Q : CoordinateRing X) (x : X) : Q →ₐ[ℂ] ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem adjoin_in {S : Set Q}
    (hq : Algebra.adjoin ℂ (Subtype.val '' S) = Q) :
    Algebra.adjoin ℂ S = ⊤ := by
  let R := Algebra.adjoin ℂ S
  have : Q ≤ R.map Q.val := hq.ge.trans (Algebra.adjoin_le (by
    rintro _ ⟨f, hf, rfl⟩; exact ⟨f, Algebra.subset_adjoin hf, rfl⟩))
  apply top_unique
  intro f _
  obtain ⟨g, hg, e⟩ := this f.property
  exact (Subtype.ext e : g = f) ▸ hg

theorem ClosedCoordinates.of_generators {ι : Type} [Countable ι] (g : ι → Q)
    (hq : Algebra.adjoin ℂ (Set.range (fun i => (g i).val)) = Q)
    (hx : ∀ χ : Q →ₐ[ℂ] ℂ, ∃ x, ∀ i, χ (g i) = (g i).val x) :
    ClosedCoordinates Q := by
  have e : Algebra.adjoin ℂ (Set.range g) = ⊤ :=
    adjoin_in (by rw [← Set.range_comp]; exact hq)
  refine ⟨⟨_, Set.countable_range _, e⟩, fun χ => ?_⟩
  obtain ⟨x, hx⟩ := hx χ
  exact ⟨x, DFunLike.congr_fun (show χ = evaluate Q x from
    AlgHom.ext_of_adjoin_eq_top e (by rintro _ ⟨i,rfl⟩; exact hx i))⟩

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.RepresentationTheory.Algebraic

variable {X Y Z I : Type} {O : CoordinateRing X} {P : CoordinateRing Y}

def rebase {p : Y → X} (hp : IsRegular P O p) : O →ₐ[ℂ] P where
  toFun a := ⟨_, hp a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def adjoinCoordinates (O : CoordinateRing X) (p : Y → X) (f : I → Y → ℂ) : CoordinateRing Y :=
  Algebra.adjoin ℂ
    (Set.range (fun a : O => fun y => a.val (p y)) ∪ Set.range f)

namespace adjoinCoordinates
variable (O) (p : Y → X) (f : I → Y → ℂ)

lemma reg : IsRegular (adjoinCoordinates O p f) O p :=
  fun a ha => Algebra.subset_adjoin (.inl ⟨⟨a, ha⟩, rfl⟩)

def pull : O →ₐ[ℂ] adjoinCoordinates O p f := rebase (reg O p f)

def key (i : I) : adjoinCoordinates O p f :=
  ⟨f i, Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩

variable {O p f}

lemma lift {Q : CoordinateRing Z} {u : Z → Y}
    (h : IsRegular Q O (fun z => p (u z)))
    (k : ∀ i, IsPolynomial Q (fun z => f i (u z))) :
    IsRegular Q (adjoinCoordinates O p f) u := by
  apply IsRegular.adjoin
  rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
  · exact h a.property
  · exact IsPolynomial.scalar.mp (k i)

lemma generates :
    Algebra.adjoin ℂ (Set.range (pull O p f) ∪ Set.range (key O p f)) = ⊤ := by
  apply adjoin_in
  rw [Set.image_union, ←Set.range_comp, ←Set.range_comp]
  rfl

lemma closedCoordinates [Countable I] (h : ClosedCoordinates O)
    (realise : ∀ (χ : adjoinCoordinates O p f →ₐ[ℂ] ℂ) (x : X),
      (∀ a, χ (pull O p f a) = a.val x) →
      ∃ y, p y = x ∧ ∀ i, χ (key O p f i) = f i y) :
    ClosedCoordinates (adjoinCoordinates O p f) where
  countablyGenerated := by
    apply h.countablyGenerated.extend (pull O p f) (Set.countable_range (key O p f))
    intro R hbase hf
    have e : ⊤ ≤ R := generates ▸ Algebra.adjoin_le
      (Set.union_subset (by rintro _ ⟨a, rfl⟩; exact hbase a) hf)
    exact fun _ => e trivial
  character_eq_eval χ := by
    obtain ⟨x, hx⟩ := h.character_eq_eval (χ.comp (pull O p f))
    obtain ⟨y, rfl, k⟩ := realise χ x hx

    have e : χ = evaluate _ y := by
      apply AlgHom.ext_of_adjoin_eq_top generates
      rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
      · exact hx a
      · exact k i
    exact ⟨y, DFunLike.congr_fun e⟩

@[elab_as_elim] lemma induction
    (motive : adjoinCoordinates O p f → Prop)
    (base : ∀ a, motive (pull O p f a))
    (key : ∀ i, motive (key O p f i))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (mul : ∀ a b, motive a → motive b → motive (a*b))
    (v : adjoinCoordinates O p f) : motive v := by
  have hv :
      v ∈ Algebra.adjoin ℂ (Set.range (pull O p f) ∪ Set.range (adjoinCoordinates.key O p f)) := by
    rw [generates]; trivial
  induction hv using Algebra.adjoin_induction with
  | mem v hv =>
    rcases hv with ⟨a,rfl⟩|⟨i,rfl⟩
    · exact base a
    · exact key i
  | algebraMap c => rw [← AlgHom.commutes (pull O p f)]; exact base _
  | add => exact add _ _ ‹_› ‹_›
  | mul => exact mul _ _ ‹_› ‹_›

end adjoinCoordinates
end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Coordinate restriction to simultaneous nonvanishing locus. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.RepresentationTheory.Algebraic

variable {X Y : Type} {O : CoordinateRing X} {P : CoordinateRing Y}

abbrev nonvanishingLocus (D : Set O) : Type :=
  {x : X // ∀ a ∈ D, a.val x ≠ 0}

/-- A vanishing principle for countable restrictions. -/
def DetectsLocalization (O : CoordinateRing X) : Prop :=
  ∀ D : Set O, D.Countable → ∀ f : O,
    (∀ x : nonvanishingLocus D, f.val x = 0) →
    ∃ d ∈ Submonoid.closure D, d * f = 0

lemma ClosedCoordinates.detectsLocalization (h : ClosedCoordinates O) : DetectsLocalization O :=
  fun _ c f hf => h.vanish c f (fun x hx => hf ⟨x, hx⟩)

lemma DetectsLocalization.onto {p : Y → X} (h : DetectsLocalization P)
    (r : IsRegular P O p) (s : Function.Surjective p) :
    DetectsLocalization O := by
  intro D c f hf
  obtain ⟨e, he, H⟩ := h _ (c.image (rebase r)) (rebase r f)
    (fun y => hf ⟨p y, fun _ ha => y.property _ ⟨_, ha, rfl⟩⟩)
  have : ∃ d ∈ Submonoid.closure D, rebase r d = e := by
    clear H
    induction he using Submonoid.closure_induction with
    | mem e he => obtain ⟨d,hd,rfl⟩ := he; exact ⟨_,Submonoid.subset_closure hd,rfl⟩
    | one => exact ⟨1,one_mem _,map_one _⟩

    | mul _ _ _ _ i j =>
      obtain ⟨d, hd, rfl⟩ := i; obtain ⟨e, he, rfl⟩ := j
      exact ⟨_, mul_mem hd he, map_mul _ d e⟩
  obtain ⟨d, hd, rfl⟩ := this
  refine ⟨d, hd, Subtype.ext ?_⟩
  funext x
  obtain ⟨y, rfl⟩ := s x
  exact congrArg (evaluate P y) H

variable (D : Set O)

def inverseDenominator (d : D) (x : nonvanishingLocus D) := (d.val.val x)⁻¹

def localizeCoordinates : CoordinateRing (nonvanishingLocus D) :=
  adjoinCoordinates O Subtype.val (inverseDenominator D)

namespace localizeCoordinates

lemma reg : IsRegular (localizeCoordinates D) O Subtype.val := adjoinCoordinates.reg ..

def pull : O →ₐ[ℂ] localizeCoordinates D := adjoinCoordinates.pull ..

def key (d : D) : localizeCoordinates D := adjoinCoordinates.key _ _ _ d

lemma one (d : D) : pull D d * key D d = 1 :=
  Subtype.ext (funext fun x => mul_inv_cancel₀ (x.property _ d.property))

lemma inv (d) (hd : d ∈ D) : IsUnit (pull D d) :=
  isUnit_iff_exists_inv.mpr ⟨_, one D ⟨d, hd⟩⟩

lemma ker (u : DetectsLocalization O) (c : D.Countable) {f : O}
    (h : pull D f = 0) : ∃ d ∈ Submonoid.closure D, d*f = 0 :=
  u D c f (fun x => congrArg (evaluate _ x) h)

lemma sur (f : localizeCoordinates D) :
    ∃ d ∈ Submonoid.closure D, ∃ g, pull D d * f = pull D g := by
  induction f using adjoinCoordinates.induction with
  | base a =>
    exact ⟨1, one_mem _, a, by erw [map_one, one_mul]; rfl⟩

  | key d =>
    exact ⟨d, Submonoid.subset_closure d.property, 1, (one D d).trans (map_one _).symm⟩
  | add a b i j =>
    obtain ⟨d, hd, g, hg⟩ := i; obtain ⟨e, he, k, hk⟩ := j
    refine ⟨_, mul_mem hd he, e*g+d*k, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ←hg, ←hk]
    unfold localizeCoordinates at *
    ring
  | mul a b i j =>
    obtain ⟨d, hd, g, hg⟩ := i; obtain ⟨e, he, k, hk⟩ := j
    refine ⟨_, mul_mem hd he, g*k, ?_⟩
    rw [map_mul, map_mul, ←hg, ←hk]
    exact mul_mul_mul_comm ..

lemma poly_back (d) (hd : d ∈ D) :
    IsPolynomial (localizeCoordinates D) (fun x => (d.val x.val)⁻¹) :=
  IsPolynomial.scalar.mpr (key D ⟨d, hd⟩).property

lemma lift {u : Y → nonvanishingLocus D} (hu : IsRegular P O (fun y => (u y).val))
    (hk : ∀ d ∈ D, IsPolynomial P (fun y => (d.val (u y))⁻¹)) :
    IsRegular P (localizeCoordinates D) u :=
  adjoinCoordinates.lift hu (fun d => hk _ d.property)

lemma closedCoordinates (c : D.Countable) (h : ClosedCoordinates O) :
    ClosedCoordinates (localizeCoordinates D) := by
  have := c.to_subtype
  apply adjoinCoordinates.closedCoordinates h
  intro χ x hx
  change localizeCoordinates D →ₐ[ℂ] ℂ at χ
  have u (d : D) : d.val.val x * χ (key D d) = 1 := by
    rw [←hx]
    exact (map_mul ..).symm.trans ((congrArg χ (one D d)).trans (map_one _))
  have hxD : ∀ d ∈ D, d.val x ≠ 0 := fun d hd =>
    left_ne_zero_of_mul_eq_one (u ⟨d, hd⟩)
  exact ⟨⟨x, hxD⟩, rfl, fun d => (inv_eq_of_mul_eq_one_right (u d)).symm⟩

end localizeCoordinates
end JetCharts

end

end OAI.Geometry.ExoticSphere
