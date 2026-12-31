module

import OAI.FieldTheory.Langlands.Fixed
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.WD.MapBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Families
public import OAI.NumberTheory.Langlands.Compatibility
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.TateBasic

/-!
# Theorem on exact local compatibility – family wording

Putting the conclusions of P8 thm:comparison in one place.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Family

open FieldTheory.Langlands

open FRep _root_.Filter WeilDegree

variable [PeriodRings] [LocalWDData]
  {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  (E : IntermediateField ℚ (AlgClosure ℚ))

structure Pair (a b : TraceMember F) (f : ClosureHom F K) : Prop extends
    TraceMember.Match a b f where
  ht {V W} : a.Label f V → b.Label f W → V.SameTrace a.ι W b.ι →
    ∀ τ : K →+* AlgClosure ℚ, V.ht (a.ι.comp τ) = W.ht (b.ι.comp τ)
  res {V W} : a.Label f V → b.Label f W → V.SameTrace a.ι W b.ι →
    ∀ {L : Type} [Field L] [NumberField L] (g : ClosureHom K L),
      a.Label (g.comp f) (V.galRes g) ∧ b.Label (g.comp f) (W.galRes g) ∧
      (V.galRes g).SameTrace a.ι (W.galRes g) b.ι
  companions {V W} : a.Label f V → b.Label f W → V.SameTrace a.ι W b.ι →
    V.Companions a.ι W b.ι

variable {I : Type*} (A : I → TraceMember F)

structure Compatible : Prop where
  geometric (i) : (A i).X.Geometric
  pair (i j) {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) :
    Pair (A i) (A j) f
  common (i) {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) {V} :
    (A i).Label f V →
    V.Geometric ∧ V.Semisimple ∧ V.SameTrace (A i).ι V (A i).ι ∧
    ∃ w : ℤ,
    (V.Simple → ∀ t {W}, (A t).Label f W → V.SameTrace (A i).ι W (A t).ι →
      -W.arithWeight = w) ∧
    ∀ v : FinPlace K, ∃ M₀ : WD E (LocalWeil v.Comp),
      let M := M₀.map (algebraMap E (AlgClosure ℚ))
      (∀ g, Module.End.IsSemisimple (M.r.ρ g)) ∧
      (V.Simple → ∀ g, deg g = 1 → ∀ j, ∀ x ∈ (M.gr j).roots g,
        HasAllNorm x ((v.q : ℝ) ^ ((-(w:ℝ) - j) / 2))) ∧
      ∀ t {W}, (A t).Label f W → V.SameTrace (A i).ι W (A t).ι →
        (M.map (A t).ι).Iso (W.wd v)

/-- Transport a model along matched traces, using reciprocity WD
comparison for companions. -/
theorem Pair.transfer [CompanionsCompatibility] {a b : TraceMember F}
    {f : ClosureHom F K} (h : Pair a b f) {V W}
    (x : a.Label f V) (y : b.Label f W) (t : V.SameTrace a.ι W b.ι)
    {v : FinPlace K} {M : WD (AlgClosure ℚ) (LocalWeil v.Comp)}
    (u : (M.map a.ι).Iso (V.wd v)) :
    (M.map b.ι).Iso (W.wd v) := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv a.p
  have := countable_of_isAlgebraic ℚ (AlgClosure ℚ)
  obtain ⟨κ,k⟩ := exists_padic_complex_comparison b.ι (ι.toRingHom.comp a.ι)
  have e := (h.companions x y t).compatible.wd ι κ (fun z => (k z).symm) v
  have g := (M.map_map _ _).symm.trans ((u.map _).trans e)
  let φ := κ.symm.toRingHom
  have h' : φ.comp (ι.toRingHom.comp a.ι) = b.ι :=
    RingHom.ext fun z => κ.injective ((κ.apply_symm_apply _).trans (k z).symm)
  have h'' : φ.comp κ.toRingHom = RingHom.id _ := RingHom.ext κ.symm_apply_apply
  have := ((M.map_map _ _).symm.trans (g.map φ)).trans ((W.wd v).map_map _ _)
  rw [h', h''] at this
  exact this.trans (WD.map_id _)

variable {E}

private theorem pair {a i j : TraceMember F} (s : _root_.OAI.NumberTheory.Langlands.WeightMonodromy.Compatible a E)
    (hi : a.Agrees i) (hj : a.Agrees j) (f : ClosureHom F K) :
    Pair i j f := by
  have q := s.match_classes hi hj f
  refine ⟨q, fun x y t => (s.labels_ht hi hj f x y t).1, ?_, ?_⟩
  · intro V W x y t L _ _ g
    have := q.with_tate.galRes ⟨x,y,t⟩ g
    simp only [withTate,galRes_prod,galRes_galRes,galRes_tateLine] at this
    exact this
  · intro V W x y t
    obtain ⟨a,b,_⟩ := s.label hi f x
    obtain ⟨c,d,_⟩ := s.label hj f y
    exact ⟨a,c,b,d,q.with_tate.roots x y t⟩

/-- Members themselves. Same method as below. -/
theorem shared [CompanionsCompatibility] {a : TraceMember F}
    (s : _root_.OAI.NumberTheory.Langlands.WeightMonodromy.Compatible a E) (v : FinPlace F) :
    ∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp),
      ∀ {b : TraceMember F}, a.Agrees b → (M.map b.ι).Iso (b.X.wd v) := by
  obtain ⟨M,h⟩ := s.model v
  have g := (M.map_map _ _).trans (h s.self)
  refine ⟨M.map (algebraMap E (AlgClosure ℚ)), fun {b} m => ?_⟩
  have p := pair s s.self m (.id F)
  have := p.member
  rw [galRes_id, galRes_id] at this
  exact p.transfer this.1 this.2.1 this.2.2 g

theorem comparison [CompanionsCompatibility] (th : ExactLocalCompatibilityPlus) [Nonempty I]
    (z : FinPlace F → AlgClosure ℚ)
    (first : ∀ i, ∀ᶠ v in degreeOne F, (A i).X.aFrobTrace v = (A i).ι (z v)) :
    ((∃ i, (A i).X.Geometric) ↔ FamilySize z) ∧
    (FamilySize z → ∃ E : IntermediateField ℚ (AlgClosure ℚ),
      FiniteDimensional ℚ E ∧ Compatible E A) := by
  have c i := (th.comparison.criterion (A i)).trans (arithmetic_iff _ _ (first i))
  obtain ⟨k⟩ := ‹Nonempty I›
  refine ⟨⟨fun ⟨i,h⟩ => (c i).mp h, fun h => ⟨k,(c k).mpr h⟩⟩, ?_⟩
  intro h
  have m i : (A k).Agrees (A i) := by
    filter_upwards [first k,first i] with v hv hv' using ⟨_,hv,hv'⟩
  obtain ⟨E,he,s⟩ := th.comparison.main (A k) ((c k).mpr h)
  have p : ∀ i j, ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
      Pair (A i) (A j) f := by
    intro i j K _ _ f
    exact pair s (m i) (m j) f
  refine ⟨E,he, fun i => (c i).mpr h, p, ?_⟩
  intro i K _ _ f V x
  obtain ⟨a,b,c⟩ := s.label (m i) f x
  have u := th.enhancement V a b
  obtain ⟨r,hr⟩ : ∃ r : ℤ, V.Simple → V.arithWeight = r := by
    by_cases g : V.Simple
    · obtain ⟨r,h⟩ := u.integral g; exact ⟨r,fun _ => h⟩
    · exact ⟨0, fun s => (g s).elim⟩
  refine ⟨a,b,c,-r,fun S t {_} y e => ?_, ?_⟩
  · rw [← (s.labels_ht (m i) (m t) f x y e).2, hr S, Int.cast_neg]
  intro v
  -- Match V to a label U at the reference; take its model there.
  obtain ⟨U,hu,d⟩ := (p k i f).with_tate.back x
  obtain ⟨M,g,_⟩ := s.model_label (m k) f hu v
  refine ⟨M, ?_⟩
  have g' := (M.map_map _ _).trans g
  obtain ⟨op,purity⟩ := u.model _ _ _ ((p k i f).transfer hu x d g')
  refine ⟨op,?_,fun t {_} y e => (p k t f).transfer hu y (d.trans e) g'⟩
  intro S σ d j w hw
  simpa [hr S,d] using purity S σ j w hw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Family

namespace OAI.NumberTheory.Langlands.FRep

theorem Companions.schur [PeriodRings] [LocalWDData]
    (th : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.ExactLocalCompatibilityPlus)
    {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    {j : AlgClosure ℚ →+* QpBar p} {k : AlgClosure ℚ →+* QpBar q}
    (h : X.Companions j Y k) {n : ℕ} (s : _root_.Equiv.Perm (Fin n) → ℤ) :
    (X.schur s).Companions j (Y.schur s) k := by
  let a := TraceMember.mk p X j ⟨h.left.1,h.left.2,h.ss⟩
  let b := TraceMember.mk q Y k ⟨h.right.1,h.right.2,h.ss'⟩
  have e : a.Agrees b := by
    change X.SameTrace j Y k
    filter_upwards [degreeOne_le_cofinite h.roots] with v hv
    obtain ⟨r,x,y⟩ := hv
    unfold aFrobRoots at x y
    exact ⟨r.sum,by simp [aFrobTrace,map_multiset_sum,x],by simp [aFrobTrace,map_multiset_sum,y]⟩
  obtain ⟨_,_,H⟩ := th.comparison.main a h.left
  have m := H.match_classes H.self e (.id F)
  obtain ⟨x,y,g⟩ := m.with_tate.schur m.member s
  obtain ⟨u,i,_⟩ := H.label H.self _ x
  obtain ⟨v,k,_⟩ := H.label e _ y
  rw [← X.galRes_id, ← Y.galRes_id]
  exact ⟨u,v,i,k,m.with_tate.roots x y g⟩

end OAI.NumberTheory.Langlands.FRep
