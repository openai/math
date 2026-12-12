import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.Geometry.ExoticSphere.SlotActions.PerfectHullActions
import OAI.Geometry.ExoticSphere.SlotActions.PhaseReflection
import OAI.Geometry.ExoticSphere.VertexCharge.LaurentCriterion
import OAI.Geometry.ExoticSphere.VertexCharge.SlotBasis
import OAI.Geometry.ExoticSphere.VertexCharge.VacuumPhase

/-!
Phase orbits and Laurent generation identify the localized marked and unmarked vertex actions.
-/

/-! ## Laurent test on generators suffices -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge.Laurent
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Function

section Five

variable {X Y Z X' Y' Z' : Cochain} {G : Type}

private theorem exactSum {u : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y}
    {v : Morita.Cohomology Y →ₗ[ℂ] Morita.Cohomology Z} {d}
    (uv : Morita.GradedExact d u v) (b : G →₀ Morita.Cohomology Y) :
    Finsupp.mapRange.linearMap v b = 0 ↔ ∃ a, Finsupp.mapRange.linearMap u a = b := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · choose x hx using fun i => uv.lift (y := b i)
      (show v (b i) = 0 from DFunLike.congr_fun h i)
    refine ⟨Finsupp.onFinset b.support (fun i => if i ∈ b.support then x i else 0)
      (by intro i; split <;> simp [*]),?_⟩
    ext i
    change u (if i ∈ b.support then x i else 0) = b i
    split
    · apply hx
    · next h => rw [map_zero, Finsupp.notMem_support_iff.mp h]
  · rintro ⟨a, rfl⟩; ext; apply uv.comp

private theorem five
    (u : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y)
      (v : Morita.Cohomology Y →ₗ[ℂ] Morita.Cohomology Z)
      (w : Morita.Cohomology Z →ₗ[ℂ] Morita.Cohomology X)
    (u' : Morita.Cohomology X' →ₗ[ℂ] Morita.Cohomology Y')
      (v' : Morita.Cohomology Y' →ₗ[ℂ] Morita.Cohomology Z')
      (w' : Morita.Cohomology Z' →ₗ[ℂ] Morita.Cohomology X')
    {r s t} (h : Morita.GradedExactTriangle r s t u v w) (h' :
        Morita.GradedExactTriangle r s t u' v' w')
    (p : (G →₀ Morita.Cohomology X) →ₗ[ℂ] Morita.Cohomology X')
      (q : (G →₀ Morita.Cohomology Y) →ₗ[ℂ] Morita.Cohomology Y')
    (l : (G →₀ Morita.Cohomology Z) →ₗ[ℂ] Morita.Cohomology Z')
    (nu : ∀ a, q (Finsupp.mapRange.linearMap u a) = u' (p a))
    (nv : ∀ a, l (Finsupp.mapRange.linearMap v a) = v' (q a))
    (nw : ∀ a, p (Finsupp.mapRange.linearMap w a) = w' (l a))
    (hp : Bijective p) (hq : Bijective q) : Bijective l := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    obtain ⟨b, rfl⟩ := (exactSum h.gh c).mp (hp.injective (by rw [nw, hc, map_zero, map_zero]))
    rw [nv] at hc
    obtain ⟨a', ha⟩ := h'.fg.lift hc
    obtain ⟨a, rfl⟩ := hp.surjective a'
    rw [← nu] at ha
    obtain rfl := hq.injective ha
    exact (exactSum h.fg _).mpr ⟨a, rfl⟩
  · intro c'
    obtain ⟨a, ha⟩ := hp.surjective (w' c')
    obtain ⟨c, rfl⟩ := (exactSum h.hf a).mp
      (hq.injective (by rw [nu, ha, h'.hf.comp, map_zero]))
    obtain ⟨b', hb⟩ := h'.gh.lift (y := c' - l c) (by rw [map_sub, ← nw, ha, sub_self])
    obtain ⟨b, rfl⟩ := hq.surjective b'
    exact ⟨Finsupp.mapRange.linearMap v b + c, by rw [map_add, nv, hb, sub_add_cancel]⟩

end Five

variable {I : Type} {S T : Morita.BundledCategory} {F : S ⥤ₕ T} (w : Laurent I F)
variable {x y z : S}

lemma expand_post (a : S.cohomology y z) (b : (I → ℤ) →₀ S.cohomology x y) :
    w.expand (Finsupp.mapRange.linearMap (S.underlying.mul a) b) =
      F.mapCohomology a ⋄ w.expand b := by
  induction b using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | single => rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      single, single, term_post]

lemma expand_pre (a : S.cohomology x y) (b : (I → ℤ) →₀ S.cohomology y z) :
    w.expand (Finsupp.mapRange.linearMap (S.underlying.mul.flip a) b) =
      w.expand b ⋄ F.mapCohomology a := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | single => rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      single, single, LinearMap.flip_apply, term_pre]

variable {w}

/-- Retract in totals suffices (in particular any shift). -/
lemma bijectiveExpansion_out {i : S.cohomology y z} {p : S.cohomology z y}
    (e : p ⋄ i = S.underlying.one y)
    (h : w.BijectiveExpansion x z) : w.BijectiveExpansion x y := by
  constructor
  · intro a b eq
    have k := h.1 <| (w.expand_post i a).trans <|
      (congrArg (F.mapCohomology i ⋄ ·) eq).trans (w.expand_post i b).symm
    ext j
    have l : i ⋄ a j = i ⋄ b j := DFunLike.congr_fun k j
    rw [← Morita.id_cohomComp (a j), ← e, Morita.cohomComp_assoc, l, ← Morita.cohomComp_assoc, e,
        Morita.id_cohomComp]
  · intro a
    obtain ⟨b, hb⟩ := h.2 (F.mapCohomology i ⋄ a)
    exact ⟨_, (w.expand_post p b).trans (by
      rw [hb, ← Morita.cohomComp_assoc, ← F.h_mul, e, F.h_one, Morita.id_cohomComp])⟩

lemma bijectiveExpansion_in {i : S.cohomology x y} {p : S.cohomology y x}
    (e : p ⋄ i = S.underlying.one x)
    (h : w.BijectiveExpansion y z) : w.BijectiveExpansion x z := by
  constructor
  · intro a b eq
    have k := h.1 <| (w.expand_pre p a).trans <|
      (congrArg (· ⋄ F.mapCohomology p) eq).trans (w.expand_pre p b).symm
    ext j
    have l : a j ⋄ p = b j ⋄ p := DFunLike.congr_fun k j
    rw [← Morita.cohomComp_id (a j), ← e, ← Morita.cohomComp_assoc, l, Morita.cohomComp_assoc, e,
        Morita.cohomComp_id]
  · intro a
    obtain ⟨b, hb⟩ := h.2 (a ⋄ F.mapCohomology p)
    exact ⟨_, (w.expand_pre i b).trans (by
      rw [hb, Morita.cohomComp_assoc, ← F.h_mul, e, F.h_one, Morita.cohomComp_id])⟩

variable {P : S → Prop}

lemma thick_out (t : S.Thick P y) (b : ∀ y, P y → w.BijectiveExpansion x y) :
    w.BijectiveExpansion x y := by
  induction t with
  | of e => exact b _ e
  | shift c _ ih => exact bijectiveExpansion_out c.cancel.1 ih
  | retract r _ ih => exact bijectiveExpansion_out r.id ih
  | zero h =>
    have k := F.zero h
    unfold one at h k
    constructor
    · intro a b _
      ext j
      rw [← Morita.id_cohomComp (a j), ← Morita.id_cohomComp (b j), h]; simp
    · intro a
      exact ⟨0, by rw [map_zero, ← Morita.id_cohomComp a, k]; simp⟩
  | cone t _ _ ih jh =>
    obtain ⟨a, b, c, k⟩ := t.perfectTriangle
    exact five _ _ _ _ _ _
      (k.post x) ((F.exact k).post _)
      w.expand w.expand w.expand
      (w.expand_post a) (w.expand_post b) (w.expand_post c) ih jh

lemma thick_in (t : S.Thick P x) (b : ∀ x, P x → w.BijectiveExpansion x y) :
    w.BijectiveExpansion x y := by
  induction t with
  | of e => exact b _ e
  | shift c _ ih => exact bijectiveExpansion_in c.cancel.1 ih
  | retract r _ ih => exact bijectiveExpansion_in r.id ih
  | zero h =>
    have k := F.zero h
    unfold one at h k
    constructor
    · intro a b _
      ext j
      rw [← Morita.cohomComp_id (a j), ← Morita.cohomComp_id (b j), h]; simp
    · intro a
      exact ⟨0, by rw [map_zero, ← Morita.cohomComp_id a, k]; simp⟩
  | cone t _ _ ih jh =>
    obtain ⟨a, b, c, k⟩ := t.perfectTriangle
    exact five
      (S.underlying.mul.flip a) (S.underlying.mul.flip c) (S.underlying.mul.flip b)
      (T.underlying.mul.flip (F.mapCohomology a)) (T.underlying.mul.flip (F.mapCohomology c)) (T.underlying.mul.flip (F.mapCohomology b))
      (k.pre y) ((F.exact k).pre (F.obj y))
      w.expand w.expand w.expand
      (w.expand_pre a) (w.expand_pre c) (w.expand_pre b) jh ih

lemma full {J : Type*} {g : J → S} (done : S.IsComplete) (gen : S.Generates g)
    (test : ∀ a b, w.BijectiveExpansion (g a) (g b)) : w.Full := by
  intro x y
  refine thick_in (gen.thick done x) ?_
  rintro _ ⟨a, rfl⟩
  refine thick_out (gen.thick done y) ?_
  rintro _ ⟨b, rfl⟩
  exact test ..

end VertexCharge.Laurent

end

end OAI.Geometry.ExoticSphere

/-! ## Test on complete lifted targets -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace VertexCharge
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Function
open Skein.EnhancedSewing

variable {R : PhasedCategories} {K : Type}

abbrev MarkedCategory (R : PhasedCategories) (s : PhasedSite .lifted) := (R.C s).bundled

abbrev UnmarkedCategory (R : PhasedCategories) (s : PhasedSite .lifted) := (R.C s.forget).bundled

structure LocalizedComparison (d : PhaseErasure R) (s : PhasedSite .lifted)
    (D : Set (Morita.PolynomialRing K)) (I : Type) where
  a : Morita.PolynomialLocalization (R.C s) D
  b : Morita.PolynomialLocalization (R.C s.forget) D
  forgetfulMap : Morita.QuasiFunctor a.target b.target PhasedTangle.forget
  commutes {x y} (f : (R.C s).cohomHom x y) :
    forgetfulMap.mapCohomology (Localization.localizationMap a f) = Localization.localizationMap b ((d.forgetPhase s).mapCohomology f)
  compatibility (p x) : (d.forgetPhase s).mapCohomology (a.eval x p).val = (b.eval x.forget p).val
  generator : I → (UnmarkedCategory R s).Center
  w : Laurent I (⟨_, forgetfulMap⟩ : a.target.bundled ⥤ₕ b.target.bundled)
  axis (i x) : (w.monomial (Laurent.axis i)).cls x = Localization.localizationMap b ((generator i).cls x)

section Advance

variable {s : PhasedSite .lifted} {x : s.site.obj}

abbrev erased (s : PhasedSite .lifted) (x : s.site.obj) : PhasedTangle s.forget :=
  (PhaseData.trivial (s := s) x).toTangle

abbrev phaseLift (x : PhasedTangle s) : PhaseData (s := s) x.tangle :=
  ⟨x.phase, x.compatiblePhase, x.collar, x.compactSupport⟩

/-- A given raw endomorphism reads between two chosen lifts. -/
def Lifts (d : PhaseErasure R) (u v : PhaseData (s := s) x)
    (z : (UnmarkedCategory R s).cohomology (erased s x) (erased s x)) : Prop :=
  ∃ f : (R.C s).cohomHom u.toTangle v.toTangle, (d.forgetPhase s).mapCohomology f = z

lemma Lifts.one (d : PhaseErasure R) (u : PhaseData (s := s) x) :
    Lifts d u u ((UnmarkedCategory R s).one (erased s x)) :=
  ⟨_, (d.forgetPhase s).mapCohomology_one _⟩

end Advance

variable {I : Type} {s : PhasedSite .lifted}

structure PhaseOrbit (d : PhaseErasure R) (z : I → (UnmarkedCategory R s).Center) where
  x : s.site.obj
  representative : (I → ℤ) → PhaseData (s := s) x
  orbit (u : PhaseData (s := s) x) : ∃! v, PhaseEquivalentOn Set.univ u.phase (representative v).phase
  step (i v) : Lifts d (representative v) (representative (Laurent.axis i + v)) ((z i).cls _)

variable {d : PhaseErasure R} {D : Set (Morita.PolynomialRing K)}

namespace LocalizedComparison
variable (H : LocalizedComparison d s D I)

lemma post (p x) :
    H.forgetfulMap.mapCohomology (H.a.localizedEval x p).val =
      (H.b.localizedEval x.forget p).val := by
  exact (H.commutes (H.a.eval x p).val).trans (congrArg (Localization.localizationMap _)
      (H.compatibility p x))

abbrev forgetfulHomMap (d : PhaseErasure R) (x : PhasedTangle s) {y : s.site.obj}
    (u : PhaseData (s := s) y) :
    (R.C s).cohomHom x u.toTangle →ₗ[ℂ] (R.C s.forget).cohomHom x.forget (erased s y) :=
  (d.forgetPhase s).mapCohomology.toLinearMap

abbrev directSumMap (x : PhasedTangle s) {y : s.site.obj} (u : PhaseData (s := s) y) :
    H.a.target.cohomHom x u.toTangle →ₗ[ℂ] H.b.target.cohomHom x.forget (erased s y) :=
  H.forgetfulMap.mapCohomology.toLinearMap

def HasOrbitDecomposition (d : PhaseErasure R) (s : PhasedSite .lifted) :=
  ∀ (x y : PhasedTangle s) (I : Type) (v : I → PhaseData (s := s) y.tangle),
    (∀ u : PhaseData (s := s) y.tangle, ∃! i, PhaseEquivalentOn Set.univ u.phase (v i).phase) →
    DirectSumDecomposition (fun i => forgetfulHomMap d x (v i))

lemma hasOrbitDecomposition {P : TangleCategories} {L : PhaseLift P} {d : PhaseErasure L.phased}
    (tr : d.Traces L) (vent : NoCompactInteriorComponent s.piece) : HasOrbitDecomposition d s := by
  classical
  intro x y I v k
  exact (directSumDecomposition_directSum (L.phaseDecomposition s vent x y I v k)).of_post
    ((L.drop s.forget).mapCohomology (i := x.forget) (i' := erased s y.tangle)).toLinearMap
    (L.bare s.forget x.forget (erased s y.tangle)).injective (fun _ a => tr s a)

lemma directSumMap_directSumDecomposition (gaps : HasOrbitDecomposition d s) (x y : PhasedTangle s)
    {J : Type}
    (v : J → PhaseData (s := s) y.tangle)
    (k : ∀ u : PhaseData (s := s) y.tangle, ∃! i, PhaseEquivalentOn Set.univ u.phase (v i).phase) :
    DirectSumDecomposition (fun i => H.directSumMap x (v i)) := by
  refine (gaps x y J v k).localize H.a H.b
    (fun _ _ => H.commutes _) ?_ ?_
  · intro p i a
    have h := (d.forgetPhase s).mapCohomology_mul (H.a.eval (v i).toTangle p).val a
    rw [H.compatibility] at h; exact h.symm
  · intro p i a
    have h := H.forgetfulMap.mapCohomology_mul (H.a.localizedEval (v i).toTangle p).val a
    rw [H.post] at h; exact h.symm

lemma test [Finite I] (gaps : HasOrbitDecomposition d s) (x : PhasedTangle s)
    (t : PhaseOrbit d H.generator) :
    H.w.BijectiveExpansion x (t.representative 0).toTangle := by
  have stave :=
    H.directSumMap_directSumDecomposition gaps x (t.representative 0).toTangle t.representative
      t.orbit
  refine H.w.rotate stave (stave.inj 0) rfl ?_
  intro i v a
  obtain ⟨f, ef⟩ := t.step i v
  have eq :
      H.forgetfulMap.mapCohomology (Localization.localizationMap H.a f) =
        (H.w.monomial (Laurent.axis i)).cls (erased s t.x) :=
    (H.commutes f).trans ((congrArg (Localization.localizationMap _) ef).trans (H.axis _ _).symm)
  have h := H.forgetfulMap.mapCohomology_mul (Localization.localizationMap H.a f) a
  rw [eq] at h
  exact ⟨_, h⟩

lemma full [Finite I] (gaps : HasOrbitDecomposition d s)
    (prep : ∀ y, ∃ t : PhaseOrbit d H.generator, (MarkedCategory R s).Isomorphic y
        (t.representative 0).toTangle) :
    H.w.Full := by
  intro x y
  obtain ⟨t, k⟩ := prep y
  exact Laurent.bijectiveExpansion_out (k.some.map H.a.map).inverse_laws.2 (H.test gaps x t)

end LocalizedComparison
end VertexCharge

end

end OAI.Geometry.ExoticSphere

/-! Place the lifted shift series of each chosen slot in turn. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Function
open Skein.EnhancedSewing OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {R : PhasedCategories} {d : PhaseErasure R} {s t : PhasedSite .lifted}
  {P : TangleCategories}

abbrev phaseGroup (s : PhasedSite .lifted) := Hc s.piece.inside.X 1

abbrev Endomorphism (R : PhasedCategories) (u : PhasedTangle t) :=
  Morita.DegreeZeroEnd (R.C t.forget) u.forget

structure PhaseLift (d : PhaseErasure R) (u : PhasedTangle t) (a : Endomorphism R u)
    (g : phaseGroup t) where
  representative : ℤ → PhaseData (s := t) u.tangle
  zero : (representative 0).toTangle = u
  phaseShift (n) : PhaseShift (representative 0).toTangle (representative n).toTangle (n • g)
  step (n) : Lifts d (representative n) (representative (n+1)) a.cls

abbrev tensorAction (R : PhasedCategories) {h : PhaseMode} {s t : PhasedSite h}
    (p : BinaryOp s t s) :
    Bifunctor (R.C s).bundled (R.C t).bundled (R.C s).bundled :=
  ⟨_, R.binaryOp p⟩

abbrev tensorLift (p : BinaryOp s t s) {x : s.site.obj} {y : t.site.obj}
    (c : PhaseData (s := s) x) (b : PhaseData (s := t) y) :
    PhaseData (s := s) (p.underlying.obj x y) :=
  p.phaseData c.toTangle b.toTangle

lemma Lifts.tensor {L : Skein.EnhancedSewing.PhaseLift P} {d : PhaseErasure L.phased}
    (tr : d.Traces L)
    {x : s.site.obj} {y : t.site.obj}
    {c c' : PhaseData (s := s) x} {b b' : PhaseData (s := t) y}
    {a} (hc : Lifts d c c' a) {r} (hb : Lifts d b b' r)
    (p : BinaryOp s t s) :
    Lifts d (tensorLift p c b) (tensorLift p c' b')
      ((tensorAction L.phased p.forget).mapCohomology₂ (x := erased s x) (x' := erased s x)
        (y:=erased t y) (y':=erased t y) a r) := by
  obtain ⟨f, e⟩ := hc
  obtain ⟨g, k⟩ := hb
  refine ⟨_, (tr.erase_binaryOp p f g).trans ?_⟩
  rw [e, k]

structure InducesShift (p : BinaryOp s t s) (u : PhasedTangle t) (a : Endomorphism R u)
    (z : (UnmarkedCategory R s).Center) : Prop where
  zero (x) : (MarkedCategory R s).Isomorphic x (p.obj x u)
  later (c : (UnmarkedCategory R s).Center) (x) :
    (tensorAction R p.forget).mapCohomology₂ (c.cls x) ((UnmarkedCategory R t).one u.forget) = c.cls _
  read (x) : (tensorAction R p.forget).mapCohomology₂ ((UnmarkedCategory R s).one x) a.cls = z.cls _

lemma InducesShift.unit
    (p : BinaryOp s t s) (q : BinaryOp s.forget t.forget s.forget) (u : PhasedTangle t)
    (e : p.forget = q)
    (lit : CohomologyNatIso ((tensorAction R p).left u) (MarkedCategory R s).identity)
    (bare : CohomologyNatIso ((tensorAction R q).left u.forget) (UnmarkedCategory R s).identity)
    (a : Endomorphism R u) :
    InducesShift p u a ((tensorAction R q).injectR bare a) := by
  subst q
  refine ⟨fun x => (lit.isomorphic x).symm, ?_, ?_⟩
  · intro c x
    have h := bare.conjugateMaps (c.cls x)
    rw [identity_h, QuasiFunctor.left_h] at h
    exact h.eq
  · intro x
    have h := (tensorAction R p.forget).injectR_square bare a x
    rw [QuasiFunctor.right_h] at h
    exact ((tensorAction R p.forget).injectR bare a).contra _ h

variable {I : Type}

lemma coaches [Fintype I] {L : Skein.EnhancedSewing.PhaseLift P} {d : PhaseErasure L.phased}
    (tr : d.Traces L)
    {u : PhasedTangle t} {a : Endomorphism L.phased u} {g : phaseGroup t}
    (tick : VertexCharge.PhaseLift d u a g)
    (p : I → BinaryOp s t s) (z : I → (UnmarkedCategory L.phased s).Center)
    (start : ∀ i, InducesShift (p i) u a (z i))
    (left : ∀ i b, push (p i).leftEmbedding.embedding 1 b = b)
    (right : Bijective (fun v : I → ℤ => ∑ i, v i • push (p i).rightEmbedding.embedding 1 g))
    (x : PhasedTangle s) :
    ∃ trn : PhaseOrbit d z, (MarkedCategory L.phased s).Isomorphic x
      (trn.representative 0).toTangle := by
  classical
  suffices h : ∀ l : Finset I, ∃ y, ∃ car : (I → ℤ) → PhaseData (s := s) y,
      (MarkedCategory L.phased s).Isomorphic x (car 0).toTangle ∧
      (∀ v, PhaseShift (car 0).toTangle (car v).toTangle (∑ i ∈ l, (v i) • push (p i).rightEmbedding.embedding 1 g)) ∧
      (∀ i ∈ l, ∀ v, Lifts d (car v) (car (Laurent.axis i + v)) ((z i).cls _)) ∧
      (∀ i ∉ l, ∀ v, car (Laurent.axis i + v) = car v) by
    obtain ⟨y, car, k, h, b, -⟩ := h Finset.univ
    exact ⟨⟨y, car, PhaseShift.fundamental right h, fun i => b i (Finset.mem_univ _)⟩, k⟩
  intro l
  induction l using Finset.induction_on with
  | empty =>
    exact ⟨_, fun _ => phaseLift x, Isomorphic.refl (MarkedCategory L.phased s) x,
      fun _ => by simpa using PhaseShift.refl x, by simp, fun _ _ _ => rfl⟩
  | insert i l fresh ih =>
    obtain ⟨y, car, k, h, b, n⟩ := ih
    have off (j) (ne : j ≠ i) (v : I → ℤ) : (Laurent.axis j + v) i = v i := by
      rw [Pi.add_apply, Laurent.axis_def, Pi.single_eq_of_ne ne.symm, zero_add]
    refine ⟨(p i).underlying.obj y u.tangle,
      fun v => tensorLift (p i) (car v) (tick.representative (v i)), ?_, ?_, ?_, ?_⟩
    · change (MarkedCategory L.phased s).Isomorphic x ((p i).obj _ (tick.representative 0).toTangle)
      rw [tick.zero]; exact k.trans ((start i).zero _)
    · intro v
      have r := (h v).pair (tick.phaseShift (v i)) (p i)
      rw [left, map_zsmul, add_comm] at r
      rw [Finset.sum_insert fresh]
      exact r
    · intro j hj v
      dsimp only
      rcases Finset.mem_insert.mp hj with hj|m
      · subst j
        rw [n i fresh, Pi.add_apply, Laurent.axis_def, Pi.single_eq_same, add_comm 1]
        have r := Lifts.tensor tr (Lifts.one d (car v)) (tick.step (v i)) (p i)
        rw [(start i).read] at r
        exact r
      · rw [off j (by rintro rfl; contradiction)]
        have r := Lifts.tensor tr (b j m v) (Lifts.one d (tick.representative (v i))) (p i)
        rw [(start i).later] at r
        exact r
    · intro j hj v
      dsimp only
      rw [Finset.mem_insert, not_or] at hj
      rw [n j hj.2, off j hj.1]

end VertexCharge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace VertexCharge
open Skein.EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.Topology.HermitianLine.Hc Function
open OAI.Algebra.BigradedComplex

variable {K : Type} {D : Set (CategoryTheory.BigradedDG.Morita.PolynomialRing K)}
variable {P : TangleCategories} {L : Skein.EnhancedSewing.PhaseLift P} {d : PhaseErasure L.phased}
variable {s t : PhasedSite .lifted} {u : PhasedTangle t} {z : Endomorphism L.phased u}
  {g : phaseGroup t}

/-- Placement bases, units and compatibilities. -/
structure VertexComparison (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) (I : Type)
    [Fintype I] (tr : d.Traces L)
    (tick : VertexCharge.PhaseLift d u z g) (s : PhasedSite .lifted)
      (D : Set (CategoryTheory.BigradedDG.Morita.PolynomialRing K)) where
  a : CategoryTheory.BigradedDG.Morita.PolynomialLocalization (L.phased.C s) D
  b : CategoryTheory.BigradedDG.Morita.PolynomialLocalization (L.phased.C s.forget) D
  forgetfulMap : CategoryTheory.BigradedDG.Morita.QuasiFunctor a.target b.target PhasedTangle.forget
  commutes {x y} (f : (L.phased.C s).cohomHom x y) :
    forgetfulMap.mapCohomology (Localization.localizationMap a f) = Localization.localizationMap b ((d.forgetPhase s).mapCohomology f)
  compatibility (p x) : (d.forgetPhase s).mapCohomology (a.eval x p).val = (b.eval x.forget p).val

  vent : NoCompactInteriorComponent s.piece
  p : I → BinaryOp s t s
  generator : I → (UnmarkedCategory L.phased s).Center
  start (i) : InducesShift (p i) u z (generator i)
  left (i x) : push (p i).leftEmbedding.embedding 1 x = x
  right : Bijective (fun v : I → ℤ => ∑ i, v i • push (p i).rightEmbedding.embedding 1 g)

  liftedMonomial : I → b.target.bundled.Center
  monomial : I → (b.perfectHull H).category.Center
  liftedMonomial_isUnit (i) : IsUnit (liftedMonomial i)
  monomial_isUnit (i) : IsUnit (monomial i)
  liftedMonomial_eq (i x) : Localization.localizationMap b ((generator i).cls x) = (liftedMonomial i).cls x
  monomial_eq (i x) : (b.perfectHull H).inclusionFunctor.mapCohomology ((liftedMonomial i).cls x) = (monomial i).cls _

namespace VertexComparison
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {I : Type} [Fintype I]
  {tr : d.Traces L} {tick : VertexCharge.PhaseLift d u z g}
variable (w : VertexComparison H I tr tick s D)

abbrev forgetful : w.a.target.bundled ⥤ₕ w.b.target.bundled := ⟨_, w.forgetfulMap⟩

abbrev extendedForgetful := w.forgetful.extendToHull H

def localizedComparison : LocalizedComparison d s D I where
  a := w.a
  b := w.b
  forgetfulMap := w.forgetfulMap
  commutes := w.commutes
  compatibility := w.compatibility
  generator := w.generator
  w := Laurent.generate w.forgetful (fun i => (w.liftedMonomial_isUnit i).unit)
  axis i x := by rw [Laurent.generate_axis]; exact (w.liftedMonomial_eq i x).symm

lemma full : w.localizedComparison.w.Full :=
  w.localizedComparison.full (LocalizedComparison.hasOrbitDecomposition tr w.vent)
    (coaches tr tick w.p w.generator w.start w.left w.right)

def laurentAction : Laurent I w.extendedForgetful :=
  Laurent.generate _ (fun i => (w.monomial_isUnit i).unit)

lemma laurentAction_full : w.laurentAction.Full := by
  have f :
      w.localizedComparison.w.PreservesMonomials w.laurentAction
        (w.b.perfectHull H).inclusionFunctor := by
    apply Laurent.preservesMonomials
    intro i x
    simp only [localizedComparison, laurentAction, Laurent.generate_axis]
    exact w.monomial_eq i x
  exact Laurent.full (w.a.perfectHull H).perfect (w.a.perfectHull H).generates fun x y =>
    f.bijectiveExpansion (w.forgetful.extendToHullPut H) (w.a.perfectHull H).fullyFaithful (w.b.perfectHull H).fullyFaithful (w.full x y)

def forgetful_return : w.forgetful.HomRetraction := w.full.retraction

def extendedForgetful_return : w.extendedForgetful.HomRetraction := w.laurentAction_full.retraction

end VertexComparison
end VertexCharge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace VertexCharge
open Decomposition Skein.EnhancedSewing Charge.Collar SlotActions OAI.Algebra.BigradedComplex
  Incidence

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.toQuasiFunctor
  CategoryTheory.BigradedDG.Morita.IndexedCategory.identity

variable {r : HeightSplitting} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {M : AnnularWords.Models} {P : SeamDecomposition r}
variable {m : PlacementData M P} {b : CylinderOps}

def ShortCollars (m : PlacementData M P) :=
  ∀ {i} (d : IncidentSlots i), SeamModel.SupportedInCollar d (m.split d).l

section

variable {A : TangleCategories} {L : Skein.EnhancedSewing.PhaseLift A} {d : PhaseErasure L.phased}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd M L.phased) ()}

structure VertexComparisons (s : PhasedActions H b pin m (rawForgetPhase M P d)) where
  tr : d.Traces L
  z : s.bare.raw.gradedTensor.UnitEnd
  isUnit : IsUnit (s.bare.actionLocalization.rinsed z)
  phaseLift : VertexCharge.PhaseLift d (M.empty .lifted) z markedPointPhaseClass

namespace VertexComparisons
variable {s : PhasedActions H b pin m (rawForgetPhase M P d)} (c : VertexComparisons s)

private lemma gilt : IsUnit (s.bare.actionLocalization.localizedUnitEnd c.z) :=
  c.isUnit.map (s.bare.actionLocalization.includeHull.slots.mapEnd _)

private lemma agree :
    s.bare.actionLocalization.localized.gradedTensor.MapsUnitEnd
      s.bare.actionLocalization.localizedHull.gradedTensor
      s.bare.actionLocalization.includeHull.slots
      (s.bare.actionLocalization.rinsed c.z) (s.bare.actionLocalization.localizedUnitEnd c.z) :=
  CategoryTheory.BigradedDG.Morita.IsConjugate.refl _

def slot :
    VertexComparison H Unit c.tr c.phaseLift (M.emptyBoundary (h := .lifted))
      NonzeroPolynomials where
  a := s.lit.actionLocalization.slot
  b := s.bare.actionLocalization.slot
  forgetfulMap := s.localizationMap.slots
  commutes := s.localizationMap.localized_h
  compatibility p x := by
    erw [s.lit.actionLocalization.slot_pre, s.bare.actionLocalization.slot_pre]
    exact congrArg CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.cls
      (s.localizationMap.rawPreservesMark.slot p x)

  vent := SlotBasis.vent M
  p _ := AnnularWords.stackingOperation b M.torus .lifted
  generator _ := s.bare.raw.gradedTensor.rightActionOfUnitEnd c.z
  start _ := InducesShift.unit _ _ _ (SlotBasis.forget_pair b M.torus)
    s.lit.raw.unitR s.bare.raw.unitR c.z
  left _ x := SlotBasis.left M b x
  right := SlotBasis.basis M b

  liftedMonomial _ := s.bare.actionLocalization.localized.gradedTensor.rightActionOfUnitEnd (s.bare.actionLocalization.rinsed c.z)
  monomial _ := s.bare.actionLocalization.localizedHull.gradedTensor.rightActionOfUnitEnd (s.bare.actionLocalization.localizedUnitEnd c.z)
  liftedMonomial_isUnit _ := c.isUnit.map _
  monomial_isUnit _ := c.gilt.map _
  liftedMonomial_eq _ x := congrArg CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.cls
    (s.bare.actionLocalization.localizePreservesMark.carry.rightActionOfUnitEnd (s.bare.actionLocalization.rinsed_match c.z) x)
  monomial_eq _ x := congrArg CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.cls (s.bare.actionLocalization.includeHullPreservesMark.carry.rightActionOfUnitEnd c.agree x)

def vertex {i} (T : SeamModel P i) (h : ShortCollars m) :
    VertexComparison H T.FreeBoundary c.tr c.phaseLift (nil .lifted (negativePortPiece P i))
      (seamDenominators i) where
  a := s.lit.actionLocalization.vertex i
  b := s.bare.actionLocalization.vertex i
  forgetfulMap := s.localizationMap.vertices i
  commutes := s.localizationMap.localized_hV i
  compatibility p x := by
    erw [s.lit.actionLocalization.vertex_pre, s.bare.actionLocalization.vertex_pre]
    exact congrArg CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.cls
      (s.localizationMap.rawPreservesMark.vertex i p x)

  vent := T.vent
  p j := m.lay L.phased .lifted j.val
  generator j := (s.bare.raw.action j.val).centralAction c.z
  start j := InducesShift.unit _ _ _ (SeamModel.forget_lay m L.phased j.val)
    (s.lit.raw.legUnit j.val) (s.bare.raw.legUnit j.val) c.z
  left j x := T.left_phaseClass m L.phased j.val (h j.val) x
  right := T.basis m L.phased

  liftedMonomial j := (s.bare.actionLocalization.localized.action j.val).centralAction (s.bare.actionLocalization.rinsed c.z)
  monomial j := (s.bare.actionLocalization.localizedHull.action j.val).centralAction (s.bare.actionLocalization.localizedUnitEnd c.z)
  liftedMonomial_isUnit _ := c.isUnit.map _
  monomial_isUnit _ := c.gilt.map _
  liftedMonomial_eq j x := congrArg CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.cls
    ((s.bare.actionLocalization.localizePreservesMark.mate j.val).centralAction (s.bare.actionLocalization.rinsed_match c.z) x)
  monomial_eq j x := congrArg CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.cls ((s.bare.actionLocalization.includeHullPreservesMark.mate j.val).centralAction c.agree x)

def returns (T : ∀ i, SeamModel P i) (h : ShortCollars m) : s.GradedRetractions where
  localized := c.slot.forgetful_return
  localizedV i := (c.vertex (T i) h).forgetful_return
  slot := c.slot.extendedForgetful_return
  vertex i := (c.vertex (T i) h).extendedForgetful_return

end VertexComparisons
end

open Skein Skein.TangleCategory
variable {K : BallOperations} {q : FilmComposition K} {pp : Placements K}
variable {B : DiskCategories q pp} {S : DiskExtension B} {L : EnhancedSewing.PhaseLift S.categories}
variable {d : PhaseErasure L.phased} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd M L.phased) ()}

def vacuumPhaseLift (tr : d.Traces L) (u : GeometricRepresentation S L)
    (z : Endomorphism L.phased (M.empty .lifted))
    (eq : u.eval_phasedFilm.eval (AnnularWords.bareSheet M K true) = z.cls) :
    VertexCharge.PhaseLift d (M.empty .lifted) z markedPointPhaseClass where
  representative n := phaseLift (AnnularWords.twistedVacuum M n)
  zero := AnnularWords.twistedVacuum_zero M
  phaseShift n := by
    change PhaseShift (AnnularWords.twistedVacuum M 0) (AnnularWords.twistedVacuum M n) _
    have e : n • markedPointPhaseClass = torusBandPhaseClass.symm n := by
      rw [markedPointPhaseClass, ← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
    rw [AnnularWords.twistedVacuum_zero, e]
    exact vacuum_phaseShift M n
  step n := by
    refine ⟨u.eval_phasedFilm.eval (AnnularWords.raiseTwist M K n), ?_⟩
    apply Eq.trans _ eq
    apply (L.bare (M.emptyBoundary (h := .bare)) _ _).injective
    exact ((tr _ _).trans (u.erase (AnnularWords.raiseTwist M K n))).trans
      (u.erase (AnnularWords.bareSheet M K true)).symm

def returns (s : PhasedActions H b pin m (rawForgetPhase M P d)) (tr : d.Traces L)
    (u : GeometricRepresentation S L) (T : ∀ i, SeamModel P i) (h : ShortCollars m)
    (z : s.bare.raw.gradedTensor.UnitEnd)
    (eq : u.eval_phasedFilm.eval (AnnularWords.bareSheet M K true) = z.cls)
    (good : IsUnit (s.bare.actionLocalization.rinsed z)) :
    s.GradedRetractions :=
  VertexComparisons.returns ⟨tr, z, good, vacuumPhaseLift tr u z eq⟩ T h

end VertexCharge

end

end OAI.Geometry.ExoticSphere
