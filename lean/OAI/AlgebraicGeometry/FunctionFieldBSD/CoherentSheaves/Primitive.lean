module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.OCoh
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CxFiber
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Finiteness

/-!
# Base change for global functions from closed fibers
-/

public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence Function

namespace AlgebraicGeometry.Scheme.Hom
variable {X Y Z : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]


private lemma crit (f : X ⟶ Sp R) :
    Bijective f.spSections ↔ Bijective (f.opull.H 0) := by
  have b : Bijective (Scheme.Hom.spSections (𝟙 (Sp R))) := by
    rw [spSections_bijective_iff]; simp; exact bijective_id
  rw [show (⇑f.spSections) = f.map𝒪.sections ∘ (Scheme.Hom.spSections (𝟙 (Sp R))) from
      funext fun x => DFunLike.congr_fun
        ((congrArg Scheme.Hom.spSections (Category.comp_id f)).symm.trans (comp_spSections ..)) x,
    Bijective.of_comp_iff _ b,
    ← Bijective.of_comp_iff' X.𝒪.self.hZero.bijective,
    show X.𝒪.self.hZero ∘ f.map𝒪.sections =
      f.opull.H 0 ∘ (Sp R).𝒪.self.hZero from funext (fun x => (f.pullO_hZero x).symm),
    Bijective.of_comp_iff _ (Sp R).𝒪.self.hZero.bijective]

private lemma crit' (f : X ⟶ Sp R) :
    Bijective f.spSections ↔
      ∀ i ∈ ({-1, 0} : Set ℤ), Subsingleton ((Cx.cone f.opull).H i) := by
  rw [crit]
  let les := Cx.cone.les f.opull
  refine ⟨fun h i hi => ?_, fun h =>
    ⟨Cx.inj_of_exact_zero (les.left (show (-1:ℤ)+1=0 by rfl)) (h _ (by simp)),
      Cx.surj_of_exact_zero (les.mid 0) (h _ (by simp))⟩⟩
  apply Cx.zero_of_exact_surj_inj (les.mid i) (les.right rfl) (les.left rfl)
  · simp at hi; rcases hi with rfl|rfl
    · have : Subsingleton (X.org.H (-1)) := AbSh.H_neg _ (by decide)
      exact fun x => ⟨0, this.elim ..⟩
    · exact h.2
  · simp at hi; rcases hi with rfl|rfl
    · exact h.1
    · exact fun _ _ _ => ((Sp R).𝒪.vb_self.fp.qc.acyclic 1 (by decide)).elim ..

variable {f : X ⟶ Sp R} {p : Y ⟶ X} {g : Y ⟶ Sp S} {σ : R →+* S}

private abbrev coneScalar (f : X ⟶ Sp R) : (Cx.cone f.opull).Scalar R :=
  letI := osc f
  letI := osc (𝟙 (Sp R))
  letI : Fact (f.opull.Linear R) := ⟨opull_linear (Category.comp_id f)⟩
  inferInstance

variable [IsNoetherianRing R] [IsProper f] [Flat f]

private lemma rbc_cone (sq : IsPullback p g f (Sp.map σ)) :
    letI := coneScalar f
    letI := coneScalar g
    ∃ β : Cx.cone f.opull ⟶ₖ Cx.cone g.opull, β.RBC σ := by
  have := f.noetherian_dom
  let := osc f
  let := osc (𝟙 (Sp R))
  let := osc g
  let := osc (𝟙 (Sp S))
  have : Fact (f.opull.Linear R) := ⟨opull_linear (Category.comp_id f)⟩
  have : Fact (g.opull.Linear S) := ⟨opull_linear (Category.comp_id g)⟩
  have e : g.opull.comp (opull (Sp.map σ)) = p.opull.comp f.opull := by
    rw [← opull_comp, ← opull_comp, sq.w]
  exact ⟨_, Cx.cone.rbc_map e
    ((map𝒪 (Sp.map σ)).isBC_toMod.rbc (IsPullback.of_vert_isIso (by simp))
      (Sp R).𝒪.vb_self.fp.qc ((Sp R).𝒪.vb_self.flatOver _))
    (p.map𝒪.isBC_toMod.rbc sq X.𝒪.vb_self.fp.qc (X.𝒪.vb_self.flatOver _))⟩

/-- For proper flat families, bijectivity of pullback of functions after
base change to fields above closed points implies universal bijectivity. -/
lemma bijective_spSections_bc
    (h : ∀ (k : Type) [Field k] (τ : R →+* k), (RingHom.ker τ).IsMaximal →
      Bijective (Scheme.Hom.spSections (pullback.snd f (Sp.map τ))))
    (sq : IsPullback p g f (Sp.map σ)) : Bijective g.spSections := by
  rw [crit']
  intro i hi
  let := coneScalar f
  have fin : Cx.IsHFinite R (Cx.cone f.opull) :=
    letI := osc f
    letI := osc (𝟙 (Sp R))
    letI : Fact (f.opull.Linear R) := ⟨opull_linear (Category.comp_id f)⟩
    Cx.cone.linear_les.right_isHFinite (OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper (𝟙 _) (Sp R).𝒪.vb_self.fp)
      (OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper f X.𝒪.vb_self.fp)
  have fd : Cx.FiberDim R (Cx.cone f.opull) i 0 := by
    intro k _ τ ht
    let := coneScalar (pullback.snd f (Sp.map τ))
    obtain ⟨_,b⟩ := rbc_cone (IsPullback.of_hasPullback f (Sp.map τ))
    have := (crit' _).mp (h k τ (ht rfl)) i hi
    exact ⟨_, _, _, b, Module.finrank_eq_zero_of_subsingleton _ _⟩
  let := coneScalar g
  obtain ⟨_,b⟩ := rbc_cone sq
  have := fd.vanish fin
  exact ((fd.baseChange fin (.inr rfl)).2.1 b).subsingleton_target

end AlgebraicGeometry.Scheme.Hom
