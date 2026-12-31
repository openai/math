module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Anchor
public import OAI.NumberTheory.Langlands.Profile.Zoom
public import OAI.NumberTheory.Langlands.Profile.Pull
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Dropping a profile through a Lie quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open Function _root_.MeasureTheory Topology Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Lower profile if on this level (arbitrary otherwise). -/
def drop (q : LieQuotient K) (f : Profile K) : Profile q.G :=
  Classical.epsilon fun g ↦ g.pull q.proj = f

variable {q : LieQuotient K} {f g : Profile K}

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma proj_surj (q : LieQuotient K) : Surjective (TimeGroup.map q.proj) :=
  Prod.map_surjective.mpr ⟨surjective_id, q.proj_surjective⟩

omit [MeasurableSpace K] [BorelSpace K] in
lemma proj_open (q : LieQuotient K) : IsOpenMap (TimeGroup.map q.proj) :=
  (TimeGroup.map q.proj).toMonoidHom.isOpenMap_of_sigmaCompact (proj_surj _)
    (map_continuous (TimeGroup.map q.proj))

lemma pull_onLevel (a : Profile q.G) : OnLevel q (a.pull q.proj) :=
  fun _ _ ↦ congrArg a

lemma continuousAt_pull (a : Profile q.G) (x : TimeGroup K) :
    ContinuousAt (a.pull q.proj) x ↔ ContinuousAt a (TimeGroup.map q.proj x) := by
  simp only [ContinuousAt, ← (proj_open q).map_nhds_eq (map_continuous _).continuousAt,
    tendsto_map'_iff]
  rfl

lemma continuous_pull (a : Profile q.G) :
    Continuous (a.pull q.proj) ↔ Continuous a := by
  simp only [continuous_iff_continuousAt, continuousAt_pull, (proj_surj q).forall]

lemma jordan_pull (a : Profile q.G) :
    (a.pull q.proj).Jordan ↔ a.Jordan := by
  simp only [Profile.Jordan, continuousAt_pull]
  have h := TimeGroup.kappa_preserving _ q.proj_surjective
  rw [← h.map_eq, ae_map_iff h.measurable.aemeasurable (measurableSet_of_continuousAt _)]

lemma drop_eq {a : Profile q.G} (h : ∀ x, a (TimeGroup.map q.proj x) = f x) :
    drop q f = a := by
  have ha : a.pull q.proj = f := Profile.ext h
  have hd : (drop q f).pull q.proj = f :=
    Classical.epsilon_spec (show ∃ a : Profile q.G, a.pull q.proj = f from ⟨_, ha⟩)
  ext x
  obtain ⟨x, rfl⟩ := proj_surj q x
  exact congrArg (fun z : Profile K ↦ z x) (hd.trans ha.symm)

@[simp] lemma drop_pull (a : Profile q.G) : drop q (a.pull q.proj) = a :=
  drop_eq fun _ ↦ rfl

@[simp] lemma drop_zero (q : LieQuotient K) : drop q 0 = 0 :=
  drop_eq fun _ ↦ rfl

lemma onLevel_of_pull_drop (h : (drop q f).pull q.proj = f) : OnLevel q f := by
  rw [← h]
  exact pull_onLevel _

namespace OnLevel

omit [CompactSpace K] in
lemma dual (hf : OnLevel q f) : OnLevel q f.dual := by
  intro x y h
  rw [Profile.dual_apply, Profile.dual_apply,
    show TimeGroup.scale x = TimeGroup.scale y by exact (congrArg TimeGroup.scale h :)]
  rw [show f x⁻¹ = f y⁻¹ from hf (by simp [h])]

variable [SecondCountableTopology K] [T2Space K]


lemma pull_drop (hf : OnLevel q f) : (drop q f).pull q.proj = f := by
  let m := TimeGroup.map q.proj
  have cont : Continuous m := map_continuous _
  let s := surjInv (proj_surj q)
  let g := f ∘ s
  have app x : g (m x) = f x := hf (surjInv_eq _ _)
  have ms : Measurable g := by
    let := TopologicalSpace.metrizableSpaceMetric K
    rw [← cont.measurable.measurable_comp_iff_of_surjective (proj_surj q),
      show g ∘ m = f from funext app]
    exact f.measurable
  have supp : HasCompactSupport g := by
    refine .of_support_subset_isCompact (f.hasCompactSupport.image cont) ?_
    exact fun x hx ↦ ⟨s x, subset_tsupport f hx, surjInv_eq _ _⟩
  obtain ⟨C, hC⟩ := f.bdd
  let a : Profile q.G := ⟨g, ⟨ms, supp, C, fun _ ↦ hC _⟩, fun _ ↦ f.nonneg _⟩
  rw [drop_eq (a := a) app]
  exact Profile.ext app

lemma drop_apply (hf : OnLevel q f) (x : TimeGroup K) :
    drop q f (TimeGroup.map q.proj x) = f x :=
  congrArg (fun g : Profile K ↦ g x) hf.pull_drop

lemma mass_drop (hf : OnLevel q f) : (drop q f).mass = f.mass := by
  rw [← Profile.mass_pull _ _ q.proj_surjective, hf.pull_drop]

lemma moment_drop (hf : OnLevel q f) : (drop q f).moment = f.moment := by
  rw [← Profile.moment_pull _ _ q.proj_surjective, hf.pull_drop]

lemma continuous_drop (hf : OnLevel q f) : Continuous (drop q f) ↔ Continuous f := by
  rw [← continuous_pull, hf.pull_drop]

lemma jordan_drop (hf : OnLevel q f) : (drop q f).Jordan ↔ f.Jordan := by
  rw [← jordan_pull, hf.pull_drop]

lemma drop_le_drop (hf : OnLevel q f) (hg : OnLevel q g) :
    drop q f ≤ drop q g ↔ f ≤ g := by
  change (∀ x, drop q f x ≤ drop q g x) ↔ ∀ x, f x ≤ g x
  rw [(proj_surj q).forall]
  simp only [hf.drop_apply, hg.drop_apply]

lemma drop_add (hf : OnLevel q f) (hg : OnLevel q g) :
    drop q (f + g) = drop q f + drop q g :=
  drop_eq fun _ ↦ by simp [hf.drop_apply, hg.drop_apply]

lemma drop_sup (hf : OnLevel q f) (hg : OnLevel q g) :
    drop q (f ⊔ g) = drop q f ⊔ drop q g :=
  drop_eq fun _ ↦ by simp [hf.drop_apply, hg.drop_apply]

lemma drop_inf (hf : OnLevel q f) (hg : OnLevel q g) :
    drop q (f ⊓ g) = drop q f ⊓ drop q g :=
  drop_eq fun _ ↦ by simp [hf.drop_apply, hg.drop_apply]

lemma drop_smul (hf : OnLevel q f) (c : NNReal) :
    drop q (c • f) = c • drop q f :=
  drop_eq fun _ ↦ by simp [hf.drop_apply]

lemma drop_dual (hf : OnLevel q f) :
    drop q f.dual = (drop q f).dual :=
  drop_eq fun _ ↦ by rw [Profile.dual_apply, Profile.dual_apply, ← map_inv, hf.drop_apply]; rfl

lemma drop_right (hf : OnLevel q f) (x : TimeGroup K) :
    drop q (f.right x) = (drop q f).right (TimeGroup.map q.proj x) :=
  drop_eq fun _ ↦ by
    rw [Profile.right_apply, Profile.right_apply, ← map_inv, ← map_mul, hf.drop_apply]

lemma drop_larger {r : LieQuotient K} (hf : OnLevel q f) (h : q ≤ r) :
    drop r f = (drop q f).pull (LieQuotient.projOfLE h) := by
  apply drop_eq
  intro x
  rw [Profile.pull_apply, ← hf.drop_apply x]
  congr 1
  exact Prod.ext rfl (by simp)

end OnLevel
end OAI.NumberTheory.Langlands.BlochKato.TP
