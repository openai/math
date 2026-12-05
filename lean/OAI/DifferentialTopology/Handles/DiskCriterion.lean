module

public import OAI.DifferentialTopology.Handles.FramedPairs
public import OAI.DifferentialTopology.Homotopies

namespace OAI

@[expose] public section
/-! A disk extension criterion. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def HasDiskExtension (f : unitEuclideanSphere n → X) :=
  ∃ g : unitEuclideanDisk n → X, Continuous g ∧ g ∘ sphereToDisk = f

def SphereExtensionProperty (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ∀ f : unitEuclideanSphere n → X, Continuous f → HasDiskExtension f

variable {f g : unitEuclideanSphere n → X}

def TwoConnected (X : Type) [TopologicalSpace X] :=
  SphereExtensionProperty X 1 ∧ SphereExtensionProperty X 2 ∧ SphereExtensionProperty X 3

lemma HasDiskExtension.join (w : HasDiskExtension f) {t : X → Y} (c : Continuous t) :
    HasDiskExtension (t ∘ f) := by
  obtain ⟨v, d, rfl⟩ := w
  exact ⟨_, c.comp d, rfl⟩

lemma HasDiskExtension.const (x : X) :
    HasDiskExtension (fun _ : unitEuclideanSphere n => x) :=
  ⟨_, continuous_const, rfl⟩

lemma HasDiskExtension.edges
    (e : HomotopicOn f g univ univ)
    (w : HasDiskExtension g) : HasDiskExtension f := by
  obtain ⟨b, v⟩ := e
  obtain ⟨h, i, rfl⟩ := w
  obtain ⟨l, j, k, _⟩ := (radialCollar_compactPushout (euclidean n)).paste
    (v.continuousOn.comp_continuous (f := (fun p : unitEuclideanSphere n × timeParameter => (p.2.val, p.1)))
      (by fun_prop) (fun x => ⟨x.2.prop, trivial⟩))
    i (fun _ => v.final trivial)
  exact ⟨l, j, funext fun x => by rw [comp_apply,← radialCollar_top, k]; exact v.initial trivial⟩

lemma homotopicOn_of_unitInterval {f g : X → Y} {a : timeParameter × X → Y}
    (c : Continuous a)
    (t : ∀ x, a (0, x) = f x)
    (u : ∀ x, a (1, x) = g x) :
    HomotopicOn f g univ univ :=
  let v z := a (Set.projIcc 0 1 zero_le_one z.1, z.2)
  ⟨v, (show Continuous v from c.comp (by fun_prop)).continuousOn,
    mapsTo_univ _ _, fun x _ => by simp [v]; exact t x,
    fun x _ => by simp [v]; exact u x, by simp⟩

lemma HasDiskExtension.trivialTransport (w : HasDiskExtension f) :
    ∃ x, HomotopicOn f (fun _ => x) univ univ := by
  obtain ⟨a, c, rfl⟩ := w
  let t : timeParameter × unitEuclideanSphere n → unitEuclideanDisk n := fun p =>
    ⟨(1-p.1.val) • p.2.val, mem_closedBall_zero_iff.mpr <|
      le_trans (norm_fromPolar (q := (_, 1-p.1.val)) (sub_nonneg.mpr p.1.prop.2)).le
        (sub_le_self _ p.1.prop.1)⟩
  refine ⟨a 0, homotopicOn_of_unitInterval (c.comp (show Continuous t from by unfold t; fun_prop))
    (fun x => congr_arg a (Subtype.ext (by simp [t]))) (fun x => ?_)⟩
  exact congr_arg a (Subtype.ext (by simp [t]))

abbrev positivePole : unitEuclideanSphere 1 := (splitLastAxis 0).pole
abbrev negativePole : unitEuclideanSphere 1 := (splitLastAxis 0).reflect.pole
lemma mem_two_poles (x : unitEuclideanSphere 1) : x = positivePole ∨ x = negativePole := by
  by_cases v : x = negativePole
  · exact .inr v
  exact .inl <| Eq.trans ((splitLastAxis 0).stereographic_projection v).symm
    (by rw [show (splitLastAxis 0).projection x = 0 from Subsingleton.elim _ _, OrthogonalSplit.zero_stereographic])

lemma poles_ne : positivePole ≠ negativePole := by simpa [positivePole, negativePole] using (splitLastAxis 0).stereographic_ne (0 : euclidean 0)

instance : Finite (unitEuclideanSphere 1) :=
  .of_surjective (fun b : Bool => if b then positivePole else negativePole) (fun x => by
    rcases mem_two_poles x with rfl|rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)

lemma joined_of_homotopicOn {f g : X → Y} (e : HomotopicOn f g univ univ) (x : X) :
    Joined (f x) (g x) := by
  obtain ⟨a, b⟩ := e
  exact ⟨⟨⟨_, b.continuousOn.comp_continuous (f := fun t : timeParameter => (t.val, x))
    (by fun_prop) (fun t => ⟨t.prop, trivial⟩)⟩, b.initial trivial, b.final trivial⟩⟩

lemma SphereExtensionProperty.joined (w : SphereExtensionProperty X 1) (x y : X) : Joined x y := by
  classical
  let f := fun v => if v = positivePole then x else y
  obtain ⟨z, c⟩ := (w f continuous_of_discreteTopology).trivialTransport
  simpa [f, Ne.symm poles_ne] using (joined_of_homotopicOn c positivePole).trans (joined_of_homotopicOn c negativePole).symm

lemma SphereExtensionProperty.isPathConnected [Nonempty X] (w : SphereExtensionProperty X 1) :
    IsPathConnected (univ : Set X) :=
  ⟨Classical.choice ‹Nonempty X›, trivial, fun y _ => joinedIn_univ.mpr (w.joined _ y)⟩

lemma SphereExtensionProperty.pull {Z : Type} [TopologicalSpace Z] {i : X → Z} {j : Z → X}
    (w : SphereExtensionProperty Z n) (v : Continuous i) (c : Continuous j)
    (q : HomotopicOn id (j ∘ i) univ univ) : SphereExtensionProperty X n := fun f u =>
  HasDiskExtension.edges (q.front u.continuousOn (mapsTo_univ f _))
    ((w _ (v.comp u)).join c)

lemma SphereExtensionProperty.of_retraction {Z : Type} [TopologicalSpace Z] {i : X → Z} {j : Z → X}
    (w : SphereExtensionProperty Z n) (v : Continuous i) (c : Continuous j)
    (q : LeftInverse j i) : SphereExtensionProperty X n :=
  w.pull v c (by rw [q.comp_eq_id]; exact HomotopicOn.refl continuousOn_id (mapsTo_univ _ _))

lemma SphereExtensionProperty.of_homeomorph (w : SphereExtensionProperty X n) (e : X ≃ₜ Y) :
    SphereExtensionProperty Y n :=
  w.of_retraction e.symm.continuous e.continuous e.apply_symm_apply

lemma SphereExtensionProperty.maps_homotopic
    (b : SphereExtensionProperty X n) (v : SphereExtensionProperty X 1)
    (k : Continuous f) (l : Continuous g) :
    HomotopicOn f g univ univ := by
  obtain ⟨x, c⟩ := (b _ k).trivialTransport
  obtain ⟨y, d⟩ := (b _ l).trivialTransport
  obtain ⟨p⟩ := v.joined x y
  exact c.trans ((homotopicOn_of_unitInterval (p.continuous.comp continuous_fst)
    (fun _ => p.source) (fun _ => p.target)).trans d.swap)
end DifferentialTopology.Handles

end

end

end OAI
