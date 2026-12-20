module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.OpenAtlas
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Probe
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
## Opens of a Weil restriction

Given opens of the base and upstairs, obtain an open condition on
the functor, using universal closedness of the projection.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res

universe u
variable {X Y Z T T' U : Scheme.{u}} {f : Y ⟶ X} {p : Z ⟶ Y}

namespace Probe

def bad (x : Probe f p T) (W : Z.Opens) : Set T :=
  pullback.fst x.t f '' (x.hom ⁻¹' ((W : Set Z)ᶜ))

lemma bad_pull_eq (x : Probe f p T) (k : T' ⟶ T)
    {g : U ⟶ T'} {u : U ⟶ Y}
    (sq : IsPullback g u (k ≫ x.t) f) (W : Z.Opens) :
    g '' (((x.pull k).ev g u sq.w) ⁻¹' ((W : Set Z)ᶜ)) = k ⁻¹' (x.bad W) := by
  have e : (g ≫ k) ≫ x.t = u ≫ f := (Category.assoc ..).trans sq.w
  have s : IsPullback g (pullback.lift _ _ e) k (pullback.fst x.t f) :=
    IsPullback.of_bot (by rwa [pullback.lift_snd]) (pullback.lift_fst _ _ e).symm
      (.of_hasPullback _ _)
  have eval := x.pull_ev k g u (show g ≫ (x.pull k).t = u ≫ f from sq.w)
  exact (congrArg (fun a : U ⟶ Z => g '' (a ⁻¹' ((W : Set Z)ᶜ))) eval).trans
    (Scheme.image_preimage_eq_of_isPullback s.flip (x.hom ⁻¹' ((W : Set Z)ᶜ)))

lemma bad_pull (x : Probe f p T) (k : T' ⟶ T) (W : Z.Opens) :
    (x.pull k).bad W = k ⁻¹' (x.bad W) := by
  rw [← x.bad_pull_eq k (.of_hasPullback (x.pull k).t _), ev_fst]
  rfl


lemma bad_eq (x : Probe f p T) {g : U ⟶ T} {u : U ⟶ Y}
    (sq : IsPullback g u x.t f) (W : Z.Opens) :
    x.bad W = g '' ((x.ev g u sq.w) ⁻¹' ((W : Set Z)ᶜ)) := by
  have pullbackSquare : IsPullback g u ((𝟙 T) ≫ x.t) f := by rwa [Category.id_comp]
  have eval := Probe.congr_ev x.pull_id (e := show g ≫ (x.pull (𝟙 T)).t = u ≫ f
    from pullbackSquare.w)
  exact (x.bad_pull_eq (𝟙 T) pullbackSquare W).symm.trans
    (congrArg (fun a : U ⟶ Z => g '' (a ⁻¹' ((W : Set Z)ᶜ))) eval)

end Probe

variable [IsFinite f]

def window (f : Y ⟶ X) [IsFinite f] (p : Z ⟶ Y)
    (V : X.Opens) (W : Z.Opens) : OpenAtlas.Window (functor f p) where
  locus {T} (x : Probe f p T) := x.t ⁻¹ᵁ V ⊓
    ⟨(x.bad W)ᶜ, ((pullback.fst x.t f).isClosedMap _
      (W.isOpen.isClosed_compl.preimage x.hom.continuous)).isOpen_compl⟩
  natural {T T'} k (x : Probe f p T) := by
    ext t
    change (((x.pull k).t t ∈ V) ∧ t ∉ (x.pull k).bad W) ↔ _
    rw [Probe.bad_pull]
    rfl

lemma mem_window (x : Probe f p T) (V : X.Opens) (W : Z.Opens) (t : T) :
    t ∈ (window f p V W).locus x ↔ x.t t ∈ V ∧ t ∉ x.bad W := Iff.rfl

lemma window_full_iff (x : Probe f p T) {g : U ⟶ T} {u : U ⟶ Y}
    (sq : IsPullback g u x.t f) (V : X.Opens) (W : Z.Opens) :
    (window f p V W).locus x = ⊤ ↔
      Set.range x.t ⊆ V ∧ Set.range (x.ev g u sq.w) ⊆ W := by
  rw [eq_top_iff]
  change (∀ t : T, True → t ∈ (window f p V W).locus x) ↔ _
  simp [mem_window, x.bad_eq sq, Set.range_subset_iff, forall_and]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res
