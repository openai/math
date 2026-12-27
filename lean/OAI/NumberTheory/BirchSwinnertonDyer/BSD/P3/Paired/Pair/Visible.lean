module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.QuasiIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits BSD.Depth BSD.P3.Vol

namespace BSD.P3.Paired.Pair

variable {I : Type*} [AddCommGroup I] [One I]
    {C : Type*} [Category* C] [Preadditive C] [CostCat C]

/-- A paired complex whose perturbation blocks have speed slack. -/
def Visible (X : Pair (EntCat C) I) (s : I → Speed) : Prop :=
  ∀ t i, SpeedSlack ((X.blocks - Blocks.basic X.R).get t i) (s i) (s (t.dst i))

namespace Visible

variable {X Y : Pair (EntCat C) I} {s s' : I → Speed}

lemma slack (h : Visible X s) (t : Tag) (i : I) :
    SpeedSlack ((X.blocks - Blocks.basic X.R).get t i) (s i) (s (t.dst i)) :=
  h t i

lemma pivot (h : Visible X s) (i : I) :
    SpeedSlack (X.blocks.p i - 𝟙 _) (s i) (s i) :=
  h .p i

lemma nonneg (h : Visible X s) (i : I) : (X.R i).seq.toShape.Nonneg :=
  (h.pivot i).source

lemma of_pos (h : ∀ i, (X.R i).seq.toShape.Nonneg)
    (h' : ∀ t i, ∃ a > 0, Delayed a ((X.blocks - Blocks.basic X.R).get t i))
    (s : Speed) : Visible X (fun _ => s) := by
  intro t i
  obtain ⟨_,ha,hf⟩ := h' t i
  exact hf.slack_same (h _) (h _) ha s

variable [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]

def blocks (h : Visible X s) : Blocks (fun i => stage (X.R i)) :=
  Blocks.of (fun t i => (h t i).operator) + Blocks.basic _

lemma blocks_sub_get (h : Visible X s) (t : Tag) (i : I) :
    (h.blocks - Blocks.basic _).get t i = (h t i).operator := by
  rw [blocks, add_sub_cancel_right, Blocks.of_apply]

lemma acts_blocks (h : Visible X s) (t : Tag) (i : I) :
    Acts (X.blocks.get t i) (s i) (s (t.dst i)) (h.blocks.get t i) := by
  let R (j : I) := stage (X.R j)
  have hb : Acts ((Blocks.basic X.R).get t i) (s i) (s (t.dst i))
      ((Blocks.basic R).get t i) := by
    cases t
    · exact .zero
    · exact .zero
    · exact .zero
    · exact .id
  have H := (h t i).acts.add hb
  rw [← Blocks.add_get, sub_add_cancel] at H
  rw [blocks, Blocks.add_get, Blocks.of_apply]
  exact H

lemma isDiff (h : Visible X s) : IsDiff h.blocks where
  aa i :=
    (((h.acts_blocks .a i).comp (h.acts_blocks .a (i+1))).add
      ((h.acts_blocks .b i).comp (h.acts_blocks .p (i+1+1)))).unique_of_eq .zero (X.isDiff.aa i)
  ab i :=
    (((h.acts_blocks .a i).comp (h.acts_blocks .b (i+1))).add
      ((h.acts_blocks .b i).comp (h.acts_blocks .c (i+1+1)))).unique_of_eq .zero (X.isDiff.ab i)
  pa i :=
    (((h.acts_blocks .p i).comp (h.acts_blocks .a i)).add
      ((h.acts_blocks .c i).comp (h.acts_blocks .p (i+1)))).unique_of_eq .zero (X.isDiff.pa i)
  pb i :=
    (((h.acts_blocks .p i).comp (h.acts_blocks .b i)).add
      ((h.acts_blocks .c i).comp (h.acts_blocks .c (i+1)))).unique_of_eq .zero (X.isDiff.pb i)

/-- Realization of the visible pair at the chosen speeds. -/
@[instance_reducible] def pair (h : Visible X s) : Pair (Entire C) I where
  R i := stage (X.R i)
  blocks := h.blocks
  isDiff := h.isDiff

@[simp] lemma pair_R (h : Visible X s) (i : I) :
    h.pair.R i = stage (X.R i) := rfl

lemma pair_blocks (h : Visible X s) : h.pair.blocks = h.blocks := rfl

lemma pair_sub_get (h : Visible X s) (t : Tag) (i : I) :
    (h.pair.blocks - Blocks.basic h.pair.R).get t i = (h t i).operator :=
  h.blocks_sub_get ..

lemma acts (h : Visible X s) (t : Tag) (i : I) :
    Acts (X.blocks.get t i) (s i) (s (t.dst i)) (h.pair.blocks.get t i) :=
  h.acts_blocks t i

lemma acts_p (h : Visible X s) (i : I) :
    Acts (X.blocks.p i) (s i) (s i) (h.pair.blocks.p i) :=
  h.acts .p i

/-- Map of realizations, given lane actions for a map of pairs. -/
def map (h : Visible X s) (k : Visible Y s') (f : X ⟶ Y)
    (g : ∀ i, stage (X.R i) ⟶ stage (Y.R i))
    (hg : ∀ i, Acts (f.f i) (s i) (s' i) (g i)) : h.pair ⟶ k.pair :=
  ⟨g, .of_get fun t i =>
    ((hg i).comp (k.acts t i)).unique_of_eq ((h.acts t i).comp (hg _)) (f.comm.get t i)⟩

@[simp] lemma map_f (h : Visible X s) (k : Visible Y s') (f : X ⟶ Y)
    (g : ∀ i, stage (X.R i) ⟶ stage (Y.R i))
    (hg : ∀ i, Acts (f.f i) (s i) (s' i) (g i)) (i : I) :
    (h.map k f g hg).f i = g i := rfl

/-- The comparison between visible speeds. -/
def step (h : Visible X s) (k : Visible X s') (e : s ≤ s') : h.pair ⟶ k.pair :=
  h.map k (𝟙 _) (fun i => raise _ (e i)) fun i => acts_raise _ (e i)

@[simp] lemma step_f (h : Visible X s) (k : Visible X s') (e : s ≤ s') (i : I) :
    (h.step k e).f i = raise (X.R i) (e i) := rfl

variable {D : Type*} [Category* D] [HasColimitsOfShape Speed D]

section
variable [Preadditive D] (F : Entire C ⥤ D) [F.Additive]

/-- Comparison into the union realization. -/
def ι (h : Visible X s) : h.pair.map F ⟶ X.map (growth F) :=
  ⟨fun i => growthι F (X.R i) (s i), .of_get fun t i => by
    rw [map_blocks, map_blocks, Blocks.map_get, Blocks.map_get]
    exact (h.acts t i).naturality F⟩

@[simp] lemma ι_f (h : Visible X s) (i : I) :
    (h.ι F).f i = growthι F (X.R i) (s i) := rfl

@[reassoc] lemma ι_naturality (h : Visible X s) (k : Visible Y s') (f : X ⟶ Y)
    (g : h.pair ⟶ k.pair) (hg : ∀ i, Acts (f.f i) (s i) (s' i) (g.f i)) :
    h.ι F ≫ mapHom (growth F) f = mapHom F g ≫ k.ι F :=
  hom_ext fun i => (hg i).naturality F

@[reassoc (attr := simp)] lemma step_ι (h : Visible X s) (k : Visible X s') (e : s ≤ s') :
    mapHom F (h.step k e) ≫ k.ι F = h.ι F :=
  hom_ext fun i => growthι_raise F (X.R i) (e i)

@[reassoc] lemma ι_growthMap {F G : Entire C ⥤ D} [F.Additive] [G.Additive]
    (h : Visible X s) (η : F ⟶ G) :
    h.ι F ≫ (mapNatTrans I (growthMap η)).app X =
      (mapNatTrans I η).app h.pair ≫ h.ι G :=
  hom_ext fun i => growthι_map η (X.R i) (s i)

lemma pivotSquare [HasColimitsOfShape ℕ D] [HasExactColimitsOfShape ℕ D]
    (h : Visible X s) (i : I) :
    BicartesianSq ((h.pair.map F).blocks.p i) ((h.ι F).f i) ((h.ι F).f i)
      ((X.map (growth F)).blocks.p i) :=
  (h.acts_p i).pivotSquare F (h.pivot i)

end

variable [Abelian D] (F : Entire C ⥤ D) [F.Additive]
    [HasColimitsOfShape ℕ D] [HasExactColimitsOfShape ℕ D]

/-- Comparison from visible speeds to the growth realization. -/
theorem quasiIso (h : Visible X s) :
    QuasiIso ((complexFunctor D I).map (h.ι F)) :=
  quasiIso_complexFunctor (h.ι F)
    (fun i => isIso_kernel_map_of_isPullback (h.pivotSquare F i).flip.toIsPullback)
    (fun i => isIso_cokernel_map_of_isPushout (h.pivotSquare F i).flip.toIsPushout)

/-- Comparison for a map of visible realizations. -/
lemma quasiIso_iff (h : Visible X s) (k : Visible Y s') (f : X ⟶ Y)
    (g : h.pair ⟶ k.pair) (hg : ∀ i, Acts (f.f i) (s i) (s' i) (g.f i)) :
    QuasiIso ((complexFunctor D I).map (mapHom F g)) ↔
      QuasiIso ((complexFunctor D I).map (mapHom (growth F) f)) := by
  have := h.quasiIso F
  have := k.quasiIso F
  rw [← quasiIso_iff_comp_right _ ((complexFunctor D I).map (k.ι F)),
    ← Functor.map_comp, ← h.ι_naturality F k f g hg, Functor.map_comp, quasiIso_iff_comp_left]

lemma quasiIso_step (h : Visible X s) (k : Visible X s') (e : s ≤ s') :
    QuasiIso ((complexFunctor D I).map (mapHom F (h.step k e))) := by
  have := k.quasiIso F
  rw [← quasiIso_iff_comp_right _ ((complexFunctor D I).map (k.ι F)),
    ← Functor.map_comp, step_ι]
  exact h.quasiIso F

open _root_.HomologicalComplex HomologicalComplex

/-- Comparison on cohomology. -/
def homologyIso (h : Visible X s) (i : I) :
    (h.pair.map F).complex.homology i ≅ (X.map (growth F)).complex.homology i := by
  have := h.quasiIso F
  exact asIso (homologyMap ((complexFunctor D I).map (h.ι F)) i)

lemma homologyIso_hom (h : Visible X s) (i : I) :
    (h.homologyIso F i).hom = homologyMap ((complexFunctor D I).map (h.ι F)) i := rfl

lemma exactAt_iff (h : Visible X s) (i : I) :
    (h.pair.map F).complex.ExactAt i ↔ (X.map (growth F)).complex.ExactAt i := by
  rw [exactAt_iff_isZero_homology, exactAt_iff_isZero_homology]
  exact (h.homologyIso F i).isZero_iff

lemma acyclic_iff (h : Visible X s) :
    (h.pair.map F).complex.Acyclic ↔ (X.map (growth F)).complex.Acyclic :=
  forall_congr' (h.exactAt_iff F)

end Visible

end BSD.P3.Paired.Pair

end OAI.NumberTheory.BirchSwinnertonDyer
