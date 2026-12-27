module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBigLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBig.FaceBigCube

/-!
# From finite-block cohomology to global

* A global star system on axes `ι`.
* Study cohomology after picking out axes `κ` via embedding `κ ↪ ι`,
  taking star-system formal faces and the (possibly infinite) cube.
* Suppose that, for each finite subblock of these axes, we can see
  the stars there as part of a stable system (possibly smaller scope than
  our global system).
* Then for the given cohomological degree, one finite and sufficiently
  large such block suffices to compute that degree: the formal
  cohomology there is isomorphic to the global cohomology.
* In the application, mirror comparison names the subsystem
  for that block: the corresponding spark (upon realization).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.P3.Stars BSD.SharedCat
open HomologicalComplex

namespace BSD.P6.Gear

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

section
variable {ι κ G : Type} [Group G] {p q : Aster ι G → Prop} {t : Aster κ G → Prop}
  {b b' : Base ι G} {bκ : Base κ G}
  {C : Type*} [Category* C]
  {X : Subtype p ⥤ C} {Y : Subtype q ⥤ C}

lemma isIso_liftMap [HasZeroMorphisms C] {D : Finset ι ⥤ C} (F : FaceLimit X) (c : FaceCone X D)
    (I : Finset ι) (h : (c.here I).Represents) :
    IsIso ((F.liftMap c).app I) := by
  obtain ⟨g, hg⟩ := h.liftExists (F.toFaceCone.here I)
  change ∀ A (a : A.val.face = I), g ≫ c.proj A a.ge = F.proj A a.ge at hg
  refine ⟨g, h.hom_ext ?_, F.hom_ext ?_⟩
  · intro A a
    change _ ≫ c.proj A a.ge = _
    rw [Category.assoc, hg A a, F.liftMap_proj, Category.id_comp]
    rfl
  · intro A a
    rw [Category.assoc, F.liftMap_proj, hg A a, Category.id_comp]

variable [LinearOrder ι] [Abelian C]

public lemma comp_exists
    (hp : Domain b p) (sx : Subdivision X) (F : FaceLimit X)
    (hq : Domain b' q) (h : q ≤ p) (e : (restrict h).obj X ≅ Y) (F' : FaceLimit Y) :
    ∃ f : F.diagram ⟶ F'.diagram, ∀ (J : Finset ι), (J : Set ι) ⊆ b'.axes →
      IsIso ((faceCochain 0 J).map f) := by
  refine ⟨F'.liftMap ((F.toFaceCone.reduce h).map e.hom), fun J hj =>
    faceCochain.isIso_map _ _ _ (fun s => isIso_liftMap _ _ _ ?_)⟩
  exact ((F.toFaceCone.represents_reduce_iff hq hp h sx s.val
    (fun _ _ a => hj (s.property.1 a))).mpr (F.complete.here s.val)).transport e


/-- We have stability over a subsystem containing all axes of `J`. -/
@[expose] public def Sound (X : Subtype p ⥤ C) (J : Finset ι) : Prop :=
  ∃ (b' : Base ι G) (q : Aster ι G → Prop) (h : q ≤ p)
    (ℓ : ℝ) (bw : ι → ℝ),
    (J : Set ι) ⊆ b'.axes ∧ Stable ((restrict h).obj X) b' ℓ bw

public lemma Sound.of_iso
    (h : q ≤ p) (e : (restrict h).obj X ≅ Y)
    {ℓ : ℝ} {bw : ι → ℝ} (hy : Stable Y b' ℓ bw)
    {J : Finset ι} (hj : (J : Set ι) ⊆ b'.axes) :
    Sound X J :=
  ⟨_, _, h, _, _, hj, hy.transport e.symm⟩

variable [HasLimitsOfSize.{0,0} C]
variable [AB5StarOfSize.{0,0} C]

public lemma Sound.res
    (hp : Domain b p) (sx : Subdivision X) (F : FaceLimit X)
    {K J : Finset ι} (s : Sound X J) (kj : K ⊆ J)
    {n : ℤ} (hn : n < K.card) :
    QuasiIsoAt ((faceRes (C := C) 0 kj).app F.diagram) n := by
  obtain ⟨b', q, h, ℓ, bw, hj, hy⟩ := s
  let F' := FaceLimit.chosen hy.regular.domain hy.regular.subdiv
  obtain ⟨f, hf⟩ := comp_exists hp sx F hy.regular.domain h (.refl _) F'
  have := hf J hj
  have := hf K (fun _ i => hj (kj i))
  have := F'.isIso_faceRes_H hy 0 kj hj n (by omega)
  have : IsIso (homologyMap ((faceRes (C := C) 0 kj).app F.diagram) n ≫
      homologyMap ((faceCochain 0 K).map f) n) := by
    rw [← homologyMap_comp, ← NatTrans.naturality, homologyMap_comp]
    infer_instance
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact IsIso.of_isIso_comp_right _ (homologyMap ((faceCochain 0 K).map f) n)


variable [LinearOrder κ]

theorem quiet_iso
    (R : Renaming t p) (mono : StrictMono R.e)
    (hp : Domain b p) (sx : Subdivision X)
    (ht : Domain bκ t) (axes : bκ.axes = R.e ⁻¹' b.axes)
    (stable : ∀ J : Finset ι, (J : Set ι) ⊆ Set.range R.e → Sound X J)
    (hq : Domain b' q) (h : q ≤ p) (iso : (restrict h).obj X ≅ Y)
    (F' : FaceLimit Y)
    (J : Finset ι) (hj : (J : Set ι) ⊆ Set.range R.e) (hj' : (J : Set ι) ⊆ b'.axes)
    (n : ℤ) (hn : n < J.card) :
    ∃ F : FaceLimit (R.stars ⋙ X), Nonempty ((((cube κ).cochain F.diagram).homology n) ≅
      (((faceCochain 0 J).obj F'.diagram).homology n)) := by
  let E := FaceLimit.chosen hp sx
  let F := E.rename R ht hp axes sx
  refine ⟨F, ⟨?_⟩⟩
  have := FaceBig.toCube_isIso F.diagram F.empty
  refine (asIso (homologyMap (FaceBig.toCube F.diagram) n)).symm ≪≫ ?_
  let e : κ ↪o ι := ⟨R.e, mono.le_iff_le⟩
  refine (asIso (homologyMap (FaceBig.reindex e E.diagram) n)).symm ≪≫ ?_
  have := FaceBig.stabilize_fin E.diagram n J hj fun K hk h =>
    (stable K hk).res hp sx E h hn
  rw [quasiIsoAt_iff_isIso_homologyMap] at this
  refine @asIso _ _ _ _ _ this ≪≫ ?_
  choose f hf using comp_exists hp sx E hq h iso F'
  exact (homologyFunctor C _ n).mapIso
    (@asIso _ _ _ _ _ (hf J hj'))

end

open P4
namespace Reflect
@[expose] public noncomputable section

def sample (B : Basin) (i : ℕ) : Finset ℝ :=
  (Finset.range i).map B.axis

lemma sample_range (B : Basin) (i : ℕ) :
    (sample B i : Set ℝ) ⊆ Set.range B.axis :=
  fun _ h => let ⟨j, _, hj⟩ := Finset.mem_map.mp h; ⟨j,hj⟩

lemma sample_zone (B : Basin) (i : ℕ) : B.Zone (sample B i) :=
  ⟨(sample_range B i).trans B.range_axis_subset⟩

lemma sample_card (B : Basin) (i : ℕ) : (sample B i).card = i :=
  (Finset.card_map _).trans (Finset.card_range i)

abbrev reroute (B : Basin) : Renaming (Rope.base.Short (1/2)) (B.stars.Short (1/2)) :=
  B.route le_rfl

variable {C : Type*} [Category* C] [Abelian C]

lemma steady (e : Epoch) {s} (hs : e.Zone s)
    (H : PCat (e.base s Bgt.spark) ⥤ C) [H.Additive] :
    Stable (e.spark hs none 0 ⋙ H) (Epoch.space s) Epoch.horizon (fun _ => e.R.b) :=
  ((e.spark_fast12 hs _ _).abs12.map H).tests12.stable (.short _ Epoch.horizon_pos)

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
  {B : Basin} {Y : Subtype (B.stars.Short (1/2)) ⥤ C}
  (S : Finset Nat.Primes) (hs : Guarded S) (X : Entries S)

theorem via_zone
    (hy : Subdivision Y)
    (H : ∀ {s}, B.Zone s → PCat ((B.epoch S hs X).base s Bgt.spark) ⥤ C)
    (add : ∀ {s} (z : B.Zone s), (H z).Additive)
    (iso : ∀ {s} (z : B.Zone s), ((B.epoch S hs X).spark z none 0 ⋙ H z) ≅
      (restrict z.epoch_le).obj Y)
    {i : ℕ} {n : ℤ} (hn : n < i)
    {Z : Epoch.Short (sample B i) ⥤ C}
    (w : Z ≅ ((B.epoch S hs X).spark (sample_zone B i) none 0 ⋙ H (sample_zone B i)))
    (F' : FaceLimit Z) :
    ∃ F : FaceLimit ((reroute B).stars ⋙ Y), Nonempty ((((cube ℕ).cochain F.diagram).homology n) ≅
      (((faceCochain 0 (sample B i)).obj F'.diagram).homology n)) := by
  have hp := Domain.short B.stars (show 0 < (1/2 : ℝ) by norm_num)
  have di : n < (sample B i).card := by rwa [sample_card]
  refine quiet_iso (reroute B) B.mono hp hy (.short _ (by norm_num))
    B.axes_eq ?_ (.short _ Epoch.horizon_pos) _ (w ≪≫ iso _).symm F' _
    (sample_range B i) Set.Subset.rfl n di
  intro J hJ
  have z : B.Zone J := ⟨hJ.trans B.range_axis_subset⟩
  have := add z
  exact .of_iso _ (iso z).symm (steady _ z _) Set.Subset.rfl

end
end Reflect

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
