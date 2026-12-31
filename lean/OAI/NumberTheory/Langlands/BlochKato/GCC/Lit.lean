module
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

public import OAI.NumberTheory.Langlands.BlochKato.GCC.PESpire
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Supply
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Window.Forms
import OAI.NumberTheory.Langlands.BlochKato.GCC.RenderPlay

/-! # Applying group alignment -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open FRep Function TopologicalSpace
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

open scoped RoomTopology
open Window LAG GlobalLanglandsGroup GalCompact
attribute [local instance] withCircle

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}

variable (ι) in
def Focus : Prop :=
  ∀ (G L : Type) [Group G] [TopologicalSpace G] [GalCompact G] [SecondCountableTopology G]
    [Group L] [TopologicalSpace L] [GalCompact L] [SecondCountableTopology L]
    [ComponentArtin G] [ComponentArtin L]
    (D : Wall ι G), D.toDisplay.Framed .weighted →
    ∀ r, Paired (spire G) (spire L) r → Aligned (spire G) (spire L) r

variable [HasLoc K]

variable (K) in
structure Lit (D : Wall ι G) where
  framed : D.toDisplay.Framed .weighted
  c : Cover (K × Circle) G
  curve {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) {X} : Eligible X →
    ((D.label.row e X).comp ((c.map e).toMonoidHom.comp (fieldIn K e))).Iso (curveType K ι e X)
  weight (z : Circle) {X} : Eligible X → ∀ w, X.HasWeight ι w →
    (D.label.atQ X).ρ (c.π (1,z)) = ((z : ℂ) ^ (-w)) • 1
  dark (k : K) : (D.label.atQ (.tateLine ℚ p 1)).ρ (c.π (k,1)) = 1
  neg : ∃ k, c.π (k,-1) = 1


omit [PeriodRings] [HasLoc K] in
lemma component_circle [ComponentArtin K] : ComponentArtin (K × Circle) := by
  refine ⟨le_antisymm ?_ (component_le_ker _)⟩
  rintro ⟨k,z⟩ h
  have hk : k ∈ Subgroup.connectedComponentOfOne K := by
    rw [← ComponentArtin.ker_eq]
    exact h
  change (k,z) ∈ connectedComponent (1,1)
  have c : IsPreconnected (connectedComponent (1 : K) ×ˢ (Set.univ : Set Circle)) :=
    isPreconnected_connectedComponent.prod isPreconnected_univ
  exact c.subset_connectedComponent ⟨mem_connectedComponent,Set.mem_univ _⟩ ⟨hk,Set.mem_univ _⟩

omit [PeriodRings] in
lemma scalar_of_iso {M : Type} [Group M] {X Y : FRep ℂ M} (i : X.Iso Y)
    {g} {z : ℂ} (h : Y.ρ g = z • 1) : X.ρ g = z • 1 := by
  obtain ⟨f,hf⟩ := i.embeds
  apply LinearMap.ext; intro x
  apply hf
  rw [f.comm,h,LinearMap.smul_apply,LinearMap.smul_apply,map_smul]; rfl


variable [GeoAPI] [IndGeomAPI] [CompactAPI] [SecondCountableTopology G]
variable [ComponentArtin K] [SecondCountableTopology K]

lemma lights (f : Focus ι) (s : Supply K ι)
    {D : Wall ι G} (d : D.toDisplay.Framed .weighted) :
    Nonempty (Lit K D) := by
  obtain ⟨A,a,p,q,r,k,u⟩ := s
  obtain ⟨L,_,_,_,_,B,c,b,l⟩ := a.printed
  have : ComponentArtin (K × Circle) := component_circle
  have : ComponentArtin L := c.component
  have m := D.play d
  have : ComponentArtin G := paired_component m b
  obtain ⟨e,h⟩ := aligned_cover m b (f _ _ D d _ (paired m b))
  let j : Cover (K × Circle) G :=
    ⟨e.π.comp c.π,fun x => (e.gal _).trans (c.gal x),e.surj.comp c.surj⟩
  have iso {F : Type} [Field F] [NumberField F] (v : ClosureHom ℚ F) {X} (x : Eligible X) :
      ((D.label.row v X).comp (j.map v).toMonoidHom).Iso (A.row v X) := by
    rw [← l _ x]
    exact (h v x).comp (c.map v).toMonoidHom

  have top {X} (x : Eligible X) :
      ((D.label.atQ X).comp j.π.toMonoidHom).Iso (A.atQ X) :=
    (iso (.id ℚ) x).comp (show K × Circle →* KF (K × Circle) (.id ℚ) from
      (MonoidHom.id _).codRestrict _ (fun _ =>
        (mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩))
  refine ⟨⟨d,j,?_,?_,?_,k,?_⟩⟩
  · intro _ _ _ v X x
    exact ((iso v x).comp (fieldIn K v)).trans (p v X x)
  · intro z X x w hw
    exact scalar_of_iso (top x) (q X x w hw z)
  · intro y
    exact trivial_on (top (eligible_tate 1)).embeds (r y)
  · exact m.inj _ fun X x => trivial_on (top x).embeds (u X x)
