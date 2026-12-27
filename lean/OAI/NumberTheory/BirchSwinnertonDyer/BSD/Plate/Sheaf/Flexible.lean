module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull

/-!
# Flabby and soft sheaves

`Flexible P A`: sections over sets satisfying `P` extend globally. Special cases:
`Flabby` (`P := IsOpen`), `Soft` (`P := IsClosed`). Equivalently these are degreewise
conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}
  {P : Set X → Prop} {Q : Set Y → Prop} {U V : Set X}

def Flexible (P : Set X → Prop) (A : Sheaf X) : Prop :=
  ∀ ⦃U⦄, P U → Function.Surjective (A.res U)

def FlexibleAt (P : Set X → Prop) (A : Sheaf X) (i : ℤ) : Prop :=
  ∀ ⦃U⦄, P U → ∀ t, (A.ΓOn U).Deg i t → ∃ s, A.Γ.Deg i s ∧ A.res U s = t

abbrev Flabby (A : Sheaf X) := Flexible IsOpen A

abbrev Soft (A : Sheaf X) := Flexible IsClosed A

theorem Flexible.res (h : Flexible P A) (p : P U) : Function.Surjective (A.res U) := h p

theorem Flexible.resOn (h : Flexible P A) (p : P U) (e : U ⊆ V) :
    Function.Surjective (A.resOn e) := by
  intro t
  obtain ⟨s,rfl⟩ := h p t
  exact ⟨A.res V s,rfl⟩

theorem Flexible.deg (h : Flexible P A) (i) : FlexibleAt P A i := by
  intro U p t dt
  obtain ⟨s,ds,e⟩ := (A.res U).lift_deg dt (h p t)
  exact ⟨s, by simpa using ds,e⟩

theorem flexible_iff : Flexible P A ↔ ∀ i, FlexibleAt P A i := by
  refine ⟨fun h => h.deg,fun h U p => DG.Hom.surjective_of_deg _ ?_⟩
  intro i t dt
  obtain ⟨s,_,e⟩ := h i p t dt
  exact ⟨s,e⟩

theorem flexibleAt_of_lift
    (h : ∀ (U : Set X), P U → ∀ t, (A.ΓOn U).Deg i t → ∃ s, A.res U s = t) :
    FlexibleAt P A i := by
  intro U p t dt
  obtain ⟨s,ds,e⟩ := (A.res U).lift_deg dt (h U p t dt)
  exact ⟨s, by simpa using ds,e⟩

theorem flexibleAt_of_vanishes (h : ∀ x, (A.stalk x).Vanishes i) :
    FlexibleAt P A i := by
  intro U _ t dt
  refine ⟨0,DG.deg_zero ..,Γ.ext fun x => ?_⟩
  exact (h x ((Γ.deg_iff _).mp dt x)).symm

theorem FlexibleAt.resOn (h : FlexibleAt P A i) (p : P U) (e : U ⊆ V)
    (t) (dt : (A.ΓOn U).Deg i t) :
    ∃ s, (A.ΓOn V).Deg i s ∧ A.resOn e s = t := by
  obtain ⟨s,ds,rfl⟩ := h p t dt
  exact ⟨_, (A.res V).deg₀ ds, rfl⟩

theorem FlexibleAt.mono (h : FlexibleAt P A i) {P'} (k : ∀ U, P' U → P U) :
    FlexibleAt P' A i := fun U p => h (k U p)

theorem Flexible.mono (h : Flexible P A) {P'} (k : ∀ U, P' U → P U) :
    Flexible P' A := fun U p => h (k U p)

/-- Transfer flexibility if sections on desired sets are images of sections
from desired sets. -/
theorem FlexibleAt.transfer {k} (h : FlexibleAt P A i) (u : A.Map f B j) (e : i+j=k)
    (m : ∀ V, Q V → ∃ U, P U ∧ ∃ g : Set.MapsTo f V U,
      ∀ t, (B.ΓOn V).Deg k t → ∃ w, u.ΓOn g w = t) :
    FlexibleAt Q B k := by
  apply flexibleAt_of_lift
  intro V q t dt
  obtain ⟨U,p,g,lift⟩ := m V q
  obtain ⟨w,dw,rfl⟩ := (u.ΓOn g).lift_deg dt (lift t dt)
  obtain ⟨s,_,rfl⟩ := h p w (dw.cast (by omega))
  exact ⟨u.Γ s,rfl⟩

theorem Flexible.transfer (h : Flexible P A) (u : A.Map f B j)
    (m : ∀ V, Q V → ∃ U, P U ∧ ∃ g : Set.MapsTo f V U, Function.Surjective (u.ΓOn g)) :
    Flexible Q B := by
  intro V q t
  obtain ⟨U,p,g,lift⟩ := m V q
  obtain ⟨w,rfl⟩ := lift t
  obtain ⟨s,rfl⟩ := h p w
  exact ⟨u.Γ s,rfl⟩

theorem FlexibleAt.retract {k l} (h : FlexibleAt P A i)
    (u : D.Hom A j) (v : A.Hom D k) (left : ∀ x d, v x (u x d) = d) (e : l+j=i) :
    FlexibleAt P D l := by
  apply flexibleAt_of_lift
  intro U p t dt
  obtain ⟨s,_,es⟩ := h p _ (((u.on U).deg dt).cast e)
  refine ⟨v.Γ s, ?_⟩
  change v.on U (A.res U s) = t
  rw [es]
  exact Γ.ext fun z => left z _

theorem Flexible.retract (h : Flexible P A)
    (u : D.Hom A i) (v : A.Hom D j) (left : ∀ x d, v x (u x d) = d) :
    Flexible P D :=
  flexible_iff.mpr (fun _ => (h.deg _).retract u v left rfl)

theorem FlexibleAt.transport {k} (h : FlexibleAt P A i) (u : A.Map f B j)
    (hu : u.Bijective) (hf : IsInducing f)
    (hp : ∀ V, Q V → P (f '' V)) (e : i+j=k) :
    FlexibleAt Q B k := by
  refine h.transfer u e (fun V q => ⟨_,hp V q,Set.mapsTo_image ..,?_⟩)
  intro t _
  refine (u.ΓOn_bijective _ ?_ (Set.surjOn_image ..) (fun y _ => hu y)).2 t
  exact .of_comp (f.restrict _).continuous continuous_subtype_val (hf.comp .subtypeVal)

theorem Flexible.transport (h : Flexible P A) (u : A.Map f B j)
    (hu : u.Bijective) (hf : IsInducing f)
    (hp : ∀ V, Q V → P (f '' V)) :
    Flexible Q B :=
  flexible_iff.mpr fun i => (h.deg (i-j)).transport u hu hf hp (by omega)

theorem FlexibleAt.pull (h : FlexibleAt P A i) (f : CMap Y X) (hf : IsInducing f)
    (hp : ∀ V, Q V → P (f '' V)) :
    FlexibleAt Q (A.pull f) i :=
  h.transport _ (A.toPull_bijective f) hf hp (add_zero i)

theorem Flexible.pull (h : Flexible P A) (f : CMap Y X) (hf : IsInducing f)
    (hp : ∀ V, Q V → P (f '' V)) :
    Flexible Q (A.pull f) :=
  h.transport _ (A.toPull_bijective f) hf hp

theorem Flexible.of_bijective (h : Flexible P A) (u : A.Hom D i) (hu : u.Bijective) :
    Flexible P D :=
  h.retract (u.inverse hu) u (fun x => (u x).apply_inverse (hu x))

theorem Map.Bijective.flexible_iff {u : A.Hom D i} (hu : u.Bijective) :
    Flexible P A ↔ Flexible P D :=
  ⟨fun h => h.of_bijective u hu,fun h => h.of_bijective _ (u.bijective_inverse hu)⟩

theorem Flabby.restrict (h : A.Flabby) (o : IsOpen U) : (A.restrict U).Flabby :=
  h.pull _ .subtypeVal (fun _ => o.isOpenEmbedding_subtypeVal.isOpenMap _)

theorem Soft.restrict (h : A.Soft) (c : IsClosed U) : (A.restrict U).Soft :=
  h.pull _ .subtypeVal (fun _ => c.isClosedEmbedding_subtypeVal.isClosedMap _)

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
