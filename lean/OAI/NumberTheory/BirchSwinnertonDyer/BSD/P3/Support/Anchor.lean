module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.StarCapacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.StarExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.PartProd

/-!
## Anchors

Setup to talk about tables coming from the ground probe. An anchor on an
object of the saturated probe is a mono into the star of a fixed base object.
One can then consider parts obtained as exact stars, or as traces of stars,
and maps represented by maps downstairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Support
open Probe Probe.RAb Filter

variable {P : Probe.{0}}

def cs (P : Probe.{0}) : P.RAb ⥤ P.up.RAb where
  obj X := star (hyperfilter ℕ) (fun _ ↦ 1) (fun _ ↦ X)
  map f := starMap _ _ (fun _ ↦ f)
  map_id _ := starMap_id _ _ _
  map_comp f g := starMap_comp _ _ (fun _ ↦ f) (fun _ ↦ g)

instance : (cs P).Additive where
  map_add := fun {_ _} f g ↦ starMap_add _ _ (fun _ ↦ f) (fun _ ↦ g)

abbrev csPart {X : P.RAb} (A : X.Part) : ((cs P).obj X).Part :=
  Part.star (hyperfilter ℕ) (fun _ ↦ 1) (fun _ ↦ A)

variable {X Y : P.RAb}

@[simp] lemma csPart_top : csPart (⊤ : X.Part) = ⊤ := Part.star_top _ _
@[simp] lemma csPart_bot : csPart (⊥ : X.Part) = ⊥ := Part.star_bot _ _

@[simp] lemma csPart_inf (A B : X.Part) : csPart (A ⊓ B) = csPart A ⊓ csPart B :=
  Part.star_inf _ _ _ _

lemma csPart_add (A B : X.Part) : csPart (A + B) = csPart A + csPart B :=
  Part.star_add _ _ _ _

lemma csPart_preimage (B : Y.Part) (f : X ⟶ Y) :
    csPart (B.preimage f) = (csPart B).preimage ((cs P).map f) := Part.star_preimage _ _ _ _

lemma csPart_image (A : X.Part) (f : X ⟶ Y) :
    csPart (A.image f) = (csPart A).image ((cs P).map f) := Part.star_image _ _ _ _

lemma h_csPart (A B : X.Part) : h (csPart A) (csPart B) = h A B :=
  (h_star _ _ _ _).trans (by simp [Up.scale]; exact tendsto_const_nhds.limUnder_eq)

@[simp] lemma csPart_le {A B : X.Part} : csPart A ≤ csPart B ↔ A ≤ B := by
  rw [← h_eq_zero, h_csPart, h_eq_zero]

lemma csPart_injective : Function.Injective (@csPart P X) :=
  fun _ _ h ↦ le_antisymm (csPart_le.mp h.le) (csPart_le.mp h.ge)

lemma mono_cs (f : X ⟶ Y) : Mono ((cs P).map f) ↔ Mono f := by
  rw [mono_iff_preimage_bot, mono_iff_preimage_bot,
    ← csPart_bot, ← csPart_preimage, ← csPart_bot, csPart_injective.eq_iff]

lemma epi_cs (f : X ⟶ Y) : Epi ((cs P).map f) ↔ Epi f := by
  rw [epi_iff_image_top, epi_iff_image_top,
    ← csPart_top, ← csPart_image, ← csPart_top, csPart_injective.eq_iff]

lemma isIso_cs (f : X ⟶ Y) : IsIso ((cs P).map f) ↔ IsIso f := by
  rw [isIso_iff_mono_and_epi, isIso_iff_mono_and_epi, mono_cs, epi_cs]

structure Anchor (X : P.up.RAb) where
  base : P.RAb
  map : X ⟶ (cs P).obj base
  mono : Mono map

attribute [instance] Anchor.mono

namespace Anchor

variable {X Y Z : P.up.RAb} (a : Anchor X) (b : Anchor Y) (c : Anchor Z)

abbrev Full : Prop := IsIso a.map

def Lift (f : X ⟶ Y) : Prop :=
  ∃ g, f ≫ b.map = a.map ≫ (cs P).map g

def Trace (T : X.Part) : Prop :=
  ∃ A, T = (csPart A).preimage a.map

def Exact (T : X.Part) : Prop :=
  ∃ A, T.image a.map = csPart A

lemma lift_id : a.Lift a (𝟙 X) := ⟨𝟙 _, by simp⟩

lemma lift_zero : a.Lift b (0 : X ⟶ Y) := ⟨0, by simp⟩

lemma trace_top : a.Trace ⊤ := ⟨⊤, by rw [csPart_top,Part.preimage_top]⟩

lemma exact_bot : a.Exact ⊥ := ⟨⊥, by rw [csPart_bot,Part.image_bot]⟩

variable {a b c} {f g : X ⟶ Y}

lemma Lift.comp {h : Y ⟶ Z} (hf : a.Lift b f) (hh : b.Lift c h) : a.Lift c (f ≫ h) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hh
  exact ⟨x ≫ y, by rw [Category.assoc,hy,←Category.assoc,hx,Category.assoc,Functor.map_comp]⟩

lemma Lift.add (hf : a.Lift b f) (hg : a.Lift b g) : a.Lift b (f + g) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact ⟨x+y, by simp [hx,hy]⟩

lemma Lift.neg (hf : a.Lift b f) : a.Lift b (-f) := by
  obtain ⟨x,hx⟩ := hf
  exact ⟨-x, by simp [hx]⟩

lemma Lift.nsmul (hf : a.Lift b f) (n : ℕ) : a.Lift b (n • f) := by
  obtain ⟨x,hx⟩ := hf
  exact ⟨n • x, by simp [hx,Functor.map_nsmul]⟩

lemma lift_sum {I : Type*} (s : Finset I) (x : I → (X ⟶ Y)) (h : ∀ i, a.Lift b (x i)) :
    a.Lift b (∑ i ∈ s, x i) :=
  Finset.sum_induction x _ (fun _ _ ↦ Lift.add) (a.lift_zero _) fun i _ ↦ h i

lemma Lift.inv [IsIso f] (hf : a.Lift b f) (ha : a.Full) (hb : b.Full) :
    b.Lift a (inv f) := by
  obtain ⟨x,hx⟩ := hf
  have h : IsIso (a.map ≫ (cs P).map x) := hx ▸ inferInstanceAs (IsIso (f ≫ b.map))
  have := (isIso_cs x).mp (IsIso.of_isIso_comp_left a.map _)
  exact ⟨CategoryTheory.inv x, by rw [← cancel_epi f, ← Category.assoc, ← Category.assoc f b.map, hx]; simp⟩

variable {S T : X.Part}

lemma Exact.trace (h : a.Exact S) : a.Trace S := by
  obtain ⟨A,h⟩ := h
  exact ⟨A, by rw [← h, Part.preimage_image_of_mono]⟩

lemma Exact.add (h : a.Exact S) (k : a.Exact T) : a.Exact (S + T) := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  exact ⟨A+B, by rw [Part.image_add,h,k,csPart_add]⟩

lemma Trace.inf (h : a.Trace S) (k : a.Trace T) : a.Trace (S ⊓ T) := by
  obtain ⟨A,rfl⟩ := h
  obtain ⟨B,rfl⟩ := k
  exact ⟨A⊓B, by rw [csPart_inf,Part.preimage_inf]⟩

lemma Exact.inf (h : a.Exact S) (k : a.Trace T) : a.Exact (S ⊓ T) := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,rfl⟩ := k
  exact ⟨A⊓B, by rw [csPart_inf, ← h, Part.image_inf_preimage]⟩

lemma Trace.exact (h : a.Trace S) (ha : a.Full) : a.Exact S := by
  obtain ⟨A,rfl⟩ := h
  exact ⟨A, by rw [Part.image_preimage,Part.image_top,top_inf_eq]⟩

lemma Exact.image (h : a.Exact S) (hf : a.Lift b f) : b.Exact (S.image f) := by
  obtain ⟨A,h⟩ := h
  obtain ⟨x,hx⟩ := hf
  exact ⟨A.image x, by rw [← Part.image_comp,hx,Part.image_comp,h,csPart_image]⟩

lemma Trace.preimage {S : Y.Part} (h : b.Trace S) (hf : a.Lift b f) :
    a.Trace (S.preimage f) := by
  obtain ⟨A,rfl⟩ := h
  obtain ⟨x,hx⟩ := hf
  exact ⟨A.preimage x, by rw [← Part.preimage_comp,hx,csPart_preimage,Part.preimage_comp]⟩

lemma exact_sum {I : Type*} (s : Finset I) (t : I → X.Part) (h : ∀ i, a.Exact (t i)) :
    a.Exact (∑ i ∈ s, t i) :=
  Finset.sum_induction t _ (fun _ _ ↦ Exact.add) a.exact_bot (fun i _ ↦ h i)

variable {I : Type} [Finite I] {M : I → P.up.RAb}

instance : PreservesFiniteProducts (cs P) := (cs P).preservesFiniteProductsOfAdditive

def csLimit (N : I → P.RAb) :
    IsLimit (Fan.mk ((cs P).obj (pi N)) (fun i ↦ (cs P).map (proj N i))) :=
  isLimitFanMkObjOfIsLimit _ _ _ (piIsLimit N)

def csPi (N : I → P.RAb) :
    (cs P).obj (pi N) ≅ pi (fun i ↦ (cs P).obj (N i)) :=
  (csLimit N).conePointUniqueUpToIso (piIsLimit _)

@[reassoc]
lemma csPi_proj (N : I → P.RAb) (i) :
    (csPi N).hom ≫ proj _ i = (cs P).map (proj N i) :=
  (csLimit N).conePointUniqueUpToIso_hom_comp (piIsLimit _) ⟨i⟩

variable (r : ∀ i, Anchor (M i))

def tuple : Anchor (pi M) where
  base := pi (fun i ↦ (r i).base)
  map := piMap (fun i ↦ (r i).map) ≫ (csPi _).inv
  mono := by
    have : Mono (piMap (fun i ↦ (r i).map)) := (mono_iff _).mpr fun U _ _ h ↦
      funext fun i ↦ (mono_iff _).mp (r i).mono U (congrFun h i)
    exact mono_comp _ _

lemma tuple_proj (i) :
    proj M i ≫ (r i).map = (tuple r).map ≫ (cs P).map (proj (fun j ↦ (r j).base) i) := by
  simp [tuple, ←csPi_proj]
  rfl

lemma lift_proj (i) : (tuple r).Lift (r i) (proj M i) :=
  ⟨_,tuple_proj r i⟩

lemma lift_tuple {h : X ⟶ pi M} (hh : ∀ i, a.Lift (r i) (h ≫ proj M i)) :
    a.Lift (tuple r) h := by
  choose g e using hh
  refine ⟨piLift g, ?_⟩
  refine (csLimit (fun i ↦ (r i).base)).hom_ext ?_
  rintro ⟨i⟩
  change _ ≫ (cs P).map (proj _ i) = _ ≫ (cs P).map (proj _ i)
  erw [Category.assoc, ←tuple_proj, ←Category.assoc, e, Category.assoc, ←Functor.map_comp]
  rfl

lemma csPart_iInf {X : P.RAb} (A : I → X.Part) :
    csPart (⨅ i, A i) = ⨅ i, csPart (A i) := by
  classical
  cases nonempty_fintype I
  suffices ∀ s : Finset I, csPart (s.inf A) = s.inf (fun i ↦ csPart (A i)) by
    simpa [Finset.inf_eq_iInf] using this Finset.univ
  intro s; induction s using Finset.induction_on <;> simp [*]

lemma csPart_pi {N : I → P.RAb} (A : ∀ i, (N i).Part) :
    csPart (Part.pi A) =
      (Part.pi (fun i ↦ csPart (A i))).preimage (csPi N).hom := by
  simp [Part.pi, csPart_iInf, csPart_preimage, Part.preimage_iInf,
    ←Part.preimage_comp, csPi_proj]

lemma exact_pi {A : ∀ i, (M i).Part} (h : ∀ i, (r i).Exact (A i)) :
    (tuple r).Exact (Part.pi A) := by
  choose T hT using h
  refine ⟨Part.pi T, ?_⟩
  dsimp only [tuple]
  rw [csPart_pi, Part.image_comp, Part.image_piMap]
  simp_rw [hT]
  generalize csPi (fun i ↦ (r i).base) = e
  rw [← Part.preimage_image_of_mono ((Part.pi _).image e.inv) e.hom,
      ← Part.image_comp, Iso.inv_hom_id, Part.image_id]

lemma tuple_full (hf : ∀ i, (r i).Full) : (tuple r).Full := by
  have he := Part.image_piMap (fun i ↦ (⊤ : (M i).Part)) (fun i ↦ (r i).map)
  have : ∀ i, IsIso (r i).map := hf
  simp only [Part.pi_top, Part.image_top] at he
  rw [Full, isIso_iff_mono_and_epi]
  have := (epi_iff_image_top _).mpr he
  refine ⟨(tuple r).mono,?_⟩
  dsimp only [tuple]; infer_instance

instance {X' Y' : P.RAb} (f : X' ⟶ Y') [Mono f] : Mono ((cs P).map f) := (mono_cs _).mpr inferInstance

/-- Restrict an anchor along a corresponding pair of subobjects. -/
structure Sub (b : Anchor Y) (X : P.up.RAb) where
  src : P.RAb
  i : X ⟶ Y
  j : src ⟶ b.base
  mono_i : Mono i
  mono_j : Mono j
  range : Part.image ⊤ i = (csPart (Part.image ⊤ j)).preimage b.map

namespace Sub

attribute [instance] mono_i mono_j

variable (s : b.Sub X)

lemma exists_map :
    ∃ h, h ≫ (cs P).map s.j = s.i ≫ b.map := by
  have e := s.range.le
  rw [csPart_image, csPart_top, ← Part.image_le_iff_le_preimage, ← Part.image_comp,
      Part.image_le_iff] at e
  refine lift_mono_exists _ _ fun x ↦ ?_
  obtain ⟨y,_,h⟩ := (Part.image_apply_of_mono ..).mp (e (x := x) trivial)
  exact ⟨y,h⟩

@[instance_reducible] def anchor : Anchor X where
  base := s.src
  map := s.exists_map.choose
  mono := mono_of_mono_fac s.exists_map.choose_spec

lemma anchor_fac : s.anchor.map ≫ (cs P).map s.j = s.i ≫ b.map :=
  s.exists_map.choose_spec

lemma lift_i : s.anchor.Lift b s.i :=
  ⟨s.j,s.anchor_fac.symm⟩

lemma full (hb : b.Full) : s.anchor.Full := by
  have e := congrArg (fun t ↦ Part.image t b.map) s.range
  rw [← Part.image_comp, ← s.anchor_fac, Part.image_comp, Part.image_preimage,
      Part.image_top b.map, top_inf_eq, csPart_image, csPart_top] at e
  rw [Full, isIso_iff_mono_and_epi, epi_iff_image_top]
  refine ⟨s.anchor.mono,?_⟩
  have e := congrArg (Part.preimage · ((cs P).map s.j)) e
  simpa using e

lemma exact_iff (S : X.Part) : s.anchor.Exact S ↔ b.Exact (S.image s.i) := by
  refine ⟨fun h ↦ h.image s.lift_i, ?_⟩
  rintro ⟨A,h⟩
  refine ⟨A.preimage s.j, ?_⟩
  rw [csPart_preimage, ← h, ← Part.image_comp, ← s.anchor_fac,
      Part.image_comp, Part.preimage_image_of_mono]

lemma natural {Y' : P.up.RAb} {b' : Anchor Y'} (t : b'.Sub Z)
    (f : X ⟶ Z) (h : Y ⟶ Y')
    (f₀ : s.src ⟶ t.src) (h₀ : b.base ⟶ b'.base)
    (hb : h ≫ b'.map = b.map ≫ (cs P).map h₀)
    (e : f ≫ t.i = s.i ≫ h)
    (e₀ : f₀ ≫ t.j = s.j ≫ h₀) :
    s.anchor.Lift t.anchor f := by
  refine ⟨f₀, ?_⟩
  erw [← cancel_mono ((cs P).map t.j), Category.assoc, t.anchor_fac,
       Category.assoc, ←Functor.map_comp, e₀, Functor.map_comp,
       ←Category.assoc, e, Category.assoc, hb]
  rw [← Category.assoc, ← s.anchor_fac, Category.assoc]

end Sub
end Anchor
end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
