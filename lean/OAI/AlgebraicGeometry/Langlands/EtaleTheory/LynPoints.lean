module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Frob
public import OAI.NumberTheory.Langlands.AG.LineFacts
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Points of the projective line
-/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands
open _root_.CategoryTheory AG Space

set_option autoImplicit false

variable {X Y : Space ℤ} {R S : Type} [CommRing R] [CommRing S]
  {K L : Type} [Field K] [Field L]

def spot (x : spec K ⟶ X) : X.Pt :=
  ptMap x ((ptSpec _).symm ⊥)

lemma spot_comp (x : spec K ⟶ X) (f : X ⟶ Y) :
    spot (x ≫ f) = ptMap f (spot x) :=
  ptMap_comp ..

lemma spot_eq (x : spec K ⟶ X) (p) : spot x = ptMap x p :=
  congrArg _ ((ptSpec (.of ℤ K)).injective.subsingleton.elim _ _)

lemma spot_pre (x : spec K ⟶ X) (f : spec L ⟶ spec K) :
    spot (f ≫ x) = spot x := by rw [spot_comp, spot_eq x]

lemma range_eq_spot (x : spec K ⟶ X) : Set.range (ptMap x) = {spot x} :=
  Set.Subset.antisymm (by rintro _ ⟨p,rfl⟩; exact (spot_eq ..).symm)
    (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)



lemma spot_lift {f : X ⟶ Y} (hf : Immersion f) (y : spec K ⟶ Y) :
    spot y ∈ Set.range (ptMap f) ↔ ∃ x, x ≫ f = y := by
  constructor
  · intro h; exact hf.exists_lift (reduced_spec _) y (by simpa [range_eq_spot] using h)
  · rintro ⟨x, rfl⟩; exact ⟨_, (spot_comp x f).symm⟩

lemma section_spot {f : X ⟶ spec K} (hf : Separated f)
    {x y : spec K ⟶ X} (hx : x ≫ f = 𝟙 _) (hy : y ≫ f = 𝟙 _) (h : spot x = spot y) :
    x = y := by
  have hi : ClosedImm y := ClosedImm.of_comp (by rw [hy]; exact .of_isIso _) hf
  obtain ⟨b, rfl⟩ := (spot_lift hi.immersion x).mp (by rw [h, range_eq_spot]; rfl)
  rw [Category.assoc, hy, Category.comp_id] at hx
  rw [hx, Category.id_comp]

@[expose] def zbar (x : spec R ⟶ X) (a : R) : spec R ⟶ Bar X :=
  ofPoint (x.app (𝟙 _), fun _ => a)

lemma zbar_proj (x : spec R ⟶ X) (a : R) : zbar x a ≫ Bar.π X = x :=
  ofPoint_app_id x

set_option backward.isDefEq.respectTransparency.types false in
lemma zbar_val (x : spec R ⟶ X) (a : R) :
    (zbar x a).app (𝟙 _) = (x.app (𝟙 _), fun _ => a) := by
  simp [zbar]


lemma eq_zbar (y : spec R ⟶ Bar X) (x : spec R ⟶ X) (a : R)
    (hx : y ≫ Bar.π X = x) (ha : (y.app (𝟙 _)).2 () = a) : y = zbar x a := by
  subst x; subst a
  exact (ofPoint_app_id y).symm

lemma zbar_map (x : spec R ⟶ X) (a : R) (f : X ⟶ Y) :
    zbar x a ≫ Bar.map f = zbar (x ≫ f) a := by
  apply eq_zbar
  · rw [Category.assoc, Bar.map_π, ← Category.assoc, zbar_proj]
  · exact congrArg (fun z => z.2 ()) (zbar_val x a)

lemma zbar_pre (x : spec R ⟶ X) (a : R) (f : R →+* S) :
    sp f ≫ zbar x a = zbar (sp f ≫ x) (f a) :=
  eq_zbar _ _ _ (by rw [Category.assoc, zbar_proj]) rfl

@[expose] def zeta (x : spec R ⟶ X) (a : R) : spec R ⟶ Lyn X :=
  zbar x a ≫ Lyn.chart X 0

lemma zeta_proj (x : spec R ⟶ X) (a : R) : zeta x a ≫ Lyn.π X = x := by
  rw [zeta, Category.assoc, Lyn.chart_π, zbar_proj]

lemma zeta_inj (x : spec R ⟶ X) : Function.Injective (zeta x) := by
  intro a b h
  rw [zeta, zeta, cancel_mono] at h
  have e := zbar_val x a
  rw [h, zbar_val] at e
  exact congrArg (fun z => z.2 ()) e.symm


lemma zeta_map (x : spec R ⟶ X) (a : R) (f : X ⟶ Y) :
    zeta x a ≫ Lyn.map f = zeta (x ≫ f) a := by
  rw [zeta, Category.assoc, Lyn.chart_map, ← Category.assoc, zbar_map, zeta]

lemma zeta_pre (x : spec R ⟶ X) (a : R) (f : R →+* S) :
    sp f ≫ zeta x a = zeta (sp f ≫ x) (f a) := by
  rw [zeta, ← Category.assoc, zbar_pre, zeta]

lemma zeta_mem (x : spec K ⟶ X) (a : K) :
    spot (zeta x a) ∈ Set.range (ptMap (Lyn.chart X 0)) :=
  ⟨_, (spot_comp (zbar x a) _).symm⟩

section
variable [LynFacts] {x : spec K ⟶ X} {y : spec K ⟶ Lyn X}

lemma spot_affine (hy : y ≫ Lyn.π X = x) :
    spot y ∈ Set.range (ptMap (Lyn.chart X 0)) ↔ y ≠ x ≫ Lyn.top X := by
  rw [(Lyn.facts X).chart_range, Set.mem_compl_iff, spot_lift (Lyn.facts X).top_closed.immersion]
  apply not_congr
  constructor
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, Lyn.top_π, Category.comp_id] at hy
    rw [hy]
  · exact fun h => ⟨_, h.symm⟩

lemma eq_zeta (hy : y ≫ Lyn.π X = x) (hn : y ≠ x ≫ Lyn.top X) :
    ∃ a, y = zeta x a := by
  rw [← spot_affine hy, spot_lift ((Lyn.facts X).chart_open 0).immersion] at hn
  obtain ⟨b,rfl⟩ := hn
  rw [Category.assoc,Lyn.chart_π] at hy
  exact ⟨_, congrArg (· ≫ Lyn.chart X 0) (eq_zbar _ _ _ hy rfl)⟩


lemma zeta_ne (x : spec K ⟶ X) (a : K) : zeta x a ≠ x ≫ Lyn.top X :=
  (spot_affine (zeta_proj ..)).mp (zeta_mem ..)

lemma zeta_cofinite {s : Set (Lyn X).Pt} (hs : IsOpen s)
    (h : spot x ∈ ptMap (Lyn.π X) '' s) :
    {a | spot (zeta x a) ∉ s}.Finite := by
  have inj : Function.Injective (fun a => spot (zeta (𝟙 (spec K)) a)) :=
    fun _ _ e => zeta_inj _ (section_spot (Lyn.facts _).proper.separated
      (zeta_proj ..) (zeta_proj ..) e)
  have : ((ptMap (Lyn.map x) ⁻¹' s)ᶜ).Finite := by
    apply LynFacts.finite (Field.toIsField K) ((hs.preimage (continuous_ptMap _)).isClosed_compl)
    obtain ⟨b, hb, e⟩ := h
    have h' : b ∈ Set.range (ptMap (Lyn.map x)) := by
      rwa [(Lyn.pullback x).range_ptMap, range_eq_spot]
    obtain ⟨a, rfl⟩ := h'
    exact fun e => ((Set.ext_iff.mp e a).mpr trivial) hb
  refine (this.preimage inj.injOn).subset ?_
  intro a ha
  change ptMap _ _ ∉ s
  rw [← spot_comp, zeta_map, Category.id_comp]
  exact ha


lemma zeta_cofinite_field {s : Set (Lyn (spec L)).Pt} (hs : IsOpen s)
    (hne : s.Nonempty) (x : spec K ⟶ spec L) :
    {a | spot (zeta x a) ∉ s}.Finite := by
  obtain ⟨b,hb⟩ := hne
  exact zeta_cofinite hs ⟨b,hb,(ptSpec (.of ℤ L)).injective.subsingleton.elim _ _⟩

lemma exists_section [IsDomain R] [Infinite R]
    {s : Set (Lyn (spec R)).Pt} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ a : R, (ptMap (zeta (𝟙 (spec R)) a) ⁻¹' s).Nonempty := by
  let f := algebraMap R (FractionRing R)
  let x := sp f
  have hd : DenseRange (ptMap x) := by
    unfold DenseRange x sp
    rw [range_ptMap_Spec_map]
    refine Dense.preimage ?_ (ptSpec _).isOpenMap
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
    rw [(RingHom.injective_iff_ker_eq_bot f).mp (IsFractionRing.injective ..)]; exact bot_le
  have sm := (Lyn.facts (spec R)).smooth
  have h := sm.flat.isOpenMap sm.locallyFinitePresentation s hs
  obtain ⟨b,hb⟩ := hd.exists_mem_open h (hne.image _)
  rw [← spot_eq] at hb
  obtain ⟨a,ha⟩ := ((zeta_cofinite hs hb).preimage
    (IsFractionRing.injective R (FractionRing R)).injOn).exists_notMem
  replace ha : spot (zeta x (f a)) ∈ s := not_not.mp ha
  exact ⟨a, spot x, by simpa [← spot_comp, x, zeta_pre]⟩

end

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ}

lemma GFFixed.closed [IsScheme X] {x : spec K ⟶ X} (hx : GFFixed p n x)
    (hn : n ≠ 0) {f : X ⟶ spec R} (hf : Separated f) : IsClosed {spot x} := by
  have := finiteGF K p n hn
  obtain ⟨y,rfl⟩ := hx.descend
  rw [spot_pre, ← range_eq_spot]
  suffices FiniteMap y from this.universallyClosed.isClosed_range
  apply FiniteMap.of_comp _ hf
  obtain ⟨b,hb⟩ := spec.sp_surjective (y ≫ f)
  rw [← hb]
  apply (finiteMap_spec _).mpr
  let := b.toAlgebra
  exact Module.Finite.of_finite (R := R) (M := GFSubfield K p n)

lemma gfFixed_zeta {x : spec K ⟶ X} (hx : GFFixed p n x) (a : K) :
    GFFixed p n (zeta x a) ↔ a ∈ GFSubfield K p n := by
  rw [GFFixed, spGF, zeta_pre]
  unfold GFFixed spGF at hx
  rw [hx, (zeta_inj x).eq_iff]
  exact Iff.rfl


def fixedEquiv [LynFacts] {x : spec K ⟶ X} (hx : GFFixed p n x) :
    Option (GFSubfield K p n) ≃ {y // y ≫ Lyn.π X = x ∧ GFFixed p n y} :=
  Equiv.ofBijective
    (Option.elim' ⟨x ≫ Lyn.top X, by rw [Category.assoc, Lyn.top_π, Category.comp_id],
      hx.comp _⟩ (fun a => ⟨zeta x a, zeta_proj .., (gfFixed_zeta hx _).mpr a.prop⟩)) (by
        constructor
        · rintro (_|a) (_|b) h <;> replace h := congrArg Subtype.val h
          · rfl
          · exact (zeta_ne _ _ h.symm).elim
          · exact (zeta_ne _ _ h).elim
          · exact congrArg some (Subtype.ext (zeta_inj _ h))
        · rintro ⟨y,hy,hf⟩
          by_cases ht : y = x ≫ Lyn.top X
          · exact ⟨none, Subtype.ext ht.symm⟩
          · obtain ⟨a,rfl⟩ := eq_zeta hy ht
            exact ⟨some ⟨a,(gfFixed_zeta hx _).mp hf⟩,rfl⟩)


lemma fixedEquiv_val [LynFacts] {x : spec K ⟶ X} (hx : GFFixed p n x)
    (a : Option (GFSubfield K p n)) :
    (fixedEquiv hx a).val = a.elim (x ≫ Lyn.top X) (fun b => zeta x b) := by
  cases a <;> rfl

lemma finite_fixed [LynFacts] {x : spec K ⟶ X} (hx : GFFixed p n x) (hn : n ≠ 0) :
    Finite {y // y ≫ Lyn.π X = x ∧ GFFixed p n y} :=
  have := finiteGF K p n hn
  Finite.of_equiv _ (fixedEquiv hx)

lemma card_fixed [LynFacts] {x : spec K ⟶ X} (hx : GFFixed p n x) (hn : n ≠ 0) :
    Nat.card {y // y ≫ Lyn.π X = x ∧ GFFixed p n y} = p^n + 1 := by
  have := finiteGF K p n hn
  let := Fintype.ofFinite (GFSubfield K p n)
  rw [← Nat.card_congr (fixedEquiv hx), Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card, cardGF _ _ _ hn]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
