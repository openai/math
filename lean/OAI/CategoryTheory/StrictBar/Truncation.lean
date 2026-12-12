import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.CategoryTheory.DG.MonoidalInvolution
import OAI.CategoryTheory.StrictBar.Subdiagrams
import OAI.CategoryTheory.StrictBar.Truncation.Inclusions

/-!
The largest subdiagram satisfying nonpositivity on the designated shapes is obtained by testing
tensor factors at every cut.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

/-- Supported in nonpositive h. -/
def Nonpositive (X : Cochain) : Prop :=
  ∀ (d : Degree), 0 < d.1 → ∀ z ∈ X.G d, z = 0

def NonpositiveStrands (X : SplitDiagram (TotalContext C) DG.DGCat) : Prop :=
  ∀ x, StrandsOnly x → ∀ a b, Nonpositive ((X.obj x).homComplex a b)

structure TruncationDiagram (F : SplitDiagram (TotalContext C) DG.DGCat) where
  raw : SplitDiagram (TotalContext C) DG.DGCat
  ι : raw ⟶ F
  mono (x) : Mono (ι.app x)
  nonpositiveStrands : NonpositiveStrands raw
  sharp (h : F.AcyclicMatching) : raw.AcyclicMatching
  sites (x) (h : SitesOnly x) : IsIso (ι.app x)
  strandSlots {i : I} (c : C i) (h : shape c = strand)
      (a b : (raw.obj (singleColor c)).Obj)
      (hH : ConcentratedCohomology ((F.obj (singleColor c)).homComplex ((ι.app _).obj a) ((ι.app _).obj b))) :
    ((ι.app _).map a b).QuasiIso
  universal {X : SplitDiagram (TotalContext C) DG.DGCat} (h : NonpositiveStrands X) (f : X ⟶ F) :
    ∃ g : X ⟶ raw, g ≫ ι = f
  universal_mirrorExtension {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)
      {X : SplitDiagram (TotalContext C) DG.DGCat} (h : NonpositiveStrands X)
      (f : X ⟶ (mirrorContext s).obj F) :
    ∃ g : X ⟶ (mirrorContext s).obj raw, g ≫ (mirrorContext s).map ι = f

end

end OAI.CategoryTheory.StrictBar

namespace OAI.CategoryTheory.StrictBar.Truncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open DG DG.DGCat
open OAI.Algebra.BigradedComplex BigradedDG DGCat
open BigradedDG.Subquotient BigradedDG.Cochain.Truncation

variable {X Y : Cochain} {A B : DG.DGCat}

def NonpositiveChain (X : Cochain) : Prop :=
  ∀ i : Degree, 0 < i.1 → ∀ x ∈ X.G i, x = 0

def NonpositiveCategory (A : DG.DGCat) : Prop :=
  ∀ a b, NonpositiveChain (A.homComplex a b)

theorem NonpositiveChain.tensor (hx : NonpositiveChain X) (hy : NonpositiveChain Y) :
    NonpositiveChain (X ⊗ Y) := by
  intro i hi t ht
  rw [← (X ⊗ Y).cx.mem_component.mp ht]
  clear ht
  induction t using Tensor.induction with
  | _zero => rw [map_zero]
  | _add _ _ a b => rw [map_add, a,b, add_zero]
  | _prod x y =>
    induction x using X.cx.toGrading.induction with
    | A _ _ a b => rw [map_add, LinearMap.add_apply, map_add, a,b, add_zero]
    | H j x hxj =>
      induction y using Y.cx.toGrading.induction with
      | A _ _ a b => rw [map_add, map_add, a,b, add_zero]
      | H k y hyk =>
        by_cases hj : 0 < j.1
        · rw [hx j hj x hxj, map_zero, LinearMap.zero_apply, map_zero]
        by_cases hk : 0 < k.1
        · rw [hy k hk y hyk, map_zero, map_zero]
        refine (X ⊗ Y).cx.proj_eq_zero_of_ne ?_ ((product X Y).deg hxj hyk)
        rintro rfl
        change 0 < j.1 + k.1 at hi
        omega

theorem NonpositiveCategory.tensor (ha : NonpositiveCategory A) (hb : NonpositiveCategory B) :
    NonpositiveCategory (A ⊗ B) :=
  fun _ _ => (ha _ _).tensor (hb _ _)

theorem nonpositiveCategory_unit : NonpositiveCategory (𝟙_ DG.DGCat) := by
  rintro ⟨⟩ ⟨⟩ i hi x hx
  rw [← TensorUnit.scalarComplex.cx.mem_component.mp hx]
  refine TensorUnit.scalarComplex.cx.proj_eq_zero_of_ne ?_ (TensorUnit.mem_degree_zero x)
  rintro rfl
  exact lt_irrefl (0 : ℤ) hi

theorem nonpositiveCategory_of_detect
    (h : ∀ {S : DG.DGCat} (f g : S ⟶ A),
      (∀ {T : DG.DGCat}, NonpositiveCategory T → ∀ p : A ⟶ T, f ≫ p = g ≫ p) → f = g) :
    NonpositiveCategory A := by
  intro a b i hi x hx
  let S : Subcomplex (A.homComplex a b) := {
    σ := {
      carrier := {y | ∀ (T : DG.DGCat), NonpositiveCategory T →
        ∀ p : A ⟶ T, on p (a := a) (b := b) rfl rfl y = 0}
      zero_mem' := fun _ _ _ => map_zero _
      add_mem' := fun hu hv T ht p => by rw [map_add, hu _ ht p, hv _ ht p, add_zero]
      smul_mem' := fun _ _ hu _ ht p => by rw [map_smul, hu _ ht p, smul_zero] }
    graded := fun j _ hu _ ht p => by rw [project, hu _ ht p, map_zero]
    d_mem := fun hu _ ht p =>
      ((on p rfl rfl).comm _).trans (by rw [Chains.map_apply, hu _ ht p, map_zero]) }
  let k : S.S ⟶ A.homComplex a b := S.inclusion
  have e : Interval.lift k = Interval.lift (0 : S.S ⟶ A.homComplex a b) := by
    apply h
    intro T ht p
    refine Interval.ext rfl rfl (DFunLike.ext _ _ fun y => ?_)
    exact (y.property _ ht p).trans (map_zero (on p rfl rfl)).symm
  have e' : k = 0 := on_congr e (a := false) (b := true) rfl rfl rfl rfl
  have hm : x ∈ S.σ :=
    fun _ ht p => ht _ _ i hi _ ((p.map a b).preservesDegree hx)
  exact DFunLike.congr_fun e' ⟨x, hm⟩

theorem NonpositiveCategory.mono (f : A ⟶ B) [Mono f] (h : NonpositiveCategory B) :
    NonpositiveCategory A :=
  nonpositiveCategory_of_detect fun _ _ e => (cancel_mono f).mp (e h f)

theorem nonpositive_smart (X : Cochain) : NonpositiveChain (truncate X) :=
  fun _ hi _ hx => truncated_eq_zero_of_pos X hx hi

theorem NonpositiveChain.lands (hx : NonpositiveChain X) (f : X ⟶ Y) (x : X) :
    f x ∈ truncatedSpace Y := by
  induction x using X.cx.toGrading.induction with
  | A _ _ p q => rw [map_add]; exact add_mem p q
  | H i x h =>
    obtain neg | zero | pos := lt_trichotomy i.1 0
    · exact mem_of_neg Y neg (f.preservesDegree h)
    · refine mem_of_cycle_nonpos Y zero.le ⟨f.preservesDegree h, (f.comm x).symm.trans ?_⟩
      rw [hx (i+step) _ _ (X.cx.d_mem h), map_zero]
      change 0 < i.1 + 1
      omega
    · rw [hx i pos _ h, map_zero]
      exact zero_mem _

private def tauPiece (X : Cochain) : Subcomplex X where
  σ := truncatedSpace X
  graded := Cochain.Truncation.stable X
  d_mem := lift_mem X

private def tauSlice (A : DG.DGCat) : Slice A A.Obj where
  obj := id
  part _ _ := tauPiece _
  mul := by
    intro a b c x y hx hy
    let p :
        Pairing (truncate (A.homComplex b c)) (truncate (A.homComplex a b)) (A.homComplex a c) :=
      ((A.comp a b c).arg₁ (inclusion _)).arg₂ (inclusion _)
    exact ((nonpositive_smart _).tensor (nonpositive_smart _)).lands (Tensor.lift p)
      ((product (truncate (A.homComplex b c)) (truncate (A.homComplex a b))).e ⟨x, hx⟩ ⟨y, hy⟩)
  unit a := mem_of_cycle_nonpos _ (j := 0) le_rfl ⟨A.unit_deg, A.unit_closed a⟩

def tau (A : DG.DGCat) : Inclusion A :=
  Inclusion.slice (tauSlice A) (fun _ => rfl)

theorem nonpositiveCategory_tau (A : DG.DGCat) : NonpositiveCategory (tau A).src :=
  fun _ _ => nonpositive_smart _

theorem NonpositiveCategory.factorsVia (h : NonpositiveCategory A) (f : A ⟶ B) :
    FactorsVia f (tau B).ι := by
  rw [Inclusion.factorsVia_iff]
  intro a b x
  exact ⟨⟨_, (h a b).lands (f.map a b) x⟩, rfl⟩

theorem tau_quasiIsoOnTotal (a b : (tau A).src.Obj)
    (h : ∀ i : Degree, 0 < i.1 →
      Subsingleton ((A.homComplex ((tau A).ι.obj a) ((tau A).ι.obj b)).cx.Cohomology i)) :
    ((tau A).ι.map a b).QuasiIso :=
  inclusion_quasi _ h

private theorem trivialFib_on_smart (f : X ⟶ Y) (hf : trivialFib Cochain f)
    (hy : NonpositiveChain Y) :
    trivialFib Cochain ((show truncate X ⟶ X from inclusion X) ≫ f) := by
  rw [trivialFibrations_chain] at hf ⊢
  rintro i ⟨z, hz⟩ y zd my e
  have mz : z ∈ X.cx.cycles (i+step) :=
    (inclusion X).maps_cycles zd
  have high (h : 0 ≤ i.1) : z = 0 :=
    eq_zero_of_pos X hz (by change 0 < i.1+1; omega) mz.1
  by_cases hi : 0 < i.1
  · refine ⟨0, zero_mem _, ?_, ?_⟩
    · exact f.map_zero.trans (hy _ hi _ my).symm
    · rw [map_zero]
      exact Subtype.ext (high hi.le).symm
  obtain ⟨x, mx, fx, dx⟩ := hf i z y mz my e
  have hm : x ∈ truncatedSpace X := by
    rcases (not_lt.mp hi).lt_or_eq with h | h
    · exact mem_of_neg X h mx
    exact mem_of_cycle_nonpos X h.le ⟨mx, dx.trans (high h.ge)⟩
  exact ⟨⟨x, hm⟩, mem_grade X mx, fx, Subtype.ext dx⟩

theorem trivialFib_tau (f : A ⟶ B) (hf : trivialFib DG.DGCat f) (h : NonpositiveCategory B) :
    trivialFib DG.DGCat ((tau A).ι ≫ f) := by
  rw [DGCat.trivialFib_iff] at hf ⊢
  exact ⟨hf.1, fun a b => trivialFib_on_smart _ (hf.2 a b) (h _ _)⟩

end

end OAI.CategoryTheory.StrictBar.Truncation

/-! ## Cutting tests -/

namespace OAI.CategoryTheory.StrictBar.Truncation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory Category
open DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {x y : J}

theorem regroup (x : J) :
    ∀ {ab c : J} {i : x ⟶ ab} {k : x ⟶ c}, Cuts i k →
      ∀ {a b : J} {p : ab ⟶ a} {q : ab ⟶ b}, Cuts p q →
      ∃ (bc : J) (l : x ⟶ a) (j : x ⟶ bc) (r : bc ⟶ b) (s : bc ⟶ c),
        Cuts l j ∧ Cuts r s ∧ i ≫ p = l ∧ i ≫ q = j ≫ r ∧ j ≫ s = k := by
  induction x using SubsetProbe.induction with
  | step I P =>
    refine @SubsetProbe.cutCases _ _ _ _ _ P Set.univ _ ?_
    intro ab c h
    refine @SubsetProbe.cutCases _ _ _ _ _ P ab _ ?_
    intro a b g

    obtain ⟨d, e⟩ : DisjointUnion Set.univ a (b ∪ c) ∧ DisjointUnion (b ∪ c) b c := by
      generalize Set.univ (α := I) = x at h ⊢
      obtain ⟨dh, rfl⟩ := h
      obtain ⟨dg, rfl⟩ := g
      rw [Set.disjoint_union_left] at dh
      exact ⟨⟨Set.disjoint_union_right.mpr ⟨dg, dh.1⟩, (Set.union_assoc ..).symm⟩, ⟨dh.2, rfl⟩⟩
    exact ⟨_, _, _, _, _, P.cuts d, P.cuts e, P.proj_comp ..,
      (P.proj_comp ..).trans (P.proj_comp ..).symm, P.proj_comp ..⟩

variable {A B C D W : DG.DGCat}

def FactorsOnLeft (u : W ⟶ A ⊗ B) : Prop :=
  FactorsVia u ((tau A).ι ▷ B)

theorem factorsOnLeft_of_present {u : W ⟶ A ⊗ B}
    (v : W ⟶ C ⊗ D) (l : C ⟶ A) (r : D ⟶ B)
    (e : u = v ≫ (l ⊗ₘ r)) (h : NonpositiveCategory C) : FactorsOnLeft u := by
  obtain ⟨l', rfl⟩ := h.factorsVia l
  refine ⟨v ≫ C ◁ r ≫ l' ▷ B, ?_⟩
  rw [e, tensorHom_def', comp_whiskerRight, assoc, assoc]

theorem FactorsOnLeft.post {u : W ⟶ A ⊗ B} (h : FactorsOnLeft u)
    (l : A ⟶ C) (r : B ⟶ D) : FactorsOnLeft (u ≫ (l ⊗ₘ r)) := by
  obtain ⟨v, rfl⟩ := h
  refine factorsOnLeft_of_present v ((tau A).ι ≫ l) r ?_ (nonpositiveCategory_tau A)
  rw [tensorHom_def, tensorHom_def, comp_whiskerRight, assoc, assoc]

theorem NonpositiveCategory.factorsOnLeft (h : NonpositiveCategory A) (u : W ⟶ A ⊗ B) :
    FactorsOnLeft u :=
  factorsOnLeft_of_present u (𝟙 _) (𝟙 _) (by simp) h

theorem factorsOnLeft_blank_right (i : B ≅ 𝟙_ DG.DGCat)
    (u : W ⟶ A ⊗ B) (h : NonpositiveCategory W) : FactorsOnLeft u := by
  let l := u ≫ A ◁ i.hom ≫ (ρ_ A).hom
  refine factorsOnLeft_of_present (ρ_ W).inv l i.inv ?_ h
  rw [tensorHom_def, ← rightUnitor_inv_naturality_assoc]
  unfold l
  rw [assoc, assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, comp_id]

theorem FactorsVia.refl (v : B ⟶ A) : FactorsVia v v :=
  ⟨𝟙 _, id_comp _⟩

theorem factorsVia_id_iso (v : B ⟶ A) [Mono v] (h : FactorsVia (𝟙 A) v) : IsIso v :=
  let ⟨g, hg⟩ := h
  ⟨g, (cancel_mono v).mp (by rw [assoc, hg, comp_id, id_comp]), hg⟩

structure Pattern (J : Type u) [Category.{v} J] [HasProjections J] where
  has : J → Prop
  back : ∀ {x y} {f : x ⟶ y}, Active f → has y → has x
  restrict : ∀ {x y} {p : x ⟶ y}, Projects p → has x → has y

variable (P : Pattern J) (F : SplitDiagram J DG.DGCat)

structure TestCut (x : J) where
  a : J
  b : J
  p : x ⟶ a
  q : x ⟶ b
  cut : Cuts p q
  ha : P.has a

def cutTests (t : TestCut P x) : RestrictionTest (F.obj x) where
  tgt := _
  f := F.split t.cut
  inclusion := (tau (F.obj t.a)).tensor (Inclusion.full (F.obj t.b))

def truncatedAt (x : J) : Inclusion (F.obj x) :=
  simultaneousRestriction (cutTests P F)

theorem factorsVia_truncatedAt (u : W ⟶ F.obj x) :
    FactorsVia u (truncatedAt P F x).ι ↔
    ∀ {a b} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q),
      P.has a → FactorsOnLeft (u ≫ F.split c) :=
  (factorsVia_simultaneousRestriction (cutTests P F) u).trans
    ⟨fun h _ _ _ _ c ha => h ⟨_, _, _, _, c, ha⟩, fun h t => h t.cut t.ha⟩

theorem truncatedAt_factors {a b} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (ha : P.has a) :
    FactorsOnLeft ((truncatedAt P F x).ι ≫ F.split c) :=
  (factorsVia_truncatedAt P F _).mp (.refl _) c ha

theorem truncatedAt_active {f : x ⟶ y} (hf : Active f) :
    FactorsVia ((truncatedAt P F x).ι ≫ F.map hf) (truncatedAt P F y).ι := by
  rw [factorsVia_truncatedAt]
  intro a b p q c ha
  let L : (PreservesSlots.id J).LiftedProjection hf c.fst := default
  let R : (PreservesSlots.id J).LiftedProjection hf c.snd := default
  rw [assoc, F.natural (L.cuts R c) c hf L.active R.active L.w.symm R.w.symm, ← assoc]
  exact (truncatedAt_factors P F _ (P.back L.active ha)).post _ _

private theorem double
    {ab c} {i : x ⟶ ab} {k : x ⟶ c} (h : Cuts i k)
    {a b} {p : ab ⟶ a} {q : ab ⟶ b} (g : Cuts p q)
    (ha : P.has a) :
    FactorsVia
      (((truncatedAt P F x).ι ≫ F.split h) ≫ F.split g ▷ F.obj c)
      (((tau (F.obj a)).ι ▷ F.obj b) ▷ F.obj c) := by
  obtain ⟨bc, l, j, r, s, h', g', e₁, e₂, e₃⟩ := regroup x h g
  obtain ⟨u, hu⟩ := truncatedAt_factors P F h' ha
  refine ⟨u ≫ _ ◁ F.split g' ≫ (α_ _ _ _).inv, ?_⟩
  rw [assoc, assoc, ← associator_inv_naturality_left,
    whisker_exchange_assoc, ← assoc, hu, assoc, assoc,
    ← F.coassoc_assoc g g' h h' e₁ e₂ e₃, Iso.hom_inv_id, comp_id]

theorem truncatedAt_split {a b} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) :
    FactorsVia ((truncatedAt P F x).ι ≫ F.split c)
      ((truncatedAt P F a).ι ⊗ₘ (truncatedAt P F b).ι) := by
  refine factorsVia_tensor_simultaneousRestriction (cutTests P F) (cutTests P F) _
    (fun t => double P F c t.cut t.ha) (fun t => ?_)
  rw [assoc (truncatedAt P F x).ι, ← F.flip]
  exact double P F c.flip t.cut t.ha

theorem nonpositiveCategory_blank (hx : IsEmpty (Slot x)) : NonpositiveCategory (F.obj x) :=
  nonpositiveCategory_unit.mono (F.unit hx).hom

theorem truncatedAt_nonpositiveCategory (hx : P.has x) :
    NonpositiveCategory (truncatedAt P F x).src := by
  obtain ⟨e, p, hp, hem⟩ := HasProjections.proj_exists x ∅
  have he := (HasProjections.proj_inert hp).isEmpty_iff.mpr hem
  have c : Cuts p (𝟙 x) := ⟨hp, proj_id _, by rw [live_id, hem, Set.compl_empty]⟩
  have : Mono (F.split c ≫ (F.unit he).hom ▷ F.obj x) := by
    rw [F.cons c rfl]
    infer_instance
  have := mono_of_mono (F.split c) ((F.unit he).hom ▷ F.obj x)
  have := (truncatedAt P F x).mono
  obtain ⟨u, hu⟩ := truncatedAt_factors P F c.flip hx
  have : Mono (u ≫ (tau (F.obj x)).ι ▷ F.obj e) := by
    rw [hu, F.flip c]
    infer_instance
  have := mono_of_mono u ((tau (F.obj x)).ι ▷ F.obj e)
  exact ((nonpositiveCategory_tau _).tensor (nonpositiveCategory_blank F he)).mono u

theorem truncatedAt_sites
    (h : ∀ {a} {p : x ⟶ a}, Projects p → P.has a → IsEmpty (Slot a)) :
    IsIso (truncatedAt P F x).ι := by
  have := (truncatedAt P F x).mono
  apply factorsVia_id_iso
  rw [factorsVia_truncatedAt]
  intro a b p q c ha
  exact (nonpositiveCategory_blank F (h c.fst ha)).factorsOnLeft _

theorem truncatedAt_blank (hx : IsEmpty (Slot x)) : IsIso (truncatedAt P F x).ι := by
  apply truncatedAt_sites
  intro a p hp _
  rw [← arity_eq_zero]
  exact Nat.eq_zero_of_le_zero ((HasProjections.proj_inert hp).arity_le.trans
    (arity_eq_zero.mpr hx).le)

theorem factorsVia_proper (u : W ⟶ F.obj x)
    (high : P.has x → NonpositiveCategory W)
    (pass : ∀ {a b} {p : x ⟶ a} {q : x ⟶ b} (c : ProperCuts p q),
      P.has a → FactorsOnLeft (u ≫ F.split c.toCuts)) :
    FactorsVia u (truncatedAt P F x).ι := by
  rw [factorsVia_truncatedAt]
  intro a b p q c ha
  rcases Nat.eq_zero_or_pos (arity a) with left | left
  · exact (nonpositiveCategory_blank F (arity_eq_zero.mp left)).factorsOnLeft _
  rcases Nat.eq_zero_or_pos (arity b) with right | right
  · have hb := arity_eq_zero.mp right
    have act : Active p := by
      rw [active_iff_live, c.flip.compl, (HasProjections.proj_inert c.snd).isEmpty_iff.mp hb,
        Set.compl_empty]
    exact factorsOnLeft_blank_right (F.unit hb) _ (high (P.back act ha))
  exact pass ⟨c, left, right⟩ ha

theorem truncatedAt_unary (hx : P.has x) (hn : arity x ≤ 1) :
    ∃ e : (truncatedAt P F x).src ≅ (tau (F.obj x)).src,
      e.hom ≫ (tau (F.obj x)).ι = (truncatedAt P F x).ι := by
  obtain ⟨f, hf⟩ := (truncatedAt_nonpositiveCategory P F hx).factorsVia (truncatedAt P F x).ι
  have rev : FactorsVia (tau (F.obj x)).ι (truncatedAt P F x).ι := by
    apply factorsVia_proper P F _ (fun _ => nonpositiveCategory_tau _)
    intro a b p q c
    have := c.left
    have := c.right
    have := c.toCuts.arity
    omega
  obtain ⟨g, hg⟩ := rev
  have := (truncatedAt P F x).mono
  have := (tau (F.obj x)).mono
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono (truncatedAt P F x).ι, assoc, hg, hf, id_comp]
  · rw [← cancel_mono (tau (F.obj x)).ι, assoc, hf, hg, id_comp]

theorem truncatedAt_largest
    {K : Type*} [Category* K] [HasProjections K]
    {R : K ⥤ J} (h : PreservesSlots R) {X : SplitDiagram K DG.DGCat}
    (low : ∀ a, P.has (R.obj a) → NonpositiveCategory (X.obj a))
    (f : X ⟶ h.toPreservesCuts.pullObj F) (w : K) :
    FactorsVia (f.app w) (truncatedAt P F (R.obj w)).ι := by
  apply (factorsVia_truncatedAt P F (x := R.obj w) (f.app w)).mpr
  intro a b p q c ha
  let L : h.LiftedProjection (Active.id _) c.fst := default
  let R' : h.LiftedProjection (Active.id _) c.snd := default
  have d := L.cuts R' c
  have e := F.natural (h.cuts d) c (Active.id _) L.active R'.active L.w.symm R'.w.symm
  rw [F.map_id, id_comp] at e
  rw [e, ← assoc]
  apply FactorsOnLeft.post
  exact factorsOnLeft_of_present _ _ _ (f.split d) (low _ (P.back L.active ha))

end

end OAI.CategoryTheory.StrictBar.Truncation

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Truncation
open _root_.CategoryTheory MonoidalCategory Category
open DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {x y : J}

open Limits

variable (P : Pattern J) (F : SplitDiagram J DG.DGCat)

def sub : Subdiagram F where
  obj x := (truncatedAt P F x).src
  ι x := (truncatedAt P F x).ι
  mono x := (truncatedAt P F x).mono
  blank _ := truncatedAt_blank P F
  active := truncatedAt_active P F
  split := truncatedAt_split P F

abbrev truncatedDiagram := (sub P F).raw

abbrev inc : truncatedDiagram P F ⟶ F := (sub P F).hom

theorem objectwiseMono : ObjectwiseMono (inc P F) := (sub P F).objectwiseMono

theorem nonpositiveCategory (hx : P.has x) : NonpositiveCategory ((truncatedDiagram P F).obj x) :=
  truncatedAt_nonpositiveCategory P F hx

private theorem trivialFib_comp_of_inclusion
    {A B Y : DG.DGCat} (p : Prop) (gap : A ⟶ B) [Mono gap] (q : B ⟶ Y)
    (a : p → NonpositiveCategory A) (y : p → NonpositiveCategory Y)
    (coreflect : ∀ (W : DG.DGCat), (p → NonpositiveCategory W) → ∀ u : W ⟶ B, FactorsVia u gap)
    (h : trivialFib DG.DGCat q) :
    trivialFib DG.DGCat (gap ≫ q) := by
  by_cases hp : p
  · obtain ⟨f, hf⟩ := (a hp).factorsVia gap
    obtain ⟨g, hg⟩ := coreflect _ (fun _ => nonpositiveCategory_tau B) (tau B).ι
    have := (tau B).mono
    have : IsIso f := by
      refine ⟨g, ?_, ?_⟩
      · rw [← cancel_mono gap, assoc, hg, hf, id_comp]
      · rw [← cancel_mono (tau B).ι, assoc, hf, hg, id_comp]
    rw [← hf, assoc, (trivialFib DG.DGCat).cancel_left_of_respectsIso]
    exact trivialFib_tau q h (y hp)
  · have := factorsVia_id_iso gap (coreflect B (fun e => (hp e).elim) _)
    rwa [(trivialFib DG.DGCat).cancel_left_of_respectsIso]

section
variable (S : MatchingObject x DG.DGCat)

theorem nonpositiveCategory_target (hx : P.has x) :
    NonpositiveCategory (S.matching.obj (truncatedDiagram P F)) := by
  apply nonpositiveCategory_of_detect
  intro D f g h
  refine S.hom_ext fun c => h ?_ ((S.cone _).val c)
  exact (nonpositiveCategory P F (P.restrict c.fst hx)).tensor (nonpositiveCategory P F
      (P.restrict c.snd hx))

theorem matching_mono : Mono (S.matching.map (inc P F)) where
  right_cancellation f g e := by
    apply S.hom_ext
    intro a b p q c
    have := objectwiseMono P F a
    have := objectwiseMono P F b
    have := tensor_mono ((inc P F).app a) ((inc P F).app b)
    rw [← cancel_mono ((inc P F).app a ⊗ₘ (inc P F).app b),
      assoc, assoc, ← S.map_val, ← assoc, e, assoc]

theorem factorsVia_inclusion
    (W : DG.DGCat) (hm : P.has x → NonpositiveCategory W)
    (u : W ⟶ pullback (S.matching.map (inc P F)) (S.comparison F)) :
    FactorsVia u (S.relativeMap (inc P F)) := by
  have := matching_mono P F S
  suffices FactorsVia (u ≫ pullback.snd ..) ((inc P F).app x) by
    obtain ⟨g, hg⟩ := this
    refine ⟨g, (cancel_mono (pullback.snd ..)).mp ?_⟩
    rw [assoc, MatchingObject.relativeMap, pullback.lift_snd, hg]
  apply factorsVia_proper P F _ hm
  intro a b p q c ha
  refine factorsOnLeft_of_present (u ≫ pullback.fst .. ≫ (S.cone (truncatedDiagram P F)).val c)
    ((inc P F).app a) ((inc P F).app b) ?_ (nonpositiveCategory P F ha)
  rw [assoc, assoc, assoc, ← S.map_val, pullback.condition_assoc, S.comparison_val]

theorem tip_trivialFib (h : trivialFib DG.DGCat (S.comparison F)) :
    trivialFib DG.DGCat (S.comparison (truncatedDiagram P F)) := by
  have : Mono (S.relativeMap (inc P F) ≫ pullback.snd ..) := by
    rw [MatchingObject.relativeMap, pullback.lift_snd]
    exact objectwiseMono P F x
  have := mono_of_mono (S.relativeMap (inc P F)) (pullback.snd ..)
  rw [show S.comparison (truncatedDiagram P F) = S.relativeMap (inc P F) ≫ pullback.fst .. from
    (pullback.lift_fst ..).symm]
  apply trivialFib_comp_of_inclusion (P.has x) _ _ (nonpositiveCategory P F)
    (nonpositiveCategory_target P F S)
    (factorsVia_inclusion P F S)
  rw [← (cof DG.DGCat).rlp_eq_of_wfs (trivialFib DG.DGCat)] at h ⊢
  exact MorphismProperty.pullback_fst _ _ h

end

theorem sharp (hf : F.AcyclicMatching) : (truncatedDiagram P F).AcyclicMatching :=
  fun _ _ q x hx => tip_trivialFib P F (q.matchingObject DG.DGCat x) (hf q hx)

theorem largest {R : J ⥤ J} (h : PreservesSlots R) {X : SplitDiagram J DG.DGCat}
    (low : ∀ a, P.has (R.obj a) → NonpositiveCategory (X.obj a))
    (f : X ⟶ (h.toPreservesCuts.pull DG.DGCat).obj F) :
    ∃ g, g ≫ (h.toPreservesCuts.pull DG.DGCat).map (inc P F) = f := by
  have t : ObjectwiseMono ((h.toPreservesCuts.pull DG.DGCat).map (inc P F)) :=
    fun _ => objectwiseMono P F _
  exact t.lift f (truncatedAt_largest P F h low f)

private theorem twist {C : Type*} [Category* C] (t : InvolutionData C)
    {A B X : C} (i : A ⟶ B) (f : X ⟶ t.R.obj B)
    (lift : ∀ u : t.R.obj X ⟶ B, ∃ v, v ≫ i = u) :
    ∃ g, g ≫ t.R.map i = f := by
  obtain ⟨v, hv⟩ := lift (t.R.map f ≫ inv (t.step B))
  refine ⟨t.step X ≫ t.R.map v, ?_⟩
  rw [assoc, ← t.R.map_comp, hv, t.R.map_comp, t.R.map_inv,
    ← t.natural_assoc, ← t.map_step, IsIso.hom_inv_id, comp_id]

theorem largest_mirrorExtension {R : J ⥤ J} (h : PreservesSlots R) {X : SplitDiagram J DG.DGCat}
    (low : ∀ a, P.has (R.obj a) → NonpositiveCategory (X.obj a))
    (f : X ⟶ (oppositePullback h.toPreservesCuts).obj F) :
    ∃ g, g ≫ (oppositePullback h.toPreservesCuts).map (inc P F) = f := by
  let t : InvolutionData (SplitDiagram J DG.DGCat) :=
    (MonoidalInvolution.ofIso DGCat.opp DGCat.oppSquare (fun _ => rfl)).diagramInvolution ⟨𝟭 J, PreservesCuts.id J, rfl⟩
  exact twist t ((h.toPreservesCuts.pull DG.DGCat).map (inc P F)) f
    (largest P F h (X := t.R.obj X) (fun a ha b c => low a ha c b))

open BigradedDG OAI.Algebra.BigradedComplex
attribute [local instance] DGCat.relativeDK

theorem ff_unary (hx : P.has x) (hn : arity x ≤ 1) :
    ∀ a b, ConcentratedCohomology ((F.obj x).homComplex (((inc P F).app x).obj a)
        (((inc P F).app x).obj b)) →
      (((inc P F).app x).map a b).QuasiIso := by
  obtain ⟨e, he⟩ := truncatedAt_unary P F hx hn
  change _ = (inc P F).app x at he
  rw [← he]
  intro a b hp
  have dk : DGCat.DKEquivalence e.hom := WeakEq.iso e.hom
  refine CochainMap.quasiIso_comp _ _ (dk.1 a b) (tau_quasiIsoOnTotal _ _ ?_)
  intro i hi
  refine ⟨fun u v => (Cochain.asGrade _ i).injective (Subtype.ext ?_)⟩
  exact (hp i hi.ne' _ (Subtype.property _)).trans (hp i hi.ne' _ (Subtype.property _)).symm

end Truncation

open _root_.CategoryTheory
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape
open Truncation

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

private def strandPattern : Pattern (TotalContext C) where
  has := StrandsOnly
  back a h := StrandsOnly.pre h a
  restrict r h := StrandsOnly.proj h r

/-- Truncation stage for strict bar. -/
def truncate (F : SplitDiagram (TotalContext C) DG.DGCat) : TruncationDiagram F where
  raw := truncatedDiagram strandPattern F
  ι := inc strandPattern F
  mono := objectwiseMono strandPattern F
  nonpositiveStrands _ hx := nonpositiveCategory strandPattern F hx
  sharp := Truncation.sharp strandPattern F
  sites x hx := by
    apply truncatedAt_sites strandPattern F
    intro a p r ha
    exact ⟨fun i => (SitesOnly.proj hx r i) (ha i)⟩
  strandSlots c hc := by
    apply ff_unary strandPattern F
    · exact fun _ => hc
    · change Nat.card (Fin 1) ≤ 1
      simp
  universal h f := largest strandPattern F (PreservesSlots.id _) h f
  universal_mirrorExtension s hs _ h f := by
    refine largest_mirrorExtension strandPattern F s.strictOnSlots.preservesSlots ?_ f
    intro a ha
    apply h a
    intro i
    exact mirror_strand_iff.mp ((portShape_flip s hs a i).symm.trans (ha i))

end

end OAI.CategoryTheory.StrictBar
