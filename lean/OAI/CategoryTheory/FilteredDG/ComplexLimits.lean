import OAI.CategoryTheory.DG.Chains.Exactness
import OAI.CategoryTheory.FilteredDG.Convolution

/-!
The limit consists of finite sums of homogeneous elements whose projections lie in a common
filtration stage.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}

structure FilteredComplex where
  underlying : Cochain
  filtration : WeightFiltration underlying

namespace FilteredComplex

variable {A B C : FilteredComplex}

structure Map (A B : FilteredComplex) where
  underlying : A.underlying ⟶ B.underlying
  filteredMap : PreservesFiltration A.filtration B.filtration underlying

lemma Map.ext {f g : Map A B} (e : f.underlying = g.underlying) : f = g := by
  cases f; cases g; cases e; rfl

instance : Category FilteredComplex where
  Hom := Map
  id _ := ⟨𝟙 _, PreservesFiltration.id _⟩
  comp f g := ⟨f.underlying ≫ g.underlying, f.filteredMap.comp g.filteredMap⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma hom_ext {f g : A ⟶ B} (e : f.underlying = g.underlying) : f = g := Map.ext e

lemma val_ext {f g : A ⟶ B} (e : ∀ x, f.underlying x = g.underlying x) : f = g :=
  hom_ext (DFunLike.ext _ _ e)

lemma congr_val {f g : A ⟶ B} (e : f = g) (x) : f.underlying x = g.underlying x := by
  cases e; rfl

def total : FilteredComplex ⥤ Cochain where
  obj := FilteredComplex.underlying
  map f := f.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

instance : total.Faithful := ⟨hom_ext⟩

structure NaturalPiece where
  piece (A : FilteredComplex) : Subcomplex A.underlying
  mem : ∀ {A B : FilteredComplex} (f : A ⟶ B) x, x ∈ (piece A).σ → f.underlying x ∈ (piece B).σ

abbrev NaturalPiece.pieceFunctor (s : NaturalPiece) : FilteredComplex ⥤ Cochain where
  obj A := (s.piece A).S
  map f := DGCat.Subcomplexes.submap _ _ f.underlying (s.mem f)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev NaturalPiece.inc (s : NaturalPiece) : s.pieceFunctor ⟶ total where
  app A := (s.piece A).inclusion
  naturality _ _ _ := rfl

abbrev stageNaturalPiece (n : ℕ) : NaturalPiece where
  piece A := A.filtration.stage n
  mem f _ h := f.filteredMap.mem h

abbrev weightNaturalPiece (w : Weight) : NaturalPiece where
  piece A := A.filtration.weight w
  mem f _ h := f.filteredMap.eigenspace h

abbrev pieceNaturalPiece (n : ℕ) (w : Weight) : NaturalPiece where
  piece A := A.filtration.piece n w
  mem f _ h := ⟨f.filteredMap.mem h.1, f.filteredMap.eigenspace h.2⟩

def stage (n : ℕ) := (stageNaturalPiece n).pieceFunctor

def weight (w : Weight) := (weightNaturalPiece w).pieceFunctor

def piece (n : ℕ) (w : Weight) := (pieceNaturalPiece n w).pieceFunctor

instance underlying_iso (f : A ⟶ B) [IsIso f] : IsIso f.underlying :=
  inferInstanceAs (IsIso (total.map f))

end FilteredComplex

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredComplex

open MonoidalCategory

variable {A B C D : FilteredComplex}

abbrev onIso (e : A.underlying ≅ B.underlying) (h : PreservesFiltration A.filtration B.filtration
      e.hom)
    (k : PreservesFiltration B.filtration A.filtration e.inv) : A ≅ B where
  hom := ⟨_, h⟩
  inv := ⟨_, k⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

abbrev convolution (A B : FilteredComplex) : FilteredComplex :=
  ⟨_, A.filtration.convolution B.filtration⟩

abbrev convolutionMap (f : A ⟶ B) (g : C ⟶ D) : convolution A C ⟶ convolution B D :=
  ⟨_, f.filteredMap.convolution g.filteredMap⟩

instance : MonoidalCategory FilteredComplex where
  tensorObj := convolution
  whiskerLeft A _ _ f := convolutionMap (𝟙 A) f
  whiskerRight := fun f A => convolutionMap f (𝟙 A)
  tensorHom := convolutionMap
  tensorUnit := ⟨_, WeightFiltration.unitFiltration⟩
  associator A B C := onIso (α_ A.underlying B.underlying C.underlying)
    (A.filtration.assoc_convolution B.filtration C.filtration) (A.filtration.assoc_convolution_inv B.filtration C.filtration)
  leftUnitor A := onIso (λ_ A.underlying) A.filtration.left_convolution A.filtration.left_convolution_inv
  rightUnitor A := onIso (ρ_ A.underlying) A.filtration.right_convolution A.filtration.right_convolution_inv
  tensorHom_def f g := hom_ext (tensorHom_def f.underlying g.underlying)
  id_tensorHom_id A B := hom_ext (id_tensorHom_id A.underlying B.underlying)
  tensorHom_comp_tensorHom f g h i := hom_ext (tensorHom_comp_tensorHom f.underlying g.underlying h.underlying i.underlying)
  whiskerLeft_id A B := hom_ext (whiskerLeft_id A.underlying B.underlying)
  id_whiskerRight A B := hom_ext (id_whiskerRight A.underlying B.underlying)
  associator_naturality f g h := hom_ext (associator_naturality f.underlying g.underlying h.underlying)
  leftUnitor_naturality f := hom_ext (leftUnitor_naturality f.underlying)
  rightUnitor_naturality f := hom_ext (rightUnitor_naturality f.underlying)
  pentagon A B C D := hom_ext (pentagon A.underlying B.underlying C.underlying D.underlying)
  triangle A B := hom_ext (triangle A.underlying B.underlying)

open BraidedCategory SymmetricCategory

instance : SymmetricCategory FilteredComplex where
  braiding A B := onIso (β_ A.underlying B.underlying) (A.filtration.braid_convolution B.filtration) (B.filtration.braid_convolution A.filtration)
  braiding_naturality_right A _ _ f := hom_ext (braiding_naturality_right A.underlying f.underlying)
  braiding_naturality_left f A := hom_ext (braiding_naturality_left f.underlying A.underlying)
  hexagon_forward A B C := hom_ext (hexagon_forward A.underlying B.underlying C.underlying)
  hexagon_reverse A B C := hom_ext (hexagon_reverse A.underlying B.underlying C.underlying)
  symmetry A B := hom_ext (symmetry A.underlying B.underlying)

instance : total.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    μIso := fun _ _ => .refl _
    εIso := .refl _
    μIso_hom_natural_left := fun _ _ => rfl
    μIso_hom_natural_right := fun _ _ => rfl
    associativity := fun A B C => Functor.LaxMonoidal.associativity (𝟭 Cochain) A.underlying
      B.underlying C.underlying
    left_unitality := fun A => Functor.LaxMonoidal.left_unitality (𝟭 Cochain) A.underlying
    right_unitality := fun A => Functor.LaxMonoidal.right_unitality (𝟭 Cochain) A.underlying
  }

instance : total.Braided where
  braided _ _ := rfl

/-- Constant flag. -/
abbrev plain : Cochain ⥤ FilteredComplex where
  obj V := ⟨V, WeightFiltration.plain V⟩
  map f := ⟨f, ⟨fun _ => rfl, fun _ _ _ => trivial⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end FilteredComplex

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredComplex.LimitModel

variable {F : J ⥤ FilteredComplex} (s : Cone (F ⋙ total))

def BoundedAt (n : ℕ) (x : s.pt) : Prop :=
  ∀ j, s.π.app j x ∈ (F.obj j).filtration.F n

def HasWeight (w : Weight) (x : s.pt) : Prop :=
  ∀ j, s.π.app j x ∈ (F.obj j).filtration.weightSpace w

def stageSubmodule (n : ℕ) : Submodule ℂ s.pt where
  carrier := {x | BoundedAt s n x}
  zero_mem' j := by rw [map_zero]; exact zero_mem _
  add_mem' hx hy j := by rw [map_add]; exact add_mem (hx j) (hy j)
  smul_mem' a _ hx j := by rw [map_smul]; exact Submodule.smul_mem _ a (hx j)

def weightSubmodule (w : Weight) : Submodule ℂ s.pt where
  carrier := {x | HasWeight s w x}
  zero_mem' j := by rw [map_zero]; exact zero_mem _
  add_mem' hx hy j := by rw [map_add]; exact add_mem (hx j) (hy j)
  smul_mem' a _ hx j := by rw [map_smul]; exact Submodule.smul_mem _ a (hx j)

def hull : Submodule ℂ s.pt :=
  ⨆ p : ℕ × Weight, stageSubmodule s p.1 ⊓ weightSubmodule s p.2

variable {s}

lemma BoundedAt.mem {x : s.pt} {n w} (h : BoundedAt s n x) (g : HasWeight s w x) :
    x ∈ hull s :=
  le_iSup (fun p : ℕ × Weight => stageSubmodule s p.1 ⊓ weightSubmodule s p.2) (n, w) ⟨h, g⟩

lemma BoundedAt.proj {n x} (h : BoundedAt s n x) (i) :
    BoundedAt s n (s.pt.cx.proj i x) := by
  intro j
  rw [show s.π.app j (s.pt.cx.proj i x) = _ from Chains.proj_natural i (s.π.app j) x]
  exact (F.obj j).filtration.stable n i _ (h j)

lemma BoundedAt.diff {n x} (h : BoundedAt s n x) : BoundedAt s n (s.pt.d x) := by
  intro j
  rw [show s.π.app j (s.pt.d x) = _ from (s.π.app j).comm x]
  exact (F.obj j).filtration.diff_mem (h j)

lemma HasWeight.proj {w x} (h : HasWeight s w x) (i) :
    HasWeight s w (s.pt.cx.proj i x) := by
  intro j
  rw [show s.π.app j (s.pt.cx.proj i x) = _ from Chains.proj_natural i (s.π.app j) x]
  exact ((F.obj j).filtration.weight w).graded i _ (h j)

lemma HasWeight.diff {w x} (h : HasWeight s w x) : HasWeight s w (s.pt.d x) := by
  intro j
  rw [show s.π.app j (s.pt.d x) = _ from (s.π.app j).comm x]
  exact ((F.obj j).filtration.weight w).d_mem (h j)

lemma stageSubmodule_mono : Monotone (stageSubmodule s) :=
  fun _ _ h _ hx j => (F.obj j).filtration.F_mono h (hx j)

@[elab_as_elim]
lemma induction {x : s.pt} (hx : x ∈ hull s) {P : s.pt → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (buy : ∀ n w x, BoundedAt s n x → HasWeight s w x → P x) :
    P x :=
  Submodule.iSup_induction _ (motive := P) hx
    (fun p y h => buy p.1 p.2 y h.1 h.2) zero add

lemma bounded {x} (hx : x ∈ hull s) : ∃ n, BoundedAt s n x := by
  refine induction hx ⟨0, (stageSubmodule s 0).zero_mem⟩ ?_ (fun n _ _ b _ => ⟨n, b⟩)
  rintro a b ⟨n, ha⟩ ⟨m, hb⟩
  exact ⟨max n m, (stageSubmodule s _).add_mem (stageSubmodule_mono (le_max_left n m) ha)
    (stageSubmodule_mono (le_max_right n m) hb)⟩

abbrev hullPart (s : Cone (F ⋙ total)) : Subcomplex s.pt where
  σ := hull s
  graded i x hx := by
    refine induction hx ?_ ?_ fun _ _ _ b w => (b.proj i).mem (w.proj i)
    · rw [map_zero]; exact zero_mem _
    · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  d_mem := by
    intro x hx
    refine induction hx ?_ ?_ fun _ _ _ b w => b.diff.mem w.diff
    · rw [map_zero]; exact zero_mem _
    · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb

variable (hs : IsLimit s)

def act (a : total ⟶ total) : s.pt ⟶ s.pt :=
  hs.lift ((Cone.postcompose (Functor.whiskerLeft F a)).obj s)

lemma act_proj (a : total ⟶ total) (j x) :
    s.π.app j (act hs a x) = a.app (F.obj j) (s.π.app j x) :=
  DFunLike.congr_fun (hs.fac ((Cone.postcompose _).obj s) j) x

def gradingEndomorphism : total ⟶ total where
  app A := A.filtration.weightOperator
  naturality _ _ f := DFunLike.ext _ _ fun x => (f.filteredMap.weightOperator x).symm

lemma on_hasWeight {w x} (h : HasWeight s w x) :
    act hs gradingEndomorphism x = eigenvalue w • x := by
  refine Chains.limit_ext hs fun j => ?_
  exact (act_proj ..).trans ((mem_eigenspace.mp (h j)).trans (map_smul _ _ _).symm)

lemma weightOperator_pres {x} (hx : x ∈ hull s) :
    act hs gradingEndomorphism x ∈ hull s := by
  refine induction hx ?_ ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro _ w y b h
    rw [on_hasWeight hs h]
    exact Submodule.smul_mem _ _ (b.mem h)

def weightOperator : (hullPart s).S ⟶ (hullPart s).S :=
  DGCat.Subcomplexes.submap _ _ (act hs gradingEndomorphism) (fun _ => weightOperator_pres hs)

lemma eigenspace_of_hasWeight {w} (x : (hullPart s).S) (h : HasWeight s w x.val) :
    x ∈ eigenspace (weightOperator hs) w :=
  mem_eigenspace.mpr (Subtype.ext (on_hasWeight hs h))

lemma span : (⨆ w, eigenspace (weightOperator hs) w) = ⊤ := by
  let S := ⨆ w, eigenspace (weightOperator hs) w
  have aux {x} (hx : x ∈ hull s) :
      ∃ y ∈ S, y.val = x := by
    refine induction hx ⟨0, zero_mem _, rfl⟩ ?_ ?_
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a+b, S.add_mem ha hb, rfl⟩
    · intro _ w z b h
      exact ⟨⟨z, b.mem h⟩, le_iSup (eigenspace (weightOperator hs)) w
          (eigenspace_of_hasWeight hs _ h), rfl⟩
  exact top_unique fun x _ => by
    obtain ⟨y, hy, e⟩ := aux x.property
    rwa [← show y = x from Subtype.ext e]

abbrev filtration : WeightFiltration (hullPart s).S where
  weightOperator := weightOperator hs
  span := span hs
  F n := Submodule.comap (hull s).subtype (stageSubmodule s n)
  F_mono := fun _ _ h => Submodule.comap_mono (stageSubmodule_mono h)
  exhaustive x := bounded x.property
  stable := by
    intro n i x h
    exact BoundedAt.proj h i
  diff_mem := fun _ _ h => BoundedAt.diff h
  weightOperator_mem := by
    intro n x h j
    change s.π.app j (act hs gradingEndomorphism x.val) ∈ _
    rw [act_proj]
    exact (F.obj j).filtration.weightOperator_mem (h j)

abbrev hullInc (s : Cone (F ⋙ total)) : (hullPart s).S ⟶ s.pt :=
  (hullPart s).inclusion

abbrev cone : Cone F where
  pt := ⟨_, filtration hs⟩
  π := {
    app := fun j => {
      underlying := hullInc s ≫ s.π.app j
      filteredMap := ⟨fun x => act_proj hs gradingEndomorphism j x.val, fun _ _ h => h j⟩
    }
    naturality := fun _ _ f => hom_ext
      (congrArg (fun k => hullInc s ≫ k) (s.w f).symm)
  }

lemma ext {x y : (cone hs).pt.underlying}
    (e : ∀ j, ((cone hs).π.app j).underlying x = ((cone hs).π.app j).underlying y) :
    x = y :=
  Subtype.ext (Chains.limit_ext hs e)

variable (t : Cone F)

private abbrev into : t.pt.underlying ⟶ s.pt :=
  hs.lift (total.mapCone t)

private lemma into_proj (j x) : s.π.app j (into hs t x) = (t.π.app j).underlying x :=
  DFunLike.congr_fun (hs.fac (total.mapCone t) j) x

private lemma into_boundedAt {n x} (hx : x ∈ t.pt.filtration.F n) :
    BoundedAt s n (into hs t x) := by
  intro j
  rw [into_proj]
  exact (t.π.app j).filteredMap.mem hx

private lemma into_mem (x : t.pt.underlying) : into hs t x ∈ hull s := by
  induction x using t.pt.filtration.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | weight w x h =>
    obtain ⟨_, b⟩ := t.pt.filtration.exhaustive x
    refine (into_boundedAt hs t b).mem (w := w) ?_
    intro j
    rw [into_proj]
    exact (t.π.app j).filteredMap.eigenspace h

abbrev lift : t.pt ⟶ (cone hs).pt where
  underlying := DGCat.Subcomplexes.into _ (into hs t) (into_mem hs t)
  filteredMap := {
    mem := fun _ _ h => into_boundedAt hs t h
    weightOperator := by
      intro x
      apply Subtype.ext
      change into hs t _ = act hs gradingEndomorphism (into hs t x)
      refine Chains.limit_ext hs fun j => ?_
      rw [into_proj, act_proj, into_proj]
      exact (t.π.app j).filteredMap.weightOperator x
  }

def isLimit : IsLimit (cone hs) where
  lift := lift hs
  fac t j := val_ext (into_proj hs t j)
  uniq t _ hm := val_ext fun x => ext hs fun j =>
    (congr_val (hm j) x).trans (into_proj hs t j x).symm

def model (F : J ⥤ FilteredComplex) : LimitCone F :=
  ⟨_, isLimit (limit.isLimit (F ⋙ total))⟩

end FilteredComplex.LimitModel

instance : HasLimitsOfSize.{0, 0} FilteredComplex :=
  ⟨fun {_} _ => ⟨fun {F} => ⟨⟨FilteredComplex.LimitModel.model F⟩⟩⟩⟩

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredComplex

open LimitModel

variable {F : J ⥤ FilteredComplex} {c : Cone F} (hc : IsLimit c)

include hc

lemma joint {x y : c.pt.underlying}
    (h : ∀ j, (c.π.app j).underlying x = (c.π.app j).underlying y) : x = y := by
  let hs := limit.isLimit (F ⋙ total)
  let e := hc.conePointUniqueUpToIso (isLimit hs)
  have inj := ((Chains.iso_iff e.hom.underlying).mp inferInstance).1
  refine inj (LimitModel.ext hs fun j => ?_)
  exact (congr_val (hc.conePointUniqueUpToIso_hom_comp (isLimit hs) j) x).trans
    ((h j).trans (congr_val (hc.conePointUniqueUpToIso_hom_comp (isLimit hs) j) y).symm)

lemma limit_mem {x : c.pt.underlying} {n} :
    x ∈ c.pt.filtration.F n ↔ ∀ j, (c.π.app j).underlying x ∈ (F.obj j).filtration.F n := by
  refine ⟨fun h j => (c.π.app j).filteredMap.mem h, fun h => ?_⟩
  let hs := limit.isLimit (F ⋙ total)
  let e := hc.conePointUniqueUpToIso (isLimit hs)
  have e' : e.inv.underlying (e.hom.underlying x) = x := congr_val e.hom_inv_id x
  rw [← e']
  apply e.inv.filteredMap.mem
  intro j
  exact (congr_val (hc.conePointUniqueUpToIso_hom_comp (isLimit hs) j) x).symm ▸ h j

lemma limit_eigenspace {x : c.pt.underlying} {w} :
    x ∈ c.pt.filtration.weightSpace w ↔ ∀ j, (c.π.app j).underlying x ∈
      (F.obj j).filtration.weightSpace w := by
  refine ⟨fun h j => (c.π.app j).filteredMap.eigenspace h, fun h => ?_⟩
  refine mem_eigenspace.mpr (joint hc fun j => ?_)
  exact ((c.π.app j).filteredMap.weightOperator _).trans ((mem_eigenspace.mp (h j)).trans
      (map_smul _ _ _).symm)

lemma limit_fits (d : GradingBounds) (h : ∀ j, (F.obj j).filtration.Fits d) :
    c.pt.filtration.Fits d where
  mask w hw := by
    refine bot_unique fun x hx => joint hc fun j => ?_
    rw [map_zero]
    exact ((h j).mask w hw ▸ (limit_eigenspace hc).mp hx j :
      (c.π.app j).underlying x ∈ (⊥ : Submodule ℂ (F.obj j).underlying))
  cut n hn := by
    refine top_unique fun x _ => (limit_mem hc).mpr fun j => ?_
    rw [(h j).cut n hn]; trivial

omit hc

namespace LimitModel

variable {s : Cone (F ⋙ total)} (hs : IsLimit s)

def naturalPieceLimit (t : NaturalPiece)
    (mem : ∀ x, (∀ j, ((cone hs).π.app j).underlying x ∈ (t.piece (F.obj j)).σ) →
      x ∈ (t.piece (cone hs).pt).σ)
    (small : ∀ x, (∀ j, s.π.app j x ∈ (t.piece (F.obj j)).σ) → x ∈ hull s) :
    IsLimit (t.pieceFunctor.mapCone (cone hs)) := by
  let a := Cone.postcompose (Functor.whiskerLeft F t.inc)
  let f (v : Cone (F ⋙ t.pieceFunctor)) : v.pt ⟶ s.pt := hs.lift (a.obj v)
  have e (v j x) : s.π.app j (f v x) = (v.π.app j x).val :=
    DFunLike.congr_fun (hs.fac (a.obj v) j) x
  have lands (v x j) : s.π.app j (f v x) ∈ (t.piece (F.obj j)).σ := by
    rw [e]; exact (v.π.app j x).property
  let g (v) := DGCat.Subcomplexes.into (hullPart s) (f v)
    (fun x => small _ (lands v x))

  refine ⟨fun v => DGCat.Subcomplexes.into (t.piece _) (g v) (fun x => mem _ (lands v x)),
    fun v j => DFunLike.ext _ _ (fun x => Subtype.ext (e v j x)), ?_⟩
  intro v m hm
  refine DFunLike.ext _ _ fun x => Subtype.ext (LimitModel.ext hs fun j => ?_)
  exact (congrArg Subtype.val (DFunLike.congr_fun (hm j) x)).trans (e v j x).symm

end LimitModel

instance piece_limits (n : ℕ) (w : Weight) :
    PreservesLimitsOfSize.{0, 0} (piece n w) := by
  refine ⟨fun {_} _ => ⟨fun {F} => ?_⟩⟩
  let hs := limit.isLimit (F ⋙ total)
  refine preservesLimit_of_preserves_limit_cone (isLimit hs)
    (naturalPieceLimit hs (pieceNaturalPiece n w) ?_ ?_)
  · intro x hx
    exact ⟨fun j => (hx j).1, eigenspace_of_hasWeight hs _ (fun j => (hx j).2)⟩
  · intro x hx
    exact BoundedAt.mem (n := n) (w := w) (fun j => (hx j).1) (fun j => (hx j).2)

namespace LimitModel

variable {s : Cone (F ⋙ total)} (hs : IsLimit s)

def projector (w : Weight) : total ⟶ total where
  app A := A.filtration.projector w
  naturality _ _ f := DFunLike.ext _ _ fun x => f.filteredMap.component w x

variable [Finite J]

lemma all_bounded (x : s.pt) : ∃ n, BoundedAt s n x := by
  let := Fintype.ofFinite J
  choose n hn using (fun j => (F.obj j).filtration.exhaustive (s.π.app j x))
  exact ⟨Finset.univ.sup n, fun j =>
    (F.obj j).filtration.F_mono (Finset.le_sup (f := n) (Finset.mem_univ j)) (hn j)⟩

include hs

lemma all_mem (x : s.pt) : x ∈ hull s := by
  let := Fintype.ofFinite J
  choose t ht using (fun j => (F.obj j).filtration.component_total (s.π.app j x))
  let S := Finset.univ.biUnion t
  have e : ∑ w ∈ S, act hs (projector w) x = x := by
    refine Chains.limit_ext hs fun j => ?_
    exact (map_sum _ _ _).trans ((Finset.sum_congr rfl (fun w _ => act_proj hs
            (projector w) j x)).trans
      (ht j S (fun _ hw => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hw⟩)))
  rw [← e]
  refine Submodule.sum_mem _ fun w _ => ?_
  obtain ⟨_, h⟩ := all_bounded (act hs (projector w) x)
  refine h.mem (w := w) fun j => ?_
  rw [act_proj]
  exact (F.obj j).filtration.component_mem w _

def totalLimit : IsLimit (total.mapCone (cone hs)) := by
  have : IsIso (hullInc s) :=
    (Chains.iso_iff _).mpr ⟨Subtype.val_injective, fun x => ⟨⟨x, all_mem hs x⟩, rfl⟩⟩
  exact hs.ofIsoLimit (Cone.ext (asIso (hullInc s)) (fun _ => rfl)).symm

end LimitModel

instance : PreservesFiniteLimits total :=
  ⟨fun _ _ _ => ⟨fun {F} => preservesLimit_of_preserves_limit_cone
    (isLimit (limit.isLimit (F ⋙ total))) (totalLimit _)⟩⟩

instance (n : ℕ) : PreservesFiniteLimits (stage n) := by
  refine ⟨fun _ _ _ => ⟨fun {F} => ?_⟩⟩
  let hs := limit.isLimit (F ⋙ total)
  exact preservesLimit_of_preserves_limit_cone (isLimit hs)
    (naturalPieceLimit hs (stageNaturalPiece n) (fun _ => id) (fun x _ => all_mem hs x))

instance (w : Weight) : PreservesFiniteLimits (weight w) := by
  refine ⟨fun _ _ _ => ⟨fun {F} => ?_⟩⟩
  let hs := limit.isLimit (F ⋙ total)
  exact preservesLimit_of_preserves_limit_cone (isLimit hs)
    (naturalPieceLimit hs (weightNaturalPiece w) (eigenspace_of_hasWeight hs) (fun x _ => all_mem hs x))

end FilteredComplex

end

end OAI.CategoryTheory.FilteredDG
