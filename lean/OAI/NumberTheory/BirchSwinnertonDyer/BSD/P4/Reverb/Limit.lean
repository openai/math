module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Red.Red
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.PortExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology

/-!
# Passing to limits

* Plumb diagram limits are computed on nodes and then also on all ports.
* `Reaches.limit`, `Levels.limit`: Comparison ranges are preserved upon
  taking limits of converging precision towers, by Milnor applied to the
  fiber.
* The easier case of the limit over axis prefixes, in an ambient category
  with exact tower limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

open Opposite Plumb

variable {A : Type*} [Category* A] [Abelian A]
  {I : Type} [Finite I]

variable {S : Finset Nat.Primes} {p : Nat.Primes}

lemma Levels.of_quasi {X Y : Plumb S A} (f : X ⟶ Y)
    (hg : QuasiIso f.G) (hb : QuasiIso f.B) (hl : ∀ v, QuasiIso (f.L v)) :
    Levels f p :=
  ⟨quasiIso_port f hg hb hl .C, .of_quasi hb, fun q => .of_quasi (hl q)⟩

section

variable {Y : ℕᵒᵖ ⥤ Plumb I A}

structure Ends (t : Cone Y) : Prop where
  G : Nonempty (IsLimit ((port A .G).mapCone t))
  B : Nonempty (IsLimit ((port A .B).mapCone t))
  L (v : I) : Nonempty (IsLimit ((port A (.L v)).mapCone t))

variable {t : Cone Y}

lemma PlumbConverges.ends (h : PlumbConverges t) : Ends t :=
  ⟨h.G.limit, h.B.limit, fun v => (h.L v).limit⟩

variable [HasLimitsOfShape ℕᵒᵖ A]

def Ends.atPort (h : Ends t) (x : Port I) : IsLimit ((port A x).mapCone t) :=
  isLimit_port t h.G.some h.B.some (fun v => (h.L v).some) x

lemma PlumbConverges.atPort (h : PlumbConverges t) (x : Port I) :
    Converges ((port A x).mapCone t) :=
  ⟨⟨h.ends.atPort x⟩, fun n =>
    epi_port (Y.map _) (h.G.epi n) (h.B.epi n) (fun v => (h.L v).epi n) x⟩

def Ends.isLimit (h : Ends t) : IsLimit t := by
  let f (s : Cone Y) (x : Port I) :=
    (h.atPort x).lift ((port A x).mapCone s)
  have hf s x j : f s x ≫ (port A x).map (t.π.app j) = (port A x).map (s.π.app j) :=
    (h.atPort x).fac _ _
  refine
    { lift := fun s =>
        { G := f s .G
          B := f s .B
          L := fun v => f s (.L v)
          arch := (h.atPort .B).hom_ext ?_
          fin := fun v => (h.atPort (.L v)).hom_ext ?_ }
      fac := fun s j => hom_ext (hf s .G j) (hf s .B j) (fun v => hf s (.L v) j)
      uniq := fun s m hm => ?_ }

  · intro j
    erw [Category.assoc, Category.assoc, hf, ← (t.π.app j).arch, ← Category.assoc, hf s .G j]
    exact (s.π.app j).arch
  · intro j
    erw [Category.assoc, Category.assoc, hf, ← (t.π.app j).fin v, ← Category.assoc, hf s .G j]
    exact (s.π.app j).fin v
  · have e x : (port A x).map m = f s x :=
      (h.atPort x).uniq ((port A x).mapCone s) ((port A x).map m) (fun j => by
        erw [Functor.mapCone_π_app, ← Functor.map_comp, hm]; rfl)
    exact hom_ext (e .G) (e .B) (fun v => e (.L v))

variable (Y)

/-- The canonical limiting cone, computed at each node. -/
abbrev tip : Cone Y where
  pt :=
    { G := limit (Y ⋙ port A .G)
      B := limit (Y ⋙ port A .B)
      L := fun v => limit (Y ⋙ port A (.L v))
      arch := limMap ⟨fun _ => Plumb.arch _, fun _ _ t => (Y.map t).arch⟩
      fin := fun v => limMap ⟨fun _ => Plumb.fin _ v, fun _ _ t => (Y.map t).fin v⟩ }
  π :=
    { app := fun n =>
        { G := limit.π (Y ⋙ port A .G) n
          B := limit.π (Y ⋙ port A .B) n
          L := fun v => limit.π (Y ⋙ port A (.L v)) n
          arch := by symm; apply limMap_π
          fin := fun _ => by symm; apply limMap_π }
      naturality := fun _ _ t => by
        erw [Functor.const_obj_map, Category.id_comp]
        symm
        exact (hom_ext (limit.w (Y ⋙ port A .G) t) (limit.w (Y ⋙ port A .B) t)
          (fun v => limit.w (Y ⋙ port A (.L v)) t)) }

lemma ends_tip : Ends (tip Y) :=
  ⟨⟨limit.isLimit _⟩, ⟨limit.isLimit _⟩, fun _ => ⟨limit.isLimit _⟩⟩

end

omit [Finite I] in
/-- Packaging a score into one tower of Plumb diagrams. -/
abbrev Score.diagram (F : Score I A) : ℕᵒᵖ ⥤ Plumb I A where
  obj n := ⟨F.G.obj n, F.B.obj n, fun v => (F.L v).obj n, F.arch.app n, fun v => (F.fin v).app n⟩
  map t := ⟨F.G.map t, F.B.map t, fun v => (F.L v).map t, F.arch.naturality t, fun v => (F.fin v).naturality t⟩
  map_id _ := hom_ext (F.G.map_id _) (F.B.map_id _) (fun v => (F.L v).map_id _)
  map_comp _ _ := hom_ext (F.G.map_comp ..) (F.B.map_comp ..) (fun v => (F.L v).map_comp ..)

variable {full : Prop}

lemma reaches_iff {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    Reaches f full ↔ ∀ i, i ≤ 2 ∨ full → (mappingFiber f).ExactAt i := by
  constructor
  · intro h i hi
    have := h.at' (i - 1) (hi.imp_left (by omega))
    exact (mappingFiber.exactAt_iff f _ i (sub_add_cancel ..)).mpr
      ⟨inferInstance, h.atMono i hi⟩
  · intro h
    have m i hi := ((mappingFiber.exactAt_iff f _ i (sub_add_cancel ..)).mp (h i hi)).2
    refine .mk' (m _ (.inl le_rfl)) (fun i hi => ?_)

    have := m i (hi.imp_left (by omega))
    have := ((mappingFiber.exactAt_iff f i _ rfl).mp (h _ (hi.imp_left (by omega)))).1
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (isIso_of_mono_of_epi _)

section
variable [HasCountableLimits A] [Replete A] [CountableAB4Star A]

lemma Converges.exact {Z : ℕᵒᵖ ⥤ CochainComplex A ℤ} {c : Cone Z}
    (hc : Converges c) (i : ℤ) (h : ∀ j ≤ i, ∀ n, (Z.obj n).ExactAt j) :
    c.pt.ExactAt i := by
  have pres : PreservesLimit Z (homologyFunctor A _ i) := by
    refine HomologyLimit.preserves_of_acyclic i Z (j := i-1) (sub_add_cancel ..)
      (fun k => Tower.acyclic_of_epi ?_) (Tower.acyclic_of_epi ?_)
    · intro n
      have := hc.epi n
      change Epi ((Z.map _).f k)
      infer_instance
    · intro n
      exact ⟨fun _ _ _ => (h (i-1) (by omega) (op n)).isZero_homology.eq_of_src _ _⟩
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  exact (isLimitOfPreserves (homologyFunctor A _ i) hc.limit.some).hom_ext
    (fun n => (h i le_rfl n).isZero_homology.eq_of_tgt _ _)

theorem Reaches.limit {X Y : ℕᵒᵖ ⥤ CochainComplex A ℤ} {s : Cone X} {t : Cone Y}
    (hs : Converges s) (ht : Converges t) (a : X ⟶ Y) (h : ∀ n, Reaches (a.app n) full)
    (f : s.pt ⟶ t.pt) (hf : ∀ n, f ≫ t.π.app n = s.π.app n ≫ a.app n) :
    Reaches f full := by
  let F : ℕᵒᵖ ⥤ Arrow (CochainComplex A ℤ) :=
    { obj := fun n => Arrow.mk (a.app n)
      map := fun u => Arrow.homMk (X.map u) (Y.map u) (a.naturality u)
      map_id := fun n => Arrow.hom_ext _ _ (X.map_id n) (Y.map_id n)
      map_comp := fun _ _ => Arrow.hom_ext _ _ (X.map_comp ..) (Y.map_comp ..) }
  let c : Cone F :=
    { pt := Arrow.mk f
      π :=
        { app := fun n => Arrow.homMk _ _ (hf n).symm
          naturality := fun _ _ u =>
            Arrow.hom_ext _ _ (s.π.naturality u) (t.π.naturality u) } }
  let d : Arrow.leftFunc ⟶ Arrow.rightFunc (C := CochainComplex A ℤ) :=
    ⟨Arrow.hom, fun _ _ => Arrow.w⟩
  have conv : Converges ((Plumb.fiber d).mapCone c) := by
    refine ⟨⟨isLimitFiber c d hs.limit.some ht.limit.some⟩, fun n => ?_⟩
    have := hs.epi n
    have := ht.epi n
    change Epi (mappingFiber.map _ _ _ _ (a.naturality _))
    infer_instance
  exact (reaches_iff f).mpr fun _ hi =>
    conv.exact _ (fun j e n => (reaches_iff _).mp (h n) j (hi.imp_left (e.trans ·)))

theorem Levels.limit {X Y : ℕᵒᵖ ⥤ Plumb S A} {s : Cone X} {t : Cone Y}
    (hs : PlumbConverges s) (ht : PlumbConverges t)
    (a : X ⟶ Y) (h : ∀ n, Levels (a.app n) p)
    (f : s.pt ⟶ t.pt) (hf : ∀ n, f ≫ t.π.app n = s.π.app n ≫ a.app n) :
    Levels f p := by
  have hr (x : Port S) (b : Prop) (hx : ∀ n, Reaches ((port A x).map (a.app n)) b) :
      Reaches ((port A x).map f) b := by
    refine .limit (hs.atPort x) (ht.atPort x) (Functor.whiskerRight a (port A x)) hx _ (fun n => ?_)
    erw [Functor.mapCone_π_app, ← Functor.map_comp, hf, Functor.map_comp]
    rfl
  exact ⟨(hr .C True (fun n => .of_quasi (h n).compact)).quasi trivial,
    hr .B False (fun n => (h n).B), fun q => hr (.L q) _ (fun n => (h n).L q)⟩

end

section

variable [HasLimitsOfShape ℕᵒᵖ A] [HasExactLimitsOfShape ℕᵒᵖ A]
  {X : CochainComplex A ℤ} {Y : ℕᵒᵖ ⥤ CochainComplex A ℤ} {t : Cone Y}

open Filter

lemma axis_tail (ht : IsLimit t) (f : X ⟶ t.pt) (i : ℤ)
    (h : ∀ᶠ n in atTop, QuasiIsoAt (f ≫ t.π.app (op n)) i) :
    QuasiIsoAt f i := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  have : PreservesLimitsOfShape ℕᵒᵖ (homologyFunctor A (ComplexShape.up ℤ) i) :=
    HomologyLimit.preserves_of_exact i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine iso_of_iso_proj (isLimitOfPreserves (homologyFunctor A _ i) ht) _ m (fun n hn => ?_)
  change IsIso (homologyMap f i ≫ homologyMap _ i)
  rw [← homologyMap_comp]
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hm n hn)

lemma Reaches.of_tail (ht : IsLimit t) (f : X ⟶ t.pt)
    (h : ∀ i, (i ≤ 1 ∨ full) → ∀ᶠ n in atTop, QuasiIsoAt (f ≫ t.π.app (op n)) i)
    (hm : ∃ n, Mono (homologyMap (f ≫ t.π.app (op n)) 2)) :
    Reaches f full := by
  obtain ⟨n,hm⟩ := hm
  exact .mk' (mono_of_mono_fac (homologyMap_comp f (t.π.app (op n)) 2).symm)
    (fun i e => axis_tail ht f i (h i e))

end

end BSD.P4.Reverb

/-!
## Comparison over a converging tower

`Rings s` says an input cone s becomes a limiting cone up to
quasi-isomorphism, and the tower has epic transitions. Thus arrows out of
the stages, to any other converging tower, with levelwise comparison range,
give comparison in the same range between the cone points.

Math: combining reduction quasi-isomorphism and limit lemmas.
-/
namespace BSD.P4.Reverb
open Common Strict

namespace Fold
open Opposite Plumb

variable {A : Type*} [Category* A] [Abelian A] [HasCountableLimits A]

structure Rings {X : ℕᵒᵖ ⥤ CochainComplex A ℤ} (s : Cone X) : Prop where
  conv : Converges (limit.cone X)
  quasi : QuasiIso (limit.lift _ s)

variable [Replete A] [CountableAB4Star A]

lemma red_rings {p : Nat.Primes} {W : ModuleCat.{0} ℤ ⥤ A}
    [PreservesFiniteLimits W] [PreservesFiniteColimits W] (u : Spread p W)
    {K V} (r : Reductions K V)
    (fg : ∀ i, Module.Finite ℤ_[p] (K.homology i)) :
    Rings (Red.cone u r) :=
  ⟨⟨⟨limit.isLimit _⟩, fun _ => Red.stage_epi r _⟩, Red.quasi ..⟩

lemma Rings.invoke {X Y : ℕᵒᵖ ⥤ CochainComplex A ℤ} {s : Cone X} {t : Cone Y}
    (hs : Rings s) (ht : Converges t) {full : Prop}
    (a : X ⟶ Y) (h : ∀ n, Reaches (a.app n) full) :
    ∃ b : s.pt ⟶ t.pt, Reaches b full ∧
      ∀ n, b ≫ t.π.app n = s.π.app n ≫ a.app n := by
  let f := ht.limit.some.lift ((Cone.postcompose a).obj (limit.cone X))
  have hf n : f ≫ t.π.app n = limit.π _ n ≫ a.app n := ht.limit.some.fac _ _
  refine ⟨limit.lift _ s ≫ f,
    .comp (.of_quasi hs.quasi) (.limit hs.conv ht a h f hf), fun n => ?_⟩
  erw [Category.assoc, hf, limit.lift_π_assoc]

omit [Replete A] [CountableAB4Star A] in
lemma Rings.quasi_lift {X : ℕᵒᵖ ⥤ CochainComplex A ℤ} {s : Cone X}
    (hs : Rings s) (g : s.pt ⟶ limit X) (hg : ∀ n, g ≫ limit.π _ n = s.π.app n) :
    QuasiIso g := by
  have e : g = limit.lift _ s := limit.hom_ext (fun n => (hg n).trans (limit.lift_π ..).symm)
  rw [e]
  exact hs.quasi

variable {S : Finset Nat.Primes} {X Y : ℕᵒᵖ ⥤ Plumb S A}

structure RingsP (s : Cone X) : Prop where
  G : Rings ((port A .G).mapCone s)
  B : Rings ((port A .B).mapCone s)
  L : ∀ v, Rings ((port A (.L v)).mapCone s)

lemma RingsP.invoke {p} {s : Cone X} {t : Cone Y}
    (hs : RingsP s) (ht : PlumbConverges t)
    (a : X ⟶ Y) (h : ∀ n, Levels (a.app n) p) :
    ∃ b : s.pt ⟶ t.pt, Levels b p ∧
      ∀ n, b ≫ t.π.app n = s.π.app n ≫ a.app n := by
  let g := (ends_tip X).isLimit.lift s
  have hg n : g ≫ (tip X).π.app n = s.π.app n := (ends_tip X).isLimit.fac _ _
  let f := ht.ends.isLimit.lift ((Cone.postcompose a).obj (tip X))
  have hf n : f ≫ t.π.app n = (tip X).π.app n ≫ a.app n := ht.ends.isLimit.fac _ _
  have c : PlumbConverges (tip X) := ⟨hs.G.conv, hs.B.conv, fun v => (hs.L v).conv⟩
  have l : Levels g p :=
    .of_quasi _ (hs.G.quasi_lift g.G (fun n => congrArg Plumb.Hom.G (hg n)))
      (hs.B.quasi_lift g.B (fun n => congrArg Plumb.Hom.B (hg n)))
      (fun v => (hs.L v).quasi_lift (g.L v) (fun n => congrArg (fun b => Plumb.Hom.L b v) (hg n)))
  refine ⟨g ≫ f, l.comp (.limit c ht a h f hf), fun n => ?_⟩
  erw [Category.assoc, hf, ← Category.assoc, hg]

end Fold
end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
