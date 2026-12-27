module
public import OAI.NumberTheory.BirchSwinnertonDyer.Brutal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Decor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail.Cell
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange

/-!
# Cutting derived arrows to get strict representatives

For a pair of models of K and V, where the V model is concentrated
in one degree d. An arrow V→K in D lifts to a chain map of models.
If it factors through the d-th filtration piece of K, we can choose
the chain map with d-th term explicitly given by the factorization
in D. Similarly for K→V factoring through the (d+1)-th quotient.

Applied to a setting with decorations (e.g. actions), this gets a
strict chain map respecting decorations, provided the cutting can
be done in D over the decorated category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat

open StdD

variable {A C : Type*} [Category* A] [Category* C]
  [Abelian A] [Abelian C]

namespace Tail

variable {K V X U : CochainComplex C ℤ} {T : Tail K}
  {d : ℤ} {f : X ⟶ K} {s : ∀ i, X.X i ≅ T.term i}
  (pure : T.Pure) (hf : T.HasSymbol f (fun i => (s i).hom))
  (thin : Thin U d) (v : U ⟶ V)

section

include pure hf

lemma strict_up [Projective (U.X d)]
    (b : locD.obj V ⟶ locD.obj (T.F d)) :
    ∃ g : U ⟶ X, locD.map g ≫ locD.map f =
      locD.map v ≫ b ≫ locD.map (T.inc d) ∧

      g.f d ≫ (s d).hom =
        thin.hIso.hom ≫ homologyMap v d ≫ coh (b ≫ locD.map (T.proj d)) d := by
  have := thin.projective inferInstance
  have := thin.upper
  have := hf.qi_level pure (fun _ => Iso.isIso_hom _) d
  obtain ⟨g,hg⟩ := over (hf.filtered.level d) (locD.map v ≫ b)
  refine ⟨g ≫ X.brutalTail.inc d, ?_, ?_⟩
  · rw [Functor.map_comp, assoc, ← Functor.map_comp, ← hf.filtered.level_inc,
      Functor.map_comp, ← assoc, hg, assoc]
  rw [← coh_map v, ← coh_comp, ← assoc (locD.map v), ← hg,
    ← Functor.map_comp, ← Functor.map_comp, coh_map, comp_f, assoc]
  exact ((hf.class_level d).pre (g.f d)).congr (thin.rep_map _)
    (by simp)

omit pure hf in
private lemma brutal_high (X : CochainComplex C ℤ) (i j) (h : i ≤ j) :
    IsZero ((X.brutalTail.R i).X j) :=
  X.isZero_brutal (· < i) j (by omega)

omit pure in
lemma strict_down [∀ i, Projective (X.X i)] [QuasiIso v]
    (b : locD.obj (T.R (d+1)) ⟶ locD.obj V) :
    ∃ g : X ⟶ U, locD.map g ≫ locD.map v =
      locD.map f ≫ locD.map (T.π (d+1)) ≫ b ∧
      g.f d ≫ thin.hIso.hom ≫ homologyMap v d =
        (s d).hom ≫ coh (locD.map (T.edge d) ≫ b) d := by
  have : CochainUpper (X.brutalTail.R (d+1)) :=
    ⟨d,(CochainComplex.isStrictlyLE_iff ..).mpr (fun j hj => brutal_high X _ j (by omega))⟩
  have : ∀ i, Projective ((X.brutalTail.R (d+1)).X i) := by
    intro i
    by_cases h : d+1 ≤ i
    · exact (brutal_high X _ _ h).projective
    have : IsIso ((X.brutalTail.π (d+1)).f i) :=
      X.isIso_πBrutalLT_f _ _ (by omega)
    exact Projective.of_iso (asIso ((X.brutalTail.π (d+1)).f i)) inferInstance
  obtain ⟨g,hg⟩ := over v (locD.map (hf.filtered.rem (d+1)) ≫ b)
  refine ⟨X.brutalTail.π (d+1) ≫ g, ?_, ?_⟩
  · rw [Functor.map_comp, assoc, hg, ← assoc, ← Functor.map_comp, hf.filtered.π_rem,
      Functor.map_comp, assoc]
  obtain ⟨c,hc⟩ := IsClass.exists_class (x := (X.brutalTail.π (d+1)).f d)
    ((brutal_high X _ _ le_rfl).eq_of_tgt _ _)
  have wg : (X.brutalTail.π (d+1) ≫ g).f d ≫ thin.hIso.hom =
      c ≫ homologyMap g d := (thin.pre _).unique (by rw [comp_f]; exact hc.map g)
  have ws := (hf.class_rem d).unique (hc.map _)
  rw [coh_comp, coh_map, ← assoc, wg, assoc, ← assoc (s d).hom,
    ws, assoc, ← coh_map g, ← coh_map v, ← coh_comp, hg, coh_comp, coh_map]

end
end Tail

variable {F : A ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

namespace Decor

variable {K L M : CochainComplex C ℤ}
  (k : Decor (cc F) K) (l : Decor (cc F) L) (m : Decor (cc F) M)

/-- Transport a derived arrow. -/
def carry (a : locD.obj k.on ⟶ locD.obj l.on) : locD.obj K ⟶ locD.obj L :=
  locD.map k.view.hom ≫ push F a ≫ locD.map l.view.inv

lemma carry_comp (a : locD.obj k.on ⟶ locD.obj l.on)
    (b : locD.obj l.on ⟶ locD.obj m.on) :
    k.carry m (a ≫ b) = k.carry l a ≫ l.carry m b := by
  unfold carry
  rw [push_comp, assoc, assoc, assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, id_comp]

lemma carry_map (a : k.on ⟶ l.on) (f : K ⟶ L)
    (h : f ≫ l.view.hom = k.view.hom ≫ (cc F).map a) :
    k.carry l (locD.map a) = locD.map f := by
  rw [carry, push_map, ← Functor.map_comp, ← Functor.map_comp, ← assoc, ← h,
    assoc, Iso.hom_inv_id, comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma fits_carry (a : locD.obj k.on ⟶ locD.obj l.on) (i) :
    (k.homology i).Fits (l.homology i) (coh (k.carry l a) i) := by
  refine ⟨coh a i, ?_⟩
  rw [carry, homology_hom, homology_hom, coh_comp, coh_comp, coh_map, coh_map]
  rw [assoc, assoc, assoc]
  congr 1
  rw [← homologyMap_comp_assoc, Iso.inv_hom_id, homologyMap_id, id_comp,
    ← Iso.inv_comp_eq, ← assoc, ← push_coh, assoc, Iso.inv_hom_id, comp_id]

end Decor

namespace Tail

variable {K : CochainComplex C ℤ} {K' : CochainComplex A ℤ}

/-- An exhibit of the whole filtration with decorations. -/
structure Exhibit (F : A ⥤ C) [F.Additive] (T : Tail K) (S : Tail K') where
  whole : K ≅ (cc F).obj K'
  level (i) : T.F i ≅ (cc F).obj (S.F i)
  gr (i) : T.G i ≅ (cc F).obj (S.G i)
  rem (i) : T.R i ≅ (cc F).obj (S.R i)
  inc (i) : T.inc i ≫ whole.hom = (level i).hom ≫ (cc F).map (S.inc i)
  π (i) : T.π i ≫ (rem i).hom = whole.hom ≫ (cc F).map (S.π i)
  proj (i) : T.proj i ≫ (gr i).hom = (level i).hom ≫ (cc F).map (S.proj i)

namespace Exhibit

variable {T : Tail K} {S : Tail K'} (e : Exhibit F T S)

abbrev base : Decor (cc F) K := ⟨_, e.whole⟩
abbrev field (i) : Decor (cc F) (T.F i) := ⟨_, e.level i⟩
abbrev layer (i) : Decor (cc F) (T.G i) := ⟨_, e.gr i⟩
abbrev rest (i) : Decor (cc F) (T.R i) := ⟨_, e.rem i⟩
def term (i) : Decor F (T.term i) := (e.layer i).homology i

attribute [reassoc] inc proj

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma edge (i) :
    T.edge i ≫ (e.rem (i+1)).hom = (e.gr i).hom ≫ (cc F).map (S.edge i) := by
  rw [← cancel_epi (T.proj i), proj_edge_assoc, e.π, e.inc_assoc,
    e.proj_assoc, ← (cc F).map_comp, ← (cc F).map_comp, proj_edge]

lemma carry_inc (i) :
    (e.field i).carry e.base (locD.map (S.inc i)) = locD.map (T.inc i) :=
  Decor.carry_map _ _ _ _ (e.inc i)

lemma carry_π (i) :
    e.base.carry (e.rest i) (locD.map (S.π i)) = locD.map (T.π i) :=
  Decor.carry_map _ _ _ _ (e.π i)

lemma fits_proj (i) : ((e.field i).homology i).Fits (e.term i)
    (homologyMap (T.proj i) i) :=
  Decor.Fits.homology ⟨_,e.proj i⟩ _

lemma fits_edge (i) : (e.term i).Fits ((e.rest (i+1)).homology i)
    (homologyMap (T.edge i) i) :=
  Decor.Fits.homology ⟨_,e.edge i⟩ _

variable {X V U : CochainComplex C ℤ} {d : ℤ} {s : ∀ i, X.X i ≅ T.term i}
  {f : X ⟶ K} {v : U ⟶ V} (z : Decor (cc F) V)
  (pure : T.Pure) (hf : T.HasSymbol f (fun i => (s i).hom))
  (thin : Thin U d) {u : U.X d ≅ V.homology d}
  (hu : IsClass (v.f d) u.hom)

include hf thin hu

include pure in
/-- Lift an incoming derived arrow. The chain map is strict in case
the obstruction to cutting the filtration vanishes. -/
theorem liftUp [Projective (U.X d)] (a : locD.obj z.on ⟶ locD.obj K') :
    ∃ g : U ⟶ X, locD.map g ≫ locD.map f = locD.map v ≫ z.carry e.base a ∧
      (a ≫ locD.map (S.π d) = 0 →
        ((z.homology d).along u).Fits (e.term d) (g.f d ≫ (s d).hom)) := by
  by_cases h : a ≫ locD.map (S.π d) = 0
  · obtain ⟨b,rfl⟩ := sesLift (S.row d) a h
    obtain ⟨g,hg,w⟩ := strict_up pure hf thin v (z.carry (e.field d) b)
    refine ⟨g, ?_, fun _ => ?_⟩
    · rw [z.carry_comp (e.field d), e.carry_inc]; exact hg
    rw [w, ← assoc, (thin.rep_map v).unique hu, coh_comp, coh_map]
    exact (Decor.fits_along _ _).comp ((z.fits_carry (e.field d) b d).comp (e.fits_proj d))
  have := thin.projective inferInstance
  have := thin.upper
  have := hf.qi pure (fun _ => Iso.isIso_hom _)
  obtain ⟨g,hg⟩ := over f (locD.map v ≫ z.carry e.base a)
  exact ⟨g,hg,fun w => (h w).elim⟩

/-- Similarly, lift an outgoing derived arrow. -/
theorem liftDown [CochainUpper X] [∀ i, Projective (X.X i)] [QuasiIso v]
    (a : locD.obj K' ⟶ locD.obj z.on) :
    ∃ g : X ⟶ U, locD.map g ≫ locD.map v = locD.map f ≫ e.base.carry z a ∧
      (locD.map (S.inc (d+1)) ≫ a = 0 →
        (e.term d).Fits ((z.homology d).along u) ((s d).inv ≫ g.f d)) := by
  by_cases h : locD.map (S.inc (d+1)) ≫ a = 0
  · obtain ⟨b,rfl⟩ := sesDesc (S.row (d+1)) a h
    obtain ⟨g,hg,w⟩ := strict_down hf thin v ((e.rest (d+1)).carry z b)
    refine ⟨g, ?_, fun _ => ?_⟩
    · rw [e.base.carry_comp (e.rest (d+1)), e.carry_π]; exact hg
    rw [(thin.rep_map v).unique hu, ← Iso.eq_comp_inv,
      coh_comp, coh_map] at w
    rw [w, assoc, Iso.inv_hom_id_assoc]
    exact ((e.fits_edge d).comp ((e.rest (d+1)).fits_carry z b d)).comp
      (Decor.fits_along_inv _ _)
  obtain ⟨g,hg⟩ := over v (locD.map f ≫ e.base.carry z a)
  exact ⟨g,hg,fun w => (h w).elim⟩

end Exhibit
end Tail

variable (F)

lemma IsClass.change {K : CochainComplex A ℤ} {P : A} {n : ℤ}
    {x : P ⟶ K.X n} {a} (h : IsClass x a) :
    IsClass (K := (cc F).obj K) (F.map x)
      (F.map a ≫ (K.mapHomologyIso F n).inv) := by
  have w : IsClass x (K.clsHom n x (h.d _)) := IsClass.of_zero _
  rw [h.unique w, CochainComplex.map_clsHom]
  exact IsClass.of_zero _

namespace Decor

variable {F} {K : CochainComplex C ℤ} (k : Decor (cc F) K)

set_option backward.isDefEq.respectTransparency false

lemma repr {P} {n} {x : P ⟶ k.on.X n} {a} (h : IsClass x a) :
    IsClass (F.map x ≫ k.view.inv.f n) (F.map a ≫ (k.homology n).view.inv) := by
  have w := (h.change F).map k.view.inv
  rw [assoc] at w
  exact w

/-- A criterion for a map of cohomology to respect decorations,
by testing on representatives. -/
lemma fits_repr {L : CochainComplex C ℤ} (l : Decor (cc F) L)
    {n m} (t : K.homology n ⟶ L.homology m)
    (t' : k.on.homology n ⟶ l.on.homology m)
    (wire : K.X n ⟶ L.X m)
    (wire' : k.on.X n ⟶ l.on.X m)
    (w : F.map wire' ≫ l.view.inv.f m = k.view.inv.f n ≫ wire)
    (ht : ∀ {P} {x : P ⟶ K.X n} {a}, IsClass x a →
      IsClass (x ≫ wire) (a ≫ t))
    (ht' : ∀ {P} {x : P ⟶ k.on.X n} {a}, IsClass x a →
      IsClass (x ≫ wire') (a ≫ t')) :
    (k.homology n).Fits (l.homology m) t := by
  obtain ⟨_,a,_,x,h⟩ := IsClass.cover (𝟙 (k.on.X n))
  rw [comp_id] at h
  refine ⟨t', ?_⟩
  rw [← Iso.inv_comp_eq, ← assoc, ← Iso.eq_comp_inv, ← cancel_epi (F.map a),
    ← assoc, ← F.map_comp_assoc]
  exact (ht (k.repr h)).congr (l.repr (ht' h)) (by rw [F.map_comp, assoc, assoc, w])

end Decor

namespace Tail

def mapExhibit {K : CochainComplex A ℤ} (T : Tail K) :
    Exhibit F (T.map (cc F)) T where
  whole := Iso.refl _
  level _ := Iso.refl _
  gr _ := Iso.refl _
  rem _ := Iso.refl _
  inc _ := (comp_id _).trans (id_comp _).symm
  π _ := (comp_id _).trans (id_comp _).symm
  proj _ := (comp_id _).trans (id_comp _).symm

variable {I : Type*} [Preorder I]
  {X : ChDiagram I A} (c : Cell I)

/-- Change coefficients in a cellular filtration. -/
abbrev whisker (T : Tail X) : Tail (X ⋙ cc F) :=
  have : PreservesFiniteLimits ((Functor.whiskeringRight I _ _).obj (cc F)) :=
    ⟨fun _ => by infer_instance⟩
  have : PreservesFiniteColimits ((Functor.whiskeringRight I _ _).obj (cc F)) :=
    ⟨fun _ => by infer_instance⟩
  T.map ((Functor.whiskeringRight _ _ _).obj (cc F))

variable [_root_.Finite I]

def whiskerExhibit (T : Tail X) :
    Exhibit F ((whisker F T).total c) (T.total c) where
  whole := (c.totalIso F X).symm
  level n := (c.totalIso F (T.F n)).symm
  gr n := (c.totalIso F (T.G n)).symm
  rem n := (c.totalIso F (T.R n)).symm
  inc n := (c.totalNatIso F).inv.naturality (T.inc n)
  proj n := (c.totalNatIso F).inv.naturality (T.proj n)
  π n := (c.totalNatIso F).inv.naturality (T.π n)

variable {c} {T : Tail X}

lemma Finite.whisker (h : T.Finite) : (whisker F T).Finite :=
  finite_of_at _ (fun i => (h.map ((evaluation _ _).obj i)).map (cc F))

omit [_root_.Finite I] in
lemma Quiet.whisker (h : T.Quiet c) : (whisker F T).Quiet c := by
  intro n i j
  change c.edge (T.G n ⋙ cc F) i j = 0
  rw [← c.map_edge, h n i j, (cc F).map_zero]

set_option backward.isDefEq.respectTransparency false

lemma Quiet.fits_π (h : T.Quiet c) (n q i hi) :
    ((whiskerExhibit F c T).term n).Fits
      ((Decor.given (cc F) ((T.G n).obj i)).homology q)
      ((h.whisker F).π n q i hi) := by
  apply Decor.fits_repr ((whiskerExhibit F c T).layer n) (Decor.given (cc F) ((T.G n).obj i))
    _ (h.π n q i hi) (c.totalπ ((T.whisker F).G n) n q i) (c.totalπ (T.G n) n q i)
  · change F.map _ ≫ 𝟙 _ = _
    rw [comp_id]
    exact (c.totalIso_hom_totalπ F (T.G n) n q i).symm
  · exact fun g => (h.whisker F n).proj g q i hi
  · exact fun g => (h n).proj g q i hi

lemma Quiet.fits_ι (h : T.Quiet c) (n q i hi) :
    ((Decor.given (cc F) ((T.G n).obj i)).homology q).Fits
      ((whiskerExhibit F c T).term n)
      ((h.whisker F).ι n q i hi) := by
  apply Decor.fits_repr (Decor.given (cc F) ((T.G n).obj i)) ((whiskerExhibit F c T).layer n)
    _ (h.ι n q i hi) (c.totalι ((T.whisker F).G n) n q i) (c.totalι (T.G n) n q i)
  · change _ = 𝟙 _ ≫ c.totalι ((T.whisker F).G n) n q i
    rw [id_comp]
    exact c.map_totalι_totalComparison F (T.G n) n q i
  · exact fun g => (h.whisker F n).incl g hi
  · exact fun g => (h n).incl g hi

section

variable [F.Faithful]
  {K : CochainComplex C ℤ} {K' : CochainComplex A ℤ}
  {R : Tail K} {S : Tail K'} {F}
  (e : Exhibit F R S)

lemma Exhibit.fits_boundary (i) :
    (e.term i).Fits (e.term (i+1)) (R.boundary i) := by
  have hf : (e.field (i+1)).Fits (e.field i) (R.step i) := by
    refine ⟨S.step i, ?_⟩
    rw [← cancel_mono ((cc F).map (S.inc i)), assoc, assoc, ← e.inc,
      weak_inc_assoc, ← (cc F).map_comp, weak_inc]
    exact e.inc _
  have hg : (e.field i).Fits (e.layer i) (R.proj i) := ⟨_,e.proj i⟩
  exact (Decor.fits_δ (R.ses i) hf hg i).comp (e.fits_proj _)

end
end Tail
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
