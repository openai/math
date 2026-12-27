module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.PitchAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast.Fair.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AbelianJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit

/-!
# Detection by a cutoff

Cohomological argument with disjoint transfer. General Coast.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars _root_.HomologicalComplex HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Coast

variable {ι G V : Type} [Group G] [LinearOrder ι] {b : Base ι G}
variable {C : Type*} [Category* C] [Abelian C]
variable {F : Coast b.Valid V C} [Finite V]
variable {ℓ : ℝ} {bw : ι → ℝ} {fee : V → ℝ → ℝ → ℝ}
    {U W Fin : C → Prop}
variable {A B : Sample b.Valid}


namespace Detect

variable (k : ℤ)
abbrev H (C : Type*) [Category* C] [Abelian C] :=
  homologyFunctor C (ComplexShape.up ℤ) (k-1)

abbrev viewed (a : F.Cut A) :=
  a.simplexManifest.post (H k C)

abbrev entry (F : Coast b.Valid V C) (A : Sample b.Valid) (v : V) :=
  (H k C).map ((A.cochain (-1)).map (F.arrow v))

lemma connection (a : F.Cut A) : ExactPair (viewed k a).arrow (a.δ k) :=
  CochainComplex.mappingFiber.exact₃' ..

lemma part (a : F.Cut A) (v : V) :
    (viewed k a).parts.ι v ≫ (viewed k a).arrow =
      (H k C).map (a.level v).arrow ≫ entry k F A v := by
  rw [Manifest.ι_arrow]
  change (H k C).map (a.simplexManifest.map v) = _
  rw [Cut.simplexMap]
  exact (H k C).map_comp ..

lemma paid (a : F.Cut A) (v : V) :
    ((H k C).map (a.level v).arrow ≫ entry k F A v) ≫ a.δ k = 0 := by
  erw [← part, Category.assoc, (connection k a).zero, comp_zero]

abbrev toQ (a : F.Cut A) : (H k C).obj ((A.cochain (-1)).obj F.Y) ⟶ a.Q k := a.δ k

abbrev on (X : Subtype b.Valid ⥤ C) (A : Sample b.Valid) :=
  (H k C).obj ((A.cochain (-1)).obj X)

lemma reduce (a : F.Cut A) {X Z : C}
    (proj : X ⟶ on k F.Y A) (laur : Z ⟶ X)
    (ret : on k F.Y A ⟶ X)
    (sec : proj ≫ ret = 𝟙 X)
    (kill : ∀ {T : C} (f : X ⟶ T), laur ≫ f = 0 → ∀ v,
      ((H k C).map (a.level v).arrow ≫ entry k F A v) ≫ ret ≫ f = 0) :
    kernelSubobject (proj ≫ a.δ k) ≤ imageSubobject laur := by
  rw [Subobject.le_iff_arrow_proj]
  let π := (imageSubobject laur).proj
  have hπ : laur ≫ π = 0 := Subobject.image_le_kernel_iff.mp (Subobject.kernel_proj _).ge
  let ι := (kernelSubobject (proj ≫ a.δ k)).arrow
  have hx : (ι ≫ proj) ≫ ret ≫ π = 0 := (connection k a).comp_eq_zero
    (by erw [Category.assoc]; exact Subobject.le_kernel_iff.mp le_rfl)
    ((viewed k a).parts.ι_ext (fun v => by
      erw [← Category.assoc, part, comp_zero]; exact kill π hπ v))
  rwa [Category.assoc, ← Category.assoc proj, sec, Category.id_comp] at hx

section Guard
variable {j : Join A B}

lemma carry (v : V) (a : F.Cut A) (c : F.Cut B)
    (g : (F.tide v).Guarded (a.level v) (c.level v) j)
    (R : j.View (F.tide v).L)
    (s : IsIso ((H k C).map (R.source (-1))))
    (u : Epi ((H k C).map (g.source R))) :
    (H k C).map (a.level v).arrow ≫ R.transfer (-1) (H k C) s ≫ entry k F B v ≫ toQ k c =
      0 := by
  rw [← cancel_epi ((H k C).map (g.source R)), comp_zero, ← Functor.map_comp_assoc,
    g.source_arrow, Functor.map_comp, Category.assoc, R.source_transfer_assoc,
    ← Functor.map_comp_assoc, ← g.target_arrow, Functor.map_comp, Category.assoc,
    ← Category.assoc ((H k C).map (c.level v).arrow)]
  erw [paid k c v, comp_zero]

lemma to_target (v : V) (a : F.Cut A) (c : F.Cut B)
    (g : (F.tide v).Guarded (a.level v) (c.level v) j)
    (R : j.View (F.tide v).L)
    (s : IsIso ((H k C).map (R.source (-1))))
    (u : Epi ((H k C).map (g.source R)))
    (S : j.View F.Y)
    (t : IsIso ((H k C).map (S.source (-1)))) :
    ((H k C).map (a.level v).arrow ≫ entry k F A v) ≫ S.transfer (-1) (H k C) t ≫
      toQ k c = 0 := by
  rw [Category.assoc, ← Category.assoc (entry k F A v), entry,
    ← R.transfer_map (-1) (H k C) s S (F.arrow v) t, Category.assoc]
  exact carry k v a c g R s u

end Guard

section Facets

variable {X : Subtype b.Valid ⥤ C} (x : FaceLimit X)

abbrev form (J : Finset ι) := (H k C).obj ((faceCochain (-1) J).obj x.diagram)

abbrev omission (A : Sample b.Valid) (J : Finset ι) :
    form k x (A.block ∪ J) ⟶ form k x J :=
  (H k C).map ((faceRes (-1) Finset.subset_union_right).app x.diagram)

abbrev atSource (A : Sample b.Valid) (J : Finset ι) :
    form k x (A.block ∪ J) ⟶ on k X A :=
  (H k C).map (x.evalFrom (-1) A Finset.subset_union_left)

lemma ferry {j : Join A B} (S : j.View X) (t : IsIso ((H k C).map (S.source (-1)))) :
    atSource k x A B.block ≫ S.transfer (-1) (H k C) t =
      omission k x A B.block ≫ (H k C).map (x.eval (-1) B) := by
  obtain ⟨N,h⟩ := j.exists_fold_union
  let u := x.evalFrom (-1) N.sample
    (show N.sample.block ⊆ A.block ∪ B.block from le_rfl) ≫ S.fromFold (-1) h
  have e : u ≫ S.source (-1) = x.evalFrom (-1) A Finset.subset_union_left := by
    unfold u
    rewrite [Category.assoc, S.fromFold_source]
    erw [x.evalFrom_map]
  rewrite [atSource, ← e, Functor.map_comp, Category.assoc, S.source_transfer,
    ← Functor.map_comp, omission, ← Functor.map_comp]
  unfold u
  rewrite [Category.assoc, S.fromFold_target]
  erw [x.evalFrom_map, FaceLimit.evalFrom]

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

lemma omit_iso (A : Sample b.Valid) (J : Finset ι) (axis : ↑J ⊆ b.axes)
    (tests : Tested X ℓ bw) (pos : 0 < ℓ) (many : k < J.card) :
    IsIso (omission k x A J) :=
  x.isIso_faceRes_H (tests.stable pos) (-1) _
    (by rw [Finset.coe_union]; exact Set.union_subset A.axes axis) _ (by omega)

variable (σ : Station B ℓ bw)
    (large : LargeIso B ℓ bw (-1) (H k C) X)

abbrev back (σ : Station B ℓ bw)
    (large : LargeIso B ℓ bw (-1) (H k C) X) :
    on k X B ⟶ form k x B.block :=
  x.back (-1) _ σ large

lemma section_back :
    (H k C).map (x.eval (-1) B) ≫ back k x σ large = 𝟙 _ :=
  x.back_section _ _ σ large

lemma projected :
    σ.transfer large B ≫ back k x σ large = back k x σ large := by
  have : σ.transfer large B = back k x σ large ≫ (H k C).map (x.eval (-1) B) :=
    (x.back_eval (-1) _ σ large B.test).symm
  rw [this, Category.assoc, section_back, Category.comp_id]

end Facets

def contribution (y : FaceLimit F.Y) (q : V)
    (x : FaceLimit (F.tide q).L) (J : Finset ι) :
    form k x J ⟶ form k y J :=
  (H k C).map ((faceCochain (-1) J).map (x.map y (F.arrow q)))

/-- Restriction from formal compact cohomology (represented via principal
slots in degree k-1) to cutoff on the tester (on a different block). -/
def restrictTo (y : FaceLimit F.Y) (a : F.Cut A)
    (J : Finset ι) [IsIso (omission k y A J)] :
    form k y J ⟶ a.Q k :=
  (inv (omission k y A J) ≫ atSource k y A J) ≫ toQ k a

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    (y : FaceLimit F.Y) (q : V) (x : FaceLimit (F.tide q).L)

omit [Finite V] in
lemma natural (σ : Station B ℓ bw)
    (ly : LargeIso B ℓ bw (-1) (H k C) F.Y)
    (lx : LargeIso B ℓ bw (-1) (H k C) (F.tide q).L) :
    entry k F B q ≫ back k y σ ly = back k x σ lx ≫ contribution k y q x B.block :=
  x.back_natural _ _ σ lx y ly (F.arrow q)

variable (h : F.Fair ℓ bw fee U W Fin)
include h

lemma via (a : F.Cut A) (c : F.Cut B)
    {j : Join A B} {u ht η l : ℝ} (d : Drift ℓ bw u ht η l j)
    (guards : ∀ v, v ≠ q → (F.tide v).Guarded (a.level v) (c.level v) j)
    (room : k-1 < bnd A B - 1)
    (many : k+3 ≤ B.block.card)
    [IsIso (omission k y A B.block)]
    (σ : Station B ℓ bw)
    (proj : ∀ ly : LargeIso B ℓ bw (-1) (H k C) F.Y, ∃ f, toQ k c ≫ f = σ.transfer ly B) :
    kernelSubobject (restrictTo k y a B.block) ≤
      imageSubobject (contribution k y q x B.block) := by
  have ly : LargeIso B ℓ bw (-1) (H k C) F.Y :=
    h.tested.largeIso (.long b) (-1) _ (by omega)
  obtain ⟨S⟩ := j.hasView (.long b) h.tested.toSubdivision
  have t : IsIso ((H k C).map (S.source (-1))) :=
    (h.tested.edges d S).iso _ room
  refine reduce k a _ _ (S.transfer (-1) (H k C) t ≫ back k y σ ly) ?_ ?_
  · rw [Category.assoc, ← Category.assoc (atSource ..), ferry, Category.assoc,
      section_back, Category.comp_id, IsIso.inv_hom_id]
  intro T f kill v
  have m := h.motion v
  obtain ⟨R⟩ := j.hasView (.long b) m.tested.toSubdivision
  have s : IsIso ((H k C).map (R.source (-1))) :=
    (m.tested.edges d R).iso _ room
  by_cases e : v = q
  · subst v
    have lx : LargeIso B ℓ bw (-1) (H k C) (F.tide q).L :=
      m.tested.largeIso (.long b) (-1) _ (by omega)
    have sq : entry k F A q ≫ S.transfer (-1) (H k C) t =
        R.transfer (-1) (H k C) s ≫ entry k F B q :=
      (R.transfer_map _ _ _ S (F.arrow q) t).symm
    rw [Category.assoc, Category.assoc (S.transfer ..), ← Category.assoc (entry ..), sq,
      Category.assoc (R.transfer ..), ← Category.assoc (entry ..), natural k y q x σ ly lx,
      Category.assoc, kill, comp_zero, comp_zero, comp_zero]
  · have g := guards v e
    obtain ⟨g',hg⟩ := proj ly
    have eq : back k y σ ly = toQ k c ≫ g' ≫ back k y σ ly := by
      rw [← Category.assoc, hg, projected]
    have zero := to_target k v a c g R s ((g.edges R m d).epi _ room) S t
    rw [eq, ← Category.assoc (S.transfer ..)]
    rw [Category.assoc ((S.transfer ..) ≫ _), ← Category.assoc _ ((S.transfer ..) ≫ _),
      zero, zero_comp]

open Filter

/-- Detection in degree k with disjoint blocks.
B can be any firm target on the given formal block. -/
lemma detect (a : F.Cut A)
    (C' : Cloth A.block) (hp : C'.HasPitch)
    (large : C'.Large bw) (short : C'.Short ℓ) (under : C'.Under A.test.val)
    (deep : ∀ v, v ≠ q → (a.level v).Deep (fee v C'.radius C'.height))
    (count : k+1 ≤ A.block.card)
    (B : Sample b.Valid)
    (firm : B.test.val.Firm ℓ bw)
    (dj : Disjoint A.block B.block)
    (many : k+3 ≤ B.block.card) :
    ∃ ρ : form k y B.block ⟶ a.Q k,
      kernelSubobject ρ ≤ imageSubobject (contribution k y q x B.block) := by
  have := omit_iso k y A B.block B.axes h.tested h.pos (by omega)
  refine ⟨restrictTo k y a _, ?_⟩
  obtain ⟨σ,r,pr⟩ := h.projector B firm
  obtain ⟨η,p,dr⟩ := exists_drift A B C' hp large short under
  choose lv real high late using
    fun v => (h.motion v).late B C'.radius C'.height η p (r v)
  let c : F.Cut B := ⟨lv⟩
  obtain ⟨l, hl⟩ := (eventually_all.mpr late).exists
  obtain ⟨j,d⟩ := dr l
  exact via k y q x h a c d (fun v e => hl v j d _ (deep v e))
    (by rw [bnd, _root_.ite_eq_left dj]; omega) many σ (pr c real high k many)

end Detect
end Coast
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
