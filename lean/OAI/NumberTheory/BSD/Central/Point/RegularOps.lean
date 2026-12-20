module
public import OAI.NumberTheory.BSD.Central.Point.Regular
public import OAI.NumberTheory.BSD.Central.Point.Sum
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C03.RegularOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point
open ShaFiniteness Stage Obj HeckeWeil.AR Function

variable {A : AC} [A.Tensor]
variable (P : A.Point)

variable {B D E K : A.Bundle}

theorem sync_map (f : B ⟶ᵦ D) : P.Sync B D f.fiber (P.map f) :=
  P.map_spec_graph f

/-! ### Working with Sync -/

theorem sync_id (B : A.Bundle) :
    P.Sync B B B.fiber.id (P.obj B).id :=
  P.chart.sync_id B _

theorem sync_zero (B D : A.Bundle) : P.Sync B D 0 0 :=
  P.chart.sync_zero B D ..

variable {P} {f g : B.fiber ⟶ₒ D.fiber} {f' g' : P.obj B ⟶ₒ P.obj D}
  {e : B.fiber ≅ₒ D.fiber}

namespace Sync

theorem comp {k : D.fiber ⟶ₒ E.fiber} {k' : P.obj D ⟶ₒ P.obj E}
    (hk : P.Sync D E k k') (hf : P.Sync B D f f') :
    P.Sync B E (k ∘ₒ f) (k' ∘ₒ f') :=
  SyncChart.Sync.comp hk hf

theorem symm {e' : P.obj B ≅ₒ P.obj D} (h : P.Sync B D e.hom e'.hom) :
    P.Sync D B e.symm.hom e'.symm.hom :=
  SyncChart.Sync.symm h

theorem add (hf : P.Sync B D f f') (hg : P.Sync B D g g') :
    P.Sync B D (f + g) (f' + g') :=
  SyncChart.Sync.add hf hg

theorem neg (hf : P.Sync B D f f') : P.Sync B D (-f) (-f') :=
  SyncChart.Sync.neg hf

theorem sub (hf : P.Sync B D f f') (hg : P.Sync B D g g') :
    P.Sync B D (f - g) (f' - g') :=
  SyncChart.Sync.sub hf hg

theorem sum {ι : Type*} {s : Finset ι} {k : ι → (B.fiber ⟶ₒ D.fiber)}
    {k' : ι → (P.obj B ⟶ₒ P.obj D)}
    (h : ∀ i ∈ s, P.Sync B D (k i) (k' i)) :
    P.Sync B D (∑ i ∈ s, k i) (∑ i ∈ s, k' i) :=
  SyncChart.Sync.sum h

theorem respect (hf : P.Sync B D f f') {U : B.Cut} {V : D.Cut}
    (h : f.map U ≤ V) :
    f'.map (P.spec B U) ≤ P.spec D V :=
  SyncChart.Sync.respect hf h

theorem spec_map (hf : P.Sync B D f f')
    (h : Injective f) (h' : Injective f') (U : B.Cut) :
    P.spec D (f.map U) = f'.map (P.spec B U) := by
  simpa only [SyncChart.spec'_link] using! hf.spec'_map h h' U

theorem spec_comap (hf : P.Sync B D f f')
    (h : Surjective f) (h' : Surjective f') (V : D.Cut) :
    P.spec B (f.comap V) = f'.comap (P.spec D V) := by
  simpa only [SyncChart.spec'_link] using! hf.spec'_comap h h' V

theorem spec_ker (hf : P.Sync B D f f')
    (h : Surjective f) (h' : Surjective f') :
    P.spec B f.ker = f'.ker := by
  simpa only [SyncChart.spec'_link] using! hf.spec'_ker h h'

end Sync

/-! ### Comparison isos -/

theorem syncProdIso (P : A.Point) (B D : A.Bundle) :
    P.chart.Sync (B ×ᵦ D) (B ×ᵦ D) (P.chart.link (B ×ᵦ D))
      ((P.chart.link B).prod (P.chart.link D)) (B ×ᵦ D).fiber.id
      (P.prodIso B D).hom :=
  P.chart.sync_change ..

theorem syncPiIso (P : A.Point) {ι : Type} [Finite ι] (K : ι → A.Bundle) :
    P.chart.Sync (Bundle.pi K) (Bundle.pi K) (P.chart.link (Bundle.pi K))
      (.pi fun i => P.chart.link (K i)) (Bundle.pi K).fiber.id
      (P.piIso K).hom :=
  P.chart.sync_change ..

/-! ### Sums -/

theorem Sync.prod (hf : P.Sync B D f f')
    {k : B.fiber ⟶ₒ E.fiber} {k' : P.obj B ⟶ₒ P.obj E}
    (hk : P.Sync B E k k') :
    P.Sync B (D ×ᵦ E) (f.prod k)
      ((P.prodIso D E).symm.hom ∘ₒ f'.prod k') :=
  (SyncChart.Sync.prod hf hk).of_tgt (P.syncProdIso D E).symm_id

theorem Sync.prodMap (hf : P.Sync B D f f')
    {k : E.fiber ⟶ₒ K.fiber} {k' : P.obj E ⟶ₒ P.obj K}
    (hk : P.Sync E K k k') :
    P.Sync (B ×ᵦ E) (D ×ᵦ K) (f.prodMap k)
      ((P.prodIso D K).symm.hom ∘ₒ f'.prodMap k' ∘ₒ
       (P.prodIso B E).hom) :=
  ((SyncChart.Sync.prodMap hf hk).of_src (P.syncProdIso B E)).of_tgt (P.syncProdIso D K).symm_id

theorem Sync.pi {ι : Type} [Finite ι] {J : ι → A.Bundle}
    {k : ∀ i, B.fiber ⟶ₒ (J i).fiber} {k' : ∀ i, P.obj B ⟶ₒ P.obj (J i)}
    (h : ∀ i, P.Sync B (J i) (k i) (k' i)) :
    P.Sync B (Bundle.pi J) (Hom.pi k)
      ((P.piIso J).symm.hom ∘ₒ Hom.pi k') :=
  (SyncChart.Sync.pi h).of_tgt (P.syncPiIso J).symm_id

theorem Sync.piMap {ι : Type} [Finite ι] {I J : ι → A.Bundle}
    {k : ∀ i, (I i).fiber ⟶ₒ (J i).fiber} {k' : ∀ i, P.obj (I i) ⟶ₒ P.obj (J i)}
    (h : ∀ i, P.Sync (I i) (J i) (k i) (k' i)) :
    P.Sync (Bundle.pi I) (Bundle.pi J) (Hom.piMap k)
      ((P.piIso J).symm.hom ∘ₒ Hom.piMap k' ∘ₒ
       (P.piIso I).hom) :=
  ((SyncChart.Sync.piMap h).of_src (P.syncPiIso I)).of_tgt (P.syncPiIso J).symm_id

/-! ### Working with Regular and Bireg -/

@[simp] theorem regular_fiber (P : A.Point) (k : B ⟶ᵦ D) : P.Regular B D k.fiber :=
  ⟨_, P.sync_map k⟩

theorem regular_of_integral (P : A.Point) (hf : B.Integral D f) : P.Regular B D f :=
  P.regular_fiber hf.lift

@[simp] theorem regular_id (P : A.Point) (B : A.Bundle) : P.Regular B B B.fiber.id :=
  ⟨_, P.sync_id B⟩

@[simp] theorem regular_zero (P : A.Point) (B D : A.Bundle) : P.Regular B D 0 :=
  ⟨_, P.sync_zero B D⟩

namespace Regular

theorem comp {k : D.fiber ⟶ₒ E.fiber}
    (hk : P.Regular D E k) (hf : P.Regular B D f) :
    P.Regular B E (k ∘ₒ f) :=
  ⟨_, hk.sync.comp hf.sync⟩

theorem add (hf : P.Regular B D f) (hg : P.Regular B D g) :
    P.Regular B D (f + g) :=
  ⟨_, hf.sync.add hg.sync⟩

theorem neg (hf : P.Regular B D f) : P.Regular B D (-f) :=
  ⟨_, hf.sync.neg⟩

theorem sub (hf : P.Regular B D f) (hg : P.Regular B D g) :
    P.Regular B D (f - g) :=
  ⟨_, hf.sync.sub hg.sync⟩

theorem sum {ι : Type*} {s : Finset ι} {k : ι → (B.fiber ⟶ₒ D.fiber)}
    (h : ∀ i ∈ s, P.Regular B D (k i)) :
    P.Regular B D (∑ i ∈ s, k i) :=
  ⟨_, Sync.sum fun i hi => (h i hi).sync⟩

theorem prod (hf : P.Regular B D f) {k : B.fiber ⟶ₒ E.fiber}
    (hk : P.Regular B E k) :
    P.Regular B (D ×ᵦ E) (f.prod k) :=
  ⟨_, hf.sync.prod hk.sync⟩

theorem prodMap (hf : P.Regular B D f) {k : E.fiber ⟶ₒ K.fiber}
    (hk : P.Regular E K k) :
    P.Regular (B ×ᵦ E) (D ×ᵦ K) (f.prodMap k) :=
  ⟨_, hf.sync.prodMap hk.sync⟩

theorem pi {ι : Type} [Finite ι] {J : ι → A.Bundle}
    {k : ∀ i, B.fiber ⟶ₒ (J i).fiber}
    (h : ∀ i, P.Regular B (J i) (k i)) :
    P.Regular B (Bundle.pi J) (Hom.pi k) :=
  ⟨_, Sync.pi fun i => (h i).sync⟩

theorem piMap {ι : Type} [Finite ι] {I J : ι → A.Bundle}
    {k : ∀ i, (I i).fiber ⟶ₒ (J i).fiber}
    (h : ∀ i, P.Regular (I i) (J i) (k i)) :
    P.Regular (Bundle.pi I) (Bundle.pi J) (Hom.piMap k) :=
  ⟨_, Sync.piMap fun i => (h i).sync⟩

end Regular

theorem Bireg.symm (h : P.Bireg B D e) : P.Bireg D B e.symm :=
  ⟨_, h.sync.symm⟩

theorem bireg_iff : P.Bireg B D e ↔ P.Regular B D e.hom ∧ P.Regular D B e.symm.hom :=
  ⟨fun h => ⟨h.regular, h.symm.regular⟩,
   fun h =>
     ⟨⟨_, (h.1.sync).bijective_of_symm (h.2.sync)⟩, h.1.sync⟩⟩

@[simp] theorem bireg_fiber (P : A.Point) (i : B ≅ᵦ D) : P.Bireg B D i.fiber :=
  bireg_iff.mpr ⟨P.regular_fiber i.hom, P.regular_fiber i.symm.hom⟩

@[simp] theorem bireg_refl (P : A.Point) (B : A.Bundle) : P.Bireg B B (.refl _) :=
  ⟨.refl _, P.sync_id B⟩

theorem Bireg.trans (h : P.Bireg B D e) {i : D.fiber ≅ₒ E.fiber}
    (k : P.Bireg D E i) :
    P.Bireg B E (e.trans i) :=
  ⟨h.redIso.trans k.redIso, k.sync.comp h.sync⟩

theorem Bireg.spec_map (h : P.Bireg B D e) (U : B.Cut) :
    P.spec D (e.hom.map U) = h.redIso.hom.map (P.spec B U) :=
  h.sync.spec_map e.bijective.1 h.redIso.bijective.1 U

/-! ### Specialization formulas -/

@[simp] theorem rhom_fiber (P : A.Point) (k : B ⟶ᵦ D) :
    P.rhom B D k.fiber = P.map k :=
  (P.sync_map k).rhom_eq

@[simp] theorem rhom_id (P : A.Point) (B : A.Bundle) :
    P.rhom B B B.fiber.id = (P.obj B).id :=
  (P.sync_id B).rhom_eq

@[simp] theorem rhom_zero (P : A.Point) (B D : A.Bundle) :
    P.rhom B D 0 = 0 :=
  (P.sync_zero B D).rhom_eq

theorem Regular.rhom_comp {k : D.fiber ⟶ₒ E.fiber}
    (hk : P.Regular D E k) (hf : P.Regular B D f) :
    P.rhom B E (k ∘ₒ f) = P.rhom D E k ∘ₒ P.rhom B D f :=
  (hk.sync.comp hf.sync).rhom_eq

theorem Regular.rhom_add (hf : P.Regular B D f) (hg : P.Regular B D g) :
    P.rhom B D (f + g) = P.rhom B D f + P.rhom B D g :=
  (hf.sync.add hg.sync).rhom_eq

theorem Bireg.redIso_unique (h : P.Bireg B D e) {e' : P.obj B ≅ₒ P.obj D}
    (he : P.Sync B D e.hom e'.hom) :
    h.redIso = e' :=
  Iso.ext_hom he.rhom_eq

theorem Bireg.redIso_symm (h : P.Bireg B D e) :
    h.symm.redIso = h.redIso.symm :=
  h.symm.redIso_unique h.sync.symm

theorem Bireg.redIso_trans (h : P.Bireg B D e) {i : D.fiber ≅ₒ E.fiber}
    (k : P.Bireg D E i) :
    (h.trans k).redIso = h.redIso.trans k.redIso :=
  (h.trans k).redIso_unique (k.sync.comp h.sync)

/-! ### Criteria and inheritance -/

theorem sync_iff :
    P.Sync B D f f' ↔
      (P.prodIso B D).hom.map (P.spec (B ×ᵦ D) f.graph) = f'.graph :=
  Iff.rfl

theorem Sync.graph (h : P.Sync B D f f') :
    (P.prodIso B D).hom.map (P.spec (B ×ᵦ D) f.graph) = f'.graph :=
  h

theorem sync_of_le (h : (P.prodIso B D).hom.map (P.spec (B ×ᵦ D) f.graph) ≤ f'.graph) :
    P.Sync B D f f' :=
  SyncChart.sync_of_le h

theorem sync_of_ge (h : f'.graph ≤ (P.prodIso B D).hom.map (P.spec (B ×ᵦ D) f.graph)) :
    P.Sync B D f f' :=
  SyncChart.sync_of_ge h

theorem Sync.graphOn (h : P.Sync B D f f') (U : B.Cut) :
    (P.prodIso B D).hom.map (P.spec (B ×ᵦ D) (f.graphOn U)) =
      f'.graphOn (P.spec B U) := by
  simpa only [SyncChart.spec'_link] using! SyncChart.Sync.graphOn h U

theorem Sync.regular (h : P.Sync B D f f') : P.Regular B D f := ⟨_,h⟩

theorem regular_iff_rigid :
    P.Regular B D f ↔ P.Rigid (B ×ᵦ D) f.graph (B.fiber.fst D.fiber).ker :=
  SyncChart.exists_sync_iff

theorem Inherits.regular {Q : A.Point} (h : P.Inherits Q)
    (hf : Q.Regular B D f) : P.Regular B D f :=
  regular_iff_rigid.mpr (h _ _ _ (regular_iff_rigid.mp hf))

theorem Inherits.bireg {Q : A.Point} (h : P.Inherits Q)
    (he : Q.Bireg B D e) : P.Bireg B D e :=
  bireg_iff.mpr ⟨h.regular he.regular, h.regular he.symm.regular⟩

theorem Good.regular {ι : Type*} {v : ι → A.Place}
    (h : P.Good v) (hf : ∀ i, (v i).Regular B D f) : P.Regular B D f :=
  regular_iff_rigid.mpr (h _ _ _ fun i t _ => Place.exists_sync_iff.mp (hf i t))

theorem Good.bireg {ι : Type*} {v : ι → A.Place}
    (h : P.Good v) (he : ∀ i, (v i).Bireg B D e) : P.Bireg B D e :=
  bireg_iff.mpr ⟨h.regular (fun i => (he i).regular), h.regular (fun i => (he i).symm.regular)⟩

end OAI.NumberTheory.BSD.AC.Point
