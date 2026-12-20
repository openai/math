module
public import OAI.NumberTheory.BSD.C03.Regular
public import OAI.NumberTheory.BSD.C03.SyncChartOps
import OAI.NumberTheory.BSD.C03.Place.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place
open ShaFiniteness Stage Obj HeckeWeil.AR Function

variable {A : AC} [A.Tensor]
variable (v : A.Place) (t : ℝ)

instance : (v.chart t).Good where
  respect f U V h := by
    simpa only [chart, AddFun.root_map] using v.map_spec_le t f h
  wt_rank f U := A.dlen_rank f U
  wt_mod U V := A.dlen_mod U V
  wt_strictMono B _ l := A.dlen_strictMono (l.iso.vol_eq.symm.trans (v.vol_R t B))
  wt_total B := A.dlen_top.trans (v.degree_R t B)
  wt_spec := v.dlen_spec t

variable {B D E K : A.Bundle}

theorem sync_map (f : B ⟶ᵦ D) : v.Sync t B D f.fiber ((v.red t).map f.obj) :=
  (v.chart t).sync_hom f _ _ ((v.red t).root_rel_map f.obj)

/-! ### Working with Sync -/

theorem sync_id (B : A.Bundle) :
    v.Sync t B B B.fiber.id (v.R t B).id :=
  (v.chart t).sync_id B _

theorem sync_zero (B D : A.Bundle) : v.Sync t B D 0 0 :=
  (v.chart t).sync_zero B D ..

variable {v t} {f g : B.fiber ⟶ₒ D.fiber} {f' g' : v.R t B ⟶ₒ v.R t D}
  {e : B.fiber ≅ₒ D.fiber}

namespace Sync

theorem comp {k : D.fiber ⟶ₒ E.fiber} {k' : v.R t D ⟶ₒ v.R t E}
    (hk : v.Sync t D E k k') (hf : v.Sync t B D f f') :
    v.Sync t B E (k ∘ₒ f) (k' ∘ₒ f') :=
  SyncChart.Sync.comp hk hf

theorem symm {e' : v.R t B ≅ₒ v.R t D} (h : v.Sync t B D e.hom e'.hom) :
    v.Sync t D B e.symm.hom e'.symm.hom :=
  SyncChart.Sync.symm h

theorem add (hf : v.Sync t B D f f') (hg : v.Sync t B D g g') :
    v.Sync t B D (f + g) (f' + g') :=
  SyncChart.Sync.add hf hg

theorem neg (hf : v.Sync t B D f f') : v.Sync t B D (-f) (-f') :=
  SyncChart.Sync.neg hf

theorem sub (hf : v.Sync t B D f f') (hg : v.Sync t B D g g') :
    v.Sync t B D (f - g) (f' - g') :=
  SyncChart.Sync.sub hf hg

theorem sum {ι : Type*} {s : Finset ι} {k : ι → (B.fiber ⟶ₒ D.fiber)}
    {k' : ι → (v.R t B ⟶ₒ v.R t D)}
    (h : ∀ i ∈ s, v.Sync t B D (k i) (k' i)) :
    v.Sync t B D (∑ i ∈ s, k i) (∑ i ∈ s, k' i) :=
  SyncChart.Sync.sum h

theorem respect (hf : v.Sync t B D f f') {U : B.Cut} {V : D.Cut}
    (h : f.map U ≤ V) :
    f'.map (v.spec t B U) ≤ v.spec t D V :=
  SyncChart.Sync.respect hf h

theorem spec_map (hf : v.Sync t B D f f')
    (h : Injective f) (h' : Injective f') (U : B.Cut) :
    v.spec t D (f.map U) = f'.map (v.spec t B U) := by
  simpa only [SyncChart.spec'_link] using! hf.spec'_map h h' U

theorem spec_comap (hf : v.Sync t B D f f')
    (h : Surjective f) (h' : Surjective f') (V : D.Cut) :
    v.spec t B (f.comap V) = f'.comap (v.spec t D V) := by
  simpa only [SyncChart.spec'_link] using! hf.spec'_comap h h' V

theorem spec_ker (hf : v.Sync t B D f f')
    (h : Surjective f) (h' : Surjective f') :
    v.spec t B f.ker = f'.ker := by
  simpa only [SyncChart.spec'_link] using! hf.spec'_ker h h'

end Sync

/-! ### Comparison isos -/

theorem syncProdIso (v : A.Place) (t : ℝ) (B D : A.Bundle) :
    (v.chart t).Sync (B ×ᵦ D) (B ×ᵦ D) ((v.chart t).link (B ×ᵦ D))
      (((v.chart t).link B).prod ((v.chart t).link D)) (B ×ᵦ D).fiber.id
      ((v.red t).prodIso B.obj D.obj).hom := by
  let m := ((v.red t).root B.obj).prod ((v.red t).root D.obj)
  have h := (v.chart t).sync_change (B ×ᵦ D) ((v.red t).root _) m
  erw [AddFun.Link.root_change] at h
  exact h

theorem syncPiIso (v : A.Place) (t : ℝ) {ι : Type} [Finite ι] (K : ι → A.Bundle) :
    (v.chart t).Sync (Bundle.pi K) (Bundle.pi K) ((v.chart t).link (Bundle.pi K))
      (.pi fun i => (v.chart t).link (K i)) (Bundle.pi K).fiber.id
      ((v.red t).piIso (fun i => (K i).obj)).hom := by
  let m := AddFun.Link.pi (fun i => (v.red t).root (K i).obj)
  have h := (v.chart t).sync_change (Bundle.pi K) ((v.red t).root _) m
  erw [AddFun.Link.root_change] at h
  exact h

/-! ### Sums -/

theorem Sync.prod (hf : v.Sync t B D f f')
    {k : B.fiber ⟶ₒ E.fiber} {k' : v.R t B ⟶ₒ v.R t E}
    (hk : v.Sync t B E k k') :
    v.Sync t B (D ×ᵦ E) (f.prod k)
      (((v.red t).prodIso D.obj E.obj).symm.hom ∘ₒ f'.prod k') :=
  (SyncChart.Sync.prod hf hk).of_tgt (v.syncProdIso t D E).symm_id

theorem Sync.prodMap (hf : v.Sync t B D f f')
    {k : E.fiber ⟶ₒ K.fiber} {k' : v.R t E ⟶ₒ v.R t K}
    (hk : v.Sync t E K k k') :
    v.Sync t (B ×ᵦ E) (D ×ᵦ K) (f.prodMap k)
      (((v.red t).prodIso D.obj K.obj).symm.hom ∘ₒ f'.prodMap k' ∘ₒ
       ((v.red t).prodIso B.obj E.obj).hom) :=
  ((SyncChart.Sync.prodMap hf hk).of_src (v.syncProdIso t B E)).of_tgt (v.syncProdIso t D K).symm_id

theorem Sync.pi {ι : Type} [Finite ι] {J : ι → A.Bundle}
    {k : ∀ i, B.fiber ⟶ₒ (J i).fiber} {k' : ∀ i, v.R t B ⟶ₒ v.R t (J i)}
    (h : ∀ i, v.Sync t B (J i) (k i) (k' i)) :
    v.Sync t B (Bundle.pi J) (Hom.pi k)
      (((v.red t).piIso (fun i => (J i).obj)).symm.hom ∘ₒ Hom.pi k') :=
  (SyncChart.Sync.pi h).of_tgt (v.syncPiIso t J).symm_id

theorem Sync.piMap {ι : Type} [Finite ι] {I J : ι → A.Bundle}
    {k : ∀ i, (I i).fiber ⟶ₒ (J i).fiber} {k' : ∀ i, v.R t (I i) ⟶ₒ v.R t (J i)}
    (h : ∀ i, v.Sync t (I i) (J i) (k i) (k' i)) :
    v.Sync t (Bundle.pi I) (Bundle.pi J) (Hom.piMap k)
      (((v.red t).piIso (fun i => (J i).obj)).symm.hom ∘ₒ Hom.piMap k' ∘ₒ
       ((v.red t).piIso (fun i => (I i).obj)).hom) :=
  ((SyncChart.Sync.piMap h).of_src (v.syncPiIso t I)).of_tgt (v.syncPiIso t J).symm_id

/-! ### Working with Regular and Bireg -/

@[simp] theorem regular_fiber (v : A.Place) (k : B ⟶ᵦ D) : v.Regular B D k.fiber :=
  fun t => ⟨_, v.sync_map t k⟩

theorem regular_of_integral (v : A.Place) (hf : B.Integral D f) : v.Regular B D f :=
  v.regular_fiber hf.lift

@[simp] theorem regular_id (v : A.Place) (B : A.Bundle) : v.Regular B B B.fiber.id :=
  fun t => ⟨_, v.sync_id t B⟩

@[simp] theorem regular_zero (v : A.Place) (B D : A.Bundle) : v.Regular B D 0 :=
  fun t => ⟨_, v.sync_zero t B D⟩

namespace Regular

theorem comp {k : D.fiber ⟶ₒ E.fiber}
    (hk : v.Regular D E k) (hf : v.Regular B D f) :
    v.Regular B E (k ∘ₒ f) :=
  fun t => ⟨_, (hk.sync t).comp (hf.sync t)⟩

theorem add (hf : v.Regular B D f) (hg : v.Regular B D g) :
    v.Regular B D (f + g) :=
  fun t => ⟨_, (hf.sync t).add (hg.sync t)⟩

theorem neg (hf : v.Regular B D f) : v.Regular B D (-f) :=
  fun t => ⟨_, (hf.sync t).neg⟩

theorem sub (hf : v.Regular B D f) (hg : v.Regular B D g) :
    v.Regular B D (f - g) :=
  fun t => ⟨_, (hf.sync t).sub (hg.sync t)⟩

theorem sum {ι : Type*} {s : Finset ι} {k : ι → (B.fiber ⟶ₒ D.fiber)}
    (h : ∀ i ∈ s, v.Regular B D (k i)) :
    v.Regular B D (∑ i ∈ s, k i) :=
  fun t => ⟨_, Sync.sum fun i hi => (h i hi).sync t⟩

theorem prod (hf : v.Regular B D f) {k : B.fiber ⟶ₒ E.fiber}
    (hk : v.Regular B E k) :
    v.Regular B (D ×ᵦ E) (f.prod k) :=
  fun t => ⟨_, (hf.sync t).prod (hk.sync t)⟩

theorem prodMap (hf : v.Regular B D f) {k : E.fiber ⟶ₒ K.fiber}
    (hk : v.Regular E K k) :
    v.Regular (B ×ᵦ E) (D ×ᵦ K) (f.prodMap k) :=
  fun t => ⟨_, (hf.sync t).prodMap (hk.sync t)⟩

theorem pi {ι : Type} [Finite ι] {J : ι → A.Bundle}
    {k : ∀ i, B.fiber ⟶ₒ (J i).fiber}
    (h : ∀ i, v.Regular B (J i) (k i)) :
    v.Regular B (Bundle.pi J) (Hom.pi k) :=
  fun t => ⟨_, Sync.pi fun i => (h i).sync t⟩

theorem piMap {ι : Type} [Finite ι] {I J : ι → A.Bundle}
    {k : ∀ i, (I i).fiber ⟶ₒ (J i).fiber}
    (h : ∀ i, v.Regular (I i) (J i) (k i)) :
    v.Regular (Bundle.pi I) (Bundle.pi J) (Hom.piMap k) :=
  fun t => ⟨_, Sync.piMap fun i => (h i).sync t⟩

end Regular

theorem Bireg.symm (h : v.Bireg B D e) : v.Bireg D B e.symm :=
  fun t => ⟨_, (h.sync t).symm⟩

theorem bireg_iff : v.Bireg B D e ↔ v.Regular B D e.hom ∧ v.Regular D B e.symm.hom :=
  ⟨fun h => ⟨h.regular, h.symm.regular⟩,
   fun h => fun t =>
     ⟨⟨_, (h.1.sync t).bijective_of_symm (h.2.sync t)⟩, h.1.sync t⟩⟩

@[simp] theorem bireg_fiber (v : A.Place) (i : B ≅ᵦ D) : v.Bireg B D i.fiber :=
  bireg_iff.mpr ⟨v.regular_fiber i.hom, v.regular_fiber i.symm.hom⟩

@[simp] theorem bireg_refl (v : A.Place) (B : A.Bundle) : v.Bireg B B (.refl _) :=
  fun t => ⟨.refl _, v.sync_id t B⟩

theorem Bireg.trans (h : v.Bireg B D e) {i : D.fiber ≅ₒ E.fiber}
    (k : v.Bireg D E i) :
    v.Bireg B E (e.trans i) :=
  fun t => ⟨(h.redIso t).trans (k.redIso t), (k.sync t).comp (h.sync t)⟩

theorem Bireg.spec_map (h : v.Bireg B D e) (t : ℝ) (U : B.Cut) :
    v.spec t D (e.hom.map U) = (h.redIso t).hom.map (v.spec t B U) :=
  (h.sync t).spec_map e.bijective.1 (h.redIso t).bijective.1 U

/-! ### Specialization formulas -/

@[simp] theorem rhom_fiber (v : A.Place) (t : ℝ) (k : B ⟶ᵦ D) :
    v.rhom t B D k.fiber = (v.red t).map k.obj :=
  (v.sync_map t k).rhom_eq

@[simp] theorem rhom_id (v : A.Place) (t : ℝ) (B : A.Bundle) :
    v.rhom t B B B.fiber.id = (v.R t B).id :=
  (v.sync_id t B).rhom_eq

@[simp] theorem rhom_zero (v : A.Place) (t : ℝ) (B D : A.Bundle) :
    v.rhom t B D 0 = 0 :=
  (v.sync_zero t B D).rhom_eq

theorem Regular.rhom_comp {k : D.fiber ⟶ₒ E.fiber}
    (hk : v.Regular D E k) (hf : v.Regular B D f) (t : ℝ) :
    v.rhom t B E (k ∘ₒ f) = v.rhom t D E k ∘ₒ v.rhom t B D f :=
  ((hk.sync t).comp (hf.sync t)).rhom_eq

theorem Regular.rhom_add (hf : v.Regular B D f) (hg : v.Regular B D g) (t : ℝ) :
    v.rhom t B D (f + g) = v.rhom t B D f + v.rhom t B D g :=
  ((hf.sync t).add (hg.sync t)).rhom_eq

theorem Bireg.redIso_unique (h : v.Bireg B D e) {e' : v.R t B ≅ₒ v.R t D}
    (he : v.Sync t B D e.hom e'.hom) :
    h.redIso t = e' :=
  Iso.ext_hom he.rhom_eq

theorem Bireg.redIso_symm (h : v.Bireg B D e) (t : ℝ) :
    h.symm.redIso t = (h.redIso t).symm :=
  h.symm.redIso_unique (h.sync t).symm

theorem Bireg.redIso_trans (h : v.Bireg B D e) {i : D.fiber ≅ₒ E.fiber}
    (k : v.Bireg D E i) (t : ℝ) :
    (h.trans k).redIso t = (h.redIso t).trans (k.redIso t) :=
  (h.trans k).redIso_unique ((k.sync t).comp (h.sync t))

/-! ### Criteria and shorter durations -/

theorem exists_sync_iff :
    (∃ g, v.Sync t B D f g) ↔
      v.spec t (B ×ᵦ D) f.graph ⊔ v.spec t (B ×ᵦ D) (B.fiber.fst D.fiber).ker =
      v.spec t (B ×ᵦ D) (f.graph ⊔ (B.fiber.fst D.fiber).ker) :=
  SyncChart.exists_sync_iff

theorem Sync.exists_shorter (h : v.Sync t B D f f') {s} (hst : s ≤ t) :
    ∃ g, v.Sync s B D f g := by
  apply exists_sync_iff.mpr
  have hr := exists_sync_iff.mp ⟨_,h⟩
  rw [← v.shorter_spec hst, ← v.shorter_spec hst, ← Hom.map_sup, hr, v.shorter_spec]

theorem sync_of_nonpos (ht : t ≤ 0) : v.Sync t B D f f' := by
  apply SyncChart.sync_of_le
  intro u _
  exact Hom.mem_graph.mpr ((v.subsingleton_red ht D.obj).elim _ _)

theorem regular_iff_pos :
    v.Regular B D f ↔ ∀ t, 0 < t → ∃ g, v.Sync t B D f g :=
  ⟨fun h t _ => h t, fun h t => (le_or_gt t 0).elim
    (fun ht => ⟨0, sync_of_nonpos ht⟩) (h t)⟩

private theorem spec'_root (B D : A.Bundle) (U : (B ×ᵦ D).Cut) :
    (v.chart t).spec' (B ×ᵦ D) (((v.chart t).link B).prod ((v.chart t).link D)) U =
      ((v.red t).prodIso B.obj D.obj).hom.map (v.spec t (B ×ᵦ D) U) := by
  change (((v.red t).root (B.obj ×ₒ D.obj)).change
    (((v.red t).root B.obj).prod ((v.red t).root D.obj))).hom.map
    (v.spec t (B ×ᵦ D) U) = _
  rw [AddFun.Link.root_change]
  rfl

theorem sync_of_le (h : ((v.red t).prodIso B.obj D.obj).hom.map
      (v.spec t (B ×ᵦ D) f.graph) ≤ f'.graph) :
    v.Sync t B D f f' :=
  SyncChart.sync_of_le ((spec'_root ..).trans_le h)

theorem sync_of_ge (h : f'.graph ≤ ((v.red t).prodIso B.obj D.obj).hom.map
      (v.spec t (B ×ᵦ D) f.graph)) :
    v.Sync t B D f f' :=
  SyncChart.sync_of_ge (h.trans_eq (spec'_root ..).symm)

theorem Sync.graphOn (h : v.Sync t B D f f') (U : B.Cut) :
    ((v.red t).prodIso B.obj D.obj).hom.map (v.spec t (B ×ᵦ D) (f.graphOn U)) =
      f'.graphOn (v.spec t B U) := by
  rw [← spec'_root, SyncChart.Sync.graphOn h, SyncChart.spec'_link]
  rfl

end OAI.NumberTheory.BSD.AC.Place
