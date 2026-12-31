module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.PerfectionFlat
import OAI.NumberTheory.Langlands.AG.Principal
import OAI.NumberTheory.Langlands.AG.DimensionExtension

/-!
# Products and cuts on pure-dimensional charted spaces
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k}
  {A B : CommAlgCat.{0} k}
  {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private lemma local_eq {f : X ⟶ Y} (hf : PerfectEquiv p f)
    {L : QC.Line X} (s : L.sheaf.Sec)
    [IsLocalRing A] (x : Y A) :
    ∃ a : A, ∀ (z : X.Pt) (q : PrimeSpectrum A), ptMap f z = point x q →
      (z ∈ s.nonvanishing ↔ a ∉ q.asIdeal) := by
  obtain ⟨B, ⟨i⟩⟩ := (IsAffine.spec A).perfection p
  obtain ⟨φ, eφ⟩ := Spec.map_surjective (i.hom ≫ perfection.proj p (Spec A))
  have hφ : PerfectEquiv p (Spec.map φ) := by
    rw [eφ]; exact (PerfectEquiv.of_isIso _ _).comp (.proj _ _)
  have := (isPerfect_spec p _).mp ((OpenImm.of_isIso i.hom).isPerfect p)
  have h : IsHomeomorph (primeMap φ) := by
    have e : primeMap φ = (ptSpec _) ∘ ptMap (Spec.map φ) ∘ (ptSpec _).symm := by
      ext q : 1; simp [ptSpec_ptMap]
    rw [e]
    exact (ptSpec _).isHomeomorph.comp (hφ.isHomeomorph.comp (ptSpec _).symm.isHomeomorph)
  have : IsLocalRing B := by
    obtain ⟨q, hq⟩ := h.surjective ⊤
    have eq (I : Ideal B) (hI : I.IsMaximal) : I = q.asIdeal := by
      apply hI.eq_of_le q.isPrime.ne_top
      apply (PrimeSpectrum.le_iff_specializes ⟨_,hI.isPrime⟩ q).mpr
      rw [← h.isEmbedding.isInducing.specializes_iff, hq,
        ← PrimeSpectrum.le_iff_specializes]
      exact le_top
    obtain ⟨I, hI, -⟩ := Ideal.exists_le_maximal _ q.isPrime.ne_top
    exact .of_unique_max_ideal ⟨_, eq I hI ▸ hI, eq⟩
  obtain ⟨y, hy⟩ := (hf B).surjective (Y.map φ x)
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L y
  obtain ⟨n, a, ha⟩ := (hφ.lift_power (e.coeff (s.eval y))).exists
  refine ⟨a, fun z q hz => ?_⟩
  obtain ⟨q, rfl⟩ := h.surjective q
  have ez : z = point y q := hf.isHomeomorph.injective (by rw [hz, ptMap_point, hy, point_map])
  rw [ez, s.point_mem_nonvanishing_frame e]
  change _ ↔ φ.hom.toRingHom a ∉ q.asIdeal
  rw [ha, q.isPrime.pow_mem_iff_mem _ (pow_pos (Fact.out : p.Prime).pos _)]

private lemma noeth (h : LocallyFiniteType (toPt Y)) (y : Y.Pt) : IsNoetherianRing (stalk y) := by
  have := h.representable.scheme
  obtain ⟨A, x, hx, p, rfl⟩ := IsScheme.exists_chart y
  have := h.finiteType_chart hx
  have := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (atAlg p) :=
    inferInstanceAs (IsNoetherianRing (Localization.AtPrime p.asIdeal))
  exact isNoetherianRing_of_surjective _ _ (hx.stalkIso p).inv.hom.toRingHom
    (ConcreteCategory.bijective_of_isIso (hx.stalkIso p).inv).surjective

private lemma cut_at {f : X ⟶ Y} (hf : PerfectEquiv p f)
    (h : LocallyFiniteType (toPt Y))
    {L : QC.Line X} (s : L.sheaf.Sec)
    {x y : X.Pt} (hle : x ≤ y) (hx : x ∈ s.nonvanishing) (hy : y ∉ s.nonvanishing) :
    ∃ z, z ≤ y ∧ z ∉ s.nonvanishing ∧ dimCl x = dimCl z + 1 := by
  have := h.representable.scheme
  let t := ptMap f y
  let g := point (stalkPoint t)
  have rg : Set.range g = Set.Iic t := range_stalkPoint t
  have := noeth h t
  obtain ⟨a, ha⟩ := local_eq hf s (stalkPoint t)
  have ex : ptMap f x ∈ Set.range g := by rw [rg]; exact ptMap_mono f hle
  have ey : ptMap f y ∈ Set.range g := by rw [rg]; exact le_refl t
  obtain ⟨q, eq⟩ := ex
  obtain ⟨r, er⟩ := ey
  rw [ha x q eq.symm] at hx
  rw [ha y r er.symm, not_not] at hy
  have le_g {q r} : g q ≤ g r ↔ q ≤ r :=
    (isStalk t).embedding.isInducing.specializes_iff.trans
      (PrimeSpectrum.le_iff_specializes _ _).symm
  have lt_g {q r} : g q < g r ↔ q < r := by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, le_g, le_g]
  obtain ⟨u, cu, ur, au⟩ := principal_cut
    (le_g.mp (by rw [eq, er]; exact ptMap_mono f hle)) hx hy
  have hcov : g q ⋖ g u := by
    refine ⟨lt_g.mpr cu.lt, fun w hw hw' => ?_⟩
    have ew : w ∈ Set.range g := by
      rw [rg]; exact hw'.le.trans ((le_g.mpr ur).trans_eq er)
    obtain ⟨v, rfl⟩ := ew
    exact cu.2 (lt_g.mp hw) (lt_g.mp hw')
  obtain ⟨z, ez⟩ := hf.isHomeomorph.surjective (g u)
  have dim (w) : dimCl (ptMap f w) = dimCl w :=
    dimCl_of_homeo hf.isHomeomorph.homeomorph w
  refine ⟨z, hf.isHomeomorph.isEmbedding.isInducing.specializes_iff.mp ?_, ?_, ?_⟩
  · rw [ez, ← er]; exact le_g.mpr ur
  · rw [ha z u ez, not_not]; exact au
  · rw [← dim x, ← dim z, ← eq, ez]
    exact h.locallyFiniteExpansion.dimCl_covBy hcov

variable [ChartedAPI k]

lemma Charted.cut_dim (hx : Charted X) {L : QC.Line X} {s : L.sheaf.Sec}
    (d : Dense s.nonvanishing) {n} (h : PureDim X n)
    {x} (hp : Minimal (· ∉ s.nonvanishing) x) :
    dimCl x + 1 = n := by
  have hy := hx.hasDimAtlas
  have := hy.quasiSober
  have o := s.isOpen_nonvanishing L.isLine.isBundle
  obtain ⟨y, my, yx⟩ := pt_exists_isMin x
  have ny : y ∈ s.nonvanishing := by
    have hd : DenseRange (ptMap (X.onSet s.nonvanishing).ι) := by
      rwa [DenseRange, range_ptMap_onSet]
    obtain ⟨z, hz⟩ := (hx.openImm (openImm_onSet o)).hasDimAtlas.dense_lift hd y
    apply Specializes.mem_open (my hz) o
    exact (range_ptMap_onSet _).subset (Set.mem_range_self z)
  obtain ⟨U, f, hf, hs⟩ := hx.atlas
  have dim := hf.domain.charted.hasDimAtlas.dimCl_etale hy hf.etale
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, yx', rfl⟩ := hy.goingDown hf.etale.smooth.flat yx
  have e (z) : z ∈ (s.pull f).nonvanishing ↔ ptMap f z ∈ s.nonvanishing := by
    rw [s.nonvanishing_pull L.isLine.isBundle]; rfl
  obtain ⟨p, hp₁, hp₂, hp₃, Y, hY, ⟨i⟩⟩ := hf.domain
  obtain ⟨z, hz, nz, ed⟩ := cut_at ((PerfectEquiv.of_isIso p i.hom).comp (.proj _ _))
    (QP.finiteType Y).locallyFiniteType (L := L.pull f) (s.pull f) yx'
    ((e y).mpr ny) (mt (e x).mp hp.prop)
  have le := ptMap_mono f hz
  rw [le_antisymm (dimCl_le le) (dimCl_le (hp.2 (mt (e z).mpr nz) le)), dim, ← ed,
    ← dim, h _ my]

private lemma pure_iff {f : X ⟶ Y} (hx : Charted X) (hy : Charted Y)
    (hf : Etale f) (hs : Function.Surjective (ptMap f)) {d} :
    PureDim X d ↔ PureDim Y d := by
  have hm := hx.hasDimAtlas.isMin_etale hy.hasDimAtlas hf
  have he := hx.hasDimAtlas.dimCl_etale hy.hasDimAtlas hf
  constructor
  · intro h y my
    obtain ⟨x, rfl⟩ := hs y
    exact (he x).trans (h x ((hm x).mp my))
  · exact fun h x mx => (he x).symm.trans (h _ ((hm x).mpr mx))

private lemma pure_iff_base {f : X ⟶ Y} {U V : Space k}
    (hf : Etale f) (hs : Function.Surjective (ptMap f))
    (hu : Charted U) (hv : Charted V)
    {a : U ⟶ X} {b : V ⟶ Y} (g : U ⟶ V) (sq : IsPullback a g f b)
    {d} : PureDim U d ↔ PureDim V d :=
  pure_iff hu hv (hf.base sq) (fun v => by
    change v ∈ Set.range _
    rw [sq.flip.range_ptMap]
    exact hs _)

lemma Charted.pureDim_prod (hx : Charted X) (hy : Charted Y)
    {n m} (h : PureDim X n) (h' : PureDim Y m) :
    PureDim (X ×ₛ Y) (n + m) := by
  obtain ⟨U, f, hf, fs⟩ := hx.atlas
  obtain ⟨V, g, hg, gs⟩ := hy.atlas
  have hu := hf.domain.charted
  have hv := hg.domain.charted
  apply (pure_iff_base hf.etale fs (hu.prod hy) (hx.prod hy) (prod.map f (𝟙 Y))
    (.of_bot (prod.isPullback U Y) rfl (prod.isPullback X Y))).mp
  apply (pure_iff_base hg.etale gs (hu.prod hv) (hu.prod hy) (prod.map (𝟙 U) g)
    (.of_bot (prod.isPullback U V).flip rfl (prod.isPullback U Y).flip)).mp
  have := hf.domain.qcSepScheme
  have tu := hf.domain.locallyFiniteExpansion
  have tv := hg.domain.locallyFiniteExpansion
  have flat : Flat (toPt U) := by
    have h : Flat (toPt U ≫ (ptIso k).hom) := .of_onCharts
      (fun _ _ _ => (flat_from_field _ (Field.toIsField k)).spec)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      h.comp ((OpenImm.of_isIso (ptIso k).inv).locally _)
  have sq := prod.isPullback U V
  exact Flat.pureDim (flat.base sq) (tu.base sq)
    (hf.domain.prod hg.domain).locallyFiniteExpansion tv
    (((fibersPureDim_toPt_iff tu n).mpr ((pure_iff hu hx hf.etale fs).mpr h)).base sq)
    ((pure_iff hv hy hg.etale gs).mpr h')

end OAI.NumberTheory.Langlands.AG
