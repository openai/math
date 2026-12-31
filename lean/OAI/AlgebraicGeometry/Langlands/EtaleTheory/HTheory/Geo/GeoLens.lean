module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.QCProd
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Fibers
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoSmooth
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Grass.Pre
import OAI.NumberTheory.Langlands.AG.Grass.Lift
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Preirreducible

/-! # Projective bundles and lenses -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo

open NumberTheory.Langlands
open _root_.CategoryTheory AG Space QIdeal

variable {K : Type} [Field K] {X Y : Over (spec K)}

open QC

lemma basePB (d : ℕ) : IsPB d (toBase (proj K d)) (projO K d) := by
  intro y
  refine ⟨_, _, 𝟙 _, _, 𝟙 _, 𝟙 _, OpenImm.of_isIso _, ⟨y, ptMap_id _⟩,
    .of_id_fst, ?_, rfl⟩
  rw [Category.id_comp]
  exact .of_id_fst

variable {d : ℕ} {M : QC X.left}

abbrev PB (M : QC X.left) := Over.mk (Grass.π M 1 ≫ X.hom)
abbrev projPB (M : QC X.left) : PB M ⟶ X := Over.homMk _ rfl

private lemma trivialize [IsScheme X.left] (hm : M.HasRank d) (y : X.left.Pt) :
    ∃ (U : Space ℤ) (j : U ⟶ X.left),
      OpenImm j ∧ y ∈ Set.range (ptMap j) ∧
      Nonempty ((QC.pull j).obj M ≅ free U (Fin d)) := by
  obtain ⟨A, x, hx, p, rfl⟩ := IsScheme.exists_chart y
  obtain ⟨s, hs, ⟨b⟩⟩ := hm.basis_away x p
  obtain ⟨q, rfl⟩ := exists_primeMap_toAway hs
  refine ⟨_, _, hx.away s, ?_, free_of_basis b⟩
  rw [range_ptMap_ofPoint]
  exact ⟨q, point_map ..⟩

lemma pb [IsScheme X.left] (hm : M.HasRank d) :
    IsPB d (projPB M) (ProjB.O1 M).cls := by
  intro y
  obtain ⟨U, j, hj, hy, ⟨e⟩⟩ := trivialize hm y
  let N := free (spec K) (Fin d)
  let e' : (QC.pull j).obj M ≅ (QC.pull (j ≫ X.hom)).obj N := e
  refine ⟨_, _, _, _, j,
    (Grass.congr 1 e').hom ≫ Grass.pullback (j ≫ X.hom) N 1, hj, hy, Grass.isPullback j M 1, ?_, ?_⟩
  · exact (Grass.isPullback ..).of_iso (Grass.congr 1 e').symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by rfl) (by rfl) (by rfl)
  · change (ProjB.O1 _).cls = (Line.pull _ _).cls
    exact Line.cls_eq (Grass.preIso 1 (Surjective.of_isIso e'.inv)).symm

section
variable [Grass.API]

lemma spPB (hx : SP X) (hm : M.HasRank d) : SP (PB M) :=
  ⟨(Grass.smooth_π hm.isBundle 1).comp hx.smooth,
    (Grass.proper_π (show M.IsFinite from fun _ x => (hm.isBundle x).finite) 1).comp hx.proper⟩

lemma projCSP (d : ℕ) (hd : 0 < d) : CSP (proj K d) := by
  have hm := free_fin_hasRank (spec K) d
  have : Nonempty (Fin d) := ⟨⟨_, hd⟩⟩
  have : Unique (spec K).Pt := ⟨⟨origin K⟩, fun _ => (origin_sub K).allEq ..⟩
  have : IrreducibleSpace (spec K).Pt := { toNonempty := inferInstance }
  have := ProjSpace.irreducible (spec K) (Fin d)
  refine ⟨⟨Grass.smooth_π hm.isBundle 1, Grass.proper_π ?_ 1⟩, ?_⟩
  · exact fun _ x => (hm.isBundle x).finite
  · exact inferInstanceAs (ConnectedSpace (ProjSpace (spec K) (Fin d)).Pt)

lemma projDim (d : ℕ) : dim (proj K (d+1)).left = d := by
  have hx := projCSP (K := K) (d+1) (Nat.zero_lt_succ _)
  have := scheme hx.toSP
  have := hx.conn
  have := pt_quasiSober (proj K (d+1)).left
  have h : FibersPureDim (proj K (d+1)).hom d := by
    have h := Grass.fibersPureDim_π (free_fin_hasRank (spec K) (d+1)) 1
    rw [one_mul, Nat.add_sub_cancel] at h
    exact h
  exact (h (Field.toIsField K) .of_id_fst).dim_eq

end

set_option backward.isDefEq.respectTransparency.types false in
def slot {N : Line X.left} (p : M ⟶ N.sheaf) (h : QC.Surjective p) :
    X ⟶ PB M :=
  Over.homMk (Grass.lift (𝟙 _) M N.isLine p h) (by
    change _ ≫ Grass.π M 1 ≫ X.hom = _
    rw [← Category.assoc, Grass.lift_π, Category.id_comp])

lemma slot_pull {N : Line X.left} (p : M ⟶ N.sheaf) (h : QC.Surjective p) :
    Pic.pull (slot p h).left (ProjB.O1 M).cls = N.cls :=
  Line.cls_eq (Grass.liftIso (𝟙 _) M N.isLine p h)

variable (L : Line X.left)
abbrev pairBundle := L.sheaf.prod (unit _)

lemma pairRank : (pairBundle L).HasRank 2 :=
  fun _ x => (L.isLine x).prod (HasRank.self _)

lemma snd_surj : QC.Surjective (QC.snd L.sheaf (unit _)) :=
  fun _ _ x => ⟨(0, x), rfl⟩

lemma fst_surj : QC.Surjective (QC.fst L.sheaf (unit _)) :=
  fun _ _ x => ⟨(x, 0), rfl⟩

abbrev pairSlot : X ⟶ PB (X := X) (pairBundle L) :=
  slot (N := Line.one _) _ (snd_surj L)

variable [Grass.API]

def lens (hx : SP X) : Lens X L.cls where
  P := PB (pairBundle L)
  p := projPB _
  m := (ProjB.O1 _).cls
  s := pairSlot L
  t := slot (N := L) _ (fst_surj L)
  sp := spPB hx (pairRank L)
  fibers := by
    have := scheme hx
    exact (pb (pairRank L)).fibers
  pull_s := slot_pull (N := Line.one _) _ (snd_surj L)
  pull_t := slot_pull _ _
  full := Over.OverMorphism.ext rfl

lemma lensPB (hx : SP X) (l : Pic X.left) :
    ∃ L : Lens X l, IsPB 2 L.p L.m := by
  have := scheme hx
  cases l with
  | cls L => exact ⟨lens L hx, pb (pairRank L)⟩

lemma forms [IsAlgClosed K] : Forms K where
  spPoint := spPoint
  components := components
  square := square
  integral := integral
  projCSP := projCSP
  projDim := projDim

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
