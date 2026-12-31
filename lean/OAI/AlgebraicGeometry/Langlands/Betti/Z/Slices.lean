module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Finish
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.GeoAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Encore
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Ground
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Spectral

/-!
# Geometry at the point slice

Obtain the geometric inputs for the Betti diagonal argument
from universal resolutions.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z

open NumberTheory.Langlands
open EtaleTheory HTheory _root_.CategoryTheory AG Space DR

variable {X : Over (spec ℂ)} {d : ℕ}

public lemma scope (G : GeoAPI ℂ) : Scope :=
  ⟨G.toForms, G.basePB, G.lensPB⟩

lemma dim_open (G : GeoAPI ℂ) (hx : CSP X)
    {U : Space ℤ} [Nonempty U.Pt] {i : U ⟶ X.left} (hi : OpenImm i) :
    dim U = dim X.left := by
  obtain ⟨n, ⟨S⟩⟩ := G.square hx
  rw [S.dim_eq]
  have f := hi.etale.locallyFiniteExpansion
  have g := hx.proper.finiteType.locallyFiniteType.locallyFiniteExpansion
  have : IsScheme U := (f.comp g).representable.here
  have := pt_quasiSober U
  apply PureDim.dim_eq
  simpa using Flat.pureDim' (hi.locally _) f (f.comp g) g (Field.toIsField ℂ)
    hi.etale.fibersPureDim (G.pure hx S.dim_eq)

lemma point_resolution (G : GeoAPI ℂ) (hx : CSP X) (dimX : dim X.left = d)
    {x : basePt ℂ ⟶ X} (r : Resolution d x) (h : Universal r) (hne : r.I.good.Nonempty) :
    CSP r.B ∧ dim r.B.left = d := by
  obtain ⟨U, i, hi, e⟩ : ∃ (U : Space ℤ) (i : U ⟶ X.left),
      OpenImm i ∧ Set.range (ptMap i) = r.I.good :=
    ⟨_, _, openImm_onSet r.I.isOpen_good, range_ptMap_onSet _⟩
  obtain ⟨j, sq⟩ := r.isoOver.over_square i e.subset
  have hd : DenseRange (ptMap j) := by
    have dh := h.dense
    rwa [r.ideal, QIdeal.good_pull, ← e, ← sq.range_ptMap] at dh
  have : Nonempty U.Pt := by
    obtain ⟨_, y, _⟩ := e ▸ hne
    exact ⟨y⟩
  have := (G.integral hx dimX).irreducible
  have := hi.pt.preirreducibleSpace
  have := hd.preconnectedSpace (continuous_ptMap j)
  have hu : CSP r.B := ⟨r.spB, { toNonempty := Nonempty.map (ptMap j) inferInstance }⟩
  exact ⟨hu, by rw [← dim_open G hu (hi.base sq.flip), dim_open G hx hi, dimX]⟩

variable {c : Chern ℂ}

lemma slices (G : GeoAPI ℂ) (h : Encore c)
    (S : Square X d) (hd : 0 < d) (ρ : Resolution d S.diag) (hu : Universal ρ) :
    Slices S ρ := by
  obtain ⟨r, ru, er⟩ := h.geometry G.spPoint S.spX
    (G.pointCenter S.csp S.dim_eq hd S.pt) (G.point_defines S.spX S.pt)
  obtain ⟨csp, dimB⟩ := point_resolution G S.csp S.dim_eq r ru
    (er ▸ G.point_good S.csp hd S.dim_eq S.pt)
  let f := r.π ≫ S.slice S.pt
  have e : ρ.I.pull f.left = r.I.pull r.π.left := by
    unfold f
    rw [Over.comp_left, QIdeal.pull_comp, G.slice S ρ.I ρ.defines, er]
  obtain ⟨v, w, -⟩ := hu.lift f.left r.s ru.regular (e.trans r.ideal.symm)
  change v ≫ ρ.π.left = f.left at w
  have vv : v ≫ ρ.B.hom = r.B.hom := by
    rw [← Over.w ρ.π, ← Category.assoc, w, Over.w]
  refine ⟨r.B, r.π, Over.homMk v vv, r.I,
    ⟨hd, S.csp, csp, S.dim_eq, dimB, r.defines, ?_, r.isoOver⟩, Over.OverMorphism.ext w.symm⟩
  change ρ.s.ideal.pull v = _
  rw [ρ.ideal, ← QIdeal.pull_comp, w, e]

lemma properSquare {S : Square X d} {ρ : Resolution d S.diag} (hs : Slices S ρ) :
    ProperSquare S ρ where
  slices := hs
  off j ho hd := by
    rw [ρ.defines.pt_range] at hd
    have ht : Set.range (ptMap j.left) ⊆ ρ.I.good := fun _ a b => Set.disjoint_left.mp hd a b
    obtain ⟨v, sq⟩ := ρ.isoOver.over_square _ ht
    have w := sq.w.trans (Category.id_comp _)
    refine ⟨Over.homMk v (by rw [← Over.w ρ.π, ← Category.assoc, w, Over.w]),
      Over.OverMorphism.ext w.symm, ho.base sq.flip, ρ.s.pull_cls_eq_zero v ?_⟩
    rw [ρ.ideal, QIdeal.good_pull, sq.range_ptMap]
    exact Set.preimage_mono ht

public lemma ticketPlus (G : GeoAPI ℂ) (h : Encore c) :
    TicketPlus (T := theory c) Fil where
  toDRLaws := h.laws
  good S hd := by
    obtain ⟨ρ, u, a, b⟩ := h.excision (S.diagonal hd)
    exact ⟨ρ, properSquare (slices G h S hd ρ u), a, b⟩

end OAI.AlgebraicGeometry.Langlands.Betti.Z
