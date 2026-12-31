module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Back
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Edge
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.NoetherianConnected

/-! # Setup and reductions for specialization -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

open CategoryTheory NumberTheory.Langlands.AG Space Function

variable {ℓ : ℕ} [Fact ℓ.Prime] {R : Type} [CommRing R] {L K : Type} [Field L] [Field K]

/-- A distinguished geometric point meeting every nonempty
closed subset, and
with proper cohomology unchanged on its fiber. With orientation. -/
structure Base (R : Type) [CommRing R] (L : Type) [Field L]
    (ℓ : ℕ) [Fact ℓ.Prime] where
  origin : R →+* L
  sees : Sees (sp origin)
  wheel : Mu.Wheel (spec R) ℓ
  back {X Y : Spc} {p : X ⟶ spec R} {q : Y ⟶ spec L} {i : Y ⟶ X} :
    Proper p → IsPullback i q p (sp origin) → Back ℓ i

namespace Base

open NumberTheory.Langlands

variable (b : Base R L ℓ) (X : Var R)

/-- The desired base change property. -/
def IsoPull (ℓ : ℕ) [Fact ℓ.Prime] (X : Var R) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] {Y : Var K} {f : R →+* K}
    (y : X.BaseOver f Y), Back ℓ y.top

include b in
lemma finite : Finite (ConnectedComponents X.obj.left.Pt) := by
  let Y := X.change b.origin
  have := Y.proper.finiteType.noetherian
  have : Finite (ConnectedComponents Y.obj.left.Pt) := finite_of_compact_of_discrete
  exact (b.sees.base X.proper.universallyClosed.isClosedMap (X.changeOver _).sq).finite

include b in
lemma surj [Nonempty X.obj.left.Pt] : Surjective (ptMap X.obj.hom) := by
  have hc := X.proper.universallyClosed.isClosed_range
  have ho := (X.smooth.flat.isOpenMap X.smooth.locallyFinitePresentation).isOpen_range
  intro p
  by_contra h
  obtain ⟨x, hx⟩ := b.sees _ hc (Set.range_nonempty _)
  obtain ⟨y, hy⟩ := b.sees _ ho.isClosed_compl ⟨p, h⟩
  rw [show y = x from (ptSpec _).injective (Subsingleton.elim (α := PrimeSpectrum L) _ _)] at hy
  exact hy hx

include b in
lemma populated [Nonempty X.obj.left.Pt] {f : R →+* K} {Y : Var K} (y : X.BaseOver f Y) :
    Nonempty Y.obj.left.Pt := by
  let p : (spec K).Pt := (ptSpec _).symm (⊥ : PrimeSpectrum K)
  obtain ⟨x, h⟩ := b.surj X (ptMap (sp f) p)
  have : x ∈ Set.range (ptMap y.top) := by rw [y.sq.range_ptMap]; exact ⟨p, h.symm⟩
  exact ⟨this.choose⟩

variable {d : ℕ}

include b in
private lemma components [Concrete]
    (h : ∀ Z : Var R, FibersPureDim Z.obj.hom d → ConnectedSpace Z.obj.left.Pt → IsoPull ℓ Z)
    (dim : FibersPureDim X.obj.hom d) : IsoPull ℓ X := by
  have := b.finite X
  intro K _ _ Y f y n
  apply glue
  intro W V i j g hi ci cw sq
  let X' : Var R :=
    ⟨Over.mk (i ≫ X.obj.hom), hi.etale.smooth.comp X.smooth,
      ci.finiteMap.proper.comp X.proper⟩
  have hd : FibersPureDim X'.obj.hom d :=
    dim.etale X.smooth.locallyFiniteExpansion hi.etale
  have s := sq.paste_vert y.sq
  obtain ⟨hy, py⟩ := X'.base_ok s
  exact h X' hd cw (f := f) (Y := ⟨Over.mk (j ≫ Y.obj.hom), hy, py⟩) ⟨g, s⟩ n

private lemma retract {A B C D : Spc}
    (f : C ⟶ A) (g : D ⟶ B) (i : A ⟶ B) (j : C ⟶ D)
    (u : B ⟶ A) (v : D ⟶ C) (hi : i ≫ u = 𝟙 _) (hj : j ≫ v = 𝟙 _)
    (ei : j ≫ g = f ≫ i) (eu : v ≫ f = g ≫ u) (h : Back ℓ g) :
    Back ℓ f := by
  intro n
  have nat x : pull ℓ g n (pull ℓ u n x) = pull ℓ v n (pull ℓ f n x) := by
    rw [pull_pull, pull_pull, eu]
  constructor
  · intro x y e
    have z : pull ℓ u n x = pull ℓ u n y := (h n).1 (by rw [nat, nat, e])
    replace z := congrArg (pull ℓ i n) z
    rw [pull_pull, pull_pull, hi] at z
    unfold pull at z
    rw [RAdic.pull_id] at z
    exact z
  · intro x
    obtain ⟨y, e⟩ := (h n).2 (pull ℓ v n x)
    refine ⟨pull ℓ i n y, ?_⟩
    rw [pull_pull, ← ei, ← pull_pull, e, pull_pull, hj]
    unfold pull
    rw [RAdic.pull_id]
    rfl

include b in
/-- May assume connected total and positive dimension: work
componentwise and with an extra projective-line factor. -/
lemma reduce [Concrete] [LynFacts] [Grass.API]
    (h : ∀ (Z : Var R) (n : ℕ), 0 < n →
      FibersPureDim Z.obj.hom n → ConnectedSpace Z.obj.left.Pt → IsoPull ℓ Z)
    (dim : FibersPureDim X.obj.hom d) : IsoPull ℓ X := by
  let fact := Lyn.facts X.obj.left
  let X' : Var R := ⟨Over.mk (Lyn.π _ ≫ X.obj.hom),
    fact.smooth.comp X.smooth, fact.proper.comp X.proper⟩
  have hd : FibersPureDim (Lyn.π X.obj.left) 1 :=
    Grass.fibersPureDim_π (QC.free_fin_hasRank _ _) 1
  have hd' : FibersPureDim X'.obj.hom (1 + d) :=
    hd.comp dim fact.smooth.locallyFiniteExpansion
      X.smooth.locallyFiniteExpansion fact.smooth.flat
  have hx : IsoPull ℓ X' := b.components X' (fun Z => h Z (1 + d) (by omega)) hd'
  intro K _ _ Y f y
  refine retract y.top (Lyn.map y.top) (Lyn.top _) (Lyn.top _) _ _
    Lyn.top_π Lyn.top_π (Lyn.top_square _).w.symm (Lyn.pullback _).w.symm ?_
  have s := (Lyn.pullback y.top).paste_vert y.sq
  obtain ⟨hy, py⟩ := X'.base_ok s
  exact hx (f := f) (Y := ⟨Over.mk (Lyn.π _ ≫ Y.obj.hom), hy, py⟩) ⟨_, s⟩

end Base

open IsLocalRing

lemma sees_local [IsLocalRing R] (f : R →+* L) [IsLocalHom f] :
    Sees (sp f) := by
  rintro s hs ⟨x, hx⟩
  refine ⟨(ptSpec _).symm (closedPoint L), ?_⟩
  suffices h : ptSpec _ x ⤳
      ptSpec _ (ptMap (sp f) ((ptSpec _).symm (closedPoint L))) by
    exact ((ptSpec _).isInducing.specializes_iff.mp h).mem_closed hs hx
  unfold sp
  rw [ptSpec_ptMap, Homeomorph.apply_symm_apply]
  rw [show primeMap (CommAlgCat.ofHom f.toIntAlgHom) (closedPoint L) = closedPoint R from
    comap_closedPoint f]
  exact specializes_closedPoint _

/-- For strict-local base, the distinguished fiber is over the closed
point; the cohomological assertion for this fiber is proper BC. -/
lemma base_local [Concrete] [ProperBC] [IsAlgClosed L] [IsLocalRing R] [StrictLocal R]
    (f : R →+* L) [IsLocalHom f] [NeZero (ℓ : L)] :
    Nonempty (Base R L ℓ) := by
  let q : etale.Pt (spec R) := ⟨GeoFld.of L, sp f⟩
  have hq : q.Split := StrictLocal.split_point _
  have unit : IsUnit (ℓ : R) :=
    isUnit_of_map_unit f _ (by rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (NeZero.ne _))
  have inv : InvertibleOn (spec R) ℓ := InvertibleOn.onSpec unit
  obtain ⟨w⟩ := wheel_exists q hq (inv q)
  refine ⟨f, sees_local f, w, ?_⟩
  intro X Y p g i hp sq n
  let A := Adic.unit ℓ etale X
  refine Tower.Hom.Bijective.Q (f := A.pullH i n) ?_
  intro m
  have a := ProperBC.bc hp (A.killed m) inv
  apply (congrArg Bijective ?_).mp
    ((a.to q i g sq n).comp ((A.obj m).split_edge_at p q hq n))
  exact funext ((A.obj m).fiberTo_edge p q i g sq.w n)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
