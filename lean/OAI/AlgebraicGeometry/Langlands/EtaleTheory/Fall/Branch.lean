module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Reduction
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lens
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Spectral

/-! # Reduction to a single fiber component -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

open CategoryTheory NumberTheory.Langlands.AG Space Function HTheory

variable {ℓ : ℕ} [Fact ℓ.Prime] {R : Type} [CommRing R]
    {L K : Type} [Field L] [Field K] {d : ℕ}

private lemma square (g : Forms K)
    {D : Over (spec K)} (hd : CSP D) (h : FibersPureDim D.hom d) :
    Nonempty (Square D d) := by
  have := hd.conn
  have p := (fibersPureDim_spec_iff hd.smooth.locallyFiniteExpansion
    (Field.toIsField K) d).mp h
  obtain ⟨n, ⟨S⟩⟩ := g.square hd
  have := hd.smooth.representable.scheme
  have := pt_quasiSober D.left
  have e := p.dim_eq.symm.trans S.dim_eq
  have : d = n := by exact_mod_cast e
  subst n
  exact ⟨S⟩

variable {Y : Over (spec K)} (c : Components Y)

private lemma connected [Nonempty Y.left.Pt] (only : Subsingleton c.ι) :
    ConnectedSpace Y.left.Pt := by
  obtain ⟨i, -⟩ := c.pieces.cover Classical.ofNonempty
  have surj : Surjective (ptMap (c.inc i).left) := by
    intro x
    obtain ⟨j, hx⟩ := c.pieces.cover x
    rwa [only.allEq j i] at hx
  have := (c.csp i).conn
  exact surj.connectedSpace (continuous_ptMap _)

variable [Concrete]

private lemma pieces (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    Bijective (fun x a => pull ℓ (c.inc a).left i x) :=
  RAdic.pieces ℓ _ c.pieces.openImm (fun _ _ => c.pieces.disjoint) c.pieces.cover i

-- Connectedness of special fiber by looking at H⁰.
private lemma special_conn {X : Spc} [ConnectedSpace X.Pt] [Nonempty Y.left.Pt]
    (f : Y.left ⟶ X) (hf : Back ℓ f) (g : Forms K) (hy : SP Y) :
    ConnectedSpace Y.left.Pt := by
  classical
  obtain ⟨c⟩ := g.components hy
  apply connected c
  constructor
  intro i j
  by_contra hij
  have u (i) : (H ℓ (c.Y i).left).Connected := by
    have := (c.csp i).conn
    exact RAdic.connected ℓ
  let v (i) := (H ℓ (c.Y i).left).one
  obtain ⟨x, hx⟩ := (pieces c ℓ 0).2 (fun a => if a = i then v a else 0)
  obtain ⟨z, rfl⟩ := (hf 0).2 x
  obtain ⟨b, rfl⟩ := (RAdic.connected ℓ).2 z
  have h (a) : b • v a = if a = i then v a else 0 := by
    have := congrFun hx a
    beta_reduce at this
    rwa [map_smul, map_smul, GAlg.Hom.map_one, GAlg.Hom.map_one] at this
  have one : b = 1 := (u i).1 (show b • v i = _ by beta_reduce; rw [h, ite_eq_left rfl, one_smul])
  have zero : b = 0 :=
    (u j).1 (show b • v j = _ by beta_reduce; rw [h, ite_eq_right (Ne.symm hij), zero_smul])
  exact one_ne_zero (one.symm.trans zero)

section

variable (b : Base R L ℓ) {X : Var R} [ConnectedSpace X.obj.left.Pt]
    {Y' : Var K}

lemma Base.square_special (hd : FibersPureDim X.obj.hom d) (g : Forms L)
    {Z : Var L} (z : X.BaseOver b.origin Z) :
    Nonempty (Square Z.obj d) := by
  have := b.populated X z
  have sp : SP Z.obj := ⟨Z.smooth, Z.proper⟩
  exact square g ⟨sp, special_conn _ (b.back X.proper z.sq) g sp⟩ (hd.base z.sq)

/-- The component is everything-on-cohomology; moreover a disjoint
other rational point is impossible. -/
structure Sole (ℓ : ℕ) [Fact ℓ.Prime] {f : R →+* K} (y : X.BaseOver f Y')
    {D : Over (spec K)} (i : D ⟶ Y'.obj) : Prop where
  back : Back ℓ (i.left ≫ y.top)
  forbid (x : basePt K ⟶ Y'.obj) :
    ¬ Disjoint (Set.range (ptMap x.left)) (Set.range (ptMap i.left))

include b in
lemma Base.of_sole (hd : FibersPureDim X.obj.hom d) (g : Forms K)
    {f : R →+* K} (y : X.BaseOver f Y')
    (h : ∀ {D : Over (spec K)} (i : D ⟶ Y'.obj), OpenImm i.left → Square D d → Sole ℓ y i) :
    Back ℓ y.top := by
  obtain ⟨c⟩ := g.components (show SP Y'.obj from ⟨Y'.smooth, Y'.proper⟩)
  have := b.populated X y
  obtain ⟨i, -⟩ := c.pieces.cover Classical.ofNonempty
  have oi := c.pieces.openImm i
  have d' := (hd.base y.sq).etale Y'.smooth.locallyFiniteExpansion oi.etale
  rw [Over.w] at d'
  obtain ⟨S⟩ := square g (c.csp i) d'
  have sole := h (c.inc i) oi S
  have only (j : c.ι) : j = i := by
    by_contra e
    obtain ⟨x⟩ := g.point (c.csp j)
    apply sole.forbid (x ≫ c.inc j)
    refine (c.pieces.disjoint e).mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨ptMap x.left p, (ptMap_comp _ _ _).symm⟩
  have bi (n) : Bijective (pull ℓ (c.inc i).left n) := by
    classical
    constructor
    · intro x y e
      refine (pieces c ℓ n).1 (funext fun j => ?_)
      obtain rfl := only j
      exact e
    · intro x
      obtain ⟨y, e⟩ := (pieces c ℓ n).2 (Function.update 0 i x)
      exact ⟨y, (congrFun e i).trans (Function.update_self ..)⟩
  intro n
  apply ((bi n).of_comp_iff' _).mp
  exact (congrArg Bijective (funext fun x => pull_pull _ _ x)).mpr (sole.back n)

end
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
