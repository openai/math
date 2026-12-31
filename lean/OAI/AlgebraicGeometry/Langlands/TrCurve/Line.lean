module
import OAI.AlgebraicGeometry.Langlands.TrCurve.Boundary
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Degree
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.IntegralChart
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Clock.Compact
public import OAI.NumberTheory.Langlands.AG.LineFacts
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.OpenZero

/-!
Geometry of restricting to an open in a line.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve

open NumberTheory.Langlands
open EtaleTheory _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [LynFacts]

omit [LynFacts] in
lemma base_surj (q : etale.Pt (spec k)) {X : Spc} (g : X ⟶ spec k) :
    Function.Surjective (ptMap (pb.fst g q.x)) := by
  intro x
  change x ∈ Set.range _
  rw [(pb.isPullback ..).range_ptMap]
  have : Subsingleton (spec k).Pt := (ptSpec _).injective.subsingleton
  exact ⟨Classical.ofNonempty (α := (spec q.F).Pt), Subsingleton.elim ..⟩

lemma line_geom (q : etale.Pt (spec k)) :
    IrreducibleSpace (pb (Lyn.π _) q.x).Pt := by
  have := (Lyn.facts (spec q.F)).irreducible inferInstance inferInstance
  have sq := Lyn.pullback q.x
  let i : (Lyn (spec q.F)).Pt ≃ₜ _ :=
    ptHomeo (sq.isoIsPullback _ _ (pb.isPullback ..))
  exact i.surjective.irreducibleSpace i.continuous

lemma line_path [Concrete] {U : Spc} {j : U ⟶ Lyn (spec k)}
    (hj : OpenImm j) (hu : Nonempty U.Pt) (c : Clock etale (spec k)) :
    etale.PathBase U ∧ etale.PathBase (pb (j ≫ Lyn.π _) c.p.x) := by
  have proper := (Lyn.facts (spec k)).proper
  constructor
  · have := (Lyn.facts (spec k)).irreducible inferInstance inferInstance
    have := proper.finiteType.locallyFiniteType.locNoetherian
    have := hj.pt.irreducibleSpace
    have := hj.locNoetherian
    exact etale.pathBase U
  · have : LocNoetherianScheme (spec c.p.F) := inferInstance
    have := line_geom c.p
    have := (proper.base (pb.isPullback (Lyn.π _) c.p.x)).finiteType.locallyFiniteType.locNoetherian
    have := (base_surj c.p (j ≫ Lyn.π _)).nonempty
    have hs := hj.base (c.side_pb (Lyn.π _) j)
    have := hs.pt.irreducibleSpace
    have := hs.locNoetherian
    exact etale.pathBase _

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma line_assay [Finite k] [Concrete] [ProperBC] [RibbonTheorem] [LynBeam]
    (inv : InvertibleOn (spec k) ℓ) {U : Spc} {j : U ⟶ Lyn (spec k)}
    (hj : OpenImm j) (hu : Nonempty U.Pt) (ns : ¬ Function.Surjective (ptMap j))
    (c : Clock etale (spec k)) :
    Nonempty (Assay ℓ c (Lyn.π _) (open_border hj)) := by
  obtain ⟨r⟩ := RibbonTheorem.get (Ω := c.p.F) inv hj hu
    (pb.isPullback (Lyn.π _) c.p.x)
  have h := open_border hj
  refine ⟨⟨r,fun A => ?_,fun A => ?_⟩⟩
  · have t := A.small.extend h
    have con := A.lisse.constructible.extend hj.immersion h
    have := (LynBeam.line inv t con 1).constructible.finite c.p
    exact Finite.of_surjective _ (ProperBC.bc (Lyn.facts _).proper t inv c.p 1).2
  · have := line_geom c.p
    have l := A.lisse.iso (A.F.extension h).iso.symm
    exact l.open_zero_pull hj ns (A.F.supported_extend h) (base_surj c.p _)

lemma line_lisse {A : Adic ℓ etale (Lyn (spec k))} (ga : A.Good) :
    ∃ (U : Spc) (j : U ⟶ Lyn (spec k)),
      OpenImm j ∧ Nonempty U.Pt ∧ ¬ Function.Surjective (ptMap j) ∧ (A.pull j).Lisse := by
  let R := Bar.Poly (aff k)
  have : IsDomain R := inferInstanceAs (IsDomain (Polynomial k))
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Polynomial k))
  let t := Lyn.chart (spec k) 0
  let i : Spec R ⟶ Bar (spec k) := Bar.ofSpec (aff k)
  have hi : OpenImm i := OpenImm.of_isIso (Bar.ofSpec _)
  obtain ⟨B,hB,hN,v,hv,w⟩ := ga.stratified (i ≫ t)
  refine ⟨Spec B,v ≫ i ≫ t, hv.comp (hi.comp ((Lyn.facts _).chart_open 0)),
    inferInstance, ?_, w (𝟙 _)⟩
  intro surj
  let x := Classical.ofNonempty (α := (spec k).Pt)
  obtain ⟨y,hy⟩ := surj (ptMap (Lyn.top _) x)
  rw [ptMap_comp,ptMap_comp] at hy
  have bad : ptMap (Lyn.top _) x ∈ Set.range (ptMap (Lyn.chart _ 0)) := ⟨_,hy⟩
  rw [(Lyn.facts _).chart_range] at bad
  exact bad ⟨_,rfl⟩

omit [LynFacts] in
lemma line_compactifiable [Finite k] [CoverCompactAPI] {U : Spc} {j : U ⟶ Lyn (spec k)}
    (hj : OpenImm j) (hu : Nonempty U.Pt) :
    Clock.Compactifiable (Lyn.π _) j := by
  intro V f hf he
  obtain ⟨cc,⟨d⟩⟩ := CoverCompactAPI.field hj hu hf he
  exact ⟨cc.C,cc.i,cc.f,cc.sq,cc.finite,cc.curve.smooth,
    _,_,d.closed,d.complement,d.finite⟩

variable [Finite k]
variable [ProperBC] [ProperAdic] [LynBeam] [Concrete]
  [CoverCompactAPI] [CarouselTheory] [RibbonTheorem]

lemma line_trace_clock (c : Clock etale (spec k)) [IsIso c.turn.σ]
    [Finite (c.Fixed (Lyn.π _))] (u : Clock.Units ℓ c) (hc : c.Arithmetic)
    (A : Adic ℓ etale (Lyn (spec k))) (ga : A.Good) (a : A.Hom A) :
    c.Equation (Lyn.π _) A a := by
  have low := c.low_lyn u.inv
  have proper := (Lyn.facts (spec k)).proper
  obtain ⟨U,j,hj,hu,ns,l⟩ := line_lisse ga
  obtain ⟨path,path'⟩ := line_path hj hu c
  have fin : ((Set.range (ptMap j))ᶜ).Finite :=
    LynFacts.finite (Field.toIsField k) hj.pt.isOpen_range.isClosed_compl
      (by simp)
  rw [c.finite_localize proper u.inv low hj fin ga]
  exact u.open_lisse proper low hj (line_compactifiable hj hu) path path' hc
    (line_assay u.inv hj hu ns c).some l (ga.pull j) _

theorem line_trace [ClockLefschetz] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP Ω p] (ne : ℓ ≠ p)
    {n : ℕ} (hn : n ≠ 0) (card : Nat.card k = p^n)
    {x : spec Ω ⟶ spec k} (hx : GFFixed p n x)
    (A : Adic ℓ etale (Lyn (spec k))) (ga : A.Good) (a : A.Hom A) :
    hx.clock.Equation (Lyn.π _) A a := by
  have inv : InvertibleOn (spec k) ℓ := by
    rw [InvertibleOn.spec_iff,isUnit_iff_ne_zero,Ne,CharP.cast_eq_zero_iff k p]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq (Fact.out) (Fact.out)).mp h).symm
  have : IsIso hx.clock.turn.σ := by
    change IsIso (sp (gFrob Ω p n).toRingHom)
    refine ⟨sp (gFrob Ω p n).symm.toRingHom, ?_, ?_⟩ <;>
      rw [← sp_comp, ← sp_id] <;> congr 1 <;> ext <;> simp
  have facts := Lyn.facts (spec k)
  have := facts.proper.finiteType.representable.scheme
  have := (ClockLefschetz.formula ne _ facts.smooth facts.proper hn hx).1
  refine line_trace_clock _ (Clock.units_gf ne hn hx inv) ?_ A ga a
  exact degree_exists k _ _ (fun y => by rw [card]; exact gFrob_apply_pow (Ω := Ω) p n y)

end OAI.AlgebraicGeometry.Langlands.TrCurve
