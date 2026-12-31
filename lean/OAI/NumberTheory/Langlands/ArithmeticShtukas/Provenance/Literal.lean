module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.VitrineRank
public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireSquare.ModelTI

/-!
# A coefficient formula for motion

On rank dress, with group motion on passive cuts.
A single tensor autoequivalence of the model for this motion,
and its use to compute all matches, including matches on slots.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Couture WireSys Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X : WireSys B.N} [Reamp.{0}]
variable {I : Type} (U : UFrame I) (h : Hallway M g) (d : RankDress X.op M)

/-- Display a cut on slots as in the rank glass criterion. -/
abbrev slot (A : B.N.op) (k : book.Chart) (x : Sb (d.m.wire (M.bat k ⊗ₒ A))) :
    d.port.sys.pred A :=
  d.glass.amp.close (X := d.expand A) k x

abbrev blank (A : B.N.op) (x : Sb (d.m.wire A)) : d.port.sys.pred A :=
  d.glass.amp.base (X := d.expand A) x

/-- Read a passive cut (opposite) on the model. -/
abbrev printedOpposite (A : B.N) (x : X.pred A) : Sb (d.m.wire A.op) :=
  d.m.cut (X.toOp _ x)

variable (e : X.Emb X)

abbrev pipeHere (i : I) :=
  pipe h d (.id U) (fun _ => h.look d) (fun _ _ => e.spec) i

/--
All matches computed by this square, using coefficient cuts (with slots).
-/
structure Literal (s : WireSquare d.m.wire d.m.wire) : Prop where
  equiv : s.emb.IsEquiv
  action : s.cut.comp d.m.cut = d.m.cut.comp e.op
  closed (i A k x) (y : I → d.port.sys.pred A) :
    (pipeHere U h d e i).rel (slot d A k x) y ↔ slot d A k (s.cut x) = y i
  bare (i A x) (y : I → d.port.sys.pred A) :
    (pipeHere U h d e i).rel (blank d A x) y ↔ blank d A (s.cut x) = y i
  passive (i A) (x : X.pred A) (y : I → X.pred A) :
    (facet ((UFrame.Branch.id U).over i) (fun _ => e.spec)).rel x y ↔
      s.cut (printedOpposite d A x) = printedOpposite d A (y i)

lemma slot_full (A : B.N.op) (y : d.port.sys.pred A) :
    ∃ k x, slot d A k x = y := d.glass.full y

omit [Reamp] in
private lemma here_iff {A : Type} [MetricSpace A] (i : I) (x : A) (y : I → A) :
    Tendsto (fun j => dist x (y j)) (((UFrame.Branch.id U).over i).f) (𝓝 0) ↔ x = y i := by
  have t := tendsto_pure_nhds (fun j => dist x (y j)) i
  change Tendsto (fun j => dist x (y j)) (pure i) _ ↔ _
  refine ⟨fun h => dist_eq_zero.mp (tendsto_nhds_unique t h), fun h => ?_⟩
  rw [← dist_eq_zero.mpr h]
  exact t

variable [HasWireExtensions.{0}]

lemma literal_emb (onto : e.Surjective) :
    ∃ s, Literal U h d e s := by
  obtain ⟨s,hs⟩ := d.m.liftModel d.m e.op
  have act {A} (x : X.op.pred A) : s.cut (d.m.cut x) = d.m.cut (e.op x) :=
    congrArg (fun f => f x) hs
  refine ⟨s,?_,hs,?_,?_,?_⟩
  · apply s.isEquiv d.m.dense d.m.dense
    intro A y
    obtain ⟨x,rfl⟩ := d.m.surjective y
    obtain ⟨x,rfl⟩ := Emb.surjective_op onto x
    exact ⟨d.m.cut x,act x⟩
  · intro i A k x y
    have display (a) : slot d A k (d.m.cut a) = d.direct.close k a :=
      (d.on_slots k a).symm
    obtain ⟨x,rfl⟩ := d.m.surjective x
    erw [act,display,display,pipeHere,piper]
    exact here_iff U i _ y
  · intro i A x y
    have display (a) : blank d A (d.m.cut a) = (h.look d).special.sp a :=
      (d.on_base a).symm
    obtain ⟨x,rfl⟩ := d.m.surjective x
    erw [act,display,display,pipeHere,piper0]
    exact here_iff U i _ y
  · intro i A x y
    rw [printedOpposite,printedOpposite,act,Emb.app_inj,Emb.op_apply,
      (X.toOp _).injective.eq_iff]
    exact here_iff U i (e x) y

lemma literal {G : Type*} [Group G] (a : X.RightAct G) (z : G) :
    ∃ s, Literal U h d (a.act z) s :=
  literal_emb _ _ _ _ (fun _ x => ⟨a.act z⁻¹ x,a.act_act_inv _ _⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
