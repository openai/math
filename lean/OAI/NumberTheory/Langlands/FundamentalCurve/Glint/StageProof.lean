module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.StageGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.Compare
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# Single-stage germ law: conclusion

Use the *unary* version of the full-stage germ law in the
target tower. There the column inputs are transported up the
extension, and the row inputs through e; by `length_compare` the
diagonal lengths are the desired ones.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Glint

open Filter TimeGroup ArithmeticIntersections Arith Tower
open scoped Ac Topology

/-! ## Transporting trials -/
section

variable {C D : Ac.{0}} {R : Arith} {F : AF C D} {G : AF D R.B}

private theorem rename_len {v : Arith.Place R} (p : v.Eval) (s : Specialization v) (d : ℝ)
    {V : C → Type} {W : D → Type} {X : C} {I : Type}
    (t : PPTrial V I X) (f : ∀ {Y}, V Y → W (F Y))
    (x : ∀ {Z}, W Z → Sb (R.gen (G Z))) (a : I → ℝ) :
    p.trialLen s d G (t.renameAlong F (Sum.map f id)) x a =
      p.trialLen s d (F.seq G) t (fun i => x (f i)) a := by
  unfold Place.Eval.trialLen Specialization.trial PPTerm.read
  rw [PPTerm.eval_renameAlong]
  -- ext assignments
  congr 3
  funext Y i
  cases i <;> rfl

end

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]

/-! ## Singleton active realization -/

section

variable [ProductLawsAPI] {B' : Base} [B'.R.NeutralTensor]
  (m : Map B.R B'.R) (hm : m.Strong)

/-- Standard realization of the one-axis product via m. -/
@[implicit_reducible]
private def single : T.Active () where
  base := B'
  m := m
  emb :=
    let inv := (T.axis ()).inv (fun _ => T.axis_surjective ())
    let castEmb := WireSys.castEmb (congrArg B'.R.wireOver hm.neutral_seq)
    castEmb.comp (hm.neutralBased.emb.comp (T.D.sub.incl.comp inv))

private theorem single_axis {X} (p : T.unary.pred X) :
    (single m hm).cut (T.axis () p) = hm.wireEmb (T.D.sub.incl p) := by
  change hm.wireEmb (T.D.sub.incl
    ((T.axis ()).inv (fun _ => T.axis_surjective ()) (T.axis () p))) = _
  erw [WireSys.Emb.inv_app]

private theorem single_valid [PersistenceAPI] [B'.Valid] [SecondCountableTopology T.K]
    (hp : B.Preserves B' m) : (single (T := T) m hm).Valid where
  base := by change B'.Valid; infer_instance
  strong := hm
  preserves := hp
  axis p := (single_axis m hm p).trans (hm.wireEmb_app _)
  horizontal {X} p := by
    obtain ⟨u, rfl⟩ := T.axis_surjective () p
    unfold Realization.onWire
    rw [single_axis]
    exact (PersistenceAPI.full T hm hp).maps (T.D.sub.incl_mem u)
  equivariant z p := by
    obtain ⟨u, rfl⟩ := T.axis_surjective () p
    unfold Realization.onWire
    rw [T.actAt_axis, single_axis, single_axis]
    rw [← T.D.eval_incl]
    exact ((PersistenceAPI.full T hm hp).eval z (T.D.sub.incl_mem u)).symm

end

/-! ## Applying the unary formula -/

attribute [local instance] Active.tower_valid

public theorem stageGerm [ActiveWindowCore] [HaveDiagActual] [HaveAtlas] [PersistenceAPI] :
    StageGerm := by
  intro B B' _ _ _ _ T _ _ J _ m hm hp N _ hn y i hi S j hj e he γ θ hθ z s hs X I t a ha
  let r := single (T := T) m hm
  have hv : r.Valid := single_valid m hm hp
  change S.EmbOver r.port r.tower.unary at e
  obtain ⟨A, _, _⟩ := HaveAtlas.valid T
  rw [length_compare r j e A hi hj he hn z hs t a ha]
  let u (h : PIndex r.base.P) := z * (θ h)⁻¹ * tauBack h.1
  let xs h {Y} : RowsCols r.tower N r.tower.unary Y → r.tower.unary.pred Y :=
    Sum.elim id fun b => r.tower.D.action.act (u h) b.val
  refine (r.tower.unaryGermLaw hi γ θ hθ z s _ _ xs a ?_ ?_).congr ?_
  · rintro Y (x | b)
    · exact Or.inl (r.tower.axis_const hi.symm _)
    · exact Or.inr ⟨_, rfl⟩
  · rintro h Y (x | b)
    · exact (((r.tower.diagLaws hi).tangent _).fixed (r.tower.axis_const hi.symm _)).symm
    · exact ((r.tower.diagLaws hi).residue_axis _ _).symm
  · intro h
    dsimp only
    rw [unaryPrimeRead, WinRead.chamber_val, transported, rename_len]
    congr 2
    funext Y k
    rcases k with x | b
    · rfl
    · change (r.tower.D.action.act (u h) (col r b.val)).val = _
      rw [col_act, col_val]
      rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Glint
