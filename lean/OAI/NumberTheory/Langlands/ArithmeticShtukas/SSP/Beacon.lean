module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Relay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Session.CutRoll

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Bridge from compatibility of a relay with active specialization. -/

open Session
open WireSys
open scoped Ac
variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B]
  [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]
  {Ω S T : Store.{0}} {D : ChartBook Ω}
variable [Serre.Available.{0}]
  {k : PackOn D K} {x : Case K A Ω} {y : Case K B Ω} [y.w.Sound]
  {I : Type} {U : UFrame I} {v : y.w.F.Scales 1}


abbrev stage (q : Session U y.w v) :=
  ({wire := toDiag U y.wire, w := q.stock} : Case K _ _)

variable {q : Session U y.w v}

/-- Compatibility of step and year-round active specializations; it
suffices to check on closed cuts. -/
@[expose] def Beacon (P : Socket k x) (Q : Socket k (stage q))
    (e : x.wire.wireSys.Emb (stage q).wire.wireSys) (c : Chart I x y) : Prop :=
  ∀ (t : D.Chart) {X} (p : x.wire.wireSys.pred (k.bat t ⊗ₒ X)),
    Q.core.close t (e p) =
      (q.cutUL y.wire).cls (fun i => (c i).sp (P.core.close t p))

omit [y.w.Sound] in
theorem stage_unit (q : Session U y.w v) :
    (stage q).wire.unit.hom = (y.unity U).hom := by
  change (U.rankedDiagT B).unit.hom ≫ₐ (U.rankedDiag B).map y.wire.unit.hom = _
  erw [U.rankedDiagT_unit,IsoA.refl_hom,Mor.aid_seq,U.rankedDiag_map]
  rfl

omit [y.w.Sound] in
theorem stage_mul (q : Session U y.w v) (X Y : K) :
    ((stage q).wire.mul X Y).hom = (Case.mul (y.tag U X) (y.tag U Y)).hom := by
  change ((U.rankedDiagT B).mul (y.wire X) (y.wire Y)).hom ≫ₐ
    (U.rankedDiag B).map (y.wire.mul _ _).hom = _
  erw [U.rankedDiagT_mul,IsoA.refl_hom,Mor.aid_seq,U.rankedDiag_map]
  rfl

variable {g : Gate x.w q.stock} {c : Chart I x y}

theorem Beacon.bridge {P : Socket k x} {Q : Socket k (stage q)}
    (full : P.core.Full) {e} (r : Relay P Q g e)
    (h : Beacon P Q e c) : Nonempty (Bridge q g c) := by
  refine ⟨⟨r.iso.app,?_,fun X Y => ?_,fun {X Y} f => ?_⟩⟩
  · rw [← Mor.seq_assoc]
    exact r.iso.unit.trans (stage_unit q)
  · rw [← Mor.seq_assoc]
    exact (r.iso.mul X Y).trans (congrArg _ (stage_mul q _ _))
  · obtain ⟨a,v⟩ := exists_pass (y := stage q) g r.iso f
    obtain ⟨f',rfl⟩ := q.roll_surj _ _ a
    refine ⟨f',?_,v⟩
    have c1 : (q.cutUL y.wire).cls (fun i => (c i).sp (x.graph f)) =
        (q.cutUL y.wire).cls (fun i => y.graph (f' i)) := by
      refine Eq.trans ?_ ((r.graph f _ v).trans (q.cls_graph y.wire X Y f').symm)
      obtain ⟨t,p,d⟩ := full (x.graph f)
      rw [← d,r.close,h]
    have t := (q.cutUL y.wire).tendsto_dist (fun i => (c i).sp (x.graph f))
      (fun i => y.graph (f' i))
    rw [c1,dist_self] at t
    exact t

omit [Abel A] [Measured A] [TensorMeasured A] in
theorem Bridge.moves (b : Bridge q g c)
    (m : ∀ n, g.Moves n (U.cls fun _ => n)) : c.Moves U := by
  intro n f f' h
  rw [b.send_iff] at h ⊢
  rw [← Gate.Moves.send (g := g) (m n),h,q.entry_roll,q.entry_roll,q.move]

omit [Abel A] [Measured A] [TensorMeasured A] in
theorem Bridge.lift (b : Bridge q g c) (f) : ∃ f', ClearsOne U c f f' := by
  obtain ⟨f',e⟩ := q.roll_surj _ _ (g.send f)
  exact ⟨f',(b.send_iff ..).mpr e.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
