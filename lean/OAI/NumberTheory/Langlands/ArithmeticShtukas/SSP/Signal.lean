module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Beacon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Battery

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Socket at a step and signal criterion for a beacon. -/

open Session
open WireSys
open scoped Ac

variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B]
  [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]
  {Ω : Store.{0}} {D : ChartBook Ω}
  [Serre.Available.{0}]
  {k : PackOn D K} {x : Case K A Ω} {y : Case K B Ω} [y.w.Sound]
  {I : Type} {U : UFrame I} {v : y.w.F.Scales 1} {q : Session U y.w v}

@[expose] def Signal (Y : Socket k y) (Q : Socket k (stage q)) : Prop :=
  ∀ (t : D.Chart) {X : K} (p : I → y.wire.wireSys.pred (k.bat t ⊗ₒ X)),
    Q.core.close t ((Stack U B).sub ((stage q).wire _) p) =
      (q.cutUL y.wire).cls fun i => Y.core.close t (p i)

theorem Signal.beacon {Y : Socket k y} {Q : Socket k (stage q)}
    (s : Signal Y Q) {P : Socket k x} {c : Chart I x y}
    {e : x.wire.wireSys.Emb (stage q).wire.wireSys}
    (f : ∀ (_ : I) {X}, x.wire.wireSys.pred X → y.wire.wireSys.pred X)
    (h : ∀ {X} (p : x.wire.wireSys.pred X),
      e p = (Stack U B).sub ((stage q).wire X) (fun i => f i p))
    (m : ∀ i t {X} (p : x.wire.wireSys.pred (k.bat t ⊗ₒ X)),
      (c i).sp (P.core.close t p) = Y.core.close t (f i p)) :
    Beacon P Q e c := by
  intro t X p
  rw [h p, s]
  exact congrArg _ (funext fun i => (m i t p).symm)

theorem exists_signal [Reamp.{0}]
    (Y : Socket k y)
    {ρ : Ω.Hom (Depot U Ω)}
    (a : (ofCategory (Stack U B).cat).Amplifier
      ((k.after y.wire).after (U.rankedDiagT B)) q.stock.sys)
    (d : a.Dances ρ q.stock.ctrl.storage)
    (u : ∀ t (X : (Stack U B).cat) (p : ∀ i, Sb (y.wire (k.bat t) ⊗ₒ X.rep i)),
      a.close t ((Stack U B).sub ((stage q).wire (k.bat t) ⊗ₒ X) p) =
        (Stack U y.w.C).sub (q.stock.F X) (fun i => Y.amp.close t (p i))) :
    ∃ Q : Socket k (stage q), Signal Y Q ∧ Q.amp.Dances ρ q.stock.ctrl.storage := by
  obtain ⟨b,db,h⟩ := adjust (compound k y.wire (U.rankedDiagT B)) d
  obtain ⟨Q,rfl⟩ := exists_socket (x := stage q) b
  refine ⟨Q,?_,db⟩
  intro t X p
  rw [Q.close]
  specialize h t (X := (stage q).wire X)
  change ∀ z, Q.amp.close t z = a.close t ((aid _ ▷ₐ ((stage q).wire X)).push z) at h
  erw [h]
  have em := congrArg IsoA.inv (IsoA.ext (stage_mul q (k.bat t) X))
  change _ = (Stack U B).map ((stage q).wire (k.bat t ⊗ₒ X))
    ((stage q).wire (k.bat t) ⊗ₒ (stage q).wire X)
    (fun _ => (y.wire.mul (k.bat t) X).inv) at em
  have ten (x y : (Stack U B).cat) : aid x ⊗ₐ aid y = aid _ := by simp
  erw [ten, Mor.aid_push, em, ← ULPlan.sub_push, u]
  exact congrArg ((Stack U y.w.C).sub (q.stock.F ((stage q).wire X)))
    (funext fun i => (Y.close t (p i)).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
