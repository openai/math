module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Remarkable
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Athena.Accept
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.EncoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Raiment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bravo.Applause
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sonata
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Restrict

/-!
# Extension by a tower

Attach tower-law ingredients, assemble the concerts, then equip
each actor with a timbral.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [HaveStabilizers]

section Motion
variable [FieldBook] [HaveSC] [SecantAPI]

theorem Athena.credible (W : Athena g) [W.B.Valid] [W.T.Valid]
    [PicardLoc W.T.K] [PicardLaws W.T.K] [PicardFinite W.T.K] [AuthenticPolicy g W.T.K]
    (hr : ∃ n, g.split = W.P.K n) : W.Credible where
  reaches := hr
  authentic := inferInstance
  winning := AuthenticPolicy.winning g
  second := HaveSC.sc W.T
  secant := SecantAPI.laws W.T
  loc := inferInstance
  picard := inferInstance
  finite := inferInstance
  absorption := FieldBook.absorption W.T
  donor := FieldBook.donor W.T
  scope := FieldBook.scope W.T
  placement := FieldBook.placement W.T
  hushing := FieldBook.hushing W.T

end Motion

section Concert
variable [VelocityKit.{0}]
variable [Bandstand.EncoreAPI] [YearLaws]

theorem Pallas.booked (W : Pallas g)
    [W.B.Valid] [W.T.Valid] [W.Credible] [W.Musical] [W.Opening]
    (h : W.f.Headliner) :
    W.EncoreLaw := by
  have sanc := Bandstand.EncoreAPI.sanctioned W.T g (Athena.Credible.reaches (W := W.toAthena)) h
  exact W.encore fun S hs => (sanc S hs).mono (W.box_subset S)

end Concert

section Timbral
variable [Serre.Available.{0}] [Brew] [Blend]
variable [Display.Kit] [Low.ChurchAPI] [Raiment] [Maestro]

namespace Agora

variable (W : Agora g)
variable [W.B.Valid] [W.T.Valid] [W.Credible] [W.Musical]

theorem hire (d : Donor W.T.K) (h : d.p ∉ g.S₀)
    (L : Low.Dock (W.act d h).A (W.act d h).R.F) (fit : L.Fits (W.act d h).R.door) :
    ∃ t, W.Engagement d h t ∧ ∃ v : (W.cantata d h).Virtuoso L,
      t.pod = ((W.cantata d h).guitar v.toFingered).pod := by
  have b := W.bravo d h
  have v := b.virtuoso L
  obtain ⟨_, _, _, hs⟩ := Raiment.slots d _ _ L v b.chorus b.staged b.rhythm
  obtain ⟨t, valid, hp, thin⟩ := Timbral.build (W.act d h) _ v.warm hs (W.bright d h)
  exact ⟨t, ⟨valid, thin, L, v, fit, hp⟩, v, hp⟩

end Agora
end Timbral

variable [FieldBook] [HaveSC] [SecantAPI]
variable [VelocityKit.{0}] [Serre.Available.{0}] [Brew] [Blend]

variable [ProductLawsAPI]
variable [Bandstand.EncoreAPI] [YearLaws]
variable [Festival.VoucherAPI] [Concerto] [RankQuotients.{0}]
variable [Display.Kit] [Low.ChurchAPI] [Raiment] [Maestro]

/-- Go upstairs, assuming Picard laws already provided. -/
theorem Olympus.assemble
    {P : (V : Palace g.setup) → [V.Excellent] → (T : Tower V.B) → [T.Valid] →
      Marking V.B → Prop}
    (consume : ∀ W : Olympus g, [W.Remarkable] → ∀ m, W.MixesWith m → P W.toPalace W.T m)
    (W : Palace g.setup) [W.Excellent]
    (T : Tower W.B) [t : T.Valid] [pic : HasPicard T.K]
    [aLoc : PicardLoc T.K] [l : PicardLaws T.K] [f : PicardFinite T.K]
    [LevelPolicy T.K] [AuthenticPolicy g T.K]
    (hr : ∃ n, g.split = W.P.K n)
    (ink : Marking W.B) (suit : W.f.SuitableInk ink) :
    P W T ink := by
  let A : Athena g := ⟨W.toAtrium, T⟩
  have credible : A.Credible := A.credible hr
  let := W.center
  let r := W.root
  choose w hw using fun d h => A.accept_at W.headliner ink suit d h
    (A.stored d.p d.eval).attained
    (r d.p d.eval).s (r d.p d.eval).actual (r d.p d.eval).site
    (r d.p d.eval).landed.cast.symm (r d.p d.eval).sings
  let G : Agora g := { W with toPallas := ⟨A, w⟩ }
  have m : G.Musical := ⟨fun d h => (hw d h).1⟩
  have e : G.EncoreLaw := G.booked W.headliner
  choose timbral ht using fun d h => G.hire d h (r d.p d.eval).D (r d.p d.eval).fit
  let V : Olympus g := ⟨G, timbral⟩
  have engaged : V.Engaged := ⟨fun d h => (ht d h).1⟩
  have : V.Remarkable :=
    ⟨(inferInstance : W.Excellent), t, credible, m, e, engaged,
      fun d h => ⟨(hw d h).2.2, (ht d h).2⟩, ⟨ink, suit, fun d h => (hw d h).2.1⟩⟩
  exact consume V ink (fun d h => (hw d h).2.1)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
