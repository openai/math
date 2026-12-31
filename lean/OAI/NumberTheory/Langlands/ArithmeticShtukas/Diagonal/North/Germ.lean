module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Watches
public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# Germ presentation of the reference

Apply the germ law in the **whole** product, thus not needing to factor the
tie through the horizontal system. The active axis is x (different from y).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
open FundamentalCurve ArithmeticIntersections TimeGroup Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {J : Type} [Finite J]
  [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [LevelSampleAPI] [HaveDiagActual] [ActiveAPI]
  {x y : J}

theorem germ (hx : x ≠ y) (e : T.Active x) [e.Valid]
    (h : ∀ q f, ∃ s : Site M (T.prod J), Watches e q f s) :
    ∃ b : Breeze M (T.prod J), Source x y b := by
  have := e.laws.tower_valid
  have hor : e.tower.sample.IsHorizon 1 := LevelSampleAPI.horizon .full
  obtain ⟨γ, _⟩ := hor.exists_return _ (Ultrafilter.of_le atTop) 1
  let θ := γ.theta e.tower.sample
  let z (i : PIndex e.base.P) := 1 * θ⁻¹ * tauBack i.1
  let a (i) := (T.diagLaws hx).tangent (z i)
  let f (i) : (T.prod J).Spec (T.prod J) :=
    { (a i).obs.toSpMap with rk_sp := (a i).rank, sp_cyl _ _ _ := (a i).cyl .. }
  choose s hs using fun i => h i.2 (f i)
  refine ⟨⟨_, ⟨γ.ultra⟩, s⟩, fun i => (hs i).spec, ?_⟩
  intro V I X d hd t p m hp
  have law := HaveDiagActual.germLaw e (.refl J) hx
  rw [T.reindex_refl] at law
  have hlim := law γ (fun _ => θ) tendsto_const_nhds 1 d t p
    (fun i {_} v => (f i).sp (p v)) m hp (fun _ {_} _ => rfl)
  apply hlim.congr
  exact fun i => by simpa using ((hs i).val hd t p m).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
