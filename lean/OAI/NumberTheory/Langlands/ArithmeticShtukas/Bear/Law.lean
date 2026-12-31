module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.OnePinLaw.OnePin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.CacheOracle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Pod.Take
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Propagate
import OAI.NumberTheory.Langlands.Price.IsIntegral.HeartLength

/-! Bearing positive reading kits through a Studio. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Cache Flight

open scoped Ac

theorem onePinLaw [CanvasLaw] : OnePinLaw := onePin

theorem podLaw [CanvasLaw] [SkyAPI] [OracleLaw] : PodLaw := by
  have deep : Deep := fun _ m => m.integral.iMeasured_complete m.complete
  intro ι U L c b _ M _ v P Ω X a u up g base paid
  obtain ⟨ρ,r,⟨p,n,ok⟩,ch⟩ := paid
  obtain ⟨Y, master⟩ := MintLaw.rich U.heart
  have y := master.toGood
  let := y.metal.integral.iMeasured
  have := deep Y.metal y.metal
  obtain ⟨d⟩ := u.sightline c y
  obtain ⟨T,q,t⟩ := g.through u.rich.resolves d base y
  have le : p ≤ 0 := fun i => (n i).le
  obtain ⟨x,z,h,w⟩ := Pod.take u up y g r le ok t ch
  obtain ⟨_,ass⟩ := h 0 le
  let R := Row.mk _ T q
  have arr : Oracle.Array (Rays.sky U Y ρ) Ω R :=
    ⟨p,n,⟨x,z⟩,fun b hb => (h b hb).elim fun _ g => ⟨_,_,g⟩⟩
  obtain ⟨Z,cash,e,eq⟩ :=
    (OracleLaw.power (Rays.path u up r y) Ω).lift R arr (B := X)
      (Iso.refl _) _ ass.mass ass.attains.ge (fun m hm => by
        erw [Iso.refl_hom,Category.id_comp]
        exact w m hm)
  exact ⟨Z,cash, Pod.propagate deep u g y (Pod.collect t e eq)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
