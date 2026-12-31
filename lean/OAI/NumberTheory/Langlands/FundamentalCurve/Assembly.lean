module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SimultaneousScope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Cargo
import OAI.NumberTheory.Langlands.FundamentalCurve.Product.DualCargo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ArtinAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SimultaneousScope.Simultaneous

/-!
# Atlas for a dual-spindle tape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections Boarding Product

theorem assembly_atlas {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    {d : Mixed.DualSpindle B} (h : d.Good) :
    ∃ A : B.R.Bundle, A.Neutral ∧ A.rank = 1 ∧
      let t := d.tape.amplify A
      t.mult = d.tape.mult ∧ KeepsAllPhases d.tape A ∧
      (∃ l : t.Label T.K, T.Simultaneous l) ∧
      ∀ F : GField,
        let l := d.label F
        let l' := l.amplify A
        let K := B.pal F
        l'.Phase (B.artin F) ∧ l'.Priced F ∧
        ∃ c : Cargo d.tape F,
          c.Good l ∧ (∀ v, c.Clustered l K v) ∧
          let c' := amplifiedCargo A c
          c'.Good l' ∧ ∀ v, c'.Clustered l' K v := by
  let := Mixed.Finish.dualSpindleAPI
  let := Tape.Label.artinAPI
  have k := h.laws.artin ⊥
  obtain ⟨A, ah, ar, mu, keeps, both⟩ :=
    SimultaneousScope.proved.simultaneous T d.tape k.tape k.full k.uses
  refine ⟨A, ah, ar, mu, keeps, both, ?_⟩
  intro F l l' K

  obtain ⟨g,c,p,q⟩ := dualCargo h F
  have lab := h.laws.artin F
  obtain ⟨pr,p',q'⟩ := amplify_cargo (l := l) (l' := l') A ah ar (fun _ _ _ => rfl) lab.priced p
  exact ⟨keeps lab.phase, pr, c, p, q, p', fun v => q' _ v (g.spec v) (q v)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
