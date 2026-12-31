module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Clutch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Brake
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.ClutchRead
import OAI.NumberTheory.Langlands.Price.CuffRead
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Move
import OAI.NumberTheory.Langlands.TriCat.Cuffed.CuffFF
import OAI.NumberTheory.Langlands.Reservoir.TipLift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.CleanEstimate

/-!
# Braking via the clutch
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}


namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

variable [Brew] {d}
variable {l : d.Stock} (p : d.Press l) {w h : Win} (k : d.Clutch l h w)
variable (z : CY (l w)) (v : z.Valid)

variable [Db.Law]

include p v

private lemma mark {Z : z.C} (e : z.i.obj Z ≅ d.shortX h w)
    {a : d.wr} (t : Win) (ht : t ≤ w)
    (f : tip d.U d.R.P w ht a ⟶ z.Γ.obj Z) :
    ∃ (g : Arr a d.box), ∃ hg, ∀ b ∈ floors,
      (l w).read b (z.L.map f ≫ z.β Z) =
        (l w).read b ((l w).plate g hg ≫ (l w).T.map k.q) := by
  -- lift the cuff and the effective arrow
  let := v.full_i
  let := v.faithful_i
  obtain ⟨q,c,sq⟩ := k.cuff.lower_full v.include_exact z.seed e
  have cΓ : Cuffed (z.spot.inv ≫ z.Γ.map q) :=
    (c.map v.exact_Γ).of_iso z.spot (Iso.refl _) (by simp)
  obtain ⟨u,r,cu,eqn⟩ := tip_lift _ _ _ ht f _ cΓ
  obtain ⟨g,hg,eg⟩ := z.drive v sq r eqn
  refine ⟨g,hg,fun b hb => ?_⟩

  -- read in the chosen floor.
  have hy := ((k.cuff.map (l w).s.tgt.exact).of_iso (Iso.refl _)
    (((l w).T.mapIso e).symm)
    (q' := (l w).T.map k.q ≫ ((l w).T.mapIso e).inv)
    (by simp)).chain.ioc (d.heartbeat hb (p.slender w))
  have slim := d.heartbeat hb (p.slim w a)
  exact (d.price w).readIm_cuffed (p.charge w)
    ⟨(d.price w).high_iso slim.1 (z.window a).symm,
      (d.price w).low_iso slim.2 (z.window a).symm⟩
    hy (cu.map v.exact_L) (z.window a) ((l w).T.mapIso e) eg

omit p v [Serre.Available] [Wires.ExtensionKit] [Brew] [Db.Law] in
private lemma balance (h w D : Win) (r : ℝ) :
    (h : ℝ) / w * r = (D : ℝ) / w * ((h : ℝ) / D * r) := by
  have : (D : ℝ) ≠ 0 := D.2.ne'
  field_simp

theorem brake (runs : d.Runs l) (a : d.wr) (wash : Washed (fun w => (l w).badge a)) :
    z.Brake a := by
  intro ε he
  filter_upwards [wash.estimate w ε he] with h est
  intro Z e t ht f B s tri
  obtain ⟨le,D,hD,cheap⟩ := est
  obtain ⟨k⟩ := runs h w le
  obtain ⟨kD⟩ := runs h D hD
  obtain ⟨g,hg,first⟩ := mark p k z v e t ht f
  obtain ⟨n,hn,g',hg',s',last⟩ := kD.backward p g hg
  obtain ⟨b,hb,endcost⟩ := cheap n hn g' hg' s'

  refine ⟨b+1, ⟨by linarith only [hb.1], by linarith only [hb.2]⟩, ?_⟩
  have vread :
      (l w).yy ((d.price w).lower (b+1) B) =
        (l w).yy ((l w).T.obj (z.i.obj Z)) - (l w).read b (z.L.map f ≫ z.β Z) :=
    (sub_eq_iff_eq_add.mpr (by
      rw [add_comm]
      exact (sub_eq_iff_eq_add.mp
        ((d.price w).readIm_eq (p.charge w) b tri).symm))).symm
  rw [vread, first b hb, k.forward p g hg hb,
    balance h w D, ← last b hb, k.quiet p e]
  exact endcost

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
