module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Guild
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BarePlan.BareUse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Shifts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.UnitMask
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts

/-! Bearing sensors at unary stations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Salaire Cache
open scoped Ac

private theorem soundAt {H : Heart} {V : H.C} (A : Mint H) (K : Set Unit → Sb V) (bot : K ⊥ = ⊤)
    (s : Set Unit) (R : Row (Set Unit) A.metal.C.Obj) (i : R.src ≅ A.up.obj V)
    (n : R ≅ (Row.mk _ _ (collect s K).β).map A.up)
    (eq : n.hom.src = i.hom ≫ A.up.map (𝟙 V)) :
    Reads A (R.cash s) (K s) i := by
  obtain ⟨epi,ker⟩ := collect_unit bot s
  let j := epi.iso (K s).proj_epic (by simpa using ker)
  have hj : (collect s K).β s ≫ₐ j.hom = (K s).proj := by exact epi.iso_hom ..
  refine ⟨Row.tgtIso n ≪≫ A.up.mapIso ⟨j.hom,j.inv,j.hom_inv,j.inv_hom⟩, ?_⟩
  change R.cash s ≫ n.hom.tgt ≫ A.up.map j.hom = _
  simp only [A.up.map_id,Category.comp_id] at eq
  rw [n.hom.comm_assoc,eq]
  change i.hom ≫ A.up.map ((collect s K).β s) ≫ _ = _
  rw [← A.up.map_comp]
  congr 2

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable {x : Years K S} {U : UFrame I} {c : Seal.Mode} {F : Face} {m : S.Records}
variable {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Bay F}
variable {r : Recipe U (x.lamp m) (Set Unit)}

set_option backward.isDefEq.lazyProjDelta false in -- reduce defeq cost at payee
theorem stations [Bonanza] [Guild] [Salaire.Law]
    (up : c.up) (a : Tide.Primed U p s F m) (b : σ.Sound) (l : Tide.ULit σ m r)
    (v : seed x U F m) :
    Bears x U c F m σ.Wide r Set.univ v (radio x U c F m σ.Wide r v).arrow := by
  apply radio_bears
  let g := Payee.bare x U m F c
  have h := single_shifts a b l.live (BarePlan.Lasts.bounty l.kept a (le_refl F))
  have i : g.Installed := Guild.installed h.staff up
  obtain ⟨_,f,t⟩ := (h.market Set.univ).issue c i v
  refine ⟨_,f Set.univ,?_⟩
  intro A s y d q u w
  have gate : (widthGate (.unary (x := x) (m := m) (U := U) (Y := F)) σ.Wide).live
      (g.width v q) (g.fee v q) := ⟨u,w,rfl⟩
  obtain ⟨n,e⟩ := t y d q gate u
  obtain ⟨_,good,_⟩ := l.live
  have rev := good.earns w (g.wave h.staff u)
  have ans := soundAt A _ rev.bot Set.univ (((Row.mk _ _ f).map (g.see A q))) (d.iso v q u) n e
  exact ans

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
