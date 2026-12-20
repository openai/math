module

public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.CallsDef
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EILimitDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-!
# Passing vertical-horizontal comparison to energy limits
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Energy Filter Topology

class CompareLimit : Prop where
  theorem_all
    {B : Blocks} {v : Dims B}
    {ι : Type} {u : Ultrafilter ι} [FreeUl u]
    {L : ι → Type 1} [∀ i, RankLat (L i)]
    {M : Type 1} [RankLat M] {C : RankCone u L M}
    {d : ∀ i, Deg (L i) (Form v)} {D : Deg M (Form v)} {e : ι → Euler v} {E : Euler v}
    {x : ι → Form v} {X : Form v}
    {h : ∀ i, Deg (L i) ℝ} {H : Deg M ℝ}
    {s : ∀ i, Set (L i)} {S : Set M}
    {β : ℝ} {c : ι → ℝ} {c₀ : ℝ}
    (hd : EILimit C d D e E) (tight : EITight u d)
    (hx : Tendsto x u (𝓝 X))
    (px : ∀ᶠ i in u, 0 ≤ x i)
    (hh : Relax u C.Rep h H)
    (eh : ∀ᶠ i in u, (h i).EBase)
    (visStage : ∀ᶠ i in u, IsSublattice (s i) ∧ ⊥ ∈ s i ∧ ⊤ ∈ s i)
    (visRec : ∀ a ∈ S, ∃ aa, C.Rep aa a ∧ ∀ᶠ i in u, aa i ∈ s i)
    (visLat : IsSublattice S)
    (visReg : ∀ a, D.Reg a → a ∈ S)
    (hb : 0 < β)
    (hc : Tendsto c u (𝓝 c₀))
    (q : ∀ᶠ i in u, ((d i).test (x i)).Compare (h i) (s i) β (c i))
    (agree : ∀ᶠ i in u, ∀ a, (d i).Reg a →
      (h i).Reg a ∧ ((d i).test (x i)).deg a = (h i).deg a) :
    ELimit C h H ∧ (D.test X).Compare H S β c₀ ∧ (D.test X).CallsAgree H S

end OAI.NumberTheory.BSD.RADCOM.Deg
