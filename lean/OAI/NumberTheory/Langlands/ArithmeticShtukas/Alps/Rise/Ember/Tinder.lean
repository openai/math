module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Overlap
public import OAI.NumberTheory.Langlands.Peat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares.Tug
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter

/-! D's upper cut sits between the lower cut and the literal pit
even after washing. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Flares Yard
open Lander Dust
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}

/- PARAMETERS -/
variable (R : t.DayRights s l y H)
variable {w : I → ℝ} (W : Covers x d w)
variable (h : x.Status t f d r) (k : x.PageOK m e d n)

variable (P : Tug m) (o : x.Orbit)

abbrev negativeTop (e : Bool) (o : x.Orbit) (i : I) (c : Cell Badge) :=
  wash x.cabin (W.height i) t R.amber.valid _ (x.turns e o i)
    (spool m x.cabin ((g.mill (d.tray i)).cell c).col)
    ((t.issuer (x.host i)).peat s (r i) _ c (h.tray i))

lemma negative_cost (i : I) {c : Cell Badge} (fit : c.Fits (d.tray i).badges) :
    let l := negative R W h e o i
    let v := negativeTop R W h e o i c
    l.col c ≤ v ∧ v ≤ l.pit c ∧
      gap v (l.col c) = (t.issuer (x.host i)).value s (r i) c := by
  obtain ⟨a,b,gap₀,-⟩ := (t.issuer (x.host i)).burn (W.height i)
    (t.charter _ R.mood.charter) (h.sound i) (h.tray i) fit
  let F := wash x.cabin (W.height i) t R.amber.valid _ (x.turns e o i)
    (spool m x.cabin ((g.mill (d.tray i)).cell c).col)
  refine ⟨F.monotone a, ?_, ?_⟩

  · let lift {K C D : Ac.{0}} [Tensor K] [Abel C] [Measured C] [Abel D] [Measured D]
        {F : AF K C} {G : AF K D} {p : Porthole F} {q : Porthole G} {m : Mill K Badge}
        (s : Dust.Pack Unit p q) (l : Layout m p) (v) (h : v ≤ l.pit c) :
        s.sp (fun _ => v) ≤ (s.layout (fun _ => l)).pit c :=
      Mor.push_le_iff.mp (s.sends _ (fun _ => Mor.push_le_iff.mpr h))
    exact lift (wirePack x.cabin (W.height i) t R.amber.valid _ (x.turns e o i))
      (preprint W h s i) _ b
  · have one : F.scale = 1 := epProbe_scale (v := R.amber.valid) ..
    let fee {C D : Ac.{0}} [Abel C] [Abel D] [Measured C] [Measured D]
        {X : C} {Y : D} (W : Wash X Y) (u : W.scale = 1)
        (a b : Sb X) (k : b ≤ a) : gap (W a) (W b) = gap a b := by
      rw [gap,inf_eq_right.mpr (W.monotone k),gap,inf_eq_right.mpr k,
        W.rk_apply,W.rk_apply,u,one_mul,one_mul]
    exact (fee F one _ _ a).trans gap₀

abbrev peats (i : I) (c : Cell Badge) (j : x.cabin.J) :=
  (m.issuer R.mood.polished).peat s (n ⟨i,j⟩) (W.height i) c
    ((k.tray _).trans (h.toArea.tray ⟨i,j⟩).symm)

abbrev positiveTop (i : I) (c : Cell Badge) :=
  load m x.cabin (W.height i)
    (spool m x.cabin ((g.mill (d.tray i)).cell c).col)
    (peats R W h k i c)

lemma positive_pit (i : I) (c : Cell Badge) :
    (positive R W h k P.packs i).pit c =
      load m x.cabin (W.height i) (spool m x.cabin ((g.mill (d.tray i)).cell c).col)
        (fun j => (copy R W h k i j).pit c) :=
  P.pull x.cabin (W.height i) ((g.mill (d.tray i)).cell c).d
    (fun j => (copy R W h k i j).row c)

lemma positive_cost (i : I) {c : Cell Badge} (fit : c.Fits (d.tray i).badges) :
    let l := positive R W h k P.packs i
    let v := positiveTop R W h k i c
    let a := m.issuer R.mood.polished
    l.col c ≤ v ∧
      Tendsto (fun j => a.value s (n ⟨i,j⟩) c)
        x.cabin.V.f (𝓝 (gap v (l.col c))) ∧
      Tendsto (fun j => a.ash s (n ⟨i,j⟩) (W.height i) c)
        x.cabin.V.f (𝓝 (gap (l.pit c) v)) := by
  dsimp only
  have step := fun j => (m.issuer R.mood.polished).burn
    (W.height i) R.mood.charter (k.sound ⟨i,j⟩)
    ((k.tray _).trans (h.toArea.tray ⟨i,j⟩).symm) fit
  let X := spool m x.cabin ((g.mill (d.tray i)).cell c).col
  let gaplim := P.gaps x.cabin (W.height i) X
  let col := fun j => (copy R W h k i j).col c
  let pit := fun j => (copy R W h k i j).pit c
  let peat := peats R W h k i c
  constructor
  · apply gap_eq_zero.mp
    exact tendsto_nhds_unique (gaplim col peat)
      (tendsto_const_nhds.congr fun j => (gap_eq_zero.mpr (step j).1).symm)
  refine ⟨(gaplim peat col).congr (fun j => (step j).2.2.1),?_⟩
  rw [positive_pit _ _ _ _ P]
  exact (gaplim pit peat).congr (fun j => (step j).2.2.2)

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
