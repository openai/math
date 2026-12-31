module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Mall
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.Cloud.CloudShade

/-!
# Restricting vacancy

The short cost of **any arrow** agrees across the lamp shade.
Consequently vacancy restricts as well, and a paid EP invoice's
vacancy pivots can be reused at bare sleeve.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Sound
open scoped Ac

variable {B : Bench} {p q : Lamp B} {S : p.Shade q} (h : S.Sound)
include h
variable {X Y : B.N}

lemma short_narrow (f : B.Arr X Y) :
    q.short f = q.factor * (len q.C).rk (q.eye.map f) := by
  rw [short,Length.rk_eq_quot_ker,Mor.ker_seq,Sb.ker_proj,deep,h.zero]
  rw [Length.rk_eq_quot_ker]
  simp

lemma short_wide (f : B.Arr X Y) :
    p.short f = p.factor * (len p.C).rk (S.incl.map (q.eye.map f)) := by
  rw [← (len p.C).rk_epic_seq (h.epic X), ← h.natural]
  rw [short,Length.rk_eq_quot_ker,Length.rk_eq_quot_ker,
      Mor.ker_seq,Mor.ker_seq,Sb.ker_proj,h.ker]


lemma short_agree (f : B.Arr X Y) : p.short f = q.short f := by
  rw [h.short_wide,h.short_narrow,Length.rk,← h.exact.sub_range]
  change p.factor * (len p.C).rk (S.incl.map (q.eye.map f).range.incl) = _
  rw [(len p.C).rk_monic (h.exact.map_monic (q.eye.map f).range.incl_monic), h.length]
  rfl

lemma cost_agree (X : B.N) : p.ν (p.eval X) = q.ν (q.eval X) := by
  rw [h.wide.ν_eval,h.narrow.ν_eval,← h.wide.short_id,← h.narrow.short_id,h.short_agree]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Sound

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open LatticeModifications PIT

structure SameBill {B : Bench} (p q : Lamp B) : Prop where
  ker {X Y} (f : B.Arr X Y) : p.ν (p.eye.map f).ker.obj = q.ν (q.eye.map f).ker.obj
  quo {X Y} (f : B.Arr X Y) : p.ν (p.eye.map f).range.quot = q.ν (q.eye.map f).range.quot

lemma sameBill {B : Bench} {p q : Lamp B} {S : p.Shade q} (h : S.Sound) : SameBill p q where
  ker _ := by rw [h.wide.ν_ker,h.narrow.ν_ker,h.short_agree,h.cost_agree]
  quo _ := by rw [p.ν_coker,q.ν_coker,h.short_agree,h.cost_agree]

lemma vacates {I : Type} {M : Machine I} {p q : Lamps M}
    (eq : ∀ i, SameBill (p i) (q i))
    {H : Hedge M} {x y} {f : Cart.Edge H x y} :
    Vacates f p → Vacates f q := by
  rintro ⟨T,g,u,w,v,ins⟩
  refine ⟨T,g,u,w,?_,ins⟩
  intro A m R δ hd tests fits
  obtain ⟨k,c⟩ := v A m R δ hd tests fits
  exact ⟨Filter.Tendsto.congr' (.of_forall fun i => congrArg (· / _) ((eq i).ker _)) k,
    Filter.Tendsto.congr' (.of_forall fun i => congrArg (· / _) ((eq i).quo _)) c⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT Cart Emporium

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}


omit [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
private lemma same_glow (j : x.Season) (d : Podium B)
    (i : I) (le : x.W i ≤ (j.level i).val) :
    SameBill (j.glow d i) ((Rise.Season.bare (x := x)).glow d i) := by
  cases j with
  | bare => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | paid H =>
    let := d.minusQ
    exact sameBill (d.A.op.shade_sound
      (show Cloud.normalize (x.W₀ i) ≤ Cloud.normalize (H i) from le))

public lemma mall_pivots (h : a.Ground) (k : a.Trail)
    {x y : Sparse a.hedge} {f : (sparse a.hedge).graph.edge x y}
    {c : Invoice Sigma.fst k.saleHedge f}
    (g : c.Pivots k.office.lamp) :
    c.Pivots k.w_lamp :=
  have s (i) : SameBill (k.office.lamp i) (k.w_lamp i) :=
    same_glow a.j _ i.1 (h.width i.1)
  ⟨vacates s g.left,vacates s g.right,vacates s g.via⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
