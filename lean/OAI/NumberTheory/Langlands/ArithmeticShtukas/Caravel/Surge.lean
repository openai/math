module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Muse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Fan
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Kindling
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Douse
import OAI.NumberTheory.Langlands.LatticeModifications.Hilt

/-! # The triangle of gusts transports a slot test down both rhumb lines -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Filter Topology Confluence Bench
open scoped Ac

variable {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}

variable {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C} {ac : Active H}
  [Brew] {r : s.Repeat} {D : Stored S ac} {b : s.Floor H}

variable {h : x.Helm} {c : Plan.Burn q j P B} {lock : c.Locker} {w : j.Lights}

variable {z : Chart x} {a : x.Flag} {f : z.Fees}

variable {g : z.Gust h}

namespace Chart

omit [Wires.ExtensionKit] [Serre.Available] [Brew] in
private theorem swung {T : TriCat.{0}} {X X' Y Z Z' : T}
    (u : X ≅ X') (w : Z ≅ Z') (f : X ⟶ Z) (g : X' ⟶ Y) (a : Y ⟶ Z) (b : Y ⟶ Z')
    (square : u.inv ≫ f = g ≫ a)
    (triangle : a ≫ w.hom = b) : Spoke f (g ≫ b) := by
  refine ⟨u, w, ?_⟩
  rw [← cancel_epi u.inv, Iso.inv_hom_id_assoc, ← Category.assoc, square,
    Category.assoc, triangle]

variable [BladeLaw] [BareLaw]

variable (L : z.Licensed h f a)
    (A : Alarm q g L.live f.slow P B)

private abbrev spun : L.live.late.obj B.late ⟶ (z.blade h).obj A.Z :=
  (L.cohort.blade.gusset z.p.c).shoot (i := L.live.cleat B) A.t

omit [Brew] in
private theorem portSpoke (chain : h.Chains)
    (f₀ : Thread.Arr P.slow B.slow) (f₁ : Thread.Arr P.late B.late) (hf₀ hf₁)
    (rel : (h.replayScope z.m).WireRel P.upright B.upright f₀ f₁) :
    Spoke (C := z.late.C.triCat)
      ((z.replay h).h.map (L.live.slow.map P.slow B.slow f₀ hf₀ ≫ g.launch L.live B A.t))
      (L.live.late.map P.late B.late f₁ hf₁ ≫ spun L A) := by
  let o := L.cohort.replay.gusset z.p.c
  obtain ⟨n, t⟩ := chain.top.triangle_gusset L.cohort.thin L.cohort.replay L.cohort.blade
    g o (L.cohort.blade.gusset z.p.c)
  exact swung (T := z.late.C.triCat)
    (o.chi (g.v (L.live.cleat P))) (n.app A.Z) _ _ _ _
    (o.send_ply (v := a.slow) (X := P.upright) (Y := B.upright)
      L.live.slow L.live.late P.slow.2 B.slow.2 P.late.2 B.late.2 rfl rfl L.wind.late
      f₀ hf₀ f₁ hf₁ rel (g.launch L.live B A.t))
    (t.shoot (i := L.live.cleat B) A.t)

omit [Brew] in

private theorem starboardSpoke (chain : h.Chains)
    (f₀ : Thread.Arr P.horizon B.horizon) (f₁ : Thread.Arr P.late B.late)
    (hf₀ : Thread.Supported x.horizon.portside f₀) (hf₁)
    (rel : (h.internScope z.m).WireRel P.X B.X f₀ f₁) :
    ∃ (Z : z.horizon.C.Obj) (t : L.live.horizon.obj P.horizon ⟶ Z),
      Spoke (C := z.late.C.triCat) ((z.intern h).h.map t)
        (L.live.late.map P.late B.late f₁ hf₁ ≫ spun L A) := by
  let d := L.cohort.drop.gusset z.p.c
  let o := L.cohort.intern.gusset z.p.c
  obtain ⟨n, t⟩ := chain.bottom.triangle_gusset L.cohort.drop L.cohort.intern L.cohort.blade
    d o (L.cohort.blade.gusset z.p.c)
  let u : L.live.horizon.obj B.horizon ⟶ (z.drop h).obj A.Z :=
    d.shoot (i := L.live.cleat B) A.t
  refine ⟨_, L.live.horizon.map P.horizon B.horizon f₀ hf₀ ≫ u, ?_⟩
  exact swung (T := z.late.C.triCat)
    (o.chi (d.v (L.live.cleat P))) (n.app A.Z) _ _ _ _
    (o.send_ply (v := a.skiff) (X := P.X) (Y := B.X)
      L.live.horizon L.live.late P.horizon.2 B.horizon.2 P.late.2 B.late.2 rfl rfl L.wind.late
      f₀ hf₀ f₁ hf₁ rel u)
    (t.shoot (i := L.live.cleat B) A.t)

private theorem surge (lit : A.Lit r c) (F : Fuel q j r D b) (e : h.Engine r D b)
    (basic : z.depot.BasicLaw) :
    Flame L.live f lock b := by
  refine fan basic L A lit F e (spun L A) ?_ ?_ ?_
  · exact fun f hf hl => portSpoke L A e.chains f _ hf hl
  · exact fun f w hf hr => starboardSpoke L A e.chains f _ hf hr
  intro w flight hl hr θ
  have sharp := L.cohort.blade.sharp e.clear (L.cohort.blade.gusset z.p.c)
  exact sharp.ply (v := a.skiff) (X := P.X) (Y := B.X)
    L.live.base L.live.late (flight.aurora F e z.m)
    P.base.2 B.base.2 P.late.2 B.late.2
    rfl (f := c.portLine) (g := c.starboard w) hl hr (flight.daily F z)
    A.t z.p.zone θ

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open LatticeModifications Emission Lab

/-- Caravel principle under API laws. -/
public theorem survives [BladeLaw] [BareLaw] [BookLaw] [Price.InitialAPI]
    [DayLaw] [SealLaw] [BUP.Law] :
    Law := by
  constructor
  intro _ _ _ K _ _ _ s _ C _ _ _ _ r D b x q j z a f h vq L F e dock g P B A
  obtain ⟨c, lit⟩ := A.exists_burn vq F.laws F.extracts F.seed
  obtain ⟨lock⟩ := c.locker (Confluence.berth_bank s F.seed)
  exact Chart.douse L dock vq F A.bound (Chart.surge (lock := lock)
    L A lit F e (bareLaw K z.p.c).toBasicLaw)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
