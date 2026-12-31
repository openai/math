module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Flame
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Pressure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Spoke
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Haul

/-! # Fan the flame with the two spokes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open Confluence

section
variable {C D : TriCat.{0}} {F : C ⥤ D} {P : Price C} {Q : Price D}
    {u : C → ℝ} {v : D → ℝ}

private theorem read (p : Pass P u Q v F) (hv : IsCharge v)
    {X Y : C} {A B : D} {f : X ⟶ Y} {g : A ⟶ B} (s : Spoke (F.map f) g) (θ : ℝ) :
    Q.readIm v θ g = P.readIm u θ f := by
  obtain ⟨a, b, e⟩ := s
  rw [← Q.readIm_iso hv θ a b e]
  exact Price.readIm_map p.exact p.cut hv p.fee θ f
end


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
variable (law : z.depot.BasicLaw) (L : z.Licensed h f a)
include law L

omit [Abel C] [Measured C] [Brew] in
private theorem replay_pass :
    Pass z.slow.price f.slow z.late.price f.late (z.replay h).h :=
  have c := L.cohort.replay
  .shows ((law.air.passport c).shows (law.base.bench c.src) (law.base.bench c.tgt)
    z.p.zone (.self z.p.zone)) L.priced.calm.replay

omit [Abel C] [Measured C] [Brew] in
private theorem intern_pass :
    Pass z.horizon.price (fun _ => 0) z.late.price f.late (z.intern h).h :=
  have c := L.cohort.intern
  .shows ((law.air.passport c).shows (law.base.bench c.src) (law.base.bench c.tgt)
    z.p.zone (.self z.p.zone)) L.priced.calm.still

theorem fan (A : Alarm q g L.live f.slow P B)
    (lit : A.Lit r c)
    (F : Fuel q j r D b) (e : h.Engine r D b)
    {Z : z.late.C.Obj} (t : L.live.late.obj B.late ⟶ Z)
    (port : ∀ v hv hl,
      (h.replayScope z.m).WireRel P.upright B.upright v c.portLine →
      Spoke (C := z.late.C.triCat)
        ((z.replay h).h.map (L.live.slow.map P.slow B.slow v hv ≫ g.launch L.live B A.t))
        (L.live.late.map P.late B.late c.portLine hl ≫ t))
    (starboard : ∀ (v : Thread.Arr P.horizon B.horizon) (w : j.Lights)
      (_ : Thread.Supported x.horizon.portside v) hr,
      (h.internScope z.m).WireRel P.X B.X v (c.starboard w) →
      ∃ (Y : z.horizon.C.Obj) (r : L.live.horizon.obj P.horizon ⟶ Y),
        Spoke (C := z.late.C.triCat) ((z.intern h).h.map r)
          (L.live.late.map P.late B.late (c.starboard w) hr ≫ t))
    (primary : ∀ w, lock.Flight w b → ∀ hl hr θ,
      z.late.price.readIm z.late.price.Z θ (L.live.late.map _ _ c.portLine hl ≫ t) =
        z.late.price.readIm z.late.price.Z θ (L.live.late.map _ _ (c.starboard w) hr ≫ t)) :
    Flame L.live f lock b := by
  obtain ⟨v, iso, held, rel⟩ := lit.port e
  have left := port _ (A.repeat_support held) (lock.reserve.inlet.support lock.port) rel
  refine ⟨Z, t, ?_, ?_⟩
  · obtain ⟨d, hd, n⟩ := A.narrow
    obtain ⟨_, k, _⟩ := left
    have n' := (replay_pass law L).ioc n
    exact ⟨d, hd, z.late.price.high_iso n'.1 k, z.late.price.low_iso n'.2 k⟩
  intro w fly hl hr
  refine ⟨primary w fly hl hr, ?_⟩
  intro θ hθ
  obtain ⟨s, hs, rel⟩ := fly.starboard F e z.m
  obtain ⟨Y, r, right⟩ := starboard s w hs hr rel
  have calm := L.priced.calm
  change z.late.price.readIm f.late θ _ + _ ≤ z.late.price.readIm f.late θ _
  rw [read (replay_pass law L) calm.valid left, read (intern_pass law L) calm.valid right]
  change _ ≤ (0 : ℝ) - 0
  rw [sub_zero, ← le_neg_iff_add_nonpos_right]
  exact A.repeat_detect calm.valid_slow L.wind.slow v iso held θ hθ

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
