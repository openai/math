module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus

/-! Reading sensors on abaci. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

open Probe _root_.Filter
open scoped Ac

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {x U c F m}
  {wide : Qty → Prop} {R : Recipe U (x.lamp m) Z} {z : Z}
  {v : seed x U F m} {J : (x.venue U c F m).C.Obj} {u : (showSeed x U c F m).obj v ⟶ J}

theorem Bears.records (h : Bears x U c F m wide R z v u)
    {s} (P : (tower x U F m).test.Pencil d s) :
    Records (U := tower x U F m) (L := F.cone) (c := c) P v u
      (fun t => wide (mat x U F m v (P.f.obj t)).tag.width)
      (fun t => R.k (mat x U F m v (P.f.obj t)).tag.width (mat x U F m v (P.f.obj t)).box z) :=
  fun y i _ => h y i _

section
variable (x U F m)

abbrev Wheel (d : σ → ℕ) := Abacus (x.machine m) Idle (Line ℚ d)

variable (wide R z)

abbrev far (a : Wheel x m d) (v : seed x U F m) (t : Line ℚ d) : Prop :=
  wide (a.plate (program x U F m) v t).tag.width

abbrev cut (a : Wheel x m d) (v : seed x U F m) (t : Line ℚ d) :
    Sb ((a.roll (program x U F m)).obj v t) :=
  R.k (a.plate (program x U F m) v t).tag.width (a.plate (program x U F m) v t).box z

variable (c)

def Sweeps (s) (r : ℝ) (a : Wheel x m d) (v : seed x U F m)
    {J} (u : (showSeed x U c F m).obj v ⟶ J) :=
  Exhibits (H := (tower x U F m).heart) F.cone s (x.venue U c F m).P.price r
    (showSeed x U c F m) (a.roll (program x U F m))
    v u (far x U F m wide a v) (cut x U F m R z a v)
end

variable [CastLaw] [CanvasLaw]

theorem Bears.sweeps_reset
    (h : Bears x U c F m wide R z v u)
    {b} (prod : (program x U F m).Production F.cone b)
    {s} {a : Wheel x m d}
    (cal : a.ruler.Calibrated (program x U F m).edict s) :
    Sweeps x U c F m wide R z s 1 (a.reset (program x U F m)) v u := by
  refine Exhibits.restrict (Records.exhibits (h.records cal.pencil) prod.valid)
    (prod.toStocked.cast.abacus cal.toRuns) ?_
  exact fun t _ o => ⟨o,Mor.aid_push _⟩

/-- Descending a seed edge from an eventual width test using permanent abacus readings. -/
theorem Bears.abacus_edge
    (h : Bears x U c F m wide R z v u)
    {v' : seed x U F m} {J' : (x.venue U c F m).C.Obj} {u' : (showSeed x U c F m).obj v' ⟶ J'}
    (h' : Bears x U c F m wide R z v' u')
    {b} (prod : (program x U F m).Production F.cone b)
    {s} {l : Ruler (x.machine m) Idle (Line ℚ d)}
    (cal : l.Calibrated (program x U F m).edict s) (cov : s.Covers F.cone)
    (e : (program x U F m).seeds.edge v v')
    (hi : let a := Abacus.mk (program x U F m).stamp l
          let r := a.roll (program x U F m)
          ∀ᶠ t in probeHigh d,
            r.live v t ∧ far x U F m wide a v t ∧
            r.live v' t ∧ far x U F m wide a v' t ∧
            Mor.push (r.stroke e t) (cut x U F m R z a v t) ≤ cut x U F m R z a v' t) :
    ∃! g, u ≫ g = (showSeed x U c F m).map e ≫ u' :=
  Records.edge (h.records cal.pencil) (h'.records _) prod.valid cov e hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
