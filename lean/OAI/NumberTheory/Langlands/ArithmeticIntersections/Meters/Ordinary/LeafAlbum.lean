module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.Fold
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Album
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Listed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script

/-!
# Ordinary album
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Ordinary

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes} {A B : Lab o.kit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {D : o.replica} {U V : OShell p (fun n => D.seq n)}

open First

abbrev agenda (o : OrdFrame) (T : PlaceTower) (sch : Story.Schedule) (E : Finset Nat.Primes) :=
  First.script T sch.C (fun c : Case o => Boxable E c)

variable [VerticalSystem]

def shot (p : Nat.Primes) (c : Case o) (h : ℝ≥0) : Photo p c.tape.lab :=
  fun j s => echo (c.m.ι j.n) (j.ear.r.tone j.ear.e (CaseData.cube c j.n) j.m h s)

@[instance_reducible] def album (o : OrdFrame) (T : PlaceTower) (sch : Story.Schedule)
    (E : Finset Nat.Primes) : Album (crown o) (agenda o T sch E) where
  sample := fold
  shot p i := shot p i.val
  grant i t := (drum o t).shotOrd i.val

lemma wet (i t h) :
    gleam (crown o) t ((album o T sch E).shot p i h) =
      ((album o T sch E).grant i t).glimpse p h.val := by
  funext j; unfold gleam portrait Lantern.whirl Rollup; simp only [Wheel.mono_spin]; rfl

variable [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow]

omit [PeriodAPI] [PacketAPI] [RowAPI] in
lemma shot_soft {c : Case o} (hc : Boxable E c) (hp : p ∈ E) (h) :
    Soft o.U (shot p c h) := .of_forall fun j s =>
  ((ReadingGlow.cube j.ear.listener _
    ((CaseData.valid c hc j.n).dil (positive s)) hp).tame
      (reds_nonneg (by positivity : (0:ℝ) ≤ j.m) s) (reds_nonneg h.2 s)).echo _


lemma funded : (album o T sch E).Funded E sch where
  on := on o
  sample _ i := ⟨soft i,filed i⟩
  shot hp i := shot_soft i.2 hp
  wet _ := wet
  listed i t := (drum o t).listed_shotOrd i.1
  illum i t := (drum o t).illum_ord i.1 i.2
  paid i t b h := by
    obtain rfl : b = i.val.cost sch.C := h
    exact (drum o t).paid_ord i.1 i.2 sch
  meter _ := score

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
