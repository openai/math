module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Clearing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Gate.Collapse

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Table journey: field years, then pin years, then epoch

Strict raw gate to full table.
-/

open Filter
open scoped Ac

variable {E : RaceFrames} {Δ : Type} {D : UFrame Δ}
  {B : Ac.{0}} [Abel B] [Measured B] [Tensor B] [TensorMeasured B]
  [Serre.Available.{0}]
  {Ω : Store.{0}} {V : Stock B Ω} {v : V.F.Scales 1}

namespace RaceFrames
variable (E) (D : UFrame Δ)

abbrev stops := E.sF.bind fun _ => D

omit [Serre.Available] in
theorem table_eventually {p : E.Table Δ → Prop} :
    (∀ᶠ k in (E.tableF D).f, p k) ↔ ∀ᶠ i in E.sF.f, ∀ᶠ d in D.f,
      ∀ᶠ j in E.fieldF.f, p ⟨⟨i,d,j.1⟩,j.2⟩ := by
  simp only [tableF,headF,fieldF,UFrame.eventually_bind]

def reorder : (E.tableF D).Reindex ((E.stops D).bind fun _ => E.fieldF) where
  toFun k := ⟨⟨k.1.1,k.1.2.1⟩, erase k⟩
  tendsto' := by
    apply tendsto_def.2; intro p h
    apply (E.table_eventually D).mpr
    change ∀ᶠ k in _, k ∈ p at h
    rw [UFrame.eventually_bind, UFrame.eventually_bind] at h
    exact h

abbrev Hub (B : Ac.{0}) [Abel B] [Measured B] := Gate.Duo E.sF D (Stack E.fieldF B).cat

end RaceFrames

structure Journey (E : RaceFrames) (D : UFrame Δ) (V : Stock B Ω) (v : V.F.Scales 1) where
  q : Session E.fieldF V v
  p : Session D q.stock q.scales
  h : Session E.sF p.stock p.scales
  stop : Session (E.stops D) q.stock q.scales
  t : Session (E.tableF D) V v

open RaceFrames
namespace Journey

variable (j : Journey E D V v)

@[instance_reducible]
def first : Gate j.h.stock j.stop.stock := Gate.collapse (.id _) j.p j.h j.stop

@[instance_reducible]
def last : Gate j.stop.stock j.t.stock := Gate.collapse (E.reorder D) j.q j.stop j.t

@[instance_reducible]
def go := j.first.seq j.last

theorem mul (X Y) : ((j.go.j).mul X Y).hom = aid _ := by
  have h : ((j.first.j).mul X Y).hom = aid _ :=
    Gate.tandemT_mul (.id _) _ X Y
  have k : ((j.last.j).mul (j.first.j X) (j.first.j Y)).hom = aid _ :=
    Gate.tandemT_mul (E.reorder D) _ _ _
  change ((j.last.j).mul _ _).hom ≫ₐ j.last.j.map ((j.first.j).mul X Y).hom = _
  rw [h,AF.map_aid,Mor.seq_aid,k]
  rfl

theorem unit : j.go.j.unit.hom = aid _ := by
  have h : j.first.j.unit.hom = aid _ := Gate.tandemT_unit (.id _) _
  have k : j.last.j.unit.hom = aid _ := Gate.tandemT_unit (E.reorder D) _
  change j.last.j.unit.hom ≫ₐ j.last.j.map j.first.j.unit.hom = _
  rw [h,AF.map_aid,Mor.seq_aid,k]

def boxMove (E : RaceFrames) (D : UFrame Δ) (m : Ω.Move) :
    (Depot D (Depot E.fieldF Ω)).Move :=
  D.cls fun _ => E.fieldF.cls fun _ => m

theorem moves (m : E.epoch → Ω.Move) :
    j.go.Moves (E.sF.cls fun i => boxMove E D (m i))
      ((E.tableF D).cls fun k => m k.1.1) :=
  Gate.Moves.seq
    (Gate.collapse_moves (.id _) j.p j.h j.stop (fun i _ => E.fieldF.cls fun _ => m i))
    (Gate.collapse_moves (E.reorder D) j.q j.stop j.t (fun p _ => m p.1))

theorem send (x : E.epoch → Δ → E.Field → Shelf V) :
    j.go.send (entry j.h fun i => entry j.p fun d => entry j.q (x i d)) =
      entry j.t (fun k => x k.1.1 k.1.2.1 (erase k)) := by
  rw [go,first,Gate.seq_send,Gate.collapse_send]
  exact Gate.collapse_send (E.reorder D) j.q j.stop j.t (fun p => x p.1 p.2)

variable (X Y : (Hub E D B).cat)

theorem raw
    (f : ∀ i d b, V.arr (((X.rep i).rep d).rep b) (((Y.rep i).rep d).rep b)) :
    j.go.map (Gate.doubleRoll j.p j.h X Y (fun i d => j.q.roll _ _ (f i d))) =
      j.t.roll _ _ (fun k => f k.1.1 k.1.2.1 (erase k)) := by
  unfold go first
  rw [Gate.seq_map, Gate.collapse_roll]
  exact Gate.collapse_roll (E.reorder D) j.q j.stop j.t (j.first.j X) (j.first.j Y)
    (fun i => f i.1 i.2)

theorem raw_passive
    (f : ∀ i d b, Mor (((X.rep i).rep d).rep b) (((Y.rep i).rep d).rep b)) :
    j.go.j.map ((Hub E D B).double _ X Y
        (fun i d => (Stack E.fieldF B).map _ _ (f i d))) =
      (Stack (E.tableF D) B).map _ _ (fun k => f k.1.1 k.1.2.1 (erase k)) := by
  let F := Gate.tandem (.id (E.stops D)) (Stack E.fieldF B).cat
  let G := Gate.tandem (E.reorder D) B
  change G.map (F.map _) = _
  unfold F
  rw [Gate.tandem_raw]
  exact Gate.tandem_raw (E.reorder D) B (F X) (F Y) (fun i => f i.1 i.2)

end Journey
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
