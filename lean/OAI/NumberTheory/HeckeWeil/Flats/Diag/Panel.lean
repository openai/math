module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Gather
public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Machine

/-!
# SIMD read ports for the universal machine
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable {c : Scale}

/-- Check database column against software. -/
def checkColumn (d : Base c) (l : Col c) (p : Row c → Instruction c) : Prop :=
  ∀ r, d (r, l) = (p r).2 (d (p r).1.1) (d (p r).1.2)

lemma checkColumn_iff (p : Software c) (d : Base c) :
    (∀ l, checkColumn d (laneCode c l) (fun r => p (r, laneCode c l))) ↔ Sat p d := by
  constructor
  · rintro h ⟨r, i⟩
    obtain ⟨l, rfl⟩ := (laneCode c).surjective i
    exact h l r
  · exact fun h _ _ => h _

/-- Batch-sized list of tick fields (in execution each lane can request its own list). -/
def pullFields (d : Base c) (ts : Batch c → c.Tick) : Batch c → Fields c :=
  fun i => fields d (ts i)

variable {σ : Type} {D : Deck (σ × c.Lane)} [Slides D]
  {db : σ × c.Lane → Row c → Bool} {k k' : ℕ}

/-- Interpret SIMD rows as database. -/
def tableOf (db : σ × c.Lane → Row c → Bool) (t : σ) : Base c :=
  fun i => db (t, (laneCode c).symm i.2) i.1

@[wire_rule] lemma control_cost (hd : Cost D db k) :
    Cost D (fun s => control (tableOf db s.1)) (k + c.E / c.H) := by
  apply hd.bind
  change Cost _ (fun s => receive default (gather db s
    (fun p => (controlRow c p, firstCol c)))) _
  wire; oom

@[wire_rule] lemma checkColumn_cost
    {p : σ × c.Lane → Row c → Instruction c}
    (hd : Cost D db k) (hp : Cost D p k') :
    Cost D (fun s => checkColumn (tableOf db s.1) (pid s) (p s))
      (k + (k' + c.E / c.H)) := by
  apply hd.bind
  apply (hp.weaken _).bind
  change Cost _ (fun s =>
    let a := gather db s (fun r => (r, pid s))
    let b := gather db s (fun r => (p s r).1.1)
    let d := gather db s (fun r => (p s r).1.2)
    ∀ r, a r = (p s r).2 (b r) (d r)) _
  wire; oom

@[wire_rule] lemma pullFields_cost
    {ts : σ × c.Lane → Batch c → c.Tick}
    (hd : Cost D db k) (ht : Cost D ts k') :
    Cost D (fun s => pullFields (tableOf db s.1) (ts s)) (k + (k' + c.E / c.H)) := by
  apply hd.bind
  apply (ht.weaken _).bind
  change Cost _ (fun s =>
    let b := gather (fun t i p => db t (fieldRow c i p)) s (fun i => stripe c (ts s i))
    fun i => receive (idleData c) (b i)) _
  wire; oom

end OAI.NumberTheory.HeckeWeil.Flats.Diag
