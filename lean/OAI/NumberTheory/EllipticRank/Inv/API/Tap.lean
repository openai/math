module

public import OAI.NumberTheory.EllipticRank.Inv.API.Tape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports} {c d : Ctx α} {X Y : Type}

/-- Block with one exact read and zero starts. -/
@[implicit_reducible] def Ctx.tap (c : Ctx α) (a : ℝ) (f : c.Ω → X) : Block α P :=
  (Tape.tap c a f).block

@[slot_simp] theorem Ctx.slots_tap (a : ℝ) (f : c.Ω → X) :
    (c.tap (P := P) a f).slots = c.toSlotList := rfl

namespace Block.Same

/-- Equivalent taps via matching fibers. -/
theorem tap (r : c.Reindex d) (a : ℝ) (f : c.Ω → X) (g : d.Ω → Y)
    (h : ∀ u v, f u = f v ↔ g (r.b u) = g (r.b v)) :
    (c.tap (P := P) a f).Same (d.tap a g) :=
  ⟨r,fun _ => rfl,
    show AntisymmRel (· ≤ ·) (Test.exact (P := P) a f) (Test.exact a (g ∘ r.b)) from
    ⟨Test.exact_le.mpr fun u v h' => (h u v).mpr (h'.eq (f := g ∘ r.b) le_rfl),
     Test.exact_le.mpr fun u v h' => (h u v).mp (h'.eq (f := f) le_rfl)⟩⟩

theorem tap_fst (a : ℝ) (f : c.Ω → X) (d : Ctx α) :
    ((c.prod d).tap (P := P) a (f ∘ Prod.fst)).Same
      ((c.tap a f).prod (.noop d)) := by
  refine of_eq (.refl (c.prod d)) (by rintro (_|_) <;> rfl) ?_

  change Test.exact (P := P) a (f ∘ (Prod.fst : c.Ω × d.Ω → _)) =
    (Test.exact a (f ∘ Prod.fst) + 0).pull id
  rw [add_zero,Test.pull_id]

theorem tap_snd (c : Ctx α) (a : ℝ) (g : d.Ω → Y) :
    ((c.prod d).tap (P := P) a (g ∘ Prod.snd)).Same
      ((noop c).prod (d.tap a g)) := by
  refine of_eq (.refl (c.prod d)) (by rintro (_|_) <;> rfl) ?_
  change Test.exact (P := P) a (g ∘ (Prod.snd : c.Ω × d.Ω → _)) =
    (0 + Test.exact a (g ∘ Prod.snd)).pull id
  rw [zero_add,Test.pull_id]

theorem tap_noop (a : ℝ) (f : c.Ω → X) (h : ∀ u v, f u = f v) :
    (c.tap (P := P) a f).Same (.noop c) :=
  ⟨.refl c,fun _ => rfl,Test.exact_le.mpr fun _ _ _ => h _ _,Test.nonneg⟩

theorem tap_prod (a : ℝ) (f : c.Ω → X) (g : d.Ω → Y) :
    ((c.prod d).tap (P := P) a (fun v => (f v.1,g v.2))).Same
      ((c.tap a f).prod (d.tap a g)) := by
  refine ⟨.refl (c.prod d),by rintro (_|_) <;> rfl,?_⟩
  let z (v : c.Ω × d.Ω) := (f v.1,g v.2)
  change AntisymmRel (· ≤ ·) (Test.exact (P := P) a z)
    ((Test.exact a (f ∘ Prod.fst) + Test.exact a (g ∘ Prod.snd)).pull id)

  rw [Test.pull_id]
  constructor
  · exact Test.exact_le.mpr fun _ _ h => Prod.ext
      (h.eq (f := f ∘ Prod.fst) Test.fst_le) (h.eq (f := g ∘ Prod.snd) Test.snd_le)
  · exact Test.add_le.mpr
      ⟨Test.exact_le.mpr fun _ _ h => congrArg Prod.fst (h.eq (f := z) le_rfl),
       Test.exact_le.mpr fun _ _ h => congrArg Prod.snd (h.eq (f := z) le_rfl)⟩

theorem tap_pi [Fintype ι] (a : ℝ) (c : ι → Ctx α)
    {X : ι → Type} (f : ∀ i, (c i).Ω → X i) :
    ((Ctx.pi c).tap (P := P) a (fun v i => f i (v i))).Same
      (.pi (fun i => (c i).tap a (f i))) := by
  refine ⟨.refl (Ctx.pi c),fun _ => rfl,?_⟩
  let z (v : (Ctx.pi c).Ω) (i : ι) := f i (v i)
  let t (i) : Test P (Ctx.pi c).Ω := Test.exact a fun v => z v i
  change AntisymmRel (· ≤ ·) (Test.exact a z) ((∑ i, t i).pull id)
  rw [Test.pull_id]
  exact ⟨Test.exact_le.mpr fun _ _ h => funext fun i => h.eq (f := fun v => z v i)
      (Test.le_total t i),
    Test.sum_le.mpr fun i _ => Test.exact_le.mpr fun _ _ h =>
      congrFun (h.eq (f := z) le_rfl) i⟩

end Block.Same

namespace Ctx.Reindex

variable (c d) (e : Ctx α)

def swap : (c.prod d).Reindex (d.prod c) :=
  ⟨Equiv.sumComm c.I d.I,Equiv.prodComm c.Ω d.Ω,
   by rintro (_|_) <;> rfl, by rintro (_|_) x <;> rfl⟩

def assoc : ((c.prod d).prod e).Reindex (c.prod (d.prod e)) :=
  ⟨Equiv.sumAssoc c.I d.I e.I,Equiv.prodAssoc c.Ω d.Ω e.Ω,
   by rintro ((_|_)|_) <;> rfl, by rintro ((_|_)|_) x <;> rfl⟩

end Ctx.Reindex

end OAI.NumberTheory.EllipticRank.Gems
