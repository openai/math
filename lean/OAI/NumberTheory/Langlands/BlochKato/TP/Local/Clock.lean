module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Speed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Project

/-!
# Clocks: a family of Lit actions along many axes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}

namespace Local

variable {F}
open Studio.Fabric

/-- The place condition on a Lit. -/
def Lit.Placed {n : Pin →+o D} (l : Lit p F (timer p n)) : Prop :=
  ∀ (U : Spot p) {K d} (seen : F.Seen (U.stepper n) K d),
    l.act seen.timer U.sector.ind = 1

structure Clock (p : ℕ) [Fact p.Prime] (F : Fabric R D)
    {ι : Type*} (n : ι → Pin →+o D) where
  lit : ∀ i, Lit p F (timer p (n i))
  speed : ∀ i, (lit i).Speed
  comm : ∀ i j, (lit i).Comm (lit j)
  place : ∀ i, (lit i).Placed

namespace Lit
variable {n : Pin →+o D} {l : Lit p F (timer p n)}

/-- Test on spot windows only. -/
theorem placed_test
    (h : ∀ (U : Spot p) (d t) (ht : 0 ≤ t),
      l.act (F.seen_win (d:=d) (U.stepper n) ht).timer U.sector.ind = 1) :
    l.Placed := by
  intro U K d seen
  obtain ⟨t,ht,i⟩ := (F.seen_iff _).mp seen
  ext x
  obtain ⟨x,rfl⟩ := i.same_surj x
  rw [← l.natural (F.seen_win (U.stepper n) ht).timer seen.timer le_rfl i,h U d t ht]
  simp

theorem Placed.off (h : l.Placed) (U : Spot p) (seen : F.Seen (Uᶜ.stepper n) K d) :
    l.act seen.timer U.sector.ind = 0 := by
  have eq := h (Uᶜ) seen
  rw [show Uᶜ.sector = U.sectorᶜ from rfl, Sector.ind_compl,map_sub,map_one] at eq
  simpa using eq

theorem Placed.piece (h : l.Placed) (seen : F.Seen (timer p n) K d)
    (U : Spot p) (ht : 0 ≤ t) (x) :
    Clear.Piece n U t x ((l.act seen U.sector.ind).f x) := by
  constructor
  · rw [cut,l.res seen (F.seen_insert (U.stepper n) ht).timer (Set.subset_insert ..),
      h U (F.seen_insert (U.stepper n) ht)]
    simp
  · rw [cut,l.res seen (F.seen_insert (Uᶜ.stepper n) ht).timer (Set.subset_insert ..),
      h.off U (F.seen_insert (Uᶜ.stepper n) ht)]
    simp

theorem Placed.proj (h : l.Placed) (g : Clear F n)
    (seen : F.Seen (timer p n) K d) (U : Spot p) :
    l.act seen U.sector.ind = g.proj seen U := by
  ext x
  exact g.eq_proj seen U (fun _ ht => h.piece seen U ht x)

/-- Test on the ordinary windows if given CRT. -/
theorem placed_of_win (g : Clear F n)
    (h : ∀ (U : Spot p) (d t) (ht : 0 ≤ t),
      l.win d ht U.sector.ind = g.proj (F.seen_win _ ht) U) :
    l.Placed := by
  intro U K d seen
  obtain ⟨t,ht,i⟩ := (F.seen_iff _).mp seen.timer
  ext x
  obtain ⟨x,rfl⟩ := i.same_surj x
  rw [← l.natural (F.seen_win _ ht) seen.timer le_rfl i,
    show l.act (F.seen_win _ ht) = l.win d ht from rfl,
    h U d t ht,g.proj_nat (F.seen_win _ ht) seen.timer le_rfl i,g.proj_id U seen]

end Lit

namespace Clock
variable {ι : Type*} {n : ι → Pin →+o D}

def reindex {κ : Type*} (c : Clock p F n) (f : κ → ι) :
    Clock p F (n ∘ f) where
  lit i := c.lit (f i)
  speed _ := c.speed _
  comm _ _ := c.comm _ _
  place _ := c.place _

theorem ext_win {c c' : Clock p F n}
    (h : ∀ i d t (ht : 0 ≤ t),
      (c.lit i).win d ht = (c'.lit i).win d ht) : c = c' := by
  have : c.lit = c'.lit := funext fun i => Lit.ext_win fun d _ ht => h i d _ ht
  cases c; cases c'; cases this; rfl
