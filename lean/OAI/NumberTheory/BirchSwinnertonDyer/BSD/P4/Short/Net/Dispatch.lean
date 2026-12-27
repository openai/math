module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Deal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Transit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Splice

/-!
# Extension off an edge: hypotheses for using another spare axis

Over Joint = active + spare. Carrier p on spare, background w on active.

Use an additional spare unary block Z, which we can reach by a
short edge E. For this, the residual twist D of the return lane must
allow transit with E. This will let us compare the window of readings
on y at D to a unary window on Z. We will want all markers up to
length L+r, after trading duration v−w, with near-identity guards
throughout.

For the marked calculation we need transit at D−X too, and
moderate width conditions at the output F (essentially only
needed away from x,y).

Assume seed bounds at unary width v on Z. Need middle marker L,
retaining prefix r; readable through length L+r.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open P2 Log Plus

variable {α I K : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

/-- Width conditions at residual D. Marker range can be specified
separately after choosing edge and width. -/
structure Runway (x : I) (X : Focus s)
    (m : Cost b I) (e : Amount b)
    (D : N.Weft (Plus I)) (E : Edge b.bump.u) (v : Amount b) : Prop where
  gap : E.w ≤ v
  small : Small (rate₀ b) v
  transit (i) : Transit i.v (i.ed E) (D i) (i.profile m) (i.amt e) (i.amt v)
  marked (i w) : Transit i.v (i.ed E) (D i - (iarch (old x) (X i w)).val)
    (i.profile m) (i.amt e) (i.amt v)


variable {A : Walls α K} {B : Walls α (Plus I)} {Z : Walls α Unit}

/-- The spare Z has unary seed data through this return. -/
def SpareSeed (Φ : Drapery R) (C : Catalog R M n) (Z : Walls α Unit)
    (p : N.Ferry) (v : Amount b) (L r : Duration b.bump) : Prop :=
  ∃ boot : Germ.Boot C b.bump Z p.word,
    Nonempty (Germ.SeedTicket Φ boot p.baton (iheft () v) r L (L+r))

omit [Fintype I] [LinearOrder I] in
lemma Ferry.withNew_keys_le (p : N.Ferry) {x : I} {w : N.Fabric I} (k : w.keys ⊆ {x}) :
    (p.withNew w).keys ⊆ (ends x).set := by
  rw [p.keys_withNew]
  refine Set.union_subset (Set.singleton_subset_iff.mpr (.inr rfl)) ?_
  rintro _ ⟨i,hi,rfl⟩
  obtain rfl : i = x := k hi
  exact .inl rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
