module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vocal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# From bilateral agreement of quotes to Coincides

Use a single short palette for the test. On the solo cut admitting d
at lag zero, the two tests of MatchesRange (against d and against the
clear donor) both apply to the *same* salary, factor common. This pays
for the intersection needed to join payrolls, cf. horizontal comparison
in manuscript caps part.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]
variable {w : Street g K L}

/-- Absolute claim of the horizontal mission, at lag zero.
Price in mission units (amplitude not yet applied). -/
abbrev quoteAt (e : Estate w) (d : Donor K) (hd : d.p ∉ g.S₀)
    (b : Spark g) (c : Multiplier) (i : w.R.Pad mainU) :
    (w.R.hub w.D b.face i).C.Obj → ℂ :=
  (w.Q d hd).rClaim (w.r d hd) (e.a d hd) (fun _ => c) b.face b.face
    (fun _ => g.plainLag (w.Q d hd).scope 0 b.colors) i

def Agreement (e : Estate w) : Prop :=
  ∀ (v : Vista g K) (d : Donor K) (h : v.Fresh d) n (c : Multiplier),
  ∃ (b : Spark g) (i : w.R.Pad mainU), b.Short ∧
    w.R.Salaried (v.soloPlan d 0) n (b.palette mainU) i ∧
    quoteAt e d h.good b c i = quoteAt e v.clear h.vista.good b c i

variable {e : Estate w} {o : e.Payroll} {b : Spark g} {i : w.R.Pad mainU}

/-- Each matching roster reads a shown lag-zero quote. -/
theorem read_quote (near : e.NearAccounts o) (short : b.Short)
    {p : AbsPlan g K} {n} (salary : w.R.Salaried p n (b.palette mainU) i)
    (d : Donor K) (hd : d.p ∉ g.S₀) (sh : p.Shows d 0) (c : Multiplier) :
    o.pay p.vista c (b.palette mainU) i d hd (e.galaxy.orbit d hd).z =
      g.amp p.vista.r • quoteAt e d hd b c i := by
  have hv : FoldView d 0 (b.palette mainU) b.colors := by
    simpa only [Spark.rotated, Lists.highLag_zero, Spark.atTurn_zero] using
      (Spark.rotated_view (b := b) (k := 0) (d := d))
  have h := near.cash d hd sh salary c hd hv (fun j _ => short.all_range d j)
  have eq : e.galaxy.refund d hd 0 = _ :=
    (e.galaxy.orbit d hd).refund_const d 0
  rw [eq] at h
  have hf : p.vista.factor d 0 = g.amp p.vista.r := by
    simp only [Vista.factor, Lists.highLag_zero, sub_zero]
  rw [hf] at h
  exact h

omit [Serre.Available.{0}] in
theorem shows_clear (p : AbsPlan g K) : p.Shows p.vista.clear 0 :=
  ⟨.inl ⟨rfl,rfl⟩, .zero, le_rfl, monotone_const, by rw [Donor.frobs_zero]; exact .one⟩

omit [Serre.Available.{0}] in
theorem shows_here {v : Vista g K} {d} (h : v.Fresh d) :
    (v.soloPlan d 0).Shows d 0 :=
  (show v.Call d 0 from
    ⟨h, .zero, le_rfl, monotone_const, by rw [Donor.frobs_zero]; exact .one⟩).showsSolo

theorem accounts (hq : Agreement e) (near : e.NearAccounts o) : e.Accounts o where
  toNearAccounts := near
  coincides v d h n c := by
    obtain ⟨b, i, short, salary, ht⟩ := hq v d h n c
    refine ⟨_,_,salary, ?_⟩
    exact (read_quote near short salary d h.good (shows_here h) c).trans
      ((congrArg (g.amp v.r • ·) ht).trans
        (read_quote near short salary v.clear h.vista.good (shows_clear _) c).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence
