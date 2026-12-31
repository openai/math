module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap

/-!
# Gleaming cap towers

Gleam actions on caps via pane evaluations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam

open Local Studio


open Function
open scoped DC Tower LiftChain
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {K L : Set D} {a b c d : D} {s t : ℝ}
variable {p : ℕ} [Fact p.Prime] {X : Warp R D} {ι : Type*} {n : ι → Pin →+o D}
variable {S T : List (ℝ →+o D)} (g : Gleam p X n)


/-- Action on a cap tower seen at the given axis. -/
def capAct (i) (h : ∀ m, (X.F m).CapSeen (timer p (n i)) S K d) :
    Light p →+* (X.cap S K d ⟶l X.cap S K d) :=
  (X.cap S K d).assemble (fun m => (g.lit m i).capAct (h m)) (by
    intro m k le r x
    apply (X.F m).cap_ext
    intro t ht
    rw [X.capEval_down, Lit.capAct_eval, Lit.capAct_eval, X.capEval_down]
    exact g.down le i _ _ r _)

theorem capAct_f (i) (h : ∀ m, (X.F m).CapSeen (timer p (n i)) S K d) (r m) :
    (g.capAct i h r).f m = (g.lit m i).capAct (h m) r := rfl

theorem capAct_to (i) (src : ∀ m, (X.F m).CapSeen (timer p (n i)) S K d)
    (tgt : ∀ m, (X.F m).CapSeen (timer p (n i)) T L c)
    (j : ∀ m, (X.F m).CapTo S K d T L c) (r) :
    (X.capMap j).comp (g.capAct i src r) = (g.capAct i tgt r).comp (X.capMap j) := by
  ext m x
  exact (g.lit m i).cap_nat (src m) (tgt m) (j m) r x

theorem commute_capAct (i j)
    (h : ∀ m, (X.F m).CapSeen (timer p (n i)) S K d)
    (k : ∀ m, (X.F m).CapSeen (timer p (n j)) S K d) (r s) :
    Commute (g.capAct i h r) (g.capAct j k s) :=
  LiftChain.hom_ext _ (fun m => Lit.Comm.cap ((g.clock m).comm i j) (h m) (k m) r s)

def capOne (i) (K : Set D) (d : D) :
    Light p →+* (X.cap [timer p (n i)] K d ⟶l X.cap [timer p (n i)] K d) :=
  g.capAct i (fun m => (X.F m).capSeen_of_mem (List.mem_cons_self ..))

theorem capOne_f (i) (K : Set D) (d : D) (r m) :
    (g.capOne i K d r).f m = (g.lit m i).capOne K d r := rfl


theorem capAct_eval (i) (h : ∀ m, (X.F m).CapSeen (timer p (n i)) S K d)
    (t) (ht : 0 ≤ t) (r) :
    (X.capEval S K d t ht).comp (g.capAct i h r) =
      (g.slotAct i (fun m => h m t ht) r).comp (X.capEval S K d t ht) := by
  apply LiftChain.hom_ext
  intro m; ext x
  exact (g.lit m i).capAct_eval (h m) t ht r x

theorem capAct_slot (i) (src : ∀ m, (X.F m).Seen (timer p (n i)) K d)
    (tgt : ∀ m, (X.F m).CapSeen (timer p (n i)) S K d) (r) :
    (X.slotCap S K d).comp (g.slotAct i src r) =
      (g.capAct i tgt r).comp (X.slotCap S K d) := by
  apply LiftChain.hom_ext
  intro m
  exact DC.Hom.ext (LinearMap.ext fun x => (g.lit m i).cap_slot (tgt m) (src m) r x)

theorem capAct_up (i) (src : ∀ m, (X.F m).CapSeen (timer p (n i)) S K d)
    (tgt : ∀ m, (X.F m).CapSeen (timer p (n i)) S K c) (le : d ≤ c) (r) :
    (X.capUp S K le).comp (g.capAct i src r) =
      (g.capAct i tgt r).comp (X.capUp S K le) :=
  g.capAct_to ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam

