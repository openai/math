module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sparkler
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prize.Rims
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerBurst

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cure

/-!
# Sparkler brightness with washing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Teller Wall Forge

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {f : Face} {Q : Counter S f}

/-- Fee and axis at a given direction. -/
abbrev bid (Q : Counter S f) (z) := rate (I := I) (Q.ledger.width z) (Q.ledger.yaw z)

namespace Sparkler

abbrev rod (s : Sparkler M Q.Yaw) (n : ℕ) (z : Q.ι → ℚ) :=
  s.axis n (Q.ledger.width z) (Q.ledger.yaw z)

/-- Yearly resource certificate, with cure ingredients for protected divisors. -/
structure Glows (s : Sparkler M Q.Yaw) (e : Edict M Q.Yaw Q.ι) (n : ℕ)
    (o : Office M Q.Yaw) : Prop extends s.Empowers e n where
  washes {z : Q.ι → ℚ} (pos : Q.ledger.heading.cone.Pos (Lab.qr z))
    {E : I → Tokens} {k : I → ℕ} (g : Tendsto k e.st.U.f atTop)
    {q : Motion M (n+1)} :
    (s.rod n z).Slice e.st E k (bid Q z) 1 q →
    ∀ (d : Q.E) (y), Q.Protected (Lab.qr y) d →
      o.Washes e.st Q.ledger.heading (Q.bill d) y ⟨_, bid Q z 1, q⟩

variable {w : Wharf M} {Q : Counter S w.st.F} {s : Sparkler M Q.Yaw}
    {v : Viewer M} {D : Deposit w.st v Q}

theorem glows [Deposit.BillingLaw] {n} (window : D.Window w)
    (rank : ∀ b i A, (M.bench i).rank (s.spark b i A).carrier = 1)
    (cap : D.Capital s.reel) (dim : D.orchard.dim ≤ n) :
    s.Glows (D.edict w) n D.office where
  rank := rank
  guard := by
    intro b i A _ _
    change w.guard.accepts ..
    rw [window.guard]
    trivial
  bright h le := window.toPosted.bright h (cap _ _ h).1 (dim.trans le)
  washes := by
    intro z pos E k g q slice d y p
    apply window.washes d y p
    have live := window.toPosted.ledger.openAt_of_pos pos
    have sched := window.toPosted.scheduled live (cap _ _ live).1 dim g zero_lt_one slice
    obtain ⟨Y,rad,setup,m,perf,adm⟩ := sched
    refine ⟨Y,rad,setup,m,perf,adm,?_⟩
    change Q.ledger.heading.cone.Pos (Lab.qr (Q.ledger.heading.lab (rate _ _ 1)))
    rw [label_rate]
    exact pos

end Sparkler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

/-!
# Burst criterion with cure
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Teller Wall Forge Prize

namespace Sparkler

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {f : Face} {Q : Counter S f} {s : Sparkler M Q.Yaw}
    {e : Edict M Q.Yaw Q.ι} {n : ℕ}

def Warms (s : Sparkler M Q.Yaw) (e : Edict M Q.Yaw Q.ι) (n : ℕ)
    (a : Crew M Q.Yaw) : Prop :=
  ∀ (z : Q.ι → ℚ), Q.ledger.heading.cone.Pos (Lab.qr z) →
  ∀ E k, Tendsto k e.st.U.f atTop →
  ∀ q, (s.rod n z).Slice e.st E k (bid Q z) 1 q →
    let l : Launch M Q.Yaw := ⟨n+1, bid Q z 1, q⟩
    (∃ r b, l.OK e r b) →
    ∀ d, e.head.eff (Q.bill d) → ∀ y, Q.Protected (Lab.qr y) d →
      ∀ r, a r → Reader.Late r e (Q.bill d) y l

theorem cure [BurstLaw] [e.st.U.CI] (basic : e.Basic)
    (hd : e.head = Q.ledger.heading) (ledger : Q.ledger.Valid)
    {a : Crew M Q.Yaw} (emp : s.Empowers e n) (warm : s.Warms e n a)
    (d : Q.E) (z₀) (u : Q.Protected (Lab.qr z₀) d) :
    a.Cure e (Q.bill d) z₀ := by
  have eff : e.head.eff (Q.bill d) := by rw [hd]; exact Q.accord.eff d
  refine ⟨eff,?_⟩
  intro z pos r b hr _ A hA x hx
  rw [hd] at pos
  let good (l : Launch M Q.Yaw) := l.OK e r b → ∀ y, Q.Protected (Lab.qr y) d →
    ∀ r, a r → Reader.Late r e (Q.bill d) y l
  have offer : Offers e (s.rod n z) (bid Q z) :=
    offersPaid hd emp (ledger.openAt_of_pos pos)
  have burst : (s.rod n z).Burst (bid Q z) e good := by
    refine ⟨offer.bright.axis,offer.early,fun ne => (ne offer.mark).elim,?_⟩
    intro E reserve
    obtain ⟨k,g⟩ := UFrame.CI.exists_tendsto e.st.U
    refine Slow.affordable ⟨k,g,fun k g _ => ⟨offer.stock E k,?_⟩⟩
    intro q sl
    refine ⟨offer.bright.license E reserve k g _ one_pos _ sl,fun ok => ?_⟩
    exact warm z pos E k g q sl ⟨_,_,ok⟩ d eff
  obtain ⟨q,ok,away,before,late⟩ := BurstLaw.launch burst basic r b hr A hA x hx
  refine ⟨_,ok,away,before,alongYaw hd z,?_⟩
  filter_upwards [((Q.open_protected d).preimage Lab.continuous_qr).mem_nhds u] with y p
  exact late ok y p

end Sparkler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
