module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Receiver.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-! Transfer played paths in a studio -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open EN Digit LatticeModifications Compression RateAtlas.Family

variable {I J Z : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {K : LabelKit} {G : Geo K} {P : Pool G U} {S : Receiver.{0} P V Z}
variable {R : RateAtlas K} {p : Nat.Primes} {Q : Choir R G p}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit}

def track (Q : Choir R G p) (u : Msg ι Unit M) (T : Traj p ι) (t : ℝ) :
    R.Family G M :=
  gather (Q.song u T) t

variable [PlayedAPI] [SpliceAPI] {u : Msg ι Unit M}

lemma track_eq {T : Traj p ι} {t : ℝ}
    (hq : Q.Valid) (hu : u.Valid) (hs : T.Sane) (ht : 0 ≤ t) (w) :
    track Q u T t w = played (Q.model w) u T.Λ T.M t :=
  (gather_apply (hq.coherent hu hs.step) ht _).trans (Q.song_eq u T ht w)

variable {bits : ℕ → Z → AinfC p}

structure Session (bits : ℕ → Z → AinfC p) (T : Z → Traj p ι) : Prop where
  root : Root bits
  period : ∀ z z', (T z).Λ = (T z').Λ
  studio : Studio bits (fun z => (T z).M)

variable [Nonempty Z] {T : Z → Traj p ι}

omit [PlayedAPI] [SpliceAPI] in
lemma Session.env (h : Session bits T) (t : ℝ) :
    ∃ E : Traj.Env p ι,
      (∀ z, E.Bounds (T z) t) ∧ Panel bits E.g E.b (fun z => (T z).M) t := by
  obtain ⟨_,ha⟩ := (Studio.panels h.root h.studio t).exists
  obtain ⟨z⟩ := ‹Nonempty Z›
  exact ⟨⟨(T z).Λ,_,_⟩, fun z' => ⟨h.period z z', ha.bounds z'⟩, ha⟩

variable [FiniteAPI] [ThermalNaturalAPI] [ActAPI] [Digit.ShellAPI] [Fr.API p]

lemma Session.heard (h : Session bits T)
    (hq : Q.Valid) (sw : SwapBound G) (loud : ∀ v, (S.pull (R v)).Loud (Q.model v) bits)
    {m} (fire : Fired m) (ripe : Ripe m u)
    (hs : ∀ z, (T z).Sane ∧ (T z).Bounded m.coarse)
    {t} (ht : 0 < t) (w : PosReal) :
    (S.pull (R w)).Heard (fun z => track Q u (T z) t w)
      (1212*m.soot*t^2*w.val) := by
  obtain ⟨E,hE,pan⟩ := h.env t
  let x (z) : R.Family G E.lab.lab :=
    ⟨fun v => E.point (Q.model v) (T z).M t, fun _ => hq.join ..⟩
  have shell v := fire.shell (hq.player v) ripe
  have eq z : track Q u (T z) t w = compress u E.dest t (x z w) := by
    rw [track_eq hq ripe.valid (hs z).1 ht.le]
    exact (hE z).played_eq (hq.player w) ripe.valid ht.le
  rw [funext eq, show 1212*m.soot*t^2*w.val = 1212*t*(m.soot*t*w.val) by ring]
  let := hq.split
  exact Receiver.compress_heard sw x
    (fun z v => (shell v).ok E ripe.valid ht.le (hE z).bounds)
    (fun v => (loud v).panel (hq.player v).model pan ht le_rfl)
    w (fun z => (shell w).played_cost (hs z).2 ht.le (hE z))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
