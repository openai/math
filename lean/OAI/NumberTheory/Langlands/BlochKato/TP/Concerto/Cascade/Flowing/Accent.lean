module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Reception
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility

/-!
# Accents: pressure and kicking
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
variable {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}
variable {r : ℝ≥0} {f : C.Edge x y}

namespace Cascade.Flowing

variable (g : P.Steady) {F : Cascade C T seats} (a : F.Flowing P)
  (b : P.booster f) (p : Probe k)
include g a b p

section
variable {z : C.SignalTrack T seats}

/-- Pressing down to the slow weight at the *preceding* stage. -/
lemma weight (u : C.PulseTrack T seats x k) (hu : C.Low room u.val)
    (hy : C.Lull (z.solo y).val)
    (h : F.Resonates (fun _ => f) k u.val (z.pre y _).val) :
    ∀ᶠ s in roll T seats, u s ∈ (C.voice x _).ball (w (k s.n) / Amp.g (k s.n)) := by
  let l := C.later (fun _ => f) k
  have d := g.probe (g.boost_ok b) p
  have noise : pitch⁻¹ ≤ W l := (show pitch⁻¹ ≤ 1 from by growth [pitch_huge]).trans (one_le_W l)
  have bd := a.press g b d hu (hy.low_fine (g.later_fine d)).relax h noise (hy.low l)
  refine u.bound (fun n => w (k n) / Amp.g (k n)) bd ?_
  intro t qp
  rw [vol_div, show l = (fun n => k n - 1) from funext (fun _ => g.boost_lag b _)]
  exact p.prev_gain qp

lemma kick (u : C.PulseTrack T seats x k) (hu : C.Low room u.val)
    (hy : C.Lull (z.solo y).val)
    (h : F.Resonates (fun _ => f) k u.val (z.pre y _).val) :
    ∀ᶠ s in roll T seats, C.Kick f (k s.n) (z s) (u s) := by
  have wt : ∀ᶠ s in roll T seats, u s ∈ (C.voice x _).ball (w (k s.n)) :=
    (a.weight g b p u hu hy h).mono fun _ r =>
      (C.voice _ _).mono (div_le_self bot_le (one_le_g _)) r
  have low : C.Low (W k) u.val := u.low wt
  have d := g.probe (g.boost_ok b) p
  have high := a.probe d p (low.mono p.fine.W_le_hush) (hy.low_fine (g.later_fine d)) h
  exact wt.and ((u.atGear (z.pre y _)).mp high)

/-- Descending a Kick one step. This uses lowering only on matches. -/
lemma step (u : C.PulseTrack T seats x (fun n => k n + 1))
    (hy : C.Lull (z.solo y).val)
    (h : ∀ᶠ s in roll T seats, C.Kick f (k s.n+1) (z s) (u s)) :
    ∀ᶠ s in roll T seats, C.Kick f (k s.n) (z s) ((u.down k) s) := by
  let l n := k n + 1
  have low : C.Low (W l) u.val := u.low (h.mono fun _ j => j.1)
  have ge : C.AtGear (fun _ => f) l u.val (z.pre y _).val :=
    (u.atGear (z.pre y _)).mpr (h.mono fun _ j => j.2)
  have d := g.probe (g.boost_ok b) p
  have high := Tactus.drive_succ g d
  have lx := low.mono high.fine.W_le_hush
  have ly := hy.low_fine (g.later_fine high)
  have le : k ≤ᶠ[uf.f] l := .of_forall fun _ => Nat.le_succ _
  have ok := a.high high p.high lx ly ge
  have res := a.down_pair g high d le lx.relax ly.relax ok
  rw [hy.step (g.later_le d le)] at res
  exact a.kick g b p (u.down k)
    (a.low_down high.fine d.fine le room_pos lx.relax) hy res

variable (v : F.Evaluates P)
include v

lemma start (η' : 0 < η) (many : 2 ≤ S.card) (hx : x ∉ S) (hy : y ∈ S)
    (f' : f ∈ P.tests η x y)
    (hz : Rows T (fun _ => C.Ball S (P.tests η) r) z.val) :
    ∀ᶠ s in roll T seats, ∃ u, C.Kick f (k s.n) (z s) u := by
  obtain ⟨q,line,acc⟩ := v.hears small_seats η' _ hz
  obtain ⟨q',ln,ext⟩ := a.extend η' many hx line
  have d := g.probe (g.boost_ok b) p
  have edge := a.toAlive.ride ln η' (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hy) f' k d
  obtain ⟨u,low,dig⟩ := a.digit_onto d.fine (F.peek x k (q' x))
  rw [ext y hy,acc y _ (g.later_fine d),← dig] at edge
  have kick := a.kick g b p (z := z) (Track.raw u) low (C.solo_lull hz _) edge
  exact kick.mono fun _ h => ⟨_,h⟩

lemma pressure (hx : x ∈ S) (hy : y ∈ S)
    (f' : f ∈ P.tests η x y)
    (hz : Rows T (fun _ => C.Ball S (P.tests η) r) z.val) :
    ∀ᶠ s in roll T seats, z s x (k s.n) ∈ (C.voice x _).ball (w (k s.n) / Amp.g (k s.n)) :=
  a.weight g b p (z := z) (z.pre x k) (C.pre_low hz _ p.fine).relax (C.solo_lull hz _)
    (v.perform (C.sparse small_seats _) hz (g.probe (g.boost_ok b) p) hx hy (.of_forall fun _ => f'))

end

omit g a b p in
private lemma fork_rows (m : Fork T seats) {z : ℕ → C.Score}
    (hz : ∀ᶠ n in uf.f, z n ∈ C.Ball S (P.tests η) r) :
    Rows T (fun _ => C.Ball S (P.tests η) r) (m.act z).val :=
  (m.act z).rows.mpr ((atSlots T seats hz).mono fun _ h =>
    ⟨C.stage.stable _ _ h.1,C.plays_move h.2 _⟩)

theorem kick_step (S η r) :
    ∀ᶠ n in uf.f, ∀ z ∈ C.Ball S (P.tests η) r,
      ∀ u, C.Kick f (k n+1) z u →
        E.cost {m | C.Kick f (k n) (m • z) (m • (C.lower x (Nat.le_succ _) u))} ≤ debit (k n) := by
  refine uf.eventually_forall.mpr fun z => Ultrafilter.eventually_imp.mpr fun hz =>
    uf.eventually_forall.mpr fun u => Ultrafilter.eventually_imp.mpr fun hu => ?_
  refine Fork.kick T p g (g.boost_ok b) z (fun n => C.lower x (Nat.le_succ _) (u n)) fun m => ?_
  let w : C.PulseTrack T seats x (fun n => k n + 1) := m.act u
  have on : ∀ᶠ s in roll T seats, C.Kick f (k s.n+1) ((m.act z) s) (w s) :=
    (atSlots T seats hu).mono fun s h =>
      ⟨(C.voice _ _).stable _ _ h.1,g.stable (g.boost_ok b) _ (m s) h.2⟩
  filter_upwards [a.step g b p (z := m.act z) w (C.solo_lull (fork_rows m hz) _) on] with s h
  have eq : (w.down k) s = m s • C.lower x (Nat.le_succ _) (u s.n) :=
    (w.down_at (j := k) (Nat.le_succ _)).trans
      (E.equivar_linearMap _ (m s) (u s.n))
  rw [eq] at h
  exact h

variable (v : F.Evaluates P)
include v

theorem kick_start (η' : 0 < η) (many : 2 ≤ S.card) (hx : x ∉ S) (hy : y ∈ S)
    (f' : f ∈ P.tests η x y) (r) :
    ∀ᶠ n in uf.f, ∀ z ∈ C.Ball S (P.tests η) r,
      E.cost {m | ∃ u, C.Kick f (k n) (m • z) u} ≤ debit (k n) :=
  uf.eventually_forall.mpr fun z => Ultrafilter.eventually_imp.mpr fun hz =>
    Fork.kick_start T p g (g.boost_ok b) z (fun m =>
      a.start g b p v η' many hx hy f' (fork_rows m hz))

theorem pressure_fee (hx : x ∈ S) (hy : y ∈ S)
    (f' : f ∈ P.tests η x y) (r) :
    ∀ᶠ n in uf.f, ∀ z ∈ C.Ball S (P.tests η) r,
      (C.voice x (k n)).fee (z x (k n)) (w (k n) / Amp.g (k n)) ≤ debit (k n) :=
  uf.eventually_forall.mpr fun z => Ultrafilter.eventually_imp.mpr fun hz =>
    Fork.fee T p _ (fun n => z n x (k n)) _ (fun m => a.pressure g b p v hx hy f' (fork_rows m hz))
