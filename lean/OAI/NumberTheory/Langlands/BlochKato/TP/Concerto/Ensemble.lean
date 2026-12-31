module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tame
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Range
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Singer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-!
# Evaluation on ensembles and batches
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

section
variable {E : Point}
/-- The same prefix system run at a possibly faster growth level. -/
abbrev atRate (C : Concerto E Amp.w) (b : Band) : Concerto E b.v :=
  { C with w_pos := b.pos }

section
variable {C : Concerto E Amp.w}
variable {T : Zoom E} {I : ℕ → Type} {x y : ℕ}

/-- Generic pulse track for testing the read of one fixed stream. -/
abbrev blow (m : Fork T I) (u : C.Stream x) (k : ℕ → ℕ) :
    C.PulseTrack T I x k := (m.act fun _ => u).read k

def Cascade.Beep (F : Cascade C T I) (a : C.Edge x y) (k : ℕ → ℕ)
    (u : C.Stream x) (v : C.Stream y) : Prop :=
  ∀ m : Fork T I, F.Resonates (fun _ => a) k (blow m u k).val (blow m v _).val

theorem Cascade.Check.beep {F : Cascade C T I} {a : C.Edge x y} {u v}
    (h : F.Check a (MulAction.orbit E.M (u,v))) {k} (p : Probe k) :
    F.Beep a k u v := h.fork p
end

end

/-- Polynomial sized (stronger than the generic Batch condition). -/
def small (I : ℕ → Type) := POL' fun n => (Nat.card (I n) : ℝ)

private theorem small_power (d : ℕ) : small (fun n => Fin (max 1 (n^d))) := by
  refine ⟨d, ?_⟩
  have e : uf.cls (fun n => (Nat.card (Fin (max 1 (n^d))) : ℝ)) = N ^ d := by
    unfold N
    ultra
    filter_upwards [uf_le (eventually_ge_atTop 1)] with n hn
    simp [max_eq_right (one_le_pow₀ hn)]
  rw [e]

abbrev ensemble (d : ℕ) : Batch where
  idx := fun n => Fin (max 1 (n^d))
  first n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)⟩
  small := by
    apply POL.qp
    simpa [small,POL'] using small_power d

theorem small_ensemble (d) : small (ensemble d) := small_power d

/-- Batch whose rows are `seats`. -/
abbrev theater : Batch := ensemble 4

theorem small_seats : small seats := small_power 4

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
variable {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}

variable (C)

theorem small_set (size : small I) :
    ∃ s : ∀ n, Finset (I n), POL' (fun n => ((s n).card : ℝ)) ∧
      ∀ n i, i ∈ s n := by
  let inst (n) : Fintype (I n) := Fintype.ofFinite _
  exact ⟨fun _ => .univ, by simpa [small, Nat.card_eq_fintype_card] using size,
    fun _ _ => Finset.mem_univ _⟩

theorem sparse (size : small I) (z : C.Signal T I) : C.Sparse z := by
  obtain ⟨s,b,m⟩ := small_set size
  exact ⟨s,b,.of_forall fun _ _ h => (h (m _ _)).elim⟩

variable {t : C.Test} {z : C.Signal T I} {r : ℝ≥0}

theorem solo_lull (h : Rows T (fun _ => C.Ball S t r) z) (x) : C.Lull (C.solo x z) := by
  let w : C.SignalTrack T I := Track.raw z
  have c : (w.solo x).Calm r :=
    (w.rows.mp h).mono fun _ m => C.stage_ball.mp m.1 x
  exact c.lull

theorem pre_low (h : Rows T (fun _ => C.Ball S t r) z)
    (x) (f : Fine k) : C.Low hush (C.pre x k z) :=
  (C.solo_lull h x).low_fine f

variable {C} {F : Cascade C T I}

omit [∀ n, Finite (I n)] in
theorem Cascade.Evaluates.perform (a : F.Evaluates P)
    (sp : C.Sparse z) (h : Rows T (fun _ => C.Ball S (P.tests η) r) z)
    (d : P.Drive e k) (hx : x ∈ S) (hy : y ∈ S)
    (ok : ∀ᶠ n in uf.f, e n ∈ P.tests η x y) :
    F.Resonates e k (C.pre x k z) (C.pre y _ z) := by
  let w : C.SignalTrack T I := Track.raw z
  obtain ⟨s,b,sil⟩ := sp
  have calm (i) : (w.solo i).Calm r :=
    (w.rows.mp h).mono fun _ m => C.stage_ball.mp m.1 i
  have quiet (i) : Silent T s (w.solo i).val := (w.solo i).silent.mpr
    ((w.silent.mp sil).mono fun _ z g => congrFun (z g) i)
  refine a.melody d (w.solo x) (w.solo y) (calm x) (calm y) ?_ b (quiet x) (quiet y)
  exact ((w.rows.mp h).and (atSlots T I ok)).mono fun _ m =>
    m.1.2.2 _ hx _ hy _ m.2

theorem Cascade.Evaluates.hears (a : F.Evaluates P)
    (size : small I) (η' : 0 < η) :
    F.Hears S η (C.Ball S (P.tests η) r) :=
  fun z h => a.solve η' (C.sparse size z) h

theorem Cascade.Evaluates.takes (a : F.Evaluates P)
    (size : small I) (η' : 0 < η) {u} (hu : u ∈ C.Ball S (P.tests η) r) :
    F.Takes S η u := by
  apply (a.hears size η').takes _ hu
  exact fun m _ h => ⟨C.stage.stable _ m h.1,C.plays_move h.2 m⟩
