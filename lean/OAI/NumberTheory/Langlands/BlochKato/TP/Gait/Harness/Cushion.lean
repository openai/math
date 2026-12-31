module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness.Mount
public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Spread
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Glassware
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch

/-!
# Seat cushion: error of rounding an array

The cushion condition says the seat, or tuple of rounded
pro-lattice vectors at composite zoom, is close to the input
multiplied by the drone and denominator. This matches the
digit representative criterion.

It absorbs sufficiently tight rounding witnesses (above), and
produces sufficiently loose rounding witnesses (below).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Scale Amp Filter
open scoped TargetRingTC

variable {E : Point} (T : TanShift E) (U : Zoom T.target)
  (I : ℕ → Type) [∀ n, Finite (I n)] {J : Type} [Finite J]
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  (A : ∀ n, ProLattice E (X n))

abbrev Arrays (J : Type) :=
  U.Obj (fun n => I n → J → (A n).Fiber T)

def Cushion (w : HZ) (x : Arrays T U I A J)
    (v : J → (T.zoom U).Obj (fun n => I n → X n)) : Prop :=
  ∀ j, T.spread U I A (v j) - U.hz _ (w * drone) (U.decant I J _ x j) ∈
    U.ice (tray I (fun n => (A n).cloud T)) w.intReal

variable {a : ℕ → ℕ} {b : ℕ → ℝ} {w z : HZ}
  {x : Arrays T U I A J} {v : J → (T.zoom U).Obj (fun n => I n → X n)}

lemma covers_iff (hb : ∀ n, 0 ≤ b n) :
    Covers T U A a b x (fun j => T.assocPi U I X (v j)) ↔
    ∀ j, U.hz _ (uf.cls fun n => (a n : ℤ)) (U.decant I J _ x j) - T.spread U I A (v j) ∈
      U.floe (tray I (fun n => (A n).cloud T)) (uf.cls b) := by
  refine forall_congr' fun j => ?_
  rw [U.floe_cls, U.mem_set]
  apply eventually_congr
  filter_upwards [U.rep_sub
    (U.hz _ (uf.cls fun n => (a n : ℤ)) (U.decant I J _ x j)) (T.spread U I A (v j)),
    U.rep_hz (d := fun n => (a n : ℤ)) rfl (U.decant I J _ x j), U.rep_decant I J _ x,
    T.rep_spread U I A (v j)] with ω es eh ed ev
  rw [es, eh, ed j, mem_tray_ball]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, ev i, ProLattice.cloud_ball _ _ (hb _), Pi.smul_apply, natCast_zsmul]
  rfl

variable {T U I A}

lemma Covers.cushion
    (h : Covers T U A a b (U.hz _ z x) (fun j => T.assocPi U I X (v j)))
    (ha : (uf.cls fun n => (a n : ℤ)) * z = w * drone)
    (hb : ∀ n, 0 ≤ b n) (below : uf.cls b ≤ w.intReal) :
    Cushion T U I A w x v := by
  intro j
  have e := (covers_iff _ _ _ _ hb).mp h j
  rw [U.decant_hz, ← Module.End.mul_apply, ← map_mul, ha] at e
  have u := U.floe_neg _ (U.floe_mono _ below e)
  rw [neg_sub] at u
  exact U.ice_of_floe _ u

lemma Cushion.covers (h : Cushion T U I A w x v)
    (ha : (uf.cls fun n => (a n : ℤ)) = w * drone)
    (hb : ∀ n, 0 ≤ b n) (above : ∀ c, QP c → c * w.intReal ≤ uf.cls b) :
    Covers T U A a b x (fun j => T.assocPi U I X (v j)) := by
  refine (covers_iff _ _ _ _ hb).mpr fun j => ?_
  rw [ha]
  obtain ⟨c, _, hc, e⟩ := (U.mem_ice _).mp (h j)
  have u := U.floe_neg _ (U.floe_mono _ (above c hc) e)
  rw [neg_sub] at u
  exact u

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness
