module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Seal
import OAI.NumberTheory.Langlands.BlochKato.TP.Lift
import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Pod
import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Wind

/-!
# Sealing

At a finite stage, extend prices by movers. Pair intersections in this
extension follow by PP spike transfer (on spots). Thus all intersections
hold and this gives upgraded boxes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Script Registry ED Pad Spec Pack

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] {n : ℕ}

private lemma move_charge (h : V → ℝ) (i : Fin n) (p : P) :
    chargeAt h n (.move i p) = pointed i (Poles.offset p) := by
  change restrict n (poi i (Poles.offset p)) = _
  apply Prod.ext
  · funext j
    simp [poi, pointed, Finsupp.single_apply, Pi.single_apply, eq_comm, Fin.ext_iff]
  · rfl

private lemma seat_local (e : Bool ↪ Fin n) (p : Bool → P) :
    restrict n (seat (up e) p) = spot e 0 p := by
  apply Prod.ext
  · funext i
    rw [restrict_fst]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [spot_axis, ← up_apply, seat_fst]
    · rw [spot_other _ _ _ hi, seat_off]
      · simp
      rintro ⟨j, hj⟩
      exact hi ⟨j, Fin.ext hj⟩
  · rfl

private lemma frame_width (i : Axes n) (p : Local P n) :
    (Frame.plain _).width i (strip p) = (frame P n).width i p := by
  cases i
  · apply add_zero
  · rfl

variable [Division] [TorsionData] [AddCommGroup V]

private lemma wind (s : Setup P V)
    (O : Output (Frame.plain (Axes n)) (fee s.h n) (s.eqnAt n) False)
    [Algebra K0 O.X] (h : Rules s (Set.Iio n) O.M.actor) :
    Wind O.M.B (fun i p => O.M.actor (.move i p)) where
  zero i := h.move_zero i.isLt
  off i := h.move_offset i.isLt
  inv i := h.move_inv i.isLt
  cor i p q := by
    refine ⟨_, ?_, h.correction i.isLt p q⟩
    have h0 : fee s.h n (.correction i p q) = 0 := fee_of_zero _ rfl
    rw [← h0]
    exact O.valid.actor_mem _
  cost i p := by
    rw [cover_pointed, ← fee_move s.h]
    exact O.valid.actor_mem _
  static _ _ := O.valid.static _

variable [IsOrderedAddMonoid P]

private lemma extend_prices {s : Setup P V} (hr : s.env.Resonant s.h) :
    UpgradeTask s := by
  intro n hn O alg _ rules rows
  have pod : Pod s O.E (Set.Iio n) O.M.actor := {
    stone := O.stone
    rules := rules
    rows := rows
    equiv t m x := by
      dsimp only
      rw [O.mul, O.actor_fixed] }
  let movers := fun (i : Fin n) p => O.M.actor (.move i p)
  have w : Wind O.M.B movers := wind s O rules
  have hp := w.projective
  have hc (t) : O.M.actor t ∈ deck O.M.B (gust movers) (chargeAt s.h n t) := by
    rcases fee_pack_or s.h n t with ht | ⟨i, p, rfl⟩
    · change box _ = _ at ht
      rw [← ht, hp.plain]
      exact O.valid.actor_mem _
    · rw [move_charge]
      exact w.own i p
  apply upgrade O _ _ _ rfl frame_width hp _ hc
  intro I hi
  apply slotInf hn
  intro e b p q hp1 hq1
  obtain ⟨f, hf⟩ := hp.half (gust_equivar movers (fun _ _ => pod.equiv _)) hi e b
  apply pod.unary (e := up e) (fun i => (e i).isLt) hr hf _ hp1 hq1
  intro t z hz
  apply hp.pays I e b (O.valid.static _)
  rw [← seat_local, ← hz]
  exact hc _

public theorem sealAPI [TorsionLaws] (test : ∀ neg, Nonempty (Edges.MTest neg)) : SealAPI := by
  have api : PagesAPI := by
    refine ⟨test, ?_⟩
    intro b
    rw [show (4 : ℚ) = ((2 + 2 : ℤ) : ℚ) by norm_num]
    apply TorsionLaws.tower
    have h : Edges.col b ∈ TorsionData.sectionSpace 2 := by
      cases b
      · simp only [Edges.col, sq]
        exact TorsionLaws.mul TorsionLaws.theta_mem TorsionLaws.theta_mem
      · exact TorsionLaws.thetaX_mem
    rw [sq]
    exact TorsionLaws.mul h h
  intro P V _ _ _ _ _ _ _ s hv hw
  have hr : s.env.Resonant s.h := by
    intro e
    obtain ⟨_, _, _, hd, hwd, hm⟩ := hw e
    exact (hv.pair e).resonant_of_matches hd hwd hm
  exact seal_of_upgrade api hr (extend_prices hr)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
