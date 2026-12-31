module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Tied
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Budget
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Lite
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Ranch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Tied.Breeze
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.SquareMiss
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Cash in an air fare
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch


open DG _root_.CategoryTheory LatticeModifications Sweep Replay ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable [Probe.PricingAPI]
  {G : Sweep.Grid} {n : ℕ} {X Y : Inn} {U V : RatSlot}
  {s : Sonar G.d X.dial} {t : Sonar G.d Y.dial}
  {x : Foot G U X.slot} {y : Foot G V Y.slot}
  {c : Cable G.d X.dial Y.dial}
  {E : Edge G X.slot Y.slot n} {a : Bow X.slot.Act}
  {f : X.dial.C ⟶ X.dial.C} {g : Y.dial.C ⟶ Y.dial.C}
  {D : Edge G U V n} {b : Bow U.Act}

namespace Tied

variable (tie : Tied (G := G) (X := X) (Y := Y) c E a f g)

include tie

lemma seeded (l : Managed X G s) (r : Managed Y G t) :
    Seeded E.L c.y := by
  refine ⟨tie.exactL, fun u uy => ?_⟩
  refine sends_of_pure l.1 (tie.exactL.comp (r.2.exact u)) ?_
  intro v hv
  rw [neg_zero]
  exact tie.pure u uy v hv

end Tied

lemma TiedFoot.freight [Probe.FundingAPI]
    (foot : TiedFoot (X := X) (Y := Y) x y E a D b)
    (tie : Tied (G := G) (X := X) (Y := Y) c E a f g)
    (l : Managed X G s) (r : Managed Y G t)
    {p : Port X.slot} {q : Port Y.slot} {C C' K ε : ℝ}
    (cp : 0 < C) (le : C ≤ C') (kp : 0 < K) (e : 0 ≤ ε)
    (y_le : c.y ≤ G.label n + 1)
    (launch : Launch G n q C K E.S (bowMiss X.slot a))
    (flex : Flex G n p q C K ε E.β c.y) :
    Freight (x.port p) (y.port q) D b C' ε := by
  have seed := tie.seeded l r
  constructor
  · refine ⟨K, kp, x.launch y (launch.inflate cp le le_rfl) ?_ ?_⟩
    · intro v
      obtain ⟨_, j, _⟩ := foot.badge v
      exact ⟨j⟩
    · intro price v
      exact ((foot.box v).missed _ _).symm.trans (miss_display x.base _ _)
  · obtain ⟨m, bound⟩ := tie.bounded
    have next : Advance G n (x.port p) (y.port q) C K ε D.β :=
      x.advance y flex foot.integral (r.2.exact _) seed foot.exact foot.seed foot.badge
    refine ⟨max K m, kp.trans_le (le_max_left ..),
      next.inflate cp.le e le (le_max_left ..) le_rfl, ?_⟩
    refine x.bounded y ?_ foot.seed
    intro v
    exact (bounded_of_pure l.1 tie.exactL bound v).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (X.slot.Q.mass_nonneg v))
  · obtain ⟨book, hb⟩ := book_exists G.d
    intro j hj
    exact x.seed_gap y j
      ((seed.gap (r.2.budget hb).budget.toBoxes y_le hj).mono (by norm_num))
      foot.seed

theorem air [Probe.FundingAPI] [DashAPI]
    (G : Sweep.Grid) (N : ℕ)
    {r : Rigging} (ok : r.OK) {w : Watch} (fits : w.Fits r.meter) :
    ∃ K : ℝ, ∀ C ≥ K, AirFare G r w N C := by
  obtain ⟨k, pilot⟩ := pilots ok G N fits
  let R : Schedule := ⟨G, r.meter, w, k, N⟩
  obtain ⟨K, kp, dash⟩ := DashAPI.dash pilot.1
  refine ⟨K, fun C le n hn ε e => ?_⟩
  obtain ⟨δ, p, call⟩ := pilot.2.2 n ε e
  refine ⟨δ, p, ?_⟩
  intro X Y s t l h U V x y c E a f g D b ξ taut tie foot v o j
  obtain ⟨prompt, lock⟩ := call (X := X) (Y := Y) _ _ _ taut v o j tie.label hn
  have hook : Hook (X := X) (Y := Y) R n c E.β :=
    ⟨gives_of_pure l.1 h.2.prices tie.exactL tie.bounded tie.lands,
      tie.exact, g, tie.dest, tie.taps, tie.badge⟩
  obtain ⟨_, M, mp, launch, go⟩ :=
    dash ⟨l.1, s, l.2⟩ ⟨h.1, t, h.2⟩ taut.toLive h.2 prompt hook
  refine foot.freight tie l h (lt_of_lt_of_le zero_lt_one kp) le mp e.le ?_
    (launch _ (tie.routed l.2.prices))
    (go ε e.le lock (tie.seeded l h)).2
  rw [← tie.label]
  have z : (c.y : ℝ) ≤ c.t + 1 :=
    prompt.fits.2.trans (add_le_add le_rfl w.le)
  exact_mod_cast z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
