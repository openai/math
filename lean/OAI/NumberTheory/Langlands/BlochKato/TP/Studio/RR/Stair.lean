module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Grip

/-!
Same-edge addition inclusion via two flags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open scoped NNReal

private theorem stair_step {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c d z u : L} (ca : c ≤ a) (bd : b ≤ d) (fee : a ⊓ d ≤ u)
    (p : z ≤ a ⊔ b ⊓ u) (q : z ≤ c ⊔ d) :
    z ≤ c ⊔ d ⊓ u := by
  refine (le_inf q p).trans ?_
  rw [sup_inf_assoc_of_le _ (ca.trans le_sup_left),
      ← inf_sup_assoc_of_le _ (inf_le_left.trans bd)]
  exact sup_le_sup le_rfl (sup_le (le_inf inf_le_left (by rwa [inf_comm]))
    (inf_le_inf bd le_rfl))

theorem stair {L : Type*} [Lattice L] [IsModularLattice L] (a b : ℝ≥0 → L)
    (da : Antitone a) (db : Antitone b) (w : ℝ≥0) {δ} (hd : 0 < δ)
    {z u} (le : z ≤ a 0) (top : a 0 ≤ b 0)
    (steps : ∀ x y, x+y = w → z ≤ a x ⊔ b y)
    (fee : ∀ x y, w ≤ x+y+δ → a x ⊓ b y ≤ u) :
    z ≤ u := by
  have p (n : ℕ) (x y) (e : x+y = w) (l : x ≤ n • δ) : z ≤ a x ⊔ b y ⊓ u := by
    induction n generalizing x y with
    | zero =>
      simp at l
      rw [l]
      exact le.trans le_sup_left
    | succ n ih =>
      rcases le_total x (n • δ) with lx|lx
      · exact ih x y e lx
      rw [succ_nsmul] at l
      have eq : n • δ + (x - n • δ + y) = w := by rw [← add_assoc, add_tsub_cancel_of_le lx,e]
      refine stair_step (da lx) (db le_add_self)
        (fee _ _ ?_) (ih _ _ eq le_rfl) (steps x y e)
      rw [← e, add_right_comm _ y δ]
      exact add_le_add l le_rfl
  obtain ⟨n, hn⟩ := Archimedean.arch w hd
  exact (p n w 0 (add_zero _) hn).trans (sup_le
    ((le_inf le_rfl ((da (show 0 ≤ w from zero_le)).trans top)).trans (fee w 0 (by simp))) inf_le_right)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {p q : Seam K} {X Y : Anchor K}

theorem rake_multi {w : ℝ≥0}
    (h : TwinRect p (w • X) (w • Y)) {x y : ℝ≥0} (l : x+y ≤ w) :
    p.Grip (rake x X) (rake y Y) := by
  rcases eq_or_ne w 0 with rfl | ne
  · simp at l
    rcases l with ⟨rfl,rfl⟩
    exact grip_iff.mpr ⟨0,0,le_rfl,le_rfl,by simp [rake_zero],by simp [rake_zero],
      fun _ _ h => (lt_irrefl (0:ℝ) h).elim⟩
  have le : x/w + y/w ≤ 1 := by
    rw [← add_div]
    exact (div_le_one (pos_iff_ne_zero.mpr ne)).mpr l
  simpa only [rake, smul_smul, div_mul_cancel₀ _ ne] using rake_grip h le

variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

omit [Valley L] in
private theorem stairs (h : Rect t W) {u} (k : Rect u (soak W i j p)) (ne : i ≠ j)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {r w : ℝ≥0} (rw' : r + w = 1)
    (f : TwinRect p (r • X) (r • Y)) (g : TwinRect q (w • X) (w • Y))
    {a b : ℝ≥0} (lt : a+b < 1) :
    soak (soak W i j p) i j q B ≤ pane W B i j (rake a X) (rake b Y) := by
  refine stair (fun x => soak W i j p (cut B i (rake x X)))
    (fun y => soak W i j p (cut B j (rake y Y)))
    (fun _ _ l => k.mono (cut_anti (rake_mono hx l)))
    (fun _ _ l => k.mono (cut_anti (rake_mono hy l))) w (tsub_pos_of_lt lt) ?_ ?_
    (fun x y e => sieve_hit (rake_multi g e.le)) ?_
  · rw [rake_zero, cut_zero]; exact sieve_le
  · rw [rake_zero, rake_zero, cut_zero, cut_zero]
  intro x y l
  rcases le_total a x with ax|xa
  · exact inf_le_left.trans (sieve_le.trans
      ((h.mono (cut_anti (rake_mono hx ax))).trans paneL))
  rcases le_total b y with by'|yb
  · exact inf_le_right.trans (sieve_le.trans
      ((h.mono (cut_anti (rake_mono hy by'))).trans paneR))
  have bx := rake_nn x hx
  have cy := rake_nn y hy
  rw [k.pair ne bx cy]
  have sub : a - x + (b - y) ≤ r := by
    rw [← NNReal.coe_le_coe] at l ⊢
    rw [← NNReal.coe_inj] at rw'
    simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_sub xa, NNReal.coe_sub yb,
      NNReal.coe_sub lt.le] at l rw' ⊢
    linarith
  refine (sieve_hit (rake_multi f sub)).trans (sup_le_sup ?_ ?_)
  · rw [cut_comm _ j i, ← cut_add, ← rake_plus, add_tsub_cancel_of_le xa]
    exact h.below cy
  · rw [← cut_add, ← rake_plus, add_tsub_cancel_of_le yb, cut_comm]
    exact h.below bx

theorem Rect.soak_add_le [T2Space K] [HaveEdgeGeometry] (h : Rect t W)
    {u} (k : Rect u (soak W i j p)) (ne : i ≠ j) :
    soak (soak W i j p) i j q B ≤ soak W i j (p+q) B := by
  refine h.soak_into ne (sieve_le.trans sieve_le) (fun X Y hp s t lt => ?_)
  refine h.tiles_scale ne (sieve_le.trans sieve_le)
    ((HaveEdgeGeometry.geom K).add p.continuous q.continuous hp)
    ((le_self_add (b := t)).trans lt.le) ((le_add_self (a := t)).trans lt.le) ?_
  rintro _ _ hx hy ⟨_,_,e,f,g⟩
  exact stairs h k ne hx hy e f g lt

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
