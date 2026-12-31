module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Season
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Cost

/-!
# Routing through the extra axes

One site after another. At each step all incurred costs are dominated
by the new site's price unit — including moving the spikes whose previous
sites already reflect the steps taken so far. The reserve uses just the
old test site, and the test itself can advance with no loss of shape.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

open First Search Filter

section tray

variable {g n : ℕ} {S L : Type} (b : Bench g n S L)

/-- Test sites so far, future sites at markers still. -/
def atStage (s : Fin g → S) (j : ℕ) (l : Labels g n) : Fin g → S :=
  fun i => if i.val < j then s i else b.site i (l i.succ)

lemma atStage_step (s) (i : Fin g) (a l) :
    b.atStage (Function.update s i a) (i.val+1) l =
      Function.update (b.atStage s i.val l) i a := by
  ext i'
  by_cases he : i' = i
  · simp [he, atStage]
  · have h : i'.val < i.val + 1 ↔ i'.val < i.val := by omega
    simp [atStage, h, he]

lemma atStage_end (s l) : b.atStage s g l = s :=
  funext fun i => ite_eq_left i.isLt

variable [CompleteLattice L]

def platter (p : Cfg g n) (w X : ℝ) (s : Fin g → S) (j : ℕ) :=
  tray (fun l => b.spike p w X (b.atStage s j l))

variable {b} [Ranked L] [CutOK L] {p : Cfg g n} {w : ℝ}

lemma Season.platter_ok (B : b.Season p w) (X s j) :
    (b.platter p w X s j).OK p (j + 1) where
  shape _ _ := B.shape ..
  close _ _ := proxy _ _ (B.shape ..).range
  depends l l' he := by
    have e : b.atStage s j l = b.atStage s j l' := by
      funext i
      unfold atStage; split
      · rfl
      · rw [he _ (by simp; omega)]
    simp only [platter, tray, e, and_self]

end tray

variable {g n : ℕ} {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {Y : o.plan.rows}
  {S D : Type} {b : Bench g n S (Sb (M.gen Y))} {p : Cfg g n} {w r : ℝ}
  {V : Ax g → ℝ} [CompleteLattice D] [Ranked D]
  {H : Score (Sb (M.gen Y)) → Score D} {h : D → EReal}
  (A : M.Motor p.Λ H h) (B : b.Season p w) (hV : Fine p r V)
  (hP : ∀ d : Pave.Block, d.Good w → ∀ s q, 0 ≤ q → ∃ c, M.Priced (b.P.simplex d s q) c)
  (hF : b.JetFuel p w r V)

include A B

lemma Hop.hasReserve {X i s list c a}
    (hmove : Moves H h g n c (b.mask p X i s)) (J : b.Hop p w r V X i s list c a)
    (t k) (ht : t i = a) :
    HasReserve H h p c (b.spike p w X t k) := by
  refine ⟨{b.mask p X i s}, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_singleton]; exact T_pos g n
  · refine Grid.Cogrid.of_pair (b.spike p w X t k) (b.mask p X i s) ?_
    rintro (_ | ⟨_,hz⟩)
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_singleton.mp hz)
  · intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact ⟨mask_range .., hmove, le_trans (B.unpaid X i k (by rw [ht]; exact J.fresh.symm)).le B.t.le⟩
  · refine A.trade (tail_sq_pos ..) (mask_range ..) (mask_range ..) J.reserve
      ⟨by simp, mask_range .., B.paid X i k ?_⟩
    simp [ht]

include hV hP hF

lemma advance (X) (i : Fin g)
    (ih : ∀ s, Route H h p r V (i.val+1+1)
      (b.platter p w X s (i.val+1)) (b.onward p V X s))
    (s) : Route H h p r V (i.val+1) (b.platter p w X s i.val) (b.onward p V X s) := by
  classical
  let t := b.atStage s i.val
  have hi : i.val+1 < g+1 := Nat.add_lt_add_right i.isLt 1
  rw [route_step hi]
  refine ⟨B.platter_ok .., onward_range .., ?_⟩
  have cheap : ∀ᶠ c in atTop, ∀ l k,
      Cheap H h (b.spike p w X (t l) k) (c * tailBase g n ^ 2) :=
    eventually_all.mpr fun l => eventually_all.mpr fun k =>
      cheap_eventually A (B.shape ..).range (hP _ (B.marker _) _ _ (slope_ok B.meter_pos))
  have move : ∀ᶠ c in atTop, Moves H h g n c (b.mask p X i s) :=
    moves_eventually A (mask_range ..) (hP _ (B.inner _) _ _ (B.mask_ok _))
  have adv : ∀ᶠ c in atTop, Moves H h g n c (b.onward p V X s) :=
    moves_eventually A (onward_range ..) (hP _ (B.inner _) _ _ (slope_ok hV.pos))
  obtain ⟨C,hC⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (cheap.and (move.and adv)))
  obtain ⟨c,hc,a,J⟩ := hF X i s (Finset.univ.image t) C
  obtain ⟨hp,hcheap,hmove,hadv⟩ := hC c hc.le
  refine ⟨b.platter p w X (Function.update s i a) (i.val+1), c,
    hp, B.platter_ok .., hcheap, ?_, ?_, ?_, hadv, ?_⟩
  · intro l k
    simp only [platter, tray, atStage_step]
    exact budget A (B.shape ..) hp.le (J.cheap (t l) (by simp) k)
  · intro l k
    simp only [platter, tray, atStage_step]
    exact J.hasReserve A B hmove _ _ (by simp)
  · intro l k
    refine A.trade (tail_sq_pos ..) (B.shape ..).range (B.shape ..).range
      (J.marker (t l) (by simp) k).symm ⟨⟨l, k, ?_⟩, rfl⟩
    simp only [platter, tray, atStage_step]
    exact near (B.shape ..)
  · exact A.trade (tail_sq_pos ..) (onward_range ..) (onward_range ..)
      J.pivot ⟨rfl, onward_range .., _, le_rfl,
        B.split _ (B.inner X) _ _ (slope_ok hV.pos), ih _⟩

public theorem Season.extra : b.Extra H h p w r V := by
  intro X s
  have stages (j : ℕ) (hj : j ≤ g) : ∀ t,
      Route H h p r V (j+1) (b.platter p w X t j) (b.onward p V X t) := by
    induction hj using Nat.decreasingInduction with
    | of_succ k hk ih => exact advance A B hV hP hF X ⟨k,hk⟩ ih
    | self =>
      intro t
      rw [route_done le_rfl]
      refine ⟨B.platter_ok .., onward_range .., fun _ => B.grid .., fun _ _ _ => B.pair .., ?_⟩
      simp only [platter, tray, atStage_end]
      exact fun _ _ => B.finish hV ..
  have he : b.platter p w X s 0 = tray (b.moved p w X) := by
    unfold platter atStage moved sites
    simp
  rw [← he]
  exact stages 0 (Nat.zero_le _) s

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
