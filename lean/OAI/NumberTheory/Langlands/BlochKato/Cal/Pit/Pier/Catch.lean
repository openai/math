module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Third
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Window

/-!
# Constructing catches

Belts, matching legs and shifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.MeasureTheory TimeGroup Set Pump Surface


variable {μ : Mission} {k : ℕ} {σ : Scale}

section Tight
open scoped RealInnerProductSpace

variable {b a : Band (μ.B k)}

lemma big {i} (h : b.Hot σ i) : 2 ≤ b.T :=
  (by norm_num : (2:ℝ) ≤ 100).trans (σ.hundred.trans ((σ.mono (m := 10000)).trans h.large))

lemma leak_nn (h : b.Good) : 0 ≤ b.leak :=
  (μ.B k).D.deg_nonneg (Finset.sum_nonneg (fun c _ => (h.slot c).nonneg)) _

lemma cls_sq {i} (h : b.Hot σ i) :
    ‖(μ.B k).cls b.D‖ ^ 2 ≤ b.T * σ (-10000) :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h.energy

private lemma slack (x y d t u : ℝ) (px : 2 ≤ x) (py : 2 ≤ y) (pd : 0 ≤ d)
    (e : d ≤ 1/2) (i : t ≤ d*d) (j : -2 * u ≤ x*d + y*d) :
    x*y + t - u ≤ (1 + d) * (x*y) := by
  have : x+y ≤ x*y := by nlinarith
  nlinarith

lemma tight (h : b.Hot σ false) (g : a.Hot σ true) :
    (μ.B k).cross b.D a.D ≤ (1+σ (-10000)) * (b.T * a.T) := by
  have m := mul_le_mul h.leak g.leak (leak_nn g.toGood) (σ.nn _)
  have n : -2 * ⟪(μ.B k).cls b.D, (μ.B k).cls a.D⟫ ≤
      b.T * σ (-10000) + a.T * σ (-10000) := by
    apply le_trans _ (add_le_add (cls_sq h) (cls_sq g))
    have := sq_nonneg ‖(μ.B k).cls b.D + (μ.B k).cls a.D‖
    rw [norm_add_sq_real] at this
    linarith
  have e := slack _ _ _ _ _ (big h) (big g) (σ.nn _) (delta_le σ) m n
  rw [cross_eq]
  simpa [Band.T,Band.leak,h.side,g.side] using e

end Tight

/-- Vertical phase flag, pitch `logPrime`. -/
abbrev lift (i : Ray μ k) := μ.C.flag k i.z.2

def advance (i : Ray μ k) (n : ℤ) (x : Step μ k) := x * lift i ^ n

lemma advance_pitch (i : Ray μ k) (n x) :
    pitch μ (advance i n x) = pitch μ x + n * logPrime i.p := by
  simp [advance,pitch,lift]

lemma advance_leg (i : Ray μ k) (n j) :
    advance i n (leg i j) = leg i (j+n) :=
  (μ.C.leg_add_right k _ _ _).symm

lemma mask_advance (i : Ray μ k) (p : i.p ∈ μ.C.split) (n x) :
    Masked μ (advance i n x) ↔ Masked μ x := by
  simp [Masked, advance,lift, μ.C.paint_flag k _ p]

lemma advance_zone (b : Arc μ k) {i : Ray μ k} (p : i.p ∈ μ.C.split)
    {x} (m : Masked μ x) (n : ℤ) :
    advance i n x ∈ b.zone ↔ pitch μ x + n * logPrime i.p ∈ b.win := by
  rw [Arc.zone,mem_ofPred_eq,advance_pitch,mask_advance i p]
  exact and_iff_left m

lemma advance_lights (b a : Arc μ k) {i : Ray μ k} (p : i.p ∈ μ.C.split)
    (l : b.Lights i) (n : ℤ)
    (m : pitch μ (b.ray i) + n * logPrime i.p ∈ a.win) :
    a.Lights i ∧ a.ray i = advance i n (b.ray i) := by
  have g := (advance_zone a p l.in_zone.2 n).mpr m
  rw [advance_leg] at g ⊢
  exact ⟨⟨_,g⟩,Arc.ray_eq g⟩

variable (u : Pool μ) (b : Arc μ k) (v : Nat.Primes → Set (Step μ k)) (s : ℝ)

def trap : Match μ k where
  s := s
  primes := u.s
  sel p := {z | ∃ j, leg ⟨p,z⟩ j ∈ b.zone ∩ v p}

lemma trap_good (m : ∀ p, MeasurableSet (v p)) (p : 0 < s) :
    (trap u b v s).Good where
  pos := p
  good q h := u.good ⟨q,h⟩
  meas p _ := by
    rw [trap]; dsimp only
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j =>
      (continuous_phaseLeg (p := p) (μ.C.phi k p) j).measurable (b.zone_meas.inter (m p))

lemma trap_captures (m : ∀ p, MeasurableSet (v p)) : b.Captures (trap u b v s) v where
  meas := m
  sel i _ := by
    constructor
    · rintro ⟨j,n⟩
      rw [Arc.ray_eq n.1]
      exact n
    · exact fun h => ⟨b.line i,h⟩

/-- Arena for the shared-input pole bridge (low=false) or
medium pool (low=true). -/
def tower (b : Arc μ k) (a : Pole μ k) (s : ℝ) (low : Bool) : Belt b.band a.band where
  toMatches := trap a.u b (fun _ => univ) s
  l := b.find
  r := a.find
  low := low

variable {b} {a : Pole μ k} {s} {low : Bool}

lemma tower_net : b.Net (tower b a s low).toMatches :=
  trap_captures _ _ _ _ (fun _ => MeasurableSet.univ)

lemma tower_caught : b.Caught (tower b a s low).toMatches :=
  tower_net.caught

lemma tower_valid (low) (h : b.Framed) (p : 0 < s) (m : b.i = !a.i)
    (q : ∀ x ∈ b.zone, ratio a.i s / s * b.lure s x = 1)
    (t : σ 10000 ≤ b.T * a.T) :
    (tower b a s low).Valid σ := by
  let w := (tower b a s low).toMatches
  have e : a.Shares w := rfl
  have g : w.Good := trap_good _ _ _ _ (fun _ => MeasurableSet.univ) p
  exact {
    left := h.good
    right := a.good
    ok := g
    l := h.hits tower_caught p
    r := a.hits e p
    apart := a.apart h
    large := by rw [h.T,a.cost]; exact t
    tight := by
      rw [a.cross b.band m]
      exact le_mul_of_one_le_left (mul_pos h.good.pos a.good.pos).le
        (le_add_of_nonneg_right (σ.nn _))
    marg_l := Pole.left e h g tower_net q _
    marg_r := Pole.right e h g tower_net q _
  }

lemma tower_enough (low) (h : b.Framed) (p : 0 < s) {M C} (c : 0 ≤ C)
    (m : ∀ x ∈ b.zone, b.foot s x + a.foot s ≤ M)
    (t : M^2 ≤ C^2 * (b.T * a.b) * s) :
    Enough (tower b a s low) M C where
  good := trap_good _ _ _ _ (fun _ => MeasurableSet.univ) p
  left := h.compact
  right := a.compact
  nonneg := c
  reaches l := by
    have d := tower_caught l
    rw [h.footprint d,a.footprint l.1]
    exact m _ d.in_zone
  price := by
    rw [h.T,a.cost,Pole.T]
    exact (div_le_iff₀ p).mpr
      ((mul_le_mul_of_nonneg_left t a.u.total_pos.le).trans_eq (by ring))

/-- Right itinerary for a coupon. -/
def Revisit (w : Match μ k) (b o : Arc μ k) (n : ℤ) :=
  o.Caught w ∧ ∀ i, w.Live i → o.ray i = advance i n (b.ray i)

lemma revisit_zero {w : Match μ k} (c : b.Caught w) : Revisit w b b 0 :=
  ⟨c,fun _ _ => by simp [advance]⟩

lemma tower_revisit {o : Arc μ k} {n : ℤ}
    (d : ∀ x ∈ b.win, ∀ q ∈ a.u.s, x + n * logPrime q ∈ o.win) :
    Revisit (tower b a s low).toMatches b o n := by
  have z i (l : (tower b a s low).Live i) := advance_lights b o
    (a.u.split _ l.1) (tower_caught l) n (d _ (tower_caught l).in_zone.1 _ l.1)
  exact ⟨fun i l => (z i l).1,fun i l => (z i l).2⟩

lemma tower_third {o : Arc μ k} {n : ℤ} {M C}
    (e : Enough (tower b a s low) M C)
    (h : o.Framed) (d : Revisit (tower b a s low).toMatches b o n)
    (m : ∀ x ∈ o.zone, o.foot s x = M) :
    (tower b a s low).Third o.band o.find C :=
  e.arc h d.1 (fun _ l => m _ (d.1 l).in_zone)


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
