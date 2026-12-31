module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Fixture
import Mathlib.Tactic.LinearCombination

/-!
# Solving the pressure problem

We find a finite-width hit using recovery and cost minimization. Recovery
is also our way of ensuring we can keep desired symmetries. Then show
that root near-optimality is robust to adjoining passive states as needed
for calibration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open EN Lab FinLaw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {A A' : Lab finiteKit} {P : Spool B}

namespace Fixture

variable {X : Type*} [PseudoMetricSpace X] [Zero X]
variable {R : Fixture P X} {s : Scale} {k : Patrol B A} {δ : ℝ}
  {p : R.Frame A} {z x : State P.Y A} {f : Concave X}

/-! ## Cost estimate and gap -/

private lemma Basis.gap_four (h : R.Basis) (p : R.Frame A) (b c)
    (x y z w : State P.Y A) :
    (P.window b c).gap x w ^ 2 + (P.window b c).gap y z ^ 2 -
      ((P.window b c).gap x z ^ 2 + (P.window b c).gap y w ^ 2) ≤
      2 * (dist x y * dist z w) := by
  have d := h.four p b.i (b.d c) (R.draw p x) (R.draw p y) z w
  rw [h.iso] at d
  simp only [h.read] at d
  have e := d.trans (mul_le_mul_of_nonneg_left ((P.fog ..).le ..) dist_nonneg)
  unfold Spool.window
  linear_combination 2 * e

private lemma Basis.toll (h : R.Basis) (k : Patrol B A)
    (x y z w : State P.Y A) :
    P.toll k x w + P.toll k y z - (P.toll k x z + P.toll k y w) ≤
      2 * (dist x y * dist z w) := by
  unfold Spool.toll
  simp only [← expect_add, ← expect_sub]
  refine expect_le _ fun i _ => expect_le _ fun c _ => ?_
  simpa using h.gap_four (R.pin A) (k.band i) c x y
    (push (k.gate i c) z) (push (k.gate i c) w)

/-- Slack predicts cost change up to strictly discounted curvature. -/
lemma Pot.slack_cost (w : R.Pot p s k δ z x f) (h : R.Basis) (k0 : k.Ready s δ)
    {y u v} (hx : P.Fine x u) (hy : P.Fine y v) :
    |slack f (R.draw p x) - slack f (R.draw p y) -
      (P.cost s k δ z x - P.cost s k δ z y)| ≤
    (1-δ) * dist (R.draw p x) (R.draw p y) ^ 2 / 2 := by
  have lo := h.toll k x y x y
  have hi := h.toll k x y y x
  rw [dist_comm y x] at hi
  rw [h.iso, abs_le']
  have n := sub_nonneg.mpr k0.hi
  have ex := w.eval h k0 hx
  have ey := w.eval h k0 hy
  unfold slack Spool.cost
  constructor
  · linear_combination (1-δ) * hi / 4 - ex + ey
  · linear_combination (1-δ) * lo / 4 + ex - ey

variable [CAT0 X] [CompleteSpace X]

lemma Hit.gap (a : R.Hit s k δ z x (s (-1000))) (h : R.Basis)
    {y u} (hy : P.Fine y u) :
    δ / 4 * dist x y ^ 2 ≤ P.cost s k δ z y - P.cost s k δ z x + s (-100) := by
  obtain ⟨f,w,r⟩ := a.root (R.pin _)
  rw [← h.iso (R.pin _) x y, div_mul_eq_mul_div]
  refine (r.gap (w.mem h hy) a.ready.pos a.ready.hi ?_).trans
    (add_le_add_right ((((s.const 3).mul (s.cap _)).div _ a.ready.lo).atMost _) _)
  have e := (abs_le.mp (w.slack_cost h a.ready a.fine hy)).1
  unfold slack at e
  linear_combination e

/-! ## Optimizing with symmetry -/

private lemma Pot.low (w : R.Pot p s k δ z x f) (h : R.Basis) (recov : R.Recovers)
    (k0 : k.Ready s δ)
    {u} (hu : 0 < u) (hu' : u ≤ s 1) (hz : P.Fine z u) (hx : P.Fine x u)
    (sym : P.Symmetric k z x) {ε}
    (low : ∀ a, P.Fine a u → P.Symmetric k z a →
      P.cost s k δ z x ≤ P.cost s k δ z a + ε * δ / 2) :
    Root f (R.draw p x) ε := by
  obtain ⟨y,ey,H⟩ := recov k0 hu hu' hz hx w
  have sy : P.Symmetric k z y := by
    intro g gz gh
    have gx := sym g gz gh
    refine dist_le_zero.mp (le_of_forall_pos_le_add fun e he => ?_)
    obtain ⟨a,ha,r,_⟩ := H (e^2/8) (by positivity)
    have r' : Root f (R.draw p (push g a)) (e^2/8) := by
      refine ⟨w.mem h (h.perm g ha), le_trans (le_of_eq ?_) r.le⟩
      have link : P.link k (push g a) z = P.link k a z := by
        conv_lhs => rw [← gz]
        simp only [Spool.link,Cal.Fog.iso]
      have d := w.eval h k0 (h.perm g ha)
      have t := gh a x
      rw [gx] at t
      rw [link,t,h.fee_perm] at d
      unfold slack
      linear_combination w.eval h k0 ha - d
    have bound : √(2 * (e^2/8)) ≤ e/2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, le_of_eq (by ring)⟩
    refine (dist_triangle_right _ _ (push g a)).trans ?_
    rw [dist_push, ← h.iso p y a, ← h.iso p y (push g a), ey]
    linarith [r.distance,r'.distance]
  refine Root.from_low (w.mem h hx) k0.pos k0.hi fun e he => ?_
  obtain ⟨a,ha,r,sa⟩ := H e he
  have d := low a ha (fun g gz gh => sa g (sy g gz gh))
  have t := (abs_le.mp (w.slack_cost h k0 hx ha)).2
  unfold slack at t
  exact ⟨_,r,by linear_combination t+d⟩

theorem finds (h : R.Basis) (creates : R.Creates) (recov : R.Recovers)
    (k0 : k.Ready s δ)
    {u} (hu : 0 < u) (hu' : u ≤ s 1) (hz : P.Fine z u) (ez : P.fee z ≤ s (-1000))
    {ε} (e : 0 < ε) :
    ∃ x, R.Hit s k δ z x ε ∧ P.Fine x u ∧ P.Symmetric k z x := by
  let S := P.cost s k δ z '' {x | P.Fine x u ∧ P.Symmetric k z x}
  have ne : S.Nonempty := ⟨_,z,⟨hz,fun _ g _ => g⟩,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,⟨hy,_⟩,rfl⟩
    refine add_nonneg (add_nonneg (mul_nonneg (s.nn _) (h.nonneg hy))
      (mul_nonneg (half_pos k0.pos).le ?_))
      (mul_nonneg (div_nonneg (sub_nonneg.mpr k0.hi) (by norm_num)) ?_)
    all_goals exact expect_nonneg _ fun _ _ => expect_nonneg _ fun _ _ => sq_nonneg _
  obtain ⟨_,⟨x,⟨hx,sx⟩,rfl⟩,low⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right _ (half_pos (mul_pos e k0.pos)))
  have b : u ≤ 2 * s 1 := by linarith
  refine ⟨x,⟨k0,h.widen hz b,ez,h.widen hx b,?_⟩,hx,sx⟩
  intro p
  obtain ⟨f,w⟩ := creates k0 (h.widen hz b) (h.widen hx b) p
  refine ⟨f,w,w.low h recov k0 hu hu' hz hx sx fun a ha sa => low.le.trans ?_⟩
  exact add_le_add_left (csInf_le bd ⟨a,⟨ha,sa⟩,rfl⟩) _

/-! ## Passive passenger -/

private lemma pad_fire (k : Patrol B A) (i σ c) (z x : State P.Y A) (y : State P.Y A') :
    push ((k.pad A').fire i σ c) (pick (z ⊗ₑ y) (x ⊗ₑ y) σ) =
      push (k.fire i σ c) (pick z x σ) ⊗ₑ y := by
  rcases σ with _|⟨_|_⟩ <;> simp [pick,Patrol.fire,signGate,Patrol.pad,push_prod]

omit [CAT0 X] [CompleteSpace X] in
private lemma aim_passive (h : R.Basis) (q : R.Frame (A.prod A'))
    (e : ∀ t, R.draw p t = R.draw q (t ⊗ₑ 0))
    (k : Patrol B A) (δ z x y v) :
    R.aim q (k.pad A') δ (z ⊗ₑ y) (x ⊗ₑ y) v - R.aim p k δ z x v ≤
      dist y 0 * dist (R.draw p x) v := by
  unfold aim focus
  simp only [pad_fire]
  simp only [Patrol.law,Patrol.pad]
  rw [← expect_sub]
  refine expect_le _ fun ⟨i,σ⟩ _ => ?_
  rw [← expect_sub]
  refine expect_le _ fun c _ => ?_
  rw [e,e,mul_comm,dist_comm _ v]
  let b := k.band i
  let t := push (k.fire i σ c) (pick z x σ)
  have d := h.four q b.i (b.d c) v (R.draw q (x ⊗ₑ 0)) (t ⊗ₑ y) (t ⊗ₑ 0)
  replace d := d.trans (mul_le_mul_of_nonneg_left ((P.fog ..).le ..) dist_nonneg)
  rw [dist_tens_tens_left,h.prism _ _ _ _ _ y] at d
  linear_combination d

theorem solve (h : R.Basis) (creates : R.Creates) (recov : R.Recovers)
    (k0 : k.Ready s δ)
    {u} (hu : 0 < u) (hu' : u ≤ s 1) (hz : P.Fine z u) (ez : P.fee z ≤ s (-2000)) :
    ∃ x, R.start.Solid s k δ z x ∧ P.Fine x u ∧ P.Symmetric k z x := by
  obtain ⟨x,H,hx,sx⟩ := finds h creates recov k0 hu hu' hz (ez.trans s.mono) (s.pos (-3000))
  refine ⟨x,⟨?_,?_⟩,hx,sx⟩
  · refine ⟨k0,H.center,H.fee,H.fine,?_⟩
    intro p
    obtain ⟨f,w,r⟩ := H.root p
    exact ⟨f,w,r.mono s.mono⟩
  intro A' (y : State P.Y A') hy ey
  have wide : u + s 1 ≤ 2 * s 1 := by linarith
  have k' : (k.pad A').Ready s δ := ⟨k0.lo,k0.hi,k0.hot⟩
  have ty : P.Fine y (s 1) := hy
  have cy : s.Cap (-2000) (P.fee y) := ⟨h.nonneg ty,ey⟩
  have z' := h.widen (h.tens hz ty) wide
  have x' := h.widen (h.tens hx ty) wide
  refine ⟨k',z',?_,x',fun q => ?_⟩
  · have cz : s.Cap (-2000) (P.fee z) := ⟨h.nonneg hz,ez⟩
    exact (h.fee_tens hz ty).trans_le ((cz.add cy).atMost _)

  obtain ⟨p,e⟩ := h.left q
  obtain ⟨f,w,r⟩ := H.root p
  obtain ⟨g,v⟩ := creates k' z' x' q
  refine ⟨g,v,?_⟩
  have sub' : g.dom ⊆ f.dom := by rw [v.dom,w.dom]
  refine (r.passive (D := dist y 0) (cost := s 10 * P.fee y)
    (v.mem h x') dist_nonneg sub' ?_ ?_).mono ?_
  · intro a ha
    rw [v.val _ ha, w.val _ (sub' ha)]
    linear_combination aim_passive h q e k δ z x y a
  · rw [v.eval h k' x', w.eval h k0 hx,h.fee_tens hx ty]
    rw [dist_comm 0 (z ⊗ₑ y),dist_comm 0 (x ⊗ₑ y),dist_comm 0 x,dist_comm 0 z]
    simp only [ dist_tens_zero_sq, Spool.link, Spool.toll, Patrol.pad,
      push_prod,push_refl,Cal.Fog.pad]
    ring
  · have dy : s.Cap 1 (dist y 0) := ⟨dist_nonneg,h.norm ty⟩
    have e₀ := s.cap (-3000)
    have we : s.Cap (-1400) √(2 * s (-3000)) := by
      refine ⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff).mpr ⟨s.nn _,?_⟩⟩
      rw [s.sq]; exact (s.two.mul e₀).atMost _
    exact ((e₀.add (dy.mul we)).add ((s.cap _).mul cy)).atMost _

end Fixture
end OAI.NumberTheory.Langlands.BlochKato.Pump
