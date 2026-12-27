module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Aim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Incidence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Receipt

@[expose] public section
noncomputable section

/-!
The angle argument. Uniform even for extremely thin target slits,
with costs scaling with angular share. Mean over frames.

We compare target bill to source bill after a shift in frame. Shifts
always act on the right (frame-relative). The source frequency band
slides with x on an absolute scale (after normalization).

On a short interval of source x:
- Sum the shift receipts over fine slabs in a broad slab. Each
  comparison survives locally (Clip).
- Average broad slabs over transverse directions. They have small
  incidence, so the average source cost can be paid at the rate of
  an incidence bound times (full-sector cost + error).

This controls the upper envelope of target costs.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
open Filter MeasureTheory Real

def angleCost (C : ℕ) := 300000 + 3200000 * (sourceCost C + 1)

lemma angleCost_pos (C) : 0 < angleCost C := by
  have := sourceCost_pos C
  unfold angleCost; positivity

namespace Port
variable {τ : Dial} (p : Port τ) (S : Surface) {a : ℝ} (ha : 0 < a)
    (Y : Aspect) (s : Slit τ)

def target : Hood where
  f u := p.bill S a (τ.T/10) Y.target (s.atFrame u)
  cap := τ.T/10 * (s.share * (S.d * log p.n))
  nonneg u := p.nonneg S ha.le (by have := τ.pos; positivity) _ _
  bounded u := by
    rw [← s.share_at u]
    exact S.bill_upper ha.le (by have := τ.pos; positivity) p.safe

def claim :=
  (p.target S ha Y s).mean - 300000 * S.d * (p.m * s.share)

lemma claim_one {X : Set ℝ} (c : Frame → Sector) (v : Frame)
    (hit : ∀ u, ∀ x ∈ X, τ.Hits x (c u) (s.atFrame (u*v))) :
    Receipt X (p.claim S ha Y s) (fun u x => p.bill S a (τ.T/2) (τ.source Y x) (c u)) := by
  refine Receipt.shift _ v _ ?_
  intro u x hx
  filter_upwards [s.around (hit u x hx)] with w close
  rw [← s.share_at w]
  exact p.turn S ha Y close

lemma collective (g : Spread s.e τ.η)
    (large : 2*g.k*τ.T ≤ 1000*τ.η*p.m)
    (l r : ℝ) (hl : 0 ≤ l) (lr : l ≤ r) (hr : r ≤ 1) (near : r ≤ l + τ.η) :
    Receipt (Set.Icc l r) (s.k * p.claim S ha Y s) (fun u x =>
      1000 * τ.η * (p.bill S a (τ.T/2) (τ.source Y x) (.full (u.turn s.e)) + S.d * p.m)) := by
  obtain ⟨f,mono,low,last,hits⟩ := s.grid hl lr hr near
  let B x := p.bill S a (τ.T/2) (τ.source Y x)
  have toll x : Toll (B x) (2*(τ.T/2)*S.d) :=
    p.toll S ha (half_pos τ.pos).le (τ.mild Y x)
  let c j a b (u : Frame) := Sector.slab (u.turn s.e) (u.turn (g.n j)) (f a) (f b)
  have fine j (i : Fin s.k) : Receipt (Set.Icc l r) (p.claim S ha Y s)
      (fun u x => B x (c j i (i.val+1) u)) := by
    obtain ⟨v,h⟩ := hits _ (g.perp j) i
    exact p.claim_one S ha Y s _ v h
  have broad j : Receipt (Set.Icc l r) (s.k * p.claim S ha Y s)
      (fun u x => B x (c j 0 s.k u)) :=
    (Receipt.fin (fine j)).mono (fun u x _ =>
      (toll x).slab_partition ((u.inner_map_map ..).trans (g.perp j)) f mono s.k)
  refine (Receipt.weighted broad g.nn g.one).mono ?_
  intro u x _
  simp only [c,last]
  apply ((toll x).incidence g.nn g.one (u.turn s.e) (fun j => u.turn (g.n j)) _ _
    (mul_nonneg (by norm_num) τ.η_pos.le) (g.incidence u low)).trans
  rw [Fintype.card_fin]
  have sd := S.pos
  unfold B
  linear_combination S.d * large

open intervalIntegral

lemma angle {C : ℕ} {R : ℝ} (h : p.Smooth S C R) (hr : 1 ≤ R)
    (g : Spread s.e τ.η) (large : 2*g.k*τ.T ≤ 1000*τ.η*p.m) :
    (p.target S ha Y s).mean ≤ angleCost C * S.d * R * p.m * s.share := by
  have d := S.pos
  have m := p.pos
  have e := τ.η_pos
  have paid : s.k * p.claim S ha Y s ≤
      1000 * τ.η * ((sourceCost C + 1) * S.d * R * p.m) := by
    refine Receipt.average τ.η_pos (p.collective S ha Y s g large) (fun u => ?_)
    obtain ⟨f,i,v,w⟩ := h.majorant hr Y (u.turn s.e) ha
    refine ⟨fun x => 1000 * τ.η * (f x + S.d * p.m),
      (i.add intervalIntegrable_const).const_mul _, ?_, ?_⟩
    · rw [intervalIntegral.integral_const_mul,integral_add i intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
      linear_combination (1000 * τ.η) * v + (1000 * τ.η * S.d * p.m) * hr
    · intro x hx
      exact mul_le_mul_of_nonneg_left (add_le_add (w x hx) le_rfl) (by positivity)
  have cost := sourceCost_pos C
  have share := s.share_pos
  have R0 := zero_lt_one.trans_le hr
  rw [angleCost]
  apply le_of_mul_le_mul_left _ s.k_pos
  unfold claim at paid
  linear_combination paid + (1000 * ((sourceCost C + 1) * S.d * R * p.m)) * s.k_low +
    (s.k * 300000 * S.d * p.m * s.share) * hr

end Port

def Port.Success {τ : Dial} (p : Port τ) (S : Surface) (C : ℕ) (R : ℝ) (e : Axis) : Prop :=
  ∀ {a}, (ha : 0 < a) → (Y : Aspect) → (s : Slit τ) → s.e = e →
    (p.target S ha Y s).mean ≤ angleCost C * S.d * R * p.m * s.share

theorem Rig.angle {S : Surface} {C : ℕ} {R : ℝ} (h : Rig S C R)
    (τ : Dial) (e : Axis) :
    ∀ᶠ m in atTop, ∃ p : Port τ, p.m = m ∧ p.Success S C R e := by
  obtain ⟨g⟩ := spread e τ.η_pos (by linarith [τ.tiny])
  have threshold := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.smooth τ,threshold.eventually
    (eventually_ge_atTop (2*g.k*τ.T / (1000*τ.η)))] with m good large
  obtain ⟨p,rfl,hp⟩ := good
  refine ⟨p,rfl,?_⟩
  intro a ha Y s eq
  subst e
  exact p.angle S ha Y s hp h.grain g
    ((div_le_iff₀' (mul_pos (by norm_num) τ.η_pos)).mp large)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
