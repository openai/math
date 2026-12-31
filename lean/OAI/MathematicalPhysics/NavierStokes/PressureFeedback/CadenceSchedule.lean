module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Slot
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Plant
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Track
import OAI.Analysis.AsymptoticField.Thicken
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Choosing both windings

Pick a standard mesh count to hit prescribed endpoints exactly,
and round depth markers upward to individual gates. Then construct
routing bands and read the pair schedules.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace PressureFeedback.Cadence

open LaunchDepth Analysis.AsymptoticField HarmonicTransfer BufferedCylinder
open Real (exp)
open scoped FastCol

section

variable [Scale] [Day]

class Paint₁ : Prop where
  one : Day.theater.Painted

variable [Params] [Hall] [Encore] [Act]

class Paint₂ : Prop where
  two : t2.theater.Painted

end

/-! ## Selecting gates by depth -/

private lemma stride {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    let n := ⌈x / a⌉₊
    0 < n ∧ x ≤ n * a ∧ n * a < x + a :=
  ⟨Nat.ceil_pos.mpr (div_pos hx ha), (div_le_iff₀ ha).mp (Nat.le_ceil _), by
    simpa [add_mul, ha.ne'] using
      mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hx ha).le) ha⟩

structure GateMesh [p : Params] (m : ℕ) (a d : ℝ) : Prop where
  lower : exp (p.S 271) ≤ a
  upper : a ≤ exp (p.S 270)
  complete : a ^ m = exp (2 * d)

section
variable [p : Params]

private lemma mesh [FarApart] (d : ℝ) (hd : p.S 270 < d) :
    ∃ m a, 0 < m ∧ GateMesh m a d := by
  have s := p.S_pos 270
  have h := s.trans hd
  let m := ⌈2 * d / p.S 270⌉₊
  obtain ⟨mp, lo, hi⟩ := stride (mul_pos two_pos h) s
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr mp
  refine ⟨m, exp (2 * d / m), mp, ?_, ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    apply (show p.S 271 ≤ p.S 270 / 2 by tfast).trans
    apply (le_div_iff₀ pos).mpr
    linarith
  · exact Real.exp_le_exp.mpr ((div_le_iff₀' pos).mpr lo)
  · rw [← Real.exp_nat_mul, mul_div_cancel₀ _ pos.ne']

private def reach (m : ℕ) (a b : ℝ) (i : ℕ) :=
  exp b * Real.sqrt (a ^ (m - i))

variable {m : ℕ} {a d : ℝ}

private lemma GateMesh.turns (h : GateMesh m a d) : 1 < a :=
  (Real.one_lt_exp_iff.mpr (p.S_pos _)).trans_le h.lower

private lemma GateMesh.top (h : GateMesh m a d) (b) :
    reach m a b 0 = exp (b + d) := by
  rw [reach, Nat.sub_zero, h.complete, Real.exp_add,
    ← Real.exp_half, mul_div_cancel_left₀ _ two_ne_zero]

private lemma GateMesh.anti (h : GateMesh m a d) (b) :
    Antitone (reach m a b) :=
  geo_anti _ h.turns.le (Real.exp_pos _).le

private lemma GateMesh.hit (h : GateMesh m a d) (b x d' : ℝ) (eq : b + d' = x)
    (hd : 0 < d') (lt : d' + p.S 270 < d) :
    Near (reach m a b) m (m - ⌈2 * d' / Real.log a⌉₊) x := by
  subst x
  let n := ⌈2 * d' / Real.log a⌉₊
  have l := Real.log_pos h.turns
  have u := (Real.log_le_iff_le_exp (one_pos.trans h.turns)).mpr h.upper
  have c : m * Real.log a = 2 * d := by
    rw [← Real.log_pow, h.complete, Real.log_exp]
  obtain ⟨z, lo, hi⟩ := stride (mul_pos two_pos hd) l
  have small : n < m := by
    rw [← Nat.cast_lt (α := ℝ), ← mul_lt_mul_iff_left₀ l]
    rw [c]
    linarith

  have e : reach m a b (m-n) = exp (b + n * Real.log a / 2) := by
    rw [reach, Nat.sub_sub_self small.le, Real.exp_add]
    rw [Real.exp_half, Real.exp_nat_mul, Real.exp_log (one_pos.trans h.turns)]
  refine ⟨Nat.sub_pos_of_lt small, Nat.sub_lt (z.trans small) z, ?_, ?_⟩
  all_goals rw [e, Real.exp_le_exp]
  all_goals linarith

private lemma order {R : ℕ → ℝ} (a : Antitone R) {i j : ℕ} {x y}
    (h : Near R m i x) (k : Near R m j y)
    (l : y + p.S 270 < x) : i < j :=
  lt_of_not_ge fun e =>
    (Real.exp_lt_exp.mpr l).not_ge (h.lo.trans ((a e).trans k.hi))

end

/-- First winding mesh. Retained between steps choosing the day and
assembling the second theater. -/
class PrimeDay [Scale] [p : Params] [Day] : Prop where
  mesh : GateMesh Day.passes Day.loom.turns rLaunch
  mark : Day.h = node Day.loom (p.B 525)

theorem first [LaunchDepth.ColorAPI] :
    WStep (FarApart TheaterBudget) (Day Paint₁ DayOK : PrimeDay) := by
  filter_upwards with p
  intros
  obtain ⟨m, a, hp, mesh⟩ := mesh rLaunch (by tfast)
  obtain ⟨t, law, width, passes, turns, palette⟩ :=
    ColorAPI.build TheaterBudget.budget hp mesh.turns
  rw [← passes, ← turns] at mesh
  let day : Day := ⟨t, node t.L (p.B 525)⟩
  have j := (mesh.hit 0 _ (p.B 525) rfl (by tfast) (by tfast)).lt
  have dep := mesh.complete.le.trans
    (show exp (2 * rLaunch) ≤ exp (p.B 900) by tfast)
  refine ⟨day, ⟨palette⟩, ⟨law, width, ?_, j, dep⟩,
    mesh, rfl⟩
  exact mesh.upper.trans (by tfast)

section
variable [Scale] [p : Params] [Day] [PrimeDay]

omit p [PrimeDay] in
private lemma reach_one : R₁ = reach Day.passes Day.loom.turns 0 := by
  funext i; rw [reach, Real.exp_zero, one_mul]; rfl

/-- Place another depth marker in T1. -/
theorem nearNode (x : ℝ) (lo : 0 < x) (hi : x + p.S 270 < rLaunch) :
    Near R₁ Day.passes (node Day.loom x) x := by
  rw [reach_one]
  exact PrimeDay.mesh.hit 0 x x (zero_add _) lo hi

theorem R₁_anti : Antitone R₁ := by
  rw [reach_one]
  exact PrimeDay.mesh.anti 0

theorem Near.lt_marker {i j x y} (h : Near R₁ Day.passes i x) (k : Near R₁ Day.passes j y)
    (l : y + p.S 270 < x) : i < j :=
  order R₁_anti h k l

end

section

variable [Scale] [p : Params]

private lemma timed [Asymptotic.Wind.Play.Laws] [FarApart] (c : LaunchDepth.Track) {d W ε}
    (m : GateMesh c.m c.L.turns d)
    (law : c.theater.Law W ε) (β : c.β = loopScale)
    (w : exp (-p.S 213) ≤ c.D.width)
    (p0 : 0 < c.r) (n : ‖c.r‖ = 1) :
    Timed c W ε := by
  have s : c.Setup W ε :=
    ⟨law.toFrame, p0, n, β.symm ▸ loopScale_pos, (β.symm ▸ norm_loopScale_lt.le)⟩
  refine ⟨s, law, s.laws, β.symm ▸ norm_loopScale, m.upper, m.lower, ?_⟩
  have pos := one_pos.trans m.turns
  rw [Track.width, Track.pause, Excursion.Loom.tick, β]
  calc
    _ < ‖loopScale‖ * (exp (p.S 270)^4)⁻¹ * exp (-p.S 213) := by tfast
    _ ≤ _ := by gcongr; exact m.upper

variable [Day] [Hall] [Encore] [Act]
variable [DayOK] [PrimeDay] [HallOK] [EncoreOK] [Asymptotic.Wind.Play.Laws] [FarApart]

private lemma grid
    (law : t2.theater.Law encoreW 1)
    (m₂ : GateMesh t2.m t2.L.turns (rStart - rNeck))
    (k : Day.deck.s.fits Act.extra)
    (k' : Encore.deck.s.fits Act.extra')
    (l : ‖Day.deck.s.len Act.extra‖ = exp (0.42 * delta))
    (l' : ‖Encore.deck.s.len Act.extra'‖ = exp (0.1 * delta)) :
    GridOK := by
  have m₁ : GateMesh t1.m t1.L.turns rLaunch := PrimeDay.mesh
  have w : exp (-p.S 213) ≤ Day.deck.width := by rw [DayOK.width]; tfast
  have rp := HallOK.castle.size_pos
  have rn := HallOK.castle.size_norm
  have T₁ := timed t1 m₁ DayOK.law rfl w rp rn
  have z : Day.deck.s.fits (Day.loom.steps Day.passes) := T₁.laws.fits_steps Day.passes
  have split : Day.deck.s.fits toSplit := z.add k
  have κ : ‖kappa‖ = exp delta := by
    rw [kappa, toSplit, Day.deck.s.len_add z k, norm_mul, l]
    have len : ‖Day.deck.s.len (Day.loom.steps Day.passes)‖ = exp (2 * rLaunch) :=
      (T₁.laws.norm_len _).trans m₁.complete
    rw [len]
    tfast

  have p₁ : 0 < beforeSplit := mul_pos rp (Day.deck.s.size_pos split)
  have n₁ : ‖beforeSplit‖ = 1 := by
    rw [beforeSplit, norm_mul, Day.deck.s.norm_size split, mul_one]; exact rn
  have p₂ : 0 < afterSplit := mul_pos p₁ EncoreOK.pos
  have n₂ : ‖afterSplit‖ = 1 := by rw [afterSplit, norm_mul, n₁, EncoreOK.norm, mul_one]
  have pr : 0 < root₂ := mul_pos p₂ (Encore.deck.s.size_pos k')
  have nr : ‖root₂‖ = 1 := by
    rw [root₂, norm_mul, n₂, Encore.deck.s.norm_size k', mul_one]
  have T₂ := timed t2 m₂ law rfl EncoreOK.width pr nr
  have top₂ : R₂ 0 = exp rStart := (m₂.top rNeck).trans
    (congrArg _ (add_sub_cancel ..))

  have top₁ : R₁ 0 = exp rLaunch := by rw [reach_one, PrimeDay.mesh.top, zero_add]
  have B := nearNode (4 * p.B 700) (by tfast) (by tfast)
  have H := nearNode (p.B 525) (by tfast) (by tfast)
  have Q := nearNode (p.B 512) (by tfast) (by tfast)
  have aq := nearNode (p.B 510) (by tfast) (by tfast)
  have s := nearNode (p.B 450) (by tfast) (by tfast)
  have n := nearNode (p.B 420) (by tfast) (by tfast)
  have j := nearNode (p.B 357) (by tfast) (by tfast)
  have P := nearNode (p.B 337) (by tfast) (by tfast)
  have ap := nearNode (p.B 335) (by tfast) (by tfast)
  have D := nearNode (p.B 306) (by tfast) (by tfast)
  have E := nearNode (p.B 304) (by tfast) (by tfast)
  rw [← PrimeDay.mark] at H
  have F := m₂.hit rNeck (p.B 870) (_ - rNeck) (add_sub_cancel ..) (by tfast) (by tfast)
  have V := m₂.hit rNeck (p.B 811) (_ - rNeck) (add_sub_cancel ..) (by tfast) (by tfast)
  exact ⟨T₁, top₁, B, H, Q, aq, s, n, j, P, ap, D, E,
    B.lt_marker H (by tfast), H.lt_marker Q (by tfast), Q.lt_marker aq (by tfast),
    aq.lt_marker s (by tfast), s.lt_marker n (by tfast), n.lt_marker j (by tfast),
    j.lt_marker P (by tfast), P.lt_marker ap (by tfast),
    ap.lt_marker D (by tfast), D.lt_marker E (by tfast),
    k, split, k', l, κ, l', p₁, n₁, p₂, n₂, T₂, top₂, F, V, order (m₂.anti _) F V (by tfast),
    sub_add_cancel .., sub_add_cancel ..⟩

end

theorem second [Asymptotic.Wind.Play.API] [LaunchDepth.ColorAPI] :
    WStep (FarApart DayOK PrimeDay HallOK EncoreOK) (Act Paint₂ : GridOK) := by
  filter_upwards
  intros
  obtain ⟨m, a, hp, h⟩ := mesh (rStart - rNeck) (by tfast)
  obtain ⟨t, law, deck, passes, turns, palette⟩ :=
    ColorAPI.install EncoreOK.deck hp h.turns
  obtain ⟨k, hk, len⟩ := Day.deck.s.exists_norm_len
    (show 1 ≤ exp (0.42 * delta) by tfast)
  obtain ⟨k', hk', len'⟩ := Encore.deck.s.exists_norm_len
    (show 1 ≤ exp (0.1 * delta) by tfast)
  rw [← passes, ← turns] at h
  let act : Act := ⟨t, k, k'⟩
  have eq : t2.theater = t := by
    change { t with D := Encore.deck } = t
    rw [← deck]
  rw [← eq] at law palette
  exact ⟨act, ⟨palette⟩, grid law h hk hk' len len'⟩

/-! ## Cut-price index

Used both on winding tracks (`site` from an entry gate i is
this index, bounded below at i) and on the neck reel (`stop`).
-/

namespace CutIndex
open Set

variable [Scale]

/-- First marker not yet strictly passed (testing with a collar),
capped to last allowable index. -/
@[expose] def get (g : ℕ → 𝓡) (r : ℝ) (m : ℕ) (t : 𝓡) :=
  sInf {k | k = m ∨ t ∈ thicken r (Iic (g k))}

variable {g : ℕ → 𝓡} {r : ℝ} {m i : ℕ} {s t : 𝓡}

lemma spec : get g r m t = m ∨ t ∈ thicken r (Iic (g (get g r m t))) :=
  Nat.sInf_mem (s := {k | k = m ∨ t ∈ thicken r (Iic (g k))}) ⟨_, .inl rfl⟩

lemma cap : get g r m t ≤ m :=
  Nat.sInf_le (Or.inl rfl)

lemma upper (h : t ∈ thicken r (Iic (g i))) : get g r m t ≤ i :=
  Nat.sInf_le (Or.inr h)

lemma lower (hi : i ≤ m) (h : ∀ j < i, t ∉ thicken r (Iic (g j))) : i ≤ get g r m t :=
  (spec (g := g) (m := m) (t := t) (r := r)).elim
    (fun e => hi.trans_eq e.symm) fun a => not_lt.mp fun k => h _ k a

private lemma step (h : Fringe r s t) : get g r m s ≤ get g r m t :=
  Nat.sInf_le (spec.imp_right fun a =>
    (mem_thicken_Iic' (thicken_pos a)).mpr (h.trans (fringe_Iic a)))

lemma mono : Monotone (get g r m) :=
  fun _ _ h => step (.le h)

lemma near (h : ‖s - t‖ < r) : get g r m s = get g r m t :=
  le_antisymm (step (.ball h)) (step (.ball' h))

end CutIndex

/-! ## Routing: the geometry of gate bands -/

open Set Track Asymptotic.Wind

variable [Scale] [p : Params]

section

variable {a b : 𝓡}

private lemma split (a t : 𝓡) :
    t ∈ thicken collar (Iic a) ∨ t ∈ thicken collar (Ici a) :=
  (le_total t a).imp (fun h => subset_thicken (Real.exp_pos _) h)
    (fun h => subset_thicken (Real.exp_pos _) h)

private lemma cut_ray (l : a ≤ b) :
    thicken collar (Ici a) = thicken collar (Icc a b) ∪ thicken collar (Ici b) := by
  rw [← thicken_union, Icc_union_Ici_eq_Ici l]

end

variable {c : LaunchDepth.Track} {W ε : ℝ} {i j : ℕ} {t : 𝓡}

private lemma overlap (i t) :
    t ∈ (toGate c) i ∩
      (suffixBand c) i ↔ ‖t - c.gate i‖ < collar := by
  refine ⟨fun h => (le_total t _).elim (thicken_close_Ici h.2) (thicken_close_Iic h.1), fun s => ?_⟩
  exact ⟨⟨_, le_rfl, s⟩, ⟨_, le_rfl, s⟩⟩

private lemma bySite (l : i ≤ j) (h : t ∈ (toGate c) j) :
    (site c) i t ≤ j := max_le l (CutIndex.upper h)

section

variable (L : c.Laws W ε) (l : collar ≤ c.pause)
include L

omit p in
lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchDepth.Track.Laws.gate_le
    (h : i ≤ j) (k : j ≤ c.m) :
    c.gate i ≤ c.gate j :=
  h.eq_or_lt.elim (by rintro rfl; exact le_rfl)
    (fun lt => (L.gate_lt lt k).le)

private lemma samePair (h : i < c.m) :
    (pairBand c) i = (shortBand c) i ∪
      (joinBand c) i := by
  rw [pairBand, shortBand, joinBand, ← thicken_union,
    Icc_union_Icc_eq_Icc (L.start_lt h.le).le (Laws.gate_le L (Nat.le_succ i) h)]

private lemma classify (hi : i ≤ c.m)
    (h : t ∈ (path c) i ∩ (early c)) :
    t ∈ (shortBand c) i ∧ (site c) i t = i ∨
      ∃ j, i ≤ j ∧ j < c.m ∧ t ∈ (joinBand c) j ∧
        (site c) i t = j+1 := by
  have m := bySite hi h.2
  have a : i ≤ (site c) i t := le_max_left ..
  have b : (firstSite c) t ≤ (site c) i t := le_max_right ..
  have at' : t ∈ (toGate c) (site c i t) := by
    rcases CutIndex.spec (g := c.gate) (m := c.m) (r := collar) (t := t) with eq | ht
    · rw [le_antisymm m (eq.symm.trans_le b)]; exact h.2
    exact thicken_set_mono (Iic_subset_Iic.mpr (Laws.gate_le L b m)) ht
  rcases a.eq_or_lt with e | lt
  · left
    refine ⟨?_, e.symm⟩
    rw [shortBand, thicken_Icc_eq_inter (L.start_lt hi).le]; rw [← e] at at'
    exact ⟨h.1, at'⟩
  right
  obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le i).trans_lt lt).ne'
  rw [eq] at m lt at'
  have ji := Nat.le_of_lt_succ lt
  refine ⟨j, ji, m, ?_, eq⟩
  rw [joinBand, thicken_Icc_eq_inter (Laws.gate_le L (Nat.le_succ _) m)]
  refine ⟨(split _ _).resolve_left (fun t => ?_), at'⟩
  exact (bySite ji t).not_gt (eq.symm ▸ Nat.lt_succ_self j)

include l

private lemma apart (h : i < j) (k : j ≤ c.m) :
    Disjoint (toGate c i) (suffixBand c j) := by
  rw [Set.disjoint_left]
  intro t lo hi
  have g := thicken_gap_ray lo hi (Laws.gate_le L h.le k)
  rw [L.norm_gate h k] at g
  exact g.not_ge (l.trans L.pause_le)

private lemma fromSite (k : j ≤ c.m) (h : t ∈ (suffixBand c) j) :
    j ≤ (firstSite c) t :=
  CutIndex.lower k fun _ a b => disjoint_left.mp (apart L l a k) b h

end

/-! ## Reading the pair on the launch play -/

private abbrev rooted (c : LaunchDepth.Track) (i : ℕ) :=
  (c.short i).pre (c.anchor i) (c.inv i)

omit p in
private lemma rooted_rest (L : c.Laws W ε) (h : i ≤ c.m)
    (q : c.whole.Rest t (c.anchor i)) (s : (c.short i).Rest t id) :
    (rooted c i).Same c.whole t := by
  have a : Function.LeftInverse (c.whole.b t) (c.anchor i) :=
    q.f ▸ (L.whole.at' t trivial).left
  have b : Function.LeftInverse ((c.short i).b t) id :=
    s.f ▸ ((L.short h).at' t trivial).left
  have e : (rooted c i).Rest t (c.anchor i) := s.pre _ _
  refine ⟨e.f.trans q.f.symm, ?_, e.cmd.trans q.cmd.symm⟩
  funext x
  change c.inv i ((c.short i).b t x) = _
  rw [show (c.short i).b t x = x from b x]
  exact (a _).symm.trans (congrArg _ (L.right i x))

section

variable (L : c.Laws W ε) (l : collar ≤ c.pause)
include L

omit p in
private lemma play_zero : (play c) 0 = c.whole := by
  have ext (P Q : Play) (h : ∀ t, P.Same Q t) : P = Q :=
    Play.ext (funext fun t => (h t).f) (funext fun t => (h t).b) (funext fun t => (h t).cmd)
  apply ext
  intro t
  by_cases h : t ≤ c.gate 0; swap
  · exact Play.cut_right_strict (rooted c _) _ (lt_of_not_ge h)
  refine (Play.cut_left_full (rooted c _) c.whole h).trans ?_
  rcases le_total t c.launch with k | k
  · apply rooted_rest L (Nat.zero_le _) (L.before (subset_thicken L.pause_pos k))
    apply L.short_before (Nat.zero_le _)
    rw [L.start_zero]
    exact subset_thicken L.pause_pos k
  exact (L.same_short (subset_thicken L.pause_pos ⟨k, h⟩)).symm

include l

private lemma touch (h : i ≤ c.m) (t) (k : ‖t - c.gate i‖ < collar) :
    (rooted c i).Same c.whole t :=
  rooted_rest L h (L.at_gate h (k.trans_le l)) (L.short_after h ⟨_, le_rfl, k.trans_le l⟩)

private lemma initial (h : i ≤ c.m) (k : t ∈ (toGate c) i) :
    (play c i).Same (rooted c i) t :=
  Play.cut_left_near (touch L l h) k

private lemma suffix_side (h : i ≤ c.m) (k : t ∈ (suffixBand c) i) :
    (play c i).Same c.whole t :=
  Play.cut_right_near (touch L l h) k

private lemma duo (h : i < c.m) (k : t ∈ (pairBand c) i) :
    (play c i).Same ((c.pairPlay i).pre (c.anchor (i+1)) (c.inv (i+1))) t := by
  rw [samePair L h] at k
  rcases k with k | k
  · exact (initial L l h.le (thicken_set_mono Icc_subset_Iic_self k)).trans
      (L.pair_left h (thicken_radius_mono l k)).symm
  refine (suffix_side L l h.le (thicken_set_mono Icc_subset_Ici_self k)).trans ?_
  have b := thicken_radius_mono l k
  refine (L.same_join h b).trans ?_
  have pre {q r : Play} (f g) (e : q.Same r t) : (q.pre f g).Same (r.pre f g) t :=
    ⟨congrArg (· ∘ f) e.f, congrArg (g ∘ ·) e.b, e.cmd⟩
  exact pre _ _ (L.pair_right h b).symm

private lemma routing : (Routing c) W ε where
  gate_overlap := overlap
  split _ := split _
  to_mono h k := thicken_set_mono (Iic_subset_Iic.mpr (Laws.gate_le L h k))
  suffix_anti h k := thicken_set_mono (Ici_subset_Ici.mpr (Laws.gate_le L h k))
  disjoint := apart L l
  path h := cut_ray (L.start_lt h).le
  short h := thicken_Icc_eq_inter (L.start_lt h).le
  suffix h := cut_ray (Laws.gate_le L (Nat.le_succ _) h)
  join h := thicken_Icc_eq_inter (Laws.gate_le L (Nat.le_succ _) h)
  pair h := thicken_Icc_eq_inter ((L.start_lt h.le).le.trans (Laws.gate_le L (Nat.le_succ _) h))
  pair_union := samePair L
  site_mono _ := monotone_const.max CutIndex.mono
  site_bounds h _ := ⟨le_max_left .., max_le h CutIndex.cap⟩
  site_local i _ _ k := congrArg (max i) (CutIndex.near k)
  site_to := bySite
  site_from _ _ _ k h := (fromSite L l k h).trans (le_max_right ..)
  site_same a k h := (max_eq_right (a.trans (fromSite L l k h))).trans
    (max_eq_right (fromSite L l k h)).symm
  classify := classify L
  play_zero := play_zero L
  play_initial := initial L l
  play_suffix := suffix_side L l
  pair_play := duo L l
  toPairLaws := L.toPairLaws

end

open Ports

theorem Timed.routes [FarApart] (h : Timed c W ε) :
    (Routing c) W ε :=
  routing h.laws ((le_of_lt (lt_trans (by unfold collar; tfast) h.wide)).trans h.laws.width_le)

/-! ## Placing the paths on the slot clock -/

private lemma hours_of {t : 𝓡} (lo : 0.28 < t) (hi : t < 0.31) : t ∈ hours := by
  have u : t < 1 := hi.trans (by norm_num)
  exact Icc_subset_hours ⟨le_trans (by norm_num) lo.le, (u.trans Slot.one_lt_last).le⟩

private lemma seasons (h : Timed c W ε) (R : (Routing c) W ε)
    {b : 𝓡} (lo : 0.29 ≤ b) (hi : b ≤ 0.30) (launch : ‖c.launch - b‖ < 1) :
    Seasons c := by
  have speed : ‖c.β‖ < 1 := by
    rw [h.speed]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (p.S_pos _))
  have u : collar < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (p.S_pos _))
  have gate {i} (k : i ≤ c.m) : ‖c.gate i - b‖ < 1 :=
    um_trans_lt (by rwa [h.laws.norm_launch k]) launch
  have early : (early c) ⊆ Iio 0.31 := by
    intro t s
    rcases le_total t (c.gate c.m) with l | l
    · exact l.trans_lt (GridOK.centered lo hi (gate le_rfl)).2
    · exact (GridOK.centered lo hi (um_trans_lt ((thicken_close_Iic s l).trans u) (gate le_rfl))).2
  have late {i t} (k : i ≤ c.m) (s : t ∈ (path c) i) : 0.28 < t := by
    have o : ‖c.start i - b‖ < 1 :=
      um_trans_lt (by rwa [norm_sub_rev, h.laws.norm_start k]) (gate k)
    rcases le_total (c.start i) t with l | l
    · exact (GridOK.centered lo hi o).1.trans_le l
    · exact (GridOK.centered lo hi (um_trans_lt ((thicken_close_Ici s l).trans u) o)).1
  refine ⟨late, early, ?_, ?_⟩
  · intro i k
    rw [R.short k]
    exact fun _ t => hours_of (late k t.1) (early (R.to_mono k le_rfl t.2))
  · intro i k
    rw [R.pair k]
    exact fun _ t => hours_of (late k.le t.1) (early (R.to_mono k le_rfl t.2))

omit [Scale] p in
theorem route :
    WStep (FarApart GridOK) (Routes : Calendar) := by
  filter_upwards
  intros
  have x := GridOK.timed₁
  have y := GridOK.timed₂
  have r : Routes := ⟨x.routes, y.routes⟩
  exact ⟨r, seasons x r.routes₁ (by norm_num) le_rfl GridOK.launch_near₁,
    seasons y r.routes₂ le_rfl (by norm_num) GridOK.launch_near₂⟩

end PressureFeedback.Cadence

end

end OAI.MathematicalPhysics.NavierStokes
