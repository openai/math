module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Rebate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena.Reels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Source
import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.EN.GoodCost
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.Fr.Shell
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Chord
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Good
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Booth.Pass
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Simultaneous
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Size
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice

/-!
# Disjoint installation (Paper 5, first case of pulse:install)

## Local cost subadditivity with earnings
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Finset Filter
open scoped Topology

variable {K : LabelKit} {A : Lab K} {V κ : Type} (W : World K V)

/-- Cost estimate on a partial sum. -/
def Paid (x : κ → State W.gen A) (h : κ → ℝ) (s : Finset κ) (y : State W.gen A) :=
  ∀ f z, W.localCost f z y ≤
    ↑(∑ i ∈ s, (h i - ∑ v ∈ f, W.wt v * ((W.sun v).atLab A).J (x i) (z v)) : ℝ)

namespace Paid

variable [WorldLaw W] {x : κ → State W.gen A} {h : κ → ℝ}

lemma start : Paid W x h ∅ 0 := by
  intro f z
  simp [World.localCost,baseCost,WorldLaw.height_zero]

variable {W}

lemma step {s : Finset κ} {y} (p : Paid W x h s y)
    [DecidableEq κ] {i} (hi : i ∉ s) (l : W.height (x i) ≤ h i) :
    Paid W x h (insert i s) (coneAdd (x i) y) := by
  intro f z
  rw [Finset.sum_insert hi,EReal.coe_add,EReal.coe_sub]
  exact ((W.good_localCost f z).coneAdd_le _ _).trans
    (add_le_add (add_le_add_left l _) (p _ _))

end Paid

/-- Earnings at one site. -/
def Earn [Fintype κ] (x : κ → State W.gen A) (y : State W.gen A) (v : V) (c : ℝ) :=
  ∀ ε > (0 : ℝ), ∃ z,
    ((W.sun v).atLab A).J y z + (c - ε) ≤ ∑ i, ((W.sun v).atLab A).J (x i) z

variable [Fintype κ] [WorldLaw W] {W} {x : κ → State W.gen A} {y : State W.gen A}

lemma Paid.less {h : κ → ℝ} (p : Paid W x h univ y)
    (f : Finset V) (c : V → ℝ) (earn : ∀ v ∈ f, Earn W x y v (c v)) :
    W.height y ≤ ↑(∑ i, h i - ∑ v ∈ f, W.wt v * c v : ℝ) := by
  have H (ε : ℝ) (he : 0 < ε) :
      W.height y ≤ ↑(∑ i, h i - ∑ v ∈ f, W.wt v * (c v - ε) : ℝ) := by
    choose! z hz using fun v hv => earn v hv ε he
    have m := p f z
    unfold World.localCost baseCost at m
    rw [sum_sub_distrib,sum_comm (s := univ)] at m
    have l := sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hz v hv) (WorldLaw.wt_nonneg (W := W) v)
    simp only [mul_add,mul_sum,sum_add_distrib] at l
    rw [EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_add] at m
    exact m.trans (EReal.coe_le_coe (by linarith))
  let g ε : EReal := ↑(∑ i, h i - ∑ v ∈ f, W.wt v * (c v - ε) : ℝ)
  have t : Continuous g := by unfold g; rw [EReal.continuous_coe_iff]; fun_prop
  have k : W.height y ≤ g 0 := ge_of_tendsto
    (t.continuousWithinAt (s := Set.Ioi 0))
    (eventually_mem_nhdsWithin.mono fun ε h => H ε h)
  simpa [g] using k

variable (v : V)
local notation "R" => (Solar.atLab (World.sun W v) A)

private lemma J_lwr (u : State W.gen A) (z : State (W.loc v) A)
    {t : ℝ} (ht : 0 < t) :
    (t * dist u 0)^2 - dist (W.sun v (dilate t u)) z ^ 2 ≤ 2 * t * (R).J u z := by
  have h := Tits.pairing_ray_upper ((R).dir u) z ht
  rw [SunMap.dir_ray,pairing, (R).dist_map_dilate_zero _ ht.le] at h
  change _ - dist (R _) z ^ 2 ≤ _
  unfold SunMap.J
  linarith

lemma earn (norm : (∑ i, dist (x i) 0 ^ 2) = dist y 0 ^ 2) {c : ℝ}
    (B : ℝ)
    (hit : ∀ L > max B 0, ∀ T ≥ L, ∃ z,
      dist z 0 ^ 2 ≤ L^2 * dist y 0 ^ 2 - 2 * (L-B) * c ∧
      ∀ i, dist (W.sun v (dilate T (x i))) z ^ 2 ≤
        (T-L)^2 * dist (x i) 0 ^ 2 + (L^2 * dist y 0 ^ 2 - 2 * (L-B) * c)) :
    Earn W x y v c := by
  intro ε hε
  obtain ⟨L,hL⟩ := exists_gt (max (max B 0) (2*B*c/ε))
  obtain ⟨hL,s⟩ := max_lt_iff.mp hL
  have lp := (max_lt_iff.mp hL).2
  let b := L^2 * dist y 0 ^ 2 - 2 * (L-B) * c
  obtain ⟨T,hT⟩ := exists_gt (max L ((L^2 * dist y 0 ^ 2 + ∑ _i : κ, b)/ε))
  obtain ⟨hT,s'⟩ := max_lt_iff.mp hT
  obtain ⟨z,k,h⟩ := hit L hL T hT.le
  refine ⟨z, le_trans (b := L * dist y 0 ^ 2 - ε / 2) ?_ ?_⟩
  · have m := (abs_le.mp ((R).abs_J y z)).2
    apply le_of_mul_le_mul_left _ lp
    linarith only [(div_lt_iff₀ hε).mp s,k,mul_le_mul_of_nonneg_left m lp.le,
      sq_nonneg (L*dist y 0 - dist z 0)]
  · have tp := lp.trans hT
    have l i : (2*T*L - L^2) * dist (x i) 0 ^ 2 - b ≤ 2*T * (R).J (x i) z := by
      unfold b
      linarith only [h i, J_lwr v (x i) z tp]
    have m := sum_le_sum (s := univ) (fun i _ => l i)
    rw [sum_sub_distrib,← mul_sum, norm, ← mul_sum] at m
    apply le_of_mul_le_mul_left _ tp
    linarith only [(div_lt_iff₀ hε).mp s',m]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Assembling short pieces
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period Real Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

namespace Arena

variable [Panel] {D : Arena E} [D.Good] {κ' : Type} [Fintype κ']
    {T : Sheet ι κ'} {x : κ' → State D.gen A} {h : κ' → ℝ}

/-- Individual installations costed by h. -/
structure Cast (s : Scene ι E κ) (z : Watch s.Λ A) (T : Sheet ι κ')
    (x : κ' → State D.gen A) (h : κ' → ℝ) : Prop where
  count : s.S.count = T.count
  plain : T.Plain
  short (i) : Sheet.Short (T.lo i) (T.hi i)
  norm (i) : dist (x i) 0 ^ 2 = D.w * T.len i
  shows (j : Post E) (g : s.Good j.2) (i) : D.Projects (s.change (T.oneAt i)) j z (x i)
  height (i) : D.W.height (x i) ≤ h i

namespace Cast

variable (c : Cast s z T x h)
include c

lemma assemble (bind : D.Binds) :
    ∃ y, D.Ticket s z y ∧ Paid D.W x h Finset.univ y := by
  classical
  have count (u) : (T.part u).count ≤ s.S.count := by
    rw [c.count]; exact T.count_part_le _
  have m (u : Finset κ') : ∃ y, Paid D.W x h u y ∧
      ∀ j : Post E, s.Good j.2 → s.Even z j.2 →
      D.Projects (s.change (T.part u)) j z y := by
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨0,Paid.start _,?_⟩
      intro j g _ t ht
      have k := (D.booth j g).change (T.part ∅)
      obtain ⟨b,hb⟩ := (k.often t).exists
      refine ⟨b,hb,?_⟩
      have n := k.norm ht.le hb
      rw [show (s.change (T.part ∅)).S.total = 0 by simp [Scene.change,T.total_part],
        mul_zero,mul_zero,sq_eq_zero_iff,dist_eq_zero] at n
      unfold Scene.plays
      rw [n, show D.send j t (0 : State D.gen A) = 0 by
        rw [← dist_eq_zero,D.dist_send_zero _ _ ht.le,dist_self,mul_zero]]
      exact heard_zero _ ht.le
    | @insert i u hi ih =>
      obtain ⟨y,p,f⟩ := ih
      exact ⟨_, p.step hi (c.height i), fun j g e =>
        bind s g e (T.count_insert hi) (count _) (c.plain.mono (T.count_part_le _))
          (c.shows j g i) (f j g e)⟩
  obtain ⟨y,p,f⟩ := m Finset.univ
  refine ⟨_,?_,p⟩
  intro j g e t ht
  have k := D.booth j g
  have l := FoldAPI.laws (s.θ j.2) (g.frSplit D.P)
  have q : (T.part Finset.univ).count = s.S.count := by rw [T.part_univ,c.count]
  exact (k.change _).pass (Z := s.S) ht.le ⟨l.ordered q.ge t, l.ordered q.le t⟩ (f j g e t ht)

lemma earns {y : State D.gen A} (n : dist y 0 ^ 2 = D.w * s.S.total)
    (j : Post E) (g : s.Good j.2) :
    Earn D.W x y j (D.w * T.refund j.1 (s.θ j.2)) := by
  rw [Sheet.total_eq c.count] at n
  obtain ⟨B,hB,u⟩ : ∃ B ≥ (0:ℝ), ∀ i,
      Digit.logP j.1.val * exp (T.hi i - Digit.logP j.1.val) ≤ B := by
    obtain ⟨b,h⟩ := (Set.finite_range
      (fun i => Digit.logP j.1.val * exp (T.hi i - Digit.logP j.1.val))).bddAbove
    exact ⟨_,le_max_left 0 b, fun i => le_max_of_le_right (h (Set.mem_range_self i))⟩
  refine earn j (by simp [n,Sheet.total,c.norm,Finset.mul_sum]) B ?_
  intro L hL t ht
  have tp := ((le_max_right ..).trans_lt hL).trans_le ht
  have k := D.booth j g
  obtain ⟨b,hb⟩ := (eventually_all.mpr
    (fun i => (k.change (T.oneAt i)).often t)).exists
  obtain ⟨V,v,r,q⟩ := T.simultaneous (p := j.1) (θ := s.θ j.2) (g.frSplit D.P) c.short hb
    hB u (le_trans (le_max_left ..) hL.le) ht
  have : Digit.PPower j.1.val (s.env b).lab :=
    inferInstanceAs (Digit.PPower j.1.val (Period.Rel (s.Λ.fin j.1.val) b))
  have law := k.player.model.laws (s.env b).lab
  have pos := k.player.model.pos
  obtain ⟨Y,e⟩ := hears_near ((D.meter j).read (s.env b).lab V) (z.view b) t
  rw [n]
  refine ⟨Y,?_,?_⟩
  · have d := pow_le_pow_left₀ dist_nonneg (e _ _ (heard_zero _ tp.le)) 2
    have m := law.dSq (Digit.physical ..).valid_std v.valid
    rw [law.std, dist_comm] at m
    rw [m] at d
    apply d.trans
    exact (mul_le_mul_of_nonneg_left r pos.le).trans_eq (by ring)
  · intro i
    have m := (k.change (T.oneAt i)).through_heard tp.le (hb i) (c.shows j g i t tp)
    rw [dist_comm,c.norm]
    apply (pow_le_pow_left₀ dist_nonneg (e _ _ m) 2).trans
    refine (law.dSq v.valid ((hb i).path_valid tp.le)).trans_le ?_
    exact (mul_le_mul_of_nonneg_left ((q i).trans (add_le_add_right r _)) pos.le).trans_eq (by ring)

lemma audience (bind : D.Binds) (hz : s.Fed z) (ps : Finset Nat.Primes)
    (g : ∀ p ∈ ps, ∀ v : AbovePrime E p, s.Good v) :
    ∃ y, D.Ticket s z y ∧ D.W.height y ≤
      ↑(∑ i, h i - D.w * ∑ p ∈ ps,
        (∑ v : AbovePrime E p, T.refund p (s.θ v)) / Fintype.card (AbovePrime E p) : ℝ) := by
  obtain ⟨y,k,h⟩ := c.assemble bind
  have l := h.less (ps.sigma fun p => Finset.univ)
    (fun j => D.w * T.refund _ (s.θ j.2))
    fun j hj => c.earns (k.norm hz) j (g _ (Finset.mem_sigma.mp hj).1 _)
  refine ⟨_,k,l.trans_eq ?_⟩
  simp only [Finset.sum_sigma,Good.weight,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro _ _
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Cast
end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Stage zero by height saving
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period Real Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

namespace Arena
open Finset MeasureTheory

private lemma plain (h : s.Free ∅) : s.S.Plain := by
  have h := h 0
  rw [Scene.cube_zero] at h
  intro u i
  classical
  unfold Sheet.count
  by_cases k : ∃ a, s.S.color a = i ∧ u ∈ s.S.band a
  · obtain ⟨a,rfl,ha⟩ := k
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [ha]
    · intro b _ ne
      exact ite_eq_right fun e => Set.disjoint_left.mp (h b a (by simp) ne e.1) e.2 ha
  · exact (sum_eq_zero (fun a _ => ite_eq_right (not_exists.mp k a))).trans_le (by simp)

omit [Fintype κ] in
private lemma all_good (e : Scene.Key ι E) :
    ∀ᶠ p in cofinite, ∀ s : Scene ι E κ, s.key = e → ∀ v : AbovePrime E p, s.Good v := by
  by_cases h : ∃ s : Scene ι E κ, s.key = e
  · obtain ⟨s,rfl⟩ := h
    filter_upwards [s.good] with p hp s' e v
    exact (hp v).move (congrArg Prod.fst e.symm) (congrArg Prod.snd e.symm)
  · exact Eventually.of_forall fun _ s hs => (h ⟨s,hs⟩).elim

variable {D : Arena E} [D.Good]

private def tariff (s : Scene ι E κ) (w C b d : ℝ) (i : ι) (a r : ℝ) :=
  C * d * Sheet.edge b r + w * (s.L.avg s.S.mass i * (exp r - exp a))

private lemma offers (k : D.Reels) (e : Scene.Key ι E) :
    ∃ C ≥ 0, ∀ {s : Scene ι E κ}, s.key = e →
      ∀ {A : Lab finiteKit} {z : Watch s.Λ A}, s.Fed z →
      ∀ {d}, s.Size z d →
      ∀ {κ' : Type} [Fintype κ'] (T : Sheet ι κ') (b),
      s.S.count = T.count → T.Plain → (∀ i, Sheet.Short (T.lo i) (T.hi i)) →
      (∀ i, T.hi i ≤ b) →
      ∃ x, Cast (D := D) s z T x
        (fun i => tariff s D.w C b d (T.color i) (T.lo i) (T.hi i)) := by
  have w := Good.pos (D := D)
  obtain ⟨C,g⟩ := k e.1 e.2
  refine ⟨D.w + |C|,by positivity,?_⟩
  rintro s rfl A z hz d ⟨hd,h,r,u⟩ κ' _ T b eq p t hb
  choose x n l q using fun i => g s.Λ rfl z hz.1 h r (T.color i) (T.lo i) (T.hi i)
    (t i).1 (by linarith [(t i).2, one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)])
  refine ⟨x, eq,p,t,?_,fun j f i => q i j ⟨f.unram,f.splits⟩,?_⟩
  · intro i
    rw [n, Sheet.len,max_eq_left (sub_nonneg.mpr (t i).1.le)]
  intro i
  refine (l i).trans (EReal.coe_le_coe ?_)
  have pos : 0 ≤ s.L.avg s.S.mass (T.color i) :=
    div_nonneg (sum_nonneg (fun _ _ => Sheet.mass_nonneg ..)) (by positivity)
  have dn : 0 ≤ d := zero_le_one.trans hd
  have le := mul_le_mul_of_nonneg_left (max_le (add_nonneg dn pos) (u _))
    (mul_nonneg w.le (sub_nonneg.mpr (exp_le_exp.mpr (t i).1.le)))
  have em : exp (T.hi i) ≤ Sheet.edge b (T.hi i) :=
    le_mul_of_one_le_left (exp_pos _).le (by linarith [hb i])
  have ct : C * exp (T.hi i) ≤ |C| *d*Sheet.edge b (T.hi i) :=
    mul_le_mul ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) hd)) em
      (exp_pos _).le (by positivity)
  change _ * max 0 (s.L.avg ..) + _ ≤ _
  unfold tariff
  linarith only [le, ct, mul_le_mul_of_nonneg_left
    ((sub_le_self _ (exp_pos (T.lo i)).le).trans em) (mul_nonneg w.le dn)]

variable [Panel]

private lemma empty_cube {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ {A : Lab finiteKit} {z : Watch s.Λ A} {d b : ℝ}, s.Fed z →
      s.Size z d → s.Before b → ∃ x, D.Ticket s z x ∧ D.W.height x ≤ ↑(C*d*exp b)) :
    D.Crew s ∅ C := by
  have k : D.Seats s := by
    intro A z hz
    obtain ⟨d,hd⟩ := s.size z
    obtain ⟨b,hb⟩ := (Set.finite_range s.S.hi).bddAbove
    obtain ⟨x,p,_⟩ := h hz hd (show s.Before b from fun i => hb (Set.mem_range_self i))
    exact ⟨_,p⟩
  refine ⟨fun r => by simpa, ?_⟩
  intro A z hz b d bf hd
  obtain ⟨x,p,l⟩ := h hz hd bf
  have e : D.row s ∅ z = fun _ => x := by
    funext r
    have : D.row s ∅ z r = D.row s ∅ z 0 := by
      unfold row Scene.cube; rw [roll_empty,roll_empty]
    rw [this,row_zero]
    exact (D.seated k hz).unique hz p
  rw [e, lintegral_const,measure_univ,mul_one]
  have c := zero_le_one.trans hc
  have d := zero_le_one.trans hd.1
  exact (D.price_le (by positivity)).mpr l

public theorem disjoint [Source E] (k : D.Reels) (bind : D.Binds)
    (e : Scene.Key ι E) : D.Stage (∅ : Finset κ) e := by
  obtain ⟨K,kn,r⟩ := Sheet.credits ι κ E (all_good (κ := κ) e)
  obtain ⟨C,cn,h⟩ := offers (κ := κ) k e
  let c := (C + D.w * K) * Fintype.card κ * 6
  refine ⟨max 1 c, le_max_left .., fun s eq f => empty_cube (le_max_left ..) ?_⟩
  intro A z d b hz sz hb
  obtain ⟨κ',_,T,t,g,l⟩ := s.S.subdivide
  have p := plain f
  obtain ⟨o,l⟩ := l b hb
  obtain ⟨ps,a,u⟩ := r.recover s.S s.L kn p hb T t g o
  obtain ⟨x,cast⟩ := h eq hz sz T b t (p.mono t.ge) g o
  obtain ⟨y,v,w⟩ := cast.audience bind hz ps (fun p hp => a p hp s eq)
  refine ⟨_,v,w.trans (EReal.coe_le_coe ?_)⟩
  unfold tariff
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have wn := (Good.pos (D := D)).le
  have dn := zero_le_one.trans sz.1
  apply le_trans (b := (C*d + D.w*K) * ∑ i, Sheet.edge b (T.hi i))
  · unfold Scene.θ
    linarith only [mul_le_mul_of_nonneg_left u wn]
  · calc
      _ ≤ (C*d + D.w*K) * (Fintype.card κ * (6 * exp b)) :=
        mul_le_mul_of_nonneg_left l (by positivity)
      _ ≤ (C*d + D.w*K*d) * (Fintype.card κ * (6 * exp b)) :=
        mul_le_mul_of_nonneg_right
          (add_le_add_right (le_mul_of_one_le_right (by positivity) sz.1) _) (by positivity)
      _ = c*d*exp b := by unfold c; ring
      _ ≤ _ := by gcongr; exact le_max_right ..

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
