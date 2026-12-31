module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Ratio
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Outlet

import OAI.NumberTheory.Langlands.BlochKato.Cal.Wash

/-!
# Running a campaign

Set up a tract for the program at each width; asymptotics
of the prerequisites to solve a dilation batch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter EN Lab Grant

structure Program (d : Drum) (D A : Line) (I : Type) where
  t : ℝ
  price : Price t
  c : Campaign d D A I
  hot (i) : Hot t false (c.band i)
  x : Carton d D
  care : Care (late t) x
  sends : hush.Pays (fun k => sendLow (x k))
  p : Seats d A
  center : Center (late t) p

variable {d : Drum} {D A : Line} {I : Type}

/-- Quiet seats of two kinds; common positive width. -/
lemma Quiet.uniform {σ} {x : Seats d D} {y : Seats d A}
    (hx : Quiet σ x) (hy : Quiet σ y) :
    ∃ w, home.M 0.4031 w ∧ ∀ᶠ k in home.f, 0 < w k ∧
      (d.P k).Fine (x k) (w k) ∧ (d.P k).Fine (y k) (w k) := by
  obtain ⟨u,a,b⟩ := hx.thin
  obtain ⟨v,c,e⟩ := hy.thin
  refine ⟨_,(a.abs.add c.abs).add (.const 1),?_⟩
  filter_upwards [b,e] with k b e
  exact ⟨by positivity,(d.rules k).widen b (by linarith [le_abs_self (u k),abs_nonneg (v k)]),
    (d.rules k).widen e (by linarith [le_abs_self (v k),abs_nonneg (u k)])⟩

namespace Program
variable (g : Program d D A I)

abbrev tract (k : ℕ) : Tract (d.P k) (D k) (A k) I where
  band i := g.c.band i k
  f i := g.c.kick i k
  x := g.x k
  p := g.p k
  n := copies k
  s := scaleOf g.t k

abbrev battery : Seats d (fun k => (g.x k).cells (copies k + 1)) :=
  fun k => (g.x k).bank _

lemma quiet : Quiet (late g.t) g.battery := by
  obtain ⟨u,a,b⟩ := g.care.thin
  refine ⟨⟨_,(copies_m.weaken (by norm_num)).mul a,
    b.mono fun k v => ((g.x k).bank_fine _ (d.rules k).toBasics v _).1⟩,?_⟩
  have t := (show (0.403:ℝ) ≤ 0.4031 by norm_num).trans g.price.thin.le
  refine ((copies_m.weaken t).mn g.care.low).congr (b.mono fun k v => ?_)
  exact ((g.x k).bank_fine _ (d.rules k).toBasics v _).2.symm

lemma light {C : Line} {z : Seats d C} (h : Quiet (late g.t) z) :
    ∀ᶠ k in home.f, LightPad (d.P k) (g.tract k).s (z k) :=
  h.cheap g.price.thin

lemma hear {C : Line} {v : Carton d C} (h : Hear (late g.t) v) :
    hush.Pays (fun k => (g.tract k).receive (d.e k) (d.u k) (v k)) :=
  (h.receives.times 2).add (g.center.error.times 2)

lemma lim {r} (h : 0 < r) : home.M r (fun k => (g.tract k).limit) :=
  ((g.center.size.linear_m (.of_forall fun _ => dist_nonneg) h).pow 2).add (.const 3)

lemma sends_n : home.N 0.402 (fun k => sendLow (g.x k)) :=
  g.sends.n (.of_forall fun _ => cost_nn ..)

variable [Fintype I] [Nonempty I]

structure Play where
  w : ℕ → ℝ
  thin : home.M 0.4031 w
  j : ℕ → ℕ
  y : ∀ k, (g.tract k).Frame
  done : ∀ᶠ k in home.f, (g.tract k).Finish (w k) (schedule g.t k) (j k) (y k)
  even (k) : ((g.tract k).bag (y k)).Even

omit [Nonempty I] in
lemma primed :
    ∃ w, home.M 0.4031 w ∧ ∀ᶠ k in home.f,
      (g.tract k).ReadyBatch (w k) (schedule g.t k) := by
  have a := g.center.quiet.pair g.quiet
  have b := Quiet.pair (Quiet.zero (A := A)) g.quiet
  obtain ⟨w,hw,e⟩ := a.uniform b
  refine ⟨w,hw,?_⟩
  have s : home.N 0.402 (fun k => sendLow (g.x k)^2) := by
    simp only [sq]
    exact g.sends_n.nm g.sends_n.m
  filter_upwards [e,hw.fits_yard (by norm_num) g.price.thin,g.center.fixed,
      eventually_all.mpr g.hot,a.low.fits_yard (-2000),b.low.fits_yard (-2000),
      rounds_pos,g.price.large,g.price.fits s] with
    k ⟨p,c,r⟩ l f hot ca rb n large fees
  exact ⟨⟨d.rules k,hot,p,l,f,c,ca,r,rb⟩,n,whack_pos k,disc_step g.t k,burst_step k,
    fun j hj => ⟨large j hj,disc_half ..,fees j hj⟩⟩

lemma solve : Nonempty g.Play := by
  obtain ⟨w,hw,e⟩ := g.primed
  have p (k) : ∃ j y, ((g.tract k).bag y).Even ∧
      ((g.tract k).ReadyBatch (w k) (schedule g.t k) →
        (g.tract k).Finish (w k) (schedule g.t k) j y) := by
    by_cases h : (g.tract k).ReadyBatch (w k) (schedule g.t k)
    · obtain ⟨j,y,q⟩ := h.finish
      exact ⟨j,y,q.even,fun _ => q⟩
    · exact ⟨0,0,push_zero ..,fun r => (h r).elim⟩
  choose j y q using p
  exact ⟨w,hw,j,y,e.mono (fun k => (q k).2),fun k => (q k).1⟩

namespace Play

variable {g} (s : g.Play)

abbrev δ (k) := disc g.t k (s.j k)
abbrev u (k) := burst k (s.j k)
abbrev bag : Carton d A := fun k => (g.tract k).bag (s.y k)

lemma result : ∀ᶠ k in home.f,
    (g.tract k).Result (s.w k) (s.u k) (s.δ k) (s.y k) :=
  s.done.mono fun _ h => h.toResult

lemma le : ∀ᶠ k in home.f, s.j k ≤ rounds k :=
  s.done.mono fun _ h => h.le

lemma inverse : home.M g.t (fun k => (s.δ k)⁻¹) := disc_inv s.le g.price

lemma wheel (m : ∀ k, Burst (s.u k)) : Wheel (fun k => (m k).val) :=
  burst_wheel s.le m

lemma thin_y : Thin (nodes s.bag) :=
  ⟨_,s.thin,s.result.mono fun _ h => h.fine⟩

lemma care {a} (h : a < late g.t) : Care a s.bag := by
  refine ⟨s.thin_y,?_⟩
  let b := max a 0.402
  have b₁ : 0 < b := (by norm_num : (0:ℝ) < 0.402).trans_le (le_max_right ..)
  have b₂ : b < late g.t := max_lt h g.price.late
  exact (((Run.N.yardstick b₁ b₂ (-10)).nm (g.lim b₁)).weaken (le_max_left ..)).lower
    (s.result.mono fun k r => ⟨(d.rules k).nonneg r.fine,r.fee⟩)

private lemma distance {x z : ℝ} (p : 0 ≤ z) (h : x ^ 2 ≤ 4 * (z ^ 2 + 3)) :
    x ≤ 2 * (z + 2) :=
  le_of_sq_le_sq (by linarith only [p,h]) (by positivity)

lemma dist_rival :
    (linear home).Pays (fun k => dist (s.y k) (g.tract k).rival) :=
  ((g.center.size.add (linear_const 2)).times 2).pay
    (s.result.mono fun _ h => distance dist_nonneg h.dist_sq)

lemma short : Shortage s.bag := ⟨g.battery,s.dist_rival⟩

lemma stretch : Stretches s.bag := by
  intro f p
  refine stretch_rate g.center.size ((s.done.and p).mono fun k ⟨r,n,l,e⟩ =>
    ⟨dist_nonneg,r.turn e ?_⟩)
  change n ≤ whack k
  exact_mod_cast (l.trans (Nat.le_ceil _))

lemma toll {a} (h : 0 < a) (l : a < g.t) :
    home.N a (fun k => (g.tract k).toll (s.u k) (s.y k)) :=
  ((Run.M.const 8).mn ((g.lim h).mn (disc_n h l s.j))).lower
    (s.result.mono fun _ r => ⟨Tract.toll_nn ..,r.toll⟩)

lemma swap : home.N 0.402 (fun k => (g.tract k).swap (s.y k) (s.δ k)) := by
  have p : home.M 0.402 (fun k => (g.tract k).pulse (s.y k)) :=
    ((Run.M.const _).mul g.sends_n.m).add ((Run.M.const _).mul (s.dist_rival.linear_m
      (.of_forall fun _ => dist_nonneg) (by norm_num)))
  simp only [Tract.swap,div_eq_mul_inv]
  exact ((p.mn copies_inv).nm (s.inverse.weaken g.price.le)).add
    (Run.N.yardstick (by norm_num) g.price.late _)

lemma receive {a} (l : a < g.t) (i) :
    Sounds (cheap a) g.x s.bag (g.c.band i) (g.c.kick i) := by
  let b := max a 0.401
  have b₁ : 0 < b := (by norm_num : (0:ℝ) < 0.401).trans_le (le_max_right ..)
  have b₂ : b < g.t := max_lt l g.price.1
  let r := fun k => 2 * (g.tract k).swap (s.y k) (s.δ k)
  have hr : home.N b (fun k => (r k)^2) := by
    have p : home.N b r := (Run.M.const _).mn (s.swap.weaken (b₂.le.trans g.price.le))
    simp only [sq]
    exact p.nm p.m
  refine pays_small (.weaken (.of_sq ?_) (le_max_left a 0.401))
  refine (((Run.M.const 16).mn ((Run.M.const (Fintype.card I)).mn (s.toll b₁ b₂))).add
    ((Run.M.const 2).mn hr)).lower ((s.result.and (g.light g.care)).mono fun k ⟨h,p⟩ =>
      ⟨sq_nonneg _,(g.tract k).hiss_sq (burst_pos ..) _ (h.swap p) i⟩)

lemma high : hush.Pays (fun k => getHigh ((s.bag k).embed (d.e k)) (d.u k)) :=
  (((g.hear g.center.hear).add (g.price.floor (-1))).add (g.center.error.times 2)).pay
    ((s.result.and (g.light g.center.quiet)).mono fun k ⟨h,p⟩ => h.high (d.e k) (d.u k) p)

variable {r : ℝ}

lemma divide (h : g.t ≤ r) {x} (p : (cheap r).Pays x) :
    (cheap r).Pays (fun k => x k / s.δ k) :=
  let ⟨_,p,e⟩ := p
  (pays_small (p.nm (s.inverse.weaken h))).pay (e.mono fun k e => by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right e (disc_pos ..).le)

lemma due (h : g.t ≤ r) (l : r ≤ 0.402)
    {C : Line} {v : Carton d C} (p : Hear (late g.t) v) {x} (c : (cheap r).Pays x) :
    (cheap r).Pays (fun k => (g.tract k).due (v k) (d.e k) (d.u k) (s.y k) (s.δ k) (x k)) :=
  let e : hush ≤ cheap r := small_le l
  ((e (g.hear p)).add (s.divide h (c.add (e
    (((pays_small s.swap).add (g.price.floor _)).times 2))))).add (e (g.price.floor _))

lemma budget (f : ∀ k, I → Burst (s.u k) → ℝ)
    (h : ∀ i (m : ∀ k, Burst (s.u k)), (cheap r).Pays (fun k => f k i (m k))) :
    ∃ M, (cheap r).Pays M ∧ ∀ᶠ k in home.f, ∀ i j, f k i j ≤ M k := by
  have a (i : I) := (Funded.finite (r := fun k => f k i) (h i)).nonneg
  choose x p nn e using a
  exact ⟨_,Pays.all p, (eventually_all.mpr e).mono fun k e i j =>
    (e i j trivial).trans (Finset.single_le_sum (f := fun i => x i k)
      (fun _ _ => nn _ _) (Finset.mem_univ _))⟩

lemma emit (a : g.t ≤ r) (b : r ≤ 0.402) :
    Emits g.t g.c g.x s.bag r := by
  intro C v h f q
  obtain ⟨M,c,e⟩ := s.budget (r := r) (fun k i m => (g.tract k).sundry (v k) (f k) i m.val)
    fun i m => q i _ (s.wheel m)
  refine (s.due a b h c).pay ?_
  filter_upwards [s.result,g.light g.care,g.light (g.care.pair (h.care.pair h.care)),e]
    with k r p l e
  exact r.out (v := v k) (z := v k) (d.e k) (d.u k) p l e

lemma send : hush.Pays (fun k => sendLow (s.bag k)) := by
  change Sings hush s.bag (silent d A) (fun _ => .id _)
  refine s.emit g.price.le le_rfl hears_zero fun _ _ _ =>
    (g.sends.times 2).pay (.of_forall fun _ => hiss_bound _ _ _ _ _ (fun _ _ => give_zero ..))

lemma cross : Crosses g.t g.c g.x s.bag := by
  intro T R v z h q a hot w b f c
  have l := g.care.pair (h.care.pair q)
  have e (i : I) : Studio (cheap g.t) (w i) (scaleOf g.t) (four g.x v z (nodes s.bag)) :=
    (s.thin_y.pair l.thin).studio g.price.thin (b i).1
      (small_le g.price.le (g.price.floor _))
  obtain ⟨M,p,r⟩ := s.budget (r := g.t)
    (fun k i m => (g.tract k).duty (v k) (z k) (s.y k) (f k) i (w i k) m.val)
    fun i m => c i _ (s.wheel m) (nodes s.bag) (e i)
  refine (s.due le_rfl g.price.le h p).pay ?_
  filter_upwards [s.result,g.light g.care,g.light l,hot,
    eventually_all.mpr (fun i => (b i).1.and (b i).2),r] with k r p l t b m
  exact r.out_cross (v := v k) (z := z k) (d.e k) (d.u k) p l t (fun i => w i k) b m

lemma issues : Issues g.t g.c g.x s.bag where
  lease := ⟨fun _ => s.care,s.high,s.send,s.short,s.even⟩
  stretch := s.stretch
  receive := s.receive
  emit := s.emit le_rfl g.price.le
  cross := s.cross

end Play
end Program

theorem campaigns : Campaigns where
  produce := by
    intro d D A I _ _ t price c hot x r driver later p center
    let g : Program d D A I := ⟨t,price,c,hot,x,driver.care _ later,driver.sends,p,center⟩
    obtain ⟨s⟩ := g.solve
    exact ⟨_,s.issues⟩


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
