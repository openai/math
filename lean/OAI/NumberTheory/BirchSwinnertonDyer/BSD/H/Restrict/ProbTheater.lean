module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Tally
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace

/-!
# Search from playlists

Aggregate lower ledgers, using seed-averaged credits and the price
lower bound along tag fibers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Prob Geo P2 SharedCat Real Set
open scoped BigOperators

attribute [local instance_reducible] Stage.race

set_option maxHeartbeats 30000

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : Round ι} {s : Stage r}

variable {X Y : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

namespace Geo.Issue

variable (u : Issue s.race X)

private def pool (G : Score X → Score Y) (e : u.Seed) (t : u.Tag) :=
  (G (u.sample e t.2.2 t.1 t.2.1)).scale (√r.W)⁻¹

private structure Open (G : Score X → Score Y) (P : ℝ → Y) : Prop where
  hr : r.Ok
  hs : r.slack ≤ 1/2
  hX : size (⊤:X) = r.W
  broad : Broad G
  active : u.Active
  proxy : ∀ e t, s.Proxy P (pool u G e t)

end Geo.Issue

namespace Geo.Issue

variable {u : Issue s.race X} {G : Score X → Score Y} {P : ℝ → Y}

/-- Both tests majorized by a common patch, itself a normalized [0,1] test
rescaled into [a,b]. -/
private structure Template (a b B : ℝ) (z top : Score X) : Prop where
  le : a ≤ b
  pos : 0 < B
  span : b-a ≤ B
  low : -B ≤ a
  high : b ≤ B
  zb : z.Bounded
  eq : top = (z.scale (b-a)).shift a
  lower : Score.const a ≤ top
  upper : top ≤ Score.const b

variable {a t b B : ℝ} {z top f g : Score X}

omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private lemma Template.bd (H : Template a b B z top) : top.Bounded :=
  ⟨_,_,H.lower,H.upper⟩

private lemma Template.box (H : Template a b B z top) (h : u.Active)
    {n : ℕ} [NeZero n] (q : Queue u n) (e) :
    q.Q e top ∈ Icc a b := by
  constructor
  · rw [← q.Q_const e h a]
    exact q.Q_mono e h (.const _) H.bd H.lower
  · rw [← q.Q_const e h b]
    exact q.Q_mono e h H.bd (.const _) H.upper

/-- Predictor bound. -/
private lemma bias (h : u.Open G P) (H : Template a b B z top)
    (hf : f.Bounded) (hf' : f ≤ top)
    {n : ℕ} [NeZero n] (q : Queue u n) (e) :
    s.T * (u.slope * q.Q e f) + (r.N+1)*B ≤ (q.Q e top + 2*r.slack*B) * s.Λ := by
  obtain ⟨_,_,hu⟩ := h.active
  calc
    _ ≤ s.T * (u.slope * q.Q e top) + (r.ε * s.Λ)*B := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (q.Q_mono e h.active hf H.bd hf') hu.slope_pos.le) (h.hr.T_pos s).le)
        (mul_le_mul_of_nonneg_right (h.hr.predict_margin s) H.pos.le)
    _ ≤ _ := by
      have hz : (s.T * u.slope - s.Λ) * q.Q e top ≤ r.slack * s.Λ * B := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        obtain ⟨hl,hb⟩ := H.box h.active q e
        exact mul_le_mul hu.slope_rate (abs_le.mpr ⟨H.low.trans hl,hb.trans H.high⟩)
          (abs_nonneg _) (mul_nonneg r.slack_pos.le (h.hr.Λ_pos s).le)
      linarith only [hz,mul_le_mul_of_nonneg_right r.eps_slack
        (mul_nonneg (h.hr.Λ_pos s).le H.pos.le)]

variable {k : ℕ} {L : Type} [Fintype L] {p : Playlist u (2^k) L}

private lemma single
    (h : u.Open G P) (H : Template a b B z top)
    (hat : a ≤ t) (htb : t ≤ b)
    (hf : Score.const a ≤ f ∧ f ≤ top)
    (hg : Score.const a ≤ g ∧ g ≤ top)
    (play : p.Playable) (e : u.Seed) {y} (hy : |y| ≤ log r.L) :
    (∑ l, p.price l * max 0 (b - ((p.queue l).Q e top + 2*r.slack*B))) ≤
      (s.deficit P (G f) (G g) a t b y + (b-a)*r.ε) * s.advance := by
  obtain ⟨K,_,d,can⟩ := Studio.exists_can h.broad h.hX k
    (fun l => (p.queue l).cuts e)
    (fun l => (p.queue l).chain e h.active)
  obtain ⟨scene,fork,meas,vis,succ⟩ := play e K d.toDeck
  choose back heard using fun l => can l _ ((p.queue l).good e h.active).1
  let D : Show Y K L := {
    port := d.port, mic := d.mic
    feet := fun l => (p.queue l).feet e d.toDeck
    read := fun l => (p.queue l).key e d.toDeck
    scene := scene
    back := back
    fork := fork
    meas := meas
    visible := vis
    audible := fun l => (p.queue l).key_dep e d.toDeck h.active
    sync := fun l => (heard l).sync
    std := fun l => (p.queue l).key_std e h.active (heard l)
    ae_exact := fun l => (p.queue l).key_exact e h.active h.hr.W_pos h.hX (heard l)
  }
  have pool : D.Pool s P (pool u G e) :=
    ⟨fun l => ⟨(p.queue l).tag,(heard l).query.symm⟩,h.active.tag_bound h.hr h.hs,h.proxy e⟩
  let pred l := (p.queue l).Q e top + 2*r.slack*B
  have ha l : a ≤ pred l := (H.box h.active (p.queue l) e).1.trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) r.slack_pos.le) H.pos.le))
  have fore (v : Score X) (hv : Score.const a ≤ v ∧ v ≤ top) :
      D.Forecast s (G v) pred := by
    have hb : v.Bounded := ⟨_,_,hv.1,hv.2.trans H.upper⟩
    choose x hx using fun l => can l v hb
    refine ⟨x,B,H.pos,⟨fun l => (hx l).sync, fun l => (hx l).query⟩,fun l => ?_,fun l => ?_⟩
    · rw [show D.port = d.port from rfl,(hx l).variance,div_le_iff₀ h.hr.W_pos,mul_comm,← h.hX]
      exact square_bound ((Score.const_mono H.low).trans hv.1)
        ((hv.2.trans H.upper).trans (Score.const_mono H.high))
    · rw [show D.port = d.port from rfl, show D.read l = (p.queue l).key e d.toDeck from rfl,
        (p.queue l).key_query e h.active (hx l)]
      exact bias h H hb hv.2 (p.queue l) e
  rw [← mul_le_mul_iff_right₀ (exp_pos (-y)), mul_left_comm _ (_+_), Finset.mul_sum]
  refine le_trans ?_ (Show.ledger h.hr hy pool (fore _ hf) (fore _ hg) hat htb ha)
  refine Finset.sum_le_sum (fun l _ => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (succ l _ ((p.queue l).portrait e h.active (heard l)) hy) (le_max_left ..)

variable {credit : r.Bin → (WithBot ι → r.Bin) → ℝ}

omit [LinearOrder ι] [Fintype ι] in
private lemma discount {x : ℝ} (h0 : 0 ≤ B) (hx : x ≤ B)
    (hr : r.slack ≤ 1/2) :
    x - (2*r.D+3)*r.slack*B ≤
      (1-r.slack)^(2*r.D+1) * max 0 (x - 2*r.slack*B) := by
  let fee := max 0 (x - 2*r.slack*B)
  have f0 : 0 ≤ fee := le_max_left ..
  have f1 : fee ≤ B := max_le h0 (by nlinarith only [h0,hx,r.slack_pos])
  have d : 1 - (2*(r.D:ℝ)+1)*r.slack ≤ (1-r.slack)^(2*r.D+1) := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith only [hr] : -2 ≤ -r.slack)
      (2*r.D+1)
  calc
    _ = (x - 2*r.slack*B) - (2*r.D+1)*r.slack*B := by ring
    _ ≤ fee - (2*r.D+1)*r.slack*fee :=
      sub_le_sub (le_max_right ..) (mul_le_mul_of_nonneg_left f1 (by
        have := r.slack_pos; positivity))
    _ ≤ _ := by rw [← one_sub_mul]; exact mul_le_mul_of_nonneg_right d f0

private lemma stage_gain
    (h : u.Open G P) (H : Template a b B z top)
    (hat : a ≤ t) (htb : t ≤ b)
    (hf : Score.const a ≤ f ∧ f ≤ top)
    (hg : Score.const a ≤ g ∧ g ≤ top)
    (full : u.Full (2^k)) (hc : u.Credit z credit) {y} (hy : |y| ≤ log r.L) :
    (b-a)*(1 - (𝔼 j, 𝔼 w, credit j w)) - (2*r.D+4)*r.slack*B ≤
      s.deficit P (G f) (G g) a t b y := by
  obtain ⟨M,_,p,play,rich⟩ := full
  obtain ⟨w,e,nn,sum,cost,_,avg⟩ := rich.balance h.active h.hr h.hs hc
  let err := (2*r.D+3)*r.slack*B
  have paid :
      ∑ l, ((b-a-err) * w l - (b-a)*(w l * (p.queue l).Q e z)) ≤
        s.deficit P (G f) (G g) a t b y + (b-a)*r.ε := by
    rw [← mul_le_mul_iff_left₀ (h.hr.advance_pos s),Finset.sum_mul]
    refine le_trans ?_ (single h H hat htb hf hg play e hy)
    refine Finset.sum_le_sum fun l _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost l) (le_max_left ..))
    have low : b - (p.queue l).Q e top ≤ B :=
      (sub_le_sub_left (H.box h.active _ _).1 b).trans H.span
    rw [sub_add_eq_sub_sub, mul_right_comm _ (w l), mul_right_comm _ s.advance,
      mul_right_comm _ s.advance (w l)]
    -- Pull out the leaf weight.
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (discount H.pos.le low h.hs) (nn l)) (h.hr.advance_pos s).le)
    rw [H.eq,(p.queue l).Q_shift _ h.active (H.zb.scale _),
      (p.queue l).Q_scale _ h.active _ (sub_nonneg.mpr H.le)]
    exact le_of_eq (by unfold err; ring)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,sum, ← Finset.mul_sum] at paid
  unfold err at paid
  have fee := mul_le_mul H.span r.eps_slack r.ε_pos.le H.pos.le
  linarith only [paid,fee,mul_le_mul_of_nonneg_left avg (sub_nonneg.mpr H.le)]

omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private lemma template (hab : a ≤ b) (ha : Score.const a ≤ top) (hb : top ≤ Score.const b) :
    ∃ z : Score X, 0 ≤ z ∧ z ≤ Score.const 1 ∧ Template a b (1+|a|+|b|) z top := by
  suffices ∃ z : Score X, 0 ≤ z ∧ z ≤ Score.const 1 ∧ top = (z.scale (b-a)).shift a by
    obtain ⟨z,l,h,e⟩ := this
    refine ⟨_,l,h,hab,by positivity,?_,?_,?_,⟨0,1,l,h⟩,e,ha,hb⟩ <;>
      linarith only [abs_nonneg a,abs_nonneg b,neg_le_abs a,le_abs_self b]
  rcases hab.eq_or_lt with rfl | hh
  · exact ⟨0,le_rfl,Score.const_mono zero_le_one,by simp [le_antisymm hb ha]⟩
  · have p := sub_pos.mpr hh
    have pi := inv_pos.mpr p
    refine ⟨(top.shift (-a)).scale (b-a)⁻¹, ?_, ?_, ?_⟩
    · have := Score.scale_mono (b-a)⁻¹ (Score.shift_mono ha (le_refl (-a)))
      simpa [Score.zero_eq,Score.scale_const pi.le] using this
    · have := Score.scale_mono (b-a)⁻¹ (Score.shift_mono hb (le_refl (-a)))
      rwa [Score.shift_const,Score.scale_const pi.le, ← sub_eq_add_neg, inv_mul_cancel₀ p.ne'] at this
    · ext x
      rw [Score.level_shift,Score.level_scale _ p,Score.level_scale _ pi,
        Score.level_shift,div_inv_eq_mul,div_mul_cancel₀ _ p.ne']
      simp

omit [LinearOrder ι] [Fintype ι] in
private lemma budget (r : Round ι) : (2*r.D+5)*r.slack ≤ r.searchErr :=
  mul_le_mul_of_nonneg_right
    (by linarith only [show (0:ℝ) ≤ r.D by positivity]) r.slack_pos.le

private lemma stage_rank (h : u.Open G P) (full : u.Full (2^k)) {y} (hy : |y| ≤ log r.L) :
    1 - r.searchErr ≤ size (P y) / (exp (-y)*s.advance) := by
  have H : Template 0 1 1 (0:Score X) 0 :=
    ⟨zero_le_one, zero_lt_one,by norm_num,by norm_num,le_rfl,.zero,by simp,le_rfl,
      Score.const_mono zero_le_one⟩
  have credit : u.Credit 0 (fun _ _ => 0) := by
    refine ⟨fun _ _ => le_rfl,fun _ _ => zero_le_one,fun x c => ?_⟩
    obtain ⟨_,_,hu⟩ := h.active
    refine Finset.expect_le Finset.univ_nonempty fun e _ => le_of_eq ?_
    simpa using (hu.script e x).q_scale c (u := 0) le_rfl
  have z : Score.const 0 ≤ (0:Score X) ∧ (0:Score X) ≤ 0 := ⟨le_rfl,le_rfl⟩
  have gain := stage_gain h H le_rfl zero_le_one z z full credit hy
  simp only [Fintype.expect_const, sub_zero,mul_one] at gain
  refine le_trans ?_ (gain.trans (s.deficit_unit_le h.hr _ _ _))
  linarith only [budget r,r.slack_pos]

end Geo.Issue

namespace Round

theorem search_of_playlist
    (hr : r.Ok) (hs : r.slack ≤ 1/2) (hX : size (⊤:X) = r.W)
    {G : Score X → Score Y} {P : Stage r → ℝ → Y}
    (hG : Broad G) (hc : r.Certificate (r.Permit G P))
    (produce : ∀ (s : Stage r) (u : Issue s.race X), u.Active → ∃ k : ℕ, u.Full (2^k)) :
    r.Search G P := by
  obtain ⟨δ,pos,fee⟩ := proxy_exists hr hX hG P
  have hopen {s} {u : Issue (Stage.race (r := r) s) X}
      (hu : u.OK (r.Permit G P s) δ r.slack) : u.Open G (P s) :=
    ⟨hr,hs,hX,hG,⟨_,_,hu⟩,fun e tag => fee _ _ (hu.sample e _ _ _)⟩
  constructor
  · intro s y hy
    obtain ⟨u,_,hu,_⟩ := hc δ pos 0 le_rfl (Score.const_mono zero_le_one)
    obtain ⟨k,full⟩ := produce s _ (hopen (hu s)).active
    exact Issue.stage_rank (hopen (hu s)) full hy
  intro f g a t b hat htb hf hg
  let top := f ⊔ g
  obtain ⟨z,zl,zu,H⟩ := Issue.template (top := top) (hat.trans htb)
    (hf.1.trans le_sup_left) (sup_le hf.2 hg.2)
  obtain ⟨u,cred,hu,hcred,bal⟩ := hc δ pos z zl zu
  have eq : b - top.trace / r.W = (b-a)*(1-z.trace/r.W) := by
    rw [H.eq,Score.trace_shift (H.zb.scale _).l1,Score.trace_scale _ (sub_nonneg.mpr H.le),
      hX,add_div,mul_div_cancel_right₀ _ hr.W_pos.ne']
    ring
  rw [hX] at bal
  let fee' s := max ((𝔼 j, 𝔼 w, cred s j w) - z.trace/r.W) 0
  let cut := (2*r.D+4)*r.slack
  refine ⟨fun s => cut + fee' s, fun s => add_nonneg ?_ (le_max_right _ _), ?_, ?_⟩
  · have := r.slack_pos
    unfold cut
    positivity
  · rw [Finset.expect_add_distrib,Fintype.expect_const]
    change (𝔼 s, fee' s) ≤ r.slack at bal
    unfold cut
    linarith only [bal, Issue.budget r]
  intro s y hy
  obtain ⟨k,full⟩ := produce s _ (hopen (hu s)).active
  refine le_trans ?_ (Issue.stage_gain (hopen (hu s)) H hat htb
    ⟨hf.1,le_sup_left⟩ ⟨hg.1,le_sup_right⟩ full (hcred s) hy)
  rw [eq]
  have low : (b-a)*((𝔼 j, 𝔼 w, cred s j w) - z.trace/r.W) ≤
      (1 + |a| + |b|)*fee' s :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr H.le)).trans
      (mul_le_mul_of_nonneg_right H.span (le_max_right _ _))
  dsimp only [cut]
  linarith! only [low]

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
