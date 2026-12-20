module

public import OAI.NumberTheory.BSD.C04.G.A.Cases
public import OAI.NumberTheory.BSD.C04.G.A.Pool
public import OAI.NumberTheory.BSD.C04.Canon.Pair
public import OAI.NumberTheory.BSD.C04.G.I.Estimates
public import OAI.NumberTheory.BSD.C04.G.A.Parameters
public import OAI.NumberTheory.BSD.C04.G.A.Levels
public import OAI.NumberTheory.BSD.C04.G.B.Order
import OAI.NumberTheory.HeckeWeil.AR.GapSum

/-!
Transport comparison lists through the isometric lift.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

section
open HeckeWeil.AR ShaFiniteness C02

variable {K : NF} {A B : CA K} {M r e : ℝ}
  {f : F A.L} {p : F A.L → Prop}

lemma pool_comparisons (d : K.Pl → ℝ)
    {ok : K.Pl → Prop}
    (pool : Pool (fun v => K.wt v * d v) (M*r) ok)
    (h : ∀ v, ok v → 0 ≤ d v ∧ ∃ g, p g ∧
      dist (A.R v (dil (d v) f)) (A.R v (dil (d v) g)) ≤ d v * e) :
    Comparisons K.wt A.R M r e f p := by
  obtain ⟨s,hs,total⟩ := pool
  exact ⟨s,d,total,fun v hv => h v (hs v hv)⟩

lemma Comparisons.carry (P : Pair A B)
    {l : ℝ} (hl : 1 ≤ l) (he : 0 ≤ e)
    (cmps : Comparisons K.wt A.R M r e f p)
    {H : F A.L → F B.L}
    (eqH : ∀ f, H f = dil l⁻¹ (P.G f))
    {q : F B.L → Prop}
    (hq : ∀ g, p g → q (H g)) :
    Comparisons K.wt B.R (M*l) r e (H f) q := by
  have lp : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨s,d,total,h⟩ := cmps
  refine ⟨s,fun v => d v * l, ?_,fun v hv => ?_⟩
  · simp only [← mul_assoc, ← Finset.sum_mul]
    rw [mul_right_comm M]
    exact mul_le_mul_of_nonneg_right total lp.le
  · obtain ⟨hd,g,hg,close⟩ := h v hv
    have eq (x) : dil (d v * l) (H x) = P.G (dil (d v) x) := by
      rw [eqH, dil_dil (mul_nonneg hd lp.le) (by positivity),
        mul_inv_cancel_right₀ lp.ne', P.isoGauss.map_dil]
    refine ⟨mul_nonneg hd lp.le, H g,hq g hg,?_⟩
    rw [eq, eq, P.dist_R]
    exact close.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd hl) he)

end

/-!
# Finite move requirements
-/
open RankCircuits RankCircuits.EC C02 ShaFiniteness HeckeWeil.AR Real Filter
open scoped Round

variable {E : Geo} {b : GRW} {C : ℝ} (g : Game E b C) (j : g.r.J)

/-- Cost bounded at all levels. -/
def Cheap (M : ℝ) (f : F g.A.L) : Prop :=
  ∀ t : ℝ, g.B.ht (cut (g.H j f) t) ≤ ↑(M * g.r.lam j * tiny g.r : ℝ)

/-- Comparing `f` to flags `p`: first ambient, step budget M. -/
def Cmps (M rate : ℝ) (f : F g.A.L) (p : F g.A.L → Prop) : Prop :=
  Comparisons g.K.wt g.A.R M rate (tiny g.r) f p

/-- Nearby small trial. -/
def Nearby (l : Family b) (c : F g.A.L) : Prop :=
  ∃ t ∈ l.trials g.r, ∃ lo, c = g.small j lo t.P ∧
    |lo - t.lo j| ≤ g.r.ell j * (g.r.eps^6 / (g.r.T:ℝ)^2)

/-- Predicted terminal capture. -/
def Full (l : Family b) (c : F g.A.L) : Prop :=
  InCap 0 1 c ∧ ∀ t ∈ l.trials g.r,
    (1-auxErr g.r) * g.r.m j ≤ pair (g.old j t) c

/-- Test comparisons, or an unchanged test on an ignored axis. -/
def Test (M w : ℝ) (f f' : F g.A.L) : Prop :=
  (w = 0 ∧ f' = f) ∨
  (g.r.k:ℝ)⁻¹ ≤ w ∧ Split f' ∧ InCap 0 1 f' ∧
    Cmps g M (pay g.r / w) f (fun c => InCap 0 1 c ∧ f' ≤ c)

/-- Auxiliary comparisons. -/
def Aux (M : ℝ) (l : Family b) : Prop :=
  ∃ a : F g.A.L,
    Cheap g j M a ∧ InCap 0 1 a ∧
    (∀ t ∈ l.trials g.r, pair (g.old j t) a ≤ 0) ∧
    Cmps g M (1-auxErr g.r) a (Full g j l)

/-- A successful replacement. -/
structure Hit (i : Fin b.D) (M w : ℝ)
    (l l' : Family b) (f f' : F g.A.L) : Prop where
  pos : 0 < M
  before : g.Good i l
  after_ : g.Good (i.val+1) l'
  cheap : Cheap g j M f
  cheap_old : ∀ t ∈ l.trials g.r, Cheap g j M (g.old j t)
  premium : ∀ t ∈ l'.trials g.r, g.A.h (g.old j t) ≤
    ↑(g.r.m j * M * (1 + (g.r.N:ℝ)^(-0.01:ℝ)) : ℝ)
  trials : ∀ t ∈ l.trials g.r,
    Cmps g M (pay g.r * g.r.v j i) (g.old j t) (Nearby g j l')
  test : Test g M w f f'
  aux : Aux g j M l'

def layer (d : ℕ) (l : Family b) (f : F g.A.L) : Layer g.B.L where
  J := g.join j l
  test := cut (g.H j f)
  a := g.r.a j d

section
variable [EstimatesGap]

lemma cheap_eventually {T : Type*} {u : Filter T} {M : T → ℝ}
    (hm : Tendsto M u atTop)
    {f : F g.A.L} (hf : g.A.h f ≠ ⊤) :
    ∀ᶠ t in u, Cheap g j (M t) f := by
  obtain ⟨d,hd⟩ := (g.est j).bounded_cost hf
  have h : Tendsto (fun t => M t * g.r.lam j * tiny g.r) u atTop :=
    (hm.atTop_mul_const (by money)).atTop_mul_const (by money)
  filter_upwards [h.eventually (eventually_ge_atTop d)] with t ht a
  exact (hd a).trans (WithTop.coe_le_coe.mpr ht)

lemma cheap_old_eventually {T : Type*} {u : Filter T} {M : T → ℝ}
    (hm : Tendsto M u atTop)
    {l : Family b} (hl : g.Valid l) :
    ∀ᶠ t in u, ∀ a ∈ l.trials g.r, Cheap g j (M t) (g.old j a) :=
  (eventually_all_finset _).mpr fun _ ha =>
    cheap_eventually g j hm ((g.est j).old_finite (hl.trial ha))

end

lemma rate1 : rate (F g.B.L) = 1 := by rw [ShaFiniteness.rate_F, g.lift.rank_right]

def purse {M : ℝ} (hM : 0 < M) : Wallet g.B.L :=
  wallet g.B.arith (mul_pos hM (g.r.lam_pos j))

lemma Cmps.lift {M w : ℝ} {f : F g.A.L} {p}
    (cm : Cmps g M w f p) :
    Comparisons g.K.wt g.B.R (M * g.r.lam j) w (tiny g.r) (g.H j f)
      (fun c => ∃ h, p h ∧ c = g.H j h) :=
  Comparisons.carry g.lift (by money) (by money) cm (fun _ => rfl)
    (fun h ph => ⟨h,ph,rfl⟩)

lemma tiny_eq : tiny g.r = g.r.q / g.r.U^1000 := by money

variable [EstimatesGap]

lemma q_le {l d} (hl : g.Good d l) : g.r.q ≤ g.r.a j d := by
  have := (g.est j).trials_le hl
  rw [hl.card_trials] at this
  money

lemma layer_good {l d} (hl : g.Good d l) (f) :
    (layer g j d l f).Good where
  pos := g.r.q_pos.trans_le (q_le g j hl)
  antiJ := g.join_anti j l
  antiTest := antitone_cut _

variable {g j} {l l' : Family b} {f f' : F g.A.L}
  {d : ℕ} {M w z : ℝ}

lemma Full.gap (full : Full g j l f)
    (hl : g.Valid l) (hz : exp |z| ≤ g.r.k)
    {u : ℝ} (hu : u ≤ 1-trim g.r)
    {t} (ht : t ∈ l.trials g.r) :
    gap (g.high j t z) (cut (g.H j f) u) ≤ tiny g.r := by
  rw [tiny_eq]
  apply (g.est j).lower (hl.trial ht) hz full.1
  apply le_trans _ ((le_div_iff₀ (g.r.m_pos j)).mpr (full.2 t ht))
  have e : auxErr g.r + ((g.r.N:ℝ)^2)⁻¹ ≤ trim g.r := by money
  linarith

lemma Full.terminal (full : Full g j l f)
    (hl : g.Good b.D l) : Terminal g.r.k (layer g j b.D l f) where
  good := layer_good g j hl f
  rank hz :=
    ((div_le_iff₀ (layer_good g j hl f).pos).mpr ((g.est j).terminal hl hz)).trans
      (add_le_add le_rfl (by money))
  fill {z u} hz hu := by
    change HeckeWeil.AR.gap (g.join j l z) (cut (g.H j f) u) ≤ g.r.a j b.D * _
    unfold Game.join
    apply (gap_sup_sum ..).trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun t ht => full.gap hl.valid hz
      (hu.trans (sub_le_sub le_rfl (by money))) ht)).trans
    money only [(g.est j).trials_le hl]

lemma Nearby.gap (near : Nearby g j l f)
    (hl : g.Valid l) (hz : exp |z| ≤ g.r.k) :
    gap (cut (g.H j f) (thr g.r j (z+g.r.eps))) (g.join j l z) ≤ tiny g.r := by
  obtain ⟨t,ht,lo,rfl,close⟩ := near
  rw [tiny_eq]
  exact (gap_anti_right _ (g.high_le_join j ht z)).trans
    ((g.est j).offgrid (hl.trial ht) hz close)

lemma retention (split : Split f) (cap : InCap 0 1 f) (cap' : InCap 0 1 f') (hle : f ≤ f')
    (hl : g.Good d l) (hz : exp |z| ≤ g.r.k) {a b : ℝ} (ab : a ≤ b) :
    area (g.join j l z) (g.H j f) a b - g.r.a j d * (g.r.N:ℝ)^(-0.0001:ℝ) ≤
      area (g.join j l z) (g.H j f') a b := by
  rw [sub_le_comm]
  apply (area_le_gap _ _ _ ab).trans
  apply (order_gap_le (g.est j).isLift _
    (g.r.a j d * (g.r.N:ℝ)^(-0.1:ℝ)) _ split hle cap.1 cap'.2 zero_le_one).trans
  · money only [q_le g j hl]
  · intro U
    rw [← anchor_zero]
    apply (g.est j).negative hl hz
    · exact ⟨(anchor_mono (by money)).trans (inCap_ind (X := F g.A.L) U).1,
        (inCap_ind (X := F g.A.L) U).2.trans (anchor_mono (by money))⟩
    · exact (inCap_ind (X := F g.A.L) U).1


variable {n : ℕ} {h e : ℝ}

lemma Test.charge (test : Test g M w f f') (hM : 0 < M)
    (hl : g.Good d l) (hs : Scope g.r.k n z h e) (u : ℝ) :
    (purse g j hM).Credit (g.join j l z) (cut (g.H j f) u)
      ((1-e) * (∫ s in (0:ℝ)..1, len (g.join j l z ⊓ cut (g.H j f') (u+s*w))) -
        g.r.a j d * err g.r - len (g.join j l z ⊓ cut (g.H j f) u)) := by
  have qa := q_le g j hl
  rcases test with ⟨rfl,rfl⟩|⟨hw,split,cap,cm⟩
  · exact test_credit_zero _ _ _ _ (by money) (by money only [qa]) u
  · obtain ⟨lo,hi,c⟩ := test_rates g.r hs hw qa
    apply test_credit _ (rate1 g) _ _ _ (cm.lift g j) (by money only [hw])
      (by money only [hw]) lo hi c
    rintro _ ⟨y,⟨hy,le⟩,rfl⟩
    exact retention split cap hy le hl hs.2.1 (by money only [hw])

namespace Hit

variable {i : Fin b.D} (H : Hit g j i M w l l' f f')

lemma new_level (hz : exp |z| ≤ g.r.k)
    {t} (ht : t ∈ l'.trials g.r) :
    (purse g j H.pos).Pays ⊥ (g.high j t z) (-1)
      (g.r.q * (g.r.N:ℝ)^(-0.001:ℝ)) := by
  obtain ⟨y,cheap,cap,low,cm⟩ := H.aux
  have ok := H.after_.valid.trial ht
  refine Wallet.Pays.weaken ?_ le_rfl (new_cost g.r ((g.est j).len_high ok hz))
  apply new_pays _ (rate1 g) _ (a := trim g.r) (b := 1-trim g.r) (cm.lift g j)
    (by money only) (by money only)
    (by
      apply (mul_le_of_le_one_left (by money only) (by money only)).trans (by money only))
    (cheap _) ((g.est j).ht_high ok hz H.pos (H.premium _ ht))
  · rw [tiny_eq]
    apply (g.est j).upper ok hz cap
    have h := div_nonpos_of_nonpos_of_nonneg (low t ht) (g.r.m_pos j).le
    money only [h]
  · rintro _ ⟨c,full,rfl⟩
    exact full.gap H.after_.valid hz le_rfl ht

lemma old_level (hs : Scope g.r.k n z h e) {k : ℕ} (hk : k < n)
    {t} (ht : t ∈ l.trials g.r) :
    (purse g j H.pos).Pays (g.join j l' z)
      (g.high j t (z + (k+1:ℝ)*h))
      ((k+1:ℝ) * ((1-e)*h/g.r.K j i))
      (3 * tiny g.r) := by
  rw [g.high_eq]
  obtain ⟨ab,lower,err⟩ := score_est g.r j i hs k hk
  refine Wallet.Pays.weaken ?_ lower err
  apply old_pays _ (rate1 g) _ ((H.trials _ ht).lift g j) (by money only) ab
    (H.cheap_old _ ht _)
  rintro _ ⟨c,near,rfl⟩
  exact near.gap H.after_.valid hs.2.1

include H in
lemma ok : MoveOK g.r.k w (layer g j i l f) (layer g j (i.val+1) l' f') where
  good := layer_good g j H.before f
  works {n z h e} hs := by
    have qa := q_le g j H.after_
    have hz := hs.2.1
    refine ⟨purse g j H.pos, g.r.K j i, g.r.a j (i.val+1) * err g.r, {
      posK := g.r.K_pos j i
      pos := (layer_good g j H.after_ f').pos
      ratio := by
        simp only [layer, Round.a]
        rw [g.r.mult_step j i]; ring
      err_nonneg := by money only [qa]
      small := little g.r j i hs (A := g.r.a j (i.val+1)) (by money only [qa])
        (((g.est j).len_le H.after_ hz).trans (by money only [qa]))
      old := fun k hk => (Wallet.pays_sup (fun t ht => H.old_level hs hk ht)).weaken le_rfl
        (by money only [qa,H.before.card_trials])
      new_join := (Wallet.pays_sup (fun t ht => H.new_level hz ht)).weaken le_rfl
        (by money only [(g.est j).trials_le H.after_])
      cheap := fun u => (purse g j H.pos).mono (X := cut (g.H j f) u) (H.cheap u)
        (by money only [qa])
      credit := H.test.charge H.pos H.after_ hs
    }⟩

end Hit

end OAI.NumberTheory.BSD.C04.G.Move

end
