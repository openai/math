module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Brew
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Extension
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Family

/-!
# Stripped submissions

We upgrade the stripped price theory to L¹ positive-excess control
throughout each place (for its specified mean). Also pass sharp
archimedean charges through stripping to get the weighted packet
budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

open OAI.NumberTheory.RankCircuits DeskTheory Proof XCfg Filter Topology Dusk

variable {K : Type} [Field K] [NumberField K] {D : Deck}
variable {B : TPM.Board D K} {u : Ultrafilter ℕ+} {T : TPM.Table B u} {l : Lift B u}
variable {Ω α β : Type}


def morning (j : Clock) : Clock := j ⊔ 0

lemma morning_nonneg (j : Clock) : 0 ≤ morning j := le_sup_right

lemma morning_tendsto : Tendsto morning horizon horizon :=
  tendsto_id.congr' ((Proof.Clock.eventually_ge 0).mono fun _ h => (sup_eq_left.mpr h).symm)

private lemma avg_mono_lift {v : FinPlace K} {f g : Day D.S v.1 → ℝ}
    (hf : Mean.Bounded f) (hg : Mean.Bounded g) (h : ∀ a, f (l v a) ≤ g (l v a)) :
    (means T l v).avg f ≤ (means T l v).avg g :=
  (T.mean _).mono (hf.comp _) (hg.comp _) h

private lemma plus_bdd {ι : Type*} {f : ι → ℝ} (h : Mean.Bounded f) :
    Mean.Bounded (fun a => (f a)⁺) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun a => ?_⟩
  rw [abs_of_nonneg (posPart_nonneg _)]
  exact le_trans (sup_le (le_abs_self _) (abs_nonneg _)) (h a)

namespace Cellar

variable (b : Brew T l)
variable [Finite Ω] [Nonempty Ω] (x : XReel b.C Ω α)

/-- Day bill with trial, stripped. -/
def slip (c : XCfg D.S K α) (v : FinPlace K) (j : Clock) (d : Day D.S v.1) : ℝ :=
  pay d (b.render v (x.trial c (morning j)).cfg) - (x.shot (morning j)).q

def delta (c : XCfg D.S K α) (v : FinPlace K) (j : Clock) (d : Day D.S v.1) : ℝ :=
  slip b x c v j d - slip b x 0 v j d

section
variable {b x} (hx : x.Ready) {c : XCfg D.S K α} (hc : c.Good)
include hx hc

lemma slip_bdd (v j) : Mean.Bounded (slip b x c v j) :=
  (b.bounded v (hx.trial_valid hc (morning_nonneg j))).sub (.const _)

lemma delta_bdd (v j) : Mean.Bounded (delta b x c v j) :=
  (slip_bdd hx hc v j).sub (slip_bdd hx good_zero v j)

lemma slip_mean (v : FinPlace K) :
    Tendsto (fun j => (means T l v).avg (slip b x c v j)) horizon (𝓝 (x.price (.fin v) c)) := by
  refine ((hx.roll.tendsto (.fin v) hc).comp morning_tendsto).congr (fun j => ?_)
  unfold slip
  rw [Mean.sub, Mean.const, b.avg v (hx.trial_valid hc (morning_nonneg j))]
  rfl

lemma delta_mean (v : FinPlace K) :
    Tendsto (fun j => (means T l v).avg (delta b x c v j)) horizon
      (𝓝 (x.price (.fin v) c - x.price (.fin v) 0)) := by
  unfold delta
  simp only [Mean.sub]
  exact (slip_mean hx hc v).sub (slip_mean hx good_zero v)

private lemma slip_upper (v : FinPlace K) :
    ∀ᶠ j in horizon, ∀ a, slip b x c v j (l v a) ≤ x.price .cold c + 1 := by
  filter_upwards [((hx.roll.tendsto .cold hc).comp morning_tendsto).eventually
    (gt_mem_nhds (lt_add_one _))] with j hj a
  exact le_trans (sub_le_sub_right (b.cold v (hx.trial_valid hc (morning_nonneg j)) a) _) hj.le

omit hx hc in
def Free (x : XReel b.C Ω α) (c : XCfg D.S K α) : Prop :=
  ∀ v j d, slip b x (scale 0 c) v j d ≤ slip b x 0 v j d

private lemma slip_convex (h : Free x c) (v : FinPlace K) {R : ℝ} (hr : 1 ≤ R)
    (j : Clock) (a) :
    slip b x c v j (l v a) ≤
      (1-R⁻¹) * slip b x 0 v j (l v a) + R⁻¹ * slip b x (scale R c) v j (l v a) := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  have ht : R⁻¹ ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hr⟩
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (h v j _) (sub_nonneg.mpr ht.2)) le_rfl)
  have m : Mix R⁻¹ (scale 0 c) (scale R c) c := by
    simpa [hp.ne'] using mix_scaleX c ht le_rfl hp.le
  have g : Mix R⁻¹ (x.trial (scale 0 c) (morning j)).cfg
      (x.trial (scale R c) (morning j)).cfg (x.trial c (morning j)).cfg :=
    (Mix.refl _).add (m.pull _)
  unfold slip
  refine (sub_le_sub_right (b.convex v
    (hx.trial_valid (hc.scale le_rfl) (morning_nonneg j))
    (hx.trial_valid (hc.scale hp.le) (morning_nonneg j)) ht g a) _).trans_eq ?_
  ring

lemma delta_upper (h : Free x c) (v : FinPlace K) :
    Tendsto (fun j => (means T l v).avg (fun d =>
      (delta b x c v j d - x.price .cold c)⁺)) horizon (𝓝 0) := by
  have bd := fun j => plus_bdd ((delta_bdd hx hc v j).sub (.const (x.price .cold c)))
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun j =>
    he.trans_le ((means T l v).ge_const (bd j) (fun _ => posPart_nonneg _)), fun ε he => ?_⟩
  obtain ⟨R,hr,k⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((show Tendsto (fun R : ℝ => R⁻¹ * (1 - x.price (.fin v) 0)) atTop (𝓝 0) by
      simpa using tendsto_inv_atTop_zero.mul_const (1 - x.price (.fin v) 0)).eventually
        (gt_mem_nhds he))).exists
  have hp : 0 < R := zero_lt_one.trans_le hr
  have e := ((slip_mean hx good_zero v).const_sub 1).const_mul R⁻¹
  filter_upwards [e.eventually (gt_mem_nhds k), slip_upper hx good_zero v,
    slip_upper hx (hc.scale hp.le) v] with j hj h₀ h₁
  refine lt_of_le_of_lt ?_ hj
  refine (avg_mono_lift (T := T) (l := l) (bd j)
    (((Mean.Bounded.const 1).sub (slip_bdd hx good_zero v j)).const_mul R⁻¹)
    (fun a => ?_)).trans_eq (by rw [Mean.const_mul, Mean.sub, Mean.const])
  rw [hx.roll.cold_zero, zero_add] at h₀
  rw [hx.scale hc hp.le] at h₁
  have hp' := inv_nonneg.mpr hp.le
  refine sup_le ?_ (mul_nonneg hp' (sub_nonneg.mpr (h₀ a)))
  unfold delta
  have k' := mul_le_mul_of_nonneg_left (h₁ a) hp'
  rw [mul_add, inv_mul_cancel_left₀ hp.ne'] at k'
  linarith only [k', slip_convex hx hc h v hr j a]

lemma fin_upper (h : Free x c) (v : FinPlace K) :
    x.price (.fin v) c - x.price (.fin v) 0 ≤ x.price .cold c := by
  rw [← sub_nonpos]
  apply le_of_tendsto_of_tendsto' ((delta_mean hx hc v).sub_const _) (delta_upper hx hc h v)
  intro j
  have bd := (delta_bdd hx hc v j).sub (.const (x.price .cold c))
  exact le_trans (by rw [Mean.sub, Mean.const]) ((means T l v).mono bd (plus_bdd bd)
    (fun d => le_sup_left))

lemma delta_abs (h : Free x c) (v : FinPlace K)
    (eq : x.price (.fin v) c - x.price (.fin v) 0 = x.price .cold c) :
    Tendsto (fun j => (means T l v).avg (fun d =>
      |delta b x c v j d - x.price .cold c|)) horizon (𝓝 0) := by
  have k := ((delta_upper hx hc h v).const_mul 2).sub
    ((delta_mean hx hc v).sub_const (x.price .cold c))
  rw [eq, sub_self, mul_zero, sub_zero] at k
  refine k.congr (fun j => ?_)
  have e (a : ℝ) : |a| = 2 * a⁺ - a := by
    rcases le_total 0 a with g|g
    · rw [abs_of_nonneg g, posPart_eq_self.mpr g]; ring
    · rw [abs_of_nonpos g, posPart_eq_zero.mpr g]; ring
  simp only [e, Mean.sub, Mean.const_mul, Mean.const]
end

variable {b x} (hx : x.Ready)
include hx

lemma play_free (q : Script K) (f : α → q.A) (s) : Free x (play q f 0 s) := by
  intro v j d
  unfold slip
  rw [XReel.trial_zero, XReel.trial_cfg, scale_play, pull_play, zero_mul, zero_mul,
    b.zero v (hx.valid (morning_nonneg j)) q ((hx.ported (morning_nonneg j)).comp f)]

lemma send_free (s) : Free x (sendX s id) := by
  intro v j d
  unfold slip
  rw [XReel.trial_zero, XReel.trial_cfg, scale_sendX le_rfl, pull_fullX, zero_mul, map_add,
    b.record, Scene.core_zero,
    b.holds v (hx.valid (morning_nonneg j)) (hx.ported (morning_nonneg j))]

lemma arch_upper (q : Script K) (f : α → q.A) (σ : Arch K) :
    x.price (.arch σ) (play q f 0 1) - x.price (.arch σ) 0 ≤
      x.price .cold (play q f 0 1) + q.q.charge := by
  obtain ⟨M,hM⟩ := b.charge σ q
  let c : XCfg D.S K α := play q f 0 1
  have hc : c.Good := good_play.mpr zero_le_one
  let w := Config.Flavor.arch σ
  rw [← sub_nonpos]
  apply ge_of_tendsto
    (tendsto_const_nhds.div_atTop (a := x.price w (scale 0 c) - x.price w 0 + M) tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hp : 0 < R := zero_lt_one.trans_le hR
  have k : x.price w c ≤ (1-1/R)*x.price w 0 + (x.price w (scale R c) + M)/R + q.q.charge := by
    refine le_of_tendsto_of_tendsto (hx.roll.tendsto _ hc)
      ((((hx.roll.tendsto_base w).const_mul _).add
        (((hx.roll.tendsto w (hc.scale hp.le)).add_const M).div_const R)).add_const _) ?_
    filter_upwards [Proof.Clock.eventually_ge 0] with j hj
    unfold XShot.bill c
    simp only [XReel.trial_cfg, XReel.trial_q, scale_play, pull_play, mul_one, mul_zero]
    refine (sub_le_sub_right (hM (hx.valid hj) ((hx.ported hj).comp f) hR) _).trans_eq ?_
    ring
  have g := hx.expansion w le_rfl hp.le hc
  change x.price w c - x.price w 0 - (x.price .cold c + q.q.charge) ≤ _ / R
  field_simp at k ⊢
  linarith only [k,g]

omit hx in
private lemma flux_bound (J : Config.Flavor K → ℝ) (A : ℝ)
    (ha : ∀ σ, J (.arch σ) ≤ J .cold + A)
    (hf : ∀ v, J (.fin v) ≤ J .cold)
    {vs t : Finset (FinPlace K)} (ht : vs ⊆ t) :
    wt K * ∑ v ∈ vs, (J .cold - J (.fin v)) ≤ A - flux J t := by
  rw [le_sub_iff_add_le, flux, ← mul_add]
  have n : Fintype.card (Arch K) = Module.finrank ℚ K := NumberField.Embeddings.card ..
  have e : wt K * (∑ _σ : Arch K, A) = A := by
    rw [Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul, wt, inv_mul_cancel_left₀]
    exact_mod_cast Module.finrank_pos.ne'
  conv_rhs => rw [← e]
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  have g := Finset.sum_le_sum_of_subset_of_nonneg ht
    (fun v _ _ => sub_nonneg.mpr (hf v))
  rw [add_left_comm, ← sub_nonpos, add_sub_right_comm]
  apply add_nonpos
  · exact sub_nonpos.mpr (Finset.sum_le_sum (fun σ _ => sub_le_iff_le_add'.mpr (ha σ)))
  · rw [← le_neg_iff_add_nonpos_right, ← Finset.sum_neg_distrib]
    simpa only [neg_sub] using g

/-- Packet budget rule in stripped config form. -/
lemma budget (q : Script K) (f : α → q.A)
    (vs : Finset (FinPlace K)) {H} (hH : hx.ht + q.q.charge < H) :
    ∀ᶠ j in horizon, weight K * ∑ v ∈ vs, (x.price .cold (play q f 0 1) -
      (means T l v).avg (delta b x (play q f 0 1) v j)) ≤ H := by
  let c : XCfg D.S K α := play q f 0 1
  have hc : c.Good := good_play.mpr zero_le_one
  let J := x.profile c - x.profile 0
  have e : J .cold = x.price .cold c := sub_eq_self.mpr hx.roll.cold_zero
  refine ((tendsto_finsetSum vs (fun v _ => (delta_mean hx hc v).const_sub _)).const_mul
    (wt K)).eventually (ge_mem_nhds (lt_of_le_of_lt ?_ hH))
  rw [← e]
  apply ge_of_tendsto (((hx.roll.tendsto_pot good_zero).sub_const hx.cap).add_const _)
  filter_upwards [eventually_ge_atTop vs] with t ht
  refine (flux_bound J q.q.charge
    (fun σ => e.symm ▸ arch_upper hx q f σ)
    (fun v => e.symm ▸ fin_upper hx hc (play_free hx q f 1) v) ht).trans ?_
  have k : hx.cap ≤ flux (J + x.profile 0) t := by
    rw [sub_add_cancel]
    exact hx.cap_le.trans ((hx.roll.budget_le hc).trans (hx.roll.pot_le hc t))
  rw [flux_add] at k
  linarith only [k]

end Cellar
open Cellar

/-- A package is allowed if backed by a Ready reel, where port
alphabet may be smaller and package height allowance may be larger. -/
structure Lien (b : Brew T l) (P : Package D K α) where
  A : Type
  x : XReel b.C P.Ω A
  ok : x.Ready
  f : A → α
  inj : Function.Injective f
  read : P.read = f ∘ x.port
  state (v j) : P.state v j = b.render v (x.shot (morning j)).cfg
  e : P.e = x.e
  h : ok.ht ≤ P.h

variable {b : Brew T l}

namespace Lien

section
variable {P : Package D K α} (w : Lien b P)
include w

lemma ready : P.Ready where
  pos v j := by rw [w.state]; exact b.pos v (w.ok.valid (morning_nonneg j))
  holds v j := by
    rw [w.read, w.state,
      b.holds v (w.ok.valid (morning_nonneg j)) ((w.ok.ported (morning_nonneg j)).comp _)]
  price v j d := by rw [w.state]; exact b.price v (w.ok.valid (morning_nonneg j)) d
  bounded v j := by simp only [w.state]; exact b.bounded v (w.ok.valid (morning_nonneg j))
  e := w.e.symm ▸ w.ok.roll.H_nonneg _
  h := w.ok.ht_nonneg.trans w.h

def send {g : α → β} (i : Function.Injective g) : Lien b (P.send g) :=
  ⟨w.A,w.x,w.ok,g ∘ w.f,i.comp w.inj,congrArg (g ∘ ·) w.read,w.state,w.e,w.h⟩

omit w in
private def composePi {I : Type} [Fintype I] {Y : I → Type} {g : ∀ i, Package D K (Y i)}
    (z : ∀ i, Lien b (g i)) : Lien b (Package.pi g) where
  A := ∀ i, (z i).A
  x := XReel.pi (fun i => (z i).x)
  ok := XReel.Ready.pi (fun i => (z i).ok)
  f a i := (z i).f (a i)
  inj _ _ eq := funext fun i => (z i).inj (congrFun eq i)
  read := funext fun a => funext fun i => congrFun (z i).read (a i)
  state v j := by
    dsimp only [Package.pi]
    rw [XReel.pi_cfg]
    change _ = b.render v (α := ∀ i, (g i).Ω) (∑ i, pull _ _)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(z i).state, b.pull]
  e := (Finset.sum_congr rfl (fun i _ => (z i).e)).trans
    (XReel.H_tuple (fun i => (z i).ok.roll) (fun _ => id)).symm
  h := (XReel.ht_pi (fun i => (z i).ok)).trans (Finset.sum_le_sum fun i _ => (z i).h)

omit w in
lemma pi {I : Type} [Fintype I] {Y : I → Type} {g : ∀ i, Package D K (Y i)}
    (z : ∀ i, Lien b (g i)) : Nonempty (Lien b (Package.pi g)) :=
  ⟨composePi z⟩

lemma turn (s) : P.turn s = delta b w.x (sendX s id) := by
  funext v j d
  unfold Package.turn delta slip
  rw [sub_sub_sub_cancel_right, w.state, w.read, XReel.trial_zero,
    XReel.trial_cfg, ← send_injX w.inj, pull_sendX, map_add, b.record]

lemma revenue : Revenue (means T l) P where
  bounded v j := by
    intro s _
    rw [w.turn]
    exact delta_bdd w.ok good_sendX v j
  copy v := by
    intro s hs
    rw [w.turn, w.e, ← w.ok.send_price id hs]
    refine delta_abs w.ok good_sendX (send_free w.ok s) v ?_
    have k := w.ok.move hs (.fin v) good_zero
    rw [map_zero, add_zero] at k
    rw [k, w.ok.send_price id hs, add_sub_cancel_left]

end

variable (q : Script K) {P : Package D K q.A} (w : Lien b P)
include w

lemma add (s v j d) :
    cost d (P.add q.q v j s) = cost d
      (b.render v (w.x.trial (play q w.f 0 s) (morning j)).cfg) := by
  rw [Package.add, w.state, w.read, XReel.trial_cfg, pull_play, b.submit]

lemma tick (s) : P.tick q.q s = delta b w.x (play q w.f 0 s) := by
  funext v j d
  unfold Package.tick delta slip pay
  rw [sub_sub_sub_cancel_right, XReel.trial_zero, add q w, w.state]

lemma award : ∃ U, Award (means T l) P q.q U := by
  refine ⟨w.x.price .cold (play q w.f 0 1), ?_,?_,?_,?_⟩
  · intro v j d s hs
    rw [pay, add q w]
    exact b.price v (w.ok.trial_valid (good_play.mpr hs) (morning_nonneg j)) d
  · intro v j s hs
    rw [tick q w]
    exact delta_bdd w.ok (good_play.mpr hs) v j
  · intro v s hs
    rw [tick q w, ← w.ok.scale (good_play.mpr zero_le_one) hs, scale_play, mul_zero, mul_one]
    exact delta_upper w.ok (good_play.mpr hs) (play_free w.ok q w.f s) v
  · intro vs ε hε
    rw [tick q w]
    exact budget w.ok q w.f vs
      ((add_le_add_left w.h _).trans_lt (lt_add_of_pos_right _ hε))

end Lien

def Brew.prizes (b : Brew T l) : Prizes D K (means T l) where
  ok P := Nonempty (Lien b P)
  ready h := h.some.ready
  pi h := Lien.pi (fun i => (h i).some)
  send h i := ⟨h.some.send i⟩
  revenue h := h.some.revenue
  award h q := Lien.award ⟨_,_,q⟩ h.some

def Brew.pkg (b : Brew T l) (x : XStation b.C α) : Package D K α :=
  ⟨x.Ω, x.reel.port, fun v j => b.render v (x.reel.shot (morning j)).cfg, x.reel.e, x.ready.ht⟩

lemma Brew.ok (b : Brew T l) [Finite α] [Nonempty α] (x : XStation b.C α) :
    b.prizes.ok (b.pkg x) :=
  ⟨⟨α,x.reel,x.ready,id,Function.injective_id,rfl,fun _ _ => rfl,rfl,le_rfl⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Rostrum
