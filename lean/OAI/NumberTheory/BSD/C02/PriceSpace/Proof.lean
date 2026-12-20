module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Presentation
import OAI.NumberTheory.BSD.C02.PriceSpace.Extend

/-!
# Local metric recovery

We prove `RecoveryAPI` given `PresentationAPI`. Main remaining estimates:

* Two-copy amplification proxy using a **single** spectator, for any requested
  pair and error.
* Profile approximation simultaneous over probes, via graded valuation of
  overlap.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {c : Catalog S} {P : Panel a c}
variable {p : Paint P} {W : WOps a c} {d : p.Presentation W}
variable {A B C D : Row I} {R T U : Rack c}

open WOps

namespace Paint.Presentation

/-! ### Proxy -/

open Transcendence.Schanuel.CAT

theorem square {X : Type*} [MetricSpace X] [Space X] (a b c d : X) (r : ℝ)
    (h₁ : dist a b = r) (h₂ : dist c d = r) (h₃ : dist a c = r) (h₄ : dist b d = r) :
    dist a d ^ 2 + dist b c ^ 2 ≤ 4 * r ^ 2 := by
  have h := cross_le a b c d
  rw [cross, h₁, h₂, h₃, h₄] at h
  linear_combination 2 * h

theorem absorb {x y z ε : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (h : x ≤ z + y + z) :
    x ^ 2 ≤ (1 + ε) * y ^ 2 + ((1 + ε) * (2*z) ^ 2) / ε := by
  apply (pow_le_pow_left₀ hx h 2).trans
  rw [← sub_le_iff_le_add', le_div_iff₀ hε]
  linear_combination sq_nonneg (ε * y - 2 * z)

variable [WAlgebra W] [p.Valid]
variable {e : W.Eval}

theorem Reach.double (he : d.Reach e) {x y : W R A} (hx : d.Seed x) (hy : d.Seed y) :
    e.cost (W.ten x x) (W.ten y y) + e.cost (W.ten x y) (W.ten y x) ≤ 4 * e.cost x y := by
  obtain ⟨M⟩ := he.envelope
  rw [← M.dist_sq, ← M.dist_sq, ← M.dist_sq]
  exact square _ _ _ _ _
    (M.Δ_seed_ten he hx x y) (M.Δ_seed_ten he hy x y)
    (M.Δ_ten_seed he x y hx) (M.Δ_ten_seed he x y hy)

variable (d)

/-- Spectator proxy. -/
def proxy (z : W T B) : p.Proxy where
  δ x y := (d.init.tr z).cost (d.rep x) (d.rep y)
  nonneg _ _ := (d.reach_tr_init z).cost_nonneg _ _
  double hx hy := by
    rw [d.rep_ten hx hx, d.rep_ten hy hy, d.rep_ten hx hy, d.rep_ten hy hx]
    exact (d.reach_tr_init z).double (d.seed hx) (d.seed hy)
  upper ε hε := by
    obtain ⟨M⟩ := d.reach_init.envelope
    refine ⟨((1 + ε) * (2 * M.Δ z 0) ^ 2) / ε, ?_⟩
    intro _ _ x y hx hy
    rw [← d.cost_init hx hy, ← d.init.cost_ten, ← M.Δ_sq, ← M.Δ_sq]
    apply absorb hε dist_nonneg
    have l : M.Δ (W.ten (0 : W T B) (d.rep x)) (W.ten (0 : W T B) (d.rep y)) ≤
        M.Δ (W.ten 0 (d.rep x)) (W.ten z (d.rep x)) +
        M.Δ (W.ten z (d.rep x)) (W.ten z (d.rep y)) +
        M.Δ (W.ten z (d.rep y)) (W.ten 0 (d.rep y)) :=
      dist_triangle4 _ _ _ _
    rwa [M.Δ_seed_ten d.reach_init (d.seed_zero T B), M.Δ_ten_seed d.reach_init _ _ (d.seed hx),
      M.Δ_ten_seed d.reach_init _ _ (d.seed hy),
      show M.Δ 0 z = M.Δ z 0 from dist_comm ..] at l

open Filter MeasureTheory Topology

theorem rat_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Antitone (f n)) (hg : Continuous g)
    (lim : ∀ q : ℚ, Tendsto (fun n => f n q) atTop (𝓝 (g q))) (t : ℝ) :
    Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨_, _, ⟨l, u⟩, sub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((hg.tendsto t) (Ioi_mem_nhds hy))
    obtain ⟨q, t₁, t₂⟩ := exists_rat_btwn u
    have hq : y < g q := sub ⟨l.trans t₁,t₂⟩
    exact ((lim q).eventually_const_lt hq).mono fun n h => h.trans_le (hf n t₁.le)
  · intro y hy
    obtain ⟨_, _, ⟨l, u⟩, sub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((hg.tendsto t) (Iio_mem_nhds hy))
    obtain ⟨q, t₁, t₂⟩ := exists_rat_btwn l
    have hq : g q < y := sub ⟨t₁,t₂.trans u⟩
    exact ((lim q).eventually_lt_const hq).mono fun n h => (hf n t₂.le).trans_lt h

variable {d}

theorem Reach.area_limit (he : d.Reach e) {f : ℕ → W.Eval} (hf : ∀ n, d.Reach (f n))
    {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y)
    (lim : ∀ q : ℚ, Tendsto (fun n => (f n).price (d.rep x) (d.rep y) q) atTop
      (𝓝 (e.price (d.rep x) (d.rep y) q))) :
    Tendsto (fun n => (f n).area (d.rep x) (d.rep y)) atTop
      (𝓝 (e.area (d.rep x) (d.rep y))) := by
  refine tendsto_integral_of_dominated_convergence (p.call₀ x y)
    (fun n => ((hf n).law.price_cont _ _).aestronglyMeasurable)
    (p.tail hx hy) ?_ ?_
  · exact fun n => Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg ((hf n).law.price_nonneg ..)]
      exact (hf n).price_le hx hy t
  · exact Eventually.of_forall (rat_limit (fun n => (hf n).law.price_antitone _ _)
      (he.law.price_cont _ _) lim)

theorem Reach.exists_proxy (he : d.Reach e) {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : p.Proxy, Q.δ x y ≤ e.cost (d.rep x) (d.rep y) + ε := by
  let axis (x y : P.T R A) (g : W.Eval) (q : ℚ) := g.price (d.rep x) (d.rep y) q
  have cont (x y : P.T R A) : Continuous (axis x y) :=
    continuous_pi fun _ => Eval.continuous_price _ _ _
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp (mem_closure_image
    ((cont x y).prodMk (cont y x)).continuousAt he)
  choose f hf eq using hu
  have hr n : d.Reach (f n) := subset_closure (hf n)
  have lim' := lim.congr (fun n => (eq n).symm)
  have xlim := tendsto_pi_nhds.mp lim'.fst_nhds
  have ylim := tendsto_pi_nhds.mp lim'.snd_nhds
  have cv : Tendsto (fun n => (f n).cost (d.rep x) (d.rep y)) atTop
      (𝓝 (e.cost (d.rep x) (d.rep y))) :=
    ((he.area_limit hr hx hy xlim).add
      (he.area_limit hr hy hx ylim)).const_mul 2
  obtain ⟨n, hn⟩ := (cv.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  obtain ⟨_, _, z, h⟩ := hf n
  rw [h] at hn
  exact ⟨d.proxy z, hn.le⟩

/-! ### Profile approximation -/

/-- Overlap valuation from grading and calibration. -/
theorem Shade.actionCall (h : Row.Match a.U A B)
    {x : W R (A+B)} {u : P.T R (A+B)} (hx : d.Shade x u)
    (g : Change a B B) (t : ℝ) :
    p.actionCall₀ u g t = d.init.price (W.res h x) (W.act g (W.res h x)) t := by
  have sh := hx.shift (-t)
  have sh' := sh.act ((Change.refl a A).sum g)
  have sh'' := hx.overlap sh' h h
  unfold actionCall₀ total
  dsimp only
  rw [← sh''.calib, ← hx.calib, ← (sh.pr h).calib,
    d.law.grade_wt (h.add h), W.pr_overlap, W.res_overlap,
    W.pr_act _ _ h h, W.res_act _ _ h h, W.act_refl,
    W.res_shift, W.act_shift]
  rw [d.law.grade_wt (Row.Match.refl A), W.pr_sum, W.res_sum, d.law.grade_wt h x,
    div_eq_iff (Row.wt_ne _ _), Eval.price, mul_comm (_ - _), mul_sub]
  abel

variable (d)

def profile (x : W R A) (e : W.Eval) (q : p.Probe A) : ℝ :=
  let t := W.ten x (d.rep q.y)
  e.price t (W.act q.g t) q.t

/-- A single raw tensor reproduces all probes on a spectator valuation. -/
theorem profile_tr (z : W T D) (x : W R A) :
    d.profile x (d.init.tr z) ∈ p.profiles₀ A := by
  obtain ⟨E, h, v, ⟨u, hv⟩, lift⟩ := d.cover (W.ten z x)
  refine ⟨_, E, D, u, h, hv.good, ?_⟩
  funext q
  have h' := h.mul_right q.B
  have k := h'.trans (Row.prodAssoc D A q.B).matches
  let w := W.res k (W.perm (spectIso E D A q.B) (W.ten v (d.rep q.y)))
  let r := Rack.Iso.assoc T R q.T
  have eq : W.via r w = W.ten z (W.ten x (d.rep q.y)) := by
    unfold w spectIso
    rw [W.perm_trans, W.res_perm _ _ h' k]
    rw [show W.res h' (W.perm _ (W.ten v (d.rep q.y))) = _ from (d.seed q.hy).lres_ten h v,
      ← lift]
    exact WAlgebra.ten_assoc _ _ _
  have sh := (hv.ten (d.shade q.hy)).act (.perm a (spectIso E D A q.B))
  rw [profile₀, sh.actionCall k]
  change _ = d.init.price w (W.act _ w) _
  unfold profile
  dsimp only
  rw [← d.law.price_via r, WAlgebra.via_act, eq, ← W.ten_act_snd, Eval.price_ten]

variable {d}

theorem Reach.profile_mem (he : d.Reach e) (x : W R A) :
    d.profile x e ∈ closure (p.profiles₀ A) := by
  have cont : Continuous (d.profile x) :=
    continuous_pi fun _ => Eval.continuous_price _ _ _
  exact he.ind (isClosed_closure.preimage cont)
    (fun z => subset_closure (d.profile_tr z x))

/-! ### Recovery -/

variable (d)
include d in
theorem capture (R A) : Nonempty (p.Capture R A) := by
  obtain ⟨M⟩ := d.reach_init.envelope
  exact ⟨{
    X := M.X R A
    rate_one := M.rate_one d.law _ _
    f := fun x => M.ι (d.rep x)
    f_o := by rw [d.rep_o, M.ι_zero]
    len_f := fun hx => (M.len_ι _).trans (d.calib_rep hx)
    call_f := fun hx hy _ => congrFun ((M.call_ι _ _).trans (d.price_init hx hy)) _
    dist_sq_f := fun hx hy => (M.dist_sq _ _).trans (d.cost_init hx hy)
  }⟩

include d in
theorem moment {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y) :
    p.call₀ x y 0 ^ 2 ≤ p.cost₀ x y ∧
    (p.call₀ x y 0 + p.call₀ y x 0) ^ 2 ≤ p.cost₀ x y := by
  obtain ⟨F⟩ := d.capture R A
  rw [← F.call_f hx hy, ← F.call_f hy hx, ← F.dist_sq_f hx hy,
      call_zero, call_zero, add_comm, ← d1]
  have bound := (BT.areaMetric _).d1_bound (F.f x) (F.f y)
  rw [F.rate_one, Real.sqrt_one, one_mul] at bound
  exact ⟨pow_le_pow_left₀ (gap_nonneg ..)
      ((le_add_of_nonneg_left (gap_nonneg ..)).trans bound) _,
    pow_le_pow_left₀ (d1_nonneg ..) bound _⟩

include d in
theorem recover : ∃ (X : WOps a c) (_ : WCore X), Nonempty (p.Recovery X) := by
  obtain ⟨e, he, ha⟩ := d.exists_reach_addTen
  obtain ⟨X, core, ⟨M⟩⟩ := exists_core_extension he ha
  let rd : p.Readout X := {
    rep := fun x => M.ι (d.rep x)
    rep_mono := fun hx hy h => M.mono (d.rep_mono hx hy h)
    rep_o := fun _ _ => by rw [d.rep_o, M.ι_zero]
    rep_act := fun g _ hx => by rw [d.rep_act g hx, M.ι_act]
    rep_shift := fun hx _ => by rw [d.rep_shift hx, M.ι_shift]
    rep_sum := fun h _ _ hx hy => by rw [d.rep_sum h hx hy, M.ι_sum]
    rep_via := fun i _ hx => by rw [d.rep_via i hx, M.ι_via]
    rep_ten := fun hx hy => by rw [d.rep_ten hx hy, M.ι_ten]
  }
  refine ⟨X, core, ⟨{
    toReadout := rd
    len_rep := fun hx => (M.len_ι _).trans (he.calib_rep hx)
    call_le := fun hx hy t => (congrFun (M.call_ι _ _) t).trans_le (he.price_le hx hy t)
    dist_sq_le := fun hx hy => (M.dist_sq _ _).trans_le (he.cost_le hx hy)
    capture := d.capture
    call₀_sq_le := fun hx hy => (d.moment hx hy).1
    d1₀_sq_le := fun hx hy => (d.moment hx hy).2
    induct := ?_
    proxy := ?_
    approx := ?_
  }⟩⟩
  · intro R L hc hp hr A
    have step {B} (y : W R B) (hy : d.Lit y) : L (M.ι y) := by
      obtain ⟨_, _, h, _, hu, rfl, _⟩ := hy
      rw [M.ι_pr]
      exact hp h hu
    intro x
    refine M.dense.induction_on x hc ?_
    intro y
    obtain ⟨_, h, z, hz, rfl⟩ := d.cover y
    rw [M.ι_res]
    refine hr h (step z hz) ?_
    rw [← M.ι_pr]
    exact step _ (hz.pr h)
  · intro R A x y hx hy ε hε
    change ∃ Q : p.Proxy, Q.δ x y ≤ dist (M.ι (d.rep x)) (M.ι (d.rep y)) ^ 2 + ε
    rw [M.dist_sq]
    exact he.exists_proxy hx hy ε hε
  · intro R A x
    have cont : Continuous (rd.profile (R := R) (A := A)) := by
      refine continuous_pi fun q => ?_
      have h : Continuous (fun z : X R A => X.ten z (rd.rep q.y)) :=
        (X.isometry_ten_right _).continuous
      exact h.call ((X.continuous_act _).comp h) continuous_const
    refine M.dense.induction_on x (isClosed_closure.preimage cont) ?_
    intro y
    have eq : rd.profile (M.ι y) = d.profile y e := by
      funext q
      change call (X.ten (M.ι y) (M.ι (d.rep q.y)))
        (X.act _ (X.ten (M.ι y) (M.ι (d.rep q.y)))) _ = _
      rw [← M.ι_ten, ← M.ι_act, M.call_ι]
      rfl
    exact eq.symm ▸ he.profile_mem y

end Paint.Presentation

public theorem recoveryAPI [PresentationAPI] : RecoveryAPI := by
  constructor
  intro I K S _ a c _ _ P p _
  obtain ⟨W, alg, ⟨d⟩⟩ := PresentationAPI.exists_presentation p
  exact d.recover

end OAI.NumberTheory.BSD.C02
