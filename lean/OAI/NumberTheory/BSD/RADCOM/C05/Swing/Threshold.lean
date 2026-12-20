module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Stock
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Pulse
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.EnergyInput
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Tilt
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainOrder
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Deduction of the threshold criterion for energy
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy MeasureTheory Filter

variable {B : Energy.Blocks} {v : Dims B}

variable {O : Orchard v} {P : O.Path} {H : P.Hull}
variable {f : F H.L} {D : Form v} {Q : H.Prize}

namespace Threshold

lemma degree_top (g : H.Best) : P.d ⊤ = H.degree ⊤ :=
  (g.path_d_top P).trans g.top.symm

lemma flag_prize (g : H.Best) (hf : H.data.FinReg f) :
    ∃ Q : H.Prize, (∀ x, Q.pay x = pair f (indic x)) ∧ Q.degree = H.data.fd f := by
  obtain ⟨a, ha⟩ := OAI.NumberTheory.ShaFiniteness.exists_common_levels (x := fun _ : Unit => f) (fun _ => hf.simple)
  let x := fun i : Fin a.n => cut f (a i.succ)
  let Q : H.Prize := {
    ι := Fin a.n
    c := a.jump
    b := a.lo
    nonneg i := (a.jump_pos i).le
    cut := x
    award i := H.degree (x i)
    limits i := g.limits (hf.reg _)
  }
  refine ⟨Q, ?_, ?_⟩
  · intro y
    change (∑ i, a.jump i * len (y ⊓ x i)) + a.lo * len y =
      pair f (ind y)
    rw [(ha ()).pair_ind_eq, add_comm]
    simp_rw [inf_comm y]
    rfl
  · apply Form.ext_probe
    intro p
    let φ := p.sq.dot.toContinuousLinearMap
    change φ ((∑ i, a.jump i • H.degree (x i)) + a.lo • P.d ⊤) = φ (H.data.fd f)
    have hb : (H.data.map φ).deg ⊥ = 0 := by
      change φ (H.degree ⊥) = 0; rw [g.bot, map_zero]
    rw [← (g.ebase.adm hf).fd_map, Deg.fd_eq_spread, (ha ()).spread_eq hb,
      map_add, add_comm, map_sum, degree_top g]
    simp only [map_smul]
    rfl

/-- Properties we use of an optimizing flag u. -/
structure Fit (Q : H.Prize) (D : Form v) (u : F H.L) : Prop where
  best : H.Best
  pd : D.PD
  adm : H.data.Adm u
  max (t) {x d} : H.Limits x d →
    Q.score D t (x,d) ≤ Q.score D t (cut u t, H.degree (cut u t))
  reg (t) : H.Regular (cut u t)
  stable : ∀ᵐ t ∂volume, Stable Q D t (cut u t)

lemma fit (g : H.Best) (ho : Optimizes H.data) (hd : D.PD)
    (hq : ∀ x, Q.pay x = pair f (indic x)) :
    Fit Q D ((H.data.test D).charge f 1).opt := by
  let d := (H.data.test D).charge f 1
  change Fit Q D d.opt
  obtain ⟨ha, hs, hp⟩ := ho D hd f
  have score (t) (x) : Q.score D t (x,H.degree x) = d.score t x := by
    change D.dot (H.degree x) + Q.pay x - t * len x =
      D.dot (H.degree x) + pair f (indic x) • (1:ℝ) - t * len x
    rw [hq, smul_eq_mul, mul_one]
  have le (t) (x m) (hx : H.Limits x m) : Q.score D t (x,m) ≤ d.score t x := by
    rw [← score]
    exact sub_le_sub (add_le_add (Form.monotone_dot hd.nonneg (g.greatest hx)) le_rfl) le_rfl
  change d.Full at hs
  change ∀ t, d.Opt t (cut d.opt t) at hp
  have val (t) := (score _ _).trans (hp t).2
  refine ⟨g, hd, ha, ?_, fun t => (hp t).1, ?_⟩
  · intro t x m hx
    rw [val]
    exact (le t x m hx).trans (hs.score_le_H t hx.regular)
  · have hn : ∀ᵐ t ∂volume, DifferentiableAt ℝ d.H t :=
      ae_iff.mpr ((countable_not_diff hs.convexOn_H).measure_zero volume)
    filter_upwards [hn] with t ht
    refine ⟨(hp t).1, ?_⟩
    intro r hr
    obtain ⟨δ, hδ, h⟩ := hs.sortable.stable ht hr
    refine ⟨δ, hδ, ?_⟩
    intro x m hx hh
    rw [val] at hh
    rw [dist_eq_d1]
    apply h hx.regular (hp t).1
    · linear_combination hh + le t x m hx
    · rw [(hp t).2, sub_self]; exact hδ.le

variable {u : F H.L}

lemma Fit.low (h : Fit Q D u) {t : ℝ} (ht : t < Q.b - D.dot O.ceiling) :
    cut u t = ⊤ := by
  set x := cut u t
  by_contra hn
  have hr : len x < 1 :=
    (strictMono_len (lt_of_le_of_ne le_top hn)).trans_eq (H.len_top h.best.toBasic)
  have hx := h.max t (H.limits_top h.best.toBasic)
  change D.dot O.whole + Q.pay ⊤ - t * len (⊤ : H.L) ≤
    D.dot (H.degree x) + Q.pay x - t * len x at hx
  have ce := (h.best.limits (h.reg t)).ceil h.best.toBasic
  have rel := Form.monotone_dot h.pd.nonneg ce.relative
  rw [map_sub, map_smul, smul_eq_mul] at rel
  have fee : (∑ i, Q.c i * len (x ⊓ Q.cut i)) ≤
      ∑ i, Q.c i * len (⊤ ⊓ Q.cut i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (len_mono (inf_le_inf le_top le_rfl)) (Q.nonneg i)
  rw [Path.Hull.Prize.pay, Path.Hull.Prize.pay, H.len_top h.best.toBasic] at hx
  have hs := mul_lt_mul_of_pos_left ht (sub_pos.mpr hr)
  apply lt_irrefl (0:ℝ)
  linear_combination hx + rel + fee + hs

lemma Fit.high (h : Fit Q D u) {t : ℝ} (ht : Q.b + Q.size + D.dot O.ceiling < t) :
    cut u t = ⊥ := by
  set x := cut u t
  by_contra hn
  have hr : 0 < len x :=
    (len_bot (L := H.L)).symm.trans_lt (strictMono_len (lt_of_le_of_ne bot_le (Ne.symm hn)))
  have hx := h.max t (H.limits_bot h.best.toBasic)
  rw [Q.score_bot] at hx
  change 0 ≤ D.dot (H.degree x) + Q.pay x - t * len x at hx
  have ce := (h.best.limits (h.reg t)).ceil h.best.toBasic
  have up := Form.monotone_dot h.pd.nonneg ce.upper
  rw [map_smul, smul_eq_mul] at up
  have fee : (∑ i, Q.c i * len (x ⊓ Q.cut i)) ≤ Q.size * len x := by
    rw [Weights.size, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (len_mono inf_le_left) (Q.nonneg i)
  rw [Path.Hull.Prize.pay] at hx
  have hs := mul_lt_mul_of_pos_left ht hr
  apply lt_irrefl (0:ℝ)
  linear_combination hx + up + fee + hs

open Set in
lemma integral (h : Fit Q D u) (l r : ℝ) (hl : l < 0) (hr : 0 < r)
    (hlo : cut u l = ⊤) (hhi : cut u r = ⊥) (A : Form v) :
    (∫ t in l..r, A.dot (H.degree (cut u t))) =
      A.dot (H.data.fd u) - l * A.dot (P.d ⊤) := by
  let φ := A.dot.toContinuousLinearMap
  let d := H.data.map φ
  let f (t) := A.dot (H.degree (cut u t))
  let b := A.dot (P.d ⊤)
  have e : (Ioc l r).indicator f =
      fun t => d.slab u t + (Ioc l 0).indicator (fun _ => b) t := by
    funext t
    change _ = (f t - (if t ≤ 0 then A.dot (H.degree ⊤) else 0)) + _
    rw [← degree_top h.best]
    change _ = (f t - (if t ≤ 0 then b else 0)) + _
    rcases le_or_gt t l with ht | ht
    · have hc : cut u t = ⊤ :=
        top_le_iff.mp (hlo.symm.trans_le (antitone_cut u ht))
      have ft : f t = b := congrArg A.dot
        ((congrArg H.degree hc).trans (degree_top h.best).symm)
      simp [Set.indicator, ht.not_gt, ht.trans hl.le, ft]
    rcases le_or_gt t r with ht' | ht'
    · rw [indicator_of_mem (show t ∈ Ioc l r from ⟨ht, ht'⟩)]
      by_cases hz : t ≤ 0 <;> simp [indicator, ht, hz]
    · have hc : cut u t = ⊥ :=
        le_bot_iff.mp ((antitone_cut u ht'.le).trans_eq hhi)
      have ft : f t = 0 := by simp [f, hc, h.best.bot]
      simp [indicator, ht'.not_ge, (hr.trans ht').not_ge, ft]
  change (∫ t in l..r, f t) = φ (H.data.fd u) - l * b
  have hi : Integrable ((Ioc l 0).indicator fun _ => b) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := by simp))
  rw [intervalIntegral.integral_of_le (hl.trans hr).le,
    ← integral_indicator measurableSet_Ioc, e,
    integral_add (h.adm.map φ).integrable hi,
    integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hl.le), ← h.adm.fd_map]
  change d.fd u + (0 - l) * b = d.fd u - l * b
  ring

def strikes (Q : H.Prize) (D : Form v) (u : F H.L) : Set ℝ :=
  {t | Stable Q D t (cut u t)}

lemma grid (h : Fit Q D u) (c : FChain H.L) {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (hlo : cut u l = ⊤) (hhi : cut u r = ⊥)
    (hls : l ∈ strikes Q D u) (hrs : r ∈ strikes Q D u)
    (hc : ∀ i, c.hi i = ⊤ ∨ ∃ t ∈ strikes Q D u, c.hi i = cut u t) :
    ∃ Z : Grid c.ι l r, (∀ i, cut u (Z.lo i) = c.hi i) ∧
      (∀ i, cut u (Z.hi i) = c.lo i) ∧
      Pulse.Stream.Output Q D Z (cut u) (H.data.fd u) := by
  let T := strikes Q D u
  have hlr := (hl.trans hr).le
  let R (x : H.L) := ∃ t ∈ T, x = cut u t
  have sel (x : H.L) : ∃ t,
      (x = ⊤ → t = l) ∧ (x = ⊥ → t = r) ∧
      (R x → t ∈ Set.Icc l r ∧ t ∈ T ∧ cut u t = x) := by
    rcases eq_or_ne x ⊤ with rfl | xt
    · exact ⟨l, fun _ => rfl, fun e => (H.bot_ne_top h.best.toBasic e.symm).elim,
        fun _ => ⟨⟨le_rfl, hlr⟩, hls, hlo⟩⟩
    rcases eq_or_ne x ⊥ with rfl | xb
    · exact ⟨r, fun e => (xt e).elim, fun _ => rfl, fun _ => ⟨⟨hlr, le_rfl⟩, hrs, hhi⟩⟩
    simp only [xt, xb, IsEmpty.forall_iff, true_and]
    by_cases hx : R x
    · obtain ⟨t, ht, rfl⟩ := hx
      refine ⟨t, fun _ => ⟨⟨?_, ?_⟩, ht, rfl⟩⟩
      · by_contra! e
        exact xt (top_le_iff.mp (hlo.symm.trans_le (antitone_cut u e.le)))
      · by_contra! e
        exact xb (le_bot_iff.mp ((antitone_cut u e.le).trans_eq hhi))
    · exact ⟨l, fun e => (hx e).elim⟩
  choose t tt tb ht using sel
  have upper (i) : R (c.hi i) := by
    rcases hc i with e | he
    · exact ⟨l, hls, e.trans hlo.symm⟩
    · exact he
  have lower (i) : R (c.lo i) := by
    by_cases e : c.lo i = ⊥
    · exact ⟨r, hrs, e.trans hhi.symm⟩
    obtain ⟨j, _, hj⟩ := c.witness_lo e
    rw [hj]
    exact upper j
  have up i := ht _ (upper i)
  have dn i := ht _ (lower i)
  let Z : Grid c.ι l r := {
    lo i := t (c.hi i)
    hi i := t (c.lo i)
    le i := by
      by_contra! e
      have ha := antitone_cut u e.le
      rw [(up i).2.2, (dn i).2.2] at ha
      exact e.ne (congrArg t (le_antisymm (c.le i) ha))
    lo_mem i := (up i).1
    hi_mem i := (dn i).1
    telesc f := by simpa only [tt _ rfl, tb _ rfl] using c.telesc (fun x => f (t x))
  }
  exact ⟨Z, fun i => (up i).2.2, fun i => (dn i).2.2,
    h.stable, fun i => (up i).2.1, fun i => (dn i).2.1, integral h l r hl hr hlo hhi⟩

lemma chain (pulse : Pulsates H) (h : Fit Q D u) (c : FChain H.L)
    (hc : ∀ i, c.hi i = ⊤ ∨ ∃ t ∈ strikes Q D u, c.hi i = cut u t)
    {b : B} (w : c.ι → v b → ℝ) (y : v b → ℝ) :
    (Form.sq v b y).dot Q.degree + O.euler D (Form.sq v b y) +
      (∑ i, bonus D (w i) y (c.mass i • H.data.means c i) (c.mass i)) ≤
      (Form.sq v b y).dot (H.data.fd u) := by
  obtain ⟨K, _, make⟩ := pulse
  have dense : Dense (strikes Q D u) := Measure.dense_of_ae h.stable
  obtain ⟨l, hls, hlo⟩ := dense.exists_lt
    (min 0 (min (Q.b - K * D.dot 1) (Q.b - D.dot O.ceiling)))
  obtain ⟨r, hrs, hhi⟩ := dense.exists_gt
    (max 0 (max (Q.b + Q.size + K * D.dot 1) (Q.b + Q.size + D.dot O.ceiling)))
  simp only [lt_min_iff] at hlo
  simp only [max_lt_iff] at hhi
  have cov : Covers K Q.toWeights D l r := ⟨hlo.2.1, hhi.2.1, hlo.1, hhi.1⟩
  obtain ⟨Z, le, re, out⟩ := grid h c hlo.1 hhi.1 (h.low hlo.2.2) (h.high hhi.2.2) hls hrs hc
  have ex := make Q D h.pd cov b
  have : Nonempty (Pulse v b) := ⟨(ex 1 zero_lt_one).choose⟩
  choose! p laws using ex
  let S : Pulse.Stream Q D l r b := ⟨p, laws _, h.best, h.pd, cov.lt.le⟩
  have z := S.chain out w y
  unfold Pulse.Stream.gain at z
  simp_rw [le, re] at z
  simp_rw [H.data.mass_smul_means]
  exact z

lemma boost (b : B) (x y : v b → ℝ) (m : Form v) {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) :
    ∃ w : v b → ℝ, r * ((Form.xy v b x y).dot m)^2 ≤
      bonus (Form.sq v b x + ε • 1) w y (r • m) r := by
  let D := Form.sq v b x + ε • 1
  let z := (Form.xy v b x y).dot m
  let a := x ⬝ᵥ x + ε
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ha : 0 < a := add_pos_of_nonneg_of_pos hx he
  have eig : (D b).mat.mulVec x = a • x := by
    simp only [D, a, Form.add_apply, Form.smul_apply, Form.one_apply, Form.sq_eq,
      Form.single_same, SymMat.mat_add, SymMat.mat_smul, SymMat.mat_one, SymMat.mat_sq,
      Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      add_smul]
    congr 1
    ext i
    exact mul_comm _ _
  let w := (z / a) • x
  have hw : (D b).mat.mulVec w = z • x := by
    unfold w; rw [Matrix.mulVec_smul, eig, smul_smul, div_mul_cancel₀ _ ha.ne']
  have ev : D.ev b w w ≤ z^2 := by
    rw [Form.ev_eq, SymMat.ev_eq, hw, dotProduct_smul]
    unfold w
    rw [smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ ha, ← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (sq_nonneg z)
  refine ⟨w, ?_⟩
  change r * z^2 ≤ bonus D w y (r • m) r
  rw [bonus, hw]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  unfold z at *
  linear_combination mul_le_mul_of_nonneg_right ev hr

lemma boost_probe (p q : Probe v) (m : Form v) {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε)
    (hκ : ∀ b, B.κ b = 1) :
    ∃ w : v q.idx → ℝ, p.k q * (r * ((p.xy q).dot m)^2) ≤
      bonus (p.sq + ε • 1) w q.vec (r • m) r := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  rcases eq_or_ne i j with rfl | hn
  · simpa only [Probe.mk_xy, Probe.mk_k, Probe.mk_sq, hκ, one_mul] using boost i x y m hr he
  · refine ⟨0, ?_⟩
    simp [Probe.k, hn, bonus]

public theorem bound (g : H.Best) (pulse : Pulsates H) (ho : Optimizes H.data) :
    H.data.ThresholdBound O.euler := by
  intro p ε he D f hf δ hd
  obtain ⟨Q, hq, eq⟩ := flag_prize g hf
  refine ⟨f, Q.degree, by simpa, by simpa [eq], ?_⟩
  intro u q
  have hD : D.PD := (Form.pd_one.smul he).add' p.sq_nonneg
  have h : Fit Q D u := fit g ho hD hq
  refine ⟨strikes Q D u, Measure.dense_of_ae h.stable, ?_⟩
  intro c hc
  have hn (i) : 0 ≤ c.mass i := sub_nonneg.mpr (len_mono (c.le i))
  choose w hw using fun i => boost_probe p q (H.data.means c i) (hn i) he g.kappa
  rw [Finset.mul_sum]
  exact (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hw i))).trans
    (chain pulse h c hc w q.vec)

end Threshold
end OAI.NumberTheory.BSD.RADCOM.Orchard
