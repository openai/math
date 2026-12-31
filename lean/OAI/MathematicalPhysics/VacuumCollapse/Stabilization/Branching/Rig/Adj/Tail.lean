module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Fare
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Tails, separated interactions and graph recovery
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Rig.Zoom SmoothBranching.Rig.Spaces SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Micro SmoothBranching.Gauge MeasureTheory

lemma Firm.sub {u v : Vec} (hu : Firm u) (hv : Firm v) : Firm (u-v) :=
  ⟨hu.per.sub hv.per, hu.cd.sub hv.cd⟩

lemma Op.run_cut {u v : Vec} (P : Adj.Op) (hu : Firm u) (hv : Firm v) :
    P.run (u-v) = P.run u - P.run v :=
  funext fun _ => P.run_sub hu.cd.contDiffAt hv.cd.contDiffAt

structure Mobile (P : Adj.Op) : Prop where
  flip {v : Vec} : Firm v → ∃ w : Vec, FieldOK w ∧
    ∀ u, Firm u → tp v (P.run u) = tp w u

section
open SmoothBranching.Extensions SmoothBranching.Rig.Adj.Extensions

variable {u v : Vec}

lemma pd_tp (hu : TPer u) (hv : TPer v) (hc : ContDiff ℝ 1 u) (hd : ContDiff ℝ 1 v) (i) :
    tp u (pd i v) = -tp (pd i u) v := by
  let L : CV →L[ℝ] CV →L[ℝ] ℝ := innerSL ℝ
  let f := fun x => L (u x) (v x)
  have h : TPer f := fun x k => by dsimp only [f]; rw [hu, hv]
  have g : ContDiff ℝ 1 f := (L.contDiff.comp hc).clm_apply hd
  have q : pd i f = (fun x => ⟪pd i u x, v x⟫) + (fun x => ⟪u x, pd i v x⟫) :=
    funext fun x => pd_bilinear L (hc.differentiable one_ne_zero x)
      (hd.differentiable one_ne_zero x)
  rw [eq_neg_iff_add_eq_zero, add_comm, tp_def, tp_def, ←map_add, ←q, mint_eq, h.integral_pd g]
  exact (g.pd (m:=0) i le_rfl).continuous.continuousOn.integrableOn_compact isCompact_Icc

lemma FieldOK.neg (h : FieldOK u) : FieldOK (-u) := h.comp continuous_neg

lemma Firm.pds_flip (hu : Firm u) (w : Wd) :
    ∃ z, FieldOK z ∧ ∀ v, Firm v → tp u (pds w.l v) = tp z v := by
  have c := hu.cd.of_le (show 1 ≤ 2 by decide)
  induction w using Wd.split with
  | nil => exact ⟨u, hu.ok, fun _ _ => by simp [Wd.l]⟩
  | one i =>
    refine ⟨-pd i u, FieldOK.neg ⟨hu.per.pd i, (hu.cd.pd (m:=1) i le_rfl).continuous⟩, fun v hv => ?_⟩
    simp [Wd.l, pds_cons, pd_tp hu.per hv.per c (hv.cd.of_le (by decide))]
  | two i j =>
    have d : ContDiff ℝ 1 (pd i u) := hu.cd.pd i le_rfl
    have p := hu.per.pd i
    refine ⟨pd j (pd i u), ⟨p.pd j, (d.pd (m:=0) j le_rfl).continuous⟩, fun v hv => ?_⟩
    simp only [Wd.l, pds_cons, pds_nil]
    rw [pd_tp hu.per (hv.per.pd j) c (hv.cd.pd j le_rfl),
      pd_tp p hv.per d (hv.cd.of_le (by decide)), neg_neg]

lemma Op.run_sum_post (P : Adj.Op) (u : Vec) : P.run u = -∑ w, post (P.c w) (pds w.l u) := by
  ext; simp [post, Op.run]

lemma Solid.mobile {P : Adj.Op} (h : Solid P) (hc : ∀ w, ContDiff ℝ 2 (P.c w)) :
    Mobile P where
  flip {v} hv := by
    have g (w : Wd) : Firm (post (fun x => star (P.c w x)) v) :=
      ⟨(((h.coeff w).comp continuous_star).post hv.ok).per,
       ((starL' ℝ).contDiff.comp (hc w)).cm hv.cd⟩
    choose z hz e using fun w => (g w).pds_flip w
    refine ⟨-∑ w, z w, (FieldOK.sum fun w _ => hz w).neg, fun u hu => ?_⟩
    rw [P.run_sum_post, map_neg, map_sum, map_neg, map_sum]
    simp [tp_post, e _ u hu]

end

def Heard (f : Vec → ℝ) : Prop :=
  ∃ z, FieldOK z ∧ ∀ u, Firm u → f u = tp z u

lemma Heard.tp {z : Vec} (hz : FieldOK z) : Heard (Adj.tp z) := ⟨z, hz, fun _ _ => rfl⟩

lemma Mobile.heard {P} (h : Mobile P) {v} (hv : Firm v) :
    Heard (fun u => tp v (P.run u)) := h.flip hv

def scraps (k : ℝ) (u : Vec) := u - Q k u
def wideGate (k : ℝ) := 2^66 ≤ k
def apart (k j : ℝ) := 2^40 * min k j ≤ max k j

section
variable {u : Vec} {k j : ℝ}

lemma wideGate.one (p : wideGate k) : 1 ≤ k := le_trans (by norm_num) p

lemma Firm.scraps (hu : Firm u) (p : 1 ≤ k) : Firm (scraps k u) :=
  hu.sub (Q_band hu.ok p).firm

lemma Heard.scraps {f} (h : Heard f) (p : 1 ≤ k) : Heard (fun u => f (scraps k u)) := by
  obtain ⟨z, hz, e⟩ := h
  refine ⟨z-Q k z, hz.sub (Q_ok hz p), fun u hu => ?_⟩
  refine (e _ (hu.scraps p)).trans ?_
  unfold Adj.scraps Q
  rw [map_sub, (crest_nice (one_pos.trans_le p)).adj hz hu.ok, map_sub, LinearMap.sub_apply]

lemma scraps_band (p : 1 ≤ k) (hu : Band 3 j u) : Band 3 j (scraps k u) := by
  refine hu.sub (harmonic_band (Q_ok hu.ok p) ?_)
  intro q g
  rw [Q, (crest_nice (one_pos.trans_le p)).harmonic hu.ok, band_harmonic hu g, smul_zero]

lemma scraps_zero (p : wideGate k) (hu : Band 3 j u) (h : ¬ apart k j) :
    scraps k u = 0 := by
  refine sub_eq_zero.mpr (harmonic_ext hu.ok (Q_ok hu.ok p.one) ?_)
  intro q
  rw [Q, (crest_nice (one_pos.trans_le p.one)).harmonic hu.ok]
  by_cases g : freq q ∈ shelf 3 j
  · have i : freq q ∈ shelf Qc k := by
      unfold apart at h
      unfold Qc
      rcases g with ⟨a, b⟩
      rcases le_total k j with e | e
      · rw [min_eq_left e, max_eq_right e] at h; constructor <;> linarith [p.one]
      · rw [min_eq_right e, max_eq_left e] at h; constructor <;> linarith [p.one]
    have e : shape crest k (freq q) = 1 :=
      (collar_on (by norm_num [Qc]) (le_trans (by norm_num [Qc]) p) i).eq_of_nhds
    rw [e, one_smul]
  · rw [band_harmonic hu g, smul_zero]

lemma apart_left (h : apart k j) :
    ((8*64)^2*j ≤ k ∨ (8*64)^2*k ≤ j) := by
  unfold apart at h
  rcases le_total k j with e | e
  · rw [min_eq_left e, max_eq_right e] at h; right; linarith
  · rw [min_eq_right e, max_eq_left e] at h; left; linarith

lemma apart_unit (p : wideGate k) : apart k 1 := by
  unfold apart
  rw [min_eq_right p.one, max_eq_left p.one]
  exact le_trans (by norm_num) p

end

section

variable [Zoom] [TorAPI] {u : Hy Vec} {f : Hy (Vec → ℝ)}
    (hu : Ev (Firm u)) (hf : Ev (Heard f))

include hu hf

lemma full_select : ∃ j : Hy ℝ, Ev (1 ≤ j) ∧
    f u ≲[subp] logFee j^2 * f (dyad j u) := by
  obtain ⟨z, h⟩ := ev_exists.mp hf
  have hz := h.mono (·.1)
  have ad : Ev (Admits (fun v => |tp z v|)) := by
    refine admits_bound ?_ (b:=subp) (A:=mass 1 z) ?_
    · simp only [←Real.norm_eq_abs]
      exact .of_forall (.of_linear (fun _ _ _ _ => map_add ..) (fun _ _ _ => map_smul ..))
    · intro v hv
      ugrow [tp_plain hz hv]
  obtain ⟨j, p, b⟩ := select_dyad (hu.mono (·.per)) (hu.mono (·.ok.cont)) ad
  have q := p.mono Dyadic.one_le
  have e : Ev (f u = tp z u ∧ f (dyad j u) = tp z (dyad j u)) := by
    filter_upwards [hu, h, q] with _ g i t
    exact ⟨i.2 _ g, i.2 _ (dyad_band g.ok t).firm⟩
  exact ⟨j, q, by ugrow [b, e]⟩

lemma scraps_select {k : Hy ℝ} (p : Ev (wideGate k)) :
    ∃ j : Hy ℝ, Ev (1 ≤ j) ∧ Ev (apart k j) ∧
      f (scraps k u) ≲[subp] logFee j^2 * f (scraps k (dyad j u)) := by
  obtain ⟨j, q, b⟩ := full_select hu ((hf.and p).mono fun e => e.1.scraps e.2.one)
  by_cases g : Ev (apart k j)
  · exact ⟨j, q, g, b⟩
  · refine ⟨1, .of_forall le_rfl, p.mono apart_unit, ?_⟩
    have e : Ev (f (scraps k (dyad j u)) = 0) := by
      filter_upwards [ev_not.mpr g, p, q, hu, hf] with _ x y z h w
      obtain ⟨a, _, i⟩ := w
      have t := dyad_band h.ok z
      rw [i _ (t.firm.scraps y.one), scraps_zero y t x, map_zero]
    ugrow [b, e]

end

lemma Packet.scraps [Zoom] [TorAPI] {g : Hy Coeff} {j k A : Hy ℝ} {v : Hy Vec}
    (h : Packet g 3 j A v) (hg : Macro g⁻¹) (p : Ev (wideGate k)) :
    Packet g 3 j A (scraps k v) where
  band := (h.band.and p).mono fun e => scraps_band e.2.one e.1
  graph := by
    have e := p.mono (show ∀ [UIdx], wideGate k → 2^64 < k from
      fun q => lt_of_lt_of_le (by norm_num) q)
    have t : EvValid (Xt (E:=CV) g⁻¹ 1) := .of_forall xt_valid
    refine t.sub h.graph ?_
    refine GBound.congr ?_ ((h.ok.and e).mono fun f => (Qsum f.1 f.2).symm)
    refine t.sum fun i hi => ?_
    simpa using dyad_xt h.graph hg Moderate.one (e.mono fun q => (halo_one q hi).le)

section

variable [Zoom] [TorAPI] {k j : Hy ℝ} {u v : Hy Vec}

omit [Zoom] [TorAPI] in
lemma widen64 {C : ℝ} (c1 : 1 ≤ C) (hc : C ≤ 64) (hk : Ev (1 ≤ k)) (hu : Ev (Band C k u)) :
    Ev (Band 64 k u) :=
  (hu.and hk).mono fun e => e.1.mono (zero_le_one.trans e.2) (one_pos.trans_le c1) hc

namespace Hull

variable {P : Hy Adj.Op} (h : Hull P)

include h

omit [TorAPI] in
lemma mobile : Ev (Mobile P) :=
  (h.solid.and (show Ev (∀ w, ContDiff ℝ 2 (P.c w)) from
    eventually_all.mpr fun w => (h.mac w).cd 2)).mono fun e => e.1.mobile e.2

lemma rapid (hk : Ev (1 ≤ k)) (hj : Ev (1 ≤ j)) (s : Split 64 k j)
    (hu : Ev (Band 64 k u)) (hv : Ev (Band 64 j v)) (n : ℕ) :
    tp u (P.run v) ≲[subp] Adj.mass 1 u * Adj.mass 1 v / (k+j)^n := by
  simp only [Op.run_sum_post, map_neg, map_sum, ← Finset.sum_neg_distrib]
  refine cost_sum fun w _ => ?_
  have t := hv.mono fun e => bands.band_pds e w.l
  have p : (1:ℝ) ≤ 64 := by norm_num
  have a := offdiag_post hk hj s p hu t (h.mac w) (n+2)
  have b := pds_mass (Temper.one subp (show Ev (0 < j) by ugrow [hj])) p hv w.l
  simp only [pow_add] at a
  have pos : Ev (0 < (k+j)^n) := (hk.and hj).mono fun e => pow_pos
    (add_pos (one_pos.trans_le e.1) (one_pos.trans_le e.2)) n
  change Adj.mass 1 _ ≲[subp] j^w.len * _ at b
  ugrow [hk, hj, a, b, pos, show Ev (1 ≤ j^w.len ∧ j^w.len ≤ j^2) from
    hj.mono fun e => ⟨one_le_pow₀ e, pow_le_pow_right₀ e w.len_le⟩]

end Hull

omit [TorAPI] in
lemma mass_scraps (hk : Ev (wideGate k)) (hu : Ev (FieldOK u)) :
    mass 1 (scraps k u) ≲[subp] mass 1 u := by
  have q := crest_good.tune subp (hk.mono fun e => one_pos.trans_le e.one)
  have a : Ev (FieldOK (Q k u)) := q.ok hu
  apply (Mass.plain ((hu.and a).mono fun e => e.1.sub e.2)).mp
  exact EvValid.sub (.of_forall L_valid) ((Mass.plain hu).mpr (by ugrow []))
    ((Mass.plain a).mpr (q.plain hu))

structure Growth (u : Hy Vec) : Prop where
  firm : Ev (Firm u)
  some : ∃ n : ℕ, ∀ j : Hy ℝ, Ev (1 ≤ j) → mass 1 (dyad j u) ≲[poly] j^n

omit [Zoom] [TorAPI] in
lemma log_cost (hj : Ev (1 ≤ j)) : logFee j ≲ j := by
  suffices h : Ev (1 ≤ logFee j ∧ logFee j ≤ j) by ugrow [h]
  refine hj.mono fun e => ⟨one_le_logFee e, ?_⟩
  have i := Real.log_le_sub_one_of_pos (one_pos.trans_le e)
  unfold logFee
  linarith

lemma Growth.tail (g : Growth u) (p : Ev (wideGate k))
    {A : Hy ℝ} {f : Hy (Vec → ℝ)} (hf : Ev (Heard f))
    (h : ∀ (j : Hy ℝ) (w : Hy Vec), Ev (1 ≤ j) → Split 64 k j →
      Ev (Band 64 j w) → ∀ n : ℕ, f w ≲[subp] A * mass 1 w/(k+j)^n) :
    f (scraps k u) ≲[poly] A/k := by
  obtain ⟨n, b⟩ := g.some
  obtain ⟨j, q, t, e⟩ := scraps_select g.firm hf p
  have l := (q.and g.firm).mono fun z => dyad_band z.2.ok z.1
  have s := (l.and p).mono fun z => scraps_band z.2.one z.1
  have m := h j _ q (ev_or.mp (t.mono apart_left))
    (widen64 (by norm_num) (by norm_num) q s) (n+3)
  simp only [pow_add] at m
  have kp := p.mono wideGate.one
  have i : Ev (1 ≤ j^n ∧ j^n ≤ (k+j)^n) :=
    (q.and kp).mono fun z => ⟨one_le_pow₀ z.1, pow_le_pow_left₀ (zero_le_one.trans z.1)
      (le_add_of_nonneg_left (zero_le_one.trans z.2)) n⟩
  ugrow [kp, q, i, m, b j q, mass_scraps p (l.mono Spaces.Band.ok), e, log_cost q, subp_poly]

lemma Growth.tail_src (g : Growth u) {P : Hy Adj.Op} (h : Hull P)
    (p : Ev (wideGate k)) (hv : Ev (Band 64 k v)) :
    tp v (P.run (scraps k u)) ≲[poly] mass 1 v/k :=
  g.tail p ((h.mobile.and hv).mono fun e => e.1.heard e.2.firm)
    fun _ _ q s b => h.rapid (p.mono wideGate.one) q s hv b

lemma Growth.tail_test (g : Growth u) {P : Hy Adj.Op} (h : Hull P)
    (p : Ev (wideGate k)) (hv : Ev (Band 64 k v)) :
    tp (P.run v) (scraps k u) ≲[poly] mass 1 v/k := by
  apply g.tail p ((h.solid.and hv).mono fun e => Heard.tp (e.1.run e.2.firm))
  intro j w q s b n
  have f := h.rapid q (p.mono wideGate.one) (Or.symm s) b hv n
  have eq : Ev ((j+k)^n = (k+j)^n ∧ tp w (P.run v) = tp (P.run v) w) :=
    .of_forall ⟨congrArg (· ^ n) (add_comm ..), tp_comm ..⟩
  ugrow [f, eq]

end

def shade := wrapFun (spotMask : Weight)

lemma shade_cd : ContDiff ℝ ∞ shade := mask_spotMask.short.contDiff_wrap mask_spotMask.smooth
lemma shade_ok : FieldOK shade := ⟨tPer_wrapFun _, shade_cd.continuous⟩

lemma shade_spot (z : Sheets) (i : ℤ) :
    spot i (mix z) = veil shade (Z z i) := by
  funext x
  suffices e : spotIn (wrap x) = shade x * outerDen (wrap x) by
    unfold spot Z Cyl.look
    exact (congrArg (· • mix z (dy i (wrap x))) e).trans (mul_smul ..)
  unfold spotIn shade wrapFun outerDen
  by_cases h : spotMask (wrap x) = 0
  · simp [h]
  have hx : wrap x ∈ heart := mem_spotBand.mp (support_spotMask h)
  rw [(outer_cut.on_ (heart_inside hx)).eq_of_nhds, one_mul]
  congr 1
  unfold den cylDens
  rw [Real.sqrt_inv, show rad (wrap x)^4 = (rad (wrap x)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _), inv_pow]

def sun (a : Coeff) : Adj.Op :=
  ⟨fun w x => shade x • (sea a).c w x⟩

lemma sun_eq (a) (v : Vec) : (sun a).run v = veil shade (wave a v) := by
  funext x
  rw [wave_eq]
  simp [Op.run, sun, veil, Finset.smul_sum]

lemma sun_sym (a) (z : Phase) :
    (sun a).sym z = shade z.1 • (sea a).sym z := by
  simp only [Op.sym, sun, smul_neg, Finset.smul_sum]
  simp_rw [smul_comm (shade z.1)]

open SmoothBranching.WJ SmoothBranching.EAlg

lemma sea_lead {d : Profile} {z : Phase} {a : Coeff}
    (e : a z.1 = (EAlg.mat (d.g z.1))⁻¹) :
    (sea a).lead z = d.p z • 1 := by
  rw [Op.lead_eq]
  simp only [sea, Profile.p, quadChar, ←e, Matrix.mulVec, dotProduct]
  simp only [Ix4]
  cm_ring

def seed (d : Profile) (z : Phase) : CM := spotMask z.1 • d.V z

lemma center_seed (d : Profile) : Centered (seed d) := by
  intro z hz
  have e : spotMask z.1 = 0 :=
    by_contradiction fun n => hz (mem_spotBand.mp (support_spotMask n))
  simp [seed, e]

def dust (d : Profile) (a : Coeff) (z : Phase) : CM :=
  (d.P.low z * seed d z + cap d.P.sym (seed d) z)
    - spotMask z.1 • (sea a).low z

lemma cap_center {A : Code} (h : Centered A) (B : Code) : Centered (cap B A) := by
  intro z hz
  have e (i) := (h.dx i) _ hz
  have g (i j) := ((h.dx j).dx i) _ hz
  simp [cap, oneTerm, twoTerm, e, g]

lemma center_dust (d : Profile) (a : Coeff) : Centered (dust d a) := by
  intro z hz
  have e : spotMask z.1 = 0 :=
    by_contradiction fun n => hz (mem_spotBand.mp (support_spotMask n))
  simp [dust, center_seed d z hz, cap_center (center_seed d) _ z hz, e]

def rudder (d : Profile) (k : ℝ) := roll (seed d) (collar 8) k
def rust (d : Profile) (a : Coeff) (k : ℝ) := roll (dust d a) (collar 8) k

lemma rudder_off (d : Profile) (k : ℝ) (v : Adj.Vec) {x} (hx : wrap x ∉ heart) :
    paint (rudder d k) v x = 0 :=
  paint_off (fun ξ => by simp [rudder, roll, center_seed d (wrap x, ξ) hx]) v

structure Steers (d : Profile) (a : Coeff) : Prop where
  periodic : Recur (sea a).sym
  agree {x} : x ∈ heart → a x = (EAlg.mat (d.g x))⁻¹
  factor {z : Phase} : z.1 ∈ heart → z.2 ≠ 0 → d.P.lead z * d.V z = d.p z • 1

namespace Steers

variable {d : Profile} {a : Coeff} (h : Steers d a)
include h

lemma dust_eq {z : Phase} (hne : z.2 ≠ 0) :
    Adj.sharp d.P.sym (seed d) z - spotMask z.1 • (sea a).sym z =
      dust d a z := by
  have e : d.P.lead z * seed d z = spotMask z.1 • (sea a).lead z := by
    unfold seed
    by_cases n : spotMask z.1 = 0
    · simp [n]
    have hz := mem_spotBand.mp (support_spotMask n)
    rw [mul_smul_comm, h.factor hz hne, sea_lead (h.agree hz)]
  unfold Adj.sharp dust
  rw [← d.P.plus_low z, ← (sea a).plus_low z, add_mul, e, smul_add]
  abel

lemma identify {k : ℝ} (g : 40 ≤ k) {ξ} (s : ξ ∈ shelf 4 k) (x) :
    Adj.sharp d.P.sym (rudder d k) (x, ξ) - (sun a).sym (x, ξ) = rust d a k (x, ξ) := by
  have hn : ξ ≠ 0 := by
    rintro rfl
    have e := s.1
    rw [brk_zero] at e
    linarith
  have y : ξ ∈ shelf 8 k := shelf_mono (by linarith) (by norm_num) (by norm_num) s
  have e := collar_on (by norm_num) (by linarith) y
  unfold rudder
  rw [← ((Recur.of_P d).sharp (recur_roll _ _ _)).wrap_eq,
    sharp_congr_x (((center_seed d).trim.roll_same e x).comp_tendsto
      ((continuous_id.prodMk continuous_const).tendsto _)),
    sun_sym, ← h.periodic.wrap_eq]
  simpa [rust, roll, shade, wrapFun, e.eq_of_nhds] using h.dust_eq (z:=(wrap x, ξ)) hn

lemma lift {k : ℝ} (g : 40 ≤ k)
    (hc : Ready 90 (rudder d k)) (he : Ready 90 (rust d a k))
    {v : Adj.Vec} (hv : Band 4 k v) :
    d.P.run (paint (rudder d k) v) - (sun a).run v = paint (rust d a k) v :=
  ((hc.plays.left (fun _ => (hc.cd.of_le (by decide)).comp
      (contDiff_id.prodMk contDiff_const)) d.P).sub (Plays.run (sun a))).eq he.plays hv.built
    fun x _ s => h.identify g s x

end Steers

section

variable [Zoom]

lemma shade_mac : MacField shade := stock shade_ok.per shade_cd

lemma hull_sun {a : Hy Coeff} (h : MacField a) : Hull (sun a) where
  mac w :=
    let m := (hull_sea h).mac w
    ⟨(mac_ok m).mono fun e => (shade_ok.smul e).per,
     fun x => ((shade_mac.jet x).smul (m.jet x)).mono (by ugrow [])⟩

lemma Hull.recur {P : Hy Adj.Op} (h : Hull P) : Ev (Recur P.sym) := by
  filter_upwards [h.solid] with _ g
  intro ξ x k
  simp only [Op.sym, (g.coeff _).per x k]

lemma trivial_lane {g : Hy Coeff} (hg : GoodTor g) (ha : Macro g⁻¹)
    {k : Hy ℝ} (hk : Ev (40 ≤ k)) : Lane g 1 k 1 := by
  refine ⟨Temper.one _ (by ugrow [hk]), ?_, hg, ha, hk, by ugrow [hk]⟩
  have t := sliceMax_mem (continuous_const (y:=√(1:ℝ)) (X:=X4))
  obtain ⟨r, t⟩ := t
  exact ⟨r, .of_forall t, by ugrow []⟩

section

variable {k : Hy ℝ} {z : Hy Phase}

lemma SJ.scale_one {n} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Hy E} {f : Hy (E → F)} (h : JetAt subp n 1 f x) :
    SJ subp n (sc 1) x 1 f :=
  SJ.sc_macro h (.of_forall one_ne_zero) (by ugrow [])

lemma Node.mask (q : Node k z) :
    SJ subp 100 (sc2 1 k) z 1 (fun y => spotMask y.1) :=
  (SJ.scale_one (.of_compact (ring_compact ..)
    (fun _ _ => (mask_spotMask.smooth.of_le (by decide)).contDiffAt) q.x)).of_fst

lemma Hull.sjs {P : Hy Adj.Op} (h : Hull P) (q : Node k z) (p : Ev (1 ≤ k)) :
    SJ subp 100 (sc2 1 k) z (k^2) P.sym ∧ SJ subp 100 (sc2 1 k) z k P.low := by
  have e : ‖z.2‖ ≲[subp] k := by ugrow [q.ξ]
  have c w := SJ.scale_one ((h.mac w).jet z.1 100)
  refine ⟨sj_sym q.kne e (fun w => (c w).mono ?_), sj_low q.kne e (fun w l => (c w).mono ?_)⟩
  · ugrow [p, show Ev (1 ≤ k^w.len ∧ k^w.len ≤ k^2) from
      p.mono fun t => ⟨one_le_pow₀ t, pow_le_pow_right₀ t w.len_le⟩]
  · have ll : w.len ≤ 1 := by omega
    ugrow [p, show Ev (1 ≤ k^w.len ∧ k^w.len ≤ k^1) from
      p.mono fun t => ⟨one_le_pow₀ t, pow_le_pow_right₀ t ll⟩]

lemma center_ledger {A : Hy Code} {m : Hy ℝ}
    (p : Ev (0 < k)) (c : Ev (Centered A))
    (g : ∀ z : Hy Phase, Node k z → SJ subp 95 (sc2 1 k) z m A) :
    Ledger subp 1 k 95 1 m (roll A (collar 8) k) := by
  refine roll_ledger p (.of_forall one_pos) (.of_forall (.const _))
    (collar_good (by norm_num)) (c.mono Centered.trim) ?_
  intro z e
  simp only [Pi.one_apply, mul_one]
  by_cases x : Ev (z.1 ∈ heart)
  · exact g z ⟨x.mono (fun y => heart_ann y), e, p⟩
  · exact SJ.zero.congr ((c.and (ev_not.mpr x)).mono fun t => t.1.off t.2)

end

variable [Depth]

/-- The smooth escape data, aligned with the metric for packet norms. -/
structure Chart (d : Hy Profile) (g : Hy Coeff) : Prop where
  mild : Sound .mild d
  gravity : Ev (GravityData d.g d.B)
  hull : Hull d.P
  good : GoodTor g
  inv : Macro g⁻¹
  agree : Ev (∀ x ∈ heart, g x = EAlg.mat (d.g x))

namespace Chart

variable [Early] [Slow] {d : Hy Profile} {g : Hy Coeff} (h : Chart d g)
    {k : Hy ℝ}
include h

omit [Slow] in
lemma steers : Ev (Steers d g⁻¹) := by
  have f : Ev (∀ x ∈ ann, Lor (d.g x) ∧ (d.B x).Pos) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun x => (h.mild.lor_g x).and (h.mild.block_pos x)
  filter_upwards [h.agree, f, (hull_sea h.inv.toMacField).recur] with _ a b r
  refine ⟨r, fun hx => congrArg Inv.inv (a _ hx), fun {z} hx hn => ?_⟩
  obtain ⟨u, v⟩ := b z.1 (heart_ann hx)
  exact (factor ((ann_norm (heart_ann hx)).le.trans (by norm_num))
    (inner_cut.on_ hx).eq_of_nhds u v hn).2

lemma seed_sj {z : Hy Phase} (q : Node k z) :
    SJ subp 100 (sc2 1 k) z 1 (seed d) :=
  (q.mask.smul (((h.mild.V_sj q).lower (m:=100)).mono_budget mac_subp)).mono (by ugrow [])

lemma ticket (p : Ev (0 < k)) :
    Ticket 1 1 k 1 1 (rudder d k) := by
  have t := center_ledger p (.of_forall (center_seed d))
    (fun _ q => (h.seed_sj q).lower)
  exact ⟨by ugrow [], t.lower, fun i => (t.dx i (j:=90)).mono (by ugrow [])⟩

lemma cost (p : Ev (1 ≤ k)) :
    Ledger subp 1 k 95 1 k (rust d g⁻¹ k) := by
  refine center_ledger (p.mono (one_pos.trans_le ·))
    (.of_forall (center_dust _ _)) ?_
  intro z q
  have e := h.seed_sj q
  obtain ⟨s, t⟩ := h.hull.sjs q p
  have l := ((hull_sea h.inv.toMacField).sjs q p).2
  refine SJ.sub (SJ.add (((t.mul e).lower (m:=95)).mono (by ugrow [])) ?_)
    ((((q.mask.smul l).lower (m:=95))).mono (by ugrow []))
  refine (sj_cap (A:=k) (B:=1) (by ugrow [p]) ?_ ?_).mono (by ugrow [])
  · exact fun i => ((s.lower (m:=97)).dv q.kne i).mono (by ugrow [p])
  · exact fun i => ((e.lower (m:=97)).dx (.of_forall one_ne_zero) i).mono (by ugrow [])

variable [TorAPI] [WaveAPI] [Gravity.API]

theorem recover {b : Budget} (sb : subp ≤ b) (bp : b ≤ poly)
    (hp : Ev (0 < k)) (hk : 1 ≺[poly] k)
    {u : Hy Adj.Vec} (hu : Growth u)
    {w : Hy ℝ} (wp : Ev (0 < w)) (small : w ≲[poly] 1)
    (energy : mass 1 (Q k u) ≺[b] (√k*w)⁻¹)
    (test : ∀ y : Hy Adj.Vec, Packet g 64 k (logFee k*w) y →
      tp y (d.P.run (Q k u)) ≺[b] 1)
    {v : Hy Adj.Vec} (hv : Packet g 4 k w v) :
    tp v (wave g⁻¹ (veil shade u)) ≺[b] 1 := by
  have p : Ev (wideGate k) := by unfold wideGate; ugrow [hp, hk]
  have k1 := p.mono wideGate.one
  have k40 : Ev (40 ≤ k) := by ugrow [hp, hk]
  have mv := hv.mass1 k1 (by norm_num)
  have vu : Ev (Firm (veil shade u)) :=
    hu.firm.mono fun t => ⟨(t.ok.veil shade_ok).per,
      (shade_cd.of_le (by decide)).smul t.cd⟩
  let q : Hy Adj.Vec := Q k u
  have e : Ev (tp v (wave g⁻¹ (veil shade u)) =
      tp q ((sun g⁻¹).run v) + tp ((sun g⁻¹).run v) (scraps k u)) := by
    filter_upwards [wave_tp h.inv hv.firm vu] with _ y
    unfold veil at y
    unfold q scraps veil
    rw [←y, tp_rmul, sun_eq, tp_comm (Q k u), map_sub]
    unfold veil
    abel
  suffices t : tp q ((sun g⁻¹).run v) ≺[b] 1 by
    have r := hu.tail_test (hull_sun h.inv.toMacField) p (widen64
      (by norm_num) (by norm_num) k1 hv.band)
    ugrow [t, r, mv, small, k1, hk, bp, e, subp_poly]
  have qb : Ev (Band (8*Qc) k q) :=
    (hu.firm.and k1).mono fun z => Q_band z.1.ok z.2
  let F : Hy Adj.Vec := d.P.run q
  let B : Hy Adj.Vec := paint (rudder d k) v
  have ok : Ev (FieldOK F) :=
    (h.hull.solid.and qb).mono fun z => z.1.run z.2.firm
  have m : mass 1 F ≲[subp] k^2 * mass 1 q :=
    h.hull.mass k1 (Temper.one subp hp) (by norm_num [Qc]) qb
  have qok := qb.mono Spaces.Band.ok
  have t := h.ticket hp
  obtain ⟨y, pack, _, price⟩ := (trivial_lane h.good h.inv k40).purchase hv ok t
  change tp F B ≲[subp] _ at price
  change mass 1 q ≺[b] _ at energy
  have pay : tp F B ≺[b] 1 := by
    have i := test y (by simpa only [one_mul] using pack)
    have eq : Ev (tp y (d.P.run (Q k u)) = tp F y) := .of_forall (tp_comm ..)
    ugrow [m, price, i, eq, mv, energy, k1, wp, sb]
  have expn : Ev (tp F B - tp q ((sun g⁻¹).run v) =
      tp q (paint (rust d g⁻¹ k) v)) := by
    have f := t.cost.firm hv.ok (hv.band.mono Spaces.Band.built)
    filter_upwards [f, t.cost.ready, ((h.cost k1).lower (j:=90)).ready, h.steers,
        k40, hv.band, h.gravity, qb] with _ i c e s hi v' g q'
    have z : tp q (d.P.run B) = tp B F :=
      move g i q'.firm fun _ hx => rudder_off _ _ _ hx
    rw [tp_comm F, ←z, ←map_sub]
    unfold B
    rw [s.lift hi c e v']
  ugrow [expn, pay, (h.cost k1).trail.test (Temper.one subp hp) qok hv.ok,
    sb, energy, mv, k1, wp]

end Chart

end

/-- Difference of differential operators. -/
def gap (P P₀ : Adj.Op) : Adj.Op := ⟨P.c - P₀.c⟩

lemma gap_run (P P₀ : Adj.Op) (u : Adj.Vec) : (gap P P₀).run u = P.run u - P₀.run u := by
  ext
  simp only [Op.run, gap, Pi.sub_apply, CM.sub_apply, Finset.sum_sub_distrib]
  abel

lemma Solid.gap {P P₀} (h : Solid P) (h₀ : Solid P₀) : Solid (gap P P₀) :=
  ⟨fun w => (h.coeff w).sub (h₀.coeff w)⟩

lemma Mobile.gap {P P₀} (h : Mobile P) (h₀ : Mobile P₀) : Mobile (gap P P₀) where
  flip {v} hv := by
    obtain ⟨w, g, e⟩ := h.flip hv
    obtain ⟨w₀, g₀, e₀⟩ := h₀.flip hv
    refine ⟨w-w₀, g.sub g₀, fun u hu => ?_⟩
    rw [gap_run, map_sub, e _ hu, e₀ _ hu, map_sub, LinearMap.sub_apply]

lemma change_scale (η : Weight) (g₀ g : Tensor) (a b : ℝ) (v z : Tensor) :
    changePair η g₀ g (a • v) (b • z) = a*b*changePair η g₀ g v z := by
  rw [changePair, changePair, (gravLin_linear g).smul, (gravLin_linear g₀).smul, ← integral_const_mul]
  congr 1
  ext
  simp only [Pi.smul_apply, ←smul_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

section

variable [Zoom] [Depth]

/-- Control of the gap (rough minus smooth) by the charge hypothesis. -/
def Charged (d : Setup) (g : Hy Coeff) (P : Hy Adj.Op) : Prop :=
  ∀ {k l m n : Hy ℝ} {v z : Hy Adj.Vec}, 1 ≺[poly] k →
    AtomBd g⁻¹ (2*64) k m v 1 → AtomBd g⁻¹ (2*3) l n z 1 →
    ∃ c : Hy ℝ, Charge d k l c ∧ tp v (P.run z) ≲[subp] c

variable {d : Setup} {g : Hy Coeff} {P : Hy Adj.Op}

omit [Zoom] [Depth] in
lemma atom_wide {a : Coeff} {C k m : ℝ} {z : Tensor} (h : Atom a C k m z) (hc : 0 < C)
    (hi : C ≤ 1000) : Atom a 1000 k m z :=
  { h with band := h.band.mono (zero_le_one.trans (h.m1.trans h.mle)) hc hi }

lemma Changes.charged [Gravity.API] (h : Changes d) {i : Hy ℤ}
    (hg : Ev (GravityData (recenter i d.g) (recenter i d.B)))
    (hr : Ev (GravityData (recenter i d.ref) (recenter i d.B))) :
    Charged d (torMet (met d.ref) i)
      (gap (Ptor (recenter i d.g) (recenter i d.B)) (Ptor (recenter i d.ref) (recenter i d.B))) := by
  intro k l m n v z hk hv hz
  let T : Hy (Tensor → Tensor → ℝ) := changePair innerDen (recenter i d.ref) (recenter i d.g)
  let Q : Hy Adj.Op :=
    gap (Ptor (recenter i d.g) (recenter i d.B)) (Ptor (recenter i d.ref) (recenter i d.B))
  let f : Hy (Fin 2 → ℝ) := fun j => T (sheet j v) (sheet j z)
  have e : Ev (tp v (Q.run z) = f 0 + f 1) := by
    filter_upwards [hg, hr, hv.band, hz.band] with _ g r v' z'
    unfold Q
    rw [gap_run, map_sub, pair_change g r v'.ok z'.firm, Fin.sum_univ_two]
  obtain ⟨j, t⟩ : ∃ j : Fin 2, tp v (Q.run z) ≲[subp] f j := by
    by_cases g : f 0 ≲[subp] f 1
    · exact ⟨1, by ugrow [g, e]⟩
    · exact ⟨0, by ugrow [g, e]⟩
  obtain ⟨a, v', ha, hv', ev⟩ := (hv.clm (partMap j)).normalize
  obtain ⟨b, z', hb, hz', ez⟩ := (hz.clm (partMap j)).normalize
  refine ⟨T v' z', h _ innerDen_test i hk
    (hv'.mono fun w => atom_wide w (by norm_num) (by norm_num))
    (hz'.mono fun w => atom_wide w (by norm_num) (by norm_num)), ?_⟩
  refine t.trans ?_
  have x : Ev (f j = a*b*T v' z') := by
    filter_upwards [ev, ez] with _ ia ib
    change T (partMap j ∘ v) (partMap j ∘ z) = _
    rw [ia, ib]
    exact change_scale ..
  ugrow [ha, hb, x]

structure SafeGap (d : Setup) (g : Hy Coeff) (P : Hy Adj.Op) : Prop where
  charge : Charged d g P
  mac : Macro g⁻¹
  mobile : Ev (Mobile P)

namespace SafeGap

variable [TorAPI] (h : SafeGap d g P)
    {k A : Hy ℝ} {v : Hy Adj.Vec} (hk : Ev (1 ≤ k)) (hi : 1 ≺[poly] k)
    (hv : Packet g 64 k A v)
include h hk hi hv

lemma packet {j B : Hy ℝ} (hj : Ev (1 ≤ j)) {u : Hy Adj.Vec}
    (hu : Packet g 3 j B u) :
    ∃ c : Hy ℝ, Charge d k j c ∧
      tp v (P.run u) ≲[subp] c * (A*logFee k) * (B*logFee j) := by
  obtain ⟨w, e⟩ := ev_exists.mp ((h.mobile.and hv.firm).mono fun t => t.1.flip t.2)
  obtain ⟨n, y, hy, fu⟩ := hu.select h.mac hj (by norm_num) (tp w)
  obtain ⟨m, x, hx, fv⟩ := hv.select h.mac hk (by norm_num) (tp.flip (P.run y))
  change tp v (P.run y) ≲[subp] _ * tp x (P.run y) at fv
  have eq : Ev (tp v (P.run y) = tp w y ∧ tp v (P.run u) = tp w u) := by
    filter_upwards [e, hy.band, hu.firm] with _ i a b
    exact ⟨i.2 _ a.firm, i.2 _ b⟩
  obtain ⟨c, hc, b⟩ := h.charge hi hx hy
  exact ⟨c, hc, by ugrow [fu, fv, b, eq]⟩

variable {u : Hy Adj.Vec}

lemma full (hu : Ev (Firm u)) :
    ∃ j : Hy ℝ, Ev (1 ≤ j) ∧
      ∀ {B : Hy ℝ}, Packet g 3 j B (dyad j u) →
        ∃ c : Hy ℝ, Charge d k j c ∧
          tp v (P.run u) ≲[subp] c * (A*logFee k) * (B*logFee j^3) := by
  obtain ⟨j, hj, t⟩ := full_select hu ((h.mobile.and hv.firm).mono fun i => i.1.heard i.2)
  refine ⟨j, hj, fun p => ?_⟩
  obtain ⟨c, hc, e⟩ := h.packet hk hi hv hj p
  exact ⟨c, hc, by ugrow [t, e]⟩

lemma separated (hu : Ev (Firm u)) :
    ∃ j : Hy ℝ, Ev (1 ≤ j) ∧ Ev (apart k j) ∧
      ∀ {B : Hy ℝ}, Packet g 3 j B (dyad j u) →
        ∃ c : Hy ℝ, Charge d k j c ∧
          tp v (P.run (scraps k u)) ≲[subp] c * (A*logFee k) * (B*logFee j^3) := by
  have g : Ev (wideGate k) := by unfold wideGate; ugrow [hi, hk]
  obtain ⟨j, hj, s, t⟩ := scraps_select hu ((h.mobile.and hv.firm).mono fun i => i.1.heard i.2) g
  refine ⟨j, hj, s, fun p => ?_⟩
  obtain ⟨c, hc, e⟩ := h.packet hk hi hv hj (p.scraps h.mac g)
  exact ⟨c, hc, by ugrow [t, e]⟩

end SafeGap

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
