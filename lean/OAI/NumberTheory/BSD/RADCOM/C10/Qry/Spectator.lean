module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Profile
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorRect
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag

/-!
# Spectator rules for pressure

Two of the raw pressure rules.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    {ι : Type} [Fintype ι]

section

lemma domain_mul (d : Desk) (i p y z) :
    r.domain d i p (y * z) = r.domain d i p y * (W.νη.ob z).full := by
  rw [domain, domain, W.νη.ob_mul (W.νη.dom_all _) (W.νη.dom_all _), Ob.full_mul, mul_assoc]

variable [TensorPressureTheory] [r.QueryLaw]

lemma testD_amp (d : Desk) (i p y z)
    {u : Pens ι W.G.Cut} (hu : u.Nonneg)
    (hle : ∀ j, u.tgt j ≤ (W.νη.ob (d.board (r.kit i) * y)).full)
    (t) :
    (r.testD d i p (y * z)).P (u.map (· * (W.νη.ob z).full)) t =
      (r.testD d i p y).P u t * z.rk := by
  rw [testD, testD, domain_mul, Deg.P_shift, Deg.P_shift, ← mul_assoc]
  rw [mul_comm _ z.rk, ← W.r_widen]
  exact ((W.bundle_widen (d.board (r.kit i) * y)).P_mul_full (W.bundle_widen z) hu hle).hard_neutral
    (W.neutral_widen z) (r.domain_reg ..).le _

end

section
variable [UPTheory] [TensorPressureTheory] [r.Good] [r.limit.PPRank] [r.limit.PPLaw]
    [r.Moments]

theorem amp_result {I : Type} [Fintype I] {P : Pins I} {Y : r.limit.N.Ob}
      {X} (hx : P.Legal X) (q) {p : Pens ι (Term r.limit P Y)} (hp : p.Nonneg) (t)
      (Z : r.limit.N.Ob) :
    r.limit.R X q (p.map (·.amp Z)) t = r.limit.R X q p t * Z.rk := by
  obtain ⟨c,hc,σ,hσ,rfl⟩ := exists_ctx_signal r.limit hx q
  obtain ⟨y,hy⟩ := UP.RepOb.exists_rep Y
  obtain ⟨z,hz⟩ := UP.RepOb.exists_rep Z
  let u j := r.repTerm c y (p.tgt j)
  let v j i := u j i * (z i).full
  have hu j := r.repTerm_rep c hy (p.tgt j)
  have hv j : r.RepCut c.toDesk (fun i => y i * z i) (v j) (((p.tgt j).amp Z).eval c) := by
    rw [Term.eval_amp]
    refine ⟨?_, (((hu j).up hy.fits).mul hz.full).eq⟩
    filter_upwards [(hu j).le] with i hi
    rw [← mul_assoc, Ob.full_mul]
    exact mul_le_mul' hi le_rfl
  have hp' : (p.map (·.amp Z)).Nonneg := hp
  apply mul_left_cancel₀ (hc.pos_core r.limit).ne'
  rw [← mul_assoc]
  refine tendsto_nhds_unique (r.testD_pressure hx hc σ hσ (hy.mul hz) hp' t hv) ?_
  refine ((r.testD_pressure hx hc σ hσ hy hp t hu).mul hz.rk).congr' ?_
  filter_upwards [eventually_all.mpr (fun j => (hu j).le)] with i hi
  have h : realPens p.w v i = (realPens p.w u i).map (· * (W.νη.ob (z i)).full) := by
    refine Pens.ext rfl (funext fun j => ?_)
    change W.νη.cut (_ * _) = _
    rw [W.νη.cut_mul, W.νη.cut_fullT]
    rfl
  change _ = (r.testD _ _ _ _).P (realPens p.w v i) t
  rw [h]
  exact (r.testD_amp c.toDesk i _ (y i) (z i) (u := realPens p.w u i) hp
    (fun j => W.νη.cut_le_full (W.νη.dom_all _) (hi j)) t).symm

end

section
variable [r.QueryLaw]

lemma dev_pre (d : Desk) (i p y) :
    (r.testD d i p y).slope.dev 0 =
      (W.slope (W.pre (d.board (r.kit i) * y).widen (r.domain d i p y))).dev
        (-r.shift d i p) := by
  have hr := r.domain_reg d i p y
  have hf := r.testD_full d i p y
  rw [← SLaw.call_add_put, ← SLaw.call_add_put, SLaw.put_eq, SLaw.put_eq,
    hr.bundle_pre.slope_call, hr.bundle_pre.slope_moment, hr.bundle_pre.slope_mass,
    hr.d_pre, hr.r_pre, ← hr.cap_eq, Coh.cap, Deg.cap_eq_H, hf.call, hf.moment,
    testD_deg, testD, Deg.H_shift, zero_sub, mul_zero]
  ring

private lemma clip {A B : W.C.Ob} {x y k : W.G.Cut}
    (hx : x ≤ k) (hk : k ≤ (W.η.ob A).full) (hy : y ≤ (W.η.ob B).full)
    {u : Pens ι W.G.Cut} (hle : ∀ j, u.tgt j ≤ (W.η.ob B).full) (t) :
    ((W.D (A*B)).restrict (· ≤ x*y)).P (u.map (k * ·)) t =
    ((W.D (A*B)).restrict (· ≤ x*y)).P (u.map ((W.η.ob A).full * ·)) t := by
  apply Deg.P_congr (fun _ => Iff.rfl)
  intro z hz
  rw [Deg.pObj, Deg.pObj, Pens.loss_eq, Pens.loss_eq]
  refine congrArg ((@Sub.sub ℝ _) _) (Finset.sum_congr rfl fun j _ => congrArg ((@Mul.mul ℝ _) _) ?_)
  change gap z (k * u.tgt j) = gap z (_ * u.tgt j)
  rw [← inf_eq_left.mpr hz.2, gap_eq, gap_eq, inf_assoc, inf_assoc,
    Cut.mul_inf_mul_cut (hx.trans hk) hk hy (hle j),
    Cut.mul_inf_mul_cut (hx.trans hk) le_rfl hy (hle j),
    inf_eq_left.mpr hx, inf_eq_left.mpr (hx.trans hk)]

variable [TensorPressureTheory] {d₁ d₂ d : Desk}

/-- A spectator bound for the pressure of a sum of desks. -/
theorem testD_sum (s : Desk.Sum d₁ d₂ d) (h₁ : d₁.P.base.PosDef) (h₂ : d₂.P.base.PosDef)
    (i : NW) (p : d.I → Pulse) (y : W.N.Ob)
    {u : Pens ι W.G.Cut} (hu : u.Nonneg)
    (hle : ∀ j, u.tgt j ≤ (W.νη.ob (d₂.board (r.kit i) * y)).full) (t) :
    let p₁ := p ∘ s.left.anc
    let p₂ := p ∘ s.right.anc
    |(r.testD d i p y).P (u.map (W.νη.cut (d₁.core (r.kit i)) * ·)) t -
      len (r.zone d₁ i p₁) * (r.testD d₂ i p₂ y).P u t| ≤
    len (r.domain d₂ i p₂ y) * (r.testD d₁ i p₁ 1).slope.dev 0 := by
  intro p₁ p₂
  have hd : r.domain d i p y = r.zone d₁ i p₁ * r.domain d₂ i p₂ y := by
    rw [domain, domain, r.zone_sum s, mul_assoc]
  have hr := r.domain_reg d₂ i p₂ y
  have hz : r.domain d₁ i p₁ 1 = r.zone d₁ i p₁ := by
    rw [domain, W.νη.ob_one, Ob.full_one, mul_one]
  have b := (r.zone_code d₁ i p₁).reg.dev_P_le_mul_left hr.toHost hu hle
    (t + r.shift d i p) (-r.shift d₁ i p₁)
  rw [show t + r.shift d i p + -r.shift d₁ i p₁ = t + r.shift d₂ i p₂ by
    rw [r.shift_sum s h₁ h₂]; unfold p₁ p₂; ring] at b
  rw [r.dev_pre, hz, mul_one, testD, testD, Deg.P_shift, Deg.P_shift,
    s.board (r.kit i), hd, mul_assoc, Ob.widen_mul,
    clip (A := (d₁.board (r.kit i)).widen) (r.zone_le d₁ i p₁)
       (W.νη.cut_le_full (W.νη.dom_all (d₁.board (r.kit i))) (Desk.core_le ..)) hr.le hle]
  exact b

end

variable [UPTheory] [TensorPressureTheory] [r.Good] [r.limit.PPRank] [r.limit.PPLaw]
    [r.Moments]

theorem spectator_result {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {P : Pins I} {Q : Pins J} {T : Pins K} {e : PinEmb P T} {f : PinEmb Q T}
      (u : PinSum e f) {Y : r.limit.N.Ob}
      {X} (hx : P.Legal X) {Z} (hz : Q.Legal Z) (q : K → Signal)
      {p : Pens ι (Term r.limit P Y)} (hp : p.Nonneg) (t) :
    r.limit.R (u.anc.block X Z) q (p.map (·.lift e)) t = r.limit.R X (q ∘ e.anc) p t := by
  obtain ⟨b,a,c,hb,ha,⟨s⟩⟩ := u.symm.exists_sum (hz.exists_ctx r.limit) (hx.exists_ctx r.limit)
  have hc := s.weighs u.symm hb ha
  rw [show u.symm.anc.block Z X = _ from u.anc.symm_block X Z] at hc

  let σ := Function.extend c.incl.anc q 0
  have hσ j (hj : j ∉ Set.range c.incl.anc) : σ j = 0 :=
    Function.extend_apply' _ _ _ hj
  let β := σ ∘ s.left.anc
  let α := σ ∘ s.right.anc
  have er i : s.right.anc (a.incl.anc i) = c.incl.anc (e.anc i) :=
    congrArg (fun g => g.anc i) s.right_comm
  have hα i (hi : i ∉ Set.range a.incl.anc) : α i = 0 := by
    apply hσ
    rintro ⟨k,hk⟩
    rcases u.anc.cover k with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact hi ⟨j,s.right.anc.injective ((er j).trans hk)⟩
    · have el : s.left.anc (b.incl.anc j) = c.incl.anc (f.anc j) :=
        congrArg (fun g => g.anc j) s.left_comm
      exact s.anc.disj _ _ (el.trans hk)
  rw [show q = σ ∘ c.incl.anc from funext fun _ =>
        (c.incl.anc.injective.extend_apply ..).symm,
      show (σ ∘ c.incl.anc) ∘ e.anc = α ∘ a.incl.anc from
        funext fun i => congrArg σ (er i).symm]

  obtain ⟨y,hy⟩ := UP.RepOb.exists_rep Y
  let x j := r.repTerm a y (p.tgt j)
  let v j i := b.core (r.kit i) * x j i
  have hx' j := r.repTerm_rep a hy (p.tgt j)
  have hv j : r.RepCut c.toDesk y (v j) (((p.tgt j).lift e).eval c) := by
    rw [Term.eval_lift, s.eval_right (c := a) (d := c.restrict e) s.right_comm]
    refine ⟨?_, ((r.rep_core _).mul ((hx' j).up hy.fits)).eq⟩
    filter_upwards [(hx' j).le] with i hi
    rw [s.board (r.kit i), mul_assoc, Ob.full_mul]
    exact mul_le_mul' (Desk.core_le ..) hi

  apply mul_left_cancel₀ (hc.pos_core r.limit).ne'
  have hp' : (p.map (·.lift e)).Nonneg := hp
  refine tendsto_nhds_unique (r.testD_pressure (u.legal hx hz) hc σ hσ hy hp' t hv) ?_
  rw [s.core r.limit, Cut.len_mul (b.core_le r.limit) (Desk.core_le ..), mul_assoc]
  refine ((r.tendsto_len_zone b.toDesk β).mul (r.testD_pressure hx ha α hα hy hp t hx')).congr_dist ?_
  have td := (r.tendsto_len_domain a.toDesk α hy).mul
    (Moments.testD_dev (r := r) _ hb.pos β UP.fits_one)
  rw [mul_zero] at td
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ td
  filter_upwards [eventually_all.mpr (fun j => (hx' j).le)] with i hi
  rw [dist_comm, Real.dist_eq]
  have h : realPens (p.map (·.lift e)).w v i =
      (realPens p.w x i).map (W.νη.cut (b.core (r.kit i)) * ·) := by
    refine Pens.ext rfl (funext fun j => ?_)
    exact W.νη.cut_mul _ _
  rw [h]
  exact r.testD_sum s.toSum hb.pos ha.pos i (ask σ i) (y i) (u := realPens p.w x i)
    hp (fun j => W.νη.cut_le_full (W.νη.dom_all _) (hi j)) t

end OAI.NumberTheory.BSD.RADCOM.C10.Room
