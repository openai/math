module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Steps
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Zone
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomAPI
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint

/-!
# Realized trials

Pressure of an actual core query at any width for which we can perform the
trial, and passage to the limit kit for signal queries. Targets need not
be represented by terms here.

Also general facts about testD, domain, and representatives.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

@[expose] noncomputable def Desk.growQ (d : Desk) (v : Ind d.I) (k) :
    d.atom.Grow (d.qatom v k) v k where
  e := {
    spr := .refl _
    ind := show Empty ↪ Unit from Function.Embedding.ofIsEmpty
    cols := (PinEmb.refl d.P).compat
    verts i := Empty.elim i
    edges i := Empty.elim i }
  pos := ()
  pres := ⟨fun _ => rfl, fun i => Empty.elim i⟩
  spr := Function.surjective_id
  ne i := Empty.elim i
  image _ := Or.inl rfl
  ind := rfl
  ink := rfl
  bg _ := rfl

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a) {I ι : Type}

section
variable (d : Desk) (i : NW) (p : d.I → Pulse) (y : W.N.Ob) (v : W.G.Cut)

lemma testD_reg :
    (r.testD d i p y).Reg v ↔
      W.Reg (d.board (r.kit i) * y).widen v ∧ v ≤ r.domain d i p y :=
  Iff.rfl

lemma testD_deg :
    (r.testD d i p y).deg v =
      W.deg (d.board (r.kit i) * y).widen v + r.shift d i p * len v :=
  rfl

variable [r.QueryLaw]

lemma domain_reg :
    W.Reg (d.board (r.kit i) * y).widen (r.domain d i p y) :=
  (r.zone_code d i p).reg.mul (W.bundle_widen y).reg_full

lemma testD_full : (r.testD d i p y).FullOn (r.domain d i p y) := by
  refine Deg.FullOn.shift ?_ _
  have h := r.domain_reg d i p y
  exact ⟨h.bundle.good.restrict_le _, ⟨h, le_rfl⟩, fun {_} hv => hv.2⟩

lemma len_domain : len (r.domain d i p y) = len (r.zone d i p) * y.rk := by
  rw [domain, Cut.len_mul (r.zone_code d i p).reg.le le_rfl, Ob.len_full,
      W.νη.rk_ob (W.νη.dom_all _)]

lemma deg_domain :
    (r.testD d i p y).deg (r.domain d i p y) =
      (W.deg (d.board (r.kit i)).widen (r.zone d i p) + r.shift d i p * len (r.zone d i p)) *
        y.rk := by
  rw [testD_deg, len_domain]
  have h := (r.zone_code d i p).reg.deg_mul_full (W.bundle_widen y)
  rw [(W.neutral_widen y).eq, W.r_widen] at h
  rw [show W.deg (d.board (r.kit i) * y).widen (r.domain d i p y) = _ from h]
  ring

lemma domain_le :
    r.domain d i p y ≤ W.νη.cut (d.core (r.kit i) * y.full) := by
  rw [W.νη.cut_mul, W.νη.cut_fullT]
  exact mul_le_mul' (r.zone_le d i p) le_rfl

end

section
variable [Fintype I]

lemma tendsto_pulseCol (σ : I → Signal) :
    Tendsto (fun i => pulseCol (ask σ i)) NW.ul (𝓝 (sigCol σ)) :=
  QMat.tendsto_iff_apply.mpr fun k _ => (σ k).tendsto_q

lemma tendsto_variance [UPTheory] (X : HMat I) (σ : I → Signal) :
    Tendsto (fun i => (r.kit i).M X (pulseCol (ask σ i))) NW.ul
      (𝓝 (r.limit.M X (sigCol σ))) :=
  (HMat.continuous_quad.tendsto (X, sigCol σ) |>.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_pulseCol σ))).const_mul (a : ℝ)

end

variable [UPTheory]

variable {r} in
lemma RepCut.up [r.Atoms] {d y u U} (h : r.RepCut d y u U)
    (hy : UP.Fits NW.ul y) :
    UP.RepCut (U := NW.ul) (C := fun _ => W.N) u U :=
  ⟨((r.rep_desk d).mul hy.rep).full.fits.mono h.le, h.eq⟩

variable [r.Good]

lemma tendsto_len_zone (d : Desk) (σ : d.I → Signal) :
    Tendsto (fun i => len (r.zone d i (ask σ i))) NW.ul
      (𝓝 (len (d.core r.limit))) := by
  rw [Desk.core_eq]
  exact r.query_len d.shade d.atom σ

lemma tendsto_len_domain (d : Desk) (σ : d.I → Signal)
    {Y : r.limit.N.Ob} {y : NW → W.N.Ob} (hy : UP.RepOb y Y) :
    Tendsto (fun i => len (r.domain d i (ask σ i) (y i))) NW.ul
      (𝓝 (len (d.core r.limit) * Y.rk)) := by
  simp only [len_domain]
  exact (r.tendsto_len_zone d σ).mul hy.rk

private lemma pressure_width [Fintype ι] (d : Desk) (σ : d.I → Signal)
    {y : NW → W.N.Ob} (hy : UP.Fits NW.ul y)
    {p : NW → Pens ι W.G.Cut} {ti : NW → ℝ} {t L : ℝ}
    (ht : Tendsto ti NW.ul (𝓝 t))
    (h : Tendsto (fun i => (r.testD d i (ask σ i) (y i)).P (p i) (ti i)) NW.ul (𝓝 L)) :
    Tendsto (fun i => (r.testD d i (ask σ i) (y i)).P (p i) t) NW.ul (𝓝 L) := by
  apply h.congr_dist
  have ht0 := (r.tendsto_len_domain d σ hy.rep).mul (tendsto_iff_dist_tendsto_zero.mp ht)
  rw [mul_zero] at ht0
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht0
  have hi := ((r.testD_full d i (ask σ i) (y i)).lipschitz_P (p i)).dist_le_mul (ti i) t
  rw [Real.coe_toNNReal] at hi
  · exact hi
  · exact Cut.len_nonneg _

/-- Pressure at a valid width, given by one trial in the limit kit. -/
theorem trial_result {d : Desk}
    {ι : Type} [Fintype ι]
    {Y : r.limit.N.Ob} {y : NW → W.N.Ob}
    (hy : UP.Fits NW.ul y) (hY : UP.ob NW.ul y = Y)
    {v : Ind d.I} {t} (hb : v.b = r.limit.M d.P.floor v.col + t)
    {p : Pens ι r.limit.N.Cut} {lo : ι → ℝ} (fit : Fits lo p.w v.h)
    {us : ι → NW → W.N.Cut} (hu : ∀ k, r.RepCut d y (us k) (p.tgt k))
    (k : ℕ) :
  Tendsto (fun i => (r.testD d i (ask v.ask i) (y i)).P (realPens p.w us i) t)
    NW.ul (𝓝 (len (r.limit.trial (d.board r.limit) Y v k
      (r.limit.atom d.shade (d.qatom v k)) p lo))) := by
  have ht : Tendsto (fun i => v.b - (r.kit i).M d.P.floor (pulseCol (ask v.ask i))) NW.ul (𝓝 t) := by
    rw [show t = v.b - r.limit.M d.P.floor (sigCol v.ask) by rw [hb, v.col_eq]; ring]
    exact (r.tendsto_variance d.P.floor v.ask).const_sub _
  apply pressure_width r d v.ask hy ht
  have hy' : UP.RepOb y Y := ⟨hy,hY⟩
  have h := r.rep_trial (r.rep_desk d) hy' v k
    (r.rep_atom d.shade (d.qatom v k)) p (u := fun i j => us j i) (fun j => (hu j).up hy) lo
  refine h.len.congr' ?_
  filter_upwards [eventually_all.mpr (fun j => (hu j).le)] with i hi
  let pi : Pens ι W.N.Cut := ⟨p.w, fun j => us j i⟩
  rw [testD, Deg.P_shift, shift, add_comm (r.due i _), ← add_assoc, sub_add_cancel]
  exact (r.query_pressure i d.shade (d.growQ v k) _ (fun _ => rfl)
    (y i) pi hi fit).symm

variable [Fintype ι]

lemma pressure_nonpos [r.Moments] {d : Desk} (hd : d.P.base.PosDef)
    (σ : d.I → Signal)
    {y : NW → W.N.Ob} (hy : UP.Fits NW.ul y)
    {p : NW → Pens ι W.G.Cut} (hp : ∀ i, (p i).Nonneg)
    {t : ℝ} (ht : t ≤ 0) :
    Tendsto (fun i => (r.testD d i (ask σ i) (y i)).P (p i) t) NW.ul (𝓝 0) := by
  have hf (i) := r.testD_full d i (ask σ i) (y i)
  refine squeeze_zero (fun i => (hf i).P_nonneg _ _) (fun i => ?_)
    (Moments.testD_dev (r := r) d hd σ hy)
  refine ((hf i).monotone_P _ ht).trans (((hf i).feasible.P_le_H (hp i) _).trans ?_)
  rw [neg_zero, ← (hf i).call]
  exact SLaw.call_le_dev ..

variable [Fintype I] {P : Pins I} {c : Ctx P} {X : HMat I}
    {Y : r.limit.N.Ob} {y : NW → W.N.Ob}

variable [r.limit.PPLaw]

lemma pressure_trial (hc : c.Weighs X)
    {σ : c.I → Signal} (hσ : ∀ k ∉ Set.range c.incl.anc, σ k = 0)
    (hy : UP.RepOb y Y)
    {v : Ind I} (hv : v.ask = σ ∘ c.incl.anc)
    {t} (hb : v.b = r.limit.M X v.col + t)
    {p : Pens ι r.limit.N.Cut} {lo : ι → ℝ} (fit : Fits lo p.w v.h)
    {us : ι → NW → W.N.Cut} (hu : ∀ k, r.RepCut c.toDesk y (us k) (p.tgt k))
    (k : ℕ) :
    Tendsto (fun i => (r.testD c.toDesk i (ask σ i) (y i)).P (realPens p.w us i) t)
      NW.ul (𝓝 (len (r.limit.trial (c.board r.limit) Y v k
        ((r.limit.query P v k).eval c) p lo))) := by
  let v' := v.map c.incl.anc
  have hb' : v'.b = r.limit.M c.P.floor v'.col + t := by
    rw [Ind.col_map, ← Kit.M_select]
    rw [← hc.seen] at hb
    exact hb
  have he : v'.ask = σ := by
    ext1 l
    by_cases hl : l ∈ Set.range c.incl.anc
    · obtain ⟨j,rfl⟩ := hl
      exact (c.incl.anc.injective.extend_apply ..).trans (congrFun hv j)
    · rw [hσ l hl]
      exact Function.extend_apply' _ (0 : c.I → Signal) _ hl
  have h := r.trial_result hy.fits hy.eq hb' fit hu k
  rw [he] at h
  simp only [Kit.trial, v', Kit.full_map, Kit.window_map, Kit.project_map] at h
  rw [Kit.eval_query, Kit.trial]
  exact h

variable [r.limit.PPRank]

lemma pressure_star (hx : P.Legal X) (hc : c.Weighs X)
    {σ : c.I → Signal} (hσ : ∀ k ∉ Set.range c.incl.anc, σ k = 0)
    (hy : UP.RepOb y Y)
    {v : Ind I} (hv : v.ask = σ ∘ c.incl.anc)
    {t} (hb : v.b = r.limit.M X v.col + t)
    {p : Pens ι (Term r.limit P Y)} {lo : ι → ℝ} (fit : Fits lo p.w v.h)
    {us : ι → NW → W.N.Cut}
    (hu : ∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval c))
    (k : ℕ) :
    Tendsto (fun i => (r.testD c.toDesk i (ask σ i) (y i)).P (realPens p.w us i) t)
      NW.ul (𝓝 (len (c.core r.limit) * (r.limit.star v k p lo).rk X)) := by
  rw [← hc.len_eval hx, Kit.eval_star, Kit.eval_session]
  exact r.pressure_trial hc hσ hy hv hb (p := p.map (·.eval c)) fit hu k

variable [r.Moments]

/-- Pressure against terms. -/
theorem testD_pressure
    (hx : P.Legal X) (hc : c.Weighs X)
    (σ : c.I → Signal) (hσ : ∀ k ∉ Set.range c.incl.anc, σ k = 0)
    (hy : UP.RepOb y Y)
    {p : Pens ι (Term r.limit P Y)} (hp : p.Nonneg) (t)
    {us : ι → NW → W.N.Cut}
    (hu : ∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval c)) :
  Tendsto (fun i => (r.testD c.toDesk i (ask σ i) (y i)).P (realPens p.w us i) t)
    NW.ul (𝓝 (len (c.core r.limit) * r.limit.R X (σ ∘ c.incl.anc) p t)) := by
  by_cases ht : t ≤ 0
  · rw [Kit.R_zero _ _ _ _ ht, mul_zero]
    exact r.pressure_nonpos hc.pos σ hy.fits (fun _ => hp) ht
  obtain ⟨v, hv, hb, lo, fit⟩ :=
    Kit.exists_raw_setting (σ ∘ c.incl.anc) hp hx (not_le.mp ht).le
  have h := r.pressure_star hx hc hσ hy hv hb fit hu 0
  suffices (r.limit.star v 0 p lo).rk X = r.limit.R X (σ ∘ c.incl.anc) p t by
    rwa [← this]
  rw [Kit.R, ite_eq_right ht]
  let Returns (z : ℝ) := ∀ (u : Ind I), u.ask = σ ∘ c.incl.anc → u.b = r.limit.M X u.col + t →
    ∀ k l, Fits l p.w u.h → (r.limit.star u k p l).rk X = z
  refine Classical.epsilon_spec (show ∃ z, Returns z from
    ⟨(r.limit.star v 0 p lo).rk X, ?_⟩) v hv hb 0 lo fit
  intro u vu bu k l fl
  have h' := r.pressure_star hx hc hσ hy vu bu fl hu k
  exact mul_left_cancel₀ (hc.pos_core r.limit).ne' (tendsto_nhds_unique h' h)

end Room

namespace Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    {I ι : Type} [Fintype I] {P : Pins I}
    [UPTheory] {Y : r.limit.N.Ob}

/-- A choice of representatives under the core. -/
@[expose] noncomputable def repTerm (c : Ctx P) (y : NW → W.N.Ob)
    (U : Term r.limit P Y) : NW → W.N.Cut :=
  Classical.epsilon fun u =>
    (∀ i, u i ≤ c.core (r.kit i) * (y i).full) ∧ UP.cut NW.ul u = U.eval c

variable {y : NW → W.N.Ob}

section
variable [r.Atoms]

private lemma repTerm_spec (c : Ctx P) (hy : UP.RepOb y Y)
    (U : Term r.limit P Y) :
    (∀ i, r.repTerm c y U i ≤ c.core (r.kit i) * (y i).full) ∧
    UP.cut NW.ul (r.repTerm c y U) = U.eval c := by
  unfold repTerm
  refine Classical.epsilon_spec (p := fun u : NW → W.N.Cut =>
    (∀ i, u i ≤ c.core (r.kit i) * (y i).full) ∧ UP.cut NW.ul u = U.eval c) ?_
  obtain ⟨u,h,hu⟩ := ((r.rep_core c.toDesk).mul hy.full).lift_le (U.eval_le c)
  exact ⟨u,h,hu.eq⟩

lemma repTerm_le (c : Ctx P) (hy : UP.RepOb y Y)
    (U : Term r.limit P Y) (i) :
    r.repTerm c y U i ≤ c.core (r.kit i) * (y i).full :=
  (r.repTerm_spec c hy U).1 i

lemma repTerm_rep (c : Ctx P) (hy : UP.RepOb y Y)
    (U : Term r.limit P Y) :
    r.RepCut c.toDesk y (r.repTerm c y U) (U.eval c) := by
  refine ⟨.of_forall fun i => ?_, (r.repTerm_spec c hy U).2⟩
  rw [Ob.full_mul]
  exact (r.repTerm_le c hy U i).trans (mul_le_mul' (Desk.core_le ..) le_rfl)

end

variable {c : Ctx P} {X : HMat I} [Fintype ι]

theorem star_raw_result [r.Good] [r.limit.PPLaw] [r.limit.PPRank] [r.Moments]
    (hx : P.Legal X)
    {v : Ind I} (p : Pens ι (Term r.limit P Y)) {t : ℝ}
    (hb : v.b = r.limit.M X v.col + t)
    {lo : ι → ℝ} (fit : Fits lo p.w v.h) (k : ℕ) :
    (r.limit.star v k p lo).rk X = r.limit.R X v.ask p t := by
  obtain ⟨c,hc⟩ := hx.exists_ctx r.limit
  obtain ⟨y,hy⟩ := UP.RepOb.exists_rep Y
  let σ := Function.extend c.incl.anc v.ask 0
  have hv : σ ∘ c.incl.anc = v.ask :=
    funext fun _ => c.incl.anc.injective.extend_apply ..
  have hσ (j) (hj : j ∉ Set.range c.incl.anc) : σ j = 0 :=
    Function.extend_apply' _ _ _ hj
  have hu (j) := r.repTerm_rep c hy (p.tgt j)
  rw [← hv]
  exact mul_left_cancel₀ (hc.pos_core r.limit).ne' <| tendsto_nhds_unique
    (r.pressure_star hx hc hσ hy hv.symm hb fit hu k)
    (r.testD_pressure hx hc σ hσ hy fit.nonneg t hu)

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
