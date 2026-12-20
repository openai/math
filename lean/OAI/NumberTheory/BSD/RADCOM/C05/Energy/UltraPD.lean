module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EILimitDefs
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI

/-!
# PD tests in limits of matrix degrees

With component degrees bounded uniformly above in Loewner order, any sequence
of cuts whose degree at one PD test is bounded below has a finite matrix
degree limit. Hence matrix relaxation implies scalar relaxation at moving
PD tests (with the same notion of recovery).

This file also contains consequences for EI limits.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Set Energy
open scoped Topology

variable {B : Blocks} {v : Dims B} {ι : Type*}

section matrix
variable {u : Ultrafilter ι} {L : ι → Type*} {M : Type*}
  {d : ∀ i, Deg (L i) (Form v)} {D : Deg M (Form v)}
  {rep : (∀ i, L i) → M → Prop}
  {xs : ∀ i, L i} {x : M}
  {a : ι → Form v} {A : Form v}

/-- Uniform order bound on regular cuts. -/
@[expose] public def VRelaxBdd {V : Type*} [LE V] (l : Filter ι) (d : ∀ i, Deg (L i) V) : Prop :=
  ∃ C : V, ∀ᶠ i in l, ∀ ⦃x⦄, (d i).Reg x → (d i).deg x ≤ C

private theorem pd_ev (ha : Tendsto a u (𝓝 A)) (hA : A.PD) :
    ∀ᶠ i in u, (a i).PD :=
  ha.eventually (Form.isOpen_pd.mem_nhds hA)

public theorem VRelaxBdd.finite_limit
    (hb : VRelaxBdd u d) (ev : ∀ᶠ i in u, (d i).Reg (xs i))
    (ha : Tendsto a u (𝓝 A)) (hA : A.PD)
    (hl : ∃ c, ∀ᶠ i in u, c ≤ (a i).dot ((d i).deg (xs i))) :
    ∃ t, Tendsto (fun i => (d i).deg (xs i)) u (𝓝 t) := by
  obtain ⟨C,hb⟩ := hb
  obtain ⟨c,hl⟩ := hl
  obtain ⟨ε,εp,hε⟩ := hA.exists_smul_sub
  let D' := ε • (1 : Form v)
  have hD : D'.PD := Form.pd_one.smul εp
  have ht := ha.sub_const D'
  obtain ⟨r, hr⟩ : ∃ r, ∀ᶠ i in u, (a i-D').dot C ≤ r :=
    ⟨_, (Form.tendsto_dot ht tendsto_const_nhds).eventually
      (ge_mem_nhds (lt_add_one _))⟩
  obtain ⟨t,-,ht⟩ := (hD.compact_cap C (c-r)).ultrafilter_le_nhds
    (u.map (fun i => (d i).deg (xs i))) (by
      rw [le_principal_iff]
      change ∀ᶠ i in (u : Filter ι), (d i).deg (xs i) ≤ C ∧ c-r ≤ D'.dot ((d i).deg (xs i))
      filter_upwards [ev, hb, hl, hr, pd_ev ht hε] with i hv hb hl hr hp
      refine ⟨hb hv, le_trans (sub_le_sub hl ((Form.monotone_dot hp.nonneg (hb hv)).trans hr)) ?_⟩
      simp)
  exact ⟨_,ht⟩

public theorem VRelaxBdd.test (hb : VRelaxBdd u d)
    (ha : Tendsto a u (𝓝 A)) (hpos : ∀ᶠ i in u, 0 ≤ a i) :
    RelaxBdd u (fun i => (d i).test (a i)) := by
  obtain ⟨C,hb⟩ := hb
  refine ⟨A.dot C + 1, ?_⟩
  filter_upwards [hb, hpos, (Form.tendsto_dot ha tendsto_const_nhds).eventually
    (ge_mem_nhds (lt_add_one (A.dot C)))] with i hi hp ht
  intro x hx
  exact (Form.monotone_dot hp (hi hx)).trans ht

public theorem VRecover.test (h : VRecover u rep d D xs x) (ha : Tendsto a u (𝓝 A)) :
    Recover u rep (fun i => (d i).test (a i)) (D.test A) xs x :=
  ⟨h.rep, h.reg, h.ev, Form.tendsto_dot ha h.lim⟩

public theorem VRelax.testPD (h : VRelax u rep d D) (hb : VRelaxBdd u d)
    (ha : Tendsto a u (𝓝 A)) (hA : A.PD) :
    Relax u rep (fun i => (d i).test (a i)) (D.test A) where
  bdd := hb.test ha ((pd_ev ha hA).mono fun _ hi => hi.nonneg)
  lower {_ _ s} hr ev lim := by
    obtain ⟨t,ht⟩ := hb.finite_limit ev ha hA
      ⟨_, lim.eventually (le_mem_nhds (sub_one_lt _))⟩
    obtain ⟨hx, le⟩ := h.lower hr ev ht
    obtain rfl : s = A.dot t := tendsto_nhds_unique lim (Form.tendsto_dot ha ht)
    exact ⟨hx,Form.monotone_dot hA.nonneg le⟩
  upper hx := (h.upper hx).imp fun _ hr => hr.test ha

public theorem VRelax.recover_iff (h : VRelax u rep d D) (hb : VRelaxBdd u d)
    (ha : Tendsto a u (𝓝 A)) (hA : A.PD) :
    Recover u rep (fun i => (d i).test (a i)) (D.test A) xs x ↔
      VRecover u rep d D xs x := by
  refine ⟨fun hr => ?_, fun hr => hr.test ha⟩
  obtain ⟨t,ht⟩ := hb.finite_limit hr.ev ha hA
    ⟨_, hr.lim.eventually (le_mem_nhds (sub_one_lt _))⟩
  obtain rfl : t = D.deg x := hA.eq_of_le_of_dot (h.lower hr.rep hr.ev ht).2
    (tendsto_nhds_unique hr.lim (Form.tendsto_dot ha ht)).le
  exact ⟨hr.rep,hr.reg,hr.ev,ht⟩

end matrix

variable {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]

section net
variable {l : Filter ι}

public theorem ENet.vRelaxBdd
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [One V] [PartialOrder V] [ZeroLEOneClass V] [SMulPosMono ℝ V]
    {d : ∀ i, Deg (L i) V} (h : ENet l d) (C : RankCone l L M) :
    VRelaxBdd l d := by
  obtain ⟨c,hc⟩ := h
  refine ⟨(c * √(total M) + 1) • (1 : V), ?_⟩
  filter_upwards [hc, (C.tendsto_total'.sqrt.const_mul c).eventually
    (ge_mem_nhds (lt_add_one _))] with i hi hb
  intro x hx
  exact (hi.deg_le_uniform hx).trans (smul_le_smul_of_nonneg_right hb zero_le_one)

public theorem ENet.relaxBdd {d : ∀ i, Deg (L i) ℝ} (h : ENet l d) (C : RankCone l L M) :
    RelaxBdd l d := h.vRelaxBdd C

public theorem ENet.test
    {d : ∀ i, Deg (L i) (Form v)} (h : ENet l d)
    {a : ι → Form v} {A} (ha : Tendsto a l (𝓝 A)) (hn : ∀ᶠ i in l, 0 ≤ a i) :
    ENet l (fun i => (d i).test (a i)) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c * (A.dot 1) + 1, ?_⟩

  have t := (Form.tendsto_dot ha (tendsto_const_nhds (x := 1))).const_mul c
  filter_upwards [h, hn, t.eventually (ge_mem_nhds (lt_add_one _))] with i hi hp ht
  exact (hi.test hp).mono ht

end net

section scalar
variable {u : Ultrafilter ι} {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
  {C : RankCone u L M}

public theorem ELimit.bot (h : ELimit C d D) : Recover u C.Rep d D ⊥ ⊥ := by
  obtain ⟨c,hc⟩ := h.net
  have ev := hc.mono (fun i hi => hi.toLaw.bot)
  have lim : Tendsto (fun i => (d i).deg ⊥) u (𝓝 0) :=
    tendsto_const_nhds.congr' (hc.mono fun _ hi => hi.toLaw.deg_bot.symm)
  obtain ⟨hr,le⟩ := h.relax.lower C.lim_bot ev lim
  suffices D.deg ⊥ ≤ 0 from ⟨C.lim_bot,hr,ev,(this.antisymm le).symm ▸ lim⟩
  obtain ⟨x,hx⟩ := h.relax.upper hr
  have t : Tendsto (fun i => len (x i)) u (𝓝 0) := by
    simpa [show C.lim x = ⊥ from hx.rep] using C.tendsto_len' x
  simpa using le_of_tendsto_of_tendsto hx.lim (t.sqrt.const_mul c)
    ((hc.and hx.ev).mono fun i hi => by simpa using hi.1.deg_le hi.2)


public theorem ELimit.top (h : ELimit C d D) : Recover u C.Rep d D ⊤ ⊤ := by
  obtain ⟨c,hc⟩ := h.net
  have ev := hc.mono (fun i hi => hi.toEBase.top)
  have lebot (i) (hi : (d i).EBound c) :
      -(c * √(dist ⊥ (⊤ : L i))) ≤ (d i).deg ⊤ := by
    rw [neg_le]
    simpa [hi.toLaw.deg_bot] using hi.sub_deg_top_le hi.toLaw.bot
  obtain ⟨t,-,lim⟩ := h.relax.finite_limit ev ((C.tendsto_dist' ⊥ ⊤).sqrt.const_mul c).neg
    (hc.mono lebot)
  obtain ⟨hr,le⟩ := h.relax.lower C.lim_top ev lim
  suffices D.deg ⊤ ≤ t from ⟨C.lim_top,hr,ev,(this.antisymm le).symm ▸ lim⟩
  obtain ⟨x,hx⟩ := h.relax.upper hr
  have d0 := (C.eq_iff_dist' x ⊤).mp ((show C.lim x = ⊤ from hx.rep).trans C.lim_top.symm)
  simpa using le_of_tendsto_of_tendsto (hx.lim.sub lim) (d0.sqrt.const_mul c)
    ((hc.and hx.ev).mono fun i hi => by simpa using hi.1.sub_deg_top_le hi.2)

end scalar

namespace EILimit
variable {u : Ultrafilter ι} {C : RankCone u L M}
  {d : ∀ i, Deg (L i) (Form v)} {D : Deg M (Form v)}
  {e E} (h : EILimit C d D e E)
  {a : ι → Form v} {A : Form v} (ha : Tendsto a u (𝓝 A)) (hA : A.PD)
include h ha hA

public theorem testPD : ELimit C (fun i => (d i).test (a i)) (D.test A) :=
  ⟨h.net.test ha ((pd_ev ha hA).mono fun _ hi => hi.nonneg),
    h.relax.testPD (h.net.vRelaxBdd C) ha hA⟩

public theorem recover_iff {xs x} :
    Recover u C.Rep (fun i => (d i).test (a i)) (D.test A) xs x ↔
      VRecover u C.Rep d D xs x :=
  h.relax.recover_iff (h.net.vRelaxBdd C) ha hA

omit ha hA

public theorem bot : VRecover u C.Rep d D ⊥ ⊥ :=
  (h.recover_iff tendsto_const_nhds Form.pd_one).mp
    (h.testPD tendsto_const_nhds Form.pd_one).bot

public theorem top : VRecover u C.Rep d D ⊤ ⊤ :=
  (h.recover_iff tendsto_const_nhds Form.pd_one).mp
    (h.testPD tendsto_const_nhds Form.pd_one).top

end EILimit
end OAI.NumberTheory.BSD.RADCOM.Deg
