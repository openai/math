module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Flow
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.FlagRecovery
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.UltraPD
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Transform
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BoundOps
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Penalty

/-!
# Scalar energy limits

For the ultrafilter limits of degree systems with uniform growth:

* Relaxation has endpoint and flag recovery; converging slopes.
* Under countable incompleteness, relaxation is closed and hence gives
  a good energy.
* Bounded charges commute with relaxation (also vector-valued) and
  scalar energy limits with unchanged escape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {ι : Type*} {l : Filter ι} {u : Ultrafilter ι}

section plus

variable {L : ι → Type*} {M : Type*} {rep : (∀ i, L i) → M → Prop}

lemma relax_iff_vRelax {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ} :
    Relax l rep d D ↔ RelaxBdd l d ∧ VRelax l rep d D := by
  constructor
  · exact fun h => ⟨h.bdd,h.lower, fun hx => (h.upper hx).imp fun _ => vRecover_iff_recover.mpr⟩
  · exact fun h => ⟨h.1,h.2.lower, fun hx => (h.2.upper hx).imp fun _ => vRecover_iff_recover.mp⟩

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {d : ∀ i, Deg (L i) V} {D : Deg M V}
variable {f : ∀ i, L i → V} {F : M → V}
  (lim : ∀ {xs x}, rep xs x → Tendsto (fun i => f i (xs i)) l (𝓝 (F x)))
include lim

lemma vRecover_plus {xs x} :
    VRecover l rep (fun i => (d i).plus (f i)) (D.plus F) xs x ↔
      VRecover l rep d D xs x := by
  constructor
  · exact fun h => ⟨h.rep,h.reg,h.ev,by simpa using h.lim.sub (lim h.rep)⟩
  · exact fun h => ⟨h.rep,h.reg,h.ev,h.lim.add (lim h.rep)⟩

lemma VRelax.plus [PartialOrder V] [IsOrderedAddMonoid V] (h : VRelax l rep d D) :
    VRelax l rep (fun i => (d i).plus (f i)) (D.plus F) where
  lower {xs x s} hr ev ht := by
    obtain ⟨hx,le⟩ := h.lower (s := s-F x) hr ev (by simpa using ht.sub (lim hr))
    exact ⟨hx, sub_le_iff_le_add.mp le⟩
  upper hx := (h.upper hx).imp fun _ => (vRecover_plus @lim).mpr

end plus

variable {J : Type*} [Fintype J]
variable {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]
variable {f : ∀ i, J → F (L i)} {g : J → F M}

section vector

variable [l.NeBot] {C : RankCone l L M}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {d : ∀ i, Deg (L i) V} {D : Deg M V}
variable {a : ι → J → V} {A : J → V}

/-- Pass growth bound by flag recovery. -/
theorem bound_of_flagRec [PartialOrder V] [OrderClosedTopology V] [One V]
    (hD : D.EBase) (hr : ∀ {x}, D.FinReg x → ∃ xs, FlagRec C d D xs x)
    {b : ι → ℝ} {B : ℝ} (hd : ∀ᶠ i in l, (d i).EBound (b i)) (hb : Tendsto b l (𝓝 B)) :
    D.EBound B where
  toEBase := hD
  nonneg := ge_of_tendsto hb (hd.mono fun _ hi => hi.nonneg)
  bound x hx := by
    obtain ⟨xs,hx⟩ := hr hx
    refine le_of_tendsto_of_tendsto hx.lim ((hb.mul hx.rep.size).smul tendsto_const_nhds) ?_
    exact (hd.and hx.ev).mono fun _ hi => hi.1.bound _ hi.2

omit [l.NeBot] in
lemma ENet.of_bound [One V] [PartialOrder V] [ZeroLEOneClass V] [SMulPosMono ℝ V]
    {b : ι → ℝ} {B : ℝ} (hb : Tendsto b l (𝓝 B))
    (hd : ∀ᶠ i in l, (d i).EBound (b i)) :
    ENet l d :=
  ⟨B+1,(hd.and (hb.eventually (ge_mem_nhds (lt_add_one _)))).mono fun _ hi => hi.1.mono hi.2⟩

variable (hf : ∀ j, C.BRep (fun i => f i j) (g j)) (ha : Tendsto a l (𝓝 A))
include hf ha

theorem tendsto_charge_sum {xs x} (hx : C.BRep xs x) :
    Tendsto (fun i => ∑ j, pair (f i j) (xs i) • a i j) l (𝓝 (∑ j, pair (g j) x • A j)) :=
  tendsto_finsetSum _ fun j _ => ((hf j).pair hx).smul (tendsto_pi_nhds.mp ha j)

theorem vRecover_charges {xs x} :
    VRecover l C.Rep (fun i => (d i).charges (f i) (a i)) (D.charges g A) xs x ↔
      VRecover l C.Rep d D xs x :=
  vRecover_plus fun hx => tendsto_charge_sum hf ha hx.indic

variable [PartialOrder V]

theorem FlagRec.charges [CompleteSpace V]
    {xs x} (hx : FlagRec C d D xs x)
    (hd : ∀ᶠ i in l, (d i).EBase) (hD : D.EBase) :
    FlagRec C (fun i => (d i).charges (f i) (a i)) (D.charges g A) xs x where
  rep := hx.rep
  reg := hx.reg
  ev := hx.ev
  lim := by
    rw [(hD.adm hx.reg).fd_charges]
    exact (hx.lim.add (tendsto_charge_sum hf ha hx.rep)).congr'
      ((hd.and hx.ev).mono fun _ hi => ((hi.1.adm hi.2).fd_charges _ _).symm)

variable [IsOrderedAddMonoid V]

theorem VRelax.charges (h : VRelax l C.Rep d D) :
    VRelax l C.Rep (fun i => (d i).charges (f i) (a i)) (D.charges g A) :=
  h.plus fun hx => tendsto_charge_sum hf ha hx.indic

theorem ENet.charges_of_norm [One V] [ZeroLEOneClass V] [SMulPosMono ℝ V] [CompleteSpace V]
    (h : ENet l d) (hV : ∀ v : V, v ≤ ‖v‖ • (1 : V))
    (hn : ∀ᶠ i in l, 0 ≤ a i) :
    ENet l (fun i => (d i).charges (f i) (a i)) := by
  obtain ⟨c,hc⟩ := h
  exact ENet.of_bound ((tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_pi_nhds.mp ha j).norm.mul (hf j).size).const_add c)
    ((hc.and hn).mono fun _ hi => hi.1.charges_of_norm hV _ hi.2)

end vector

variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {a : ι → J → ℝ} {A : J → ℝ}

section
variable [l.NeBot] {C : RankCone l L M}
  (hf : ∀ j, C.BRep (fun i => f i j) (g j)) (ha : Tendsto a l (𝓝 A))
include hf ha

lemma recover_charges {xs x} :
    Recover l C.Rep (fun i => (d i).charges (f i) (a i)) (D.charges g A) xs x ↔
      Recover l C.Rep d D xs x := by
  rw [← vRecover_iff_recover, ← vRecover_iff_recover]
  exact vRecover_charges hf ha

theorem ENet.charges_real (h : ENet l d)
    (hn : ∀ᶠ i in l, 0 ≤ a i) :
    ENet l (fun i => (d i).charges (f i) (a i)) :=
  h.charges_of_norm hf ha (fun v => by simpa using le_abs_self v) hn

/-- No sign needed for relaxation itself. -/
theorem Relax.charges (h : Relax l C.Rep d D) :
    Relax l C.Rep (fun i => (d i).charges (f i) (a i)) (D.charges g A) := by
  rw [relax_iff_vRelax] at h ⊢
  refine ⟨?_, h.2.charges hf ha⟩
  obtain ⟨c,hc⟩ := h.1
  obtain ⟨b,hb⟩ := ((tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_pi_nhds.mp ha j).norm.mul (hf j).size).mul C.tendsto_total'.sqrt).isBoundedUnder_le
  refine ⟨b+c,(hc.and (eventually_map.mp hb)).mono ?_⟩
  rintro i ⟨hc,hb⟩ x hx
  exact (sub_le_iff_le_add.mp ((Real.sub_le_dist _ _).trans
    (((d i).dist_deg_charge_sum_le _ _ x).trans hb))).trans (by gcongr; exact hc hx)

theorem ELimit.charges (h : ELimit C d D) (hn : ∀ᶠ i in l, 0 ≤ a i) :
    ELimit C (fun i => (d i).charges (f i) (a i)) (D.charges g A) :=
  ⟨h.net.charges_real hf ha hn, h.relax.charges hf ha⟩

end

/-- Scalar relaxation exists and gives an energy limit. -/
theorem ENet.limit [FreeUl u] (h : ENet u d) (C : RankCone u L M) :
    ELimit C d (relax u C.Rep d) :=
  ⟨h, (h.relaxBdd C).relax C.valCone RankLat.dist_eq_d1⟩

namespace ELimit
variable {C : RankCone u L M} (h : ELimit C d D)
include h

theorem base : D.EBase := h.relax.eBase h.net.base h.bot h.top

theorem flagRec {x} (hx : D.FinReg x) : ∃ xs, FlagRec C d D xs x :=
  h.relax.flagRec h.net.base h.bot h.top hx

theorem flagRec_indic {xs x} (hx : Recover u C.Rep d D xs x) :
    FlagRec C d D (fun i => indic (xs i)) (indic x) :=
  (vRecover_iff_recover.mpr hx).flagRec_indic h.net.base h.base

theorem flagRec_anchor (s : ℝ) : FlagRec C d D (fun _ => anchor s) (anchor s) :=
  (vRecover_iff_recover.mpr h.top).flagRec_anchor h.net.base h.base s

theorem bound {b : ι → ℝ} {B : ℝ}
    (hd : ∀ᶠ i in u, (d i).EBound (b i)) (hb : Tendsto b u (𝓝 B)) : D.EBound B :=
  bound_of_flagRec h.base (fun hx => h.flagRec hx) hd hb

theorem fin : D.EFin := by
  obtain ⟨c,hc⟩ := h.net
  exact (h.bound hc tendsto_const_nhds).eFin

theorem good [FreeUl u] : D.EGood :=
  ⟨h.fin, h.relax.closed C.valCone RankLat.dist_eq_d1⟩

theorem flow : Flow u d D := by
  have hr : Relaxed u ⊤ ⊤ C.Rep d D :=
    ⟨h.relax,C.valCone,Eventually.of_forall (fun _ _ _ => le_top),_,h.bot.reg⟩
  exact Flow.of_H h.net h.fin C.tendsto_total' h.top.lim
    (fun _ => hr.tendsto_H tendsto_const_nhds)

theorem escape_charges
    (hf : ∀ j, C.BRep (fun i => f i j) (g j)) (ha : Tendsto a u (𝓝 A))
    (hn : ∀ᶠ i in u, 0 ≤ a i) :
    escape u (fun i => (d i).charges (f i) (a i)) (D.charges g A) = escape u d D :=
  h.flow.escape_charges (h.charges hf ha hn).flow (fun j => (hf j).uniform) hn ha.isBoundedUnder_le

/-- Energy increment under charges passes to the limit. -/
theorem tendsto_s_charges
    (hf : ∀ j, C.BRep (fun i => f i j) (g j)) (ha : Tendsto a u (𝓝 A))
    (hn : ∀ᶠ i in u, 0 ≤ a i) :
    Tendsto (fun i => ((d i).charges (f i) (a i)).s) u
      (𝓝 ((D.charges g A).s + escape u d D)) := by
  rw [← h.escape_charges hf ha hn]
  exact (h.charges hf ha hn).flow.tendsto_s_escape

variable {xs : ∀ i, F (L i)} {x : F M}

theorem tendsto_s_charge (hx : C.BRep xs x) {t} (ht : 0 ≤ t) :
    Tendsto (fun i => ((d i).charge (xs i) t).s) u
      (𝓝 ((D.charge x t).s + escape u d D)) := by
  simp only [charge_eq_charges]
  exact h.tendsto_s_charges (fun _ => hx) tendsto_const_nhds (Eventually.of_forall fun _ _ => ht)

variable [FreeUl u]

/-- Lower bounds by quadratics on the charged energies give lower bounds
on the limit degree. First limit along the family for each charge, then
send the charge strength to infinity to recover the degree; the escape
contribution disappears. -/
theorem lower_penalty
    (hx : C.BRep xs x) {bs rs ps : ι → ℝ} {b r : ℝ}
    (hb : Tendsto bs u (𝓝 b)) (hr : Tendsto rs u (𝓝 r))
    (hp : Tendsto ps u (𝓝 (size x ^ 2)))
    (he : ∀ t > 0, ∀ᶠ i in u,
      bs i + t * rs i + t^2 * ps i / 2 ≤ ((d i).charge (xs i) t).s) :
    D.Adm x ∧ r ≤ D.fd x := by
  rw [h.good.iff_penalty]
  intro s hs
  have hl : Tendsto (fun t => (b - escape u d D) / t + r) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const r
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop s] with t hst
  have ht := hs.trans_le hst
  have le := le_of_tendsto_of_tendsto
    ((hb.add (hr.const_mul t)).add ((hp.const_mul (t^2)).div_const 2))
    (h.tendsto_s_charge hx ht.le) (he _ ht)
  refine le_trans ?_ (h.fin.penalty_antitone x hs hst)
  rw [penalty, le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  linarith

/-- Flag lower bounds also pass to the limit. -/
theorem lower_fd
    (hx : C.BRep xs x) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs u (𝓝 r))
    (he : ∀ᶠ i in u, (d i).Adm (xs i) ∧ rs i ≤ (d i).fd (xs i)) :
    D.Adm x ∧ r ≤ D.fd x := by
  refine h.lower_penalty hx (tendsto_const_nhds (x := 0)) hr (hx.size.pow 2) ?_
  intro t ht
  filter_upwards [h.net.fin, he] with i hi hx
  have le := hx.2.trans (hi.fd_le_penalty hx.1 ht)
  rw [penalty, le_div_iff₀ ht] at le
  linarith

end ELimit

end OAI.NumberTheory.BSD.RADCOM.Deg
