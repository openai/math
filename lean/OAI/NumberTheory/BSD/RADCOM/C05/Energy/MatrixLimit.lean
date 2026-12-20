module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ScalarLimit
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Blend
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.PDBound
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.ValCone

/-!
# Matrix relaxation and dominance

With eventual EI and uniform growth, vector relaxation exists. Use the
scalar trace relaxation first. At a trace recovered cut, the matrix
degree of recovering representatives has a finite limit. This limit
dominates even for individual moving PSD tests against competitors
that need not have any bounded matrix degree below: split identity into
a small multiple of the test and a remainder, and blend at the two
representatives of the cut with a large but fixed charge. The resulting
lower bound on charged trace energy forces the corresponding lower bound
on relaxed trace degree by the scalar penalty lemma, giving dominance.

Besides existence, PD tests identify laws and recovery and thus yield
the other scalar hypothesis transfers: closedness and bounded growth
for the matrix limit, recovery on flags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy
variable {B : Blocks} {v : Dims B}
variable {ι : Type*} {l : Filter ι} {u : Ultrafilter ι}
variable {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]
variable {d : ∀ i, Deg (L i) (Form v)} {D : Deg M (Form v)}
variable {e : ι → Euler v} {E : Euler v}

variable {a : ι → Form v} {A : Form v}

/-- Criterion from EI inequality alone. -/
theorem ENet.of_pd
    (hd : ∀ᶠ i in l, (d i).EBase ∧ (d i).Ineq (e i))
    (he : Tendsto e l (𝓝 E)) (ha : Tendsto a l (𝓝 A)) (hA : A.PD)
    {b : ℝ} (hb : ∀ᶠ i in l, ((d i).test (a i)).energy ≤ (b : EReal)) :
    ENet l d := by
  obtain ⟨δ,hδ,hA⟩ := hA.exists_smul_sub
  refine ENet.of_bound
    ((((he.norm.mul (ha.norm.pow 2)).const_add b).const_mul 2).sqrt.div_const δ) ?_
  filter_upwards [hd, hb, (ha.sub_const _).eventually (Form.isOpen_pd.mem_nhds hA)] with i h hb hA
  exact Ineq.bound_of_pd h.2 h.1 hδ (sub_nonneg.mp hA.nonneg) hb

theorem EINet.of_pd (hd : ∀ᶠ i in l, (d i).EI (e i))
    (he : Tendsto e l (𝓝 E)) (ha : Tendsto a l (𝓝 A)) (hA : A.PD)
    {b : ℝ} (hb : ∀ᶠ i in l, ((d i).test (a i)).s ≤ b) :
    EINet l d e E := by
  refine ⟨ENet.of_pd (hd.mono fun _ h => ⟨h.toEBase,h.ineq⟩) he ha hA (b := b) ?_,hd,he⟩
  filter_upwards [hd,hb,ha.eventually (Form.isOpen_pd.mem_nhds hA)] with i h hb hp
  rw [← (h.test hp.nonneg).coe_s, EReal.coe_le_coe_iff]
  exact hb

variable {C : RankCone u L M}

private lemma blend {X : Form v} (h : D.EI E)
    (hX : 0 ≤ X) (hY : 0 ≤ 1 - X)
    {x y} (hx : D.Reg x) (hy : D.Reg y) {t : ℝ} (ht : 0 ≤ t) :
    E X (1-X) + t * (X.dot (D.deg y) + (1-X).dot (D.deg x)) +
      t^2 * (size (indic x) ^ 2 - dist (indic x) (indic y) ^ 2) / 2 ≤
        ((D.test 1).charge (indic x) t).s := by
  have hb := h.blend_local (f := 0) (a := ((X,0) : Side v Empty)) (b := (1-X,0))
    (fun i => nomatch i) ⟨hX,le_rfl⟩ ⟨hY,le_rfl⟩ (h.adm_indic hx)
    (y := indic y) (by rw [side_empty]; exact (h.adm_indic hy).test _) ht
  rw [cross_empty, side_empty, side_empty, side_empty, Prod.fst_add,
    show X + (1-X) = 1 by abel, (h.toEBase.test hX).fd_indic, (h.toEBase.test hY).fd_indic] at hb
  exact hb

section trace

variable [FreeUl u] {T : Deg M ℝ}
variable (h : EINet u d e E) (hl : ELimit C (fun i => (d i).test 1) T)
include h hl

private theorem dominance_trace
    {xs ys x} (hx : Recover u C.Rep (fun i => (d i).test 1) T xs x)
    {m} (hm : Tendsto (fun i => (d i).deg (xs i)) u (𝓝 m))
    (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i)
    (hy : C.Rep ys x) {rs : ι → ℝ} {r} (hr : Tendsto rs u (𝓝 r))
    (ev : ∀ᶠ i in u, (d i).Reg (ys i) ∧ rs i ≤ (a i).dot ((d i).deg (ys i))) :
    r ≤ A.dot m := by
  obtain ⟨δ,hδ,hA⟩ : ∃ δ : ℝ, 0 < δ ∧ (1-δ • A).PD := by
    have ht : Tendsto (fun t : ℝ => 1 - t • A) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        (tendsto_id (x := 𝓝 0))).smul_const A).const_sub 1
    exact (Eventually.and (eventually_mem_nhdsWithin) (ht.eventually (Form.isOpen_pd.mem_nhds Form.pd_one))).exists
  have tX := ha.const_smul δ
  have tY := tX.const_sub 1
  have tp : Tendsto (fun i => size (indic (xs i)) ^ 2 - dist (indic (xs i)) (indic (ys i)) ^ 2)
      u (𝓝 (size (indic x) ^ 2)) := by
    simpa using (hx.rep.indic.size.pow 2).sub ((hx.rep.indic.dist hy.indic).pow 2)
  have le : δ * r + (1 - δ • A).dot m ≤ T.fd (indic x) := by
    refine (hl.lower_penalty hx.rep.indic (Euler.tendsto_apply h.tendsto tX tY)
      ((hr.const_mul δ).add (Form.tendsto_dot tY hm)) tp ?_).2
    intro t ht
    filter_upwards [h.ei,hx.ev,hn,ev,tY.eventually (Form.isOpen_pd.mem_nhds hA)] with i h hx hX hy hY
    refine le_trans ?_ (blend h (smul_nonneg hδ.le hX) hY.nonneg hx hy.1 ht.le)
    gcongr
    simpa using mul_le_mul_of_nonneg_left hy.2 hδ.le
  have eq : T.deg x = (1 : Form v).dot m :=
    tendsto_nhds_unique hx.lim (Form.tendsto_dot tendsto_const_nhds hm)
  rw [hl.base.fd_indic, eq] at le
  simp at le
  apply le_of_mul_le_mul_left _ hδ
  linarith

private lemma exists_greatest {x} (hx : (attainable u C.Rep d x).Nonempty) :
    ∃ m, IsGreatest (attainable u C.Rep d x) m := by
  have hx' : T.Reg x := by
    obtain ⟨_,_,hr,ev,lim⟩ := hx
    exact (hl.relax.lower hr ev (Form.tendsto_dot tendsto_const_nhds lim)).1
  obtain ⟨xs,hx⟩ := hl.relax.upper hx'
  obtain ⟨m,hm⟩ := (h.net.vRelaxBdd C).finite_limit hx.ev tendsto_const_nhds Form.pd_one
    ⟨_, hx.lim.eventually (le_mem_nhds (sub_one_lt _))⟩
  refine ⟨m, ⟨xs,hx.rep,hx.ev,hm⟩, ?_⟩
  rintro _ ⟨_,hr,ev,lim⟩
  exact le_of_pd_tests fun _ hp => dominance_trace h hl hx hm tendsto_const_nhds
    (Eventually.of_forall fun _ => hp.nonneg) hr (Form.tendsto_dot tendsto_const_nhds lim)
    (ev.mono fun _ hi => ⟨hi,le_rfl⟩)

end trace

/-- Matrix energy limit exists. -/
theorem EINet.limit [FreeUl u] (h : EINet u d e E) (C : RankCone u L M) :
    EILimit C d (vrelax u C.Rep d) e E := by
  have hl := (h.net.test (A := 1) tendsto_const_nhds
    (Eventually.of_forall fun _ => zero_le_one)).limit C
  exact ⟨h, vRelax_iff.mpr fun x => ⟨.rfl, fun hx =>
    Classical.epsilon_spec (exists_greatest h hl hx)⟩⟩

namespace EILimit
variable (h : EILimit C d D e E)
include h

/-- A matrix-regular cut sees the best possible limiting degree in
_every_ moving test direction. Version for asymptotic lower bounds. -/
theorem dominance [FreeUl u]
    (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i)
    {xs x} (hr : C.Rep xs x) (hx : D.Reg x)
    {bs : ι → ℝ} {b} (hb : Tendsto bs u (𝓝 b))
    (ev : ∀ᶠ i in u, (d i).Reg (xs i) ∧ bs i ≤ (a i).dot ((d i).deg (xs i))) :
    b ≤ A.dot (D.deg x) := by
  obtain ⟨_,hy⟩ := h.relax.upper hx
  exact dominance_trace h.toEINet (h.testPD tendsto_const_nhds Form.pd_one)
    (hy.test tendsto_const_nhds) hy.lim ha hn hr hb ev

theorem test_regular [FreeUl u]
    (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i)
    {T : Deg M ℝ} (hl : Relax u C.Rep (fun i => (d i).test (a i)) T)
    {x} (hx : D.Reg x) :
    T.Reg x ∧ T.deg x = A.dot (D.deg x) := by
  obtain ⟨_,hy⟩ := h.relax.upper hx
  obtain ⟨hx',le⟩ := hl.lower hy.rep hy.ev (Form.tendsto_dot ha hy.lim)
  obtain ⟨_,hz⟩ := hl.upper hx'
  exact ⟨hx', (h.dominance ha hn hz.rep hx hz.lim (hz.ev.mono fun _ hi => ⟨hi,le_rfl⟩)).antisymm le⟩

lemma recover_inf_sup {xs ys x y}
    (hx : VRecover u C.Rep d D xs x) (hy : VRecover u C.Rep d D ys y)
    (le : x ≤ y) :
    VRecover u C.Rep d D (xs ⊓ ys) x ∧ VRecover u C.Rep d D (xs ⊔ ys) y := by
  have hl := h.testPD tendsto_const_nhds Form.pd_one
  rw [← h.recover_iff tendsto_const_nhds Form.pd_one,
    ← h.recover_iff tendsto_const_nhds Form.pd_one]
  exact hl.relax.recover_inf_sup C.valCone.repLat (hl.net.base.mono fun _ hi => hi.toLaw)
    (hx.test tendsto_const_nhds) (hy.test tendsto_const_nhds) le

theorem base : D.EBase where
  bot := h.bot.reg
  top := h.top.reg
  sup hx hy := (h.testPD tendsto_const_nhds Form.pd_one).base.sup hx hy
  inf hx hy := (h.testPD tendsto_const_nhds Form.pd_one).base.inf hx hy
  deg_bot := by
    refine tendsto_nhds_unique h.bot.lim (tendsto_const_nhds.congr' ?_)
    exact h.net.base.mono fun _ hi => hi.deg_bot.symm
  supermod hx hy := by
    refine le_of_pd_tests fun _ hp => ?_
    rw [map_add,map_add]
    exact (h.testPD tendsto_const_nhds hp).base.supermod hx hy

theorem flagRec {x} (hx : D.FinReg x) : ∃ xs, FlagRec C d D xs x :=
  exists_flagRec h.net.base h.base (fun _ hx => h.relax.upper hx)
    (fun _ _ _ _ hx hy le => (h.recover_inf_sup hx hy le).2) h.bot h.top hx

theorem flagRec_indic {xs x} (hx : VRecover u C.Rep d D xs x) :
    FlagRec C d D (fun i => indic (xs i)) (indic x) :=
  hx.flagRec_indic h.net.base h.base

theorem flagRec_anchor (s : ℝ) : FlagRec C d D (fun _ => anchor s) (anchor s) :=
  h.top.flagRec_anchor h.net.base h.base s

theorem bound {b : ι → ℝ} {c : ℝ}
    (hd : ∀ᶠ i in u, (d i).EBound (b i)) (hb : Tendsto b u (𝓝 c)) : D.EBound c :=
  bound_of_flagRec h.base (fun hx => h.flagRec hx) hd hb

theorem growth : D.EGrowth := by
  obtain ⟨_,hc⟩ := h.net
  exact (h.bound hc tendsto_const_nhds).eGrowth

theorem system [FreeUl u] : D.ESystem :=
  ⟨h.growth, eClosed_of_tests fun _ hp => (h.testPD tendsto_const_nhds hp).good.closed⟩

end EILimit

lemma FlagRec.test {C : RankCone l L M}
    {xs x} (hx : FlagRec C d D xs x)
    (ha : Tendsto a l (𝓝 A))
    (hd : ∀ᶠ i in l, (d i).EBase) (hD : D.EBase) :
    FlagRec C (fun i => (d i).test (a i)) (D.test A) xs x where
  rep := hx.rep
  reg := hx.reg
  ev := hx.ev
  lim := by
    rw [(hD.adm hx.reg).fd_test]
    refine (Form.tendsto_dot ha hx.lim).congr' ?_
    exact (hd.and hx.ev).mono fun _ hi => ((hi.1.adm hi.2).fd_test _).symm

lemma ENet.charges_form [l.NeBot] {C : RankCone l L M}
    {J : Type*} [Fintype J] {f : ∀ i, J → F (L i)} {g : J → F M}
    {w : ι → J → Form v} {W}
    (h : ENet l d)
    (hf : ∀ j, C.BRep (fun i => f i j) (g j)) (hw : Tendsto w l (𝓝 W))
    (hn : ∀ᶠ i in l, 0 ≤ w i) :
    ENet l (fun i => (d i).charges (f i) (w i)) :=
  h.charges_of_norm hf hw Form.le_norm_one hn

end OAI.NumberTheory.BSD.RADCOM.Deg
