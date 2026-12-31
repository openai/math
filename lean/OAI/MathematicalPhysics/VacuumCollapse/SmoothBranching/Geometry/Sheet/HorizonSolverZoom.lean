module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonSolverEdge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Strict parameter continuation

Provides `ParameterAPI`.

Uniform high comparison near a strict model and fixed period. First use
static persistence and isolation: this also selects one nearby valid sheet
and makes the selection independent of any recipes.

For joint convergence (the key issue is transverse derivatives),
the argument is:

* At each nearby standard parameter one can recenter around its selected
  sheet. Static persistence about that model again suffices for pointwise
  convergence.
* Apply the graph transform with **extra base variables** (stationary under
  the block maps). Use smooth families restricted from small parameter balls
  and lifted to a sphere for the base, projecting to the parameters.
  On an infinitesimal parameter scale the limit system has a common strict
  sheet in every fiber and meets exactly our bunching hypotheses.
  Thus the solution tracks to high order on this scale. It is still the
  selected sheet, by isolation.
* By underspill, on a small fixed scale we therefore have uniform bounds
  through k+1 derivatives. Now Ascoli yields joint C^k convergence.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
noncomputable section

section

open Bichar Ultra Filter Set Framing
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Normed

attribute [local instance] makeRay makeTransfer

namespace Zoom
open SmoothBranching.Extensions Ultra.Extensions

variable {k : ℕ} {σ P : ℝ} {h : Sheet} {g₀ : Met} {g : Hy Met}

/-! ## Single persistence with isolation -/

lemma reduce (hp : 0 < P) (s : ℝ) : ∃ n : ℤ, s + n • P ∈ Icc 0 P := by
  obtain ⟨n,hn⟩ := (existsUnique_add_zsmul_mem_Ico hp s 0).exists
  rw [zero_add] at hn
  exact ⟨_,Ico_subset_Icc_self hn⟩

lemma shift_many (hp : h.shift P = h) (n : ℤ) : h.shift (n • P) = h := by
  simpa only [zero_add,shift_zero] using (shift_periodic hp).zsmul n 0

lemma close_Icc (hp : 0 < P) (hc : h.Canonical) (hh : h.shift P = h)
    {K : Sheet} (hc' : K.Canonical) (hh' : K.shift P = K) {δ : ℝ}
    (hd : ∀ s ∈ Icc 0 P, ∀ x, rad x = 1 → dist (h.state (s,x)) (K.state (s,x)) ≤ δ) :
    h.Close δ K := by
  intro s x
  obtain ⟨n,hn⟩ := reduce hp s
  rw [← hc, ← hc', ← shift_many hh n, ← shift_many hh' n]
  exact hd _ hn _ (rad_angle _)

lemma close_tracks {K : Hy Sheet} (hv : h.Valid g₀) (hp : h.Periodic g₀ P)
    (hK : Ev (K.Canonical ∧ K.shift P = K)) {m : ℕ∞ω} (ht : Tracks m K 0 h)
    {δ : ℝ} (hd : 0 < δ) : Ev (h.Close δ K) := by
  have he : Ev (∀ s ∈ Icc 0 P, ∀ x, rad x = 1 →
      dist (h.state (s,x)) (K.state (s,x)) ≤ δ) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_,_,ns⟩ := isCompact_Icc.exists_near hs
    obtain ⟨_,hx₀,nx⟩ := (isCompact_rad_eq 1).exists_near hx
    have nd := (hv.reg.tracks.near hx₀ ns nx).tendsto.dist (ht.near hx₀ ns nx).tendsto
    simp only [dist_self,add_zero] at nd
    exact nd.eventually (eventually_le_nhds hd)
  filter_upwards [hK,he] with i hK he
  exact close_Icc hp.pos hv.canonical hp.sheet hK.1 hK.2 he

lemma isolated {G : Met} {K : Sheet} {T δ : ℝ} (hv : K.Valid G)
    (hw : Wedge G Corr.unit K σ 1 T δ) (hc : h.Close (δ/2) K) :
    h.Isolates G σ (δ/2) K := by
  intro s e hu he
  refine (normed_eq hu).symm.trans (hw.unique fun t ht => ?_)
  obtain ⟨hl,hd⟩ := he t ht
  refine ⟨hl,?_⟩
  rw [hv.raw.drift_unit,normed_eq hl.rad_pRay,defect,← dist_eq_norm]
  rw [defect,← dist_eq_norm] at hd
  exact (dist_triangle _ _ _).trans ((add_le_add hd (hc _ _)).trans
    (by simp))

structure Anchor (k : ℕ) (P σ : ℝ) (h : Sheet) (g₀ : Met) : Prop where
  order : 2 ≤ k
  sign : |σ| = 1
  valid : h.Valid g₀
  periodic : h.Periodic g₀ P
  strict : h.Strict g₀ σ (k+3)

lemma single [QuotientAPI] (ha : Anchor k P σ h g₀)
    (hp : Ev (Bichar.shift P g = g))
    (hm : ∀ s x, rad x = 1 → ∀ᶠ z in 𝓝 (h.pt s x), MetricMatchAt k g₀ g z) :
    (∃ δ : ℝ, 0 < δ ∧ Ev (h.Success g k P σ δ)) ∧
      Tracks k (h.persist g) 0 h ∧ (∀ ε : ℝ, 0 < ε → Ev (h.Close ε (h.persist g))) := by
  let U := interior {z | MetricMatchAt k g₀ g z}
  have hd (z) (hz : z ∈ U) : MetricMatchAt k g₀ g z := interior_subset hz
  have hf : FixedModel k True g Corr.unit g₀ h U P := {
    valid := ha.valid
    periodic := ha.periodic
    inside s x hx := mem_interior_iff_mem_nhds.mpr (hm s x hx)
    metric_period := hp
    corr_period := ev_const.mpr rfl
    weak := by
      have ht : TendsCOn 2 uf (fun _ => g) g₀ U := fun z hz =>
        (hd z hz).tends.of_le (by exact_mod_cast (show 2 ≤ k+3 by omega))
      exact (plus_of_tends (baseLimit_of_sliced isOpen_interior ht
        (fun z hz => (hd z hz).sliced) (fun z hz => (hd z hz).ev_sliced)) ht).toWeak
    regular z hz := ((hd z hz).tends.eventually_contDiffAt le_rfl (by generalize k+3 = n; simp)).mono
      fun _ hc => ⟨hc,Corr.regular_unit ..⟩
    higher _ := ⟨fun z hz => (hd z hz).tends,ev_const.mpr rfl⟩
  }
  obtain ⟨K,ho,hs,T,δ,-,hd,hw⟩ := hf.strict ha.order ha.sign ha.strict
  have hc (ε) (he : 0 < ε) : Ev (h.Close ε K) :=
    close_tracks ha.valid ha.periodic
      (by filter_upwards [ho.valid,ho.periodic] with i hv hp using ⟨hv.canonical,hp.sheet⟩)
      ho.ordinary he
  have hk : Ev (h.Success g k P σ (δ/2) ∧ h.persist g = K) := by
    filter_upwards [ho.valid,ho.periodic,ho.reg,hs,hw,hc _ (half_pos hd)] with i hv hp hr hs hw hc
    have hi := isolated hv hw hc
    have hsel := hi.selected ha.valid.canonical hv hc
    refine ⟨⟨?_,?_,?_,?_,?_⟩,hsel.persist⟩ <;> rwa [hsel.persist]
  refine ⟨⟨_,half_pos hd,hk.mono And.left⟩,track_congr (ho.higher trivial)
    (hk.mono fun h => h.2.symm),fun ε he => ?_⟩
  filter_upwards [hk,hc ε he] with i hk hc
  rwa [hk.2]

/-! ## Reselecting near the anchor -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Base (k : ℕ) (P σ : ℝ) (h : Sheet) (G₀ : E → Met) (G : Hy (E → Met)) (a : E) : Prop
    extends Anchor k P σ h (G₀ a) where
  p_limit : ∀ᶠ b in 𝓝 a, Bichar.shift P (G₀ b) = G₀ b
  p_ev : ∀ᶠ y in uf ×ˢ 𝓝 a, Bichar.shift P (@G y.1 y.2) = @G y.1 y.2
  near (s x) : rad x = 1 → ∀ᶠ z in 𝓝 (a,h.pt s x), FamilyMatchAt k G₀ G z

variable {G₀ : E → Met} {G : Hy (E → Met)} {a : E}

lemma shrink {g : Met} {δ ε : ℝ} (hs : h.Success g k P σ δ)
    (hc : h.Close ε (h.persist g)) (he : ε ≤ δ) : h.Success g k P σ ε where
  valid := hs.valid
  close := hc
  unique hv hc := hs.unique hv (hc.mono he)
  periodic := hs.periodic
  reg := hs.reg
  strict := hs.strict
  isolates s e hu hy := hs.isolates s e hu (fun t ht =>
    ⟨(hy t ht).1,(hy t ht).2.trans he⟩)

namespace Base

variable (hf : Base k P σ h G₀ G a)
include hf

lemma slice {b : Hy E} (nb : Near (𝓝 a) b) (s x) (hx : rad x = 1) :
    ∀ᶠ z in 𝓝 (h.pt s x), MetricMatchAt k (G₀ a) (G b) z :=
  ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hf.near s x hx)).mono
    fun _ hz => hz.slice nb

lemma limit : Base k P σ h G₀ G₀ a where
  toAnchor := hf.toAnchor
  p_limit := hf.p_limit
  p_ev := tendsto_snd.eventually hf.p_limit
  near s x hx := (hf.near s x hx).eventually_nhds.mono fun _ hz =>
    ⟨hz.self_of_nhds.tends.contDiffAt.tendsCAt,hz.self_of_nhds.sliced,
      tendsto_snd.eventually (hz.mono fun _ h => h.sliced)⟩

variable [QuotientAPI]

lemma close {b : Hy E} (nb : Near (𝓝 a) b) {ε} (he : 0 < ε) :
    Ev (h.Close ε (h.persist (G b))) :=
  (single hf.toAnchor (ev_prod_iff.mp hf.p_ev _ nb) (hf.slice nb)).2.2 _ he

lemma wide : ∃ δ, 0 < δ ∧ ∀ ε ∈ Ioc 0 δ,
    ∀ᶠ y in uf ×ˢ 𝓝 a, h.Success (@G y.1 y.2) k P σ ε := by
  have he : ∃ δ ∈ Ioc 0 1, Ev (∀ b ∈ Metric.ball a δ, ∃ d ≥ δ, h.Success (G b) k P σ d) := by
    apply GGT.small zero_lt_one
    intro δ nd
    have nd' := nd.tendsto.mono_right nhdsWithin_le_nhds
    refine ev_forall.mpr fun b => ev_imp.mpr fun hb => ?_
    have nb : Near (𝓝 a) b := tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hb.mono fun hb => le_of_lt hb) nd')
    obtain ⟨d,hd,hs⟩ := (single hf.toAnchor (ev_prod_iff.mp hf.p_ev _ nb) (hf.slice nb)).1
    filter_upwards [hs,nd'.eventually (eventually_le_nhds hd)] with i hs hd using ⟨d,hd,hs⟩
  obtain ⟨δ,hd,hs⟩ := he
  refine ⟨δ,hd.1,fun ε he => ev_prod_iff.mpr fun b nb => ?_⟩
  filter_upwards [hs,hf.close nb he.1,nb.tendsto (Metric.ball_mem_nhds a hd.1)] with i hs hc hb
  obtain ⟨d,hd,hs⟩ := hs b hb
  exact shrink hs hc (he.2.trans hd)

lemma both : ∃ δ, 0 < δ ∧
    (∀ᶠ b in 𝓝 a, h.Success (G₀ b) k P σ δ) ∧
    (∀ᶠ y in uf ×ˢ 𝓝 a, h.Success (@G y.1 y.2) k P σ δ) := by
  obtain ⟨d,hd,hs⟩ := hf.wide
  obtain ⟨e,he,hs'⟩ := hf.limit.wide
  have hp := lt_min hd he
  refine ⟨_,hp,eventually_iff_near.mpr ?_,hs _ ⟨hp,min_le_left ..⟩⟩
  exact ev_prod_iff.mp (hs' _ ⟨hp,min_le_right ..⟩)

end Base

lemma move_ev {α : Type*} [TopologicalSpace α] {x : α} {p : UIdx × α → Prop}
    (hp : ∀ᶠ y in uf ×ˢ 𝓝 x, p y) : ∀ᶠ x' in 𝓝 x, ∀ᶠ y in uf ×ˢ 𝓝 x', p y := by
  obtain ⟨_,h,_,h',hs⟩ := eventually_prod_iff.mp hp
  exact h'.eventually_nhds.mono fun _ ha => eventually_prod_iff.mpr ⟨_,h,_,ha,hs⟩

lemma period_add (hp : Bichar.shift P g₀ = g₀) (n : ℤ) (z : V 4) :
    g₀ (z + tx (n • P) 0) = g₀ z := by
  have he := (regionShift_periodic hp).zsmul n 0
  simp only [zero_add, Bichar.shift_zero] at he
  exact congrFun he z

lemma pump {z : E × V 4} (n : ℤ)
    (hp : ∀ᶠ b in 𝓝 z.1, Bichar.shift P (G₀ b) = G₀ b)
    (hq : ∀ᶠ y in uf ×ˢ 𝓝 z.1, Bichar.shift P (@G y.1 y.2) = @G y.1 y.2)
    (hm : FamilyMatchAt k G₀ G (z.1,z.2 + tx (n • P) 0)) :
    FamilyMatchAt k G₀ G z := by
  let f : E × V 4 → E × V 4 := fun x => (x.1,x.2 + tx (n • P) 0)
  have hf : ContDiffAt ℝ (k+3 : ℕ) f z :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const)
  have tu := continuous_fst.continuousAt (x := z) |>.tendsto
  have h := (tendsto_fst.prodMk (tu.comp tendsto_snd)).eventually hq
  refine ⟨(hf.tendsCAt.andThen hm.tends).congr
    (h.mono fun _ hp => period_add hp n _)
    ((tu.eventually hp).mono fun _ hp => period_add hp n _),?_,?_⟩
  · rw [← period_add hp.self_of_nhds n]
    exact hm.sliced
  · have he := (tendsto_fst.prodMk
      (hf.continuousAt.tendsto.comp tendsto_snd)).eventually hm.ev_sliced
    filter_upwards [he,h] with y hy hp
    simp only [Function.comp_apply] at hp
    rw [← period_add hp n]
    exact hy

lemma base_Icc (ha : Anchor k P σ h (G₀ a))
    (hp : ∀ᶠ b in 𝓝 a, Bichar.shift P (G₀ b) = G₀ b)
    (hq : ∀ᶠ y in uf ×ˢ 𝓝 a, Bichar.shift P (@G y.1 y.2) = @G y.1 y.2)
    (hm : ∀ s ∈ Icc 0 P, ∀ x, rad x = 1 →
      ∀ᶠ z in 𝓝 (a,h.pt s x), FamilyMatchAt k G₀ G z) :
    Base k P σ h G₀ G a := by
  refine ⟨ha,hp,hq,fun s x hx => ?_⟩
  obtain ⟨n,hn⟩ := reduce ha.periodic.pos s
  let l := 𝓝 (a,h.pt s x)
  have ta : Tendsto Prod.fst l (𝓝 a) := continuous_fst.continuousAt
  have tf : Tendsto (fun z => (z.1,z.2 + tx (n • P) 0)) l (𝓝 (a,h.pt (s+n • P) x)) := by
    rw [← shift_pt, shift_many ha.periodic.sheet]
    exact ta.prodMk_nhds (continuous_snd.continuousAt.tendsto.add_const _)
  filter_upwards [ta.eventually hp.eventually_nhds,ta.eventually (move_ev hq),
    tf.eventually (hm _ hn x hx)] with z hp hq hm
  exact pump n hp hq hm

def anchorAt (h : Sheet) (G₀ : E → Met) (b : E) := h.persist (G₀ b)

lemma Base.recenter [QuotientAPI] (hf : Base k P σ h G₀ G a) :
    ∀ᶠ b in 𝓝 a, Base k P σ (anchorAt h G₀ b) G₀ G b := by
  let U := interior {z | FamilyMatchAt k G₀ G z}
  have hc : ∀ᶠ b in 𝓝 a, ∀ s ∈ Icc 0 P, ∀ x, rad x = 1 →
      (b,(anchorAt h G₀ b).pt s x) ∈ U := by
    refine eventually_iff_near.mpr fun b nb => ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨s₀,-,ns⟩ := isCompact_Icc.exists_near hs
    obtain ⟨x₀,hx₀,nx⟩ := (isCompact_rad_eq 1).exists_near hx
    have ht : Tracks k (anchorAt h G₀ b) 0 h :=
      (single hf.toAnchor (nb.tendsto.eventually hf.p_limit) (hf.limit.slice nb)).2.1
    have ne := (ht.phase s₀ hx₀).uf_near (ns.tendsto.prodMk_nhds nx.tendsto)
    simp only [add_zero] at ne
    have hu : (a,h.pt s₀ x₀) ∈ U := mem_interior_iff_mem_nhds.mpr (hf.near _ _ hx₀)
    exact (nb.tendsto.prodMk_nhds (near_tx ns ne.fst).tendsto)
      (isOpen_interior.mem_nhds hu)
  obtain ⟨_,-,hs,-⟩ := hf.both
  filter_upwards [hs,hc,hf.p_limit.eventually_nhds,move_ev hf.p_ev] with b hs hc hp hq
  exact base_Icc ⟨hf.order,hf.sign,hs.valid,hs.periodic,hs.strict⟩ hp hq
    (fun s ht x hx => mem_interior_iff_mem_nhds.mp (hc s ht x hx))

namespace Base

variable [QuotientAPI] (hf : Base k P σ h G₀ G a)
include hf

/-- Two selections agree on a neighborhood of the new anchor. -/
lemma overlap :
    ∀ᶠ b in 𝓝 a, ∀ᶠ y in uf ×ˢ 𝓝 b,
      (anchorAt h G₀ b).persist (@G y.1 y.2) = h.persist (@G y.1 y.2) := by
  obtain ⟨δ,hd,-,hs⟩ := hf.both
  have hc : ∀ᶠ b in 𝓝 a, h.Close (δ/2) (anchorAt h G₀ b) :=
    eventually_iff_near.mpr fun _ nb => hf.limit.close nb (half_pos hd)
  filter_upwards [move_ev hs,hc,hf.recenter] with b hs hc hb
  refine ev_prod_iff.mpr fun b' nb => ?_
  obtain ⟨⟨_,_,hs'⟩,-,hc'⟩ :=
    single hb.toAnchor (ev_prod_iff.mp hb.p_ev _ nb) (hb.slice nb)
  filter_upwards [ev_prod_iff.mp hs _ nb,hs',hc' _ (half_pos hd)] with i hs hs' hc'
  exact hs.unique hs'.valid fun s x =>
    (dist_triangle _ _ _).trans ((add_le_add (hc s x) (hc' s x)).trans (add_halves _).le)

/-- Convergence at a fixed parameter. -/
lemma here (s x) :
    Near (𝓝 (h.state (s,x))) ((h.persist (G a)).state (s,x)) := by
  have na : Near (𝓝 a) a := tendsto_const_nhds
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  exact (hf.close na (half_pos he)).mono fun hc =>
    lt_of_eq_of_lt (dist_comm ..) ((hc s x).trans_lt (half_lt_self he))

lemma pointwise :
    ∀ᶠ b in 𝓝 a, ∀ s x,
      Near (𝓝 ((h.persist (G₀ b)).state (s,x))) ((h.persist (G b)).state (s,x)) := by
  filter_upwards [hf.recenter,hf.overlap] with b hb he
  intro s x
  exact near_change (hb.here s x) ((ev_prod_iff.mp he b tendsto_const_nhds).mono
    fun he => congrArg (fun K : Sheet => K.state (s,x)) he)

end Base

/-! ## Joint solver on a shrinking parameter scale -/

lemma Base.ray [FiniteDimensional ℝ E] (hf : Base k P σ h G₀ G a)
    (s x t) :
    TendsCAt (k+2 : ℕ) uf (fun _ y => inputs (pRay (G y.1)) y.2)
      (fun y => inputs (pRay (G₀ y.1)) y.2) (a,s,h.phase s x,t) ∧
    (∀ᶠ y in uf ×ˢ 𝓝 (a,s,h.phase s x,t),
      Lives (@G y.1 y.2.1) y.2.2.1 y.2.2.2.1 y.2.2.2.2) := by
  have hl := hf.valid.lives s x t
  have hp : Along (G₀ a) s (h.phase s x) t fun z =>
      PlotAt (((k+2:ℕ):ℕ∞ω)+1) uf (fun _ => G) G₀ (a,z) := by
    intro u hu
    have he : event (G₀ a) s (h.phase s x) u = h.pt u (h.step (G₀ a) s x u) := by
      rw [pt, ← hf.valid.invariant]
      rfl
    rw [he, ← Nat.cast_succ]
    have hm := hf.near u _ (h.rad_step (G₀ a) s x u)
    have hc := hm.self_of_nhds
    exact plotAt_of_sliced hc.tends (by exact_mod_cast (show 2 ≤ k+3 by omega))
      (hm.mono fun _ h => h.sliced) hc.ev_sliced
  obtain ⟨ht,hi,-⟩ := hl.tends_param (by exact_mod_cast (show 1 ≤ k+2 by omega)) (by simp) hp
  exact ⟨ht.andThen (cd_normed hl.finish.2).tendsCAt,hi⟩

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {B : GGT.Retract D}
  {b : Hy (D → E)}

structure Tiny (k : ℕ) (P σ : ℝ) (h : Sheet) (G₀ : E → Met) (G : Hy (E → Met))
    (a : E) (B : GGT.Retract D) (b : Hy (D → E)) : Prop
    extends Base k P σ h G₀ G a where
  shrink : ∀ x ∈ B.K, TendsCAt (k+2 : ℕ) uf (fun _ => b) (fun _ => a) x

def tiny (h : Sheet) (G : E → Met) (b : D → E) : Frame D :=
  ⟨fun d => G (b d),Corr.unit,h,1⟩

namespace Tiny

variable (hf : Tiny k P σ h G₀ G a B b)
include hf

lemma near_param {d : Hy D} (hd : Ev (d ∈ B.K)) : Near (𝓝 a) (b d) := by
  obtain ⟨_,hx,nx⟩ := B.compact.exists_near hd
  exact (hf.shrink _ hx).uf_near nx

lemma gp : Ev (∀ d ∈ B.K, Bichar.shift P (G (b d)) = G (b d)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hd =>
    ev_prod_iff.mp hf.p_ev _ (hf.near_param hd)

lemma cycle : Ev ((tiny h G b).Cycle B P) :=
  hf.gp.mono fun hp =>
    ⟨hp,rfl,hf.periodic.sheet,fun _ => rfl⟩

variable [FiniteDimensional ℝ E] [QuotientAPI]

lemma film {τ : Hy ℝ} {r₀ : ℝ} (hm : Move P 0 τ r₀) :
    Film B (k+2) σ True (tiny h G b) τ (Bichar.shift r₀ (G₀ a)) (h.shift r₀) 1 := by
  have hl := hf.valid.locates.move hm (ev_const.mpr hf.periodic.sheet)
  obtain ⟨r,n,nr,he⟩ := hm
  have heq : Ev (∀ d, Bichar.shift τ (G (b (B.r d))) = Bichar.shift r (G (b (B.r d)))) := by
    filter_upwards [he,hf.gp] with i he hp d
    rw [he, add_zero]
    exact (regionShift_periodic (hp _ (B.mem d))).zsmul n r
  have ht : Frame.Tends B (k+2 : ℕ) (tiny h G b) τ (Bichar.shift r₀ (G₀ a)) (h.shift r₀) := by
    intro s x hx t d hd
    let v : PCInput D := (d,s,(h.shift r₀).phase s x,t)
    have hid := tendsCAt_id (l := uf) (x := v) (n := (k+2 : ℕ))
    have hd' := ((B.smooth hd).of_le (show ((k+2:ℕ):ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).tendsCAt.andThen
      (hf.shrink _ (B.mem d))
    have hp := ((hid.fst.andThen hd').prodMk
      ((hid.snd.fst.add (tendsCAt_const nr.tendsto)).prodMk (hid.snd.snd.fst.prodMk
        (hid.snd.snd.snd.add (tendsCAt_const nr.tendsto))))).andThen (hf.ray (s+r₀) x (t+r₀)).1
    refine hp.congr ((tendsto_fst.eventually heq).mono ?_) (Eventually.of_forall fun y =>
      (pRay_shift ..).symm)
    rintro ⟨i,y⟩ he
    let : UIdx := i
    let g := G (b (B.r y.1))
    change pRay g (y.2.1+r) _ (y.2.2.2+r) = pRay g (y.2.1+τ) _ (y.2.2.2+τ)
    rw [← pRay_shift, ← pRay_shift]
    exact congrArg (fun g => inputs (pRay g) y.2) (he y.1).symm
  refine {
    sign := hf.sign
    valid := hf.valid.shift r₀
    can := ev_const.mpr hf.valid.canonical
    loc := hl
    cases := .inl ⟨Ev.of_forall fun {_} => rfl,rfl⟩
    rate := strict hf.sign (hf.valid.shift r₀) (hf.periodic.shift r₀) B
      (hf.strict.shift hf.valid.raw r₀)
    tends s x hx t d hd := (ht s x hx t d hd).of_le
      (by exact_mod_cast (show 1 ≤ k+2 by omega))
    higher _ := ht
    evCd s x hx t d hd v nv := ev_prod_iff.mp
      ((ht s x hx t d hd).eventually_contDiffAt le_rfl
        (by generalize k+2 = n; simp)) v nv
    trip := ?_
  }
  intro s t s₀ t₀ x₀ e d d₀ ns nt _ ne _ _
  have nb := hf.near_param (d := B.r d) (Ev.of_forall fun {_} => B.mem d)
  have nv : Near (𝓝 (a,s₀+r₀,h.phase (s₀+r₀) x₀,t₀+r₀)) (b (B.r d),s+r,e,t+r) :=
    nb.tendsto.prodMk_nhds ((ns.tendsto.add nr.tendsto).prodMk_nhds
      (ne.tendsto.prodMk_nhds (nt.tendsto.add nr.tendsto)))
  filter_upwards [ev_prod_iff.mp (hf.ray _ _ _).2 _ nv,heq] with i hl he
  refine ⟨lives_normed.mpr ((lives_shift τ).mp ?_),Corr.fiber_unit _,Corr.fiber_unit _⟩
  change Lives (Bichar.shift τ (G (b (B.r d)))) _ _ _
  rw [he]
  exact (lives_shift r).mpr hl

lemma film_zero : Film B (k+2) σ True (tiny h G b) 0 (G₀ a) h 1 := by
  have hm : Move P 0 0 0 :=
    ⟨0,0,tendsto_const_nhds,ev_const.mpr (by simp)⟩
  simpa only [Bichar.shift_zero,shift_zero] using hf.film hm

lemma projection : Projection B (k+2) σ True (tiny h G b) P where
  sign := hf.sign
  cycle := hf.cycle
  steady := ev_const.mpr (.inl hf.periodic.pos)
  all τ := by
    obtain ⟨_,_,hm⟩ := exists_move_fixed hf.periodic.pos 0 τ
    exact ⟨_,_,_,hf.film hm⟩

end Tiny

/-! ## Identifying solver output slices -/

lemma state_phase {K : Sheet} (hv : Voyage g₀ K) (s x) :
    toState (K.phase s x) = K.state (s,x) := by
  refine Prod.ext ?_ rfl
  change rad (K.r s x • angle x) = K.r s x
  rw [rad_smul,rad_angle,mul_one,abs_of_pos (hv.pos ..)]

lemma slice_eq {K : Sheet} {δ} (hv : Voyage g₀ K) (hc : h.Canonical)
    (hs : h.Success g₀ k P σ δ) (hd : h.Close δ K) :
    K = h.persist g₀ := by
  refine hv.can.ext hs.valid.canonical fun s x hx => ?_
  have he := hs.isolates s (K.phase s x) (hv.unit ..) (fun t _ => ⟨hv.lives ..,by
    rw [hv.invariant,defect,hv.angle_phase,state_phase hv,hc,← dist_eq_norm,dist_comm]
    exact hd t _⟩)
  rw [hv.angle_phase,angle_eq hx] at he
  rw [← state_phase hv, he, hs.valid.state_phase]

lemma sheet_realized {F : Frame D} {U : Sol D} (hv : Realized B F U)
    (hc : F.c = Corr.unit) {d} (hd : d ∈ B.K) : Voyage (F.g d) (sheet U d) := by
  have he : (undo F U d).corrected F.c = undo F U d := by
    rw [hc]
    apply Sheet.ext
    funext ⟨s,x⟩
    exact Prod.ext rfl (momentum_eq ((hv.voyage hd).unit s x))
  rw [← hv.redo hd,he]
  exact hv.voyage hd

namespace Tiny

variable [FiniteDimensional ℝ E] [QuotientAPI]
  (hf : Tiny k P σ h G₀ G a B b) {U : Hy (Sol D)}
  (hr : Result B (k+1) σ True (tiny h G b) P U)
include hf hr

lemma tend (s x) (hx : x ∈ (lift B).K) :
    TendsCAt (k+1 : ℕ) uf (fun _ (v : ℝ × X D) => U v.1 v.2)
      (fun v => h.state (v.1,v.2.1)) (s,x) := by
  simpa only [add_zero] using hr.tends hf.film_zero (.inr ⟨trivial,rfl⟩) s x hx

lemma identify : Ev (∀ d ∈ B.K, sheet U d = h.persist (G (b d))) := by
  refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
  obtain ⟨d₀,hd₀,nd⟩ := B.compact.exists_near hd
  have ht : Tracks (k+1 : ℕ) (sheet U d) 0 h := by
    unfold Tracks
    simp only [shift_zero]
    intro x hx
    exact (tendsCAt_fst.prodMk (tendsCAt_snd.prodMk (tendsCAt_const nd.tendsto))).andThen
      (hf.tend hr x.1 (x.2,d₀) ⟨hx,hd₀⟩)
  have hv : Ev (Voyage (G (b d)) (sheet U d)) := by
    filter_upwards [hr.realized,hd] with i hv hd using sheet_realized hv rfl hd
  obtain ⟨δ,hδ,-,hs⟩ := hf.both
  have hc : Ev (h.Close δ (sheet U d)) := by
    refine close_tracks hf.valid hf.periodic ?_ ht hδ
    filter_upwards [hv,hr.periodic] with i hv hp
    refine ⟨hv.can,?_⟩
    apply Sheet.ext
    funext ⟨s,x⟩
    exact congrFun (hp s) (x,d)
  filter_upwards [hv,ev_prod_iff.mp hs _ (hf.near_param hd),hc] with i hv hs hc
  exact slice_eq hv hf.valid.canonical hs hc

end Tiny

def target (h : Sheet) (G : E → Met) (x : E × (ℝ × V 3)) :=
  (h.persist (G x.1)).state x.2

def zoom (a : E) (r : ℝ) (x : E × (ℝ × V 3)) := (a+r•x.1, x.2)

lemma Tiny.unfold [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [QuotientAPI]
    (hf : Tiny k P σ h G₀ G a B b)
    {r : Hy ℝ} (sec : E → D) (hsec : ContDiffAt ℝ (k+1 : ℕ) sec 0)
    (he : ∀ᶠ y in 𝓝 0, sec y ∈ B.K ∧ ∀ [UIdx], b (sec y) = a + r • y)
    (x : ℝ × V 3) (hx : rad x.2 = 1) :
    TendsCAt (k+1 : ℕ) uf (fun _ => target h G ∘ zoom a r)
      (fun v => h.state v.2) (0,x) := by
  obtain ⟨U,hr⟩ := hf.projection.solve (by omega)
  let f : E × (ℝ × V 3) → ℝ × X D := fun v => (v.2.1,v.2.2,sec v.1)
  have cd : ContDiffAt ℝ (k+1 : ℕ) f (0,x) :=
    contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.prodMk (hsec.comp (f := Prod.fst) (0,x) contDiffAt_fst))
  have ht := cd.tendsCAt.andThen (hf.tend hr _ _ ⟨hx,he.self_of_nhds.1⟩)
  refine ht.congr ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [tendsto_fst.eventually (hf.identify hr),
    tendsto_snd.eventually (continuous_fst.continuousAt.tendsto.eventually he)]
  rintro ⟨i,v⟩ hid ⟨hmem,hh⟩
  let : UIdx := i
  change (sheet U (sec v.1)).state v.2 = (h.persist (G (a+r•v.1))).state v.2
  rw [hid _ hmem, hh]

/-! ## Using a sphere as auxiliary parameter base -/

open Classical in
def sphere (n : ℕ) : GGT.Retract (V (n+1)) where
  K := {x | rad x = 1}
  compact := isCompact_rad_eq 1
  r x := if x ≠ 0 then dir x else tx 1 0
  mem x := by
    split
    · exact rad_dir ‹_›
    · change rad _ = 1
      simp [rad,dot_tx]
  fix {x} hx := by
    change rad x = 1 at hx
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    rw [ite_eq_left hn,dir_eq hx]
  smooth {x} hx := by
    change rad x = 1 at hx
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    exact (contDiffAt_dir hn).congr_of_eventuallyEq
      ((eventually_ne_nhds hn).mono fun _ h => ite_eq_left h)

variable [FiniteDimensional ℝ E] [QuotientAPI]

lemma Base.zoomed (hf : Base k P σ h G₀ G a) {r : Hy ℝ} (nr : Near (𝓝 0) r)
    (x : ℝ × V 3) (hx : rad x.2 = 1) :
    TendsCAt (k+1 : ℕ) uf (fun _ => target h G ∘ zoom a r)
      (fun v => h.state v.2) (0,x) := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] V n := (LinearEquiv.ofFinrankEq E (V n) (by simp [V,n])).toContinuousLinearEquiv
  let proj := e.symm.toContinuousLinearMap.comp (spCLM n)
  let b : Hy (V (n+1) → E) := fun d => a + r • proj d
  have ht : Tiny k P σ h G₀ G a (sphere n) b := by
    refine ⟨hf,fun d _ => ?_⟩
    simpa only [zero_smul,add_zero] using
      (tendsCAt_fixed (c := a) (x := d) (n := (k+2 : ℕ))).add
        ((tendsCAt_const nr.tendsto).smul proj.contDiff.contDiffAt.tendsCAt)
  let u (y : E) := 1 - e y ⬝ᵥ e y
  have cd : ContDiffAt ℝ (k+1 : ℕ) u 0 :=
    contDiffAt_const.sub (e.contDiff.contDiffAt.dotProduct e.contDiff.contDiffAt)
  have hu : 0 < u 0 := by simp [u]
  refine ht.unfold (fun y => tx √(u y) (e y))
    ((cd.sqrt hu.ne').tx e.contDiff.contDiffAt) ?_ x hx
  filter_upwards [cd.continuousAt.tendsto.eventually (eventually_ge_nhds hu)] with y hy
  constructor
  · change rad _ = 1
    rw [rad,dot_tx,tx_zero,sp_tx,Real.mul_self_sqrt hy]
    simp [u]
  · intro i
    change a + r • e.symm (sp (tx √(u y) (e y))) = _
    rw [sp_tx,e.symm_apply_apply]

/-! ## From microscopic convergence to fixed scales -/

lemma Base.joint (hf : Base k P σ h G₀ G a) (x : ℝ × V 3) (hx : rad x.2 = 1) :
    TendsCAt k uf (fun _ => target h G) (target h G₀) (a,x) := by
  let z := ((0:E),x)
  obtain ⟨M,hm⟩ := exists_gt (jnorm (k+1) (fun w => h.state w.2) z)
  let Bound (i : UIdx) (r : ℝ) (y) :=
    ContDiffAt ℝ (k+1 : ℕ) (target h (@G i) ∘ zoom a r) y ∧
    jnorm (k+1) (target h (@G i) ∘ zoom a r) y ≤ M
  have he : ∀ᶠ v in uf ×ˢ 𝓝 ((0:ℝ),z), Bound v.1 v.2.1 v.2.2 := by
    refine ev_prod_iff.mpr fun v nv => ?_
    have ht := hf.zoomed nv.fst x hx
    exact ev_prod_iff.mp
      ((ht.eventually_contDiffAt le_rfl (by generalize k+1 = n; simp)).and
        ((ht.tendsto_jnorm le_rfl).eventually (eventually_le_nhds hm))) _ nv.snd
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hb⟩ := (pos.and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds |>.eventually (move_ev he))).exists
  have ht : TendsCAt k uf (fun _ => target h G ∘ zoom a r)
      (target h G₀ ∘ zoom a r) z := by
    refine TendsCAt.ascoli_of_pointwise (B := M) ?_ ?_
    · simpa only [Bound,id,Nat.cast_add,Nat.cast_one] using
        (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)).eventually hb
    · have hz : Tendsto (fun y => a+r•y.1) (𝓝 z) (𝓝 a) := by
        have nf : Tendsto Prod.fst (𝓝 z) (𝓝 0) := continuous_fst.continuousAt
        simpa only [smul_zero,add_zero] using (nf.const_smul r).const_add a
      exact (hz.eventually hf.pointwise).mono fun y hy => (hy y.2.1 y.2.2).tendsto
  let back : E × (ℝ × V 3) → E × (ℝ × V 3) := fun y => (r⁻¹ • (y.1-a),y.2)
  have hb : back (a,x) = z := by simp [back,z]
  have hc : ContDiffAt ℝ k back (a,x) :=
    (contDiffAt_const.smul (contDiffAt_fst.sub contDiffAt_const)).prodMk contDiffAt_snd
  have hd (y) : zoom a r (back y) = y := by
    simp [back,zoom,smul_inv_smul₀ (ne_of_gt hr)]
  rw [← hb] at ht
  simpa only [Function.comp_def,hd] using hc.tendsCAt.andThen ht

lemma Base.each (hf : Base k P σ h G₀ G a) :
    ∀ᶠ b in 𝓝 a, ∀ s x, rad x = 1 →
      TendsCAt k uf (fun _ => target h G) (target h G₀) (b,s,x) := by
  filter_upwards [hf.recenter,hf.overlap,hf.limit.overlap] with b hb hi hi₀
  intro s x hx
  have hp : Tendsto Prod.fst (𝓝 (b,s,x)) (𝓝 b) := continuous_fst.continuousAt
  refine (hb.joint (s,x) hx).congr
    (((tendsto_fst.prodMk (hp.comp tendsto_snd)).eventually hi).mono
      (fun y he => congrArg (fun K : Sheet => K.state y.2.2) he)) ?_
  obtain ⟨_,hu,_,ht,h⟩ := eventually_prod_iff.mp hi₀
  obtain ⟨_,hu⟩ := hu.exists
  exact (hp.eventually ht).mono fun y hy => congrArg (fun K : Sheet => K.state y.2) (h hu hy)

end Zoom

theorem makeParameter [QuotientAPI] : ParameterAPI where
  single hk hσ hv hp hs hg hm := by
    obtain ⟨hs,ht,hc⟩ := Zoom.single ⟨hk,hσ,hv,hp,hs⟩ hg hm
    exact ⟨hs,by simpa only [Tracks,shift_zero] using ht,hc⟩
  family {E} _ _ _ {k G₀ G a h P σ} hk hσ hv hp hs hi hj hm := by
    have hf : Zoom.Base k P σ h G₀ G a := ⟨⟨hk,hσ,hv,hp,hs⟩,hi,hj,hm⟩
    obtain ⟨δ,hd,hs,ht⟩ := hf.both
    exact ⟨_,hd,hs,ht,hf.each⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.makeParameter

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
