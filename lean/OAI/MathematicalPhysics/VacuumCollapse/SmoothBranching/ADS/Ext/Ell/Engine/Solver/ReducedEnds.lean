module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver.ReducedUniform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartWarm

/-!
# Decay: Decay at the stationary end
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open SmoothBranching.Extensions

open scoped Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise _root_.ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced _root_.Filter

open Ell.Reg Ultra Apriori

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : Hy (V 4)} {a : V 4} {h c : Hy ℝ} {k : Rank}
  {u : Hy (V 4 → E)} {α : ℝ}

lemma profiles [ReductionTheory] : Profiles := by
  intro α h C u o g
  suffices BothLocal False α 2 u 1 from ⟨fun x hx => this.ext x hx False.elim,this.wick⟩
  have c := o.mono fun h => h.weak
  refine .untrim α.property (o.mono fun h => h.linked) (.of_forall zero_lt_one) ?_ ?_
  · intro a ha _
    have w : Wide (boltZ h 0) a :=
      wide_strip (.const (lt_trans (by norm_num) ha)) (.const
        ((boltZ_ok (R := 0) h.property.1).pos (trim_of_in ha)))
    exact (halo_of_bd (.of_forall (boltZ_ok h.property.1)) α.property
      (c.mono fun h _ hx => h.cd _ (boltTrim_sub hx)) (g.mono fun h => h.fst)
      w (fun _ hy => Exhaust.zero.band hy.lim ha)).mono (.const C)
  · intro a ha
    exact (halo_of_bd (.of_forall wickZ_ok) α.property
      (c.mono fun h _ hx => h.wick_cd _ (wickTrim_sub hx)) (g.mono fun h => h.snd)
      wide_wick (fun _ hy => hy.lim.inside_wick_trim ha)).mono (.const C)

/-- Zoom to unit size at an end center. -/
def mag (x : V 4) := zoom x (srad x)
def edge (x : Hy (V 4)) : Prop := Near atTop (srad x)
def grown (x : V 4) (f : V 4 → E) := srad x ^ (0.8 : ℝ) • (f ∘ mag x)

namespace edge

variable (H : edge x)
include H

lemma lt (b : ℝ) : Ev (b < srad x) := (show Near atTop (srad x) from H).ev (eventually_gt_atTop _)

lemma around {y : Hy (V 4)} (hy : Halo 0 y) : edge (mag x y) := by
  refine near_atTop.mpr fun b => ?_
  filter_upwards [H.lt 0,H.lt (2*b),hy.ball (by norm_num : (0 : ℝ) < 1/4)] with _ hp hx hy
  have l := (abs_le.mp (belt_srad_lip x (mag x y))).2
  rw [dist_comm] at l
  simp [mag,zoom,dist_eq_norm,norm_smul,abs_of_pos hp] at l
  simp at hy
  unfold mag zoom; linarith [mul_lt_mul_of_pos_left hy hp]

lemma trim : Ev (x ∈ boltTrim 0) := (H.lt _).mono trim_of_in

lemma qty (hh : Ev (GoodH h)) :
    Ev ((boltZ h 0).rescale x = mag x ∧
      (boltZ h 0).xQty u x ∘ (boltZ h 0).rescale x = jetTwo (grown x u)) := by
  filter_upwards [hh,H.lt 0,H.lt 4] with _ hh hp hx
  have l := boltLen_far hh.1.le hx.le
  have e : (boltZ h 0).rescale x = mag x := by
    funext y
    simp [Zone.rescale,boltZ,mag,zoom,l]
  refine ⟨e,?_⟩
  rw [e]
  funext t
  rw [Function.comp_apply,Zone.xQty,grown,jetTwo_smul]
  change _ = _ • jetTwo (fun y => u (x + srad x • y)) t
  rw [jetTwo_zoom]
  have σ : (boltZ h 0).σ x = 1 := by simp [Zone.σ,boltZ,l,hp.ne']
  rw [Zone.scaled,Zone.top,σ, mul_one]
  exact Prod.ext rfl (Prod.ext (mul_smul ..) (mul_smul ..))

lemma from_grown (hh : Ev (GoodH h))
    (g : HC α 2 (Halo 0) (grown x u) c) :
    XAt (boltZ h 0) x α u c :=
  (g.state.subset fun _ h => h.1).congr_f ((H.qty hh).mono fun z => z.2.symm)

lemma to_grown (hh : Ev (GoodH h))
    (cd : Ev (∀ y ∈ boltTrim 0, ContDiffAt ℝ 2 u y))
    (g : XAt (boltZ h 0) x α u c) :
    HC α 2 (Halo 0) (grown x u) c := by
  have z := H.qty (u := u) hh
  have n : HC α 0 (Halo 0) (jetTwo (grown x u)) c :=
    (HC.subset g (fun y hy => ⟨hy, by
      filter_upwards [z,(H.around hy).trim] with _ hz hy
      rwa [hz.1]⟩)).congr_f (z.mono And.right)
  refine hc_of_hess ?_ n.fst n.snd.fst n.snd.snd
  intro y hy
  filter_upwards [(H.around hy).trim,cd] with _ y cd
  exact ((cd _ y).comp _ (zoom_cd ..)).const_smul _

variable {s : Hy ℝ} {s₀ : ℝ}

lemma inv : Lim (srad x)⁻¹ 0 :=
  (show Near atTop (srad x) from H).map tendsto_inv_atTop_zero

lemma backdrop [Kerr.BLTheory] [Kerr.BLExtraTheory]
    (ha : Goodα α) (ls : Lim s s₀) (ss : |s₀| < 1) :
    High α 0 (base s ∘ mag x) ∧ Lim (base s (mag x 0)) (eta 4) := by
  let t : Hy ℝ := (srad x)⁻¹
  let w : Hy (V 4) := t • reset x
  have lt : Lim t 0 := H.inv
  have r : Ev (srad w = 1) := by
    filter_upwards [H.lt 0] with _ h
    simp [w,t,srad_smul,reset_srad,h.ne',abs_of_pos h]
  obtain ⟨a,_,l⟩ := Lim.compact (isCompact_closedBall 0 1) (x := w) (by
    filter_upwards [r] with _ r
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact norm_point (by simp [w,reset_time]) r.le)
  have b : 2 * 0 < srad a := by
    rw [(l.srad.congr r).unique (.const 1)]
    norm_num
  have c := (smooth_space ss le_rfl b).1
  let f : Hy (V 4 → ℝ × ℝ × V 4) := fun y => (s,t,w+y)
  have g : Lim (f 0) (s₀,0,a) := by
    simp only [f,add_zero]
    exact ls.tendsto.prodMk_nhds (lt.tendsto.prodMk_nhds l.tendsto)
  have e (y : Hy (V 4)) (hy : Halo 0 y) :
      Ev ((fun z => spaceBase s t (w+z)) =ᶠ[𝓝 y] base s ∘ mag x) := by
    have v := l.add hy.lim
    rw [add_zero] at v
    filter_upwards [((Lim.const 2).mul lt).lt v.srad b,H.lt 0] with _ b p
    filter_upwards [(continuous_srad.comp (continuous_const.add continuous_id)).continuousAt.eventually
      (lt_mem_nhds b)] with z bz
    rw [spaceBase_loc (z := t) (y := w+z) s (x 0) (inv_pos.mpr p) bz]
    unfold w t
    rw [inv_inv,smul_add,smul_inv_smul₀ p.ne', ← add_assoc, ← shiftT_eq]
    simp [reset,mag,zoom,shiftT_eq_add_smul]
  constructor
  · intro n
    have h : HAt α n 0 f :=
      (HC.const ls.norm.bnd).prodMk ((HC.const lt.norm.bnd).prodMk
        ((HC.const l.norm.bnd).add (hAt_x ha)))
    exact (post ha h g c).congr e
  · have h := g.map c.continuousAt
    rw [spaceBase_zero] at h
    exact h.congr ((e 0 (.refl _)).mono EventuallyEq.eq_of_nhds)

end edge

lemma real_end (a) (v) {x} (hx : 2.25 < srad x) :
    realField a v =ᶠ[𝓝 x] base a + v.1 := by
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hx)] with _ hz
  simp [realField,out_far _ _ hz.le]

lemma no_source {x : V 4} (hx : 8 ≤ srad x) : x ∉ sourceAnn :=
  fun h => (lt_of_le_of_lt h.2 (by norm_num)).not_ge hx

lemma feedLocal {x : V 4} {d : Seed} (s : d.s x = 0) (v : d.h =ᶠ[𝓝 x] 0) :
    feed d 0 x = (skyData d x,0) := by
  have e (i) : pd i d.h x = 0 := v.pd_eq.trans (by simp [pd])
  rw [feed,s,v.eq_of_nhds,show (fun i => pd i d.h x) = 0 from funext e]
  rfl

lemma Planted.feed_end {d} (s : Planted d) {x} (hx : 8 ≤ srad x) : feed d 0 x = 0 := by
  rw [feedLocal (off s.s.support (no_source hx)) (near_off s.h.support (no_source hx)),
    skyData,cover_zero hx,smul_zero]
  rfl

lemma jet_mag (x : V 4) (f : V 4 → E) (y) :
    jetTwo (f ∘ mag x) y = scale (srad x) (jetTwo f (mag x y)) :=
  jetTwo_zoom ..

lemma scaled_boot [RegTheory] (ha : Goodα α)
    {b g v : Hy FieldM} {t : Hy ℝ} {z : Hy (V 4 → Zout)} {m}
    (lt : Lim t 0) (ne : Ev (t ≠ 0))
    (hb : High α a b) (lb : Lim (b a) m) (safe : Clear true α m)
    (hz : High α a z) (hv : HAt α 2 a v)
    (e : ∀ y : Hy (V 4), Halo a y → Ev (b + t • v =ᶠ[𝓝 y] g))
    (eq : ∀ y : Hy (V 4), Halo a y →
      Ev (lhs outLoad 1 (jetTwo b y) (jetTwo g y) (t • z y) = 0))
    (stat : ∀ y : Hy (V 4), Halo a y → Ev (∀ᶠ y' in 𝓝 y, StationaryAt v y')) :
    High α a v ∧ High α a g ∧ Lim (g a) m := by
  have l : Lim (b a + t • v a) m := by
    obtain ⟨_,h⟩ := hlimit hv
    simpa using lb.add (lt.smul h)
  have h : High α a v := by
    refine boot ha outLoad (b := jetTwo b) (fun n => (hb (n+2)).state) hz
      .rfl lt.bnd ne hv lb safe.ne l safe ?_ (fun _ => stat)
    intro y hy
    filter_upwards [(hb 2).cd y hy,hv.cd y hy,e y hy,eq y hy] with _ cb cv e eq
    rwa [← jetTwo_smul, ← jetTwo_add (v := t • v) cb (cv.const_smul t), jetTwo_congr e]
  exact ⟨h,fun n => ((hb n).add ((h n).tight_smul lt.bnd)).congr e,
    l.congr ((e a (.refl _)).mono EventuallyEq.eq_of_nhds)⟩

namespace edge

variable [RegTheory] [GaugeTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory] [CurvatureAPI] [ChartTheory]
  {d : Hy Seed} {v : Hy (Pair .m)} {s : ℝ}
  (H : edge x) (ha : Goodα α) (ls : Lim d.a s) (ss : |s| < 1) (sol : Ev (Solves d v))
include H ha ls ss sol

lemma decay (hc : Ev (0 < c)) (bc : c ≲ 1)
    (u : HC α 2 (Halo 0) (grown x v.1) c) :
    High α 0 (c⁻¹ • grown x v.1) ∧
    High α 0 (realField d.a v ∘ mag x) ∧
    Lim (realField d.a v (mag x 0)) (eta 4) := by
  obtain ⟨b,l⟩ := H.backdrop ha ls ss
  let t : Hy ℝ := c * (srad x ^ (0.8 : ℝ))⁻¹
  have wp : Ev (0 < srad x ^ (0.8 : ℝ)) :=
    (H.lt 0).mono fun h => Real.rpow_pos_of_pos h _
  have lt : Lim t 0 := by
    obtain ⟨_,h⟩ := Lim.of_bnd bc
    have h := h.mul (H.inv.rpow 0.8 (.inr (by norm_num)))
    rw [Real.zero_rpow (by norm_num),mul_zero] at h
    exact h.congr (.of_forall (by intro; rw [Real.inv_rpow (srad_nonneg _)]))
  refine scaled_boot ha (z := 0) lt
    ((hc.and wp).mono fun h => (mul_pos h.1 (inv_pos.mpr h.2)).ne')
    b l (clear_zero ha) (fun _ => .zero) ((renorm_hc hc).mp u) ?_ ?_ ?_

  · intro y hy
    filter_upwards [hc,wp,(H.around hy).lt 2.25] with _ hc wp p
    dsimp only [t]
    rw [mul_comm, mul_smul, smul_inv_smul₀ hc.ne',grown,inv_smul_smul₀ wp.ne']
    exact (real_end d.a v p).symm.comp_tendsto
      (show ContinuousAt (mag x) y from (zoom_cd (m:=0) _ _ _).continuousAt)
  · intro y hy
    filter_upwards [sol,(H.around hy).lt 8] with _ sol h
    have p : mag x y ∈ extDom := lt_trans (by norm_num) h
    have z := (lhs_ext sol.spin p (realField d.a v) 0).trans (sol.real p)
    rw [sol.toPlanted.feed_end h.le,lhs,(outLoad.linear ..).map_zero,Prod.fst_zero,add_zero] at z
    rw [jet_mag,jet_mag,Pi.zero_apply,smul_zero,lhs,(outLoad.linear ..).map_zero,
      Prod.fst_zero,add_zero,redForm_scale,redForm_scale, ← smul_sub,z,Pi.zero_apply,smul_zero]
  · intro y hy
    filter_upwards [sol,(H.around hy).lt 2] with _ sol h
    have cy : ContinuousAt (mag x) y := (zoom_cd (m:=0) _ _ _).continuousAt
    filter_upwards [cy.eventually (isOpen_extDom.eventually_mem h)] with z hz
    have sz := ((BRegular.zero_iff.mp sol.ok).1.both _ hz).time
    exact fun r => congrArg (c⁻¹ • ·) (stationary_enlarge (p:=0.8) sz r)

lemma gauge (u : HAt α 2 0 (grown x v.1)) :
    HAt α 2 0 (grown x (drift d v).1) := by
  obtain ⟨_,g,l⟩ := H.decay ha ls ss sol (.of_forall zero_lt_one) .rfl u
  obtain ⟨b,m⟩ := H.backdrop ha ls ss
  have n : HAt α 2 0 (fun y =>
      (jetTwo (realField d.a v ∘ mag x) y, jetTwo (base d.a ∘ mag x) y)) :=
    (g 4).state.prodMk (b 4).state
  obtain ⟨p,lp⟩ := hlimit n
  have e : p.1.1 = eta 4 := (lp.map_nhds continuousAt_fst.fst).unique l
  have f : p.2.1 = eta 4 := (lp.map_nhds continuousAt_snd.fst).unique m
  have w := post ha n lp (contDiffAt_wForm contDiffAt_fst (e.symm ▸ (clear_zero ha).ne)
    contDiffAt_snd (f.symm ▸ (clear_zero ha).ne))
  have r : srad x ^ (0.8 : ℝ) * (srad x)⁻¹ ≲ 1 := by
    refine Bound.of_le (.of_forall (mul_nonneg (Real.rpow_nonneg (srad_nonneg _) _)
      (inv_nonneg.mpr (srad_nonneg _)))) ?_
    filter_upwards [H.lt 0,H.lt 1] with _ h h'
    rw [← div_eq_mul_inv, div_le_one h]
    simpa using Real.rpow_le_rpow_of_exponent_le h'.le (by norm_num : (0.8 : ℝ) ≤ 1)
  refine (w.tight_smul r).congr ?_
  intro y hy
  filter_upwards [sol,H.lt 0,(H.around hy).lt 8] with _ sol h hy
  have c : ContinuousAt (mag x) y := (zoom_cd (m:=0) _ _ _).continuousAt
  filter_upwards [c.eventually (continuous_srad.continuousAt.eventually (lt_mem_nhds hy))] with _ hz
  rw [jet_mag,jet_mag,wForm_scale,mul_smul,inv_smul_smul₀ h.ne',
    grown,Pi.smul_apply,Function.comp_apply,drift,pack]
  dsimp only
  rw [center_far _ _ ((by norm_num : (2.25:ℝ) ≤ 8).trans hz.le), Pi.sub_apply,
    off sol.h.support (no_source hz.le),sub_zero]
  rfl

end edge

/-! ## Compactness up to stationarity -/

lemma at_cases (x : Hy (V 4)) : edge x ∨ ∃ a, Lim (reset x) a := by
  simpa only [reset_srad,edge] using center_cases (reset x) (.of_forall (reset_time x))

lemma lim_rad (l : Lim (reset x) a) : Lim (srad x) (srad a) := by
  simpa only [reset_srad] using l.srad

lemma reset_halo {n : ℕ} (ha : Goodα α)
    (stat : Ev (∀ y ∈ extDom, StationaryAt u y))
    (l : Lim (reset x) a) (e : a ∈ extDom)
    (g : HC α n (Halo a) u c) :
    HC α n (Halo x) u c := by
  let q : Hy (V 4) := tx (-x 0) 0
  have sp : Ev (∀ y, zoom q 1 y = shiftT (-x 0) y) := .of_forall fun y => by simp [zoom,q,shiftT_eq]
  have i (y : Hy (V 4)) (hy : Halo x y) : Halo a (zoom q 1 y) := by
    refine l.halo.trans ?_
    simpa [zoom,q,Halo,reset,shiftT_eq] using hy
  refine (g.comp_zoom q ha.1.le .rfl i).congr ?_
  intro y hy
  filter_upwards [stat,sp,(i y hy).lim.ev (isOpen_extDom.eventually_mem e)]
    with _ h sp hy
  rw [sp,extDom,Set.mem_ofPred,srad_shiftT] at hy
  filter_upwards [isOpen_extDom.eventually_mem hy] with z hz
  rw [sp,h z hz]

lemma reset_wide (l : Lim (reset x) a) (e : 2.1 ≤ srad a) : Wide (boltZ 1 0) x :=
  have r : UnitSize (srad x) := ⟨_,lim_rad l,lt_of_lt_of_le (by norm_num) e⟩
  wide_strip r (r.congr (.of_forall (boltLen_one x).symm))

abbrev Local (α : ℝ) (n : ℕ) (v : Hy (Pair k)) (c : Hy ℝ) := BothLocal False α n v c

variable {v : Hy (Pair k)} {n : ℕ}

lemma stat_BOK (ok : Ev (BOK k 0 v)) : Ev (∀ y ∈ extDom, StationaryAt v.1 y) :=
  ok.mono fun h y e => ((BRegular.zero_iff.mp h).1.both y e).time

lemma spot_cases (ha : Goodα α) (ok : Ev (BOK k 0 v)) (g : Local α n v c)
    (hx : Ev (x ∈ boltTrim 0)) :
    edge x ∨ (Wide (boltZ 1 0) x ∧ HC α n (Spot (boltZ 1 0) x) v.1 c) := by
  refine (at_cases x).imp_right ?_
  rintro ⟨a,l⟩
  have mem := l.from_band (hx.mono band_reset)
  have e : a ∈ extDom := lt_of_lt_of_le (by norm_num) mem
  exact ⟨reset_wide l mem, (reset_halo ha (stat_BOK ok) l e (g.ext a e False.elim)).subset fun _ h => h.1⟩

lemma spot_wick (g : Local α n v c) (hx : Ev (x ∈ wickTrim)) :
    HC α n (Spot wickZ x) v.2 c :=
  let ⟨a,e,l⟩ := Lim.of_wick_trim hx
  (g.wick a (wickTrim_sub e)).subset fun _ h => l.halo.trans h.1

abbrev EndPrice (α : ℝ) (u : Hy (V 4 → E)) (c : Hy ℝ) :=
  ∀ x : Hy (V 4), edge x → HC α 2 (Halo 0) (grown x u) c

lemma one_good : GoodH 1 := ⟨one_pos,le_rfl⟩

lemma price_x (ha : Goodα α) (hc : Ev (0 < c)) (ok : Ev (BOK k 0 v))
    (g : Local α 2 v c) (f : EndPrice α v.1 c) :
    ∃ L : ℝ, 0 < L ∧ Ev (BBdX α 1 0 (L*c) v) := by
  have a := ha.1.le
  have r : AllX (boltZ 1 0) α v.1 c := by
    intro x hx
    rcases spot_cases ha ok g hx with h|⟨h,l⟩
    · exact h.from_grown (.of_forall one_good) (f x h)
    · exact h.toCompactLens.x_of_hc a l
  have w : AllX wickZ α v.2 c :=
    fun _ hx => wide_wick.toCompactLens.x_of_hc a (spot_wick g hx)
  obtain ⟨R,p,b⟩ := Zone.bound_of_micro (.of_forall (boltZ_ok one_pos)) a
    (.of_forall (Zone.coherent_xQty v.1)) r
  obtain ⟨W,_,d⟩ := Zone.bound_of_micro (.of_forall wickZ_ok) a
    (.of_forall (Zone.coherent_xQty v.2)) w
  refine ⟨max R W, p.trans_le (le_max_left ..), ?_⟩
  filter_upwards [b,d,hc] with _ b d hc
  rw [abs_of_pos hc] at b d
  exact ⟨b.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hc.le),
    d.mono (mul_le_mul_of_nonneg_right (le_max_right ..) hc.le)⟩

lemma y_wide {Z : Hy Zone} (a : 0 ≤ α) (w : Wide Z x) (g : HC α 0 (Spot Z x) u c) :
    YAt Z x α u c :=
  (w.toCompactLens.comp a g).tight_smul w.top_unit.bnd

lemma y_zero_end (h : edge x) (z : Ev (∀ y, 8 ≤ srad y → u y = 0)) :
    YAt (boltZ 1 0) x α u c := by
  refine HC.zero.congr ?_
  intro t ht
  filter_upwards [(h.around ht.1).lt 8,z] with _ hx z
  have l : ContinuousAt (mag x) t := (zoom_cd (m:=0) _ _ _).continuousAt
  filter_upwards [l.eventually (continuous_srad.continuousAt.eventually (lt_mem_nhds hx))] with y hy
  have e : (boltZ 1 0).rescale x y = mag x y := by
    simp [mag,zoom,Zone.rescale,boltZ,boltLen_one]
  rw [Function.comp_apply,e,Zone.yQty,z _ hy.le,smul_zero]

lemma price_y (ha : Goodα α) (hc : Ev (0 < c)) (ok : Ev (BOK k 0 v))
    (g : Local α 0 v c) (f : Ev (∀ y, 8 ≤ srad y → v.1 y = 0)) :
    ∃ L : ℝ, 0 < L ∧ Ev (BBdY α 1 0 (L*c) v) := by
  have a := ha.1.le
  have r : AllY (boltZ 1 0) α v.1 c := by
    intro x hx
    rcases spot_cases ha ok g hx with h|⟨h,l⟩
    · exact y_zero_end h f
    · exact y_wide a h l
  have w : AllY wickZ α v.2 c :=
    fun _ hx => y_wide a wide_wick (spot_wick g hx)
  obtain ⟨R,p,b⟩ := Zone.bound_of_micro (.of_forall (boltZ_ok one_pos)) a
    (.of_forall (Zone.coherent_yQty v.1)) r
  obtain ⟨W,_,d⟩ := Zone.bound_of_micro (.of_forall wickZ_ok) a
    (.of_forall (Zone.coherent_yQty v.2)) w
  refine ⟨max R W, p.trans_le (le_max_left ..), ?_⟩
  filter_upwards [b,d,hc] with _ b d hc
  rw [abs_of_pos hc] at b d
  exact ⟨b.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hc.le),
    d.mono (mul_le_mul_of_nonneg_right (le_max_right ..) hc.le)⟩

lemma extract (ha : Goodα α) (hc : Ev (0 < c)) (ok : Ev (BOK k 0 v))
    {L : ℝ} (hh : Ev (GoodH h)) (b : Ev (BBdX α h 0 (L*c) v)) [ReductionTheory] :
    BothLocal True α 2 v c ∧ EndPrice α v.1 c := by
  have e := ok.mono fun h => h.weak
  have d : Ev (∀ y ∈ boltTrim 0, ContDiffAt ℝ 2 v.1 y) :=
    e.mono fun h _ hy => h.cd _ (boltTrim_sub hy)
  have hz : Ev (boltZ h 0).OK := hh.mono fun h => boltZ_ok h.1
  have br := b.mono fun h => h.fst
  have p : L*c ≲ c := by simpa using (Bound.const L).mul (Bound.refl c)
  constructor
  · refine .untrim ha (ok.mono fun h => h.linked) hc ?_ ?_
    · intro a g ne
      exact (halo_of_bd hz ha d br (wide_bolt (.const a) (thick_ext g) hh (ne trivial))
        (fun _ hy => Exhaust.zero.band hy.lim g)).mono p
    · intro a g
      exact (halo_of_bd (.of_forall wickZ_ok) ha
        (e.mono fun h _ hy => h.wick_cd _ (wickTrim_sub hy)) (b.mono fun h => h.snd)
        wide_wick (fun _ hy => hy.lim.inside_wick_trim g)).mono p
  · intro x H
    exact (H.to_grown hh d (all_x hz ha.1.le d br x H.trim)).mono p

theorem drift_finite [GaugeTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory]
    [CurvatureAPI] [ChartTheory] [RegTheory] [ReductionTheory] : DriftFinite := by
  intro α d v sol b
  obtain ⟨L,b⟩ := b
  have ha := α.property
  have o := sol.ok_drift
  have one : Ev ((0 : ℝ) < 1) := .of_forall one_pos
  have g : Local α 2 (drift d v) 1 :=
    let c := (BRegular.zero_iff.mp o).2
    ⟨fun x h _ => high_const ha (c.1 x h) 2,fun x h => high_const ha (c.2 x h) 2⟩
  have h := (extract ha one (.of_forall sol.ok) (L := L)
    (.of_forall one_good) (.of_forall (by intro; rwa [mul_one]))).2
  have f : EndPrice α (drift d v).1 1 :=
    fun x H => H.gauge ha (.const _) sol.spin (.of_forall sol) (h x H)
  obtain ⟨_,_,b⟩ := price_x ha one (.of_forall o) g f
  exact ⟨_,ev_const.mp b⟩

end

/-!
# Corona: Cutting the perturbation

To bound the perturbation sharply near the bolt or on the end,
cut it to that region using a collar of better agreement. In either
case the cut perturbation is still small (in a space *without* the
meridian singularity). And the residual in the vacuum reduced equation
has the size of the collar error, plus the cosmological constant in the
bolt case. Thus the inverse bound applies and propagates this size.
This argument doesn't use exact gauge recovery.

-/

section

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced Filter

open Ell.Reg Ultra Apriori

/-- True: keeping the inner part; false: keeping the outer tail. -/
def level (warm : Bool) (r : ℝ) := if warm then r - 2.76 else 3.79 - r

/- Kept: level < 0; dropped: level > .01.
Collar: -.005 < level < .015; source-free: level < .015. -/

def switchOff (w : Bool) (r : ℝ) := Real.smoothTransition (1 - 100 * level w r)
def flag (w : Bool) : ℝ := if w then 1 else 0

def clip (w : Bool) (u : Pair .m) : Pair .m :=
  (fun x => switchOff w (srad x) • u.1 x, flag w • u.2)

variable {w : Bool} {x : V 4}

lemma cl (w) : Continuous (fun x => level w (srad x)) := by
  cases w
  · exact continuous_const.sub continuous_srad
  · exact continuous_srad.sub continuous_const

lemma smooth_switch (w) (hx : x ∈ extDom) :
    ContDiffAt ℝ ∞ (fun x => switchOff w (srad x)) x := by
  have c : ContDiffAt ℝ ∞ srad x := contDiffAt_srad (lt_trans (by norm_num) hx)
  refine ContDiffAt.comp (f := fun x => 1 - 100 * level w (srad x)) x
    Real.smoothTransition.contDiff.contDiffAt ?_
  cases w <;> simp [level] <;> fun_prop

lemma keep (u) (h : level w (srad x) < 0) :
    (clip w u).1 =ᶠ[𝓝 x] u.1 := by
  filter_upwards [(cl w).continuousAt.eventually (gt_mem_nhds h)] with y hy
  simp [clip,switchOff,Real.smoothTransition.one_of_one_le
    (by linarith : 1 ≤ 1 - 100 * level w (srad y))]

lemma discard (u) (h : 0.01 < level w (srad x)) :
    (clip w u).1 =ᶠ[𝓝 x] 0 := by
  filter_upwards [(cl w).continuousAt.eventually (lt_mem_nhds h)] with y hy
  simp [clip,switchOff,Real.smoothTransition.zero_of_nonpos
    (by linarith : 1 - 100 * level w (srad y) ≤ 0)]

lemma clip_overlap (u : Pair .m) (hx : x ∈ overlap) :
    (clip w u).1 x = flag w • u.1 x := by
  cases w
  · rw [(discard u (by simp [level]; linarith [hx.2])).eq_of_nhds]
    simp [flag]
  · rw [(keep u (by simp [level]; linarith [hx.2])).eq_of_nhds]
    simp [flag]

lemma clip_ok (w) {u} (h : BOK .m 0 u) : BOK .m 0 (clip w u) := by
  obtain ⟨v,e,s⟩ := BRegular.zero_iff.mp h
  refine BRegular.zero_iff.mpr ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    have g := (v.both x hx).smul (switchOff w (srad x))
    constructor
    · intro t; simpa only [clip,srad_shiftT] using! g.time t
    · intro z; simpa only [clip,srad_rot] using! g.axial z
    · simpa only [clip,srad_rev] using! g.reverse
  · exact fun x hx => (v.symm x hx).smul _
  · exact fun y hy => (v.wick_symm y hy).smul_real (flag w)
  · intro x hx
    rw [clip_overlap u hx]
    exact v.linked.smul (flag w) x hx
  · exact fun x hx => (smooth_switch w hx).smul (e x hx)
  · exact fun y hy => (s y hy).const_smul (flag w)

structure Free (w : Bool) (d : Seed) : Prop where
  off : w = false → d.Λ = 0
  vac (x : V 4) : level w (srad x) < 0.015 → d.s x = 0 ∧ d.h x = 0

lemma matter_zero (g) : matter g 0 0 = 0 := by
  rw [matter,(sky_linear _).map_zero,(tak_linear _).map_zero,smul_zero,sub_zero]

section

variable {d : Seed} {u : Pair .m} {y : V 4}

lemma Free.matter_here (f : Free w d) (hx : level w (srad x) < 0.015) (g) :
    matter g (skyData d x) (d.s x) = -(d.Λ • g) := by
  rw [(f.vac _ hx).1,skyData]
  cases w
  · rw [f.off rfl,zero_smul,zero_smul,matter_zero,neg_zero]
  · simp [level] at hx; exact matter_inner (by linarith) _ _

lemma Free.local_h (f : Free w d) (hx : level w (srad x) < 0.015) :
    d.h =ᶠ[𝓝 x] 0 := by
  filter_upwards [(cl w).continuousAt.eventually (gt_mem_nhds hx)] with _ h
  exact (f.vac _ h).2

lemma symD_zero {v : FieldV} (h : v =ᶠ[𝓝 x] 0) (g : FieldM) :
    SymD g v x = 0 := by rw [SymD,jetTwo_congr h,jetTwo_zero,(linear_symForm _).map_zero]

lemma reduced_only (f : Free w d) (sol : Solves d u)
    (hx : level w (srad x) < 0.015) (e : x ∈ extDom) :
    ReducedRic (realField d.a u) (base d.a) x = d.Λ • realField d.a u x := by
  have h := sol.real e
  rw [realEq,fieldEq,symD_zero (f.local_h hx),f.matter_here hx,zero_add] at h
  exact sub_eq_zero.mp h

lemma bare (a : ℝ) (u) : realEq (empty a) u = ReducedRic (realField a u) (base a) := by
  ext x : 1
  change _ + (SymD _ 0 x + matter _ ((0 : ℝ) • _) 0) = _
  rw [symD_zero .rfl,zero_smul,matter_zero,zero_add,add_zero]; rfl

lemma bare_wick (a : ℝ) (u) :
    wickEq (empty a) u = ReducedRic (wickField a u) (model a).2 := by
  funext y; change _ + -( (0 : ℝ) • _) = _
  rw [zero_smul,neg_zero,add_zero]; rfl

lemma bare_congr (a) {v : Pair .m} (e : u.1 =ᶠ[𝓝 x] v.1) :
    realEq (empty a) u x = realEq (empty a) v x := by
  have g : realField a u =ᶠ[𝓝 x] realField a v := by
    filter_upwards [e] with _ h
    simp [realField,out,h]
  rw [bare,bare,ReducedRic,ReducedRic,jetTwo_congr g]

lemma bare_keep (f : Free w d) (sol : Solves d u) (hx : level w (srad x) < 0)
    (e : x ∈ extDom) :
    realEq (empty d.a) (clip w u) x = d.Λ • realField d.a u x := by
  rw [bare_congr _ (keep u hx),bare]
  exact reduced_only f sol (hx.trans (by norm_num)) e

variable [GaugeTheory] [Kerr.BLTheory] [ChartTheory] [CurvatureAPI] [ReductionTheory]

lemma bare_discard (sol : Solves d u) (hx : 0.01 < level w (srad x)) (e : x ∈ extDom) :
    realEq (empty d.a) (clip w u) x = 0 :=
  (bare_congr _ (v := 0) (discard u hx)).trans ((solution_empty sol.spin).real e)

lemma bare_inner (f : Free w d) (sol : Solves d u) (e : y ∈ wickDom) :
    wickEq (empty d.a) (clip w u) y = d.Λ • wickField d.a u y := by
  rw [bare_wick]
  cases w
  · have h := (solution_empty sol.spin).wick e
    rw [bare_wick] at h
    rw [f.off rfl,zero_smul]
    simpa [wickField,clip,flag] using h
  · have h := sol.wick e
    simpa [wickField,clip,flag] using (sub_eq_zero.mp h)

lemma defect_end (f : Free w d) (sol : Solves d u) (hx : 8 ≤ srad x) :
    (defect (empty d.a) (clip w u)).1 x = 0 := by
  have e : x ∈ extDom := lt_of_lt_of_le (by norm_num) hx
  rw [defect,pack]; dsimp only
  rw [center_far _ _ ((by norm_num : (2.25:ℝ) ≤ 8).trans hx)]
  cases w
  · rw [bare_keep f sol (by simp [level]; linarith) e, f.off rfl, zero_smul]
  · exact bare_discard sol (by simp [level]; linarith) e

end

variable {α : ℝ} {a c : Hy ℝ} {d : Hy Seed} {u : Hy (Pair .m)}

lemma spin_zero : |(0:ℝ)| < 1 := by norm_num

lemma spin_at (ha : Goodα α) (s : Lim a 0) :
    High α x (fun y => (a,y)) :=
  fun _ => (HC.const s.norm.bnd).prodMk (hAt_x ha)

lemma calm [Kerr.BLTheory] (ha : Goodα α) (s : Lim a 0) (e : x ∈ extDom) :
    High α x (base a) ∧ Lim (base a x) (base 0 x) :=
  have c := cd_base_joint spin_zero e
  have l : Lim (a,x) (0,x) := s.tendsto.prodMk_nhds tendsto_const_nhds
  ⟨fun n => post ha (spin_at ha s n) l c,l.map c.continuousAt⟩

lemma hc_out (ha : Goodα α) (s : Lim a 0) (e : x ∈ extDom) (hc : Ev (0 < c))
    {v : Hy FieldM} {n} (g : HC α n (Halo x) v c) : HC α n (Halo x) (out .m a v) c := by
  refine (renorm_hc hc).mpr ((hAt_out ha s spin_zero e ((renorm_hc hc).mp g)).congr_f ?_)
  exact .of_forall (funext fun _ => Rank.m.pull_smul ..)

lemma hc_center (ha : Goodα α) (s : Lim a 0) (e : x ∈ extDom) (hc : Ev (0 < c))
    {v : Hy FieldM} {n} (g : HC α n (Halo x) v c) : HC α n (Halo x) (center .m a v) c := by
  have h := (spin_at (x:=x) ha s n).prodMk ((renorm_hc hc).mp g)
  obtain ⟨q,l⟩ := hlimit h

  have t : q.1 = (0,x) :=
    (l.map_nhds continuousAt_fst).unique (s.tendsto.prodMk_nhds tendsto_const_nhds)
  have p : ContDiffAt ℝ ∞ (Function.uncurry frame) q.1 := by rw [t]; exact cd_frame spin_zero e
  have m := post ha h l (Rank.m.contDiffAt_pull (p.comp q contDiffAt_fst) contDiffAt_snd)
  exact (renorm_hc hc).mpr (m.congr_f (.of_forall (funext fun _ => Rank.m.pull_smul ..)))

lemma to_ext (e : x ∈ extDom) {y : Hy (V 4)} (h : Halo x y) : Ev (y ∈ extDom) :=
  h.lim.ev (isOpen_extDom.eventually_mem e)

lemma bare_price [GaugeTheory] [ChartTheory] [Kerr.BLTheory] [CurvatureAPI]
    (ha : Goodα α) (s : Lim a 0) (e : x ∈ extDom) (hc : Ev (0 < c)) (lc : Lim c 0)
    (g : HC α 2 (Halo x) u.1 c) :
    HC α 0 (Halo x) (realEq (empty a) u) c := by
  let f (b v : MJ ℝ) := redForm (b + v) b
  have v := hc_out ha s e hc g
  obtain ⟨b,lb⟩ := calm ha s e
  have h : HAt α 0 x
      (fun y => (jetTwo (base a) y,c,jetTwo (c⁻¹ • out .m a u.1) y)) :=
    (b 2).state.prodMk ((HC.const lc.norm.bnd).prodMk ((renorm_hc hc).mp v).state)
  obtain ⟨q,l⟩ := hlimit h
  have eq : q.2.1 = 0 := (l.map_nhds continuousAt_snd.fst).unique lc
  have d : q.1.1.det ≠ 0 := by
    rw [(l.map_nhds continuousAt_fst.fst).unique lb]; exact (metric_base spin_zero e).det_ne
  have p : ContDiffAt ℝ ∞ (Function.uncurry f) (q.1,0) :=
    contDiffAt_redForm (contDiffAt_fst.add contDiffAt_snd) (by simpa) contDiffAt_fst d
  have m := post ha h l (smooth_delta contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd p
    (by rwa [eq,zero_smul]))
  refine (renorm_hc hc).mpr (m.congr ?_)
  intro y hy
  filter_upwards [v.cd y hy,hc,to_ext e hy,s.abs.lt (.const _) spin_zero] with _ k hc ey sa
  filter_upwards [isOpen_extDom.eventually_mem ey,k.eventually (by decide)] with z ez k
  rw [delta_eq hc.ne',jetTwo_smul,smul_inv_smul₀ hc.ne',bare]
  unfold f
  rw [← jetTwo_add ((metric_base sa ez).contDiffAt.of_le (by decide)) k, add_zero]
  have q := reduced_base sa ez
  unfold ReducedRic at q
  rw [q,Pi.zero_apply,sub_zero]; rfl

def Rim (w : Bool) (r : ℝ) := level w r ∈ Set.Ioo (-0.005) 0.015

structure Corona (α : ℝ) (w : Bool) (d : Hy Seed) (u : Hy (Pair .m)) (c z : Hy ℝ) : Prop where
  alpha : Goodα α
  sol : Ev (Solves d u)
  spin : Lim d.a 0
  free : Ev (Free w d)
  sky : d.Λ ≲ c
  pos : Ev (0 < c)
  small : Lim c 0
  zp : Ev (0 < z)
  zs : Lim z 0
  coarse : BothLocal True α 2 u z
  far : EndPrice α u.1 z
  rim (x : V 4) : Rim w (srad x) → HC α 2 (Halo x) u.1 c

variable {z : Hy ℝ}

namespace Corona

variable (C : Corona α w d u c z)
include C

omit C in
lemma kept {r : ℝ} (h : level w r < 0.015) : r ≠ 3 := by
  rintro rfl
  cases w <;> norm_num [level] at h

lemma clip_hc (e : x ∈ extDom) {p : Hy ℝ} (h : HC α 2 (Halo x) u.1 p) :
    HC α 2 (Halo x) (clip w u).1 p :=
  ((high_const C.alpha (smooth_switch w e) 2).smul h).of_one_mul

lemma clip_local : Local α 2 (clip w u) z where
  ext x e _ := by
    by_cases s : srad x = 3
    · refine HC.zero.congr fun y hy => ?_
      have h : 0.01 < level w (srad x) := by cases w <;> norm_num [level,s]
      exact (hy.lim.ev ((cl w).continuousAt.eventually (lt_mem_nhds h))).mono
        fun h => (discard _ h).symm
    exact C.clip_hc e (C.coarse.ext _ e (fun _ => s))

  wick y e := (C.coarse.wick y e).tight_smul (.const (flag w))

lemma ok : Ev (BOK .m 0 (clip w u)) := C.sol.mono fun s => clip_ok w s.ok

variable [GaugeTheory] [ChartTheory] [Kerr.BLTheory] [CurvatureAPI] [ReductionTheory]

lemma residual : Local α 0 (defect (empty d.a) (clip w u)) c where
  ext x e _ := by
    refine hc_center C.alpha C.spin e C.pos ?_
    rcases lt_or_ge (level w (srad x)) 0 with h|h
    · have g := C.coarse.ext x e (fun _ => kept (h.trans (by norm_num)))
      have r : HAt α 2 x (realField d.a u) :=
        ((calm C.alpha C.spin e).1 2).add (hAt_out C.alpha C.spin spin_zero e (g.mono C.zs.bnd))
      refine (((r.lower (Nat.zero_le _)).const_smul C.sky).of_mul_one).congr ?_
      intro y hy
      filter_upwards [C.sol,C.free,to_ext e hy,
        hy.lim.ev ((cl w).continuousAt.eventually (gt_mem_nhds h))] with _ s f ey hy
      filter_upwards [isOpen_extDom.eventually_mem ey,
        (cl w).continuousAt.eventually (gt_mem_nhds hy)] with _ e h
      exact (bare_keep f s h e).symm
    rcases le_or_gt (level w (srad x)) 0.01 with h'|h'
    · exact bare_price C.alpha C.spin e C.pos C.small
        (C.clip_hc e (C.rim x ⟨by linarith,by linarith⟩))
    refine HC.zero.congr ?_
    intro y hy
    filter_upwards [C.sol,to_ext e hy,
      hy.lim.ev ((cl w).continuousAt.eventually (lt_mem_nhds h'))] with _ s ey hy
    filter_upwards [isOpen_extDom.eventually_mem ey,
      (cl w).continuousAt.eventually (lt_mem_nhds hy)] with _ e h
    exact (bare_discard s h e).symm
  wick x e := by
    have g : HAt α 2 x (wickField d.a u) :=
      (post C.alpha (spin_at (x:=x) C.alpha C.spin 2)
        (C.spin.tendsto.prodMk_nhds tendsto_const_nhds)
        ((wick_analytic spin_zero e).of_le le_top)).add ((C.coarse.wick _ e).mono C.zs.bnd)
    refine (((g.lower (Nat.zero_le _)).const_smul C.sky).of_mul_one).congr ?_
    intro y hy
    filter_upwards [C.sol,C.free,hy.lim.inside_wick e] with _ s f ey
    filter_upwards [isOpen_wickDom.eventually_mem ey] with _ e
    exact (bare_inner f s e).symm

end Corona

lemma end_congr {v v' : Hy FieldM} (h : EndPrice α v c)
    (e : Ev (∀ x, 8 < srad x → v x = v' x)) :
    EndPrice α v' c := by
  intro x H
  refine (h x H).congr ?_
  intro y hy
  filter_upwards [e,(H.around hy).lt 8] with _ e k
  have p : ContinuousAt (mag x) y := (zoom_cd (m:=0) _ _ _).continuousAt
  filter_upwards [p.eventually (continuous_srad.continuousAt.eventually (lt_mem_nhds k))] with _ k
  simp [grown,e _ k]

lemma clip_far_tail (v : Pair .m) (x) (hx : 8 < srad x) : (clip false v).1 x = v.1 x :=
  (keep v (by simp [level]; linarith)).eq_of_nhds

lemma Corona.clip_far (C : Corona α w d u c z) :
    EndPrice α (clip w u).1 z := by
  cases w
  · exact end_congr C.far (.of_forall fun x hx => (clip_far_tail _ x hx).symm)
  refine end_congr (v := 0) ?_ (.of_forall fun x hx =>
    (discard _ (by simp [level]; linarith)).eq_of_nhds.symm)
  intro x _
  refine HC.zero.congr_f (.of_forall ?_)
  intro
  funext y
  simp [grown]

namespace Corona

variable [GaugeTheory] [ReductionTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory]
  [ChartTheory] [CurvatureAPI] [RegTheory]
  (lin : Linear .m) (C : Corona α w d u c z)
include lin C

theorem sharp :
    BothLocal True α 2 (clip w u) c ∧ EndPrice α (clip w u).1 c := by
  obtain ⟨R,_,r⟩ := price_x C.alpha C.zp C.ok C.clip_local C.clip_far
  have tiny (δ : ℝ) (p : 0 < δ) :
      Ev (|d.a| ≤ δ ∧ BBdX α 1 0 δ (clip w u)) := by
    filter_upwards [C.spin.abs.lt (.const _) (by simpa),
      ((Lim.const R).mul C.zs).lt (.const _) (by simpa),r] with _ s r b
    exact ⟨s.le,b.mono r.le⟩
  have doK : Ev (BOK .m 0 (defect (empty d.a) (clip w u))) := by
    obtain ⟨δ,p,h⟩ := readiness C.alpha
    filter_upwards [C.ok,tiny δ p] with _ o t
    have g := h t.1 o.linked t.2
    exact Admissible.ok_defect ⟨plant_empty _,g.toSoundField,g.spin,o⟩
  obtain ⟨L,_,l⟩ := price_y C.alpha C.pos doK C.residual
    ((C.free.and C.sol).mono fun h _ => defect_end h.1 h.2)
  obtain ⟨δ,p,K,k⟩ := perturb_estimate lin ⟨α,C.alpha⟩
  refine extract C.alpha C.pos C.ok (L := K*L) (.of_forall one_good) ?_
  filter_upwards [C.ok,tiny δ p,l] with _ o t l
  rw [mul_assoc]
  exact k ⟨1,one_good⟩ t.1 o t.2 l

theorem clear_high (e : x ∈ extDom) (h : level w (srad x) < 0) (n) :
    HC α n (Halo x) (out .m d.a u.1) c := by
  have p := h.trans (by norm_num : (0:ℝ) < 0.015)
  have s : HC α 2 (Halo x) u.1 c := by
    refine ((C.sharp lin).1.ext _ e (fun _ => kept p)).congr ?_
    intro y hy
    exact (hy.lim.ev ((cl w).continuousAt.eventually (gt_mem_nhds h))).mono (keep _)
  have v := (renorm_hc C.pos).mp (hc_out C.alpha C.spin e C.pos s)
  obtain ⟨b,l⟩ := calm C.alpha C.spin e
  have z : High α x (c⁻¹ • fun y => ((skyData d y,0) : Zout)) := fun m => by
    have g := high_const C.alpha (cd_cover.contDiffAt.comp x
      (contDiffAt_srad (lt_trans (by norm_num) e))) m
    exact (renorm_hc C.pos).mp ((g.const_smul C.sky).of_mul_one.prodMk .zero)
  refine (renorm_hc C.pos).mpr ((scaled_boot C.alpha (g := realField d.a u) C.small
    (C.pos.mono ne_of_gt) b l (by rw [base_zero]; exact clear_schwarz C.alpha e)
    z v ?_ ?_ ?_).1 n)
  · intro _ _
    filter_upwards [C.pos] with _ p
    rw [smul_inv_smul₀ p.ne']
    exact .rfl
  · intro y hy
    filter_upwards [C.free,C.sol,C.pos,to_ext e hy,
      hy.lim.ev ((cl w).continuousAt.eventually (gt_mem_nhds p))] with _ f s hc ey k
    rw [Pi.smul_apply,smul_inv_smul₀ hc.ne',
      ← feedLocal (f.vac y k).1 (f.local_h k),lhs_ext s.spin ey]
    exact s.real ey
  · intro y hy
    filter_upwards [C.sol,to_ext e hy] with _ s ey
    filter_upwards [isOpen_extDom.eventually_mem ey] with _ e
    exact (((both_out _ s.spin).mpr ((BRegular.zero_iff.mp s.ok).1.both _ e)).smul c⁻¹).time

end Corona

end

/-!
# Ends: Conclusions at the two ends
-/

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced Filter

open Ell.Reg Ultra Apriori

attribute [local instance] respond

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Also compare Ultra.ZoomAt.

lemma grown_iter (f : V 4 → E) {x} (h : 0 < srad x) (n : ℕ) :
    iteratedFDeriv ℝ n (grown x f) =
      fun y => (srad x ^ (0.8 : ℝ) * srad x ^ n) • iteratedFDeriv ℝ n f (x + srad x • y) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    funext y
    ext; rfl
  | succ n ih =>
    let := invertibleOfNonzero (show (srad x ^ (0.8 : ℝ) * srad x ^ n) ≠ 0 by positivity)
    change _ = (srad x ^ (0.8 : ℝ) * srad x ^ n) • (fun y => iteratedFDeriv ℝ n f (x + srad x • y)) at ih
    funext y
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
      Function.comp_apply, ih, fderiv_const_smul_of_invertible,
      fderiv_comp_smul _ (f:= fun z => iteratedFDeriv ℝ n f (x + z)),
      fderiv_comp_add_left,Function.comp_apply,pow_succ, ← mul_smul,map_smul,mul_assoc]

lemma expense {x} (h : 0 < srad x) (n : ℕ) :
    srad x ^ (-0.8 - n : ℝ) = (srad x ^ (0.8 : ℝ) * srad x ^ n)⁻¹ := by
  rw [← neg_add',Real.rpow_neg h.le,Real.rpow_add h,Real.rpow_natCast]

variable {x : Hy (V 4)} {α : ℝ} {c : Hy ℝ} {n : ℕ} {f : Hy (V 4 → E)}

lemma hc_iter (g : HC α n (Halo x) f c) :
    ‖iteratedFDeriv ℝ n f x‖ ≲ c :=
  Ultra.Budget.bound_base.mp ((g.jet (.refl _)).iter (.of_forall le_rfl))

lemma aq_end (h : edge x) (g : HC α n (Halo 0) (grown x f) c) :
    ‖iteratedFDeriv ℝ n f x‖ ≲ c * srad x ^ (-0.8 - n : ℝ) := by
  refine ((hc_iter g).mul (Bound.refl _)).congr ?_ (.of_forall rfl)
  filter_upwards [h.lt 0] with _ hp
  rw [grown_iter _ hp,norm_smul,Real.norm_eq_abs,smul_zero,add_zero,
    abs_of_pos (by positivity),expense hp,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]

lemma aq_finite {a} (p : Lim (srad x) a) (h : 0 < a) (g : HC α n (Halo x) f c) :
    ‖iteratedFDeriv ℝ n f x‖ ≲ c * srad x ^ (-0.8 - n : ℝ) := by
  have m := UnitSize.rpow ⟨a,p,h⟩ (-0.8 - n)
  have b : 1 ≲ srad x ^ (-0.8 - n : ℝ) := by
    simpa only [one_mul] using
      (m.inv.bnd.mul (Bound.refl _)).congr (m.pos.mono fun h => inv_mul_cancel₀ h.ne') (.of_forall rfl)
  simpa using (hc_iter g).mul b

end

def Clean (d : Seed) (u : Pair .m) :=
  Set.EqOn (DeT.w (realField d.a u) (base d.a)) d.h extDom

lemma outer_difference (a) (u) {x} (hx : 2.25 < srad x) :
    realField a u - Kerr.bl a =ᶠ[𝓝 x] u.1 := by
  filter_upwards [real_end a u hx, base_far a hx] with _ h e
  rw [Pi.sub_apply,h,Pi.add_apply,e,add_sub_cancel_left]

section

variable [GaugeTheory] [Kerr.BLTheory] [ChartTheory]
  {w : Bool} {d : Seed} {u : Pair .m}

lemma clean_ricci (s : Solves d u) (f : Free w d) (cl : Clean d u) {x} (e : x ∈ extDom)
    (hx : level w (srad x) < 0.015) :
    Coord.ricci (realField d.a u) x = d.Λ • realField d.a u x := by
  have z := s.geom e
  rw [red_raw (s.background.metric e),f.matter_here hx] at z
  · exact sub_eq_zero.mp z
  · filter_upwards [isOpen_extDom.eventually_mem e] with _ e
    exact sub_eq_zero.mpr (cl e)

lemma inner_clean (s : Solves d u) (f : Free true d) (cl : Clean d u) :
    Inner d.a d.Λ (realField d.a u) (realField d.a u) (wickField d.a u) where
  exterior x h := by
    have e := h.1
    have b := s.background
    exact ⟨⟨b.cd x e,(isOpen_extDom.eventually_mem e).mono (fun y => b.symm y),b.ne x e⟩,
      (Rank.both_m.mp (b.both x e)).1,
      clean_ricci s f cl e (by simp [level]; linarith [h.2])⟩
  agree _ _ := rfl
  linked := s.background.linked
  wick_cd := s.background.wick_cd
  wick_symm := s.background.wick_symm
  wick_det := s.wick_ne
  red _ hy := by rw [s.wick_red hy, Complex.coe_smul]

lemma outer_clean (s : Solves d u) (f : Free false d) (cl : Clean d u)
    (x : V 4) (h : 3.8 ≤ srad x) :
    let g := realField d.a u
    EE.Spot.IsMetricAt g x ∧ EE.Spot.ricci g x = 0 ∧ ToricAt g x ∧ ReversibleAt g x := by
  have e : x ∈ extDom := lt_of_lt_of_le (by norm_num) h
  have m := s.background.metric e
  refine ⟨m, ?_, Rank.both_m.mp (s.background.both x e)⟩
  rw [EE.Spot.ricci_real m.nice m.det_ne,
    clean_ricci s f cl e (by simp [level]; linarith), f.off rfl,zero_smul]

end

variable [GaugeTheory] [ReductionTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory]
  [ChartTheory] [CurvatureAPI] [RegTheory]

namespace Corona

variable {w : Bool} {d : Hy Seed} {u : Hy (Pair .m)} {c z : Hy ℝ}
  (lin : Linear .m) {x : Hy (V 4)}
include lin

lemma via_reset (C : Corona 0.01 w d u c z) {p}
    (l : Lim (reset x) p) (e : p ∈ extDom) (h : level w (srad p) < 0) (n : ℕ) :
    HC 0.01 n (Halo x) (out .m d.a u.1) c := by
  refine reset_halo C.alpha ?_ l e (C.clear_high lin e h n)
  filter_upwards [C.sol] with _ s y m
  exact ((both_out _ s.spin).mpr ((BRegular.zero_iff.mp s.ok).1.both y m)).time

theorem warm_result (C : Corona 0.01 true d u c z) (cl : Ev (Clean d u)) :
    Warm d.a d.Λ c (realField d.a u) (realField d.a u) (wickField d.a u) where
  inner := by
    filter_upwards [C.sol,C.free,cl] with _ s f g using inner_clean s f g
  jets δ hp x h n := by
    rcases at_cases x with H|⟨p,l⟩
    · obtain ⟨_,a,b⟩ := (h.and (H.lt 2.75)).exists
      exact (b.not_ge a.2).elim
    have v := lim_rad l
    have a := (Lim.const _).le v (h.mono fun h => h.1)
    have b := v.le (.const _) (h.mono fun h => h.2)
    have e : 2 < srad p := by linarith
    simp only [realField,add_sub_cancel_left]
    exact (C.via_reset lin l e (by simp [level]; linarith) n).jet (.refl _)

  wick y h := by
    have e : y ∈ wickDom := by norm_num [wickDom,h]
    simpa [clip,flag,wickField] using
      (renorm_hc C.pos).mp ((C.sharp lin).1.wick y e)

theorem far_result (C : Corona 0.01 false d u c z) (cl : Ev (Clean d u)) :
    FarData d.a c (realField d.a u) where
  spin := C.spin.lit
  small := C.small.lit
  pos := C.pos
  metric := by
    filter_upwards [C.sol,C.free,cl] with _ s f g using outer_clean s f g
  decay x h n := by
    suffices ‖iteratedFDeriv ℝ n u.1 x‖ ≲ c * srad x ^ (-0.8 - n : ℝ) by
      refine this.congr ?_ (.of_forall rfl)
      filter_upwards [h] with _ h
      have t := outer_difference d.a u ((by norm_num : (2.25 : ℝ) < 3.8).trans_le h)
      rw [(t.iteratedFDeriv ℝ n).eq_of_nhds]
    rcases at_cases x with H|⟨p,l⟩
    · have g := end_congr (v' := u.1) (C.sharp lin).2 (.of_forall (clip_far_tail u))
      have z := (H.decay C.alpha C.spin spin_zero C.sol C.pos C.small.bnd (g x H)).1 n
      exact aq_end H ((renorm_hc C.pos).mpr z)
    have r := lim_rad l
    have b := (Lim.const _).le r h
    have e : 2 < srad p := by linarith
    refine aq_finite r (by linarith) ((C.via_reset lin l e (by simp [level]; linarith) n).congr ?_)
    intro y hy
    filter_upwards [h,hy.ball (by norm_num : (0:ℝ) < 1/2)] with _ h m
    have r : 2.25 < srad y := by
      rw [Metric.mem_ball] at m
      linarith [(abs_le.mp (belt_srad_lip y x)).1]
    filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds r)] with _ r
    exact out_far _ _ r.le

end Corona

variable [EE.Theory] (P : Inputs)
include P

lemma corona {h c : Hy ℝ} {w : Bool} {d : Hy Seed}
    (hp : Ev (0 < h)) (hl : h ≺ 1) (cp : Ev (0 < c)) (cs : c ≺ 1) (sky : d.Λ ≲ c)
    (s : Ev (Safe h d.a d.Λ d.s d.h))
    (f : Ev (Free w d))
    (g : Ev (Set.EqOn (current d (answer d)) 0 belt))
    (r : ∀ x : Hy (V 4), Ev (Rim w (srad x)) →
      JetAt .base 3 c (fullField d - Kerr.bl d.a) x) :
    (∃ z, Corona 0.01 w d (answer d) c z) ∧ Ev (Clean d (answer d)) := by
  obtain ⟨ε,p,L,R⟩ := report P drift_finite standard
  let z : Hy ℝ := h ^ (0.01 : ℝ)
  have zp : Ev (0 < z) := hp.mono fun h => Real.rpow_pos_of_pos h _
  have l := Lim.of_lit hl
  have zs := l.rpow 0.01 (.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at zs
  have hh : Ev (GoodH h) := hp.and ((l.lt (.const _) zero_lt_one).mono le_of_lt)
  have a : Ev ((Solves d (answer d) ∧ BBdX 0.01 h 0 (L*z) (answer d)) ∧ Clean d (answer d)) := by
    filter_upwards [s,g,hh,zs.lt (.const _) p] with _ s g hh e
    exact ⟨R.solution ⟨h,hh⟩ e.le s, R.conserve (h := ⟨h,hh⟩) (s.mono e.le) g⟩
  have ha : Goodα 0.01 := standard.property
  obtain ⟨l,t⟩ := extract ha zp (a.mono fun a => a.1.1.ok) hh (a.mono fun a => a.1.2)
  refine ⟨⟨z,ha,a.mono (fun a => a.1.1),?_,f,sky,cp,Lim.of_lit cs,zp,zs,l,t,?_⟩,
    a.mono And.right⟩
  · exact squeeze_zero_norm' (s.mono fun s => s.spin) zs
  intro x hx
  have k : 2.25 < srad x := by
    cases w <;> obtain ⟨a,b⟩ := hx <;> simp [level] at a b <;> linarith
  refine HC.of_jet (good_le ha) (.halo x) fun y hy => ?_
  refine (r y (hy.lim.ev ((cl w).continuousAt.eventually (isOpen_Ioo.eventually_mem hx)))).congr ?_
  exact (hy.lim.ev (continuous_srad.continuousAt.eventually (lt_mem_nhds k))).mono
    fun k => (outer_difference _ _ k).symm

theorem warm_theory : WarmTheory where
  warm {h a Λ c S H} T := by
    obtain ⟨⟨z,Z⟩,cl⟩ := corona P (d := (a,Λ,S,H)) (w := true)
      T.h_pos T.h_small T.C_pos T.C_small T.cosmo (T.clear.mono fun g => g.safe)
      (T.clear.mono fun g => ⟨by simp, fun x hx => g.zero x (by simp [level] at hx; linarith)⟩)
      (T.clear.mono fun g _ hx => g.div _ hx)
      (fun x hx => T.collar x (hx.mono (by
        rintro _ ⟨l,r⟩; simp [level] at l r; constructor <;> linarith)))
    exact ⟨_,_,Z.warm_result (P.linear _) cl⟩

theorem far_theory : FarTheory where
  decay {h a c S H} hp hl cp cs T r := by
    obtain ⟨⟨z,Z⟩,cl⟩ := corona P (d := (a,0,S,H)) (w := false)
      hp hl cp cs Bound.zero (T.mono fun g => g.safe)
      (T.mono fun g => ⟨fun _ => rfl,fun x hx => g.short x (by simp [level] at hx; linarith)⟩)
      (T.mono fun g => g.conserved)
      (fun x hx => r x (hx.mono (by
        rintro _ ⟨l,r⟩; simp [level] at l r; constructor <;> linarith)))
    exact Z.far_result (P.linear _) cl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver
